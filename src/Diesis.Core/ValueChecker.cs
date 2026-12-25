// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Runtime.CompilerServices;
using System.Runtime.Intrinsics;
using System.Numerics;

namespace Diesis;

/// <summary>
/// Normalization-by-evaluation (interned value) proof kernel sharing validated environment
/// and inductive/built-in metadata with <see cref="TypeChecker"/>.
/// </summary>
/// <remarks>
/// <para>
/// Instead of rebuilding arena syntax trees during substitution, weak-head reduction,
/// inference, and definitional equality, all three operations share one session-scoped
/// interned store of semantic values (<see cref="ValueStore"/>) with O(1) parallel per-value
/// memos (<see cref="ValMemo"/>), support-trimmed closure environments, and canonical locals
/// keyed by domain and a fresh slot.
/// </para>
/// <para>
/// Soundness invariants for session sharing across declarations:
/// 1. A session continues across declarations only when declaration order strictly increases
///    and the validated built-in bitmask is unchanged. Any failure, absent constant lookup,
///    withdrawal, built-in validation, backwards order, or session budget overrun resets the
///    store by clearing its value slots and advancing its epochs.
/// 2. Canonical locals with equal domains get distinct slots while live. OpenLocal counts
///    earlier binders of that domain in the current scope. Deeper binders use a disjoint
///    range of depth slots. Direct readback and scratch stores use depth throughout.
/// 3. Checked expression memos record both <c>MaxConstOrder</c> and <c>UParamSetId</c>,
///    admitting a hit only when <c>MaxConstOrder &lt; _visibleBelow</c> and the cached universe
///    parameter set is a subset of the current declaration's declared parameters.
/// 4. Negative definitional-equality results and argument-comparison failures are stamped with
///    a per-declaration epoch and never populated while <c>_eagerReduce</c> is active.
/// </para>
/// </remarks>
internal sealed partial class ValueChecker
{
    private TypeChecker _owner;
    private readonly Env _env;
    private ExprArena _a;
    private LevelArena _lv;
    private ValueStore _store;
    private readonly int _maxValues;
    private readonly Action _levelStep;
    private readonly Stack<ValueStore> _scratchPool = new();
    private readonly Dictionary<uint, uint> _copyValMemo = new();
    private readonly Dictionary<uint, uint> _copyHeadMemo = new();
    private readonly Dictionary<uint, uint> _copyEnvMemo = new();
    private readonly List<uint> _copyEnvPushStack = new();
    private readonly Dictionary<uint, ExprId> _readbackMemo = new();
    private int _scratchDepth;
    private int _scratchGen;

    // Session state
    private int _lastOrder = -1;
#if DIESIS_V5
    // The latest place of the session. The last one is before it where a session went back.
    private int _latestOrder = -1;
#endif
    private uint _lastBuiltinsMask = uint.MaxValue;
    private long _lastWithdrawals = -1;
    private int _lastArenaEpoch = -1;
    private bool _absentRead;
    // Whether this declaration has met an absent constant at all. Unlike the one above it is
    // never set aside, so an exception cannot lose it.
    private bool _absentMet;
    private bool _sessionDirty = true;

    // Declaration state
    private int _visibleBelow = int.MaxValue;

    // Advances whenever what a check may read can have changed: at the start of every check and
    // when the environment gives names back. A constant found since then is found again: within
    // one check nothing is withdrawn, the bound on places stands, and a check state only moves
    // on towards checked. It never repeats, so a stamp from an earlier check is never current.
    private long _lookupsFrom = 1;
    private byte[]? _checkState;
    private byte _readableState;
    private CheckCancellation? _cancellation;
    private IResourceBudget? _resourceBudget;
#if DIESIS_V5
    // Every step counts once in _fuelBurned. The allowance and the early
    // deadline are both bounds on that one counter, so an ordinary step
    // compares it with the nearer of the two. The remaining allowance is
    // derived from the count at the last assignment. Assigning either bound
    // refreshes the limit. A resource budget wants every step reported, so
    // the limit is then below every count. An explicit traversal ceiling does
    // the same. Assign the budget and the ceiling before the fuel.
    private long _fuelGranted;
    private long _fuelGrantedAt;
    private long _deadline = long.MaxValue;
    private long _burnLimit;
    // The nearest real bound, which _burnLimit also is between two polls.
    private long _boundLimit;
    // The last count before the next look for a stop requested by another
    // thread. The first step looks, and then one step in every PollInterval.
    // Such a request has no fixed place among the steps of this thread.
    private const int PollInterval = 32;
    private long _nextPoll = long.MaxValue;

    /// <summary>
    /// How many steps the next declaration may take before its check is put off with a
    /// <see cref="CheckPostponedException"/>. Looked at with the stop requests, so it takes one
    /// to ask for.
    /// </summary>
    internal long StepsBeforePostponed { get; set; } = long.MaxValue;
    private long _postponeAt = long.MaxValue;

    /// <summary>
    /// Whether a session may go on with a declaration from an earlier place in the file. Only when
    /// no declaration names a constant of its own place or a later one, in what it states or in
    /// what that leads to (<see cref="TypeChecker.NamesOnlyEarlierConstants"/>). Then what a session
    /// knows about the terms of a declaration was found from constants which that one sees.
    /// Several memos do not compare places, since sessions ascend otherwise.
    /// </summary>
    internal bool AnyPlace { get; set; }

    private long _fuel
    {
        get => _fuelGranted - (_fuelBurned - _fuelGrantedAt);
        set
        {
            _fuelGranted = value;
            _fuelGrantedAt = _fuelBurned;
            RefreshBurnLimit();
        }
    }

    private long _earlyDeadline
    {
        get => _deadline;
        set
        {
            // Every use sets it back when it ends, most often to what it already is.
            if (_deadline == value) return;
            _deadline = value;
            RefreshBurnLimit();
        }
    }

    [MethodImpl(NativeCode.Inline)]
    private void RefreshBurnLimit()
    {
        // The last count the allowance covers. It never passes long.MaxValue.
        long covered = _fuelGranted > long.MaxValue - _fuelGrantedAt
            ? long.MaxValue
            : _fuelGrantedAt + _fuelGranted;
        _boundLimit = _resourceBudget is not null || _maxTraverseSteps != TypeChecker.NoLimit
            ? long.MinValue
            : Math.Min(covered, _deadline);
        _burnLimit = Math.Min(_boundLimit, _nextPoll);
    }
#else
    private long _fuel;
#endif
    private long _fuelBurned;
    private long _traverseSteps;
    private long _maxTraverseSteps = TypeChecker.NoLimit;
#if DIESIS_V5
    // Every step is a traversal step too. Without a ceiling an ordinary step
    // counts in _fuelBurned alone, and the total adds the steps counted there
    // since this mark. A step at the limit counts in _traverseSteps instead
    // and moves the mark past itself. Under a ceiling every step does, so
    // _traverseSteps is then the whole count and comparing it is exact.
    private long _burnsCounted;
#endif
    private long _earlyStepsSpent;
#if !DIESIS_V5
    private long _earlyDeadline = long.MaxValue;
#endif
    private bool _eagerReduce;
    private bool _proofArgumentsMasked;
    private uint _depth;
    private readonly uint[] _leafScratch = new uint[256];

    // Bound the cost of a linear scan, never the number of binders.
    private const uint OrdinalDepth = 64;
    private uint[] _binderDomains = new uint[OrdinalDepth];
    private int _binderBase;

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private uint OpenLocal(uint domain)
    {
        uint depth = _depth++;
        // Unrelated binders need not perturb the identity of a local. Its
        // domain is part of the intern key, so only count live binders of
        // that same domain. Deeper binders occupy disjoint slots by depth.
        if (!_lastWasDirect && _scratchDepth == 0 && depth < OrdinalDepth)
        {
            int index = _binderBase + (int)depth;
            if (index + Vector256<uint>.Count > _binderDomains.Length)
                LargePages.Resize(ref _binderDomains, checked(_binderDomains.Length * 2));
            _binderDomains[index] = domain;
            depth = depth == 0 ? 0u : CountOpen(domain, (int)depth);
        }
        return _store.GetOrCreateCanonicalLocal(depth, domain);
    }

    // How many of the open binders have this domain. OpenLocal keeps the array a whole vector
    // longer than they are, and the mask drops what lies behind the last one.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private uint CountOpen(uint domain, int depth)
    {
        ReadOnlySpan<uint> open = _binderDomains.AsSpan(_binderBase);
        if (!Vector256.IsHardwareAccelerated) return (uint)open[..depth].Count(domain);
        Vector256<uint> wanted = Vector256.Create(domain);
        int found = 0;
        for (; depth > Vector256<uint>.Count; depth -= Vector256<uint>.Count)
        {
            found += BitOperations.PopCount(Vector256.Equals(Vector256.Create(open), wanted).ExtractMostSignificantBits());
            open = open[Vector256<uint>.Count..];
        }
        uint last = Vector256.Equals(Vector256.Create(open), wanted).ExtractMostSignificantBits();
        return (uint)(found + BitOperations.PopCount(last & ((1u << depth) - 1)));
    }

    private int _subtreeMaxOrder = -1;

    // Declared universe parameters for the declaration currently being checked.
    // Interned in an unbounded dictionary (cleared on session reset) so any number of distinct
    // parameter lists in a session are tracked without a fixed ceiling.
    private readonly struct UParamSetKey(NameId[] items, int hash) : IEquatable<UParamSetKey>
    {
        public readonly NameId[] Items = items;
        private readonly int _hash = hash;

        public static UParamSetKey From(NameId[] items)
        {
            uint h = 0x9E3779B9u ^ (uint)items.Length;
            for (int i = 0; i < items.Length; i++)
                h = ValueStore.Mix(h ^ (uint)items[i].Value);
            return new UParamSetKey(items, (int)h);
        }

        public bool Equals(UParamSetKey other)
            => _hash == other._hash && Items.AsSpan().SequenceEqual(other.Items);

        public override bool Equals(object? obj) => obj is UParamSetKey other && Equals(other);
        public override int GetHashCode() => _hash;
    }

    private NameId[] _currentLevelParams = [];
    private uint _currentUParamSetId;
    private readonly List<NameId[]> _uparamSets = [[]]; // id 0 = empty set
    private readonly Dictionary<UParamSetKey, uint> _uparamSetIndex = new();
#if DIESIS_V5
    private const ulong UParamOverflowBit = 1UL << 63;
    private ulong[] _uparamMasks = new ulong[64];

    // The list interned last, or null, and its id. The list is this checker's own copy, so a
    // caller that writes to the array it passed cannot change what is compared here. Ids start
    // again at a session reset, which forgets this one.
    private NameId[]? _lastUParams;
    private uint _lastUParamSetId;
    private readonly Dictionary<int, int> _uparamBitMap = new();
#endif

    // Fixed direct-mapped per-constant caches (O(1) epoch-invalidated on withdrawal/env change;
    // gated by FindConstant visibility check before every lookup).
    private struct NotProofSlot
    {
        public uint Epoch;
        public int NameRaw;
        public int MaxArity; // -1 when the constant might be a proof
#if DIESIS_V5
        // When the return type after `Binders` ForallEs is a BVar referring to
        // argument `ReturnArgIndex` (>= 0), the application is not a proof whenever
        // that supplied argument value is statically not a Prop.
        public short ReturnArgIndex;
        public short Binders;
#endif
    }

    private struct ProofArgMaskSlot
    {
        public uint Epoch;
        public int NameRaw;
        public ulong Mask;
    }

    private const int EnvConstCacheMask = (1 << 16) - 1; // 65,536 slots
    private readonly NotProofSlot[] _notProofSlots = LargePages.NewArray<NotProofSlot>(EnvConstCacheMask + 1);
    private readonly ProofArgMaskSlot[] _proofArgMaskSlots = LargePages.NewArray<ProofArgMaskSlot>(EnvConstCacheMask + 1);
    private uint _envCacheEpoch = 1;

    // Snapshot of validated built-in ops as of the current declaration's order
    private NatOps? _nat;
    private StringOps? _str;
    private NameId _natName = NameId.None;
    private NameId _stringName = NameId.None;

    // Cached ValIds for common constants/sorts within the current session
    private uint _propValPlus1;
    private uint _natConstValPlus1;
    private uint _stringConstValPlus1;
    private uint _boolTrueValPlus1;
    private uint _boolFalseValPlus1;
    private uint _natZeroValPlus1;
    private uint _natSuccValPlus1;

    // Session retention policy (cache sizing derived from RunTerms/ForkRunTerms, not a checking limit)
    public int SessionValueBudget { get; set; } = DefaultSessionValueBudget;
    public const int DefaultSessionValueBudget = 131_072;
    internal bool UseClosedBoolMachine { get; set; } = true;

    // Direct-mapped memo for EvalRev over a constant's telescope.
    private struct RevMemoSlot
    {
        public uint Epoch;
        public uint ExprId;
        public uint Len;
        public uint Val;
    }

#if DIESIS_V5
    private const int RevMemoMask = 65535;
#else
    private const int RevMemoMask = 255;
#endif
    private readonly RevMemoSlot[] _revMemo = LargePages.NewArray<RevMemoSlot>(RevMemoMask + 1);
    private uint _revEpoch;
#if DIESIS_V5
    // The epochs have started again since the last reset of the session store.
    private bool _revWrapped;
#endif

    // Counters forwarded to owner for reporting
    public long FuelBurned => _fuelBurned;
#if DIESIS_V5
    public long TraverseStepsThisDeclaration => _traverseSteps + (_fuelBurned - _burnsCounted);
#else
    public long TraverseStepsThisDeclaration => _traverseSteps;
#endif
    public long ProofIrrelevanceChecks { get; private set; }
    public long SameHeadArgumentChecks { get; private set; }
    public long SameHeadArgumentsEqual { get; private set; }
    public long SameHeadArgumentsAbandoned { get; private set; }
    public long ProofArgumentsNotCompared { get; private set; }
    public long RunsOfDeclarations { get; private set; }
    public long DeclarationsContinuingARun { get; private set; }
#if !DIESIS_V5
    private int _evalDepth;
#endif

    private sealed class EarlyAbandoned : Exception
    {
        public static readonly EarlyAbandoned Instance = new();
        private EarlyAbandoned() : base("Early argument comparison abandoned.") { }
    }

#if DIESIS_V5
    // Set for a checker of short sessions, which starts with small tables.
    private readonly bool _compact;
#endif

    public ValueChecker(
        TypeChecker owner,
        Env env,
        ExprArena arena,
        LevelArena levels,
        ValueStore? reuseStore = null,
        int maxValues = 0,
        bool compact = false,
        int sessionValues = 0,
        int valueRoom = 0)
    {
        _owner = owner;
        _env = env;
        _a = arena;
        _lv = levels;
        int initCap = !compact && (!owner.IsFork || sessionValues != 0) && (maxValues == 0 || maxValues >= 65_536) ? 65_536 : 2_048;
        _store = reuseStore ?? new ValueStore(initialCapacity: initCap, maxValues: maxValues, sessionValues: sessionValues, valueRoom: valueRoom);
        _maxValues = maxValues;
#if DIESIS_V5
        _wideSupport = new WideSupports(_retired);
#endif
#if DIESIS_V5
        _compact = compact;
        _prefix = LargePages.NewArray<PrefixSlot>(initCap == 65_536 ? PrefixSlots : CompactPrefixSlots);
        // The declarations of a large file need more places than those of a small one, and a
        // session over many of them more still. An index is always masked with the length of its
        // own table, and every entry is compared by its full key.
        bool large = initCap == 65_536 && arena.LoadedNodes.Length > TypeChecker.TermsOfLongRounds;
        _cases = new CasesEntry[large ? 65_536 : 4_096];
        _defProjs = new DefProjEntry[large ? 32_768 : 2_048];
        _fieldReads = LargePages.NewArray<FieldRead>(large ? 65_536 : 4_096);
        _chainEnds = LargePages.NewArray<ChainEnd>(large ? 8_192 : 2_048);
        _revLambdas = LargePages.NewArray<RevLambda>(large ? 32_768 : 8_192);
#endif
        _levelStep = Burn;
#if DIESIS_V5
        if (initCap == 65_536 && sessionValues != 0) MakeRoomForCode();
#endif
    }

#if DIESIS_V5
    // A worker of a long round compiles more than the tables of a short one hold, and each step on
    // the way there would leave an array behind. All of these still grow when they are full.
    private void MakeRoomForCode()
    {
        _teleOps = LargePages.NewArray<TeleOp>(1 << 21);
        _teleBinders = LargePages.NewArray<TelescopeBinder>(1 << 20);
        _teleApps = LargePages.NewArray<TelescopeApp>(1 << 18);
        _telePats = LargePages.NewArray<TelePatNode>(1 << 19);
        _telePlans = LargePages.NewArray<TelePlan>(1 << 18);
        _telescopes = LargePages.NewArray<TelescopeHeader>(1 << 18);
        _teleIndex = LargePages.NewArray<int>(1 << 20);
        // Direct mapped, it does not grow. A plan it loses is compiled again.
        _planMemo = LargePages.NewArray<PlanMemo>(1 << 19);
        LargePages.Advise(_teleOps);
        LargePages.Advise(_teleBinders);
        LargePages.Advise(_teleApps);
        LargePages.Advise(_telePats);
        LargePages.Advise(_telePlans);
        LargePages.Advise(_telescopes);
        LargePages.Advise(_teleIndex);
        LargePages.Advise(_planMemo);
        LargePages.Advise(_links);
        LargePages.Advise(_calls);
        LargePages.Advise(_programs);
        LargePages.Advise(_prefix);
    }
#endif

    /// <summary>
    /// Forgets the scratch stores. Reached only between declarations, so nothing refers into one.
    /// </summary>
    private void DropScratchStores()
    {
#if DIESIS_V5
        while (_scratchPool.TryPop(out ValueStore? store)) store.Abandon();
#else
        _scratchPool.Clear();
#endif
    }

#if DIESIS_V5
    /// <summary>
    /// Gives back the memory of a checker that is not used again. Its owner drops it at once.
    /// </summary>
    internal void Abandon()
    {
        _sessionDirty = true;
        DropScratchStores();
        AbandonPrograms();
        _store.Abandon();
    }
#endif

    internal ValueStore DetachStore()
    {
        _sessionDirty = true;
#if DIESIS_V5
        AbandonPrograms();
#endif
        return _store;
    }

    /// <summary>
    /// Rebinds this value checker to a new round's fork of the same environment, arena, and
    /// reusable forked level arena, keeping the warm <see cref="ValueStore"/> and session state
    /// alive across parallel rounds. Soundness is preserved by <see cref="PrepareSession"/>
    /// (monotonic declaration order and unchanged validated built-in mask) and by fork-local
    /// level ids carrying <c>LevelArena.ForkBit</c> disjoint from parent ids.
    /// </summary>
    internal void RebindForNextRound(TypeChecker newOwner, ExprArena newArena, LevelArena newLevels)
    {
        _owner = newOwner;
        _a = newArena;
        _lv = newLevels;
#if DIESIS_V5
        _shapeLoaded = [];
        NextShapeEpoch();
#endif
        _levelsStand = false;
    }

    /// <summary>Forces a fresh session on the next declaration (e.g. after withdrawal or inductive admission).</summary>
    public void InvalidateSession()
    {
        _lookupsFrom++;
        _sessionDirty = true;
    }

    public void InvalidateEnvironmentCaches()
    {
        _lookupsFrom++;
        BumpEnvCacheEpoch();
#if DIESIS_V5
        ClearRuleShapes();
        ClearRecProjs();
#endif
        _sessionDirty = true;
    }

    private void BumpEnvCacheEpoch()
    {
        if (++_envCacheEpoch == 0)
        {
            _envCacheEpoch = 1;
            Array.Clear(_notProofSlots);
            Array.Clear(_proofArgMaskSlots);
#if DIESIS_V5
            Array.Clear(_wrapperSlots);
            Array.Clear(_familySlots);
#endif
        }
    }

    internal void TrimIfOversized()
    {
#if DIESIS_V5
        _store.ReleaseRetired();
        _retired.Release();
#endif
        DropScratchStores();
        if (_sessionDirty || _store.ExceedsRetention(SessionValueBudget))
        {
            ResetSessionStore();
            _sessionDirty = true;
        }
    }

#if DIESIS_V5
    // Only used at the top of a declaration. The declarations of a session have ascending
    // places in the file and the same trusted built-ins, also on a fork (PrepareSession), so
    // each sees all that the ones before it saw.
    // The exact chain of pushed locals determines the depth and all earlier
    // domains. Session reset discards every captured value and environment.
    private struct PrefixSlot
    {
        internal uint Epoch, Parent, Domain, Parameters, Value, Child;
        internal LevelId Level;
    }

    // Declarations of one file open the same binders again and again, a few
    // thousand of them in turn. Checkers of short sessions stay small.
    private const int PrefixSlots = 1 << 16, CompactPrefixSlots = 1 << 11;
    private readonly PrefixSlot[] _prefix;
    private uint _prefixEpoch;
    private readonly LevelId[] _subLvlBuf = new LevelId[16];

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private uint OpenPrefix(uint env, ExprId domain, bool share, out LevelId level)
    {
        PrefixSlot[] slots = _prefix;
        uint at = ValueStore.StartHash(domain.Value, env) & (uint)(slots.Length - 1);
        ref PrefixSlot slot = ref slots[at];
        if (share && slot.Domain == domain.Value && slot.Parent == env && slot.Epoch == _prefixEpoch
            && (slot.Parameters == 0 || slot.Parameters == _currentUParamSetId
                || UParamSetIsSubset(slot.Parameters, _currentUParamSetId)))
        {
            // OpenLocal numbers the first binders by occurrences of the
            // same domain. Restore its input for the next binder too.
            uint depth = _depth;
            if (depth < OrdinalDepth) _binderDomains[depth] = slot.Value;
            _depth = depth + 1;
            level = slot.Level;
            uint child = slot.Child;
            _store.AdvanceFlatEnvChild(env, child);
            return child;
        }

        return OpenPrefixSlow(env, domain, share, at, out level);
    }

    // An entry is written whole, and only once its domain has been accepted.
    // Sessions end between declarations, never while a domain is checked.
    [MethodImpl(NativeCode.InlineOnlyThere)]
    private uint OpenPrefixSlow(uint env, ExprId domain, bool share, uint at, out LevelId level)
    {
        uint value = EvaluateDomain(domain, env, ValueStore.EmptySub, true);
        level = _outLevel;
        uint child = _store.EnvPush(env, OpenLocal(value));
        if (share && !_absentRead)
            _prefix[at] = new PrefixSlot
            {
                Epoch = _prefixEpoch, Parent = env, Domain = domain.Value, Value = value,
                Parameters = (_a[domain].Flags & ExprTraits.HasLevelParam) == 0 ? 0 : _currentUParamSetId,
                Level = level, Child = child
            };
        return child;
    }
#endif

    // Whether the level lists and substitutions of the store may outlive its values. They name
    // levels and level lists of the arenas and parameters of constants, so they go with the values
    // after a rollback, a withdrawal, a failed check, a direct query and a change of the arena.
    private bool _levelsStand;

    private void ResetSessionStore()
    {
        _comparisonFailed = false;
#if DIESIS_V5
        if (++_prefixEpoch == 0)
        {
            Array.Clear(_prefix);
            Array.Clear(_facts);
            _prefixEpoch = 1;
        }
#endif
#if DIESIS_V2
        ResetPrograms();
#if DIESIS_V5
        // Value and substitution ids can be reused even if the syntax
        // programs survive. Neither cache can cross a store reset. The other one tells
        // calls apart by their epochs, which is enough until those start again.
        if (_revWrapped)
        {
            Array.Clear(_revMemo);
            _revWrapped = false;
        }
        Array.Clear(_shifted);
        NextShapeEpoch();
        ClearClosedPrefixes();
        ClearRuleShapes();
#endif
#endif
        _store.ResetSession(SessionValueBudget, keepLevels: _levelsStand && (_owner.IsFork || _a.Epoch == _lastArenaEpoch));
        _levelsStand = true;
        DropScratchStores();
        ClearDirectLocalMaps();
        if (_copyValMemo.Count > 0)
        {
            _copyValMemo.Clear();
            _copyValMemo.TrimExcess(256);
        }
        if (_copyHeadMemo.Count > 0)
        {
            _copyHeadMemo.Clear();
            _copyHeadMemo.TrimExcess(256);
        }
        if (_copyEnvMemo.Count > 0)
        {
            _copyEnvMemo.Clear();
            _copyEnvMemo.TrimExcess(256);
        }
        if (_readbackMemo.Count > 0)
        {
            _readbackMemo.Clear();
            _readbackMemo.TrimExcess(256);
        }
#if DIESIS_V5
        _wideSupport.Reset();
#else
        if (_wideSupport.Count > 0)
        {
            _wideSupport.Clear();
            _wideSupport.TrimExcess(256);
        }
#endif
#if DIESIS_V5
        if (++_wide1Epoch == 0)
        {
            Array.Clear(_wide1Slots);
            _wide1Epoch = 1;
        }
#endif
        _uparamSets.Clear();
        _uparamSets.Add([]);
        if (_uparamSetIndex.Count > 0)
        {
            _uparamSetIndex.Clear();
            _uparamSetIndex.TrimExcess(64);
        }
#if DIESIS_V5
        _lastUParams = null;
        if (_uparamBitMap.Count > 0) _uparamBitMap.Clear();
        _uparamMasks[0] = 0;
#endif
        _propValPlus1 = 0;
        _natConstValPlus1 = 0;
        _stringConstValPlus1 = 0;
        _boolTrueValPlus1 = 0;
        _boolFalseValPlus1 = 0;
        _natZeroValPlus1 = 0;
        _natSuccValPlus1 = 0;
    }

    // Formatted here, so that checking a declaration keeps no room for a message.
    [System.Diagnostics.CodeAnalysis.DoesNotReturn]
    private static void ThrowNotProposition(NameId name)
        => throw new TypeCheckException($"The type of theorem #{name.Value} is not a proposition.");

    [System.Diagnostics.CodeAnalysis.DoesNotReturn]
    private static void ThrowAxiomWithValue(NameId name)
        => throw new TypeCheckException($"Axiom #{name.Value} has a value.");

    [System.Diagnostics.CodeAnalysis.DoesNotReturn]
    private static void ThrowDeclaredValue(NameId name)
        => throw new TypeCheckException($"The value of #{name.Value} does not have its declared type.");

    [System.Diagnostics.CodeAnalysis.DoesNotReturn]
    private static void ThrowNoValue(NameId name, ConstantKind kind)
        => throw new TypeCheckException($"#{name.Value} is a {kind} but has no value.");

    /// <summary>
    /// Checks an ordinary declaration (Axiom, Definition, Theorem, Opaque) against the
    /// current environment as of <paramref name="visibleBelow"/>.
    /// </summary>
    public void CheckDeclaration(
        ConstantKind kind,
        NameId name,
        NameId[] levelParams,
        ExprId type,
        ExprId? value,
        int order,
        int visibleBelow,
        uint builtinsMask,
        byte[]? checkState,
        byte readableState,
        CheckCancellation? cancellation,
        IResourceBudget? resourceBudget,
        NatOps? nat,
        StringOps? str,
        NameId natName,
        NameId stringName)
    {
        _failedBefore = false;
#if DIESIS_V5
        // Explicit limits keep the one traversal they are stated for.
        _openedLetProof = false;
        _openLetProofs = resourceBudget is null && _owner.FuelPerDeclaration == TypeChecker.NoLimit
            && _owner.MaxTraverseStepsPerDeclaration == TypeChecker.NoLimit;
#endif
        try
        {
            CheckDeclarationOnce(kind, name, levelParams, type, value, order, visibleBelow, builtinsMask, checkState, readableState, cancellation, resourceBudget, nat, str, natName, stringName);
            return;
        }
        // The failed check has ended its session, so the second one starts from nothing. A
        // comparison is not complete. So a refusal does not stand when one has failed for an
        // earlier declaration of the session: that failure, or what was stored because of it,
        // may have answered in this one.
#if DIESIS_V5
        catch (TypeCheckException) when (_openedLetProof || _failedBefore) { }
        finally { _openLetProofs = false; }
#else
        catch (TypeCheckException) when (_failedBefore) { }
#endif
        CheckDeclarationOnce(kind, name, levelParams, type, value, order, visibleBelow, builtinsMask, checkState, readableState, cancellation, resourceBudget, nat, str, natName, stringName);
    }

    // Whether a comparison had failed in this session before the declaration began.
    private bool _failedBefore;

    private void CheckDeclarationOnce(
        ConstantKind kind,
        NameId name,
        NameId[] levelParams,
        ExprId type,
        ExprId? value,
        int order,
        int visibleBelow,
        uint builtinsMask,
        byte[]? checkState,
        byte readableState,
        CheckCancellation? cancellation,
        IResourceBudget? resourceBudget,
        NatOps? nat,
        StringOps? str,
        NameId natName,
        NameId stringName)
    {
        PrepareSession(order, visibleBelow, builtinsMask, nat, str, natName, stringName);

        _visibleBelow = visibleBelow;
        _lookupsFrom++;
        if (!ReferenceEquals(_checkState, checkState)) _checkState = checkState;
        _readableState = readableState;
        if (!ReferenceEquals(_cancellation, cancellation)) _cancellation = cancellation;
        if (!ReferenceEquals(_resourceBudget, resourceBudget)) _resourceBudget = resourceBudget;
        // The ceiling comes first, as the fuel refreshes the limit from both.
        _maxTraverseSteps = _owner.MaxTraverseStepsPerDeclaration;
        _traverseSteps = 0;
#if DIESIS_V5
        _burnsCounted = _fuelBurned;
        _nextPoll = _cancellation is null ? long.MaxValue : _fuelBurned;
        _postponeAt = StepsBeforePostponed > long.MaxValue - _fuelBurned ? long.MaxValue : _fuelBurned + StepsBeforePostponed;
#endif
        _fuel = _owner.FuelPerDeclaration;
        _earlyStepsSpent = 0;
        _earlyDeadline = long.MaxValue;
        _eagerReduce = false;
        _depth = 0;
#if DIESIS_V5
        _chainTop = 0;
#endif
        _absentRead = _absentMet = false;
        _subtreeMaxOrder = -1;

        CheckNoDuplicateLevelParams(levelParams);
        if (!ReferenceEquals(_currentLevelParams, levelParams)) _currentLevelParams = levelParams;
        _currentUParamSetId = InternUParamSet(levelParams);
        _checkDeclaredLevels = true;

        bool outerMask = _proofArgumentsMasked;
        _proofArgumentsMasked = _owner.MaskProofArguments;
        bool ok = false;
        try
        {
            if (!_a.HasInternRoom)
                throw _a.CreateArenaCapacityException();

            // A sort can be inferred without reduction. Even a declaration
            // that takes no other steps must check cancellation and budgets.
            long startFuel = _fuelBurned;
            LevelId typeLevel;
            ExprId curT = type;
            ExprId curV = value.GetValueOrDefault();
            uint envId = ValueStore.EmptyEnv;
#if DIESIS_V5
            // Check a shared lambda/Pi domain once and open the same local for
            // both bodies. Keep the original traversal under explicit budgets.
            // A Pi is in Prop exactly when its codomain is, since imax u v = 0
            // iff v = 0. No other use here needs the level of the full type.
            if (value.HasValue && kind != ConstantKind.Axiom && _fuel == TypeChecker.NoLimit
                && _maxTraverseSteps == TypeChecker.NoLimit && resourceBudget is null
                && _a.Kind(curT) == ExprKind.ForallE)
            {
                Burn();
                bool share = _binderBase == 0;
                while (true)
                {
                    ref readonly Node pi = ref _a[curT];
                    if (pi.Tag != ExprKind.ForallE) break;
                    ref readonly Node lam = ref _a[curV];
                    if (lam.Tag != ExprKind.Lam || lam.A != pi.A) break;

                    CountTraverse();
                    envId = OpenPrefix(envId, new ExprId(pi.A), share, out _);
                    curV = new ExprId(lam.B);
                    curT = new ExprId(pi.B);
                }
            }

            // A fully peeled open application can reuse the graph child
            // just checked when forcing its value for the term check.
            int checkedChild = -1;
            ref readonly Node body = ref _a[curT];
            if (envId != ValueStore.EmptyEnv && body.Tag == ExprKind.App && body.LooseBVars != 0)
            {
                Burn();
#if DIESIS_V5
                uint ty = VerifyOpenAppDemand(curT, in body, envId, out checkedChild, out _);
#else
                uint ty = VerifyClosure(curT, in body, envId, ValueStore.EmptySub, out checkedChild, demand: true);
#endif
                uint sort = Whnf(ty);
                if (_store.Nodes[sort].Kind != ValKind.Sort)
                    throw new TypeCheckException("Expected a type.");
                typeLevel = new LevelId((int)_store.Nodes[sort].A);
            }
            else if (value.HasValue && kind != ConstantKind.Axiom
                && body.Tag == ExprKind.App && body.LooseBVars == 0)
            {
                uint ty = VerifyClosedApplication(curT, in body);
                uint sort = _store.Nodes[ty].Kind == ValKind.Sort ? ty : Whnf(ty);
                if (_store.Nodes[sort].Kind != ValKind.Sort)
                    throw new TypeCheckException("Expected a type.");
                typeLevel = new LevelId((int)_store.Nodes[sort].A);
            }
            else
#endif
                typeLevel = EnsureSort(curT, envId, ValueStore.EmptySub, checkMode: true);
            if (_fuelBurned == startFuel) Burn();
#if DIESIS_V5
            if (kind == ConstantKind.Theorem && typeLevel != LevelArena.Zero)
#else
            if (kind == ConstantKind.Theorem && !_lv.IsZero(_lv.Normalize(typeLevel, _levelStep)))
#endif
                ThrowNotProposition(name);

            if (value.HasValue)
            {
                if (kind == ConstantKind.Axiom)
                    ThrowAxiomWithValue(name);

                // Finish any remaining binders, checking nonidentical domains by conversion.
                while (true)
                {
                    ref readonly Node vn = ref _a[curV];
                    ref readonly Node tn = ref _a[curT];
                    if (vn.Tag != ExprKind.Lam || tn.Tag != ExprKind.ForallE) break;
                    CountTraverse();

                    ExprId lamDom = new ExprId(vn.A);
                    ExprId piDom = new ExprId(tn.A);
                    uint domVal;
                    if (lamDom == piDom)
                    {
                        domVal = Eval(piDom, envId, ValueStore.EmptySub);
                    }
                    else
                    {
                        EnsureSort(lamDom, envId, ValueStore.EmptySub, checkMode: true);
                        domVal = Eval(lamDom, envId, ValueStore.EmptySub);
                        uint piDomVal = Eval(piDom, envId, ValueStore.EmptySub);
                        if (domVal != piDomVal && !IsDefEq(domVal, piDomVal))
                            ThrowDeclaredValue(name);
                    }

                    uint loc = OpenLocal(domVal);
                    envId = _store.EnvPush(envId, loc);
                    curV = new ExprId(vn.B);
                    curT = new ExprId(tn.B);
                }

                uint remTypeVal =
#if DIESIS_V5
                    checkedChild >= 0 ? ForceApplication(checkedChild, curT, envId, ValueStore.EmptySub) :
#endif
                    Eval(curT, envId, ValueStore.EmptySub);
#if DIESIS_V5
                _checkedName = name;
                CheckTerm(curV, envId, ValueStore.EmptySub, remTypeVal, DeclaredValueMismatch);
#else
                CheckTerm(curV, envId, ValueStore.EmptySub, remTypeVal,
                    $"The value of #{name.Value} does not have its declared type.");
#endif
            }
            else if (kind is ConstantKind.Definition or ConstantKind.Theorem or ConstantKind.Opaque)
            {
                ThrowNoValue(name, kind);
            }

            CompareTraverseCeiling();
            ok = true;
        }
        finally
        {
            _proofArgumentsMasked = outerMask;
            _eagerReduce = false;
            _earlyDeadline = long.MaxValue;
            _depth = 0;
            _currentLevelParams = [];
            _currentUParamSetId = 0;
            if (_scratchPool.Count > 0)
                DropScratchStores();

            bool overBudget = _store.ValueCount >= SessionValueBudget
                || _store.EvalOpenExactCount >= SessionValueBudget
                || _store.InferCheckOpenExactCount >= SessionValueBudget;
            if (!ok) _levelsStand = false;
            if (!ok || _absentRead || overBudget)
            {
                _sessionDirty = true;
                if (overBudget || _store.ExceedsRetention(SessionValueBudget))
                    ResetSessionStore();
            }
            else
            {
                _lastOrder = order;
#if DIESIS_V5
                if (order > _latestOrder) _latestOrder = order;
#endif
                _lastBuiltinsMask = builtinsMask;
                _lastArenaEpoch = _a.Epoch;
            }
        }
    }

#if DIESIS_V5
    /// <summary>
    /// Checks that each closed term is a type, for a declaration of an inductive family, in the
    /// session the surrounding declarations share. The steps come from the caller's allowance.
    /// </summary>
    /// <remarks>
    /// The family admitted so far is in the environment, and nothing admitted later can change
    /// a type, a reduct or a positive equality found here. A negative one ends with this call.
    /// The caller decides and reports any failure itself, so a refusal here only ends the session.
    /// </remarks>
    public void CheckClosedTypes(
        ReadOnlySpan<ExprId> types,
        LevelId[]?[]? binderLevels,
        NameId[] levelParams,
        int order,
        uint builtinsMask,
        byte[]? checkState,
        byte readableState,
        CheckCancellation? cancellation,
        IResourceBudget? resourceBudget,
        NatOps? nat,
        StringOps? str,
        NameId natName,
        NameId stringName,
        ref long fuel)
    {
        // A generated motive can repeat a family level name. Let the
        // caller fall back before changing any state in the shared session.
        CheckNoDuplicateLevelParams(levelParams);
#if DIESIS_V5
        // A family without constructors has no constructor types. Taking a place in the run
        // for nothing would make the check of its recursor, at the same place, start a new one.
        if (types.IsEmpty)
        {
            if (!_a.HasInternRoom)
                throw _a.CreateArenaCapacityException();
            return;
        }
#endif
        PrepareSession(order, int.MaxValue, builtinsMask, nat, str, natName, stringName);

        _visibleBelow = int.MaxValue;
        _lookupsFrom++;
        _checkState = checkState;
        _readableState = readableState;
        _cancellation = cancellation;
        _resourceBudget = resourceBudget;
        // The ceiling comes first, as the fuel refreshes the limit from both.
        _maxTraverseSteps = _owner.MaxTraverseStepsPerDeclaration;
        _traverseSteps = 0;
#if DIESIS_V5
        _burnsCounted = _fuelBurned;
        _nextPoll = _cancellation is null ? long.MaxValue : _fuelBurned;
        _postponeAt = long.MaxValue;
#endif
        _fuel = fuel;
        _earlyStepsSpent = _owner.EarlyStepsSpent;
        _earlyDeadline = long.MaxValue;
        _eagerReduce = false;
        _depth = 0;
#if DIESIS_V5
        _chainTop = 0;
#endif
        _absentRead = _absentMet = false;
        _subtreeMaxOrder = -1;

        _currentLevelParams = levelParams;
        _currentUParamSetId = InternUParamSet(levelParams);
        _checkDeclaredLevels = true;

        bool outerMask = _proofArgumentsMasked;
        _proofArgumentsMasked = _owner.MaskProofArguments;
        bool ok = false;
        try
        {
            if (!_a.HasInternRoom)
                throw _a.CreateArenaCapacityException();
            bool share = resourceBudget is null && _binderBase == 0
                && _owner.FuelPerDeclaration == TypeChecker.NoLimit && _maxTraverseSteps == TypeChecker.NoLimit;
            for (int i = 0; i < types.Length; i++)
            {
                long startFuel = _fuelBurned;
                if (binderLevels is not null)
                    binderLevels[i] = TelescopeLevels(types[i], share, true);
                else if (share && _a.Kind(types[i]) == ExprKind.ForallE)
                    TelescopeLevels(types[i], true, false);
                else
                    EnsureSort(types[i], ValueStore.EmptyEnv, ValueStore.EmptySub, checkMode: true);
                if (_fuelBurned == startFuel) Burn();
            }
            CompareTraverseCeiling();
            ok = true;
        }
        finally
        {
            fuel = _fuel;
            _owner.EarlyStepsSpent = _earlyStepsSpent;
            _proofArgumentsMasked = outerMask;
            _eagerReduce = false;
            _earlyDeadline = long.MaxValue;
            _depth = 0;
            _currentLevelParams = [];
            _currentUParamSetId = 0;
            if (_scratchPool.Count > 0)
                DropScratchStores();

            bool overBudget = _store.ValueCount >= SessionValueBudget
                || _store.EvalOpenExactCount >= SessionValueBudget
                || _store.InferCheckOpenExactCount >= SessionValueBudget;
            if (!ok) _levelsStand = false;
            if (!ok || _absentRead || overBudget)
            {
                _sessionDirty = true;
                if (overBudget || _store.ExceedsRetention(SessionValueBudget))
                    ResetSessionStore();
            }
            else
            {
                _lastOrder = order;
#if DIESIS_V5
                if (order > _latestOrder) _latestOrder = order;
#endif
                _lastBuiltinsMask = builtinsMask;
                _lastArenaEpoch = _a.Epoch;
            }
        }
    }

    /// <summary>
    /// Checks that a closed term is a type, as <see cref="InferForall"/> does, and returns
    /// the universe of each domain written out at its head, outermost first.
    /// </summary>
    [MethodImpl(NativeCode.Inline)]
    private LevelId[] TelescopeLevels(ExprId type, bool share, bool collect)
    {
        int count = 0;
        if (collect)
            for (ExprId walk = type; _a.Kind(walk) == ExprKind.ForallE; walk = _a.BindingBody(walk))
                count++;

        LevelId[] levels = count == 0 ? [] : new LevelId[count];
        uint envId = ValueStore.EmptyEnv;
        ExprId cur = type;
        _depth = 0;
        try
        {
            int i = 0;
            while (_a.Kind(cur) == ExprKind.ForallE)
            {
                envId = OpenPrefix(envId, _a.BindingDomain(cur), share, out LevelId level);
                if (collect) levels[i++] = level;
                cur = _a.BindingBody(cur);
            }
            EnsureSort(cur, envId, ValueStore.EmptySub, checkMode: true);
        }
        finally { _depth = 0; }
        return levels;
    }

#endif
    private void PrepareSession(
        int order, int visibleBelow, uint builtinsMask, NatOps? nat, StringOps? str, NameId natName, NameId stringName)
    {
#if DIESIS_V5
        ClaimStack();
        SyncShapeLoaded();
        _lastRevAppMark = _revAppMark + RevAppsOfDeclaration;
        _store.ReleaseRetired();
        _retired.Release();
#endif
        long withdrawals = _env.Withdrawals;
        if (withdrawals != _lastWithdrawals)
        {
            BumpEnvCacheEpoch();
            _sessionDirty = true;
            _levelsStand = false;
            _lastWithdrawals = withdrawals;
        }

        // On the main arena, any rollback may reuse ExprIds for new terms, so cached ExprId keys
        // cannot survive a rollback. On a fork, the value checker only reads frozen parent nodes.
        // A check as of an earlier place is not by that a check on a fork: the checker that
        // admits makes such checks too, between rounds, on the main arena.
        bool arenaEpochOk = _owner.IsFork || _a.Epoch == _lastArenaEpoch;

        bool canContinue = SessionValueBudget > 0
            && !_sessionDirty
            && !_lastWasDirect
            && arenaEpochOk
#if DIESIS_V5
            && (order > _latestOrder || AnyPlace)
#else
            && order > _lastOrder
#endif
            && builtinsMask == _lastBuiltinsMask
            && _store.ValueCount < SessionValueBudget
            && _store.EvalOpenExactCount < SessionValueBudget
            && _store.InferCheckOpenExactCount < SessionValueBudget;

        if (!canContinue)
        {
            if (_lastWasDirect) _levelsStand = false;
            ResetSessionStore();
            _sessionDirty = false;
            _lastWasDirect = false;
            _lastOrder = -1;
#if DIESIS_V5
            _latestOrder = -1;
#endif
            _lastBuiltinsMask = builtinsMask;
            _lastArenaEpoch = _a.Epoch;
            if (SessionValueBudget > 0) RunsOfDeclarations++;
        }
        else
        {
#if DIESIS_V5
            _store.NextDeclaration(keepFailures: true);
#else
            _store.NextDeclaration();
#endif
            DeclarationsContinuingARun++;
        }
        _failedBefore = _comparisonFailed;

        // Nearly always the same as before, and storing a reference costs a call.
        if (!ReferenceEquals(_nat, nat)) _nat = nat;
        if (!ReferenceEquals(_str, str)) _str = str;
        _natName = natName;
        _stringName = stringName;
    }

    // ---- burn / stack / budget / cancellation ----------------------------

    // A step that only counts, for walking syntax, which ends by itself. What
    // applies a function burns or uses CountTraverse. Under a ceiling every
    // Burn compares the total, and CompareTraverseCeiling does before a check
    // reports success. The total never falls within a check, so the ceiling
    // declines the same checks.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private void CountStep()
#if DIESIS_V5
        => _traverseSteps++;
#else
        => CountTraverse();
#endif

    private void CompareTraverseCeiling()
    {
        if (_traverseSteps > _maxTraverseSteps) ThrowTraverseCeiling();
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private void CountTraverse()
    {
        if (++_traverseSteps > _maxTraverseSteps)
            ThrowTraverseCeiling();
    }

#if DIESIS_V5
    // Without NoInlining the JIT reads this body, sees it always throws and
    // marks each call no-return: callers keep nothing live across it.
    [System.Diagnostics.CodeAnalysis.DoesNotReturn]
#else
    [MethodImpl(MethodImplOptions.NoInlining)]
#endif
    private void ThrowTraverseCeiling()
        => throw new BudgetExceededException(
            $"The type checker reached the traversal ceiling set for this run, {_maxTraverseSteps:N0} nodes.");

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private void Burn()
    {
#if DIESIS_V5
        // Compare the stack address with the watermark in line, so a step
        // that has not gone deeper pays three instructions, not a call.
        EnsureStack();
#else
        if (!RuntimeHelpers.TryEnsureSufficientExecutionStack())
        {
            if (_earlyDeadline != long.MaxValue)
                throw EarlyAbandoned.Instance;
            throw new BudgetExceededException(
                "The type checker ran out of stack space: the recursion is too deep for this thread.");
        }

#endif
#if DIESIS_V5
        if (++_fuelBurned > _burnLimit) BurnAtLimit();
#else
        _fuelBurned++;
        _resourceBudget?.Check("type-check", _fuelBurned);
        if (--_fuel < 0)
            throw new BudgetExceededException("The type checker reached the step ceiling set for this run.");

        if (_cancellation is { Requested: true })
            throw new OperationCanceledException("The check was stopped: the run is being checked again single-threaded.");

        if (_fuelBurned > _earlyDeadline)
            throw EarlyAbandoned.Instance;

        if (++_traverseSteps > _maxTraverseSteps)
            ThrowTraverseCeiling();
#endif
    }

#if DIESIS_V5
    // A step that recurses only through calls that look at the stack themselves.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private void BurnOnly()
    {
        if (++_fuelBurned > _burnLimit) BurnAtLimit();
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private void EnsureStack()
    {
        Unsafe.SkipInit(out byte marker);
        nuint here = (nuint)Unsafe.ByteOffset(ref Unsafe.NullRef<byte>(), ref marker);
        if (here < _stackFloor) CheckStack(here);
    }

    // The same with a variable that the frame of the caller has anyway: a marker
    // of its own is one more word that every entry sets to zero.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private void EnsureStack(ref uint local)
    {
        nuint here = (nuint)Unsafe.ByteOffset(ref Unsafe.NullRef<uint>(), ref local);
        if (here < _stackFloor) CheckStack(here);
    }

    // On a descending stack, a successful probe covers the same depth or a
    // shallower one, for as long as the thread that made it runs the checker.
    // Keep the marker and runtime call in one fixed frame, independent
    // of caller locals, dynamic stack allocations and tier changes.
    private nuint _stackFloor = nuint.MaxValue;

    // The thread whose stack the watermark measured. Holding the thread
    // object keeps its identity from being reused by a later thread.
    private System.Threading.Thread? _stackThread;

    // Each entry into the checker confirms the thread. Another thread, or
    // the first entry, starts again from an unmeasured stack.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private void ClaimStack()
    {
        System.Threading.Thread current = System.Threading.Thread.CurrentThread;
        if (!ReferenceEquals(current, _stackThread))
        {
            _stackThread = current;
            _stackFloor = nuint.MaxValue;
        }
    }

    internal long StackChecksWithRuntime { get; private set; }

    [MethodImpl(MethodImplOptions.NoInlining | MethodImplOptions.AggressiveOptimization)]
    private void CheckStack(nuint here)
    {
        StackChecksWithRuntime++;
        if (!RuntimeHelpers.TryEnsureSufficientExecutionStack()) ThrowStackLimit();
        _stackFloor = here;
    }

    // The step just counted passed the nearer bound, or it is time to look
    // for a requested stop, or a resource budget or a traversal ceiling is
    // watching. Make every check of an ordinary step, in its order. A step
    // that fails an earlier check is no traversal.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private void BurnAtLimit()
    {
        _burnsCounted++;
        if (_fuelBurned > _boundLimit)
        {
            BurnAtBound();
            return;
        }

        // Most often it is only time to look. No bound is reached, and there is no budget and
        // no ceiling, with either of which every step would be past the bound.
        if (_cancellation is { Requested: true }) ThrowCancelled();
        if (_fuelBurned > _postponeAt) ThrowPostponed();
        _traverseSteps++;
        _nextPoll = _cancellation is null ? long.MaxValue : _fuelBurned + PollInterval - 1;
        _burnLimit = Math.Min(_boundLimit, _nextPoll);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private void BurnAtBound()
    {
        try
        {
            _resourceBudget?.Check("type-check", _fuelBurned);
        }
        catch
        {
            // A budget failure counts the attempted step but precedes
            // the charge against the caller's remaining allowance.
            _fuelGrantedAt++;
            throw;
        }
        if (_fuel < 0) ThrowFuelLimit();
        if (_cancellation is { Requested: true }) ThrowCancelled();
        if (_fuelBurned > _postponeAt) ThrowPostponed();
        if (_fuelBurned > _deadline) AbandonEarly();
        if (++_traverseSteps > _maxTraverseSteps) ThrowTraverseCeiling();
        _nextPoll = _cancellation is null ? long.MaxValue : _fuelBurned + PollInterval - 1;
        _burnLimit = Math.Min(_boundLimit, _nextPoll);
    }

    [System.Diagnostics.CodeAnalysis.DoesNotReturn]
    private static void ThrowPostponed() => throw new CheckPostponedException();

    [System.Diagnostics.CodeAnalysis.DoesNotReturn]
    private void ThrowStackLimit()
    {
        if (_earlyDeadline != long.MaxValue) throw EarlyAbandoned.Instance;
        throw new BudgetExceededException(
            "The type checker ran out of stack space: the recursion is too deep for this thread.");
    }

    // Failure messages are formatted here rather than at the throw site.
    // An interpolated message builds its handler in a stack local holding
    // references, and the JIT zeroes such a local in the prolog of every
    // call to the method that contains it, success path included.
    [System.Diagnostics.CodeAnalysis.DoesNotReturn]
    private static void ThrowArgumentType(int index)
        => throw new TypeCheckException($"Argument {index} has the wrong type.");

    [System.Diagnostics.CodeAnalysis.DoesNotReturn]
    private static void ThrowNotFunction(int index)
        => throw new TypeCheckException($"Applied a term of non-function type at argument {index}.");

    [System.Diagnostics.CodeAnalysis.DoesNotReturn]
    private static void ThrowNotInContext(uint fvarId)
        => throw new TypeCheckException($"Free variable {fvarId} is not in the local context.");

    [System.Diagnostics.CodeAnalysis.DoesNotReturn]
    private static void ThrowLooseBound(long index)
        => throw new TypeCheckException($"Loose bound variable #{index} reached inference; the term is not closed.");

    [System.Diagnostics.CodeAnalysis.DoesNotReturn]
    private static void ThrowCannotInferValue(ValKind kind)
        => throw new TypeCheckException($"Cannot infer the type of value kind {kind}.");

    [System.Diagnostics.CodeAnalysis.DoesNotReturn]
    private static void ThrowCannotEvaluate(ExprKind tag)
        => throw new TypeCheckException($"Cannot evaluate expression kind {tag}.");

    [System.Diagnostics.CodeAnalysis.DoesNotReturn]
    private static void ThrowReadbackValue(ValKind kind)
        => throw new InvalidOperationException($"Cannot read back value kind {kind}.");

    [System.Diagnostics.CodeAnalysis.DoesNotReturn]
    private static void ThrowNotForall(ValKind kind)
        => throw new InvalidOperationException($"Expected a Forall value, found {kind}.");

    [System.Diagnostics.CodeAnalysis.DoesNotReturn]
    private static void ThrowUndeclaredUniverse(NameId p)
        => throw new TypeCheckException($"Reference to undeclared universe parameter #{p.Value}.");

    [System.Diagnostics.CodeAnalysis.DoesNotReturn]
    private static void ThrowReadbackExpr(ExprKind tag)
        => throw new InvalidOperationException($"Cannot read back expression kind {tag}.");

    [System.Diagnostics.CodeAnalysis.DoesNotReturn]
    private static void ThrowFuelLimit()
        => throw new BudgetExceededException("The type checker reached the step ceiling set for this run.");

    [System.Diagnostics.CodeAnalysis.DoesNotReturn]
    private static void ThrowCancelled()
        => throw new OperationCanceledException("The check was stopped: the run is being checked again single-threaded.");

    [System.Diagnostics.CodeAnalysis.DoesNotReturn]
    private static void AbandonEarly() => throw EarlyAbandoned.Instance;
#endif

    // ---- constant lookup & visibility ------------------------------------

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private ConstantInfo? FindConstant(NameId name)
    {
        ConstantInfo? c = _env.Find(name);
        if (c is null || c.Order >= _visibleBelow)
        {
            _absentRead = _absentMet = true;
            return null;
        }

        if (_checkState is { } state && (uint)c.Order < (uint)state.Length && state[c.Order] > _readableState)
#if DIESIS_V5
            ThrowUnreadable(name);
#else
            throw new InvalidOperationException(
                $"Constant #{name.Value} is registered and has not been checked, and a check was about to read it.");

#endif
        if (c.Order > _subtreeMaxOrder) _subtreeMaxOrder = c.Order;
        return c;
    }

    // A judgment sets aside what the one around it has read so far, and puts it back when it
    // returns. An exception on its way to a catch passes by that. So every catch after which
    // the declaration goes on ends here, with a place at least as late as any read before.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private void ResumeAfterException(int latestRead)
    {
        if (latestRead > _subtreeMaxOrder) _subtreeMaxOrder = latestRead;
        if (_absentMet) _absentRead = true;
    }

    // After a failed inference. The place read before is not at hand: none can be later than this.
    private void ResumeAfterFailure() => ResumeAfterException(_visibleBelow - 1);

#if DIESIS_V5
    [System.Diagnostics.CodeAnalysis.DoesNotReturn]
    private static void ThrowUnreadable(NameId name)
        => throw new InvalidOperationException(
            $"Constant #{name.Value} is registered and has not been checked, and a check was about to read it.");
#endif

#if DIESIS_V5
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private ConstantInfo RequireConstant(NameId name)
    {
        ConstantInfo? found = FindConstant(name);
        if (found is null) ThrowUnknownConstant(name);
        return found;
    }

    [System.Diagnostics.CodeAnalysis.DoesNotReturn]
    private static void ThrowUnknownConstant(NameId name)
        => throw new TypeCheckException($"Unknown constant #{name.Value}.");
#else
    private ConstantInfo RequireConstant(NameId name)
        => FindConstant(name) ?? throw new TypeCheckException($"Unknown constant #{name.Value}.");
#endif

    internal ValueStore StoreForTesting => _store;

    internal void SetVisibilityForTesting(int visibleBelow)
    {
        _visibleBelow = visibleBelow;
        _lookupsFrom++;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal ConstructorMeta? FindVisibleConstructor(NameId ctorName)
    {
        ConstantInfo? c = FindConstant(ctorName);
        if (c is null || c.Kind != ConstantKind.Constructor) return null;
        ConstructorMeta? meta = _owner.FindConstructor(ctorName);
        if (meta is null || FindConstant(meta.InductiveName) is null) return null;
        return meta;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal RecursorMeta? FindVisibleRecursor(NameId recName)
    {
        ConstantInfo? c = FindConstant(recName);
        if (c is null || c.Kind != ConstantKind.Recursor) return null;
        RecursorMeta? meta = _owner.FindRecursor(recName);
        if (meta is null || FindConstant(meta.InductiveName) is null) return null;
        return meta;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal bool TryVisibleStructureConstructor(NameId inductiveName, out NameId ctorName)
    {
        if (FindConstant(inductiveName) is not { Kind: ConstantKind.Inductive }
            || !_owner.TryStructureConstructor(inductiveName, out ctorName)
            || FindConstant(ctorName) is null)
        {
            ctorName = default;
            return false;
        }
        return true;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal bool TryVisibleEtaStructureConstructor(NameId inductiveName, out NameId ctorName)
    {
        if (FindConstant(inductiveName) is not { Kind: ConstantKind.Inductive }
            || !_owner.TryEtaStructureConstructor(inductiveName, out ctorName)
            || FindConstant(ctorName) is null)
        {
            ctorName = default;
            return false;
        }
        return true;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal (int Major, int Function) VisibleQuotPositions(NameId name)
    {
        (int major, int fun) = _owner.QuotPositions(name);
        if (major < 0 || FindConstant(name) is null) return (-1, -1);
        return (major, fun);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal bool IsVisibleQuotMk(NameId name)
        => _owner.IsQuotMk(name) && FindConstant(name) is not null;

    // ---- universe parameter checking & set admission ---------------------

    private static void CheckNoDuplicateLevelParams(NameId[] levelParams)
    {
        for (int i = 0; i < levelParams.Length; i++)
            for (int j = i + 1; j < levelParams.Length; j++)
                if (levelParams[i] == levelParams[j])
                    throw new TypeCheckException("Duplicate universe parameter.");
    }

    private uint InternUParamSet(NameId[] levelParams)
    {
        if (levelParams.Length == 0) return 0;

#if DIESIS_V5
        // Most declarations have the parameters of the one before.
        if (_lastUParams is { } last && last.Length == levelParams.Length)
        {
            int i = 0;
            while (i < last.Length && i < levelParams.Length && last[i].Value == levelParams[i].Value) i++;
            if (i == last.Length) return _lastUParamSetId;
        }
#endif
        UParamSetKey key = UParamSetKey.From(levelParams);
        if (_uparamSetIndex.TryGetValue(key, out uint existingId))
        {
#if DIESIS_V5
            _lastUParamSetId = existingId;
            _lastUParams = _uparamSets[(int)existingId];
#endif
            return existingId;
        }

        var copy = (NameId[])levelParams.Clone();
        uint id = (uint)_uparamSets.Count;
        _uparamSets.Add(copy);
        _uparamSetIndex.Add(new UParamSetKey(copy, key.GetHashCode()), id);
#if DIESIS_V5
        ulong mask = 0;
        for (int i = 0; i < copy.Length; i++)
        {
            int raw = copy[i].Value;
            if (!_uparamBitMap.TryGetValue(raw, out int bit))
            {
                bit = _uparamBitMap.Count;
                if (bit < 63) _uparamBitMap.Add(raw, bit);
            }
            mask |= bit < 63 ? (1UL << bit) : UParamOverflowBit;
        }
        if ((int)id >= _uparamMasks.Length)
            Array.Resize(ref _uparamMasks, _uparamMasks.Length * 2);
        _uparamMasks[id] = mask;
        _lastUParamSetId = id;
        _lastUParams = copy;
#endif
        return id;
    }

#if DIESIS_V5
    // A cached judgment usually has no universe parameters or was found
    // under the current declaration's own set. For sets within the first
    // 63 distinct parameter names in a session, compare bitmasks in O(1).
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private bool UParamSetIsSubset(uint subSetId, uint superSetId)
    {
        if (subSetId == superSetId || subSetId == 0) return true;
        if (superSetId == 0) return false;
        ulong[] masks = _uparamMasks;
        ulong subMask = masks[subSetId];
        if ((subMask & UParamOverflowBit) == 0)
            return (subMask & ~masks[superSetId]) == 0;
        return NamesAreSubset(subSetId, superSetId);
    }

    private bool NamesAreSubset(uint subSetId, uint superSetId)
    {
#else
    private bool UParamSetIsSubset(uint subSetId, uint superSetId)
    {
        if (subSetId == 0) return true;
        if (subSetId == superSetId) return true;
        if (superSetId == 0) return false;

#endif
        NameId[] sub = _uparamSets[(int)subSetId];
        NameId[] sup = _uparamSets[(int)superSetId];
        if (sub.Length > sup.Length) return false;

        for (int i = 0; i < sub.Length; i++)
        {
            NameId p = sub[i];
            bool found = false;
            for (int j = 0; j < sup.Length; j++)
            {
                if (sup[j] == p) { found = true; break; }
            }
            if (!found) return false;
        }
        return true;
    }

#if DIESIS_V5
    private void CheckLevelDeclared(LevelId level)
    {
        while (true)
        {
            LevelKind kind = _lv.Inspect(level, out LevelTraits flags, out int a, out int b);
            if ((flags & LevelTraits.HasMVar) != 0)
                throw new TypeCheckException("A universe metavariable reached the kernel.");
            if (!_checkDeclaredLevels || (flags & LevelTraits.HasParam) == 0) return;
            if (kind == LevelKind.Param)
            {
                NameId[] declared = _currentLevelParams;
                for (int i = 0; i < declared.Length; i++)
                    if (declared[i].Value == a) return;
                ThrowUndeclaredUniverse(new NameId(a));
                return;
            }
            if (kind == LevelKind.Succ)
                level = new LevelId(a);
            else
            {
                int budget = 16;
                HashSet<int>? seen = null;
                CheckLevelDeclaredCompound(level, ref budget, ref seen);
                return;
            }
        }
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private void CheckLevelDeclaredCompound(LevelId level, ref int budget, ref HashSet<int>? seen)
    {
        while (true)
        {
            LevelKind kind = _lv.Inspect(level, out LevelTraits flags, out int a, out int b);
            if ((flags & LevelTraits.HasMVar) != 0)
                throw new TypeCheckException("A universe metavariable reached the kernel.");
            if (!_checkDeclaredLevels || (flags & LevelTraits.HasParam) == 0) return;
            if (kind == LevelKind.Param)
            {
                NameId[] declared = _currentLevelParams;
                for (int i = 0; i < declared.Length; i++)
                    if (declared[i].Value == a) return;
                ThrowUndeclaredUniverse(new NameId(a));
                return;
            }
            if (kind == LevelKind.Succ)
                level = new LevelId(a);
            else
            {
                if (seen is not null || --budget <= 0)
                {
                    CheckLevelDeclaredDeep(level, ref seen);
                    return;
                }
                // Only Max and IMax remain with a parameter and two children.
                if (a != b) CheckLevelDeclaredCompound(new LevelId(a), ref budget, ref seen);
                level = new LevelId(b);
            }
        }
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private void CheckLevelDeclaredDeep(LevelId root, ref HashSet<int>? seen)
    {
        seen ??= new HashSet<int>();
        if (!seen.Add(root.Value)) return;
        var stack = new Stack<LevelId>();
        stack.Push(root);
        NameId[] declared = _currentLevelParams;
        while (stack.Count > 0)
        {
            LevelId cur = stack.Pop();
            LevelKind kind = _lv.Inspect(cur, out LevelTraits flags, out int a, out int b);
            if ((flags & LevelTraits.HasMVar) != 0)
                throw new TypeCheckException("A universe metavariable reached the kernel.");
            if (!_checkDeclaredLevels || (flags & LevelTraits.HasParam) == 0) continue;
            if (kind == LevelKind.Param)
            {
                bool ok = false;
                for (int i = 0; i < declared.Length; i++)
                    if (declared[i].Value == a) { ok = true; break; }
                if (!ok) ThrowUndeclaredUniverse(new NameId(a));
            }
            else if (kind == LevelKind.Succ)
            {
                if (seen.Add(a)) stack.Push(new LevelId(a));
            }
            else
            {
                CountStep();
                if (seen.Add(b)) stack.Push(new LevelId(b));
                if (seen.Add(a)) stack.Push(new LevelId(a));
            }
        }
    }
#else
    private void CheckLevelDeclared(LevelId level)
    {
        LevelTraits flags = _lv.Flags(level);
        if ((flags & LevelTraits.HasMVar) != 0)
            throw new TypeCheckException("A universe metavariable reached the kernel.");
        if (!_checkDeclaredLevels || (flags & LevelTraits.HasParam) == 0) return;
        int budget = 16;
        HashSet<int>? seen = null;
        CheckLevelDeclaredCore(level, ref budget, ref seen);
    }

    private void CheckLevelDeclaredCore(LevelId level, ref int budget, ref HashSet<int>? seen)
    {
        while (true)
        {
            switch (_lv.Kind(level))
            {
                case LevelKind.Zero:
                    return;
                case LevelKind.Succ:
                    level = _lv.ChildA(level);
                    continue;
                case LevelKind.Max:
                case LevelKind.IMax:
                {
                    if (seen is not null || --budget <= 0)
                    {
                        CheckLevelDeclaredDeep(level, ref seen);
                        return;
                    }
                    LevelId ca = _lv.ChildA(level), cb = _lv.ChildB(level);
                    if (ca != cb) CheckLevelDeclaredCore(ca, ref budget, ref seen);
                    level = cb;
                    continue;
                }
                case LevelKind.Param:
                {
                    NameId p = _lv.ParamName(level);
                    NameId[] declared = _currentLevelParams;
                    for (int i = 0; i < declared.Length; i++)
                        if (declared[i] == p) return;
                    throw new TypeCheckException($"Reference to undeclared universe parameter #{p.Value}.");
                }
                case LevelKind.MVar:
                    throw new TypeCheckException("A universe metavariable reached the kernel.");
                default:
                    return;
            }
        }
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private void CheckLevelDeclaredDeep(LevelId root, ref HashSet<int>? seen)
    {
        seen ??= new HashSet<int>();
        if (!seen.Add(root.Value)) return;
        var stack = new Stack<LevelId>();
        stack.Push(root);
        NameId[] declared = _currentLevelParams;
        while (stack.Count > 0)
        {
            LevelId cur = stack.Pop();
            LevelTraits flags = _lv.Flags(cur);
            if ((flags & LevelTraits.HasMVar) != 0)
                throw new TypeCheckException("A universe metavariable reached the kernel.");
            if (!_checkDeclaredLevels || (flags & LevelTraits.HasParam) == 0) continue;
            switch (_lv.Kind(cur))
            {
                case LevelKind.Succ:
                {
                    LevelId ca = _lv.ChildA(cur);
                    if (seen.Add(ca.Value)) stack.Push(ca);
                    break;
                }
                case LevelKind.Max:
                case LevelKind.IMax:
                {
                    CountStep();
                    LevelId ca = _lv.ChildA(cur), cb = _lv.ChildB(cur);
                    if (seen.Add(cb.Value)) stack.Push(cb);
                    if (seen.Add(ca.Value)) stack.Push(ca);
                    break;
                }
                case LevelKind.Param:
                {
                    NameId p = _lv.ParamName(cur);
                    bool ok = false;
                    for (int i = 0; i < declared.Length; i++)
                        if (declared[i] == p) { ok = true; break; }
                    if (!ok) throw new TypeCheckException($"Reference to undeclared universe parameter #{p.Value}.");
                    break;
                }
                case LevelKind.MVar:
                    throw new TypeCheckException("A universe metavariable reached the kernel.");
            }
        }
    }

#endif

    // ---- common value helpers --------------------------------------------

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private uint PropVal()
    {
        uint c = _propValPlus1;
        if (c != 0) return c - 1;
        uint v = MkSort(LevelArena.Zero);
        _propValPlus1 = v + 1;
        return v;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private uint NatConstVal()
    {
        uint c = _natConstValPlus1;
        if (c != 0) return c - 1;
        uint v = _store.MkConst(_natName, ValueStore.EmptyLevelList);
        _natConstValPlus1 = v + 1;
        return v;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private uint StringConstVal()
    {
        uint c = _stringConstValPlus1;
        if (c != 0) return c - 1;
        uint v = _store.MkConst(_stringName, ValueStore.EmptyLevelList);
        _stringConstValPlus1 = v + 1;
        return v;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private uint BoolVal(bool b)
    {
        if (b)
        {
            uint c = _boolTrueValPlus1;
            if (c != 0) return c - 1;
            uint v = _store.MkConst(_nat!.BoolTrue, ValueStore.EmptyLevelList);
            _boolTrueValPlus1 = v + 1;
            return v;
        }
        else
        {
            uint c = _boolFalseValPlus1;
            if (c != 0) return c - 1;
            uint v = _store.MkConst(_nat!.BoolFalse, ValueStore.EmptyLevelList);
            _boolFalseValPlus1 = v + 1;
            return v;
        }
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private uint NatZeroVal()
    {
        uint c = _natZeroValPlus1;
        if (c != 0) return c - 1;
        uint v = _store.MkConst(_nat!.Zero, ValueStore.EmptyLevelList);
        _natZeroValPlus1 = v + 1;
        return v;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private uint NatSuccVal()
    {
        uint c = _natSuccValPlus1;
        if (c != 0) return c - 1;
        uint v = _store.MkConst(_nat!.Succ, ValueStore.EmptyLevelList);
        _natSuccValPlus1 = v + 1;
        return v;
    }

    // ---- proof-argument mask & statically-not-proof ----------------------

    internal ulong ProofArgumentMaskOf(NameId name)
    {
        ConstantInfo? c = FindConstant(name);
        if (c is null) return 0;

#if DIESIS_V5
        return VisibleProofMask(c);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private ulong VisibleProofMask(ConstantInfo c)
    {
        int raw = c.Name.Value;
        uint slotIdx = (uint)raw & EnvConstCacheMask;
        ref ProofArgMaskSlot s = ref _proofArgMaskSlots[slotIdx];
        if (s.Epoch == _envCacheEpoch && s.NameRaw == raw)
            return s.Mask;
        return VisibleProofMaskSlow(c, raw, slotIdx);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private ulong VisibleProofMaskSlow(ConstantInfo c, int raw, uint slotIdx)
    {
        ulong mask = _owner.ProofArgumentMask(c.Type);
        ref ProofArgMaskSlot s = ref _proofArgMaskSlots[slotIdx];
        s.Epoch = _envCacheEpoch;
        s.NameRaw = raw;
        s.Mask = mask;
        return mask;
    }
#else
        int raw = name.Value;
        uint slotIdx = ValueStore.Mix((uint)raw) & EnvConstCacheMask;
        ref ProofArgMaskSlot s = ref _proofArgMaskSlots[slotIdx];
        if (s.Epoch == _envCacheEpoch && s.NameRaw == raw)
            return s.Mask;
#if DIESIS_V5
        return VisibleProofMaskMiss(c, raw, slotIdx);
    }

    // Nearly every request hits the slot above. Compute a miss in a frame of
    // its own, so the hit saves and restores no callee-saved registers.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private ulong VisibleProofMaskMiss(ConstantInfo c, int raw, uint slotIdx)
    {
        ulong mask = _owner.ProofArgumentMask(c.Type);
        ref ProofArgMaskSlot s = ref _proofArgMaskSlots[slotIdx];
#else

        ulong mask = _owner.ProofArgumentMask(c.Type);
#endif
        s.Epoch = _envCacheEpoch;
        s.NameRaw = raw;
        s.Mask = mask;
        return mask;
    }
#endif

    /// <summary>
    /// Conservative syntactic check: returns true only when <paramref name="valId"/> is
    /// guaranteed NOT to inhabit a proposition (Prop), so proof irrelevance can be skipped
    /// without calling <c>TypeOf</c>.
    /// </summary>
#if DIESIS_V5
    private bool StaticallyNotProof(uint valId, out ConstantInfo? info)
    {
        info = null;
#else
    private bool StaticallyNotProof(uint valId)
    {
#endif
        ref readonly ValNode n = ref _store.Nodes[valId];
        switch (n.Kind)
        {
            case ValKind.Sort:
            case ValKind.Forall:
            case ValKind.ForallConst:
            case ValKind.ForallLam:
            case ValKind.LitNatSmall:
            case ValKind.LitRef:
                return true;

            case ValKind.NeuLocal:
                return TypeValIsStaticallyNotProp(n.B);

            case ValKind.NeuConst:
#if DIESIS_V5
                info = FindConstant(new NameId((int)n.A));
                return info is not null && VisibleNotProof(info, 0);
#else
                return ConstStaticallyNotProof(new NameId((int)n.A), 0);
#endif

            case ValKind.NeuApp:
            {
                ref readonly ValNode hn = ref _store.Nodes[n.A];
                if (hn.Kind == ValKind.NeuConst)
#if DIESIS_V5
                {
                    info = FindConstant(new NameId((int)hn.A));
                    return info is not null && ConstAppStaticallyNotProofWithInfo(info, in n);
                }
                if (hn.Kind == ValKind.NeuLocal && hn.B != ValueStore.DummyVal)
                    return TypeValIsStaticallyNotProp(hn.B);
#else
                    return ConstStaticallyNotProof(new NameId((int)hn.A), (int)n.C);
#endif
                return false;
            }

            default:
                return false;
        }
    }

    /// <summary>
    /// Returns true only when <paramref name="typeVal"/> is guaranteed to inhabit a universe
    /// strictly above <c>Prop</c> (<c>Sort (Succ _)</c>), so any inhabitant of it is not a proof.
    /// </summary>
    internal bool TypeValIsStaticallyNotProp(uint typeVal)
    {
        uint cur = typeVal;
        // Each ForallConst points to its already allocated codomain. The
        // descent is finite even when the type is a long chain of arrows.
        while (true)
        {
            ref readonly ValNode n = ref _store.Nodes[cur];
            switch (n.Kind)
            {
                case ValKind.Sort:
                    return true;

                case ValKind.ForallConst:
                    cur = n.B;
                    continue;

                case ValKind.Forall:
                {
                    ExprId body = new ExprId(n.A);
                    while (_a.Kind(body) == ExprKind.ForallE)
                        body = _a.BindingBody(body);
#if DIESIS_V5
                    return _a.Kind(body) == ExprKind.Sort || ExprIsTypeInductive(body);
#else
                    return _a.Kind(body) == ExprKind.Sort;
#endif
                }

                case ValKind.NeuConst:
                    return InductiveFamilyIsType(new NameId((int)n.A), 0);

                case ValKind.NeuApp:
                {
                    ref readonly ValNode hn = ref _store.Nodes[n.A];
                    if (hn.Kind == ValKind.NeuConst)
                        return InductiveFamilyIsType(new NameId((int)hn.A), (int)n.C);
#if DIESIS_V5
                    if (hn.Kind == ValKind.NeuLocal && hn.B != ValueStore.DummyVal)
                        return EndsInPositiveSort(hn.B, n.C);
#endif
                    return false;
                }

#if DIESIS_V5
                // A bound type such as `M : Type u`. Its own type says which universe it is in.
                case ValKind.NeuLocal when n.B != ValueStore.DummyVal:
                    return EndsInPositiveSort(n.B, 0);
#endif

                default:
                    return false;
            }
        }
    }

#if DIESIS_V5
    /// <summary>
    /// Whether <paramref name="type"/> is visibly <paramref name="binders"/> binders followed
    /// by a sort that is positive at every assignment of its parameters. Applying a value of
    /// that type to as many arguments gives a type whose inhabitants are never proofs.
    /// </summary>
    private bool EndsInPositiveSort(uint type, uint binders)
    {
        ref ValNode nodes = ref System.Runtime.InteropServices.MemoryMarshal.GetArrayDataReference(_store.Nodes);
        while (true)
        {
            ref readonly ValNode n = ref Unsafe.Add(ref nodes, (nuint)type);
            if (n.Kind == ValKind.Sort)
                return binders == 0 && _lv.IsAlwaysPositive(new LevelId((int)n.A));
            if (binders == 0) return false;
            if (n.Kind == ValKind.ForallConst)
            {
                type = n.B;
                binders--;
                continue;
            }

            if (n.Kind != ValKind.Forall) return false;
            // Positivity survives the pending universe substitution, so the syntax decides.
            ExprId body = new ExprId(n.A);
            while (--binders != 0)
            {
                if (_a.Kind(body) != ExprKind.ForallE) return false;
                body = _a.BindingBody(body);
            }

            return _a.Kind(body) == ExprKind.Sort && _lv.IsAlwaysPositive(_a.SortLevel(body));
        }
    }

    private bool ExprIsTypeInductive(ExprId cur)
    {
        int retArgs = 0;
        ExprId retHead = cur;
        while (_a.Kind(retHead) == ExprKind.App)
        {
            retHead = _a.AppFn(retHead);
            retArgs++;
        }
        return _a.Kind(retHead) == ExprKind.Const && InductiveFamilyIsType(_a.ConstName(retHead), retArgs);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private bool ConstAppStaticallyNotProofWithInfo(ConstantInfo c, in ValNode app)
    {
        int raw = c.Name.Value;
        ref readonly NotProofSlot s = ref _notProofSlots[(uint)raw & EnvConstCacheMask];
        if (s.Epoch != _envCacheEpoch || s.NameRaw != raw)
            s = ref LookupNotProofSlot(c);
        int argCount = (int)app.C;
        if (s.MaxArity >= 0) return argCount <= s.MaxArity;
        int retIdx = s.ReturnArgIndex;
        if (retIdx >= 0 && retIdx < argCount && argCount <= s.Binders)
            return TypeValIsStaticallyNotProp(Unsafe.Add(ref System.Runtime.InteropServices.MemoryMarshal.GetArrayDataReference(_store.SpinePool), (nint)(app.B + (uint)retIdx)));
        return false;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private ref readonly NotProofSlot LookupNotProofSlot(ConstantInfo c)
    {
        int raw = c.Name.Value;
        uint slotIdx = (uint)raw & EnvConstCacheMask;
        ref NotProofSlot s = ref _notProofSlots[slotIdx];
        if (s.Epoch == _envCacheEpoch && s.NameRaw == raw)
            return ref s;
        return ref FillNotProofSlot(c, raw, slotIdx);
    }

    // Nearly every lookup hits. Fill a miss in a frame of its own, so a hit
    // saves no registers and clears none of the locals the analysis needs.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private ref readonly NotProofSlot FillNotProofSlot(ConstantInfo c, int raw, uint slotIdx)
    {
        bool notProof = ComputeConstStaticallyNotProof(c, out int maxArity, out short retArg, out short binders);
        ref NotProofSlot s = ref _notProofSlots[slotIdx];
        s.Epoch = _envCacheEpoch;
        s.NameRaw = raw;
        s.MaxArity = notProof ? maxArity : -1;
        s.ReturnArgIndex = retArg;
        s.Binders = binders;
        return ref s;
    }
#endif

    /// <summary>
    /// Returns true only when <paramref name="name"/> is a constant whose declared type after
    /// exactly <paramref name="argCount"/> arguments is a sort whose level is strictly positive
    /// under every substitution. Unfolding the constant keeps the type of the application, so
    /// V5 accepts every kind of constant. Earlier profiles only accept an <c>Inductive</c>.
    /// </summary>
    private bool InductiveFamilyIsType(NameId name, int argCount)
    {
        ConstantInfo? indInfo = FindConstant(name);
#if DIESIS_V5
        if (indInfo is null) return false;
        // The visible declaration fixes both the telescope and the result sort.
        // A non-positive result must always fall back to the proof check.
        ref FamilySlot slot = ref _familySlots[name.Value & (_familySlots.Length - 1)];
        if (slot.Epoch == _envCacheEpoch && slot.Name == name) return slot.DataArity >= 0 && slot.DataArity == argCount;
        int arity = DataArity(indInfo);
        slot = new FamilySlot(_envCacheEpoch, name, arity);
        return arity >= 0 && arity == argCount;
    }

    private readonly record struct FamilySlot(uint Epoch, NameId Name, int DataArity);
    private readonly FamilySlot[] _familySlots = LargePages.NewArray<FamilySlot>(4096);

    private int DataArity(ConstantInfo indInfo)
    {
        ExprId cur = indInfo.Type;
        int binders = 0;
        while (_a.Kind(cur) == ExprKind.ForallE)
        {
            cur = _a.BindingBody(cur);
            binders++;
        }
        return _a.Kind(cur) == ExprKind.Sort && _lv.IsAlwaysPositive(_a.SortLevel(cur)) ? binders : -1;
#else
        if (indInfo is null || indInfo.Kind != ConstantKind.Inductive) return false;
        ExprId cur = indInfo.Type;
        int binders = 0;
        while (_a.Kind(cur) == ExprKind.ForallE)
        {
            cur = _a.BindingBody(cur);
            binders++;
        }
        return binders == argCount
            && _a.Kind(cur) == ExprKind.Sort
            && _lv.Kind(_a.SortLevel(cur)) == LevelKind.Succ;
#endif
    }

    internal bool ConstStaticallyNotProof(NameId name, int argCount)
    {
        ConstantInfo? c = FindConstant(name);
        if (c is null) return false;

#if DIESIS_V5
        return VisibleNotProof(c, argCount);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private bool VisibleNotProof(ConstantInfo c, int argCount)
    {
        int raw = c.Name.Value;
        ref readonly NotProofSlot s = ref _notProofSlots[(uint)raw & EnvConstCacheMask];
        if (s.Epoch == _envCacheEpoch && s.NameRaw == raw)
            return s.MaxArity >= 0 && argCount <= s.MaxArity;
        ref readonly NotProofSlot computed = ref LookupNotProofSlot(c);
        return computed.MaxArity >= 0 && argCount <= computed.MaxArity;
    }

    private bool ComputeConstStaticallyNotProof(ConstantInfo c, out int maxArity, out short returnArgIndex, out short totalBinders)
    {
        maxArity = 0;
        returnArgIndex = -1;
        totalBinders = 0;
        ExprId cur = c.Type;
        int binders = 0;
        while (_a.Kind(cur) == ExprKind.ForallE)
        {
            cur = _a.BindingBody(cur);
            binders++;
        }

        // Case 1: Type former or proposition former ending directly in ANY `Sort u` (including
        // `Sort 0` = `Prop`). For any n <= binders, the type of `c a1 .. an` is `∀ .., Sort u`,
        // whose own type is `Sort (IMax(..., Succ u))` = strictly positive — so `c a1 .. an` is
        // a type or proposition (or family thereof), NEVER a proof.
        if (_a.Kind(cur) == ExprKind.Sort)
        {
            maxArity = binders;
            return true;
        }

        // Case 2: Any constant (constructor, definition, projection, axiom) whose declared return
        // type is a fully-applied constant whose own type ends in a sort that is never zero.
        // Unfolding preserves the sort of the return type, so it is never a proposition, and for
        // any partial application (n <= binders) IMax(..., Succ _) is still strictly positive.
        if (ExprIsTypeInductive(cur))
        {
            maxArity = binders;
            return true;
        }

        // Case 3: Polymorphic return type directly naming one of the constant's parameters.
        ref readonly Node ret = ref _a[cur];
        if (ret.Tag == ExprKind.BVar && ret.A < (uint)binders && binders <= short.MaxValue)
        {
            returnArgIndex = (short)(binders - 1 - (int)ret.A);
            totalBinders = (short)binders;
        }

        return false;
    }
#else
        int raw = name.Value;
        uint slotIdx = ValueStore.Mix((uint)raw) & EnvConstCacheMask;
        ref NotProofSlot s = ref _notProofSlots[slotIdx];
        if (s.Epoch == _envCacheEpoch && s.NameRaw == raw)
            return s.MaxArity >= 0 && argCount <= s.MaxArity;

        bool notProof = ComputeConstStaticallyNotProof(c, out int maxArity);
        s.Epoch = _envCacheEpoch;
        s.NameRaw = raw;
        s.MaxArity = notProof ? maxArity : -1;
        return notProof && argCount <= maxArity;
    }

    private bool ComputeConstStaticallyNotProof(ConstantInfo c, out int maxArity)
    {
        maxArity = 0;
        ExprId cur = c.Type;
        int binders = 0;
        while (_a.Kind(cur) == ExprKind.ForallE)
        {
            cur = _a.BindingBody(cur);
            binders++;
        }

        // Case 1: Type former or proposition former ending directly in ANY `Sort u` (including
        // `Sort 0` = `Prop`). For any n <= binders, the type of `c a1 .. an` is `∀ .., Sort u`,
        // whose own type is `Sort (IMax(..., Succ u))` = strictly positive — so `c a1 .. an` is
        // a type or proposition (or family thereof), NEVER a proof.
        if (_a.Kind(cur) == ExprKind.Sort)
        {
            maxArity = binders;
            return true;
        }

        // Case 2: Any constant (constructor, definition, projection, axiom) whose declared return
        // type is a fully-applied Inductive family whose own type ends in `Sort (Succ _)`.
        // Because an Inductive never unfolds, the return type can never reduce to Prop, and for
        // any partial application (n <= binders) IMax(..., Succ _) is still strictly positive.
        int retArgs = 0;
        ExprId retHead = cur;
        while (_a.Kind(retHead) == ExprKind.App)
        {
            retHead = _a.AppFn(retHead);
            retArgs++;
        }
        if (_a.Kind(retHead) == ExprKind.Const && InductiveFamilyIsType(_a.ConstName(retHead), retArgs))
        {
            maxArity = binders;
            return true;
        }

        return false;
    }
#endif
}
