using System;
using System.Collections.Generic;
using System.Runtime.CompilerServices;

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
    private uint _lastBuiltinsMask = uint.MaxValue;
    private long _lastWithdrawals = -1;
    private int _lastArenaEpoch = -1;
    private bool _absentRead;
    private bool _sessionDirty = true;

    // Declaration state
    private int _visibleBelow = int.MaxValue;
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
    // the limit is then below every count. Assign the budget before the fuel.
    private long _fuelGranted;
    private long _fuelGrantedAt;
    private long _deadline = long.MaxValue;
    private long _burnLimit;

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
            _deadline = value;
            RefreshBurnLimit();
        }
    }

    private void RefreshBurnLimit()
    {
        // The last count the allowance covers. It never passes long.MaxValue.
        long covered = _fuelGranted > long.MaxValue - _fuelGrantedAt
            ? long.MaxValue
            : _fuelGrantedAt + _fuelGranted;
        _burnLimit = _resourceBudget is not null ? long.MinValue : Math.Min(covered, _deadline);
    }
#else
    private long _fuel;
#endif
    private long _fuelBurned;
    private long _traverseSteps;
    private long _maxTraverseSteps = TypeChecker.NoLimit;
    private long _earlyStepsSpent;
#if !DIESIS_V5
    private long _earlyDeadline = long.MaxValue;
#endif
    private bool _eagerReduce;
    private bool _proofArgumentsMasked;
    private uint _depth;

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
            if (index >= _binderDomains.Length)
                Array.Resize(ref _binderDomains, checked(_binderDomains.Length * 2));
            _binderDomains[index] = domain;
            depth = (uint)_binderDomains.AsSpan(_binderBase, (int)depth).Count(domain);
        }
        return _store.GetOrCreateCanonicalLocal(depth, domain);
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

    // Fixed direct-mapped per-constant caches (O(1) epoch-invalidated on withdrawal/env change;
    // gated by FindConstant visibility check before every lookup).
    private struct NotProofSlot
    {
        public uint Epoch;
        public int NameRaw;
        public int MaxArity; // -1 when the constant might be a proof
    }

    private struct ProofArgMaskSlot
    {
        public uint Epoch;
        public int NameRaw;
        public ulong Mask;
    }

    private const int EnvConstCacheMask = (1 << 12) - 1; // 4,096 slots (~112 KiB total per worker)
    private readonly NotProofSlot[] _notProofSlots = new NotProofSlot[EnvConstCacheMask + 1];
    private readonly ProofArgMaskSlot[] _proofArgMaskSlots = new ProofArgMaskSlot[EnvConstCacheMask + 1];
    private uint _envCacheEpoch = 1;

    // Snapshot of validated built-in ops as of the current declaration's order
    private NatOps? _nat;
    private StringOps? _str;
    private NameId _natName = NameId.Anonymous;
    private NameId _stringName = NameId.Anonymous;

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
#if DIESIS_V5
        // An exact key for reusing a result outside its original call.
        // A substitution id is an array index, so uint.MaxValue is free.
        public uint First, Last, Sub;
#endif
    }

    private const int RevMemoMask = 255;
    private readonly RevMemoSlot[] _revMemo = new RevMemoSlot[RevMemoMask + 1];
    private uint _revEpoch;

    // Counters forwarded to owner for reporting
    public long FuelBurned => _fuelBurned;
    public long TraverseStepsThisDeclaration => _traverseSteps;
    public long ProofIrrelevanceChecks { get; private set; }
    public long SameHeadArgumentChecks { get; private set; }
    public long SameHeadArgumentsEqual { get; private set; }
    public long SameHeadArgumentsAbandoned { get; private set; }
    public long ProofArgumentsNotCompared { get; private set; }
    public long RunsOfDeclarations { get; private set; }
    public long DeclarationsContinuingARun { get; private set; }
    private int _evalDepth;

    private sealed class EarlyAbandoned : Exception
    {
        public static readonly EarlyAbandoned Instance = new();
        private EarlyAbandoned() : base("Early argument comparison abandoned.") { }
    }

    public ValueChecker(
        TypeChecker owner,
        Env env,
        ExprArena arena,
        LevelArena levels,
        ValueStore? reuseStore = null,
        int maxValues = 0)
    {
        _owner = owner;
        _env = env;
        _a = arena;
        _lv = levels;
        _store = reuseStore ?? new ValueStore(maxValues: maxValues);
        _maxValues = maxValues;
        _levelStep = Burn;
    }

    internal ValueStore DetachStore()
    {
        _sessionDirty = true;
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
    }

    /// <summary>Forces a fresh session on the next declaration (e.g. after withdrawal or inductive admission).</summary>
    public void InvalidateSession()
    {
        _sessionDirty = true;
    }

    public void InvalidateEnvironmentCaches()
    {
        BumpEnvCacheEpoch();
#if DIESIS_V5
        ClearRuleShapes();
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
        }
    }

    internal void TrimIfOversized()
    {
        _scratchPool.Clear();
        if (_sessionDirty || _store.ExceedsRetention(SessionValueBudget))
        {
            ResetSessionStore();
            _sessionDirty = true;
        }
    }

    private void ResetSessionStore()
    {
#if DIESIS_V2
        ResetPrograms();
#if DIESIS_V5
        // Value and substitution ids can be reused even if the syntax
        // programs survive. Neither cache can cross a store reset.
        Array.Clear(_revMemo);
        Array.Clear(_shifted);
        ClearRuleShapes();
#endif
#endif
        _store.ResetSession(SessionValueBudget);
        _scratchPool.Clear();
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
        if (_wideSupport.Count > 0)
        {
            _wideSupport.Clear();
            _wideSupport.TrimExcess(256);
        }
        _uparamSets.Clear();
        _uparamSets.Add([]);
        if (_uparamSetIndex.Count > 0)
        {
            _uparamSetIndex.Clear();
            _uparamSetIndex.TrimExcess(64);
        }
        _propValPlus1 = 0;
        _natConstValPlus1 = 0;
        _stringConstValPlus1 = 0;
        _boolTrueValPlus1 = 0;
        _boolFalseValPlus1 = 0;
        _natZeroValPlus1 = 0;
        _natSuccValPlus1 = 0;
    }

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
        PrepareSession(order, visibleBelow, builtinsMask, nat, str, natName, stringName);

        _visibleBelow = visibleBelow;
        _checkState = checkState;
        _readableState = readableState;
        _cancellation = cancellation;
        _resourceBudget = resourceBudget;
        _fuel = _owner.FuelPerDeclaration;
        _traverseSteps = 0;
        _maxTraverseSteps = _owner.MaxTraverseStepsPerDeclaration;
        _earlyStepsSpent = 0;
        _earlyDeadline = long.MaxValue;
        _eagerReduce = false;
        _depth = 0;
        _absentRead = false;
        _subtreeMaxOrder = -1;

        CheckNoDuplicateLevelParams(levelParams);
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

            // A sort can be inferred without reduction. Even a declaration
            // that takes no other steps must check cancellation and budgets.
            long startFuel = _fuelBurned;
            LevelId typeLevel = EnsureSort(type, ValueStore.EmptyEnv, ValueStore.EmptySub, checkMode: true);
            if (_fuelBurned == startFuel) Burn();
            if (kind == ConstantKind.Theorem && !_lv.IsZero(_lv.Normalize(typeLevel, _levelStep)))
                throw new TypeCheckException($"The type of theorem #{name.Value} is not a proposition.");

            if (value is { } v)
            {
                if (kind == ConstantKind.Axiom)
                    throw new TypeCheckException($"Axiom #{name.Value} has a value.");

                // Jointly peel leading Lam/ForallE binders. Because EnsureSort(type) already
                // verified every ForallE domain in type, a Lam domain equal to the corresponding
                // Pi domain needs neither re-checking nor a DefEq comparison.
                ExprId curV = v;
                ExprId curT = type;
                uint envId = ValueStore.EmptyEnv;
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
                            throw new TypeCheckException($"The value of #{name.Value} does not have its declared type.");
                    }

                    uint loc = OpenLocal(domVal);
                    envId = _store.EnvPush(envId, loc);
                    curV = new ExprId(vn.B);
                    curT = new ExprId(tn.B);
                }

                uint remTypeVal = Eval(curT, envId, ValueStore.EmptySub);
                CheckTerm(curV, envId, ValueStore.EmptySub, remTypeVal,
                    $"The value of #{name.Value} does not have its declared type.");
            }
            else if (kind is ConstantKind.Definition or ConstantKind.Theorem or ConstantKind.Opaque)
            {
                throw new TypeCheckException($"#{name.Value} is a {kind} but has no value.");
            }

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
                _scratchPool.Clear();

            bool overBudget = _store.ValueCount >= SessionValueBudget
                || _store.EvalOpenExactCount >= SessionValueBudget
                || _store.InferCheckOpenExactCount >= SessionValueBudget;
            if (!ok || _absentRead || overBudget)
            {
                _sessionDirty = true;
                if (overBudget || _store.ExceedsRetention(SessionValueBudget))
                    ResetSessionStore();
            }
            else
            {
                _lastOrder = order;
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
        PrepareSession(order, int.MaxValue, builtinsMask, nat, str, natName, stringName);

        _visibleBelow = int.MaxValue;
        _checkState = checkState;
        _readableState = readableState;
        _cancellation = cancellation;
        _resourceBudget = resourceBudget;
        _fuel = fuel;
        _traverseSteps = 0;
        _maxTraverseSteps = _owner.MaxTraverseStepsPerDeclaration;
        _earlyStepsSpent = _owner.EarlyStepsSpent;
        _earlyDeadline = long.MaxValue;
        _eagerReduce = false;
        _depth = 0;
        _absentRead = false;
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
            for (int i = 0; i < types.Length; i++)
            {
                long startFuel = _fuelBurned;
                if (binderLevels is null)
                    EnsureSort(types[i], ValueStore.EmptyEnv, ValueStore.EmptySub, checkMode: true);
                else
                    binderLevels[i] = TelescopeLevels(types[i]);
                if (_fuelBurned == startFuel) Burn();
            }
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
                _scratchPool.Clear();

            bool overBudget = _store.ValueCount >= SessionValueBudget
                || _store.EvalOpenExactCount >= SessionValueBudget
                || _store.InferCheckOpenExactCount >= SessionValueBudget;
            if (!ok || _absentRead || overBudget)
            {
                _sessionDirty = true;
                if (overBudget || _store.ExceedsRetention(SessionValueBudget))
                    ResetSessionStore();
            }
            else
            {
                _lastOrder = order;
                _lastBuiltinsMask = builtinsMask;
                _lastArenaEpoch = _a.Epoch;
            }
        }
    }

    /// <summary>
    /// Checks that a closed term is a type, as <see cref="InferForall"/> does, and returns
    /// the universe of each domain written out at its head, outermost first.
    /// </summary>
    private LevelId[] TelescopeLevels(ExprId type)
    {
        int count = 0;
        for (ExprId walk = type; _a.Kind(walk) == ExprKind.ForallE; walk = _a.BindingBody(walk))
            count++;

        var levels = new LevelId[count];
        uint envId = ValueStore.EmptyEnv;
        ExprId cur = type;
        _depth = 0;
        try
        {
            for (int i = 0; i < count; i++)
            {
                uint domVal = EvaluateDomain(_a.BindingDomain(cur), envId, ValueStore.EmptySub, true, out levels[i]);
                envId = _store.EnvPush(envId, OpenLocal(domVal));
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
        _stackFloor = nuint.MaxValue;
#endif
        long withdrawals = _env.Withdrawals;
        if (withdrawals != _lastWithdrawals)
        {
            BumpEnvCacheEpoch();
            _sessionDirty = true;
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
            && order > _lastOrder
            && builtinsMask == _lastBuiltinsMask
            && _store.ValueCount < SessionValueBudget
            && _store.EvalOpenExactCount < SessionValueBudget
            && _store.InferCheckOpenExactCount < SessionValueBudget;

        if (!canContinue)
        {
            ResetSessionStore();
            _sessionDirty = false;
            _lastWasDirect = false;
            _lastOrder = -1;
            _lastBuiltinsMask = builtinsMask;
            _lastArenaEpoch = _a.Epoch;
            if (SessionValueBudget > 0) RunsOfDeclarations++;
        }
        else
        {
            _store.NextDeclaration();
            DeclarationsContinuingARun++;
        }

        _nat = nat;
        _str = str;
        _natName = natName;
        _stringName = stringName;
    }

    // ---- burn / stack / budget / cancellation ----------------------------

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
        CheckStack();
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
        if (_cancellation is { Requested: true }) ThrowCancelled();
#else
        _fuelBurned++;
        _resourceBudget?.Check("type-check", _fuelBurned);
        if (--_fuel < 0)
            throw new BudgetExceededException("The type checker reached the step ceiling set for this run.");

        if (_cancellation is { Requested: true })
            throw new OperationCanceledException("The check was stopped: the run is being checked again single-threaded.");

        if (_fuelBurned > _earlyDeadline)
            throw EarlyAbandoned.Instance;

#endif
        if (++_traverseSteps > _maxTraverseSteps)
            ThrowTraverseCeiling();
    }

#if DIESIS_V5
    // Each entry into the checker resets the watermark. On a descending
    // stack, a successful probe covers the same depth or a shallower one.
    // Keep the marker and runtime call in one fixed frame, independent
    // of caller locals, dynamic stack allocations and tier changes.
    private nuint _stackFloor = nuint.MaxValue;

    internal long StackChecksWithRuntime { get; private set; }

    [MethodImpl(MethodImplOptions.NoInlining | MethodImplOptions.AggressiveOptimization)]
    private void CheckStack()
    {
        byte marker = 0;
        nuint here = (nuint)Unsafe.ByteOffset(ref Unsafe.NullRef<byte>(), ref marker);
        if (here >= _stackFloor) return;
        StackChecksWithRuntime++;
        if (!RuntimeHelpers.TryEnsureSufficientExecutionStack()) ThrowStackLimit();
        _stackFloor = here;
    }

    // The step just counted passed the nearer bound, or a resource budget
    // is watching. Make every check of an ordinary step, in its order.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private void BurnAtLimit()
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
        if (_fuelBurned > _deadline) AbandonEarly();
    }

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
            _absentRead = true;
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

    internal void SetVisibilityForTesting(int visibleBelow) => _visibleBelow = visibleBelow;

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal ConstructorMeta? FindVisibleConstructor(NameId ctorName)
    {
        if (FindConstant(ctorName) is null) return null;
        ConstructorMeta? meta = _owner.FindConstructor(ctorName);
        if (meta is null || FindConstant(meta.InductiveName) is null) return null;
        return meta;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal RecursorMeta? FindVisibleRecursor(NameId recName)
    {
        if (FindConstant(recName) is null) return null;
        RecursorMeta? meta = _owner.FindRecursor(recName);
        if (meta is null || FindConstant(meta.InductiveName) is null) return null;
        return meta;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal bool TryVisibleStructureConstructor(NameId inductiveName, out NameId ctorName)
    {
        if (FindConstant(inductiveName) is null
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
        if (FindConstant(inductiveName) is null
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

        UParamSetKey key = UParamSetKey.From(levelParams);
        if (_uparamSetIndex.TryGetValue(key, out uint existingId))
            return existingId;

        var copy = (NameId[])levelParams.Clone();
        uint id = (uint)_uparamSets.Count;
        _uparamSets.Add(copy);
        _uparamSetIndex.Add(new UParamSetKey(copy, key.GetHashCode()), id);
        return id;
    }

#if DIESIS_V5
    // A cached judgment usually has no universe parameters or was found
    // under the current declaration's own set. Compare names only otherwise.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private bool UParamSetIsSubset(uint subSetId, uint superSetId)
        => subSetId == 0 || subSetId == superSetId || (superSetId != 0 && NamesAreSubset(subSetId, superSetId));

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

    private void CheckLevelDeclared(LevelId level)
    {
        LevelTraits flags = _lv.Flags(level);
        if ((flags & LevelTraits.HasMVar) != 0)
            throw new TypeCheckException("A universe metavariable reached the kernel.");
        if (!_checkDeclaredLevels || (flags & LevelTraits.HasParam) == 0) return;
        CheckLevelDeclaredCore(level);
    }

    private void CheckLevelDeclaredCore(LevelId level)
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
                    CheckLevelDeclaredCore(_lv.ChildA(level));
                    level = _lv.ChildB(level);
                    continue;
                case LevelKind.Param:
                {
                    NameId p = _lv.ParamName(level);
                    NameId[] declared = _currentLevelParams;
                    for (int i = 0; i < declared.Length; i++)
                        if (declared[i] == p) return;
#if DIESIS_V5
                    ThrowUndeclaredUniverse(p);
                    return;
#else
                    throw new TypeCheckException($"Reference to undeclared universe parameter #{p.Value}.");
#endif
                }
                case LevelKind.MVar:
                    throw new TypeCheckException("A universe metavariable reached the kernel.");
                default:
                    return;
            }
        }
    }

    // ---- common value helpers --------------------------------------------

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private uint PropVal()
    {
        uint c = _propValPlus1;
        if (c != 0) return c - 1;
        uint v = _store.MkSort(LevelArena.Zero);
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

    private ulong VisibleProofMask(ConstantInfo c)
    {
        NameId name = c.Name;
#endif
        int raw = name.Value;
        uint slotIdx = ValueStore.Mix((uint)raw) & EnvConstCacheMask;
        ref ProofArgMaskSlot s = ref _proofArgMaskSlots[slotIdx];
        if (s.Epoch == _envCacheEpoch && s.NameRaw == raw)
            return s.Mask;

        ulong mask = _owner.ProofArgumentMask(c.Type);
        s.Epoch = _envCacheEpoch;
        s.NameRaw = raw;
        s.Mask = mask;
        return mask;
    }

    /// <summary>
    /// Conservative syntactic check: returns true only when <paramref name="valId"/> is
    /// guaranteed NOT to inhabit a proposition (Prop), so proof irrelevance can be skipped
    /// without calling <c>TypeOf</c>.
    /// </summary>
    private bool StaticallyNotProof(uint valId)
    {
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
                return ConstStaticallyNotProof(new NameId((int)n.A), 0);

            case ValKind.NeuApp:
            {
                ref readonly ValNode hn = ref _store.Nodes[n.A];
                if (hn.Kind == ValKind.NeuConst)
                    return ConstStaticallyNotProof(new NameId((int)hn.A), (int)n.C);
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
                    return _a.Kind(body) == ExprKind.Sort;
                }

                case ValKind.NeuConst:
                    return InductiveFamilyIsType(new NameId((int)n.A), 0);

                case ValKind.NeuApp:
                {
                    ref readonly ValNode hn = ref _store.Nodes[n.A];
                    if (hn.Kind == ValKind.NeuConst)
                        return InductiveFamilyIsType(new NameId((int)hn.A), (int)n.C);
                    return false;
                }

                default:
                    return false;
            }
        }
    }

    /// <summary>
    /// Returns true only when <paramref name="name"/> is a non-unfoldable <c>Inductive</c>
    /// constant whose declared type after <paramref name="argCount"/> arguments is
    /// <c>Sort (Succ _)</c>, guaranteeing it cannot reduce to a proposition.
    /// </summary>
    private bool InductiveFamilyIsType(NameId name, int argCount)
    {
        ConstantInfo? indInfo = FindConstant(name);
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
    }

    internal bool ConstStaticallyNotProof(NameId name, int argCount)
    {
        ConstantInfo? c = FindConstant(name);
        if (c is null) return false;

#if DIESIS_V5
        return VisibleNotProof(c, argCount);
    }

    private bool VisibleNotProof(ConstantInfo c, int argCount)
    {
        NameId name = c.Name;
#endif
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
}
