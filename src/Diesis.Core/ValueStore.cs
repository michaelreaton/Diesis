using System;
using System.Collections.Generic;
using System.Numerics;
using System.Runtime;
using System.Runtime.CompilerServices;

namespace Diesis;

internal enum ValKind : byte
{
    Dummy = 0,
    Sort = 1,
    LitNatSmall = 2,
    LitRef = 3,
    Lam = 4,
    Forall = 5,
    ForallConst = 6,
    ForallLam = 7,
    NeuLocal = 8,
    NeuConst = 9,
    NeuMVar = 10,
    NeuApp = 11,
    NeuProj = 12,
}

/// <summary>
/// Unmanaged hash-consed semantic value node. Zero managed references, so the GC
/// never traces the value store.
/// </summary>
/// <remarks>
/// V3 stores the binder word D in the parallel memo. A binder never unfolds by delta.
/// Field layout by <see cref="ValKind"/>:
/// - Dummy: A=0, B=0, C=0, D=0
/// - Sort: A=LevelId
/// - LitNatSmall: A=low32(ulong), B=high32(ulong)
/// - LitRef: A=index into LiteralValues side list (BigInteger Nat or String)
/// - Lam: A=lamExprId, B=trimmedEnvId, C=subId, D=forcedDomValIdPlus1 (mutable cache, not in key)
/// - Forall: A=bodyExprId, B=trimmedBodyEnvId, C=subId, D=domValId
/// - ForallConst: A=domValId, B=codValId
/// - ForallLam: A=bodyExprId, B=trimmedBodyEnvId, C=subId, D=domValId
/// - NeuLocal: A=localId, B=typeValId
/// - NeuConst: A=nameId, B=valLevelListId
/// - NeuMVar: A=mvarId
/// - NeuApp: A=headValId, B=spineStart, C=spineLen
/// - NeuProj: A=structNameId, B=projIndex, C=targetValId
/// </remarks>
internal struct ValNode
{
    public const uint KindMask = 0x0Fu;
    public const uint OpenBit = 0x10u;
#if DIESIS_V3
    // A demand hint on NeuApp only. Never part of the interning key.
    public const uint ProjectedBit = 0x20u;
#endif

    public uint Meta;
    public uint A;
    public uint B;
    public uint C;
#if !DIESIS_V3
    public uint D;
#endif

#if DIESIS_V5
    // Inline even after a large caller has exhausted its inlining budget.
    public readonly ValKind Kind
    {
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        get => (ValKind)(Meta & KindMask);
    }

    public readonly bool IsOpen
    {
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        get => (Meta & OpenBit) != 0;
    }
#else
    public readonly ValKind Kind => (ValKind)(Meta & KindMask);
    public readonly bool IsOpen => (Meta & OpenBit) != 0;
#endif
}

/// <summary>
/// Parallel 16-byte per-value memo slots for O(1) array-indexed lookup with zero hashing.
/// </summary>
internal struct ValMemo
{
    public uint WhnfCorePlus1;
    public uint WhnfPlus1;
    public uint TypePlus1;
    // For a neutral head, 0 means unknown, 1 means stuck and n+2 means
    // unfolded to n. V3 reuses this word for product domains and for
    // forced lambda domains plus one. A domain belongs to its own store.
    public uint DeltaOrDomain;
}

/// <summary>
/// Closure environment node, 16 bytes in V5 and 12 in earlier builds.
/// </summary>
internal struct EnvNode
{
    public const uint FrameBit = 1u;
    public const uint OpenBit = 2u;
    public const uint SparseBit = 4u;
#if DIESIS_V5
    // One child is stored here. Other pushes use the binding index.
    public uint FirstChild;

    // The other bits of a sparse frame index the first 29 positions.
    public const int SparseShift = 3;
    public const int SparseWidth = 32 - SparseShift;
#endif

    public uint Meta; // bit 0: IsFrame, bit 1: IsOpen, bit 2: IsSparse (pairs of (idx, valId) in EnvPool)
    public uint A; // Push: ParentEnvId | Dense Frame: Start in EnvPool | Sparse Frame: Start in EnvPool
    public uint B; // Push: ValId       | Dense Frame: Length           | Sparse Frame: PairCount

    public readonly bool IsFrame => (Meta & FrameBit) != 0;
    public readonly bool IsOpen => (Meta & OpenBit) != 0;
    public readonly bool IsSparse => (Meta & SparseBit) != 0;
}

internal readonly struct LevelSubNode(NameId[] levelParams, uint levelListId)
{
    public readonly NameId[] Params = levelParams;
    public readonly uint LevelListId = levelListId;
}

/// <summary>
/// Session-scoped interned store for semantic values, environments, universe substitutions,
/// canonical locals, and L3-friendly direct-mapped epoch-stamped caches.
/// </summary>
/// <remarks>
/// <para>
/// Interning tables (<c>_valSlots</c>, <c>_envFrameSlots</c>, <c>_lvlListSlots</c>,
/// <c>_subSlots</c>, <c>_canonLocalSlots</c>) are exact open-addressed tables. Memo caches
/// (evaluation, inference, DefEq, Forall instantiation, constant types/values, env push) are
/// fixed-size direct-mapped tables with exact key verification and O(1) epoch invalidation:
/// every lookup is one cache line with zero probing loops and zero table growth.
/// </para>
/// <para>
/// Single-threaded: each checking thread (or worker fork) owns its own <see cref="ValueStore"/>.
/// Nothing in a store is shared between threads.
/// </para>
/// </remarks>
internal sealed partial class ValueStore
{
    public const uint DummyVal = 0u;
    public const uint EmptyEnv = 0u;
    public const uint EmptySub = 0u;
    public const uint EmptyLevelList = 0u;

    internal static int MaxTableSlots { get; } = 1 << BitOperations.Log2((uint)Array.MaxLength);
    internal static int DefaultMaxValues { get; } = MaxTableSlots / 2;

    private readonly int _maxValues;

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static bool NeedsGrowth(int count, int slots)
#if DIESIS_V5
        => slots < MaxTableSlots && count >= slots / 2;
#else
        => slots < MaxTableSlots && (long)count * 10 >= (long)slots * 7;
#endif

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static bool HasRoom(int count, int slots) => count < slots - 1;

    private static int NextPoolCapacity(int current, int required)
    {
        if (required > Array.MaxLength)
            throw StoreFull("pool", Array.MaxLength);
        long next = current == 0 ? 16L : (long)current * 2L;
        while (next < required) next *= 2L;
        if (next > Array.MaxLength) next = Array.MaxLength;
        return (int)next;
    }

    private static BudgetExceededException StoreFull(string what, int limit)
        => new($"The value store {what} reached its capacity of {limit:N0} entries and cannot grow further.");

    // Fixed power-of-two direct-mapped cache masks (compact scratch stores shift down by 3 bits
    // to stay well inside SOH; exceeding a cache size only evicts a slot and never changes any verdict).
    private readonly int EvalOpenMask;
    private readonly int CheckedExprMask;
    private readonly int InferOnlyMask;
    private readonly int InferCheckOpenSupMask;
    private readonly int InferOnlyOpenMask;
    private readonly int InferOnlyOpenSupMask;
    private readonly int LamCheckMask;
    private readonly int DefEqPosMask;
#if !DIESIS_V3
    private readonly int DefEqNegMask;
#endif
    private readonly int ArgFailMask;
    private readonly int InstForallMask;
    private readonly int ConstCacheMask;
    private readonly int SubFastMask;
    private readonly int RecRuleMask;
    private readonly int LevelSubstMask;
    private readonly int LevelListSubstMask;
    private readonly int EvalConstMask;
    private readonly int IdentLevelListMask;
#if !DIESIS_V5
    private readonly int EnvPushMask;
#endif

    // ---- value storage ---------------------------------------------------

    public ValNode[] Nodes;
    public ValMemo[] Memos;
    public int ValueCount;

    public uint[] SpinePool;
    public int SpinePoolCount;

    // ---- environment storage ---------------------------------------------

    public EnvNode[] Envs;
    public int EnvCount;

    public uint[] EnvPool;
    public int EnvPoolCount;

    // ---- level-list & level-substitution storage -------------------------

    public LevelId[] LevelPool;
    public int LevelPoolCount;
    public int[] LevelListStart;
    public int[] LevelListLen;
    public int LevelListCount;

    public LevelSubNode[] Subs;
    public int SubCount;

    // ---- non-small literals (BigInteger Nat or String) -------------------

    public readonly List<LiteralValue> RefLiterals = new(64);
    private readonly Dictionary<RefLiteralKey, uint> _refLitIntern = new(64);
    private readonly record struct RefLiteralKey(LiteralKind Kind, BigInteger Big, string? Str);

    // ---- epoch stamps ----------------------------------------------------

    private uint _epoch = 1;
    private uint _declEpoch = 1;

    // ---- exact interning tables ------------------------------------------

    private struct Slot
    {
        public uint Epoch;
        public uint Hash;
        public uint Id;
    }

    // Id zero is the dummy and is never interned. Both reset paths clear this table
    // before any id can be reused, so only the other tables need an epoch field.
    private struct ValueSlot
    {
        public uint Hash;
        public uint Id;
    }

    private ValueSlot[] _valSlots;
    private int _valTableCount;
#if DIESIS_V5
    // All five value constructors insert at most one key per value id.
    // Grow at the first count reaching 50%. At the final table size
    // the node ceiling keeps the table at most half full.
    private int _growValuesAt;

    private void SetValueThreshold()
        => _growValuesAt = _valSlots.Length == MaxTableSlots
            ? int.MaxValue : _valSlots.Length / 2;

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private void PublishValue(ref ValueSlot slot, uint hash, uint id)
    {
        slot.Hash = hash;
        slot.Id = id;
        if (++_valTableCount >= _growValuesAt) GrowValTable();
    }
#endif

    private Slot[] _envFrameSlots;
    private int _envFrameCount;

    private Slot[] _lvlListSlots;
    private int _lvlListTableCount;

    private Slot[] _subSlots;
    private int _subTableCount;

    private struct CanonLocalSlot
    {
        public uint Epoch;
        public uint Index;
        public uint TypeKey;
        public uint LocalVal;
    }

    private CanonLocalSlot[] _canonLocalSlots;
    private int _canonLocalCount;
    private uint _nextLocalId;

    // ---- fixed-size direct-mapped caches ---------------------------------

    private struct Key2ValSlot
    {
        public uint Epoch;
        public uint KeyA;
        public uint KeyB;
        public uint Val;
    }

    private struct TripleKeySlot
    {
        public uint Epoch;
        public uint ExprId;
        public uint EnvId;
        public uint SubId;
        public uint Val;
    }

    private struct PairSlot
    {
        public uint Epoch;
        public uint Lo;
        public uint Hi;
    }

#if DIESIS_V3
    // An unordered pair is one conversion obligation. Equality belongs to
    // the session, failure to the declaration, and speculative failure only
    // to speculative calls. Check the state before interpreting the stamp.
    internal enum Conversion : uint { Unknown, Equal, Failed, Speculative }

    private struct ConversionEntry
    {
        internal ulong Pair;
        internal uint Stamp;
        internal Conversion Result;
    }

#else
    private struct NegativePairSlot
    {
        public PairSlot Pair;
        public bool SpeculativeOnly;
    }

#endif
    private struct RecRuleSlot
    {
        public uint Epoch;
        public int RecName;
        public int RuleIdx;
        public uint LevelListId;
        public uint Val;
    }

    public struct CheckedExprSlot
    {
        public uint Epoch;
        public uint ExprId;
        public uint TypeVal;
        public int MaxConstOrder;
        public uint UParamSetId;
    }

    private struct InferOnlySlot
    {
        public uint Epoch;
        public uint ExprId;
        public uint TypeVal;
        public int MaxConstOrder;
    }

    private struct MonoSlot
    {
        public uint Epoch;
        public uint Key;
        public uint ValId;
    }

    public struct InferCheckOpenSlot
    {
        public uint Epoch;
        public uint ExprId;
        public uint EnvId;
        public uint SubId;
        public uint TypeVal;
        public int MaxConstOrder;
        public uint UParamSetId;
    }

    private struct InferOnlyOpenSlot
    {
        public uint Epoch;
        public uint ExprId;
        public uint EnvId;
        public uint SubId;
        public uint TypeVal;
        public int MaxConstOrder;
    }

    public struct LamCheckSlot
    {
        public uint Epoch;
        public uint ExprId;
        public uint EnvId;
        public uint SubId;
        public uint ExpectedVal;
        public int MaxConstOrder;
        public uint UParamSetId;
    }

    // Exact growable open-addressed epoch-stamped tables (zero lossy eviction cascades).
    private Key2ValSlot[] _evalClosedSlots;
    private int _evalClosedCount;
    public int EvalOpenExactCount => _evalOpenExactCount;
    private TripleKeySlot[] _evalOpenExactSlots;
    private int _evalOpenExactCount;
    public int InferCheckOpenExactCount => _inferCheckOpenExactCount;
    private InferCheckOpenSlot[] _inferCheckOpenExactSlots;
    private int _inferCheckOpenExactCount;

#if DIESIS_V5
    private readonly TripleKeySlot[] _lambdaSlots;
    private readonly MonoSlot[] _sortSlots;
#else
    private readonly Key2ValSlot[] _envPushSlots;
#endif
    private readonly Key2ValSlot[] _evalConstSlots;
    private readonly MonoSlot[] _identLevelListSlots;
    private readonly Key2ValSlot[] _lvlSubstSlots;
    private readonly Key2ValSlot[] _lvlListSubstSlots;
    private readonly Key2ValSlot[] _constValSlots;
    private readonly Key2ValSlot[] _constTypeSlots;
    private readonly Key2ValSlot[] _subFastSlots;
    private readonly Key2ValSlot[] _instForallSlots;
    private readonly TripleKeySlot[] _evalOpenSlots;
    private readonly ulong[] _checkedOpenBits;
    private readonly InferCheckOpenSlot[] _inferCheckOpenSupSlots;
    private readonly InferOnlyOpenSlot[] _inferOnlyOpenSlots;
    private readonly InferOnlyOpenSlot[] _inferOnlyOpenSupSlots;
    private readonly LamCheckSlot[] _lamCheckSlots;
#if DIESIS_V3
    private readonly ConversionEntry[] _conversions;
#else
    private readonly PairSlot[] _defEqPosSlots;
    private readonly NegativePairSlot[] _defEqNegSlots;
#endif
    private readonly PairSlot[] _argFailSlots;
    private readonly RecRuleSlot[] _recRuleSlots;
    private readonly CheckedExprSlot[] _checkedExprSlots;
    private readonly InferOnlySlot[] _inferOnlySlots;

    public ValueStore(int initialCapacity = 2_048, int maxValues = 0, int cacheShift = 0)
    {
        _maxValues = maxValues > 0 ? Math.Min(maxValues, DefaultMaxValues) : DefaultMaxValues;
        int s = Math.Clamp(cacheShift, 0, 5);
        int sharedShift = s;
#if DIESIS_V5
        // Longer V5 sessions reuse conversions, constants and substitutions
        // across declarations. Keep the smaller scratch stores unchanged.
        if (s == 0) sharedShift = -2;
#endif
        EvalOpenMask = (1 << (14 - s)) - 1;
        CheckedExprMask = (1 << (14 - sharedShift)) - 1;
        InferOnlyMask = (1 << (13 - s)) - 1;
        InferCheckOpenSupMask = (1 << (13 - s)) - 1;
        InferOnlyOpenMask = (1 << (12 - s)) - 1;
        InferOnlyOpenSupMask = (1 << (12 - s)) - 1;
        LamCheckMask = (1 << (11 - s)) - 1;
        DefEqPosMask = (1 << (15 - sharedShift)) - 1;
#if !DIESIS_V3
        DefEqNegMask = (1 << (13 - s)) - 1;
#endif
        ArgFailMask = (1 << (12 - s)) - 1;
        InstForallMask = (1 << (13 - s)) - 1;
        ConstCacheMask = (1 << (13 - sharedShift)) - 1;
        SubFastMask = (1 << (11 - sharedShift)) - 1;
        RecRuleMask = (1 << (10 - s)) - 1;
        LevelSubstMask = (1 << (12 - sharedShift)) - 1;
        LevelListSubstMask = (1 << (12 - sharedShift)) - 1;
        EvalConstMask = (1 << (12 - sharedShift)) - 1;
        IdentLevelListMask = (1 << (12 - sharedShift)) - 1;

#if DIESIS_V5
        // Graph builds already intern every push in InternBinding.
        _lambdaSlots = new TripleKeySlot[1 << (12 - s)];
        _sortSlots = new MonoSlot[1 << (10 - s)];
#else
        EnvPushMask = (1 << (14 - s)) - 1;
        _envPushSlots = new Key2ValSlot[EnvPushMask + 1];
#endif
        _evalConstSlots = new Key2ValSlot[EvalConstMask + 1];
        _identLevelListSlots = new MonoSlot[IdentLevelListMask + 1];
        _lvlSubstSlots = new Key2ValSlot[LevelSubstMask + 1];
        _lvlListSubstSlots = new Key2ValSlot[LevelListSubstMask + 1];
        _constValSlots = new Key2ValSlot[ConstCacheMask + 1];
        _constTypeSlots = new Key2ValSlot[ConstCacheMask + 1];
        _subFastSlots = new Key2ValSlot[SubFastMask + 1];
        _instForallSlots = new Key2ValSlot[InstForallMask + 1];
        _evalOpenSlots = new TripleKeySlot[EvalOpenMask + 1];
        _checkedOpenBits = new ulong[InferCheckOpenSupMask + 1];
        _inferCheckOpenSupSlots = new InferCheckOpenSlot[InferCheckOpenSupMask + 1];
        _inferOnlyOpenSlots = new InferOnlyOpenSlot[InferOnlyOpenMask + 1];
        _inferOnlyOpenSupSlots = new InferOnlyOpenSlot[InferOnlyOpenSupMask + 1];
        _lamCheckSlots = new LamCheckSlot[LamCheckMask + 1];
#if DIESIS_V3
        _conversions = new ConversionEntry[DefEqPosMask + 1];
#else
        _defEqPosSlots = new PairSlot[DefEqPosMask + 1];
        _defEqNegSlots = new NegativePairSlot[DefEqNegMask + 1];
#endif
        _argFailSlots = new PairSlot[ArgFailMask + 1];
        _recRuleSlots = new RecRuleSlot[RecRuleMask + 1];
        _checkedExprSlots = new CheckedExprSlot[CheckedExprMask + 1];
        _inferOnlySlots = new InferOnlySlot[InferOnlyMask + 1];

        int cap = Math.Max(2_048, (int)BitOperations.RoundUpToPowerOf2((uint)initialCapacity));
        Nodes = new ValNode[cap];
        Memos = new ValMemo[cap];
        SpinePool = new uint[cap * 2];

        Envs = new EnvNode[cap];
        EnvPool = new uint[cap * 2];

        LevelPool = new LevelId[2048];
        LevelListStart = new int[1024];
        LevelListLen = new int[1024];
        Subs = new LevelSubNode[512];

        _valSlots = new ValueSlot[cap * 2];
#if DIESIS_V5
        SetValueThreshold();
#endif
        _envFrameSlots = new Slot[cap];
        _lvlListSlots = new Slot[2048];
        _subSlots = new Slot[1024];
        _canonLocalSlots = new CanonLocalSlot[2048];
        _evalClosedSlots = new Key2ValSlot[cap * 2];
        _evalOpenExactSlots = new TripleKeySlot[cap];
        _inferCheckOpenExactSlots = new InferCheckOpenSlot[cap];

        InitSentinels();
    }

    private void InitSentinels()
    {
        Nodes[0] = new ValNode { Meta = (uint)ValKind.Dummy };
        Memos[0] = default;
        ValueCount = 1;
        SpinePoolCount = 0;

        Envs[0] = new EnvNode { Meta = EnvNode.FrameBit, A = 0, B = 0 };
        EnvCount = 1;
        EnvPoolCount = 0;

        LevelListStart[0] = 0;
        LevelListLen[0] = 0;
        LevelListCount = 1;
        LevelPoolCount = 0;

        Subs[0] = new LevelSubNode([], EmptyLevelList);
        SubCount = 1;

        RefLiterals.Clear();
        _refLitIntern.Clear();
        _nextLocalId = 0;
    }

    public bool ExceedsRetention(int maxRetainedValues)
    {
        int baseCap = Math.Max(4_096, (int)BitOperations.RoundUpToPowerOf2((uint)Math.Max(4_096, maxRetainedValues)));
        int trimCap = Math.Max(8_192, baseCap * 2);
        return Nodes.Length > trimCap
            || SpinePool.Length > trimCap * 2
            || Envs.Length > trimCap
            || EnvPool.Length > trimCap * 2
#if DIESIS_GRAPH
            || Graph.Length > trimCap * 2
            || _pushIndex.Length > trimCap * 2
#endif
            || _evalOpenExactSlots.Length > trimCap * 2
            || _inferCheckOpenExactSlots.Length > trimCap * 2;
    }

    public void ResetSession(int maxRetainedValues = 131_072, bool compactNow = true)
    {
#if DIESIS_GRAPH
        ResetGraph();
#endif
        Array.Clear(_checkedOpenBits);
        _epoch++;
        if (_epoch == 0)
        {
            _epoch = 1;
            ClearAllSessionTables();
        }

        _declEpoch++;
        if (_declEpoch == 0)
        {
            _declEpoch = 1;
            ClearAllDeclTables();
        }

        if (_valTableCount != 0) Array.Clear(_valSlots);
        _valTableCount = 0;
        _envFrameCount = 0;
        _lvlListTableCount = 0;
        _subTableCount = 0;
        _canonLocalCount = 0;
        _evalClosedCount = 0;
        _evalOpenExactCount = 0;
        _inferCheckOpenExactCount = 0;

        int baseCap = Math.Max(4_096, (int)BitOperations.RoundUpToPowerOf2((uint)Math.Max(4_096, maxRetainedValues)));
        int trimCap = Math.Max(8_192, baseCap * 2);
        long releasedBytes = 0;

        // Trim spike-grown LOH arrays back to SOH sizes (< 85 KiB) and compact LOH when a large
        // spike was dropped so dead LOH segments do not stack up across declarations.
        if (Nodes.Length > trimCap)
        {
            releasedBytes += (long)Nodes.Length * System.Runtime.InteropServices.Marshal.SizeOf<ValNode>()
                + (long)Memos.Length * System.Runtime.InteropServices.Marshal.SizeOf<ValMemo>()
                + (long)_valSlots.Length * 8;
            Nodes = new ValNode[2_048];
            Memos = new ValMemo[2_048];
            _valSlots = new ValueSlot[4_096];
#if DIESIS_V5
            SetValueThreshold();
#endif
        }
        if (SpinePool.Length > trimCap * 2) { releasedBytes += (long)SpinePool.Length * 4; SpinePool = new uint[4_096]; }
        if (Envs.Length > trimCap)
        {
            releasedBytes += (long)Envs.Length * 16 + (long)_envFrameSlots.Length * 8;
            Envs = new EnvNode[2_048];
            _envFrameSlots = new Slot[2_048];
        }
        if (EnvPool.Length > trimCap * 2) { releasedBytes += (long)EnvPool.Length * 4; EnvPool = new uint[4_096]; }
        if (LevelPool.Length > Math.Max(16_384, trimCap)) { releasedBytes += (long)LevelPool.Length * 4; LevelPool = new LevelId[2_048]; }
        if (LevelListStart.Length > Math.Max(8_192, trimCap / 2))
        {
            releasedBytes += (long)LevelListStart.Length * 12 + (long)_lvlListSlots.Length * 8;
            LevelListStart = new int[1_024];
            LevelListLen = new int[1_024];
            _lvlListSlots = new Slot[2_048];
        }
        if (Subs.Length > Math.Max(4_096, trimCap / 4))
        {
            releasedBytes += (long)Subs.Length * 24 + (long)_subSlots.Length * 8;
            Subs = new LevelSubNode[512];
            _subSlots = new Slot[1_024];
        }
        if (_canonLocalSlots.Length > Math.Max(16_384, trimCap))
        {
            releasedBytes += (long)_canonLocalSlots.Length * 16;
            _canonLocalSlots = new CanonLocalSlot[2_048];
        }

        int tableTrim = trimCap * 2;
        if (_evalClosedSlots.Length > tableTrim) { releasedBytes += (long)_evalClosedSlots.Length * 16; _evalClosedSlots = new Key2ValSlot[4_096]; }
#if DIESIS_GRAPH
        if (_pushIndex.Length > tableTrim)
        {
            releasedBytes += (long)_pushIndex.Length * 4;
            _pushIndex = new uint[2048];
        }
        if (Graph.Length > tableTrim)
        {
            releasedBytes += (long)Graph.Length * 36;
            Graph = new Closure[2048];
            _graphIndex = new int[4096];
        }
#endif
        if (_evalOpenExactSlots.Length > tableTrim) { releasedBytes += (long)_evalOpenExactSlots.Length * 20; _evalOpenExactSlots = new TripleKeySlot[2_048]; }
        if (_inferCheckOpenExactSlots.Length > tableTrim) { releasedBytes += (long)_inferCheckOpenExactSlots.Length * 28; _inferCheckOpenExactSlots = new InferCheckOpenSlot[2_048]; }

        if (releasedBytes > 0)
        {
            GCSettings.LargeObjectHeapCompactionMode = GCLargeObjectHeapCompactionMode.CompactOnce;
            if (compactNow && releasedBytes >= 32L << 20)
                GC.Collect(2, GCCollectionMode.Forced, blocking: true, compacting: true);
        }

        InitSentinels();
    }

    /// <summary>
    /// Resets epochs and clears the value slots for 2-space copying compaction without
    /// discarding backing arrays mid-reduction (arrays are trimmed once when the scratch space
    /// is returned after reduction finishes).
    /// </summary>
    public void ResetForCompaction()
    {
#if DIESIS_GRAPH
        ResetGraph();
#endif
        Array.Clear(_checkedOpenBits);
        _epoch++;
        if (_epoch == 0)
        {
            _epoch = 1;
            ClearAllSessionTables();
        }
        _declEpoch++;
        if (_declEpoch == 0)
        {
            _declEpoch = 1;
            ClearAllDeclTables();
        }

        ValueCount = 0;
        SpinePoolCount = 0;
        EnvCount = 0;
        EnvPoolCount = 0;
        LevelPoolCount = 0;
        LevelListCount = 0;
        SubCount = 0;
        RefLiterals.Clear();
        _nextLocalId = 0;

        if (_valTableCount != 0) Array.Clear(_valSlots);
        _valTableCount = 0;
        _envFrameCount = 0;
        _lvlListTableCount = 0;
        _subTableCount = 0;
        _canonLocalCount = 0;
        _evalClosedCount = 0;
        _evalOpenExactCount = 0;
        _inferCheckOpenExactCount = 0;

        InitSentinels();
    }

    public void NextDeclaration()
    {
        _declEpoch++;
        if (_declEpoch == 0)
        {
            _declEpoch = 1;
            ClearAllDeclTables();
        }
    }

    private void ClearAllDeclTables()
    {
        Array.Clear(_argFailSlots);
#if DIESIS_V3
        Array.Clear(_conversions);
#else
        Array.Clear(_defEqNegSlots);
#endif
    }

    private void ClearAllSessionTables()
    {
        Array.Clear(_envFrameSlots);
        Array.Clear(_lvlListSlots);
        Array.Clear(_subSlots);
        Array.Clear(_canonLocalSlots);
        Array.Clear(_deepReads);
#if DIESIS_V5
        Array.Clear(_lambdaSlots);
        Array.Clear(_sortSlots);
        Array.Clear(_agreements);
#else
        Array.Clear(_envPushSlots);
#endif
        Array.Clear(_evalConstSlots);
        Array.Clear(_identLevelListSlots);
        Array.Clear(_lvlSubstSlots);
        Array.Clear(_lvlListSubstSlots);
        Array.Clear(_constValSlots);
        Array.Clear(_constTypeSlots);
        Array.Clear(_subFastSlots);
        Array.Clear(_instForallSlots);
        Array.Clear(_evalClosedSlots);
        Array.Clear(_evalOpenExactSlots);
        Array.Clear(_evalOpenSlots);
        Array.Clear(_inferCheckOpenExactSlots);
        Array.Clear(_inferCheckOpenSupSlots);
        Array.Clear(_inferOnlyOpenSlots);
        Array.Clear(_inferOnlyOpenSupSlots);
        Array.Clear(_lamCheckSlots);
#if DIESIS_V3
        Array.Clear(_conversions);
#else
        Array.Clear(_defEqPosSlots);
        Array.Clear(_defEqNegSlots);
#endif
        Array.Clear(_recRuleSlots);
        Array.Clear(_checkedExprSlots);
        Array.Clear(_inferOnlySlots);
    }

    // ---- hash helpers ----------------------------------------------------

    // Dense expression and level-list ids already distinguish neighbors.
    // Only the full id and epoch establish a hit.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static uint IdBucket(uint id, uint salt = 0)
#if DIESIS_V5
        => id;
#else
        => Mix(id ^ salt);
#endif

#if DIESIS_V3
    // Use the upper half of the product for the bucket. Zero is valid.
    // Occupancy comes from the id or epoch, and every hit checks the key.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static uint BucketHash(ulong key)
        => (uint)(unchecked(key * 0x9E3779B97F4A7C15UL) >> 32);
#endif

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static uint Mix(uint h)
    {
        unchecked
        {
#if DIESIS_V3
            return BucketHash(h);
#else
            h ^= h >> 16;
            h *= 0x85EBCA6Bu;
            h ^= h >> 13;
            h *= 0xC2B2AE35u;
            h ^= h >> 16;
            return h == 0 ? 1u : h;
#endif
        }
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static uint Hash2(uint a, uint b)
    {
        unchecked
        {
#if DIESIS_V5
            return StartHash(a, b);
#elif DIESIS_V3
            return BucketHash(((ulong)a << 32) | b);
#else
            uint h = (a * 0x9E3779B1u) ^ (b * 0x85EBCA77u);
            h ^= h >> 15;
            h *= 0x2C1B3C6Du;
            return h ^ (h >> 12);
#endif
        }
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static uint Hash3(uint a, uint b, uint c)
    {
        unchecked
        {
            uint h = (a * 0x9E3779B1u) ^ (b * 0x85EBCA77u) ^ (c * 0xC2B2AE3Du);
#if DIESIS_V3
            return Mix(h);
#else
            h ^= h >> 15;
            h *= 0x2C1B3C6Du;
            return h ^ (h >> 12);
#endif
        }
    }

#if DIESIS_V5
    // Feed one word per step to the runtime's portable CRC32C primitive.
    // Scale the seed first, since the initial update would otherwise mix
    // the first two words by XOR alone. Only the full key proves a hit.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static uint StartHash(uint a, uint b)
        => BitOperations.Crc32C(unchecked(a * 0x9E3779B1u), b);

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static uint Hash4(uint a, uint b, uint c, uint d)
        => BitOperations.Crc32C(BitOperations.Crc32C(StartHash(a, b), c), d);

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static uint Hash5(uint a, uint b, uint c, uint d, uint e) => BitOperations.Crc32C(Hash4(a, b, c, d), e);
#else
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static uint Hash4(uint a, uint b, uint c, uint d)
    {
        unchecked
        {
            uint h = (a * 0x9E3779B1u) ^ (b * 0x85EBCA77u) ^ (c * 0xC2B2AE3Du) ^ (d * 0x27D4EB2Fu);
#if DIESIS_V3
            return Mix(h);
#else
            h ^= h >> 15;
            h *= 0x2C1B3C6Du;
            h ^= h >> 12;
            return h == 0 ? 1u : h;
#endif
        }
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static uint Hash5(uint a, uint b, uint c, uint d, uint e)
    {
        unchecked
        {
            uint h = (a * 0x9E3779B1u) ^ (b * 0x85EBCA77u) ^ (c * 0xC2B2AE3Du) ^ (d * 0x27D4EB2Fu) ^ (e * 0x165667B1u);
#if DIESIS_V3
            return Mix(h);
#else
            h ^= h >> 15;
            h *= 0x2C1B3C6Du;
            h ^= h >> 12;
            return h == 0 ? 1u : h;
#endif
        }
    }
#endif

    // ---- value constructors (interned) -----------------------------------

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public bool IsOpen(uint valId) => Nodes[valId].IsOpen;

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public ValKind Kind(uint valId) => Nodes[valId].Kind;

    // For lambdas this is a lazy cache. For dependent products it is
    // part of the interning key. Reacquire after any allocating call.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal ref uint BinderWord(uint id)
    {
#if DIESIS_V3
        return ref Memos[id].DeltaOrDomain;
#else
        return ref Nodes[id].D;
#endif
    }

#if DIESIS_V5
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public uint MkSort(LevelId level)
    {
        // Use the actual level id after substitution, never level equivalence.
        uint key = (uint)level.Value;
        ref MonoSlot slot = ref _sortSlots[key & (uint)(_sortSlots.Length - 1)];
        if (slot.Epoch == _epoch && slot.Key == key) return slot.ValId;
        return InternSort(key, ref slot);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint InternSort(uint key, ref MonoSlot slot)
    {
        uint value = InternSimple(ValKind.Sort, isOpen: false, key, 0, 0, 0);
        slot = new MonoSlot { Epoch = _epoch, Key = key, ValId = value };
        return value;
    }
#else
    public uint MkSort(LevelId level)
        => InternSimple(ValKind.Sort, isOpen: false, (uint)level.Value, 0, 0, 0);
#endif

    public uint MkNatSmall(ulong n)
        => InternSimple(ValKind.LitNatSmall, isOpen: false, (uint)n, (uint)(n >> 32), 0, 0);

    public uint MkLiteral(LiteralValue lit)
    {
        if (lit.Kind == LiteralKind.Nat && !lit.IsBig)
            return MkNatSmall(lit.Small);

        var key = lit.Kind == LiteralKind.Nat
            ? new RefLiteralKey(LiteralKind.Nat, lit.AsBigInteger(), null)
            : new RefLiteralKey(LiteralKind.Str, default, lit.Str);
        if (!_refLitIntern.TryGetValue(key, out uint idx))
        {
            idx = (uint)RefLiterals.Count;
            RefLiterals.Add(lit);
            _refLitIntern.Add(key, idx);
        }
        return InternSimple(ValKind.LitRef, isOpen: false, idx, 0, 0, 0);
    }

    /// <summary>The function <paramref name="lamExpr"/> closed over an environment.</summary>
    /// <remarks>
    /// <paramref name="namesVariable"/> says whether the term names a free variable or a
    /// metavariable. Such a function is open though it has captured nothing: its body becomes
    /// a value over that variable when it is applied. It is a property of the term, so every
    /// call for one term passes the same.
    /// </remarks>
    public uint MkLam(ExprId lamExpr, uint trimmedEnvId, uint subId, bool namesVariable)
    {
        uint hash = Hash4((uint)ValKind.Lam, lamExpr.Value, trimmedEnvId, subId);
        uint mask = (uint)_valSlots.Length - 1;
        uint slot = hash & mask;
        while (true)
        {
            ref ValueSlot s = ref _valSlots[slot];
            if (s.Id == 0)
            {
#if !DIESIS_V5
                if (!HasRoom(_valTableCount, _valSlots.Length))
                    throw StoreFull("value table", _valSlots.Length);
#endif
                uint id = AllocVal();
                bool open = namesVariable || Envs[trimmedEnvId].IsOpen;
                Nodes[id] = new ValNode
                {
                    Meta = (uint)ValKind.Lam | (open ? ValNode.OpenBit : 0u),
                    A = lamExpr.Value,
                    B = trimmedEnvId,
                    C = subId,
                };
                Memos[id] = default;
#if DIESIS_V5
                PublishValue(ref s, hash, id);
#else
                s.Hash = hash;
                s.Id = id;
                if (NeedsGrowth(++_valTableCount, _valSlots.Length)) GrowValTable();
#endif
                return id;
            }
            if (s.Hash == hash)
            {
                ref readonly ValNode n = ref Nodes[s.Id];
                if (n.Kind == ValKind.Lam && n.A == lamExpr.Value && n.B == trimmedEnvId && n.C == subId)
                    return s.Id;
            }
            slot = (slot + 1) & mask;
        }
    }

#if DIESIS_V5
    // The mask must describe the complete support of this lambda,
    // including variables used only by its domain.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal uint RecentLambda(ExprId expr, uint sub, uint env, uint mask)
    {
        ref readonly TripleKeySlot slot = ref _lambdaSlots[(expr.Value + sub) & (uint)(_lambdaSlots.Length - 1)];
        return slot.Epoch == _epoch && slot.ExprId == expr.Value && slot.SubId == sub
            && (mask == 0 || EnvsAgreeOnSupport(env, slot.EnvId, mask)) ? slot.Val : 0;
    }

    internal uint RememberLambda(ExprId expr, uint sub, uint env, uint value)
    {
        _lambdaSlots[(expr.Value + sub) & (uint)(_lambdaSlots.Length - 1)] = new TripleKeySlot
        {
            Epoch = _epoch, ExprId = expr.Value, SubId = sub, EnvId = env, Val = value,
        };
        return value;
    }
#endif

    public uint MkForall(uint domValId, ExprId bodyExpr, uint trimmedBodyEnvId, uint subId, bool namesVariable)
    {
        bool open = namesVariable || Nodes[domValId].IsOpen || Envs[trimmedBodyEnvId].IsOpen;
        return InternSimple(ValKind.Forall, open, bodyExpr.Value, trimmedBodyEnvId, subId, domValId);
    }

    public uint MkForallConst(uint domValId, uint codValId)
    {
        bool open = Nodes[domValId].IsOpen || Nodes[codValId].IsOpen;
        return InternSimple(ValKind.ForallConst, open, domValId, codValId, 0, 0);
    }

    public uint MkForallLam(uint domValId, ExprId bodyExpr, uint trimmedBodyEnvId, uint subId, bool namesVariable)
    {
        bool open = namesVariable || Nodes[domValId].IsOpen || Envs[trimmedBodyEnvId].IsOpen;
        return InternSimple(ValKind.ForallLam, open, bodyExpr.Value, trimmedBodyEnvId, subId, domValId);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public uint MkConst(NameId name, uint valLevelListId)
    {
        if (valLevelListId == EmptyLevelList)
            return MkConstMono(name);
        return InternSimple(ValKind.NeuConst, isOpen: false, (uint)name.Value, valLevelListId, 0, 0);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public uint MkConstMono(NameId name)
        => InternSimple(ValKind.NeuConst, isOpen: false, (uint)name.Value, EmptyLevelList, 0, 0);

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public bool TryGetEvalConst(ExprId expr, uint subId, out uint value)
    {
        ref readonly Key2ValSlot slot = ref _evalConstSlots[Hash2(expr.Value, subId) & EvalConstMask];
        value = slot.Val;
        return slot.Epoch == _epoch && slot.KeyA == expr.Value && slot.KeyB == subId;
    }

    public uint PutEvalConst(ExprId expr, uint subId, uint value)
    {
        _evalConstSlots[Hash2(expr.Value, subId) & EvalConstMask] = new Key2ValSlot
        {
            Epoch = _epoch, KeyA = expr.Value, KeyB = subId, Val = value,
        };
        return value;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public bool TryGetIdentLevelList(uint srcListId, out uint dstListId)
    {
        ref readonly MonoSlot s = ref _identLevelListSlots[IdBucket(srcListId) & IdentLevelListMask];
        if (s.Epoch == _epoch && s.Key == srcListId)
        {
            dstListId = s.ValId;
            return true;
        }
        dstListId = 0;
        return false;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public void PutIdentLevelList(uint srcListId, uint dstListId)
    {
        _identLevelListSlots[IdBucket(srcListId) & IdentLevelListMask] = new MonoSlot
        {
            Epoch = _epoch,
            Key = srcListId,
            ValId = dstListId,
        };
    }

    public uint MkMVar(uint mvarId)
        => InternSimple(ValKind.NeuMVar, isOpen: true, mvarId, 0, 0, 0);

    public uint MkProj(NameId structName, uint projIndex, uint targetValId)
        => InternSimple(ValKind.NeuProj, Nodes[targetValId].IsOpen, (uint)structName.Value, projIndex, targetValId, 0);

    public uint MkApp1(uint headValId, uint arg0)
    {
#if DIESIS_V5
        if (Nodes[headValId].Kind == ValKind.NeuApp) return ExtendApp(headValId, arg0, 0, 1);
        return InternApp1(headValId, arg0);
    }

    // Appending to an existing spine needs a stack buffer, and a stack
    // buffer needs a cookie checked on every return. Keep both out of the
    // flat paths of MkApp1 and MkApp2.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint ExtendApp(uint headValId, uint arg0, uint arg1, int count)
    {
        Span<uint> args = stackalloc uint[2];
        args[0] = arg0;
        args[1] = arg1;
        return ExtendSpine(headValId, args[..count]);
    }

    // The caller has already established that the head is flat.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal uint InternApp1(uint headValId, uint arg0)
    {
        var key = new SpineHash(headValId, 1);
        key.Add(arg0);
        uint hash = key.Finish();
#else
        if (Nodes[headValId].Kind == ValKind.NeuApp)
        {
            Span<uint> one = stackalloc uint[1];
            one[0] = arg0;
            return MkApp(headValId, one);
        }

        uint hash;
        unchecked
        {
            uint h = ((uint)ValKind.NeuApp * 0x9E3779B1u) ^ (headValId * 0x85EBCA77u) ^ 0xC2B2AE3Du;
            h = (h ^ arg0) * 0x9E3779B1u;
            hash = Mix(h);
        }

#endif
        uint mask = (uint)_valSlots.Length - 1;
        uint slot = hash & mask;
        while (true)
        {
            ref ValueSlot s = ref _valSlots[slot];
            if (s.Id == 0)
            {
#if !DIESIS_V5
                if (!HasRoom(_valTableCount, _valSlots.Length))
                    throw StoreFull("value table", _valSlots.Length);
#endif
                bool open = Nodes[headValId].IsOpen || Nodes[arg0].IsOpen;
                EnsureSpineCapacity(SpinePoolCount + 1);
                uint id = AllocVal();
                int start = SpinePoolCount;
                SpinePool[start] = arg0;
                SpinePoolCount = start + 1;
                Nodes[id] = new ValNode
                {
                    Meta = (uint)ValKind.NeuApp | (open ? ValNode.OpenBit : 0u),
                    A = headValId,
                    B = (uint)start,
                    C = 1u,
                };
                Memos[id] = default;
#if DIESIS_V5
                PublishValue(ref s, hash, id);
#else
                s.Hash = hash;
                s.Id = id;
                if (NeedsGrowth(++_valTableCount, _valSlots.Length)) GrowValTable();
#endif
                return id;
            }

            if (s.Hash == hash)
            {
                ref readonly ValNode n = ref Nodes[s.Id];
                if (n.Kind == ValKind.NeuApp && n.A == headValId && n.C == 1u && SpinePool[n.B] == arg0)
                    return s.Id;
            }

            slot = (slot + 1) & mask;
        }
    }

    public uint MkApp2(uint headValId, uint arg0, uint arg1)
    {
#if DIESIS_V5
        if (Nodes[headValId].Kind == ValKind.NeuApp) return ExtendApp(headValId, arg0, arg1, 2);
        return InternApp2(headValId, arg0, arg1);
    }

    // The caller has already established that the head is flat.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal uint InternApp2(uint headValId, uint arg0, uint arg1)
    {
        var key = new SpineHash(headValId, 2);
        key.Add(arg0);
        key.Add(arg1);
        uint hash = key.Finish();
#else
        if (Nodes[headValId].Kind == ValKind.NeuApp)
        {
            Span<uint> two = stackalloc uint[2];
            two[0] = arg0;
            two[1] = arg1;
            return MkApp(headValId, two);
        }

        uint hash;
        unchecked
        {
            uint h = ((uint)ValKind.NeuApp * 0x9E3779B1u) ^ (headValId * 0x85EBCA77u) ^ (2u * 0xC2B2AE3Du);
            h = (h ^ arg0) * 0x9E3779B1u;
            h = (h ^ arg1) * 0x9E3779B1u;
            hash = Mix(h);
        }

#endif
        uint mask = (uint)_valSlots.Length - 1;
        uint slot = hash & mask;
        while (true)
        {
            ref ValueSlot s = ref _valSlots[slot];
            if (s.Id == 0)
            {
#if !DIESIS_V5
                if (!HasRoom(_valTableCount, _valSlots.Length))
                    throw StoreFull("value table", _valSlots.Length);
#endif
                bool open = Nodes[headValId].IsOpen || Nodes[arg0].IsOpen || Nodes[arg1].IsOpen;
                EnsureSpineCapacity(SpinePoolCount + 2);
                uint id = AllocVal();
                int start = SpinePoolCount;
                SpinePool[start] = arg0;
                SpinePool[start + 1] = arg1;
                SpinePoolCount = start + 2;
                Nodes[id] = new ValNode
                {
                    Meta = (uint)ValKind.NeuApp | (open ? ValNode.OpenBit : 0u),
                    A = headValId,
                    B = (uint)start,
                    C = 2u,
                };
                Memos[id] = default;
#if DIESIS_V5
                PublishValue(ref s, hash, id);
#else
                s.Hash = hash;
                s.Id = id;
                if (NeedsGrowth(++_valTableCount, _valSlots.Length)) GrowValTable();
#endif
                return id;
            }

            if (s.Hash == hash)
            {
                ref readonly ValNode n = ref Nodes[s.Id];
                if (n.Kind == ValKind.NeuApp && n.A == headValId && n.C == 2u
                    && SpinePool[n.B] == arg0 && SpinePool[n.B + 1] == arg1)
                    return s.Id;
            }

            slot = (slot + 1) & mask;
        }
    }

    public uint MkApp(uint headValId, ReadOnlySpan<uint> args)
    {
        if (args.Length == 0) return headValId;

#if DIESIS_V5
        if (Nodes[headValId].Kind == ValKind.NeuApp) return ExtendSpine(headValId, args);
#else
        if (Nodes[headValId].Kind == ValKind.NeuApp)
        {
            ref readonly ValNode hn = ref Nodes[headValId];
            int total = (int)hn.C + args.Length;
            uint[]? rented = total <= 32 ? null : System.Buffers.ArrayPool<uint>.Shared.Rent(total);
            Span<uint> combined = rented is null ? stackalloc uint[total] : rented.AsSpan(0, total);
            SpinePool.AsSpan((int)hn.B, (int)hn.C).CopyTo(combined);
            args.CopyTo(combined[(int)hn.C..]);
            try
            {
                return MkAppFlat(hn.A, combined);
            }
            finally
            {
                if (rented is not null) System.Buffers.ArrayPool<uint>.Shared.Return(rented);
            }
        }
#endif

        return MkAppFlat(headValId, args);
    }

#if DIESIS_V5
    // This head is EvalConst's result and cannot have a spine to flatten.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal uint ConstantApplication(uint head, ReadOnlySpan<uint> args)
        => args.Length switch
        {
            0 => head,
            1 => InternApp1(head, args[0]),
            2 => InternApp2(head, args[0], args[1]),
            _ => MkAppFlat(head, args),
        };

    // Accumulate the same fingerprint while evaluating the operands or
    // from an already materialized slice. A hit still compares the full key.
    internal struct SpineHash(uint head, int length)
    {
        private uint _hash = StartHash((uint)length, head);

        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        internal void Add(uint arg) => _hash = BitOperations.Crc32C(_hash, arg);

        internal readonly uint Finish() => _hash;
    }

    private uint MkAppFlat(uint headValId, ReadOnlySpan<uint> args)
    {
        var key = new SpineHash(headValId, args.Length);
        foreach (uint arg in args) key.Add(arg);
        return InternSpine(headValId, args, key);
    }

    // The head must be flat and the hash must include every argument
    // in order. No slot or node references survive operand evaluation.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal uint InternSpine(uint headValId, ReadOnlySpan<uint> args, SpineHash key)
    {
        uint hash = key.Finish();
#else
    private uint MkAppFlat(uint headValId, ReadOnlySpan<uint> args)
    {
        uint h;
        unchecked
        {
            h = ((uint)ValKind.NeuApp * 0x9E3779B1u) ^ (headValId * 0x85EBCA77u) ^ ((uint)args.Length * 0xC2B2AE3Du);
            for (int i = 0; i < args.Length; i++)
            {
                uint a = args[i];
                h = (h ^ a) * 0x9E3779B1u;
            }
        }
        uint hash = Mix(h);

#endif
        uint mask = (uint)_valSlots.Length - 1;
        uint slot = hash & mask;
        while (true)
        {
            ref ValueSlot s = ref _valSlots[slot];
            if (s.Id == 0)
            {
#if !DIESIS_V5
                if (!HasRoom(_valTableCount, _valSlots.Length))
                    throw StoreFull("value table", _valSlots.Length);
#endif
                bool open = Nodes[headValId].IsOpen;
                for (int i = 0; !open && i < args.Length; i++)
                    open = Nodes[args[i]].IsOpen;
#if DIESIS_V5
                EnsureSpineCapacity((long)SpinePoolCount + args.Length);
#else
                EnsureSpineCapacity(SpinePoolCount + args.Length);
#endif
                uint id = AllocVal();
                int start = AllocSpine(args);
                Nodes[id] = new ValNode
                {
                    Meta = (uint)ValKind.NeuApp | (open ? ValNode.OpenBit : 0u),
                    A = headValId,
                    B = (uint)start,
                    C = (uint)args.Length,
                };
                Memos[id] = default;
#if DIESIS_V5
                PublishValue(ref s, hash, id);
#else
                s.Hash = hash;
                s.Id = id;
                if (NeedsGrowth(++_valTableCount, _valSlots.Length)) GrowValTable();
#endif
                return id;
            }

            if (s.Hash == hash)
            {
                ref readonly ValNode n = ref Nodes[s.Id];
                if (n.Kind == ValKind.NeuApp && n.A == headValId && n.C == (uint)args.Length)
                {
#if DIESIS_V5
                    if (SameWords(SpinePool.AsSpan((int)n.B, args.Length), args)) return s.Id;
#else
                    int b = (int)n.B;
                    if (args.Length == 1)
                    {
                        if (SpinePool[b] == args[0]) return s.Id;
                    }
                    else if (args.Length == 2)
                    {
                        if (SpinePool[b] == args[0] && SpinePool[b + 1] == args[1]) return s.Id;
                    }
                    else if (SpinePool.AsSpan(b, args.Length).SequenceEqual(args))
                    {
                        return s.Id;
                    }
#endif
                }
            }

            slot = (slot + 1) & mask;
        }
    }

#if DIESIS_V5
    // Both spans have the same length. Most interned keys have at most
    // four words, so compare those without the general vector routine.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static bool SameWords(ReadOnlySpan<uint> stored, ReadOnlySpan<uint> key)
    {
        switch (key.Length)
        {
            case 1: return stored[0] == key[0];
            case 2: return stored[0] == key[0] && stored[1] == key[1];
            case 3: return stored[0] == key[0] && stored[1] == key[1] && stored[2] == key[2];
            case 4: return stored[0] == key[0] && stored[1] == key[1] && stored[2] == key[2] && stored[3] == key[3];
            default: return stored.SequenceEqual(key);
        }
    }

    /// <summary>The application <paramref name="partial"/> extended by <paramref name="args"/>.</summary>
    /// <remarks>
    /// Same key and fingerprint as interning the flattened spine, without staging
    /// the combined spine. The existing slice is read in place, compared in two
    /// parts, and copied only when the extension is new. The pool can move when
    /// the new slice is reserved, so the prefix is sliced again after that.
    /// </remarks>
    private uint ExtendSpine(uint partial, ReadOnlySpan<uint> args)
    {
        ValNode p = Nodes[partial];
        uint head = p.A;
        int prefixLength = (int)p.C;
        int total = prefixLength + args.Length;
        var key = new SpineHash(head, total);
        foreach (uint arg in SpinePool.AsSpan((int)p.B, prefixLength)) key.Add(arg);
        foreach (uint arg in args) key.Add(arg);
        uint hash = key.Finish();
        uint mask = (uint)_valSlots.Length - 1;
        uint slot = hash & mask;
        while (true)
        {
            ref ValueSlot s = ref _valSlots[slot];
            if (s.Id == 0)
            {
                // The partial application is open exactly when its head or
                // one of its arguments is.
                bool open = p.IsOpen;
                for (int i = 0; !open && i < args.Length; i++)
                    open = Nodes[args[i]].IsOpen;
                EnsureSpineCapacity((long)SpinePoolCount + total);
                uint id = AllocVal();
                int start = SpinePoolCount;
                Span<uint> target = SpinePool.AsSpan(start, total);
                SpinePool.AsSpan((int)p.B, prefixLength).CopyTo(target);
                args.CopyTo(target[prefixLength..]);
                SpinePoolCount = start + total;
                Nodes[id] = new ValNode
                {
                    Meta = (uint)ValKind.NeuApp | (open ? ValNode.OpenBit : 0u),
                    A = head,
                    B = (uint)start,
                    C = (uint)total,
                };
                Memos[id] = default;
                PublishValue(ref s, hash, id);
                return id;
            }

            if (s.Hash == hash)
            {
                ref readonly ValNode n = ref Nodes[s.Id];
                if (n.Kind == ValKind.NeuApp && n.A == head && n.C == (uint)total)
                {
                    int b = (int)n.B;
                    if (SameWords(SpinePool.AsSpan(b, prefixLength), SpinePool.AsSpan((int)p.B, prefixLength))
                        && SameWords(SpinePool.AsSpan(b + prefixLength, args.Length), args))
                        return s.Id;
                }
            }

            slot = (slot + 1) & mask;
        }
    }

#endif
    private uint InternSimple(ValKind kind, bool isOpen, uint a, uint b, uint c, uint d)
    {
        uint keyD = kind == ValKind.Lam ? 0u : d;
        uint hash = Hash5((uint)kind, a, b, c, keyD);
        uint mask = (uint)_valSlots.Length - 1;
        uint slot = hash & mask;

        while (true)
        {
            ref ValueSlot s = ref _valSlots[slot];
            if (s.Id == 0)
            {
#if !DIESIS_V5
                if (!HasRoom(_valTableCount, _valSlots.Length))
                    throw StoreFull("value table", _valSlots.Length);
#endif
                uint id = AllocVal();
                Nodes[id] = new ValNode
                {
                    Meta = (uint)kind | (isOpen ? ValNode.OpenBit : 0u),
                    A = a,
                    B = b,
                    C = c,
#if !DIESIS_V3
                    D = d,
#endif
                };
#if DIESIS_V3
                Memos[id] = new ValMemo { DeltaOrDomain = d };
#else
                Memos[id] = default;
#endif
#if DIESIS_V5
                PublishValue(ref s, hash, id);
#else
                s.Hash = hash;
                s.Id = id;
                if (NeedsGrowth(++_valTableCount, _valSlots.Length)) GrowValTable();
#endif
                return id;
            }

            if (s.Hash == hash)
            {
                ref readonly ValNode n = ref Nodes[s.Id];
                if (n.Kind == kind && n.A == a && n.B == b && n.C == c
#if DIESIS_V3
                    && (kind is not (ValKind.Forall or ValKind.ForallLam) || BinderWord(s.Id) == keyD))
#else
                    && (kind == ValKind.Lam || n.D == keyD))
#endif
                {
                    return s.Id;
                }
            }

            slot = (slot + 1) & mask;
        }
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private uint AllocVal()
    {
        int id = ValueCount;
#if DIESIS_V5
        if (id >= _maxValues || id >= Nodes.Length) GrowNodes(id);
#else
        if (id >= _maxValues)
            throw StoreFull("nodes", _maxValues);
        if (id >= Nodes.Length)
        {
            int next = Math.Min(_maxValues, NextPoolCapacity(Nodes.Length, id + 1));
            Array.Resize(ref Nodes, next);
            Array.Resize(ref Memos, next);
        }
#endif
        ValueCount = id + 1;
        return (uint)id;
    }

#if DIESIS_V5
    [MethodImpl(MethodImplOptions.NoInlining)]
    private void GrowNodes(int id)
    {
        if (id >= _maxValues) throw StoreFull("nodes", _maxValues);
        int next = Math.Min(_maxValues, NextPoolCapacity(Nodes.Length, id + 1));
        Nodes = GrownPrefix(Nodes, next, id);
        Memos = GrownPrefix(Memos, next, id);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private void GrowSpine(long required)
    {
        if (required > Array.MaxLength) throw StoreFull("spine pool", Array.MaxLength);
        SpinePool = GrownPrefix(SpinePool, NextPoolCapacity(SpinePool.Length, (int)required), SpinePoolCount);
    }

    /// <summary>
    /// A larger copy of an append-only pool, carrying only the <paramref name="used"/> slots.
    /// </summary>
    /// <remarks>
    /// Every slot at or past the count is written in full by its allocator before anything reads
    /// it (a value's node and memo, a spine or frame slice, an environment, a closure), so the
    /// tail needs no zeroing and the unused part of the old array no copying. Hash tables, whose
    /// empty slots are read as empty, keep zero-initialised growth.
    /// </remarks>
    internal static T[] GrownPrefix<T>(T[] old, int length, int used) where T : unmanaged
    {
        T[] next = GC.AllocateUninitializedArray<T>(length);
        Array.Copy(old, next, used);
        return next;
    }
#endif

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private void EnsureSpineCapacity(long required)
    {
        if (required > SpinePool.Length)
        {
#if DIESIS_V5
            GrowSpine(required);
#else
            if (required > Array.MaxLength)
                throw StoreFull("spine pool", Array.MaxLength);
            Array.Resize(ref SpinePool, NextPoolCapacity(SpinePool.Length, (int)required));
#endif
        }
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private int AllocSpine(ReadOnlySpan<uint> args)
    {
        int start = SpinePoolCount;
        // The caller reserved this slice before allocating its value id.
#if !DIESIS_V5
        EnsureSpineCapacity((long)start + args.Length);
#endif
        args.CopyTo(SpinePool.AsSpan(start, args.Length));
        SpinePoolCount = start + args.Length;
        return start;
    }

    private void GrowValTable()
    {
        int newLen = _valSlots.Length * 2;
        var next = new ValueSlot[newLen];
        uint mask = (uint)newLen - 1;
        ValueSlot[] old = _valSlots;
        for (int i = 0; i < old.Length; i++)
        {
            if (old[i].Id == 0) continue;
            uint j = old[i].Hash & mask;
            while (next[j].Id != 0) j = (j + 1) & mask;
            next[j] = old[i];
        }
        _valSlots = next;
#if DIESIS_V5
        SetValueThreshold();
#endif
    }

    // ---- canonical locals ------------------------------------------------

    // The two high bits are outside the value id range (DefaultMaxValues <= 2^29).
    // Tag the type key so all 32 bits of the index remain available to the caller.
    public uint GetOrCreateCanonicalLocal(uint depth, uint typeValId)
        => InternLocal(depth, typeValId, typeValId);

    public uint GetOrCreateLooseBVar(uint index)
        => InternLocal(index, DummyVal, 0x4000_0000u | DummyVal);

    public uint GetOrCreateExternalFVar(uint id, uint typeValId)
        => InternLocal(id, typeValId, 0x8000_0000u | typeValId);

    private uint InternLocal(uint index, uint typeValId, uint typeKey)
    {
        uint hash = Hash4(0x4C4F4341u, index, typeKey, 0);
        uint mask = (uint)_canonLocalSlots.Length - 1;
        uint slot = hash & mask;
        uint epoch = _epoch;

        while (true)
        {
            ref CanonLocalSlot s = ref _canonLocalSlots[slot];
            if (s.Epoch != epoch)
            {
                if (!HasRoom(_canonLocalCount, _canonLocalSlots.Length))
                    throw StoreFull("canonical local table", _canonLocalSlots.Length);
                uint valId = AllocVal();
                uint localId = _nextLocalId++;
                Nodes[valId] = new ValNode
                {
                    Meta = (uint)ValKind.NeuLocal | ValNode.OpenBit,
                    A = localId,
                    B = typeValId,
                    C = 0,
                };
                Memos[valId] = new ValMemo { TypePlus1 = typeValId + 1 };
                s.Epoch = epoch;
                s.Index = index;
                s.TypeKey = typeKey;
                s.LocalVal = valId;
                if (NeedsGrowth(++_canonLocalCount, _canonLocalSlots.Length)) GrowCanonLocals();
                return valId;
            }

            if (s.Index == index && s.TypeKey == typeKey)
                return s.LocalVal;

            slot = (slot + 1) & mask;
        }
    }

    private void GrowCanonLocals()
    {
        int newLen = _canonLocalSlots.Length * 2;
        var next = new CanonLocalSlot[newLen];
        uint mask = (uint)newLen - 1;
        uint epoch = _epoch;
        CanonLocalSlot[] old = _canonLocalSlots;
        for (int i = 0; i < old.Length; i++)
        {
            if (old[i].Epoch != epoch) continue;
            uint j = Hash4(0x4C4F4341u, old[i].Index, old[i].TypeKey, 0) & mask;
            while (next[j].Epoch == epoch) j = (j + 1) & mask;
            next[j] = old[i];
        }
        _canonLocalSlots = next;
    }

    // ---- environments (direct-mapped Push & exact trimmed Frame) ---------

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public uint EnvPush(uint parentEnvId, uint valId)
    {
#if DIESIS_GRAPH
        return InternBinding(parentEnvId, valId);
#else
        uint epoch = _epoch;
        ref Key2ValSlot s = ref _envPushSlots[Hash2(parentEnvId, valId) & EnvPushMask];
        if (s.Epoch == epoch && s.KeyA == parentEnvId && s.KeyB == valId)
            return s.Val;

        bool open = Envs[parentEnvId].IsOpen || Nodes[valId].IsOpen;
        uint id = AllocEnv();
        Envs[id] = new EnvNode
        {
            Meta = open ? EnvNode.OpenBit : 0u,
            A = parentEnvId,
            B = valId,
        };
        s.Epoch = epoch;
        s.KeyA = parentEnvId;
        s.KeyB = valId;
        s.Val = id;
        return id;
#endif
    }

#if DIESIS_V5
    // The live frames occupy EnvPool[..EnvPoolCount]. Prepare a candidate
    // in the unused tail and publish those words only on an exact miss.
    // Neither path can reenter the store between staging and interning.
    // EmptyEnv asks the caller to use its normal materializer, including
    // for a full pool where a hit must not trigger growth.
    internal uint TryRegisterFrame(ReadOnlySpan<uint> registers, uint reads)
    {
        int length = registers.Length;
        if ((uint)(length - 1) >= 32 || length > EnvPool.Length - EnvPoolCount) return EmptyEnv;
        Span<uint> slots = EnvPool.AsSpan(EnvPoolCount, length);
        var key = new FrameKey(length);
        for (int i = 0; i < length; i++, reads >>= 1)
        {
            uint value = (reads & 1) != 0 ? registers[length - 1 - i] : DummyVal;
            slots[i] = value;
            key.Add(value);
        }
        return InternFrame(slots, key, staged: true);
    }

    // An initial chain of pushes can end in a dense frame. Leave sparse
    // tails and missing bindings to the usual checked traversal.
    internal uint TryProjectFrame(uint env, int length, uint reads)
    {
        if ((uint)(length - 1) >= 32 || length > EnvPool.Length - EnvPoolCount) return EmptyEnv;
        Span<uint> slots = EnvPool.AsSpan(EnvPoolCount, length);
        var key = new FrameKey(length);
        for (int i = 0; i < length; i++, reads >>= 1)
        {
            ref readonly EnvNode node = ref Envs[env];
            if (node.IsFrame)
            {
                if (node.IsSparse || length - i > node.B) return EmptyEnv;
                int start = (int)node.A - i;
                for (; i < length; i++, reads >>= 1)
                {
                    uint v = (reads & 1) != 0 ? EnvPool[start + i] : DummyVal;
                    slots[i] = v;
                    key.Add(v);
                }
                break;
            }
            uint value = (reads & 1) != 0 ? node.B : DummyVal;
            slots[i] = value;
            key.Add(value);
            env = node.A;
        }
        return InternFrame(slots, key, staged: true);
    }
#endif

    public uint EnvFrame(ReadOnlySpan<uint> slots)
    {
        if (slots.Length == 0) return EmptyEnv;

#if DIESIS_V5
        var key = new FrameKey(slots.Length);
        foreach (uint value in slots) key.Add(value);
        return InternFrame(slots, key, staged: false);
    }

    // Projecting an environment already touches every output word.
    // Accumulate the same key there as for ordinary dense frames.
    private struct FrameKey(int length)
    {
        internal uint Hash = unchecked((uint)length * 0x9E3779B1u);
        internal void Add(uint value) => Hash = BitOperations.Crc32C(Hash, value);
    }

    private uint InternFrame(ReadOnlySpan<uint> slots, FrameKey key, bool staged)
    {
        uint hash = key.Hash;
#else
        uint h;
        bool open = false;
        unchecked
        {
            h = (uint)slots.Length * 0x9E3779B1u;
            for (int i = 0; i < slots.Length; i++)
            {
                uint v = slots[i];
                h = (h ^ v) * 0x85EBCA77u;
                if (Nodes[v].IsOpen) open = true;
            }
        }
        uint hash = Mix(h);
#endif
        uint mask = (uint)_envFrameSlots.Length - 1;
        uint slot = hash & mask;
        uint epoch = _epoch;

        while (true)
        {
            ref Slot s = ref _envFrameSlots[slot];
            if (s.Epoch != epoch)
            {
                if (!HasRoom(_envFrameCount, _envFrameSlots.Length))
                    throw StoreFull("environment frame table", _envFrameSlots.Length);
#if DIESIS_V5
                // A hit already carries its openness. Only retained slots
                // can make a new frame open.
                bool open = false;
                for (int i = 0; i < slots.Length && !open; i++)
                    open = Nodes[slots[i]].IsOpen;
                int start = EnvPoolCount;
                if (staged) EnvPoolCount += slots.Length;
                else start = AllocEnvPool(slots);
#else
                int start = AllocEnvPool(slots);
#endif
                uint id = AllocEnv();
                Envs[id] = new EnvNode
                {
                    Meta = EnvNode.FrameBit | (open ? EnvNode.OpenBit : 0u),
                    A = (uint)start,
                    B = (uint)slots.Length,
                };
                s.Epoch = epoch;
                s.Hash = hash;
                s.Id = id;
                if (NeedsGrowth(++_envFrameCount, _envFrameSlots.Length)) GrowEnvFrame();
                return id;
            }

            if (s.Hash == hash)
            {
                ref readonly EnvNode n = ref Envs[s.Id];
                if (n.IsFrame && !n.IsSparse && n.B == (uint)slots.Length
#if DIESIS_V5
                    && SameWords(EnvPool.AsSpan((int)n.A, slots.Length), slots))
#else
                    && EnvPool.AsSpan((int)n.A, (int)n.B).SequenceEqual(slots))
#endif
                {
                    return s.Id;
                }
            }

            slot = (slot + 1) & mask;
        }
    }

    /// <summary>
    /// Interns a sparse environment frame storing strictly ascending <c>(bvarIdx, valId)</c> pairs
    /// in <see cref="EnvPool"/>. Used when only a small fraction of slots below a high binder index
    /// are referenced, avoiding dense <c>DummyVal</c> padding for wide binder scopes.
    /// </summary>
    public uint EnvFrameSparse(ReadOnlySpan<uint> pairs)
    {
        int pairCount = pairs.Length >> 1;
        if (pairCount == 0) return EmptyEnv;
#if DIESIS_V5
        uint support = 0;
#endif

        uint h;
        bool open = false;
        unchecked
        {
            h = 0x53504152u ^ ((uint)pairCount * 0x9E3779B1u);
            for (int i = 0; i < pairs.Length; i += 2)
            {
                uint idx = pairs[i];
#if DIESIS_V5
                if (idx < EnvNode.SparseWidth) support |= 1u << (int)idx;
#endif
                uint v = pairs[i + 1];
                h = (h ^ idx) * 0x85EBCA77u;
                h = (h ^ v) * 0xC2B2AE3Du;
                if (Nodes[v].IsOpen) open = true;
            }
        }
        uint hash = Mix(h);

        uint mask = (uint)_envFrameSlots.Length - 1;
        uint slot = hash & mask;
        uint epoch = _epoch;

        while (true)
        {
            ref Slot s = ref _envFrameSlots[slot];
            if (s.Epoch != epoch)
            {
                if (!HasRoom(_envFrameCount, _envFrameSlots.Length))
                    throw StoreFull("environment frame table", _envFrameSlots.Length);
                int start = AllocEnvPool(pairs);
                uint id = AllocEnv();
                Envs[id] = new EnvNode
                {
#if DIESIS_V5
                    Meta = EnvNode.FrameBit | EnvNode.SparseBit | (open ? EnvNode.OpenBit : 0u)
                        | (support << EnvNode.SparseShift),
#else
                    Meta = EnvNode.FrameBit | EnvNode.SparseBit | (open ? EnvNode.OpenBit : 0u),
#endif
                    A = (uint)start,
                    B = (uint)pairCount,
                };
                s.Epoch = epoch;
                s.Hash = hash;
                s.Id = id;
                if (NeedsGrowth(++_envFrameCount, _envFrameSlots.Length)) GrowEnvFrame();
                return id;
            }

            if (s.Hash == hash)
            {
                ref readonly EnvNode n = ref Envs[s.Id];
                if (n.IsFrame && n.IsSparse && n.B == (uint)pairCount
                    && EnvPool.AsSpan((int)n.A, pairs.Length).SequenceEqual(pairs))
                {
                    return s.Id;
                }
            }

            slot = (slot + 1) & mask;
        }
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public bool TryLookupSparseFrame(in EnvNode n, uint bvarIdx, out uint val)
    {
#if DIESIS_V5
        // Pairs are sorted by index. Count the lower occupied positions
        // to locate the value, even when the frame also has wide entries.
        if (bvarIdx < EnvNode.SparseWidth)
        {
            uint support = n.Meta >> EnvNode.SparseShift;
            uint bit = 1u << (int)bvarIdx;
            if ((support & bit) == 0) { val = 0; return false; }
            int rank = BitOperations.PopCount(support & (bit - 1));
            val = EnvPool[(int)n.A + 2 * rank + 1];
            return true;
        }
#endif
        int start = (int)n.A;
        int count = (int)n.B;
        if (count <= 8)
        {
            for (int i = 0; i < count; i++)
            {
                uint k = EnvPool[start + (i << 1)];
                if (k == bvarIdx) { val = EnvPool[start + (i << 1) + 1]; return true; }
                if (k > bvarIdx) break;
            }
            val = 0;
            return false;
        }

        int lo = 0, hi = count - 1;
        while (lo <= hi)
        {
            int mid = (lo + hi) >> 1;
            uint k = EnvPool[start + (mid << 1)];
            if (k == bvarIdx) { val = EnvPool[start + (mid << 1) + 1]; return true; }
            if (k < bvarIdx) lo = mid + 1;
            else hi = mid - 1;
        }
        val = 0;
        return false;
    }

#if DIESIS_V5
    // Capture selection and ordinary evaluation read the same immutable
    // bindings. For index < capacity, adding the index modulo capacity
    // gives each index a different slot for a fixed environment. Checking
    // the stored environment therefore verifies the whole key. Only pushes
    // use the table, so environment zero (the empty frame) means vacant.
    private readonly ulong[] _bindingReads = new ulong[1024];

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private uint ReadBinding(uint env, uint index, uint parent, bool required)
    {
        ref ulong slot = ref _bindingReads[(env * 31 + index) & (_bindingReads.Length - 1)];
        if ((uint)(slot >> 32) == env) return (uint)slot;
        return FillBinding(ref slot, env, parent, index - 1, required);
    }

    // DummyVal (zero) is a real binding. A failed capture lookup must
    // remain distinct and cannot supply a value for later evaluation.
    private const uint MissingBinding = uint.MaxValue;

    private uint FillBinding(ref ulong slot, uint env, uint parent, uint index, bool required)
    {
        uint value;
        if (required) value = FollowEnv(parent, index);
        else if (!TryFollowEnv(parent, index, out value)) return MissingBinding;
        slot = ((ulong)env << 32) | value;
        return value;
    }
#endif

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public bool TryEnvLookup(uint envId, uint bvarIdx, out uint val)
    {
#if DIESIS_V5
        ref readonly EnvNode n = ref Envs[envId];
        if (!n.IsFrame && bvarIdx < _bindingReads.Length)
        {
            val = bvarIdx == 0 ? n.B : ReadBinding(envId, bvarIdx, n.A, required: false);
            if (val != MissingBinding) return true;
            val = 0;
            return false;
        }
        return TryFollowEnv(envId, bvarIdx, out val);
    }

    private bool TryFollowEnv(uint envId, uint bvarIdx, out uint val)
    {
#endif
        uint cur = envId;
        while (true)
        {
            ref readonly EnvNode n = ref Envs[cur];
            if (!n.IsFrame)
            {
                if (bvarIdx == 0) { val = n.B; return true; }
                bvarIdx--;
                cur = n.A;
            }
            else if (!n.IsSparse)
            {
                if (bvarIdx >= n.B) { val = 0; return false; }
                val = EnvPool[(int)(n.A + bvarIdx)];
                return true;
            }
            else
            {
                return TryLookupSparseFrame(in n, bvarIdx, out val);
            }
        }
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public uint EnvLookup(uint envId, uint bvarIdx)
    {
#if DIESIS_V5
        ref readonly EnvNode current = ref Envs[envId];
        if (!current.IsFrame)
        {
            if (bvarIdx == 0) return current.B;
            if (bvarIdx < _bindingReads.Length)
                return ReadBinding(envId, bvarIdx, current.A, required: true);
            return LookupDeep(envId, bvarIdx);
        }
        if (!current.IsSparse && bvarIdx < current.B)
            return EnvPool[current.A + bvarIdx];
        return FollowEnv(envId, bvarIdx);
    }

    private uint LookupDeep(uint envId, uint bvarIdx)
    {
#else
        if (bvarIdx < 2 || Envs[envId].IsFrame)
            return FollowEnv(envId, bvarIdx);
#endif
        // The slot is just a candidate. Both ids must match within this
        // store's current epoch, including after scratch compaction.
        ref Key2ValSlot hit = ref _deepReads[((envId * 31) + bvarIdx) & (_deepReads.Length - 1)];
        if (hit.Epoch == _epoch && hit.KeyA == envId && hit.KeyB == bvarIdx)
            return hit.Val;
        uint val = FollowEnv(envId, bvarIdx);
        hit = new Key2ValSlot { Epoch = _epoch, KeyA = envId, KeyB = bvarIdx, Val = val };
        return val;
    }

    private readonly Key2ValSlot[] _deepReads = new Key2ValSlot[1024];

#if !DIESIS_V5
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
#endif
    private uint FollowEnv(uint envId, uint bvarIdx)
    {
        uint cur = envId;
        while (true)
        {
            ref readonly EnvNode n = ref Envs[cur];
            if (!n.IsFrame)
            {
                if (bvarIdx == 0) return n.B;
                bvarIdx--;
                cur = n.A;
            }
            else if (!n.IsSparse)
            {
                if (bvarIdx >= n.B)
                    return LooseVariable(bvarIdx);
                return EnvPool[(int)(n.A + bvarIdx)];
            }
            else
            {
                if (TryLookupSparseFrame(in n, bvarIdx, out uint v)) return v;
                return LooseVariable(bvarIdx);
            }
        }
    }

#if DIESIS_V5
    [System.Diagnostics.CodeAnalysis.DoesNotReturn]
#else
    [MethodImpl(MethodImplOptions.NoInlining)]
#endif
    private static uint LooseVariable(uint bvarIdx)
        => throw new TypeCheckException($"Loose bound variable #{bvarIdx} reached inference; the term is not closed.");

    /// <summary>
    /// Returns true only when <paramref name="envA"/> and <paramref name="envB"/> bind every
    /// loose de Bruijn index in <paramref name="supportMask"/> to the exact same <c>ValId</c>.
    /// Conservative when <see cref="ExprArena.SupportWideBit"/> is set.
    /// </summary>
    public bool EnvsAgreeOnSupport(uint envA, uint envB, uint supportMask)
    {
        if (envA == envB) return true;
        if (supportMask == 0u) return true;
        if ((supportMask & ExprArena.SupportWideBit) != 0) return false;

        // Consume one support bit for each common push, stopping as soon
        // as the remaining environments are identical.
        while (true)
        {
            ref readonly EnvNode a = ref Envs[envA];
            ref readonly EnvNode b = ref Envs[envB];
            if (((a.Meta | b.Meta) & EnvNode.FrameBit) != 0)
            {
                if (a.IsSparse || b.IsSparse)
                    return EnvsAgreeOnSupportSparse(envA, envB, supportMask);
                if (!a.IsFrame) return PushesAgreeWithFrame(envA, envB, supportMask);
                if (!b.IsFrame) return PushesAgreeWithFrame(envB, envA, supportMask);
                return FramesAgree(in a, in b, supportMask);
            }
            if ((supportMask & 1) != 0 && a.B != b.B) return false;
            supportMask >>= 1;
            envA = a.A;
            envB = b.A;
            if (supportMask == 0 || envA == envB) return true;
        }
    }

    private bool PushesAgreeWithFrame(uint env, uint frame, uint mask)
    {
        ref readonly EnvNode other = ref Envs[frame];
        if (other.B <= (uint)BitOperations.Log2(mask)) return false;
        int offset = 0;
        while (mask != 0)
        {
            ref readonly EnvNode node = ref Envs[env];
            if (node.IsSparse) return EnvsAgreeOnSupportSparse(env, frame, mask, offset);
            if (node.IsFrame) return FramesAgree(in node, in other, mask, offset);
            if ((mask & 1) != 0 && node.B != EnvPool[(int)other.A + offset]) return false;
            env = node.A;
            offset++;
            mask >>= 1;
        }
        return true;
    }

    private bool FramesAgree(in EnvNode a, in EnvNode b, uint mask, int offsetB = 0)
    {
        int high = BitOperations.Log2(mask);
        if (a.B <= (uint)high || b.B <= (uint)(high + offsetB)) return false;
        int first = (int)a.A;
        int second = (int)b.A + offsetB;
        do
        {
            int k = BitOperations.TrailingZeroCount(mask);
            if (EnvPool[first + k] != EnvPool[second + k]) return false;
            mask &= mask - 1;
        } while (mask != 0);
        return true;
    }

    private bool EnvsAgreeOnSupportSparse(uint envA, uint envB, uint mask, int offsetB = 0)
    {
        while (mask != 0)
        {
            int k = BitOperations.TrailingZeroCount(mask);
            if (!TryEnvLookup(envA, (uint)k, out uint va)
                || !TryEnvLookup(envB, (uint)(k + offsetB), out uint vb)
                || va != vb)
                return false;
            mask &= mask - 1;
        }
        return true;
    }

    /// <summary>
    /// Arbitrary-width counterpart to <see cref="EnvsAgreeOnSupport"/> for expressions with
    /// <c>LooseBVars &gt; 31</c>. Walks shared <c>EnvPush</c> prefixes in lockstep and short-circuits
    /// immediately on pointer equality (<c>curA == curB</c>), falling back to exact lookup only
    /// when a frame boundary is reached.
    /// </summary>
    public bool EnvsAgreeOnWideSupport(uint envA, uint envB, ReadOnlySpan<ulong> bits)
    {
        if (envA == envB) return true;
        int lastWord = bits.Length - 1;
        while (lastWord >= 0 && bits[lastWord] == 0) lastWord--;
        if (lastWord < 0) return true;
        int maxBit = (lastWord << 6) + BitOperations.Log2(bits[lastWord]);

        uint curA = envA;
        uint curB = envB;
        int idx = 0;
        while (idx <= maxBit)
        {
            if (curA == curB) return true;
            ref readonly EnvNode na = ref Envs[curA];
            ref readonly EnvNode nb = ref Envs[curB];
            if (!na.IsFrame && !nb.IsFrame)
            {
                if (((bits[idx >> 6] >> (idx & 63)) & 1UL) != 0 && na.B != nb.B)
                    return false;
                curA = na.A;
                curB = nb.A;
                idx++;
                continue;
            }

            int startWord = idx >> 6;
            for (int w = startWord; w <= lastWord; w++)
            {
                ulong word = bits[w];
                if (w == startWord) word &= ~0UL << (idx & 63);
                int bitBase = w << 6;
                while (word != 0)
                {
                    int tz = BitOperations.TrailingZeroCount(word);
                    uint b = (uint)(bitBase + tz - idx);
                    if (!TryEnvLookup(curA, b, out uint va)
                        || !TryEnvLookup(curB, b, out uint vb)
                        || va != vb)
                        return false;
                    word &= word - 1;
                }
            }
            return true;
        }
        return true;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private uint AllocEnv()
    {
        int id = EnvCount;
#if DIESIS_V5
        // Envs.Length never exceeds Array.MaxLength, so one compare covers both.
        if (id >= Envs.Length) GrowEnvs(id);
#else
        if (id >= Array.MaxLength)
            throw StoreFull("environments", Array.MaxLength);
        if (id >= Envs.Length) Array.Resize(ref Envs, NextPoolCapacity(Envs.Length, id + 1));
#endif
        EnvCount = id + 1;
        return (uint)id;
    }

#if DIESIS_V5
    [MethodImpl(MethodImplOptions.NoInlining)]
    private void GrowEnvs(int id)
    {
        if (id >= Array.MaxLength)
            throw StoreFull("environments", Array.MaxLength);
        Envs = GrownPrefix(Envs, NextPoolCapacity(Envs.Length, id + 1), id);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private void GrowEnvPool(long required, int start)
    {
        if (required > Array.MaxLength)
            throw StoreFull("environment pool", Array.MaxLength);
        EnvPool = GrownPrefix(EnvPool, NextPoolCapacity(EnvPool.Length, (int)required), start);
    }
#endif

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private int AllocEnvPool(ReadOnlySpan<uint> slots)
    {
        int start = EnvPoolCount;
        long required = (long)start + slots.Length;
        if (required > EnvPool.Length)
        {
#if DIESIS_V5
            GrowEnvPool(required, start);
#else
            if (required > Array.MaxLength)
                throw StoreFull("environment pool", Array.MaxLength);
            Array.Resize(ref EnvPool, NextPoolCapacity(EnvPool.Length, (int)required));
#endif
        }
        slots.CopyTo(EnvPool.AsSpan(start, slots.Length));
        EnvPoolCount = (int)required;
        return start;
    }

    private void GrowEnvFrame()
    {
        int newLen = _envFrameSlots.Length * 2;
        var next = new Slot[newLen];
        uint mask = (uint)newLen - 1;
        uint epoch = _epoch;
        Slot[] old = _envFrameSlots;
        for (int i = 0; i < old.Length; i++)
        {
            if (old[i].Epoch != epoch) continue;
            uint j = old[i].Hash & mask;
            while (next[j].Epoch == epoch) j = (j + 1) & mask;
            next[j] = old[i];
        }
        _envFrameSlots = next;
    }

    // ---- level lists & substitutions -------------------------------------

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public ReadOnlySpan<LevelId> LevelListSpan(uint listId)
        => LevelPool.AsSpan(LevelListStart[listId], LevelListLen[listId]);

    public uint InternLevelList(ReadOnlySpan<LevelId> levels)
    {
        if (levels.Length == 0) return EmptyLevelList;

        uint h;
        unchecked
        {
            h = (uint)levels.Length * 0x9E3779B1u;
            for (int i = 0; i < levels.Length; i++)
                h = (h ^ (uint)levels[i].Value) * 0x85EBCA77u;
        }
        uint hash = Mix(h);

        uint mask = (uint)_lvlListSlots.Length - 1;
        uint slot = hash & mask;
        uint epoch = _epoch;

        while (true)
        {
            ref Slot s = ref _lvlListSlots[slot];
            if (s.Epoch != epoch)
            {
                if (!HasRoom(_lvlListTableCount, _lvlListSlots.Length))
                    throw StoreFull("level list table", _lvlListSlots.Length);
                int start = LevelPoolCount;
                long requiredPool = (long)start + levels.Length;
                if (requiredPool > LevelPool.Length)
                {
                    if (requiredPool > Array.MaxLength)
                        throw StoreFull("level pool", Array.MaxLength);
                    Array.Resize(ref LevelPool, NextPoolCapacity(LevelPool.Length, (int)requiredPool));
                }

                int id = LevelListCount;
                if (id >= Array.MaxLength)
                    throw StoreFull("level lists", Array.MaxLength);
                if (id >= LevelListStart.Length)
                {
                    int next = NextPoolCapacity(LevelListStart.Length, id + 1);
                    Array.Resize(ref LevelListStart, next);
                    Array.Resize(ref LevelListLen, next);
                }

                levels.CopyTo(LevelPool.AsSpan(start, levels.Length));
                LevelPoolCount = (int)requiredPool;
                LevelListCount = id + 1;
                LevelListStart[id] = start;
                LevelListLen[id] = levels.Length;

                s.Epoch = epoch;
                s.Hash = hash;
                s.Id = (uint)id;
                if (NeedsGrowth(++_lvlListTableCount, _lvlListSlots.Length)) GrowLevelLists();
                return (uint)id;
            }

            if (s.Hash == hash && LevelListLen[s.Id] == levels.Length
                && LevelPool.AsSpan(LevelListStart[s.Id], levels.Length).SequenceEqual(levels))
                return s.Id;

            slot = (slot + 1) & mask;
        }
    }

    private void GrowLevelLists()
    {
        int newLen = _lvlListSlots.Length * 2;
        var next = new Slot[newLen];
        uint mask = (uint)newLen - 1;
        uint epoch = _epoch;
        Slot[] old = _lvlListSlots;
        for (int i = 0; i < old.Length; i++)
        {
            if (old[i].Epoch != epoch) continue;
            uint j = old[i].Hash & mask;
            while (next[j].Epoch == epoch) j = (j + 1) & mask;
            next[j] = old[i];
        }
        _lvlListSlots = next;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public uint InternSubForConst(NameId constName, NameId[] levelParams, uint levelListId)
    {
        if (levelParams.Length == 0) return EmptySub;
        ref Key2ValSlot s = ref _subFastSlots[Hash2((uint)constName.Value, levelListId) & SubFastMask];
        uint epoch = _epoch;
        if (s.Epoch == epoch && s.KeyA == (uint)constName.Value && s.KeyB == levelListId)
            return s.Val;
        uint subId = InternSub(levelParams, levelListId);
        s.Epoch = epoch;
        s.KeyA = (uint)constName.Value;
        s.KeyB = levelListId;
        s.Val = subId;
        return subId;
    }

    public uint InternSub(NameId[] levelParams, uint levelListId)
    {
        if (levelParams.Length == 0) return EmptySub;

        uint h;
        unchecked
        {
            h = (levelListId * 0x9E3779B1u) ^ ((uint)levelParams.Length * 0x85EBCA77u);
            for (int i = 0; i < levelParams.Length; i++)
                h = (h ^ (uint)levelParams[i].Value) * 0xC2B2AE3Du;
        }
        uint hash = Mix(h);

        uint mask = (uint)_subSlots.Length - 1;
        uint slot = hash & mask;
        uint epoch = _epoch;

        while (true)
        {
            ref Slot s = ref _subSlots[slot];
            if (s.Epoch != epoch)
            {
                if (!HasRoom(_subTableCount, _subSlots.Length))
                    throw StoreFull("level substitution table", _subSlots.Length);
                int id = SubCount;
                if (id >= Array.MaxLength)
                    throw StoreFull("level substitutions", Array.MaxLength);
                if (id >= Subs.Length) Array.Resize(ref Subs, NextPoolCapacity(Subs.Length, id + 1));
                SubCount = id + 1;
                Subs[id] = new LevelSubNode(levelParams, levelListId);
                s.Epoch = epoch;
                s.Hash = hash;
                s.Id = (uint)id;
                if (NeedsGrowth(++_subTableCount, _subSlots.Length)) GrowSubs();
                return (uint)id;
            }

            if (s.Hash == hash)
            {
                ref readonly LevelSubNode existing = ref Subs[s.Id];
                if (existing.LevelListId == levelListId
                    && (ReferenceEquals(existing.Params, levelParams)
                        || existing.Params.AsSpan().SequenceEqual(levelParams)))
                    return s.Id;
            }

            slot = (slot + 1) & mask;
        }
    }

    private void GrowSubs()
    {
        int newLen = _subSlots.Length * 2;
        var next = new Slot[newLen];
        uint mask = (uint)newLen - 1;
        uint epoch = _epoch;
        Slot[] old = _subSlots;
        for (int i = 0; i < old.Length; i++)
        {
            if (old[i].Epoch != epoch) continue;
            uint j = old[i].Hash & mask;
            while (next[j].Epoch == epoch) j = (j + 1) & mask;
            next[j] = old[i];
        }
        _subSlots = next;
    }

    // ---- direct-mapped memos (1 probe, exact key check) ------------------

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public bool TryGetLevelSubst(uint subId, LevelId src, out LevelId dst)
    {
        ref readonly Key2ValSlot s = ref _lvlSubstSlots[Hash2(subId, (uint)src.Value) & LevelSubstMask];
        if (s.Epoch == _epoch && s.KeyA == subId && s.KeyB == (uint)src.Value)
        {
            dst = new LevelId((int)s.Val);
            return true;
        }
        dst = default;
        return false;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public void PutLevelSubst(uint subId, LevelId src, LevelId dst)
    {
        ref Key2ValSlot s = ref _lvlSubstSlots[Hash2(subId, (uint)src.Value) & LevelSubstMask];
        s.Epoch = _epoch;
        s.KeyA = subId;
        s.KeyB = (uint)src.Value;
        s.Val = (uint)dst.Value;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public bool TryGetLevelListSubst(uint subId, uint srcListId, out uint dstListId)
    {
        ref readonly Key2ValSlot s = ref _lvlListSubstSlots[Hash2(subId, srcListId) & LevelListSubstMask];
        if (s.Epoch == _epoch && s.KeyA == subId && s.KeyB == srcListId)
        {
            dstListId = s.Val;
            return true;
        }
        dstListId = 0;
        return false;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public void PutLevelListSubst(uint subId, uint srcListId, uint dstListId)
    {
        ref Key2ValSlot s = ref _lvlListSubstSlots[Hash2(subId, srcListId) & LevelListSubstMask];
        s.Epoch = _epoch;
        s.KeyA = subId;
        s.KeyB = srcListId;
        s.Val = dstListId;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public bool TryGetInstForall(uint forallValId, uint argValId, out uint resultValId)
    {
        ref readonly Key2ValSlot s = ref _instForallSlots[Hash2(forallValId, argValId) & InstForallMask];
        if (s.Epoch == _epoch && s.KeyA == forallValId && s.KeyB == argValId)
        {
            resultValId = s.Val;
            return true;
        }
        resultValId = 0;
        return false;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public void PutInstForall(uint forallValId, uint argValId, uint resultValId)
    {
        ref Key2ValSlot s = ref _instForallSlots[Hash2(forallValId, argValId) & InstForallMask];
        s.Epoch = _epoch;
        s.KeyA = forallValId;
        s.KeyB = argValId;
        s.Val = resultValId;
    }

    // ---- DefEq & argument-failure caches ---------------------------------

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static void OrderPair(uint a, uint b, out uint lo, out uint hi)
    {
        if (a <= b) { lo = a; hi = b; }
        else { lo = b; hi = a; }
    }

#if DIESIS_V3
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static ulong ConversionKey(uint a, uint b)
        => a < b ? ((ulong)a << 32) | b : ((ulong)b << 32) | a;

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private ref ConversionEntry Entry(ulong pair)
        => ref _conversions[BucketHash(pair) & DefEqPosMask];

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal Conversion LookupConversion(ulong pair)
    {
        ref readonly ConversionEntry e = ref Entry(pair);
        if (e.Pair != pair) return Conversion.Unknown;
        uint stamp = e.Result == Conversion.Equal ? _epoch : _declEpoch;
        return e.Stamp == stamp ? e.Result : Conversion.Unknown;
    }

    internal void RememberConversion(ulong pair, Conversion result)
    {
        Entry(pair) = new ConversionEntry
        {
            Pair = pair, Result = result,
            Stamp = result == Conversion.Equal ? _epoch : _declEpoch,
        };
    }

    public bool HasDefEqPos(uint a, uint b)
        => LookupConversion(ConversionKey(a, b)) == Conversion.Equal;

    public void PutDefEqPos(uint a, uint b)
        => RememberConversion(ConversionKey(a, b), Conversion.Equal);

    public bool HasDefEqNeg(uint a, uint b, bool speculative = false)
    {
        Conversion v = LookupConversion(ConversionKey(a, b));
        return v == Conversion.Failed || (speculative && v == Conversion.Speculative);
    }

    public void PutDefEqNeg(uint a, uint b, bool speculative = false)
        => RememberConversion(ConversionKey(a, b), speculative ? Conversion.Speculative : Conversion.Failed);

#else
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public bool HasDefEqPos(uint a, uint b)
    {
        OrderPair(a, b, out uint lo, out uint hi);
        ref readonly PairSlot s = ref _defEqPosSlots[Hash2(lo, hi) & DefEqPosMask];
        bool hit = s.Epoch == _epoch && s.Lo == lo && s.Hi == hi;
        return hit;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public void PutDefEqPos(uint a, uint b)
    {
        OrderPair(a, b, out uint lo, out uint hi);
        ref PairSlot s = ref _defEqPosSlots[Hash2(lo, hi) & DefEqPosMask];
        s.Epoch = _epoch;
        s.Lo = lo;
        s.Hi = hi;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public bool HasDefEqNeg(uint a, uint b, bool speculative = false)
    {
        OrderPair(a, b, out uint lo, out uint hi);
        ref readonly NegativePairSlot s = ref _defEqNegSlots[Hash2(lo, hi) & DefEqNegMask];
        return s.Pair.Epoch == _declEpoch && s.Pair.Lo == lo && s.Pair.Hi == hi
            && (speculative || !s.SpeculativeOnly);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public void PutDefEqNeg(uint a, uint b, bool speculative = false)
    {
        OrderPair(a, b, out uint lo, out uint hi);
        ref NegativePairSlot s = ref _defEqNegSlots[Hash2(lo, hi) & DefEqNegMask];
        s.Pair.Epoch = _declEpoch;
        s.Pair.Lo = lo;
        s.Pair.Hi = hi;
        s.SpeculativeOnly = speculative;
    }

#endif
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public bool HasArgFail(uint a, uint b)
    {
        OrderPair(a, b, out uint lo, out uint hi);
        ref readonly PairSlot s = ref _argFailSlots[Hash2(lo, hi) & ArgFailMask];
        return s.Epoch == _declEpoch && s.Lo == lo && s.Hi == hi;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public void PutArgFail(uint a, uint b)
    {
        OrderPair(a, b, out uint lo, out uint hi);
        ref PairSlot s = ref _argFailSlots[Hash2(lo, hi) & ArgFailMask];
        s.Epoch = _declEpoch;
        s.Lo = lo;
        s.Hi = hi;
    }

    // ---- constant value / type / recursor / eval / infer memos -----------

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public bool TryGetConstValue(NameId name, uint levelListId, out uint val)
    {
        ref readonly Key2ValSlot s = ref _constValSlots[Hash2((uint)name.Value, levelListId) & ConstCacheMask];
        if (s.Epoch == _epoch && s.KeyA == (uint)name.Value && s.KeyB == levelListId)
        {
            val = s.Val;
            return true;
        }
        val = 0;
        return false;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public void PutConstValue(NameId name, uint levelListId, uint val)
    {
        ref Key2ValSlot s = ref _constValSlots[Hash2((uint)name.Value, levelListId) & ConstCacheMask];
        s.Epoch = _epoch;
        s.KeyA = (uint)name.Value;
        s.KeyB = levelListId;
        s.Val = val;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public bool TryGetConstType(NameId name, uint levelListId, out uint val)
    {
        ref readonly Key2ValSlot s = ref _constTypeSlots[Hash2((uint)name.Value, levelListId) & ConstCacheMask];
        if (s.Epoch == _epoch && s.KeyA == (uint)name.Value && s.KeyB == levelListId)
        {
            val = s.Val;
            return true;
        }
        val = 0;
        return false;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public void PutConstType(NameId name, uint levelListId, uint val)
    {
        ref Key2ValSlot s = ref _constTypeSlots[Hash2((uint)name.Value, levelListId) & ConstCacheMask];
        s.Epoch = _epoch;
        s.KeyA = (uint)name.Value;
        s.KeyB = levelListId;
        s.Val = val;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public bool TryGetEvalClosed(ExprId expr, uint subId, out uint val)
    {
        uint mask = (uint)_evalClosedSlots.Length - 1;
        uint slot = Hash2(expr.Value, subId) & mask;
        uint epoch = _epoch;
        while (true)
        {
            ref readonly Key2ValSlot s = ref _evalClosedSlots[slot];
            if (s.Epoch != epoch)
            {
                val = 0;
                return false;
            }
            if (s.KeyA == expr.Value && s.KeyB == subId)
            {
                val = s.Val;
                return true;
            }
            slot = (slot + 1) & mask;
        }
    }

    public void PutEvalClosed(ExprId expr, uint subId, uint val)
    {
        uint mask = (uint)_evalClosedSlots.Length - 1;
        uint slot = Hash2(expr.Value, subId) & mask;
        uint epoch = _epoch;
        while (true)
        {
            ref Key2ValSlot s = ref _evalClosedSlots[slot];
            if (s.Epoch != epoch)
            {
                if (!HasRoom(_evalClosedCount, _evalClosedSlots.Length))
                    return;
                s.Epoch = epoch;
                s.KeyA = expr.Value;
                s.KeyB = subId;
                s.Val = val;
                if (NeedsGrowth(++_evalClosedCount, _evalClosedSlots.Length)) GrowEvalClosed();
                return;
            }
            if (s.KeyA == expr.Value && s.KeyB == subId)
            {
                s.Val = val;
                return;
            }
            slot = (slot + 1) & mask;
        }
    }

    private void GrowEvalClosed()
    {
        int newLen = _evalClosedSlots.Length * 2;
        var next = new Key2ValSlot[newLen];
        uint mask = (uint)newLen - 1;
        uint epoch = _epoch;
        Key2ValSlot[] old = _evalClosedSlots;
        for (int i = 0; i < old.Length; i++)
        {
            if (old[i].Epoch != epoch) continue;
            uint j = Hash2(old[i].KeyA, old[i].KeyB) & mask;
            while (next[j].Epoch == epoch) j = (j + 1) & mask;
            next[j] = old[i];
        }
        _evalClosedSlots = next;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static uint OpenGroup(uint expr, uint sub)
    {
        uint key = unchecked(expr * 0x9E3779B1u ^ sub * 0xC2B2AE3Du);
        return key ^ (key >> 16);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static uint OpenExact(uint expr, uint env, uint sub)
    {
        uint key = unchecked(OpenGroup(expr, sub) + env * 0x85EBCA77u);
        return key ^ (key >> 15);
    }

    // Look up an exact entry first, then the latest entry for this expression
    // and substitution. A candidate from another environment still requires
    // agreement on the expression's free variables in the checker.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public bool TryGetEvalOpenCandidate(ExprId expr, uint envId, uint subId, out uint val, out uint candidateEnvId)
    {
        uint mask = (uint)_evalOpenExactSlots.Length - 1;
        uint slot = OpenExact(expr.Value, envId, subId) & mask;
        uint epoch = _epoch;
        while (true)
        {
            ref readonly TripleKeySlot exact = ref _evalOpenExactSlots[slot];
            if (exact.Epoch != epoch) break;
            if (exact.ExprId == expr.Value && exact.EnvId == envId && exact.SubId == subId)
            {
                val = exact.Val;
                candidateEnvId = envId;
                return true;
            }
            slot = (slot + 1) & mask;
        }

        ref readonly TripleKeySlot s = ref _evalOpenSlots[OpenGroup(expr.Value, subId) & EvalOpenMask];
        if (s.Epoch == epoch && s.ExprId == expr.Value && s.SubId == subId)
        {
            val = s.Val;
            candidateEnvId = s.EnvId;
            return true;
        }
        val = 0;
        candidateEnvId = 0;
        return false;
    }

    public void PutEvalOpen(ExprId expr, uint envId, uint subId, uint val)
    {
        uint epoch = _epoch;
        uint mask = (uint)_evalOpenExactSlots.Length - 1;
        uint slot = OpenExact(expr.Value, envId, subId) & mask;
        while (true)
        {
            ref TripleKeySlot exact = ref _evalOpenExactSlots[slot];
            if (exact.Epoch != epoch)
            {
                if (!HasRoom(_evalOpenExactCount, _evalOpenExactSlots.Length))
                    break;
                exact.Epoch = epoch;
                exact.ExprId = expr.Value;
                exact.EnvId = envId;
                exact.SubId = subId;
                exact.Val = val;
                if ((long)(++_evalOpenExactCount) * 10L >= (long)_evalOpenExactSlots.Length * 7L
                    && _evalOpenExactSlots.Length <= Array.MaxLength / 2)
                    GrowEvalOpenExact();
                break;
            }
            if (exact.ExprId == expr.Value && exact.EnvId == envId && exact.SubId == subId)
            {
                exact.Val = val;
                break;
            }
            slot = (slot + 1) & mask;
        }

        ref TripleKeySlot s = ref _evalOpenSlots[OpenGroup(expr.Value, subId) & EvalOpenMask];
        s.Epoch = epoch;
        s.ExprId = expr.Value;
        s.EnvId = envId;
        s.SubId = subId;
        s.Val = val;
    }

    private void GrowEvalOpenExact()
    {
        int newLen = _evalOpenExactSlots.Length * 2;
        var next = new TripleKeySlot[newLen];
        uint mask = (uint)newLen - 1;
        uint epoch = _epoch;
        TripleKeySlot[] old = _evalOpenExactSlots;
        for (int i = 0; i < old.Length; i++)
        {
            if (old[i].Epoch != epoch) continue;
            uint j = OpenExact(old[i].ExprId, old[i].EnvId, old[i].SubId) & mask;
            while (next[j].Epoch == epoch) j = (j + 1) & mask;
            next[j] = old[i];
        }
        _evalOpenExactSlots = next;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public bool TryGetInferCheckOpenCandidate(ExprId expr, uint envId, uint subId, out InferCheckOpenSlot found)
    {
        uint epoch = _epoch;
        uint mask = (uint)_inferCheckOpenExactSlots.Length - 1;
        uint slot = OpenExact(expr.Value, envId, subId) & mask;
        while (true)
        {
            ref readonly InferCheckOpenSlot exact = ref _inferCheckOpenExactSlots[slot];
            if (exact.Epoch != epoch) break;
            if (exact.ExprId == expr.Value && exact.EnvId == envId && exact.SubId == subId)
            {
                found = exact;
                return true;
            }
            slot = (slot + 1) & mask;
        }

        ref readonly InferCheckOpenSlot sup = ref _inferCheckOpenSupSlots[OpenGroup(expr.Value, subId) & InferCheckOpenSupMask];
        if (sup.Epoch == epoch && sup.ExprId == expr.Value && sup.SubId == subId)
        {
            found = sup;
            return true;
        }
        found = default;
        return false;
    }

    // A clear bit rules out both checked tables for this open expression.
    // Collisions only cause an extra lookup with the full key and scope checks.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public bool MayHaveCheckedOpen(ExprId expr)
        => (_checkedOpenBits[(expr.Value >> 6) & (uint)InferCheckOpenSupMask] & (1UL << (int)expr.Value)) != 0;

    public void PutInferCheckOpen(ExprId expr, uint envId, uint subId, uint typeVal, int maxConstOrder, uint uparamSetId)
    {
        _checkedOpenBits[(expr.Value >> 6) & (uint)InferCheckOpenSupMask] |= 1UL << (int)expr.Value;
        uint epoch = _epoch;
        uint mask = (uint)_inferCheckOpenExactSlots.Length - 1;
        uint slot = OpenExact(expr.Value, envId, subId) & mask;
        while (true)
        {
            ref InferCheckOpenSlot s = ref _inferCheckOpenExactSlots[slot];
            if (s.Epoch != epoch)
            {
                if (!HasRoom(_inferCheckOpenExactCount, _inferCheckOpenExactSlots.Length))
                    break;
                s.Epoch = epoch;
                s.ExprId = expr.Value;
                s.EnvId = envId;
                s.SubId = subId;
                s.TypeVal = typeVal;
                s.MaxConstOrder = maxConstOrder;
                s.UParamSetId = uparamSetId;
                if ((long)(++_inferCheckOpenExactCount) * 10L >= (long)_inferCheckOpenExactSlots.Length * 7L
                    && _inferCheckOpenExactSlots.Length <= Array.MaxLength / 2)
                    GrowInferCheckOpenExact();
                break;
            }
            if (s.ExprId == expr.Value && s.EnvId == envId && s.SubId == subId)
            {
                s.TypeVal = typeVal;
                s.MaxConstOrder = maxConstOrder;
                s.UParamSetId = uparamSetId;
                break;
            }
            slot = (slot + 1) & mask;
        }

        ref InferCheckOpenSlot sup = ref _inferCheckOpenSupSlots[OpenGroup(expr.Value, subId) & InferCheckOpenSupMask];
        sup.Epoch = epoch;
        sup.ExprId = expr.Value;
        sup.EnvId = envId;
        sup.SubId = subId;
        sup.TypeVal = typeVal;
        sup.MaxConstOrder = maxConstOrder;
        sup.UParamSetId = uparamSetId;
    }

    private void GrowInferCheckOpenExact()
    {
        int newLen = _inferCheckOpenExactSlots.Length * 2;
        var next = new InferCheckOpenSlot[newLen];
        uint mask = (uint)newLen - 1;
        uint epoch = _epoch;
        InferCheckOpenSlot[] old = _inferCheckOpenExactSlots;
        for (int i = 0; i < old.Length; i++)
        {
            if (old[i].Epoch != epoch) continue;
            uint j = OpenExact(old[i].ExprId, old[i].EnvId, old[i].SubId) & mask;
            while (next[j].Epoch == epoch) j = (j + 1) & mask;
            next[j] = old[i];
        }
        _inferCheckOpenExactSlots = next;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public bool TryGetInferOnlyOpenCandidate(ExprId expr, uint envId, uint subId, int visibleBelow, out uint val, out uint candidateEnvId)
    {
        uint epoch = _epoch;
        ref readonly InferOnlyOpenSlot exact = ref _inferOnlyOpenSlots[OpenExact(expr.Value, envId, subId) & InferOnlyOpenMask];
        if (exact.Epoch == epoch && exact.ExprId == expr.Value && exact.EnvId == envId && exact.SubId == subId
            && exact.MaxConstOrder < visibleBelow)
        {
            val = exact.TypeVal;
            candidateEnvId = envId;
            return true;
        }

        ref readonly InferOnlyOpenSlot sup = ref _inferOnlyOpenSupSlots[OpenGroup(expr.Value, subId) & InferOnlyOpenSupMask];
        if (sup.Epoch == epoch && sup.ExprId == expr.Value && sup.SubId == subId
            && sup.MaxConstOrder < visibleBelow)
        {
            val = sup.TypeVal;
            candidateEnvId = sup.EnvId;
            return true;
        }
        val = 0;
        candidateEnvId = 0;
        return false;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public void PutInferOnlyOpen(ExprId expr, uint envId, uint subId, uint typeVal, int maxConstOrder)
    {
        uint epoch = _epoch;
        ref InferOnlyOpenSlot s = ref _inferOnlyOpenSlots[OpenExact(expr.Value, envId, subId) & InferOnlyOpenMask];
        s.Epoch = epoch;
        s.ExprId = expr.Value;
        s.EnvId = envId;
        s.SubId = subId;
        s.TypeVal = typeVal;
        s.MaxConstOrder = maxConstOrder;

        ref InferOnlyOpenSlot sup = ref _inferOnlyOpenSupSlots[OpenGroup(expr.Value, subId) & InferOnlyOpenSupMask];
        sup = s;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public bool TryGetLamCheck(ExprId expr, uint envId, uint subId, uint expectedVal, out LamCheckSlot found)
    {
        ref readonly LamCheckSlot s = ref _lamCheckSlots[Hash4(expr.Value, envId, subId, expectedVal) & LamCheckMask];
        if (s.Epoch == _epoch && s.ExprId == expr.Value && s.EnvId == envId
            && s.SubId == subId && s.ExpectedVal == expectedVal)
        {
            found = s;
            return true;
        }
        found = default;
        return false;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public void PutLamCheck(ExprId expr, uint envId, uint subId, uint expectedVal, int maxConstOrder, uint uparamSetId)
    {
        ref LamCheckSlot s = ref _lamCheckSlots[Hash4(expr.Value, envId, subId, expectedVal) & LamCheckMask];
        s.Epoch = _epoch;
        s.ExprId = expr.Value;
        s.EnvId = envId;
        s.SubId = subId;
        s.ExpectedVal = expectedVal;
        s.MaxConstOrder = maxConstOrder;
        s.UParamSetId = uparamSetId;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public bool TryGetRecRule(NameId recName, int ruleIdx, uint levelListId, out uint val)
    {
        ref readonly RecRuleSlot s = ref _recRuleSlots[Hash3((uint)recName.Value, (uint)ruleIdx, levelListId) & RecRuleMask];
        if (s.Epoch == _epoch && s.RecName == recName.Value && s.RuleIdx == ruleIdx && s.LevelListId == levelListId)
        {
            val = s.Val;
            return true;
        }
        val = 0;
        return false;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public void PutRecRule(NameId recName, int ruleIdx, uint levelListId, uint val)
    {
        ref RecRuleSlot s = ref _recRuleSlots[Hash3((uint)recName.Value, (uint)ruleIdx, levelListId) & RecRuleMask];
        s.Epoch = _epoch;
        s.RecName = recName.Value;
        s.RuleIdx = ruleIdx;
        s.LevelListId = levelListId;
        s.Val = val;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public bool TryGetCheckedExpr(ExprId expr, out CheckedExprSlot found)
    {
        ref readonly CheckedExprSlot s = ref _checkedExprSlots[IdBucket(expr.Value) & CheckedExprMask];
        if (s.Epoch == _epoch && s.ExprId == expr.Value)
        {
            found = s;
            return true;
        }
        found = default;
        return false;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public void PutCheckedExpr(ExprId expr, uint typeVal, int maxConstOrder, uint uparamSetId)
    {
        ref CheckedExprSlot s = ref _checkedExprSlots[IdBucket(expr.Value) & CheckedExprMask];
        s.Epoch = _epoch;
        s.ExprId = expr.Value;
        s.TypeVal = typeVal;
        s.MaxConstOrder = maxConstOrder;
        s.UParamSetId = uparamSetId;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public bool TryGetInferOnly(ExprId expr, int visibleBelow, out uint typeVal)
    {
        ref readonly InferOnlySlot s = ref _inferOnlySlots[IdBucket(expr.Value, 0xA5A5A5A5u) & InferOnlyMask];
        if (s.Epoch == _epoch && s.ExprId == expr.Value && s.MaxConstOrder < visibleBelow)
        {
            typeVal = s.TypeVal;
            return true;
        }
        typeVal = 0;
        return false;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public void PutInferOnly(ExprId expr, uint typeVal, int maxConstOrder)
    {
        ref InferOnlySlot s = ref _inferOnlySlots[IdBucket(expr.Value, 0xA5A5A5A5u) & InferOnlyMask];
        s.Epoch = _epoch;
        s.ExprId = expr.Value;
        s.TypeVal = typeVal;
        s.MaxConstOrder = maxConstOrder;
    }
}
