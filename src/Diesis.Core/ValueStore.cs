// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Buffers;
using System.Collections.Generic;
using System.Numerics;
using System.Runtime;
using System.Runtime.CompilerServices;
using System.Runtime.InteropServices;
using System.Runtime.Intrinsics;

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
    // A demand hint on an application, a constant or a projection that a
    // field was read from. Never part of the interning key.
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
    // The value's memo sits beside its key in one 32-byte record. A new
    // node written whole starts with an empty memo, and one array index
    // reaches both. Read it through ValueStore.Memos.
    public ValMemo Memo;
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

internal readonly struct LevelSubNode
{
    public readonly NameId[] Params;
    public readonly uint LevelListId;
#if DIESIS_V5
    public readonly int Param0;
    public readonly int Param1;
    public readonly int Param2;
    public readonly LevelId Val0;
    public readonly LevelId Val1;
    public readonly LevelId Val2;

    // The substitution to use: this one, or the empty one if every parameter stands for itself.
    public readonly uint Use;

    public LevelSubNode(NameId[] levelParams, uint levelListId)
    {
        Params = levelParams;
        LevelListId = levelListId;
        Param0 = -1;
        Param1 = -1;
        Param2 = -1;
        Val0 = default;
        Val1 = default;
        Val2 = default;
        Use = 0;
    }

    public LevelSubNode(NameId[] levelParams, uint levelListId, ReadOnlySpan<LevelId> values, uint use)
    {
        Use = use;
        Params = levelParams;
        LevelListId = levelListId;
        int n = levelParams.Length < values.Length ? levelParams.Length : values.Length;
        if (n > 0) { Param0 = levelParams[0].Value; Val0 = values[0]; } else { Param0 = -1; Val0 = default; }
        if (n > 1) { Param1 = levelParams[1].Value; Val1 = values[1]; } else { Param1 = -1; Val1 = default; }
        if (n > 2) { Param2 = levelParams[2].Value; Val2 = values[2]; } else { Param2 = -1; Val2 = default; }
    }
#else
    public LevelSubNode(NameId[] levelParams, uint levelListId)
    {
        Params = levelParams;
        LevelListId = levelListId;
    }
#endif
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
#if DIESIS_V5
    private int _nodesLimit;
#endif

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
#if DIESIS_V5
        long next = current == 0 ? 16L : (current < 131_072 ? (long)current * 4L : (long)current * 2L);
#else
        long next = current == 0 ? 16L : (long)current * 2L;
#endif
        while (next < required) next *= 2L;
        if (next > Array.MaxLength) next = Array.MaxLength;
        return (int)next;
    }

    private static BudgetExceededException StoreFull(string what, int limit)
        => new($"The value store {what} reached its capacity of {limit:N0} entries and cannot grow further.");

    // Fixed power-of-two direct-mapped cache masks (compact scratch stores shift down by 3 bits
    // to stay well inside SOH; exceeding a cache size only evicts a slot and never changes any verdict).
    private readonly uint EvalOpenMask;
    private readonly uint CheckedExprMask;
    private readonly uint InferOnlyMask;
    private readonly uint InferCheckOpenSupMask;
    private readonly uint InferOnlyOpenMask;
    private readonly uint InferOnlyOpenSupMask;
    private readonly uint LamCheckMask;
    private readonly uint DefEqPosMask;
#if !DIESIS_V3
    private readonly uint DefEqNegMask;
#endif
    private readonly uint ArgFailMask;
    private readonly uint InstForallMask;
    private readonly uint ConstCacheMask;
    private readonly uint SubFastMask;
    private readonly uint RecRuleMask;
    private readonly uint LevelSubstMask;
    private readonly uint LevelListSubstMask;
    private readonly uint EvalConstMask;
    private readonly uint IdentLevelListMask;
#if !DIESIS_V5
    private readonly uint EnvPushMask;
#endif

    // ---- value storage ---------------------------------------------------

    public ValNode[] Nodes;
#if DIESIS_V5
    /// <summary>The memo half of each node, indexed like <see cref="Nodes"/>.</summary>
    public MemoView Memos
    {
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        get => new(Nodes);
    }

    internal readonly struct MemoView(ValNode[] nodes)
    {
        private readonly ValNode[] _nodes = nodes;

        public ref ValMemo this[uint id]
        {
            [MethodImpl(MethodImplOptions.AggressiveInlining)]
            get => ref _nodes[id].Memo;
        }

        public ref ValMemo this[int id]
        {
            [MethodImpl(MethodImplOptions.AggressiveInlining)]
            get => ref _nodes[id].Memo;
        }
    }
#else
    public ValMemo[] Memos;
#endif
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
    private readonly record struct RefLiteralKey(LiteralKind Kind, BigInteger Big, string? Str)
    {
        // Results of arithmetic reach millions of bits, and each is looked up
        // once. The hash only picks a bucket: equality compares every bit.
        public override int GetHashCode()
            => Kind == LiteralKind.Nat ? HashNat(Big) : string.GetHashCode(Str);
    }

    // Beyond this size the copy of the digits would cost more memory than it is worth.
    private const int MostHashedBytes = 1 << 20;

    internal static int HashNat(BigInteger value)
    {
        int length = value.GetByteCount(isUnsigned: true);
        if (length > MostHashedBytes) return value.GetHashCode();
        int room = (length + 31) & ~31;
        byte[]? rented = null;
        Span<byte> bytes = room <= 256 ? stackalloc byte[256] : (rented = ArrayPool<byte>.Shared.Rent(room));
        bytes = bytes[..room];
        value.TryWriteBytes(bytes, out int written, isUnsigned: true);
        bytes[written..].Clear();

        // Each multiplier is odd, so a step loses nothing of what it read.
        Vector256<uint> state = Vector256.Create((uint)length);
        ReadOnlySpan<Vector256<uint>> blocks = MemoryMarshal.Cast<byte, Vector256<uint>>(bytes);
        if (blocks.Length >= 8)
        {
            // Four states side by side for long numerals: none waits for another's product.
            Vector256<uint> second = state + Vector256<uint>.One, third = second + Vector256<uint>.One, fourth = third + Vector256<uint>.One;
            for (; blocks.Length >= 4; blocks = blocks[4..])
            {
                state = (state ^ blocks[0]) * 0x9E3779B1u;
                second = (second ^ blocks[1]) * 0x9E3779B1u;
                third = (third ^ blocks[2]) * 0x9E3779B1u;
                fourth = (fourth ^ blocks[3]) * 0x9E3779B1u;
                state ^= state >>> 15;
                second ^= second >>> 15;
                third ^= third >>> 15;
                fourth ^= fourth >>> 15;
            }
            foreach (Vector256<uint> other in (ReadOnlySpan<Vector256<uint>>)[second, third, fourth])
            {
                Vector256<uint> joined = (state ^ other) * 0x9E3779B1u;
                state = joined ^ (joined >>> 15);
            }
        }
        foreach (Vector256<uint> block in blocks)
        {
            Vector256<uint> mixed = (state ^ block) * 0x9E3779B1u;
            state = mixed ^ (mixed >>> 15);
        }
        if (rented is not null) ArrayPool<byte>.Shared.Return(rented);

        uint hash = 0;
        foreach (ulong part in MemoryMarshal.Cast<Vector256<uint>, ulong>(new ReadOnlySpan<Vector256<uint>>(in state)))
            hash = BitOperations.Crc32C(hash, part);
        return (int)hash;
    }

    // ---- epoch stamps ----------------------------------------------------

#if DIESIS_V5
    // Session facts about a type value: whether it is a proposition, and
    // whether every inhabitant is equal by unit-like eta. A value id names
    // the same value until the session epoch advances.
    internal const byte PropFact = 0;
    internal const byte UnitLikeFact = 1;

    private struct TypeFactSlot
    {
        public uint Epoch;
        public uint Key;
        public byte Kind;
        public bool Holds;
    }

    private readonly TypeFactSlot[] _typeFacts;

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private ref TypeFactSlot TypeFact(uint val, byte kind)
        => ref _typeFacts[(val * 2u + kind) & (uint)(_typeFacts.Length - 1)];

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal bool TryGetTypeFact(uint val, byte kind, out bool holds)
    {
        ref TypeFactSlot slot = ref TypeFact(val, kind);
        holds = slot.Holds;
        return slot.Epoch == _epoch && slot.Key == val && slot.Kind == kind;
    }

    internal void PutTypeFact(uint val, byte kind, bool holds)
        => TypeFact(val, kind) = new TypeFactSlot { Epoch = _epoch, Key = val, Kind = kind, Holds = holds };
#endif

    private uint _epoch = 1;

    // Level lists, substitutions of levels and what they gave are facts about levels alone. They
    // have a stamp of their own and stay when the values go, unless the caller says otherwise.
    private uint _levelEpoch = 1;
    private bool _levelsKept;
    private uint _declEpoch = 1;
    // An equality has the stamp of its session. A failure has the number of its declaration
    // above every such stamp, and answers from the first declaration of the session on. After a
    // question from outside a declaration, which has no second attempt, it answers no more.
    private const uint FailureStamp = 1u << 31;
    private uint _failuresFrom = FailureStamp | 1;
#if DIESIS_V5
    internal uint Epoch => _epoch;
#endif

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

#if DIESIS_V5
    // The top five bits of a hash in this table are a tag. It gives the
    // number of arguments of an application, or MoreArguments for the longer
    // ones, and KindTag plus the kind of any other value. Every constructor
    // makes its hash with SpineHash or KindHash, and the tag is never zero.
    // So a slot with the hash that is asked for is in use and holds a value
    // of that kind and length. The other fields still have to be compared.
    private const int TagShift = 27;
    private const uint HashBits = (1u << TagShift) - 1;
    private const uint MoreArguments = 9;
    private const uint KindTag = 16;

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static uint SpineTag(int length)
        => (length is > 0 and < (int)MoreArguments ? (uint)length : MoreArguments) << TagShift;

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static uint KindHash(ValKind kind, uint hash)
        => (hash & HashBits) | ((KindTag + (uint)kind) << TagShift);
#endif

    private ValueSlot[] _valSlots;
#if !DIESIS_V5
    private int _valTableCount;
#endif
#if DIESIS_V5
    // All five value constructors insert at most one key per value id, and
    // id zero has none. The id count therefore bounds the table count.
    // Grow when it reaches 50%. At the final table size the node ceiling
    // keeps the table at most half full.
    private int _growValuesAt;

    // The first id a fixed-arity application cannot take without growing
    // the nodes or the table. Both setters below keep it current.
    private int _appLimit;

    private void SetValueThreshold()
    {
        _growValuesAt = _valSlots.Length == MaxTableSlots
            ? int.MaxValue : _valSlots.Length / 2;
        _appLimit = Math.Min(_nodesLimit, _growValuesAt);
    }

    private void SetNodesLimit()
    {
        _nodesLimit = Math.Min(_maxValues, Nodes.Length);
        _appLimit = Math.Min(_nodesLimit, _growValuesAt);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private void PublishValue(ref ValueSlot slot, uint hash, uint id)
    {
        slot.Hash = hash;
        slot.Id = id;
        if (ValueCount >= _growValuesAt) GrowValTable();
    }

    // Make room for one application before its slot is chosen again. The
    // caller holds no slot, node or spine reference across this call.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private void ReserveApplication(int arity)
    {
        EnsureValAndSpine(ValueCount, arity);
        while (ValueCount >= _growValuesAt) GrowValTable();
    }

    private struct Key1EpochSlot
    {
        public uint Epoch;
        public uint Key;
        public uint Id;
    }

    private const int SmallNatLimit = 64;
    private readonly uint[] _smallNatVals = new uint[SmallNatLimit];
    private bool _hasSmallNat;

    // Exact epoch-stamped table for monomorphic constants (NameId -> ValId).
    // Shared by MkConstMono and EvalConst so monomorphic lookups bypass
    // Hash2, _evalConstSlots, Hash5, _valSlots and Nodes[].
    private Key1EpochSlot[] _constMonoSlots;
    private int _constMonoCount;

    // Exact epoch-stamped table for polymorphic constants ((NameId, LevelListId) -> ValId),
    // keeping hot polymorphic constant heads out of _valSlots and avoiding Nodes[] chases.
    private Key2ValSlot[] _constPolySlots;
    private int _constPolyCount;

    // Direct-mapped epoch-stamped cache for 1-element level lists (LevelId -> ValLevelListId).
    private readonly MonoSlot[] _lvlList1Slots;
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

    internal struct Key2ValSlot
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
#if DIESIS_V5
    private readonly Key2ValSlot[] _trimSlots;
#endif
#if DIESIS_V5 && DIESIS_GRAPH
    private TripleKeySlot[] _evalOpenSlots;
    private ulong[] _checkedOpenBits;
    private readonly ulong[] _checkedClosedBits;
    private InferCheckOpenSlot[] _inferCheckOpenSupSlots;
#else
    private readonly TripleKeySlot[] _evalOpenSlots;
    private readonly ulong[] _checkedOpenBits;
    private readonly InferCheckOpenSlot[] _inferCheckOpenSupSlots;
#endif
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

    public ValueStore(int initialCapacity = 2_048, int maxValues = 0, int cacheShift = 0, int sessionValues = 0, int valueRoom = 0)
    {
        _maxValues = maxValues > 0 ? Math.Min(maxValues, DefaultMaxValues) : DefaultMaxValues;
        int s = Math.Clamp(cacheShift, 0, 5);
        int sharedShift = s;
#if DIESIS_V5
        // Longer V5 sessions reuse conversions, constants and substitutions
        // across declarations. Keep the smaller scratch stores unchanged.
        if (s == 0) sharedShift = -3;
#endif
        EvalOpenMask = (1u << (14 - s)) - 1;
#if DIESIS_V5
        CheckedExprMask = (1u << (s == 0 ? 18 : 14 - sharedShift)) - 1;
#else
        CheckedExprMask = (1u << (14 - sharedShift)) - 1;
#endif
        InferOnlyMask = (1u << (13 - s)) - 1;
        InferCheckOpenSupMask = (1u << (13 - s)) - 1;
        InferOnlyOpenMask = (1u << (12 - s)) - 1;
        InferOnlyOpenSupMask = (1u << (12 - s)) - 1;
        LamCheckMask = (1u << (11 - s)) - 1;
#if DIESIS_V5
        // Longer sessions reuse conversions across declarations. Scratch
        // stores still use their original cache shift.
        DefEqPosMask = (1u << (s == 0 ? 20 : 15 - s)) - 1;
#else
        DefEqPosMask = (1u << (15 - sharedShift)) - 1;
#endif
#if !DIESIS_V3
        DefEqNegMask = (1u << (13 - s)) - 1;
#endif
        ArgFailMask = (1u << (12 - s)) - 1;
        InstForallMask = (1u << (13 - s)) - 1;
#if DIESIS_V5
        ConstCacheMask = (1u << (s == 0 ? 17 : 13 - sharedShift)) - 1;
        SubFastMask = (1u << (s == 0 ? 18 : 11 - sharedShift)) - 1;
        RecRuleMask = (1u << (10 - s)) - 1;
        LevelSubstMask = (1u << (s == 0 ? 17 : 12 - sharedShift)) - 1;
        LevelListSubstMask = (1u << (s == 0 ? 20 : 12 - sharedShift)) - 1;
        EvalConstMask = (1u << (s == 0 ? 20 : 12 - sharedShift)) - 1;
        IdentLevelListMask = (1u << (s == 0 ? 18 : 12 - sharedShift)) - 1;
#else
        ConstCacheMask = (1u << (13 - sharedShift)) - 1;
        SubFastMask = (1u << (11 - sharedShift)) - 1;
        RecRuleMask = (1u << (10 - s)) - 1;
        LevelSubstMask = (1u << (12 - sharedShift)) - 1;
        LevelListSubstMask = (1u << (12 - sharedShift)) - 1;
        EvalConstMask = (1u << (12 - sharedShift)) - 1;
        IdentLevelListMask = (1u << (12 - sharedShift)) - 1;
#endif

#if DIESIS_V5
        // Graph builds already intern every push in InternBinding.
        _lambdaSlots = new TripleKeySlot[1 << (12 - s)];
        _copiedLambdaSlots = new TripleKeySlot[1 << (12 - s)];
#if DIESIS_GRAPH
        _exactClosures = LargePages.NewArray<ExactClosure>(1 << (s == 0 ? 18 : 10 - s));
#endif
        _sortSlots = new MonoSlot[1 << (10 - s)];
#if DIESIS_V5
        _typeFacts = new TypeFactSlot[1 << (12 - s)];
#endif
#else
        EnvPushMask = (1u << (14 - s)) - 1;
        _envPushSlots = new Key2ValSlot[(int)EnvPushMask + 1];
#endif
        _evalConstSlots = LargePages.NewArray<Key2ValSlot>((int)EvalConstMask + 1);
        _identLevelListSlots = LargePages.NewArray<MonoSlot>((int)IdentLevelListMask + 1);
        _lvlSubstSlots = LargePages.NewArray<Key2ValSlot>((int)LevelSubstMask + 1);
        _lvlListSubstSlots = LargePages.NewArray<Key2ValSlot>((int)LevelListSubstMask + 1);
        _constValSlots = LargePages.NewArray<Key2ValSlot>((int)ConstCacheMask + 1);
        _constTypeSlots = LargePages.NewArray<Key2ValSlot>((int)ConstCacheMask + 1);
        _subFastSlots = LargePages.NewArray<Key2ValSlot>((int)SubFastMask + 1);
        _instForallSlots = LargePages.NewArray<Key2ValSlot>((int)InstForallMask + 1);
#if DIESIS_V5
        _trimSlots = new Key2ValSlot[1 << (12 - s)];
#endif
#if DIESIS_V5 && DIESIS_GRAPH
        _evalOpenSlots = [];
        _checkedOpenBits = LargePages.NewArray<ulong>((int)InferCheckOpenSupMask + 1);
        _checkedClosedBits = new ulong[4096];
        _inferCheckOpenSupSlots = [];
#else
        _evalOpenSlots = new TripleKeySlot[(int)EvalOpenMask + 1];
        _checkedOpenBits = LargePages.NewArray<ulong>((int)InferCheckOpenSupMask + 1);
        _inferCheckOpenSupSlots = new InferCheckOpenSlot[(int)InferCheckOpenSupMask + 1];
#endif
        _inferOnlyOpenSlots = new InferOnlyOpenSlot[(int)InferOnlyOpenMask + 1];
        _inferOnlyOpenSupSlots = new InferOnlyOpenSlot[(int)InferOnlyOpenSupMask + 1];
        _lamCheckSlots = new LamCheckSlot[(int)LamCheckMask + 1];
#if DIESIS_V3
        _conversions = LargePages.NewArray<ConversionEntry>((int)DefEqPosMask + 1);
#else
        _defEqPosSlots = new PairSlot[(int)DefEqPosMask + 1];
        _defEqNegSlots = new NegativePairSlot[(int)DefEqNegMask + 1];
#endif
        _argFailSlots = LargePages.NewArray<PairSlot>((int)ArgFailMask + 1);
        _recRuleSlots = LargePages.NewArray<RecRuleSlot>((int)RecRuleMask + 1);
        _checkedExprSlots = LargePages.NewArray<CheckedExprSlot>((int)CheckedExprMask + 1);
        _inferOnlySlots = LargePages.NewArray<InferOnlySlot>((int)InferOnlyMask + 1);

        int cap = Math.Max(2_048, (int)BitOperations.RoundUpToPowerOf2((uint)initialCapacity));
#if DIESIS_V5
        bool largeMain = s == 0 && cap >= 65_536;
        // The size the tables would reach within a session of this many values, taken at once.
        int room = largeMain ? Math.Max(cap, (int)BitOperations.RoundUpToPowerOf2((uint)Math.Clamp(sessionValues, 0, 1 << 20))) : cap;
        // A session over a large part of a large file has its room from the start. Growing would
        // copy each table several times, and what is never touched here takes no memory. The
        // shares are those of the workers of all of Mathlib, rounded up; each still grows. With
        // these, a value of the room takes 120 bytes (BytesReservedForValue).
        bool longSession = largeMain && valueRoom > room;
        _longSession = longSession;
        if (longSession) room = (int)BitOperations.RoundUpToPowerOf2((uint)Math.Min(valueRoom, TypeChecker.MostValueRoom));
        Nodes = LargePages.NewArray<ValNode>(room);
        SetNodesLimit();
        SpinePool = LargePages.NewArray<uint>(longSession ? room * 4 : room * 2);
        Envs = LargePages.NewArray<EnvNode>(longSession ? room / 2 : room);
        EnvPool = LargePages.NewArray<uint>(longSession ? room * 2 : largeMain ? room * 4 : cap * 2);
#else
        Nodes = LargePages.NewArray<ValNode>(cap);
        Memos = new ValMemo[cap];
        SpinePool = LargePages.NewArray<uint>(cap * 2);
        Envs = LargePages.NewArray<EnvNode>(cap);
        EnvPool = LargePages.NewArray<uint>(cap * 2);
#endif

        LevelPool = new LevelId[2048];
        LevelListStart = new int[1024];
        LevelListLen = new int[1024];
        Subs = new LevelSubNode[512];

#if DIESIS_V5
        _valSlots = LargePages.NewArray<ValueSlot>(largeMain ? room == cap ? cap * 4 : room * 2 : cap * 2);
        SetValueThreshold();
        _constMonoSlots = new Key1EpochSlot[largeMain ? 4096 : 512];
        _constPolySlots = LargePages.NewArray<Key2ValSlot>(longSession ? room / 8 : largeMain ? 16384 : 1024);
        _lvlList1Slots = new MonoSlot[1 << (s == 0 ? 13 : 11 - s)];
#else
        _valSlots = LargePages.NewArray<ValueSlot>(cap * 2);
#endif
#if DIESIS_V5
        _envFrameSlots = LargePages.NewArray<Slot>(longSession ? room / 4 : cap);
#else
        _envFrameSlots = LargePages.NewArray<Slot>(cap);
#endif
        _lvlListSlots = new Slot[2048];
        _subSlots = new Slot[1024];
#if DIESIS_V5
        _canonLocalSlots = LargePages.NewArray<CanonLocalSlot>(longSession ? room / 8 : largeMain ? 16384 : 2048);
#else
        _canonLocalSlots = new CanonLocalSlot[2048];
#endif
        _evalClosedSlots = LargePages.NewArray<Key2ValSlot>(cap * 2);
#if DIESIS_GRAPH
#if DIESIS_V5
        int closures = longSession ? room / 2 : largeMain ? room : 2048;
        Graph = LargePages.NewArray<Closure>(closures);
        Graph[0] = default;
        _graphIndex = LargePages.NewArray<int>(closures * 2);
        _pushSlots = LargePages.NewArray<Key2ValSlot>(longSession ? room / 4 : largeMain ? 32768 : 2048);
        if (longSession) _captures = LargePages.NewArray<uint>(room * 2);
        SetPushThreshold();
        _agreements = LargePages.NewArray<CaptureAgreement>(s == 0 ? 16384 : 4096);
#else
        Graph = new Closure[2048];
        _graphIndex = new int[4096];
        _pushIndex = new uint[2048];
#endif
#endif
#if DIESIS_V5 && DIESIS_GRAPH
        _evalOpenExactSlots = [];
        _inferCheckOpenExactSlots = [];
#else
        _evalOpenExactSlots = new TripleKeySlot[cap];
        _inferCheckOpenExactSlots = new InferCheckOpenSlot[cap];
#endif

#if DIESIS_GRAPH
        _recentClosure = LargePages.NewArray<int>(s == 0 ? 262_144 : 65_536);
#endif
#if DIESIS_V5
        if (largeMain && sessionValues != 0) AdviseTables();
#endif
        InitSentinels();
    }

#if DIESIS_V5
    /// <summary>What a store reserves for each value of a <c>valueRoom</c>, in bytes.</summary>
    internal const int BytesReservedForValue = 120;

    // Those of Abandon. The small ones among them stay as they are.
    private void AdviseTables()
    {
        LargePages.Advise(Nodes);
        LargePages.Advise(SpinePool);
        LargePages.Advise(Envs);
        LargePages.Advise(EnvPool);
        LargePages.Advise(_valSlots);
        LargePages.Advise(_envFrameSlots);
        LargePages.Advise(_evalConstSlots);
        LargePages.Advise(_lvlSubstSlots);
        LargePages.Advise(_lvlListSubstSlots);
        LargePages.Advise(_constValSlots);
        LargePages.Advise(_constTypeSlots);
        LargePages.Advise(_subFastSlots);
        LargePages.Advise(_checkedExprSlots);
        LargePages.Advise(_conversions);
        LargePages.Advise(_identLevelListSlots);
        LargePages.Advise(_constPolySlots);
        LargePages.Advise(_evalClosedSlots);
        LargePages.Advise(_canonLocalSlots);
#if DIESIS_GRAPH
        LargePages.Advise(Graph);
        LargePages.Advise(_graphIndex);
        LargePages.Advise(_captures);
        LargePages.Advise(_pushSlots);
        LargePages.Advise(_exactClosures);
#endif
    }
#endif

    private void InitSentinels()
    {
        Nodes[0] = new ValNode { Meta = (uint)ValKind.Dummy };
#if !DIESIS_V5
        Memos[0] = default;
#endif
        ValueCount = 1;
        SpinePoolCount = 0;

        Envs[0] = new EnvNode { Meta = EnvNode.FrameBit, A = 0, B = 0 };
        EnvCount = 1;
        EnvPoolCount = 0;

        if (!_levelsKept)
        {
            LevelListStart[0] = 0;
            LevelListLen[0] = 0;
            LevelListCount = 1;
            LevelPoolCount = 0;

            Subs[0] = new LevelSubNode([], EmptyLevelList);
            SubCount = 1;
        }
        _levelsKept = false;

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
#if DIESIS_V5
            || _constMonoSlots.Length > trimCap
            || _constPolySlots.Length > trimCap
#endif
#if DIESIS_GRAPH
            || Graph.Length > trimCap * 2
#if DIESIS_V5
            || _pushSlots.Length > trimCap * 2
            || _captures.Length > trimCap * 2
#else
            || _pushIndex.Length > trimCap * 2
#endif
#endif
            || _evalOpenExactSlots.Length > trimCap * 2
            || _inferCheckOpenExactSlots.Length > trimCap * 2;
    }

    /// <summary>Forgets every level list and substitution. Their ids are given out again.</summary>
    private void DropLevels()
    {
        _lvlListTableCount = 0;
        _subTableCount = 0;
        if (++_levelEpoch != 0) return;
        _levelEpoch = 1;
        Array.Clear(_lvlListSlots);
        Array.Clear(_subSlots);
#if DIESIS_V5
        Array.Clear(_lvlList1Slots);
#endif
        Array.Clear(_identLevelListSlots);
        Array.Clear(_lvlSubstSlots);
        Array.Clear(_lvlListSubstSlots);
        Array.Clear(_subFastSlots);
    }

    public void ResetSession(int maxRetainedValues = 131_072, bool compactNow = true, bool keepLevels = false)
    {
#if DIESIS_GRAPH
        ResetGraph();
#endif
        Array.Clear(_checkedOpenBits);
#if DIESIS_V5 && DIESIS_GRAPH
        Array.Clear(_checkedClosedBits);
#endif
        _epoch++;
        if (_epoch - 1 >= FailureStamp - 1)
        {
            _epoch = 1;
            ClearAllSessionTables();
        }

        _declEpoch++;
        if (_declEpoch - 1 >= FailureStamp - 1)
        {
            _declEpoch = 1;
            ClearAllDeclTables();
        }
        _failuresFrom = _declEpoch | FailureStamp;

#if DIESIS_V5
        if (ValueCount > 1) Array.Clear(_valSlots);
#else
        if (_valTableCount != 0) Array.Clear(_valSlots);
        _valTableCount = 0;
#endif
#if DIESIS_V5
        if (_hasSmallNat)
        {
            Array.Clear(_smallNatVals);
            _hasSmallNat = false;
        }
        _constMonoCount = 0;
        _constPolyCount = 0;
#endif
        _envFrameCount = 0;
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
#if DIESIS_V5
            releasedBytes += (long)Nodes.Length * System.Runtime.InteropServices.Marshal.SizeOf<ValNode>()
                + (long)_valSlots.Length * 8;
            _retired.Add(Nodes);
            _retired.Add(_valSlots);
            Nodes = new ValNode[2_048];
            SetNodesLimit();
#else
            releasedBytes += (long)Nodes.Length * System.Runtime.InteropServices.Marshal.SizeOf<ValNode>()
                + (long)Memos.Length * System.Runtime.InteropServices.Marshal.SizeOf<ValMemo>()
                + (long)_valSlots.Length * 8;
            Nodes = new ValNode[2_048];
            Memos = new ValMemo[2_048];
#endif
            _valSlots = new ValueSlot[4_096];
#if DIESIS_V5
            SetValueThreshold();
#endif
        }
#if DIESIS_V5
        if (_constMonoSlots.Length > trimCap)
        {
            releasedBytes += (long)_constMonoSlots.Length * 12;
            _constMonoSlots = new Key1EpochSlot[512];
        }
        if (_constPolySlots.Length > trimCap)
        {
            releasedBytes += (long)_constPolySlots.Length * 16;
            _retired.Add(_constPolySlots);
            _constPolySlots = new Key2ValSlot[1024];
        }
#endif
        if (SpinePool.Length > trimCap * 2)
        {
            releasedBytes += (long)SpinePool.Length * 4;
#if DIESIS_V5
            _retired.Add(SpinePool);
#endif
            SpinePool = new uint[4_096];
        }
        if (Envs.Length > trimCap)
        {
            releasedBytes += (long)Envs.Length * 16 + (long)_envFrameSlots.Length * 8;
#if DIESIS_V5
            _retired.Add(Envs);
            _retired.Add(_envFrameSlots);
#endif
            Envs = new EnvNode[2_048];
            _envFrameSlots = new Slot[2_048];
        }
        if (EnvPool.Length > trimCap * 2)
        {
            releasedBytes += (long)EnvPool.Length * 4;
#if DIESIS_V5
            _retired.Add(EnvPool);
#endif
            EnvPool = new uint[4_096];
        }
        bool longLevels = LevelPool.Length > Math.Max(16_384, trimCap);
        bool manyLists = LevelListStart.Length > Math.Max(8_192, trimCap / 2);
        bool manySubs = Subs.Length > Math.Max(4_096, trimCap / 4);
        _levelsKept = keepLevels && !(longLevels | manyLists | manySubs);
        if (!_levelsKept) DropLevels();
        if (longLevels) { releasedBytes += (long)LevelPool.Length * 4; LevelPool = new LevelId[2_048]; }
        if (manyLists)
        {
            releasedBytes += (long)LevelListStart.Length * 12 + (long)_lvlListSlots.Length * 8;
            LevelListStart = new int[1_024];
            LevelListLen = new int[1_024];
            _lvlListSlots = new Slot[2_048];
        }
        if (manySubs)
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
#if DIESIS_V5
        if (_pushSlots.Length > tableTrim)
        {
            releasedBytes += (long)_pushSlots.Length * 16;
            _retired.Add(_pushSlots);
            _pushSlots = new Key2ValSlot[2048];
            SetPushThreshold();
        }
#else
        if (_pushIndex.Length > tableTrim)
        {
            releasedBytes += (long)_pushIndex.Length * 4;
            _pushIndex = new uint[2048];
        }
#endif
        if (Graph.Length > tableTrim)
        {
            releasedBytes += (long)Graph.Length * 36;
#if DIESIS_V5
            _retired.Add(Graph);
            _retired.Add(_graphIndex);
#endif
            Graph = new Closure[2048];
            _graphIndex = new int[4096];
        }
#if DIESIS_V5
        if (_captures.Length > tableTrim)
        {
            releasedBytes += (long)_captures.Length * 4;
            _retired.Add(_captures);
            _captures = new uint[4096];
        }
#endif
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
#if DIESIS_V5 && DIESIS_GRAPH
        Array.Clear(_checkedClosedBits);
#endif
        _epoch++;
        if (_epoch - 1 >= FailureStamp - 1)
        {
            _epoch = 1;
            ClearAllSessionTables();
        }
        _declEpoch++;
        if (_declEpoch - 1 >= FailureStamp - 1)
        {
            _declEpoch = 1;
            ClearAllDeclTables();
        }
        _failuresFrom = _declEpoch | FailureStamp;

#if DIESIS_V5
        if (ValueCount > 1) Array.Clear(_valSlots);
#endif
        ValueCount = 0;
        SpinePoolCount = 0;
        EnvCount = 0;
        EnvPoolCount = 0;
        LevelPoolCount = 0;
        LevelListCount = 0;
        SubCount = 0;
        RefLiterals.Clear();
        _nextLocalId = 0;

#if !DIESIS_V5
        if (_valTableCount != 0) Array.Clear(_valSlots);
        _valTableCount = 0;
#endif
#if DIESIS_V5
        if (_hasSmallNat)
        {
            Array.Clear(_smallNatVals);
            _hasSmallNat = false;
        }
        _constMonoCount = 0;
        _constPolyCount = 0;
#endif
        _envFrameCount = 0;
        DropLevels();
        _canonLocalCount = 0;
        _evalClosedCount = 0;
        _evalOpenExactCount = 0;
        _inferCheckOpenExactCount = 0;

        InitSentinels();
    }

#if DIESIS_V5
    // Replaced arrays wait here: inside a declaration a span may still read one.
    private readonly RetiredArrays _retired = new();

    /// <summary>
    /// Gives back the arrays this store has outgrown. Only between declarations, when no span
    /// or reference into the store is held by anyone.
    /// </summary>
    internal void ReleaseRetired() => _retired.Release();

    /// <summary>
    /// Gives back the memory of a store that is not used again, now that nothing refers to it.
    /// </summary>
    internal void Abandon()
    {
        _retired.Release();
        LargePages.Discard(Nodes);
        LargePages.Discard(SpinePool);
        LargePages.Discard(Envs);
        LargePages.Discard(EnvPool);
        LargePages.Discard(_valSlots);
        LargePages.Discard(_envFrameSlots);
        LargePages.Discard(_evalConstSlots);
        LargePages.Discard(_lvlSubstSlots);
        LargePages.Discard(_lvlListSubstSlots);
        LargePages.Discard(_constValSlots);
        LargePages.Discard(_constTypeSlots);
        LargePages.Discard(_subFastSlots);
        LargePages.Discard(_checkedExprSlots);
        LargePages.Discard(_conversions);
        LargePages.Discard(_identLevelListSlots);
        LargePages.Discard(_constPolySlots);
        LargePages.Discard(_evalClosedSlots);
        LargePages.Discard(_canonLocalSlots);
        LargePages.Discard(_instForallSlots);
        LargePages.Discard(_argFailSlots);
        LargePages.Discard(_recRuleSlots);
        LargePages.Discard(_inferOnlySlots);
        LargePages.Discard(_checkedOpenBits);
#if DIESIS_GRAPH
        LargePages.Discard(_agreements);
        LargePages.Discard(Graph);
        LargePages.Discard(_graphIndex);
        LargePages.Discard(_captures);
        LargePages.Discard(_pushSlots);
        LargePages.Discard(_exactClosures);
        LargePages.Discard(_recentClosure);
#endif
    }
#endif

    public void NextDeclaration(bool keepFailures = false)
    {
        _declEpoch++;
        if (_declEpoch - 1 >= FailureStamp - 1)
        {
            _declEpoch = 1;
            _failuresFrom = FailureStamp | 1;
            ClearAllDeclTables();
        }
        if (!keepFailures) _failuresFrom = _declEpoch | FailureStamp;
#if DIESIS_V5
        ResetPrimaryFlatEnv();
#endif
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
#if DIESIS_V5
        Array.Clear(_typeFacts);
#endif
        Array.Clear(_envFrameSlots);
        Array.Clear(_canonLocalSlots);
#if !DIESIS_V5
        Array.Clear(_deepReads);
#endif
#if DIESIS_V5
        Array.Clear(_constMonoSlots);
        Array.Clear(_constPolySlots);
        Array.Clear(_lambdaSlots);
        Array.Clear(_copiedLambdaSlots);
        Array.Clear(_sortSlots);
        Array.Clear(_agreements);
#if DIESIS_GRAPH
        Array.Clear(_exactClosures);
        Array.Clear(_pushSlots);
#endif
#else
        Array.Clear(_envPushSlots);
#endif
        Array.Clear(_evalConstSlots);
        Array.Clear(_constValSlots);
        Array.Clear(_constTypeSlots);
        Array.Clear(_instForallSlots);
#if DIESIS_V5
        Array.Clear(_trimSlots);
#endif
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
    internal static uint StartHash(uint a, uint b)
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

    // The sort last interned for this level, under its own id or under the
    // canonical level that InternSortAs was given for it.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public bool TryGetSort(LevelId level, out uint value)
    {
        uint key = (uint)level.Value;
        ref MonoSlot slot = ref _sortSlots[key & (uint)(_sortSlots.Length - 1)];
        value = slot.ValId;
        return slot.Epoch == _epoch && slot.Key == key;
    }

    // Interns the sort of an equivalent canonical level and remembers it for
    // the level as written. Equivalent levels then share one sort value.
    [MethodImpl(MethodImplOptions.NoInlining)]
    public uint InternSortAs(LevelId level, LevelId canonical)
    {
        uint value = MkSort(canonical);
        uint key = (uint)level.Value;
        _sortSlots[key & (uint)(_sortSlots.Length - 1)] = new MonoSlot { Epoch = _epoch, Key = key, ValId = value };
        return value;
    }
#else
    public uint MkSort(LevelId level)
        => InternSimple(ValKind.Sort, isOpen: false, (uint)level.Value, 0, 0, 0);
#endif

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public uint MkNatSmall(ulong n)
    {
#if DIESIS_V5
        if (n < SmallNatLimit)
        {
            uint cached = _smallNatVals[n];
            if (cached != 0) return cached;
            return InternSmallNat((uint)n);
        }
#endif
        return InternSimple(ValKind.LitNatSmall, isOpen: false, (uint)n, (uint)(n >> 32), 0, 0);
    }

#if DIESIS_V5
    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint InternSmallNat(uint n)
    {
        uint id = AllocVal();
        Nodes[id] = new ValNode
        {
            Meta = (uint)ValKind.LitNatSmall,
            A = n,
        };
        _smallNatVals[n] = id;
        _hasSmallNat = true;
        return id;
    }
#endif

    public uint MkLiteral(LiteralValue lit)
    {
        if (lit.Kind == LiteralKind.Nat && !lit.IsBig)
            return MkNatSmall(lit.Small);

        var key = lit.Kind == LiteralKind.Nat
            ? new RefLiteralKey(LiteralKind.Nat, lit.AsBigInteger(), null)
            : new RefLiteralKey(LiteralKind.Str, default, lit.Str);
        // Hashing reads the whole numeral, so one search both finds and adds.
        // Room in the list comes first: nothing after the search can throw
        // and leave a key that names another literal.
        RefLiterals.EnsureCapacity(RefLiterals.Count + 1);
        ref uint idx = ref CollectionsMarshal.GetValueRefOrAddDefault(_refLitIntern, key, out bool known);
        if (!known)
        {
            idx = (uint)RefLiterals.Count;
            RefLiterals.Add(lit);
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
    [MethodImpl(NativeCode.Inline)]
    public uint MkLam(ExprId lamExpr, uint trimmedEnvId, uint subId, bool namesVariable)
    {
        uint hash = Hash4((uint)ValKind.Lam, lamExpr.Value, trimmedEnvId, subId);
#if DIESIS_V5
        hash = KindHash(ValKind.Lam, hash);
        ValueSlot[] slots = _valSlots;
        uint slot = hash & ((uint)slots.Length - 1);
        ref ValueSlot first = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(slots), (nuint)slot);
        if (first.Hash == hash)
        {
            ref readonly ValNode n = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(Nodes), (nuint)first.Id);
            if (n.A == lamExpr.Value && n.B == trimmedEnvId && n.C == subId)
                return first.Id;
        }
        return MkLamSlow(lamExpr, trimmedEnvId, subId, namesVariable, hash);
    }

    [MethodImpl(NativeCode.InlineOnlyThere)]
    private uint MkLamSlow(ExprId lamExpr, uint trimmedEnvId, uint subId, bool namesVariable, uint hash, bool canonical = false)
    {
        ValueSlot[] slots = _valSlots;
        ref ValueSlot slotsRef = ref MemoryMarshal.GetArrayDataReference(slots);
        ref ValNode nodesRef = ref MemoryMarshal.GetArrayDataReference(Nodes);
        nuint mask = (uint)slots.Length - 1;
        nuint slot = hash & mask;
        while (true)
        {
            ref ValueSlot s = ref Unsafe.Add(ref slotsRef, slot);
            uint sid = s.Id;
            if (sid == 0) break;
            if (s.Hash == hash)
            {
                ref readonly ValNode n = ref Unsafe.Add(ref nodesRef, (nuint)sid);
                if (n.A == lamExpr.Value && n.B == trimmedEnvId && n.C == subId)
                    return sid;
            }
            slot = (slot + 1) & mask;
        }
        // A copy of the term with other indices has the same body over the
        // same values. Make both one function, so they compare by id.
        ValueChecker? shapes = Shapes;
        if (shapes is not null && trimmedEnvId != EmptyEnv && !canonical && shapes.MayBeCopy(lamExpr))
        {
            // The table above knows such a function only by the representative.
            // This one keeps the last answers for the exact request.
            ref TripleKeySlot copy = ref CopiedLambda(hash);
            if (copy.Epoch == _epoch && copy.ExprId == lamExpr.Value && copy.EnvId == trimmedEnvId && copy.SubId == subId)
                return copy.Val;
            ulong packed = shapes.Representative(this, lamExpr, trimmedEnvId);
            if (packed != 0)
            {
                ExprId rep = new((uint)(packed >> 32));
                uint env = (uint)packed;
                uint value = MkLamSlow(rep, env, subId, namesVariable, KindHash(ValKind.Lam, Hash4((uint)ValKind.Lam, rep.Value, env, subId)), canonical: true);
                CopiedLambda(hash) = new TripleKeySlot
                {
                    Epoch = _epoch, ExprId = lamExpr.Value, SubId = subId, EnvId = trimmedEnvId, Val = value,
                };
                return value;
            }
        }
        int id = ValueCount;
        if (id >= _nodesLimit)
        {
            GrowNodes(id);
            nodesRef = ref MemoryMarshal.GetArrayDataReference(Nodes);
        }
        ValueCount = id + 1;
        bool open = namesVariable || Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(Envs), (nuint)trimmedEnvId).IsOpen;
        Unsafe.Add(ref nodesRef, (nuint)id) = new ValNode
        {
            Meta = (uint)ValKind.Lam | (open ? ValNode.OpenBit : 0u),
            A = lamExpr.Value,
            B = trimmedEnvId,
            C = subId,
        };
        PublishValue(ref Unsafe.Add(ref slotsRef, slot), hash, (uint)id);
        return (uint)id;
#else
        uint mask = (uint)_valSlots.Length - 1;
        uint slot = hash & mask;
        while (true)
        {
            ref ValueSlot s = ref _valSlots[slot];
            if (s.Id == 0)
            {
                if (!HasRoom(_valTableCount, _valSlots.Length))
                    throw StoreFull("value table", _valSlots.Length);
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
                s.Hash = hash;
                s.Id = id;
                if (NeedsGrowth(++_valTableCount, _valSlots.Length)) GrowValTable();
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
#endif
    }

#if DIESIS_V5
    // Every id in an entry is one of this session, and so is the value.
    private readonly TripleKeySlot[] _copiedLambdaSlots;

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private ref TripleKeySlot CopiedLambda(uint hash)
        => ref _copiedLambdaSlots[(hash ^ (hash >> 16)) & (uint)(_copiedLambdaSlots.Length - 1)];

    // The mask must describe the complete support of this lambda,
    // including variables used only by its domain.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal uint RecentLambda(ExprId expr, uint sub, uint env, uint mask)
    {
        ref readonly TripleKeySlot slot = ref _lambdaSlots[(expr.Value + sub) & (uint)(_lambdaSlots.Length - 1)];
        return slot.Epoch == _epoch && slot.ExprId == expr.Value && slot.SubId == sub
            && (mask == 0 || EnvsAgreeOnSupport(env, slot.EnvId, mask)) ? slot.Val : 0;
    }

    // The same for the very same environment, whatever the support.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal uint RecentLambda(ExprId expr, uint sub, uint env)
    {
        ref readonly TripleKeySlot slot = ref _lambdaSlots[(expr.Value + sub) & (uint)(_lambdaSlots.Length - 1)];
        return slot.Epoch == _epoch && slot.ExprId == expr.Value && slot.SubId == sub && slot.EnvId == env ? slot.Val : 0;
    }

    [MethodImpl(NativeCode.Inline)]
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
#if DIESIS_V5
        return InternSimple2(ValKind.ForallConst, open, domValId, codValId);
#else
        return InternSimple(ValKind.ForallConst, open, domValId, codValId, 0, 0);
#endif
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
#if DIESIS_V5
        uint keyA = (uint)name.Value;
        uint epoch = _epoch;
        Key2ValSlot[] slots = _constPolySlots;
        uint slot = Hash2(keyA, valLevelListId) & ((uint)slots.Length - 1);
        ref Key2ValSlot first = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(slots), (nuint)slot);
        if (first.Epoch == epoch && first.KeyA == keyA && first.KeyB == valLevelListId)
            return first.Val;
        return InternConstPolySlow(keyA, valLevelListId, slot);
    }

    [MethodImpl(NativeCode.InlineOnlyThere)]
    private uint InternConstPolySlow(uint keyA, uint keyB, uint slot)
    {
        uint epoch = _epoch;
        Key2ValSlot[] slots = _constPolySlots;
        uint mask = (uint)slots.Length - 1;
        while (true)
        {
            ref Key2ValSlot s = ref slots[slot];
            if (s.Epoch != epoch)
            {
                if (!HasRoom(_constPolyCount, slots.Length))
                    throw StoreFull("polymorphic constant table", slots.Length);
                uint id = AllocVal();
                Nodes[id] = new ValNode
                {
                    Meta = (uint)ValKind.NeuConst,
                    A = keyA,
                    B = keyB,
                };
                s.Epoch = epoch;
                s.KeyA = keyA;
                s.KeyB = keyB;
                s.Val = id;
                if (NeedsGrowth(++_constPolyCount, slots.Length)) GrowConstPolyTable();
                return id;
            }
            if (s.KeyA == keyA && s.KeyB == keyB) return s.Val;
            slot = (slot + 1) & mask;
        }
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private void GrowConstPolyTable()
    {
        int newLen = _constPolySlots.Length * 2;
        var next = LargePages.NewArray<Key2ValSlot>(newLen);
        uint mask = (uint)newLen - 1;
        uint epoch = _epoch;
        Key2ValSlot[] old = _constPolySlots;
        for (int i = 0; i < old.Length; i++)
        {
            if (old[i].Epoch != epoch) continue;
            uint j = Hash2(old[i].KeyA, old[i].KeyB) & mask;
            while (next[j].Epoch == epoch) j = (j + 1) & mask;
            next[j] = old[i];
        }
        _retired.Add(old);
        _constPolySlots = next;
    }
#else
        return InternSimple(ValKind.NeuConst, isOpen: false, (uint)name.Value, valLevelListId, 0, 0);
    }
#endif

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public uint MkConstMono(NameId name)
#if DIESIS_V5
    {
        uint key = (uint)name.Value;
        uint epoch = _epoch;
        Key1EpochSlot[] slots = _constMonoSlots;
        uint slot = (key ^ (key >> 11)) & ((uint)slots.Length - 1);
        ref Key1EpochSlot first = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(slots), (nuint)slot);
        if (first.Epoch == epoch && first.Key == key) return first.Id;
        return InternConstMonoSlow(key, slot);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint InternConstMonoSlow(uint key, uint slot)
    {
        uint epoch = _epoch;
        Key1EpochSlot[] slots = _constMonoSlots;
        uint mask = (uint)slots.Length - 1;
        while (true)
        {
            ref Key1EpochSlot s = ref slots[slot];
            if (s.Epoch != epoch)
            {
                if (!HasRoom(_constMonoCount, slots.Length))
                    throw StoreFull("constant table", slots.Length);
                uint id = AllocVal();
                Nodes[id] = new ValNode
                {
                    Meta = (uint)ValKind.NeuConst,
                    A = key,
                    B = EmptyLevelList,
                };
                s.Epoch = epoch;
                s.Key = key;
                s.Id = id;
                if (NeedsGrowth(++_constMonoCount, slots.Length)) GrowConstMonoTable();
                return id;
            }
            if (s.Key == key) return s.Id;
            slot = (slot + 1) & mask;
        }
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private void GrowConstMonoTable()
    {
        int newLen = _constMonoSlots.Length * 2;
        var next = LargePages.NewArray<Key1EpochSlot>(newLen);
        uint mask = (uint)newLen - 1;
        uint epoch = _epoch;
        Key1EpochSlot[] old = _constMonoSlots;
        for (int i = 0; i < old.Length; i++)
        {
            if (old[i].Epoch != epoch) continue;
            uint key = old[i].Key;
            uint j = (key ^ (key >> 11)) & mask;
            while (next[j].Epoch == epoch) j = (j + 1) & mask;
            next[j] = old[i];
        }
        _retired.Add(old);
        _constMonoSlots = next;
    }
#else
        => InternSimple(ValKind.NeuConst, isOpen: false, (uint)name.Value, EmptyLevelList, 0, 0);
#endif

    // Where a constant head lies among the values of heads. The ids of the heads are spread by the
    // file, and one head has few substitutions at a time, so their ids serve as they are. Every
    // hit compares the full key.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
#if DIESIS_V5
    private static uint EvalConstPlace(uint expr, uint subId) => unchecked(expr + subId * 8);
#else
    private static uint EvalConstPlace(uint expr, uint subId) => Hash2(expr, subId);
#endif

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public bool TryGetEvalConst(ExprId expr, uint subId, out uint value)
    {
        ref readonly Key2ValSlot slot = ref Unsafe.Add(
            ref MemoryMarshal.GetArrayDataReference(_evalConstSlots),
            (nuint)(EvalConstPlace(expr.Value, subId) & EvalConstMask));
        value = slot.Val;
        return slot.Epoch == _epoch && slot.KeyA == expr.Value && slot.KeyB == subId;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public uint PutEvalConst(ExprId expr, uint subId, uint value)
    {
        Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(_evalConstSlots), (nuint)(EvalConstPlace(expr.Value, subId) & EvalConstMask)) = new Key2ValSlot
        {
            Epoch = _epoch, KeyA = expr.Value, KeyB = subId, Val = value,
        };
        return value;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public bool TryGetIdentLevelList(uint srcListId, out uint dstListId)
    {
        ref readonly MonoSlot s = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(_identLevelListSlots), (nuint)(IdBucket(srcListId) & IdentLevelListMask));
        if (s.Epoch == _levelEpoch && s.Key == srcListId)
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
            Epoch = _levelEpoch,
            Key = srcListId,
            ValId = dstListId,
        };
    }

    public uint MkMVar(uint mvarId)
#if DIESIS_V5
        => InternSimple2(ValKind.NeuMVar, isOpen: true, mvarId, 0);
#else
        => InternSimple(ValKind.NeuMVar, isOpen: true, mvarId, 0, 0, 0);
#endif

    public uint MkProj(NameId structName, uint projIndex, uint targetValId)
#if DIESIS_V5
        => InternSimple3(ValKind.NeuProj, Nodes[targetValId].IsOpen, (uint)structName.Value, projIndex, targetValId);
#else
        => InternSimple(ValKind.NeuProj, Nodes[targetValId].IsOpen, (uint)structName.Value, projIndex, targetValId, 0);
#endif

    [MethodImpl(NativeCode.Inline)]
    public uint MkApp1(uint headValId, uint arg0)
    {
#if DIESIS_V5
        if (Nodes[headValId].Kind == ValKind.NeuApp) return ExtendApp1(headValId, arg0);
        return InternApp1(headValId, arg0);
    }

    // Appending one or two arguments to an existing spine avoids stackalloc
    // buffers, stack cookies, and CopyTo overhead on the hot extension paths.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint ExtendApp1(uint partial, uint arg0)
    {
        ref ValNode nodesRef = ref MemoryMarshal.GetArrayDataReference(Nodes);
        ValNode p = Unsafe.Add(ref nodesRef, (nuint)partial);
        uint head = p.A;
        int prefixLength = (int)p.C;
        int total = prefixLength + 1;
        uint[] pool = SpinePool;
        ref uint poolRef = ref MemoryMarshal.GetArrayDataReference(pool);
        var key = new SpineHash(head, total);
        int pStart = (int)p.B;
        for (int i = 0; i < prefixLength; i++) key.Add(Unsafe.Add(ref poolRef, pStart + i));
        key.Add(arg0);
        uint hash = key.Finish();
        ValueSlot[] slots = _valSlots;
        ref ValueSlot slotsRef = ref MemoryMarshal.GetArrayDataReference(slots);
        nuint mask = (uint)slots.Length - 1;
        nuint slot = hash & mask;
        while (true)
        {
            ref ValueSlot s = ref Unsafe.Add(ref slotsRef, slot);
            uint sid = s.Id;
            if (sid == 0) break;
            if (s.Hash == hash)
            {
                ref readonly ValNode n = ref Unsafe.Add(ref nodesRef, (nuint)sid);
                if (n.A == head && n.C == (uint)total)
                {
                    int b = (int)n.B;
                    if (Unsafe.Add(ref poolRef, b + prefixLength) == arg0
                        && SameWords(MemoryMarshal.CreateReadOnlySpan(ref Unsafe.Add(ref poolRef, b), prefixLength),
                            MemoryMarshal.CreateReadOnlySpan(ref Unsafe.Add(ref poolRef, pStart), prefixLength)))
                        return sid;
                }
            }
            slot = (slot + 1) & mask;
        }
        int id = ValueCount;
        int start;
        int poolCount = SpinePoolCount;
        if (pStart + prefixLength == poolCount)
        {
            if (id >= _nodesLimit || pool.Length - poolCount < 1)
            {
                EnsureValAndSpine(id, 1);
                nodesRef = ref MemoryMarshal.GetArrayDataReference(Nodes);
                poolRef = ref MemoryMarshal.GetArrayDataReference(SpinePool);
            }
            start = pStart;
            Unsafe.Add(ref poolRef, poolCount) = arg0;
            SpinePoolCount = poolCount + 1;
        }
        else
        {
            if (id >= _nodesLimit || pool.Length - poolCount < total)
            {
                EnsureValAndSpine(id, total);
                nodesRef = ref MemoryMarshal.GetArrayDataReference(Nodes);
                pool = SpinePool;
                poolRef = ref MemoryMarshal.GetArrayDataReference(pool);
            }
            start = poolCount;
            pool.AsSpan(pStart, prefixLength).CopyWords(pool.AsSpan(start, prefixLength));
            Unsafe.Add(ref poolRef, start + prefixLength) = arg0;
            SpinePoolCount = start + total;
        }
        ValueCount = id + 1;
        uint open = (p.Meta | Unsafe.Add(ref nodesRef, (nuint)arg0).Meta) & ValNode.OpenBit;
        Unsafe.Add(ref nodesRef, (nuint)id) = new ValNode
        {
            Meta = (uint)ValKind.NeuApp | open,
            A = head,
            B = (uint)start,
            C = (uint)total,
        };
        PublishValue(ref Unsafe.Add(ref slotsRef, slot), hash, (uint)id);
        return (uint)id;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint ExtendApp2(uint partial, uint arg0, uint arg1)
    {
        ValNode p = Nodes[partial];
        uint head = p.A;
        int prefixLength = (int)p.C;
        int total = prefixLength + 2;
        uint[] pool = SpinePool;
        var key = new SpineHash(head, total);
        int pStart = (int)p.B;
        for (int i = 0; i < prefixLength; i++) key.Add(pool[pStart + i]);
        key.Add(arg0);
        key.Add(arg1);
        uint hash = key.Finish();
        ValueSlot[] slots = _valSlots;
        uint mask = (uint)slots.Length - 1;
        uint slot = hash & mask;
        while (true)
        {
            ref ValueSlot s = ref slots[slot];
            if (s.Id == 0)
            {
                uint open = (p.Meta | Nodes[arg0].Meta | Nodes[arg1].Meta) & ValNode.OpenBit;
                int start;
                uint id;
                if (pStart + prefixLength == SpinePoolCount)
                {
                    EnsureSpineCapacity((long)SpinePoolCount + 2);
                    id = AllocVal();
                    start = pStart;
                    uint[] dstPool = SpinePool;
                    int end = SpinePoolCount;
                    dstPool[end] = arg0;
                    dstPool[end + 1] = arg1;
                    SpinePoolCount = end + 2;
                }
                else
                {
                    EnsureSpineCapacity((long)SpinePoolCount + total);
                    id = AllocVal();
                    start = SpinePoolCount;
                    uint[] dstPool = SpinePool;
                    dstPool.AsSpan(pStart, prefixLength).CopyWords(dstPool.AsSpan(start, prefixLength));
                    dstPool[start + prefixLength] = arg0;
                    dstPool[start + prefixLength + 1] = arg1;
                    SpinePoolCount = start + total;
                }
                Nodes[id] = new ValNode
                {
                    Meta = (uint)ValKind.NeuApp | open,
                    A = head,
                    B = (uint)start,
                    C = (uint)total,
                };
                PublishValue(ref s, hash, id);
                return id;
            }
            if (s.Hash == hash)
            {
                ref readonly ValNode n = ref Nodes[s.Id];
                if (n.A == head && n.C == (uint)total)
                {
                    int b = (int)n.B;
                    if (pool[b + prefixLength] == arg0 && pool[b + prefixLength + 1] == arg1
                        && SameWords(pool.AsSpan(b, prefixLength), pool.AsSpan(pStart, prefixLength)))
                        return s.Id;
                }
            }
            slot = (slot + 1) & mask;
        }
    }

    // The caller has already established that the head is flat.
    // A miss passes the empty slot to the allocator. Node and spine growth
    // leave the slot table intact until PublishValue writes the new entry.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal uint InternApp1(uint headValId, uint arg0, bool headClosed = false)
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
#if DIESIS_V5
        ValueSlot[] slots = _valSlots;
        nuint mask = (uint)slots.Length - 1;
        nuint slot = hash & mask;
        while (true)
        {
            ref ValueSlot entry = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(slots), slot);
            if (entry.Hash == hash)
            {
                ref readonly ValNode n = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(Nodes), (nuint)entry.Id);
                if (n.A == headValId
                    && Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(SpinePool), (nuint)n.B) == arg0)
                    return entry.Id;
            }
            else if (entry.Id == 0) break;
            slot = (slot + 1) & mask;
        }
        int id = ValueCount;
        int start = SpinePoolCount;
        if (id >= _appLimit || SpinePool.Length - start < 1)
            return GrowApp1(headValId, arg0, headClosed);
        ref ValNode nodesRef = ref MemoryMarshal.GetArrayDataReference(Nodes);
        ref uint poolRef = ref MemoryMarshal.GetArrayDataReference(SpinePool);
        ValueCount = id + 1;
        SpinePoolCount = start + 1;
        uint open = ((headClosed ? 0u : Unsafe.Add(ref nodesRef, (nuint)headValId).Meta)
            | Unsafe.Add(ref nodesRef, (nuint)arg0).Meta) & ValNode.OpenBit;
        Unsafe.Add(ref poolRef, (nuint)start) = arg0;
        Unsafe.Add(ref nodesRef, (nuint)id) = new ValNode
        {
            Meta = (uint)ValKind.NeuApp | open,
            A = headValId,
            B = (uint)start,
            C = 1u,
        };
        ref ValueSlot added = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(slots), slot);
        added.Hash = hash;
        added.Id = (uint)id;
        return (uint)id;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint GrowApp1(uint headValId, uint arg0, bool headClosed)
    {
        ReserveApplication(1);
        return InternApp1(headValId, arg0, headClosed);
    }
#else
        uint mask = (uint)_valSlots.Length - 1;
        uint slot = hash & mask;
        while (true)
        {
            ref ValueSlot s = ref _valSlots[slot];
            if (s.Id == 0)
            {
                if (!HasRoom(_valTableCount, _valSlots.Length))
                    throw StoreFull("value table", _valSlots.Length);
                uint open = (Nodes[headValId].Meta | Nodes[arg0].Meta) & ValNode.OpenBit;
                EnsureSpineCapacity(SpinePoolCount + 1);
                uint id = AllocVal();
                int start = SpinePoolCount;
                SpinePool[start] = arg0;
                SpinePoolCount = start + 1;
                Nodes[id] = new ValNode
                {
                    Meta = (uint)ValKind.NeuApp | open,
                    A = headValId,
                    B = (uint)start,
                    C = 1u,
                };
                Memos[id] = default;
                s.Hash = hash;
                s.Id = id;
                if (NeedsGrowth(++_valTableCount, _valSlots.Length)) GrowValTable();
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
#endif

    [MethodImpl(NativeCode.Inline)]
    public uint MkApp2(uint headValId, uint arg0, uint arg1)
    {
#if DIESIS_V5
        if (Nodes[headValId].Kind == ValKind.NeuApp) return ExtendApp2(headValId, arg0, arg1);
        return InternApp2(headValId, arg0, arg1);
    }

    // The caller has already established that the head is flat.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal uint InternApp2(uint headValId, uint arg0, uint arg1, bool headClosed = false)
    {
        var key = new SpineHash(headValId, 2);
        key.Add(arg0);
        key.Add(arg1);
        uint hash = key.Finish();
        ValueSlot[] slots = _valSlots;
        nuint mask = (uint)slots.Length - 1;
        nuint slot = hash & mask;
        while (true)
        {
            ref ValueSlot entry = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(slots), slot);
            if (entry.Hash == hash)
            {
                ref readonly ValNode n = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(Nodes), (nuint)entry.Id);
                if (n.A == headValId)
                {
                    ref uint p = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(SpinePool), (nuint)n.B);
                    if (p == arg0 && Unsafe.Add(ref p, 1) == arg1)
                        return entry.Id;
                }
            }
            else if (entry.Id == 0) break;
            slot = (slot + 1) & mask;
        }
        int id = ValueCount;
        int start = SpinePoolCount;
        if (id >= _appLimit || SpinePool.Length - start < 2)
            return GrowApp2(headValId, arg0, arg1, headClosed);
        ref ValNode nodesRef = ref MemoryMarshal.GetArrayDataReference(Nodes);
        ref uint poolRef = ref MemoryMarshal.GetArrayDataReference(SpinePool);
        ValueCount = id + 1;
        SpinePoolCount = start + 2;
        uint open = ((headClosed ? 0u : Unsafe.Add(ref nodesRef, (nuint)headValId).Meta)
            | Unsafe.Add(ref nodesRef, (nuint)arg0).Meta
            | Unsafe.Add(ref nodesRef, (nuint)arg1).Meta) & ValNode.OpenBit;
        ref uint dst = ref Unsafe.Add(ref poolRef, (nuint)start);
        dst = arg0;
        Unsafe.Add(ref dst, 1) = arg1;
        Unsafe.Add(ref nodesRef, (nuint)id) = new ValNode
        {
            Meta = (uint)ValKind.NeuApp | open,
            A = headValId,
            B = (uint)start,
            C = 2u,
        };
        ref ValueSlot added = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(slots), slot);
        added.Hash = hash;
        added.Id = (uint)id;
        return (uint)id;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint GrowApp2(uint headValId, uint arg0, uint arg1, bool headClosed)
    {
        ReserveApplication(2);
        return InternApp2(headValId, arg0, arg1, headClosed);
    }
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

        uint mask = (uint)_valSlots.Length - 1;
        uint slot = hash & mask;
        while (true)
        {
            ref ValueSlot s = ref _valSlots[slot];
            if (s.Id == 0)
            {
                if (!HasRoom(_valTableCount, _valSlots.Length))
                    throw StoreFull("value table", _valSlots.Length);
                uint open = (Nodes[headValId].Meta | Nodes[arg0].Meta | Nodes[arg1].Meta) & ValNode.OpenBit;
                EnsureSpineCapacity(SpinePoolCount + 2);
                uint id = AllocVal();
                int start = SpinePoolCount;
                SpinePool[start] = arg0;
                SpinePool[start + 1] = arg1;
                SpinePoolCount = start + 2;
                Nodes[id] = new ValNode
                {
                    Meta = (uint)ValKind.NeuApp | open,
                    A = headValId,
                    B = (uint)start,
                    C = 2u,
                };
                Memos[id] = default;
                s.Hash = hash;
                s.Id = id;
                if (NeedsGrowth(++_valTableCount, _valSlots.Length)) GrowValTable();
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
#endif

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
            SpinePool.AsSpan((int)hn.B, (int)hn.C).CopyWords(combined);
            args.CopyWords(combined[(int)hn.C..]);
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
    // The caller has already established that the head is flat.
    // Three and four arguments share SpineHash and _valSlots with ExtendSpine
    // while avoiding stack buffers, Span creation, SameWords and CopyTo.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal uint InternApp3(uint headValId, uint arg0, uint arg1, uint arg2, bool headClosed = false)
    {
        var key = new SpineHash(headValId, 3);
        key.Add(arg0);
        key.Add(arg1);
        key.Add(arg2);
        uint hash = key.Finish();
        ValueSlot[] slots = _valSlots;
        nuint mask = (uint)slots.Length - 1;
        nuint slot = hash & mask;
        while (true)
        {
            ref ValueSlot entry = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(slots), slot);
            if (entry.Hash == hash)
            {
                ref readonly ValNode n = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(Nodes), (nuint)entry.Id);
                if (n.A == headValId)
                {
                    ref uint p = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(SpinePool), (nuint)n.B);
                    if (p == arg0 && Unsafe.Add(ref p, 1) == arg1 && Unsafe.Add(ref p, 2) == arg2)
                        return entry.Id;
                }
            }
            else if (entry.Id == 0) break;
            slot = (slot + 1) & mask;
        }
        int id = ValueCount;
        int start = SpinePoolCount;
        if (id >= _appLimit || SpinePool.Length - start < 3)
            return GrowApp3(headValId, arg0, arg1, arg2, headClosed);
        ref ValNode nodesRef = ref MemoryMarshal.GetArrayDataReference(Nodes);
        ref uint poolRef = ref MemoryMarshal.GetArrayDataReference(SpinePool);
        ValueCount = id + 1;
        SpinePoolCount = start + 3;
        uint open = ((headClosed ? 0u : Unsafe.Add(ref nodesRef, (nuint)headValId).Meta)
            | Unsafe.Add(ref nodesRef, (nuint)arg0).Meta
            | Unsafe.Add(ref nodesRef, (nuint)arg1).Meta
            | Unsafe.Add(ref nodesRef, (nuint)arg2).Meta) & ValNode.OpenBit;
        ref uint dst = ref Unsafe.Add(ref poolRef, (nuint)start);
        dst = arg0;
        Unsafe.Add(ref dst, 1) = arg1;
        Unsafe.Add(ref dst, 2) = arg2;
        Unsafe.Add(ref nodesRef, (nuint)id) = new ValNode
        {
            Meta = (uint)ValKind.NeuApp | open,
            A = headValId,
            B = (uint)start,
            C = 3u,
        };
        ref ValueSlot added = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(slots), slot);
        added.Hash = hash;
        added.Id = (uint)id;
        return (uint)id;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint GrowApp3(uint headValId, uint arg0, uint arg1, uint arg2, bool headClosed)
    {
        ReserveApplication(3);
        return InternApp3(headValId, arg0, arg1, arg2, headClosed);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal uint InternApp4(uint headValId, uint arg0, uint arg1, uint arg2, uint arg3, bool headClosed = false)
    {
        var key = new SpineHash(headValId, 4);
        key.Add(arg0);
        key.Add(arg1);
        key.Add(arg2);
        key.Add(arg3);
        uint hash = key.Finish();
        ValueSlot[] slots = _valSlots;
        nuint mask = (uint)slots.Length - 1;
        nuint slot = hash & mask;
        while (true)
        {
            ref ValueSlot entry = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(slots), slot);
            if (entry.Hash == hash)
            {
                ref readonly ValNode n = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(Nodes), (nuint)entry.Id);
                if (n.A == headValId)
                {
                    ref uint p = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(SpinePool), (nuint)n.B);
                    if (p == arg0 && Unsafe.Add(ref p, 1) == arg1
                        && Unsafe.Add(ref p, 2) == arg2 && Unsafe.Add(ref p, 3) == arg3)
                        return entry.Id;
                }
            }
            else if (entry.Id == 0) break;
            slot = (slot + 1) & mask;
        }
        int id = ValueCount;
        int start = SpinePoolCount;
        if (id >= _appLimit || SpinePool.Length - start < 4)
            return GrowApp4(headValId, arg0, arg1, arg2, arg3, headClosed);
        ref ValNode nodesRef = ref MemoryMarshal.GetArrayDataReference(Nodes);
        ref uint poolRef = ref MemoryMarshal.GetArrayDataReference(SpinePool);
        ValueCount = id + 1;
        SpinePoolCount = start + 4;
        uint open = ((headClosed ? 0u : Unsafe.Add(ref nodesRef, (nuint)headValId).Meta)
            | Unsafe.Add(ref nodesRef, (nuint)arg0).Meta
            | Unsafe.Add(ref nodesRef, (nuint)arg1).Meta
            | Unsafe.Add(ref nodesRef, (nuint)arg2).Meta
            | Unsafe.Add(ref nodesRef, (nuint)arg3).Meta) & ValNode.OpenBit;
        ref uint dst = ref Unsafe.Add(ref poolRef, (nuint)start);
        dst = arg0;
        Unsafe.Add(ref dst, 1) = arg1;
        Unsafe.Add(ref dst, 2) = arg2;
        Unsafe.Add(ref dst, 3) = arg3;
        Unsafe.Add(ref nodesRef, (nuint)id) = new ValNode
        {
            Meta = (uint)ValKind.NeuApp | open,
            A = headValId,
            B = (uint)start,
            C = 4u,
        };
        ref ValueSlot added = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(slots), slot);
        added.Hash = hash;
        added.Id = (uint)id;
        return (uint)id;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint GrowApp4(uint headValId, uint arg0, uint arg1, uint arg2, uint arg3, bool headClosed)
    {
        ReserveApplication(4);
        return InternApp4(headValId, arg0, arg1, arg2, arg3, headClosed);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal uint InternApp5(uint headValId, uint arg0, uint arg1, uint arg2, uint arg3, uint arg4, bool headClosed = false)
    {
        var key = new SpineHash(headValId, 5);
        key.Add(arg0);
        key.Add(arg1);
        key.Add(arg2);
        key.Add(arg3);
        key.Add(arg4);
        uint hash = key.Finish();
        ValueSlot[] slots = _valSlots;
        nuint mask = (uint)slots.Length - 1;
        nuint slot = hash & mask;
        while (true)
        {
            ref ValueSlot entry = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(slots), slot);
            if (entry.Hash == hash)
            {
                ref readonly ValNode n = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(Nodes), (nuint)entry.Id);
                if (n.A == headValId)
                {
                    ref uint p = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(SpinePool), (nuint)n.B);
                    if (p == arg0 && Unsafe.Add(ref p, 1) == arg1
                        && Unsafe.Add(ref p, 2) == arg2 && Unsafe.Add(ref p, 3) == arg3
                        && Unsafe.Add(ref p, 4) == arg4)
                        return entry.Id;
                }
            }
            else if (entry.Id == 0) break;
            slot = (slot + 1) & mask;
        }
        int id = ValueCount;
        int start = SpinePoolCount;
        if (id >= _appLimit || SpinePool.Length - start < 5)
            return GrowApp5(headValId, arg0, arg1, arg2, arg3, arg4, headClosed);
        ref ValNode nodesRef = ref MemoryMarshal.GetArrayDataReference(Nodes);
        ref uint poolRef = ref MemoryMarshal.GetArrayDataReference(SpinePool);
        ValueCount = id + 1;
        SpinePoolCount = start + 5;
        uint open = ((headClosed ? 0u : Unsafe.Add(ref nodesRef, (nuint)headValId).Meta)
            | Unsafe.Add(ref nodesRef, (nuint)arg0).Meta
            | Unsafe.Add(ref nodesRef, (nuint)arg1).Meta
            | Unsafe.Add(ref nodesRef, (nuint)arg2).Meta
            | Unsafe.Add(ref nodesRef, (nuint)arg3).Meta
            | Unsafe.Add(ref nodesRef, (nuint)arg4).Meta) & ValNode.OpenBit;
        ref uint dst = ref Unsafe.Add(ref poolRef, (nuint)start);
        dst = arg0;
        Unsafe.Add(ref dst, 1) = arg1;
        Unsafe.Add(ref dst, 2) = arg2;
        Unsafe.Add(ref dst, 3) = arg3;
        Unsafe.Add(ref dst, 4) = arg4;
        Unsafe.Add(ref nodesRef, (nuint)id) = new ValNode
        {
            Meta = (uint)ValKind.NeuApp | open,
            A = headValId,
            B = (uint)start,
            C = 5u,
        };
        ref ValueSlot added = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(slots), slot);
        added.Hash = hash;
        added.Id = (uint)id;
        return (uint)id;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint GrowApp5(uint headValId, uint arg0, uint arg1, uint arg2, uint arg3, uint arg4, bool headClosed)
    {
        ReserveApplication(5);
        return InternApp5(headValId, arg0, arg1, arg2, arg3, arg4, headClosed);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal uint InternApp6(uint headValId, uint arg0, uint arg1, uint arg2, uint arg3, uint arg4, uint arg5, bool headClosed = false)
    {
        var key = new SpineHash(headValId, 6);
        key.Add(arg0);
        key.Add(arg1);
        key.Add(arg2);
        key.Add(arg3);
        key.Add(arg4);
        key.Add(arg5);
        uint hash = key.Finish();
        ValueSlot[] slots = _valSlots;
        nuint mask = (uint)slots.Length - 1;
        nuint slot = hash & mask;
        while (true)
        {
            ref ValueSlot entry = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(slots), slot);
            if (entry.Hash == hash)
            {
                ref readonly ValNode n = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(Nodes), (nuint)entry.Id);
                if (n.A == headValId)
                {
                    ref uint p = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(SpinePool), (nuint)n.B);
                    if (p == arg0 && Unsafe.Add(ref p, 1) == arg1
                        && Unsafe.Add(ref p, 2) == arg2 && Unsafe.Add(ref p, 3) == arg3
                        && Unsafe.Add(ref p, 4) == arg4 && Unsafe.Add(ref p, 5) == arg5)
                        return entry.Id;
                }
            }
            else if (entry.Id == 0) break;
            slot = (slot + 1) & mask;
        }
        int id = ValueCount;
        int start = SpinePoolCount;
        if (id >= _appLimit || SpinePool.Length - start < 6)
            return GrowApp6(headValId, arg0, arg1, arg2, arg3, arg4, arg5, headClosed);
        ref ValNode nodesRef = ref MemoryMarshal.GetArrayDataReference(Nodes);
        ref uint poolRef = ref MemoryMarshal.GetArrayDataReference(SpinePool);
        ValueCount = id + 1;
        SpinePoolCount = start + 6;
        uint open = ((headClosed ? 0u : Unsafe.Add(ref nodesRef, (nuint)headValId).Meta)
            | Unsafe.Add(ref nodesRef, (nuint)arg0).Meta
            | Unsafe.Add(ref nodesRef, (nuint)arg1).Meta
            | Unsafe.Add(ref nodesRef, (nuint)arg2).Meta
            | Unsafe.Add(ref nodesRef, (nuint)arg3).Meta
            | Unsafe.Add(ref nodesRef, (nuint)arg4).Meta
            | Unsafe.Add(ref nodesRef, (nuint)arg5).Meta) & ValNode.OpenBit;
        ref uint dst = ref Unsafe.Add(ref poolRef, (nuint)start);
        dst = arg0;
        Unsafe.Add(ref dst, 1) = arg1;
        Unsafe.Add(ref dst, 2) = arg2;
        Unsafe.Add(ref dst, 3) = arg3;
        Unsafe.Add(ref dst, 4) = arg4;
        Unsafe.Add(ref dst, 5) = arg5;
        Unsafe.Add(ref nodesRef, (nuint)id) = new ValNode
        {
            Meta = (uint)ValKind.NeuApp | open,
            A = headValId,
            B = (uint)start,
            C = 6u,
        };
        ref ValueSlot added = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(slots), slot);
        added.Hash = hash;
        added.Id = (uint)id;
        return (uint)id;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint GrowApp6(uint headValId, uint arg0, uint arg1, uint arg2, uint arg3, uint arg4, uint arg5, bool headClosed)
    {
        ReserveApplication(6);
        return InternApp6(headValId, arg0, arg1, arg2, arg3, arg4, arg5, headClosed);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal uint InternApp7(uint headValId, uint arg0, uint arg1, uint arg2, uint arg3, uint arg4, uint arg5, uint arg6, bool headClosed = false)
    {
        var key = new SpineHash(headValId, 7);
        key.Add(arg0);
        key.Add(arg1);
        key.Add(arg2);
        key.Add(arg3);
        key.Add(arg4);
        key.Add(arg5);
        key.Add(arg6);
        uint hash = key.Finish();
        ValueSlot[] slots = _valSlots;
        nuint mask = (uint)slots.Length - 1;
        nuint slot = hash & mask;
        while (true)
        {
            ref ValueSlot entry = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(slots), slot);
            if (entry.Hash == hash)
            {
                ref readonly ValNode n = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(Nodes), (nuint)entry.Id);
                if (n.A == headValId)
                {
                    ref uint p = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(SpinePool), (nuint)n.B);
                    if (p == arg0 && Unsafe.Add(ref p, 1) == arg1
                        && Unsafe.Add(ref p, 2) == arg2 && Unsafe.Add(ref p, 3) == arg3
                        && Unsafe.Add(ref p, 4) == arg4 && Unsafe.Add(ref p, 5) == arg5
                        && Unsafe.Add(ref p, 6) == arg6)
                        return entry.Id;
                }
            }
            else if (entry.Id == 0) break;
            slot = (slot + 1) & mask;
        }
        int id = ValueCount;
        int start = SpinePoolCount;
        if (id >= _appLimit || SpinePool.Length - start < 7)
            return GrowApp7(headValId, arg0, arg1, arg2, arg3, arg4, arg5, arg6, headClosed);
        ref ValNode nodesRef = ref MemoryMarshal.GetArrayDataReference(Nodes);
        ref uint poolRef = ref MemoryMarshal.GetArrayDataReference(SpinePool);
        ValueCount = id + 1;
        SpinePoolCount = start + 7;
        uint open = ((headClosed ? 0u : Unsafe.Add(ref nodesRef, (nuint)headValId).Meta)
            | Unsafe.Add(ref nodesRef, (nuint)arg0).Meta
            | Unsafe.Add(ref nodesRef, (nuint)arg1).Meta
            | Unsafe.Add(ref nodesRef, (nuint)arg2).Meta
            | Unsafe.Add(ref nodesRef, (nuint)arg3).Meta
            | Unsafe.Add(ref nodesRef, (nuint)arg4).Meta
            | Unsafe.Add(ref nodesRef, (nuint)arg5).Meta
            | Unsafe.Add(ref nodesRef, (nuint)arg6).Meta) & ValNode.OpenBit;
        ref uint dst = ref Unsafe.Add(ref poolRef, (nuint)start);
        dst = arg0;
        Unsafe.Add(ref dst, 1) = arg1;
        Unsafe.Add(ref dst, 2) = arg2;
        Unsafe.Add(ref dst, 3) = arg3;
        Unsafe.Add(ref dst, 4) = arg4;
        Unsafe.Add(ref dst, 5) = arg5;
        Unsafe.Add(ref dst, 6) = arg6;
        Unsafe.Add(ref nodesRef, (nuint)id) = new ValNode
        {
            Meta = (uint)ValKind.NeuApp | open,
            A = headValId,
            B = (uint)start,
            C = 7u,
        };
        ref ValueSlot added = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(slots), slot);
        added.Hash = hash;
        added.Id = (uint)id;
        return (uint)id;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint GrowApp7(uint headValId, uint arg0, uint arg1, uint arg2, uint arg3, uint arg4, uint arg5, uint arg6, bool headClosed)
    {
        ReserveApplication(7);
        return InternApp7(headValId, arg0, arg1, arg2, arg3, arg4, arg5, arg6, headClosed);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal uint InternApp8(uint headValId, uint arg0, uint arg1, uint arg2, uint arg3, uint arg4, uint arg5, uint arg6, uint arg7, bool headClosed = false)
    {
        var key = new SpineHash(headValId, 8);
        key.Add(arg0);
        key.Add(arg1);
        key.Add(arg2);
        key.Add(arg3);
        key.Add(arg4);
        key.Add(arg5);
        key.Add(arg6);
        key.Add(arg7);
        uint hash = key.Finish();
        ValueSlot[] slots = _valSlots;
        nuint mask = (uint)slots.Length - 1;
        nuint slot = hash & mask;
        while (true)
        {
            ref ValueSlot entry = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(slots), slot);
            if (entry.Hash == hash)
            {
                ref readonly ValNode n = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(Nodes), (nuint)entry.Id);
                if (n.A == headValId)
                {
                    ref uint p = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(SpinePool), (nuint)n.B);
                    if (p == arg0 && Unsafe.Add(ref p, 1) == arg1
                        && Unsafe.Add(ref p, 2) == arg2 && Unsafe.Add(ref p, 3) == arg3
                        && Unsafe.Add(ref p, 4) == arg4 && Unsafe.Add(ref p, 5) == arg5
                        && Unsafe.Add(ref p, 6) == arg6 && Unsafe.Add(ref p, 7) == arg7)
                        return entry.Id;
                }
            }
            else if (entry.Id == 0) break;
            slot = (slot + 1) & mask;
        }
        int id = ValueCount;
        int start = SpinePoolCount;
        if (id >= _appLimit || SpinePool.Length - start < 8)
            return GrowApp8(headValId, arg0, arg1, arg2, arg3, arg4, arg5, arg6, arg7, headClosed);
        ref ValNode nodesRef = ref MemoryMarshal.GetArrayDataReference(Nodes);
        ref uint poolRef = ref MemoryMarshal.GetArrayDataReference(SpinePool);
        ValueCount = id + 1;
        SpinePoolCount = start + 8;
        uint open = ((headClosed ? 0u : Unsafe.Add(ref nodesRef, (nuint)headValId).Meta)
            | Unsafe.Add(ref nodesRef, (nuint)arg0).Meta
            | Unsafe.Add(ref nodesRef, (nuint)arg1).Meta
            | Unsafe.Add(ref nodesRef, (nuint)arg2).Meta
            | Unsafe.Add(ref nodesRef, (nuint)arg3).Meta
            | Unsafe.Add(ref nodesRef, (nuint)arg4).Meta
            | Unsafe.Add(ref nodesRef, (nuint)arg5).Meta
            | Unsafe.Add(ref nodesRef, (nuint)arg6).Meta
            | Unsafe.Add(ref nodesRef, (nuint)arg7).Meta) & ValNode.OpenBit;
        ref uint dst = ref Unsafe.Add(ref poolRef, (nuint)start);
        dst = arg0;
        Unsafe.Add(ref dst, 1) = arg1;
        Unsafe.Add(ref dst, 2) = arg2;
        Unsafe.Add(ref dst, 3) = arg3;
        Unsafe.Add(ref dst, 4) = arg4;
        Unsafe.Add(ref dst, 5) = arg5;
        Unsafe.Add(ref dst, 6) = arg6;
        Unsafe.Add(ref dst, 7) = arg7;
        Unsafe.Add(ref nodesRef, (nuint)id) = new ValNode
        {
            Meta = (uint)ValKind.NeuApp | open,
            A = headValId,
            B = (uint)start,
            C = 8u,
        };
        ref ValueSlot added = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(slots), slot);
        added.Hash = hash;
        added.Id = (uint)id;
        return (uint)id;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint GrowApp8(uint headValId, uint arg0, uint arg1, uint arg2, uint arg3, uint arg4, uint arg5, uint arg6, uint arg7, bool headClosed)
    {
        ReserveApplication(8);
        return InternApp8(headValId, arg0, arg1, arg2, arg3, arg4, arg5, arg6, arg7, headClosed);
    }

    // This head is EvalConst's result and cannot have a spine to flatten.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal uint ConstantApplication(uint head, ReadOnlySpan<uint> args)
    {
        switch (args.Length)
        {
            case 0: return head;
            case 1: return InternApp1(head, args[0], headClosed: true);
            case 2: return InternApp2(head, args[0], args[1], headClosed: true);
            case 3: return InternApp3(head, args[0], args[1], args[2], headClosed: true);
            case 4: return InternApp4(head, args[0], args[1], args[2], args[3], headClosed: true);
            case 5: return InternApp5(head, args[0], args[1], args[2], args[3], args[4], headClosed: true);
            case 6: return InternApp6(head, args[0], args[1], args[2], args[3], args[4], args[5], headClosed: true);
            case 7: return InternApp7(head, args[0], args[1], args[2], args[3], args[4], args[5], args[6], headClosed: true);
            case 8: return InternApp8(head, args[0], args[1], args[2], args[3], args[4], args[5], args[6], args[7], headClosed: true);
            default:
            {
                var key = new SpineHash(head, args.Length);
                foreach (uint arg in args) key.Add(arg);
                return InternSpine(head, args, key, headClosed: true);
            }
        }
    }

    // Accumulate the same fingerprint while evaluating the operands or
    // from an already materialized slice. A hit still compares the full key.
    internal struct SpineHash(uint head, int length)
    {
        private readonly uint _tag = SpineTag(length);
        // The length is in the tag.
        private uint _hash = unchecked(head * 0x9E3779B1u);

        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        internal void Add(uint arg) => _hash = BitOperations.Crc32C(_hash, arg);

        internal readonly uint Finish() => (_hash & HashBits) | _tag;
    }

    private uint MkAppFlat(uint headValId, ReadOnlySpan<uint> args)
    {
        if (args.Length == 1) return InternApp1(headValId, args[0]);
        if (args.Length == 2) return InternApp2(headValId, args[0], args[1]);
        if (args.Length == 3) return InternApp3(headValId, args[0], args[1], args[2]);
        if (args.Length == 4) return InternApp4(headValId, args[0], args[1], args[2], args[3]);
        if (args.Length == 5) return InternApp5(headValId, args[0], args[1], args[2], args[3], args[4]);
        if (args.Length == 6) return InternApp6(headValId, args[0], args[1], args[2], args[3], args[4], args[5]);
        if (args.Length == 7) return InternApp7(headValId, args[0], args[1], args[2], args[3], args[4], args[5], args[6]);
        if (args.Length == 8) return InternApp8(headValId, args[0], args[1], args[2], args[3], args[4], args[5], args[6], args[7]);
        var key = new SpineHash(headValId, args.Length);
        foreach (uint arg in args) key.Add(arg);
        return InternSpine(headValId, args, key);
    }

    // The head must be flat and the hash must include every argument
    // in order. No slot or node references survive operand evaluation.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal uint InternSpine(uint headValId, ReadOnlySpan<uint> args, SpineHash key, bool headClosed = false)
    {
        uint hash = key.Finish();
        ValueSlot[] slots = _valSlots;
        uint slot = hash & ((uint)slots.Length - 1);
        ref ValueSlot first = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(slots), (nuint)slot);
        if (first.Hash == hash)
        {
            ref readonly ValNode n = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(Nodes), (nuint)first.Id);
            if (n.A == headValId && n.C == (uint)args.Length
                && SameWords(MemoryMarshal.CreateReadOnlySpan(ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(SpinePool), (nuint)n.B), args.Length), args))
                return first.Id;
        }
        return InternSpineSlow(headValId, args, headClosed, hash);
    }

    [MethodImpl(NativeCode.InlineOnlyThere)]
    private uint InternSpineSlow(uint headValId, ReadOnlySpan<uint> args, bool headClosed, uint hash)
    {
        int len = args.Length;
        ValueSlot[] slots = _valSlots;
        ref ValueSlot slotsRef = ref MemoryMarshal.GetArrayDataReference(slots);
        ref ValNode nodesRef = ref MemoryMarshal.GetArrayDataReference(Nodes);
        uint[] pool = SpinePool;
        ref uint poolRef = ref MemoryMarshal.GetArrayDataReference(pool);
        nuint mask = (uint)slots.Length - 1;
        nuint slot = hash & mask;
        while (true)
        {
            ref ValueSlot s = ref Unsafe.Add(ref slotsRef, slot);
            uint sid = s.Id;
            if (sid == 0) break;
            if (s.Hash == hash)
            {
                ref readonly ValNode n = ref Unsafe.Add(ref nodesRef, (nuint)sid);
                if (n.A == headValId && n.C == (uint)len)
                {
                    if (SameWords(MemoryMarshal.CreateReadOnlySpan(ref Unsafe.Add(ref poolRef, (nuint)n.B), len), args)) return sid;
                }
            }
            slot = (slot + 1) & mask;
        }
        int id = ValueCount;
        int start = SpinePoolCount;
        if (id >= _nodesLimit || pool.Length - start < len)
        {
            EnsureValAndSpine(id, len);
            nodesRef = ref MemoryMarshal.GetArrayDataReference(Nodes);
        }
        ValueCount = id + 1;
        bool open = !headClosed && Unsafe.Add(ref nodesRef, (nuint)headValId).IsOpen;
        for (int i = 0; !open && i < len; i++)
            open = Unsafe.Add(ref nodesRef, (nuint)args[i]).IsOpen;
        args.CopyWords(SpinePool.AsSpan(start, len));
        SpinePoolCount = start + len;
        Unsafe.Add(ref nodesRef, (nuint)id) = new ValNode
        {
            Meta = (uint)ValKind.NeuApp | (open ? ValNode.OpenBit : 0u),
            A = headValId,
            B = (uint)start,
            C = (uint)len,
        };
        PublishValue(ref Unsafe.Add(ref slotsRef, slot), hash, (uint)id);
        return (uint)id;
    }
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

        uint mask = (uint)_valSlots.Length - 1;
        uint slot = hash & mask;
        while (true)
        {
            ref ValueSlot s = ref _valSlots[slot];
            if (s.Id == 0)
            {
                if (!HasRoom(_valTableCount, _valSlots.Length))
                    throw StoreFull("value table", _valSlots.Length);
                bool open = Nodes[headValId].IsOpen;
                for (int i = 0; !open && i < args.Length; i++)
                    open = Nodes[args[i]].IsOpen;
                EnsureSpineCapacity(SpinePoolCount + args.Length);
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
                s.Hash = hash;
                s.Id = id;
                if (NeedsGrowth(++_valTableCount, _valSlots.Length)) GrowValTable();
                return id;
            }

            if (s.Hash == hash)
            {
                ref readonly ValNode n = ref Nodes[s.Id];
                if (n.Kind == ValKind.NeuApp && n.A == headValId && n.C == (uint)args.Length)
                {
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
                }
            }

            slot = (slot + 1) & mask;
        }
    }
#endif

#if DIESIS_V5
    // Compare two equal-length slices. Overlapping the first and last
    // vector covers all four to eight words without reading past either end.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static bool SameWords(ReadOnlySpan<uint> stored, ReadOnlySpan<uint> key)
    {
        int n = key.Length;
        if (n == 1) return stored[0] == key[0];
        if (n == 2) return stored[0] == key[0] && stored[1] == key[1];
        if (n == 3) return stored[0] == key[0] && stored[1] == key[1] && stored[2] == key[2];
        if (Vector128.IsHardwareAccelerated && (uint)(n - 4) <= 4)
            return Vector128.Create(stored) == Vector128.Create(key)
                && (n == 4 || Vector128.Create(stored[(n - 4)..]) == Vector128.Create(key[(n - 4)..]));
        return stored.SequenceEqual(key);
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
                int start;
                uint id;
                if ((int)p.B + prefixLength == SpinePoolCount)
                {
                    // The prefix is the newest slice. Slices are never
                    // rewritten, so the extension can continue it in place.
                    EnsureSpineCapacity((long)SpinePoolCount + args.Length);
                    id = AllocVal();
                    start = (int)p.B;
                    args.CopyWords(SpinePool.AsSpan(SpinePoolCount, args.Length));
                    SpinePoolCount += args.Length;
                }
                else
                {
                    EnsureSpineCapacity((long)SpinePoolCount + total);
                    id = AllocVal();
                    start = SpinePoolCount;
                    Span<uint> target = SpinePool.AsSpan(start, total);
                    SpinePool.AsSpan((int)p.B, prefixLength).CopyWords(target);
                    args.CopyWords(target[prefixLength..]);
                    SpinePoolCount = start + total;
                }
                Nodes[id] = new ValNode
                {
                    Meta = (uint)ValKind.NeuApp | (open ? ValNode.OpenBit : 0u),
                    A = head,
                    B = (uint)start,
                    C = (uint)total,
                };
                PublishValue(ref s, hash, id);
                return id;
            }

            if (s.Hash == hash)
            {
                ref readonly ValNode n = ref Nodes[s.Id];
                if (n.Kind == ValKind.NeuApp && n.A == head && n.C == (uint)total)
                {
                    int b = (int)n.B;
                    uint[] pool = SpinePool;
                    if (SameWords(pool.AsSpan(b + prefixLength, args.Length), args)
                        && SameWords(pool.AsSpan(b, prefixLength), pool.AsSpan((int)p.B, prefixLength)))
                        return s.Id;
                }
            }

            slot = (slot + 1) & mask;
        }
    }

#endif
#if DIESIS_V5
    // Specialized 2-word and 3-word simple value interners avoid hashing
    // trailing zero fields and skip binder-word checks on every probe.
    private uint InternSimple2(ValKind kind, bool isOpen, uint a, uint b)
    {
        uint hash = KindHash(kind, BitOperations.Crc32C(StartHash((uint)kind, a), b));
        ValueSlot[] slots = _valSlots;
        nuint mask = (uint)slots.Length - 1;
        nuint slot = hash & mask;
        ref ValueSlot slotBase = ref MemoryMarshal.GetArrayDataReference(slots);
        ref ValNode nodeBase = ref MemoryMarshal.GetArrayDataReference(Nodes);
        while (true)
        {
            ref ValueSlot s = ref Unsafe.Add(ref slotBase, slot);
            uint sid = s.Id;
            if (sid == 0) break;
            if (s.Hash == hash)
            {
                ref readonly ValNode n = ref Unsafe.Add(ref nodeBase, (nint)sid);
                if (n.A == a && n.B == b)
                    return sid;
            }
            slot = (slot + 1) & mask;
        }
        int id = ValueCount;
        if (id >= _nodesLimit)
        {
            GrowNodes(id);
            nodeBase = ref MemoryMarshal.GetArrayDataReference(Nodes);
        }
        ValueCount = id + 1;
        Unsafe.Add(ref nodeBase, (nint)id) = new ValNode
        {
            Meta = (uint)kind | (isOpen ? ValNode.OpenBit : 0u),
            A = a,
            B = b,
        };
        PublishValue(ref Unsafe.Add(ref slotBase, slot), hash, (uint)id);
        return (uint)id;
    }

    [MethodImpl(NativeCode.Inline)]
    private uint InternSimple3(ValKind kind, bool isOpen, uint a, uint b, uint c)
    {
        uint hash = KindHash(kind, Hash4((uint)kind, a, b, c));
        ValueSlot[] slots = _valSlots;
        uint slot = hash & ((uint)slots.Length - 1);
        ref ValueSlot first = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(slots), (nuint)slot);
        if (first.Hash == hash)
        {
            ref readonly ValNode n = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(Nodes), (nuint)first.Id);
            if (n.A == a && n.B == b && n.C == c)
                return first.Id;
        }
        return InternSimple3Slow(kind, isOpen, a, b, c, hash);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint InternSimple3Slow(ValKind kind, bool isOpen, uint a, uint b, uint c, uint hash)
    {
        ValueSlot[] slots = _valSlots;
        ref ValueSlot slotsRef = ref MemoryMarshal.GetArrayDataReference(slots);
        ref ValNode nodesRef = ref MemoryMarshal.GetArrayDataReference(Nodes);
        nuint mask = (uint)slots.Length - 1;
        nuint slot = hash & mask;
        while (true)
        {
            ref ValueSlot s = ref Unsafe.Add(ref slotsRef, slot);
            uint sid = s.Id;
            if (sid == 0) break;
            if (s.Hash == hash)
            {
                ref readonly ValNode n = ref Unsafe.Add(ref nodesRef, (nuint)sid);
                if (n.A == a && n.B == b && n.C == c)
                    return sid;
            }
            slot = (slot + 1) & mask;
        }
        int id = ValueCount;
        if (id >= _nodesLimit)
        {
            GrowNodes(id);
            nodesRef = ref MemoryMarshal.GetArrayDataReference(Nodes);
        }
        ValueCount = id + 1;
        Unsafe.Add(ref nodesRef, (nuint)id) = new ValNode
        {
            Meta = (uint)kind | (isOpen ? ValNode.OpenBit : 0u),
            A = a,
            B = b,
            C = c,
        };
        PublishValue(ref Unsafe.Add(ref slotsRef, slot), hash, (uint)id);
        return (uint)id;
    }
#endif
    private uint InternSimple(ValKind kind, bool isOpen, uint a, uint b, uint c, uint d)
    {
        uint keyD = kind == ValKind.Lam ? 0u : d;
        uint hash = Hash5((uint)kind, a, b, c, keyD);
#if DIESIS_V5
        hash = KindHash(kind, hash);
        ValueSlot[] slots = _valSlots;
        ref ValueSlot slotsRef = ref MemoryMarshal.GetArrayDataReference(slots);
        ref ValNode nodesRef = ref MemoryMarshal.GetArrayDataReference(Nodes);
        nuint mask = (uint)slots.Length - 1;
        nuint slot = hash & mask;

        while (true)
        {
            ref ValueSlot s = ref Unsafe.Add(ref slotsRef, slot);
            if (s.Id == 0)
            {
                uint id = AllocVal();
                Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(Nodes), (nuint)id) = new ValNode
                {
                    Meta = (uint)kind | (isOpen ? ValNode.OpenBit : 0u),
                    A = a,
                    B = b,
                    C = c,
                    Memo = new ValMemo { DeltaOrDomain = d },
                };
                PublishValue(ref s, hash, id);
                return id;
            }

            if (s.Hash == hash)
            {
                ref readonly ValNode n = ref Unsafe.Add(ref nodesRef, (nuint)s.Id);
                if (n.Kind == kind && n.A == a && n.B == b && n.C == c
                    && (kind is not (ValKind.Forall or ValKind.ForallLam) || n.Memo.DeltaOrDomain == keyD))
                {
                    return s.Id;
                }
            }

            slot = (slot + 1) & mask;
        }
#else
        uint mask = (uint)_valSlots.Length - 1;
        uint slot = hash & mask;

        while (true)
        {
            ref ValueSlot s = ref _valSlots[slot];
            if (s.Id == 0)
            {
                if (!HasRoom(_valTableCount, _valSlots.Length))
                    throw StoreFull("value table", _valSlots.Length);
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
                s.Hash = hash;
                s.Id = id;
                if (NeedsGrowth(++_valTableCount, _valSlots.Length)) GrowValTable();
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
#endif
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private uint AllocVal()
    {
        int id = ValueCount;
#if DIESIS_V5
        if (id >= _nodesLimit) GrowNodes(id);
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
        _retired.Add(Nodes);
        Nodes = GrownPrefix(Nodes, next, id);
        SetNodesLimit();
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private void EnsureValAndSpine(int id, int spineNeeded)
    {
        if (id >= _nodesLimit) GrowNodes(id);
        long required = (long)SpinePoolCount + spineNeeded;
        if (required > SpinePool.Length) GrowSpine(required);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private void GrowSpine(long required)
    {
        if (required > Array.MaxLength) throw StoreFull("spine pool", Array.MaxLength);
        _retired.Add(SpinePool);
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
        T[] next = LargePages.NewUninitializedArray<T>(length);
        Array.Copy(old, next, used);

        // The heap may hand out memory that was in use before. Nothing has written the tail
        // yet, so whatever still backs it goes back until the pool grows into it.
        LargePages.DiscardRange(next, used, length - used);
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
#if DIESIS_V5
        int oldLen = _valSlots.Length;
        // Skip an intermediate rehash while growing into a long session.
        // Keep small scratch tables on the original growth schedule.
        int newLen = oldLen < 65_536 ? oldLen * 4 : oldLen < 524_288 ? oldLen * 8 : oldLen * 2;
        if (newLen > MaxTableSlots || newLen <= 0) newLen = MaxTableSlots;
#else
        int newLen = _valSlots.Length * 2;
#endif
        var next = LargePages.NewArray<ValueSlot>(newLen);
        uint mask = (uint)newLen - 1;
        ValueSlot[] old = _valSlots;
#if DIESIS_V5
        ref ValueSlot oldBase = ref MemoryMarshal.GetArrayDataReference(old);
        ref ValueSlot nextBase = ref MemoryMarshal.GetArrayDataReference(next);
        int oldCount = old.Length;
        for (int i = 0; i < oldCount; i++)
        {
            ValueSlot entry = Unsafe.Add(ref oldBase, i);
            if (entry.Id == 0) continue;
            uint j = entry.Hash & mask;
            while (Unsafe.Add(ref nextBase, (nint)j).Id != 0) j = (j + 1) & mask;
            Unsafe.Add(ref nextBase, (nint)j) = entry;
        }
#else
        for (int i = 0; i < old.Length; i++)
        {
            if (old[i].Id == 0) continue;
            uint j = old[i].Hash & mask;
            while (next[j].Id != 0) j = (j + 1) & mask;
            next[j] = old[i];
        }
#endif
#if DIESIS_V5
        _retired.Add(old);
#endif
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

    [MethodImpl(NativeCode.Inline)]
    private uint InternLocal(uint index, uint typeValId, uint typeKey)
    {
#if DIESIS_V5
        uint epoch = _epoch;
        CanonLocalSlot[] slots = _canonLocalSlots;
        uint slot = Hash2(index, typeKey) & ((uint)slots.Length - 1);
        ref CanonLocalSlot first = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(slots), (nuint)slot);
        if (first.Epoch == epoch && first.Index == index && first.TypeKey == typeKey)
            return first.LocalVal;
        return InternLocalSlow(index, typeValId, typeKey, slot);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint InternLocalSlow(uint index, uint typeValId, uint typeKey, uint slot)
    {
        uint epoch = _epoch;
        CanonLocalSlot[] slots = _canonLocalSlots;
        ref CanonLocalSlot slotsRef = ref MemoryMarshal.GetArrayDataReference(slots);
        uint mask = (uint)slots.Length - 1;
        while (true)
        {
            ref CanonLocalSlot s = ref Unsafe.Add(ref slotsRef, (nuint)slot);
            if (s.Epoch != epoch)
            {
                if (!HasRoom(_canonLocalCount, slots.Length))
                    throw StoreFull("canonical local table", slots.Length);
                uint valId = AllocVal();
                uint localId = _nextLocalId++;
                Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(Nodes), (nuint)valId) = new ValNode
                {
                    Meta = (uint)ValKind.NeuLocal | ValNode.OpenBit,
                    A = localId,
                    B = typeValId,
                    C = 0,
                    Memo = new ValMemo { TypePlus1 = typeValId + 1 },
                };
                s.Epoch = epoch;
                s.Index = index;
                s.TypeKey = typeKey;
                s.LocalVal = valId;
                if (NeedsGrowth(++_canonLocalCount, slots.Length)) GrowCanonLocals();
                return valId;
            }
            if (s.Index == index && s.TypeKey == typeKey)
                return s.LocalVal;
            slot = (slot + 1) & mask;
        }
    }
#else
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
#endif

    private void GrowCanonLocals()
    {
        int newLen = _canonLocalSlots.Length * 2;
        var next = LargePages.NewArray<CanonLocalSlot>(newLen);
        uint mask = (uint)newLen - 1;
        uint epoch = _epoch;
        CanonLocalSlot[] old = _canonLocalSlots;
        for (int i = 0; i < old.Length; i++)
        {
            if (old[i].Epoch != epoch) continue;
#if DIESIS_V5
            uint j = Hash2(old[i].Index, old[i].TypeKey) & mask;
#else
            uint j = Hash4(0x4C4F4341u, old[i].Index, old[i].TypeKey, 0) & mask;
#endif
            while (next[j].Epoch == epoch) j = (j + 1) & mask;
            next[j] = old[i];
        }
#if DIESIS_V5
        _retired.Add(old);
#endif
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
    //
    // The registers stand in reverse order. Two overlapping blocks cover any
    // length without a read past either end, and what the term does not read
    // is masked afterwards. The pool has room for whole blocks behind the
    // frame, or the words go one by one.
    internal uint TryRegisterFrame(ReadOnlySpan<uint> registers, uint reads)
    {
        int length = registers.Length;
        uint[] pool = EnvPool;
        int start = EnvPoolCount;
        if (!PicksBlocks || (uint)(length - 2) > 30 || pool.Length - start < FrameRoom) return TryRegisterWords(registers, reads);
        ref uint frame = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(pool), (nint)start);
        ref uint first = ref MemoryMarshal.GetReference(registers);
        nint last = length;
        if (length >= 8)
        {
            Reversed(ref first, reads >> (length - 8)).StoreUnsafe(ref Unsafe.Add(ref frame, last - 8));
            for (nint at = 0; at <= last - 8; at += 8)
                Reversed(ref Unsafe.Add(ref first, last - 8 - at), reads >> (int)at).StoreUnsafe(ref Unsafe.Add(ref frame, at));
        }
        else
        {
            if (length >= 4)
            {
                Vector128<uint> high = Vector128.Shuffle(Vector128.LoadUnsafe(ref first), Vector128.Create(3u, 2, 1, 0));
                Vector128<uint> low = Vector128.Shuffle(Vector128.LoadUnsafe(ref Unsafe.Add(ref first, last - 4)), Vector128.Create(3u, 2, 1, 0));
                high.StoreUnsafe(ref Unsafe.Add(ref frame, last - 4));
                low.StoreUnsafe(ref frame);
            }
            else
            {
                Unsafe.Add(ref frame, last - 1) = first;
                Unsafe.Add(ref frame, 1) = Unsafe.Add(ref first, last - 2);
                frame = Unsafe.Add(ref first, last - 1);
            }
            Read(Vector256.LoadUnsafe(ref frame), reads).StoreUnsafe(ref frame);
        }

        uint hash = WordsHash(FrameKey.Seed(length), ref frame, ref Unsafe.Add(ref frame, last));
        Slot[] slots = _envFrameSlots;
        uint mask = (uint)slots.Length - 1;
        uint epoch = _epoch;
        for (uint slot = hash; ; slot++)
        {
            ref Slot s = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(slots), (nint)(slot & mask));
            if (s.Epoch != epoch) return AddFrame(ref s, hash, MemoryMarshal.CreateReadOnlySpan(ref frame, length), staged: true);
            if (s.Hash != hash) continue;
            ref readonly EnvNode n = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(Envs), (nint)s.Id);
            // The staged words follow every frame, so a block of either one lies in the pool.
            if ((n.Meta & (EnvNode.FrameBit | EnvNode.SparseBit)) == EnvNode.FrameBit && n.B == (uint)length
                && SameBlocks(ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(pool), (nint)n.A), ref frame, length)) return s.Id;
        }
    }

    // The end of TryRegisterFrame for a frame that is staged already.
    private uint InternStagedFrame(ref uint frame, int length)
    {
        uint hash = WordsHash(FrameKey.Seed(length), ref frame, ref Unsafe.Add(ref frame, length));
        Slot[] slots = _envFrameSlots;
        uint mask = (uint)slots.Length - 1;
        uint epoch = _epoch;
        for (uint slot = hash; ; slot++)
        {
            ref Slot s = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(slots), (nint)(slot & mask));
            if (s.Epoch != epoch) return AddFrame(ref s, hash, MemoryMarshal.CreateReadOnlySpan(ref frame, length), staged: true);
            if (s.Hash != hash) continue;
            ref readonly EnvNode n = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(Envs), (nint)s.Id);
            if ((n.Meta & (EnvNode.FrameBit | EnvNode.SparseBit)) == EnvNode.FrameBit && n.B == (uint)length
                && SameBlocks(ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(EnvPool), (nint)n.A), ref frame, length)) return s.Id;
        }
    }

    // The longest frame, a zero behind it and the rest of a block.
    private const int FrameRoom = 48;

    // The words of a block that are read. DummyVal, which is zero, stands for the others.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static Vector256<uint> Read(Vector256<uint> words, uint reads)
    {
        Vector256<uint> bits = Vector256.Create(1u, 2, 4, 8, 16, 32, 64, 128);
        return words & Vector256.Equals(Vector256.Create(reads) & bits, bits);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static Vector256<uint> Reversed(ref uint block, uint reads) => Read(Reversed(ref block), reads);

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static Vector256<uint> Reversed(ref uint block)
        => System.Runtime.Intrinsics.X86.Avx2.PermuteVar8x32(
            Vector256.LoadUnsafe(ref block), Vector256.Create(7u, 6, 5, 4, 3, 2, 1, 0));

    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint TryRegisterWords(ReadOnlySpan<uint> registers, uint reads)
    {
        int length = registers.Length;
        if (length == 1) return EnvPush(EmptyEnv, (reads & 1) != 0 ? registers[0] : DummyVal);
        if ((uint)(length - 1) >= 32 || length > EnvPool.Length - EnvPoolCount) return EmptyEnv;
        ref uint dst = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(EnvPool), EnvPoolCount);
        ref uint regLast = ref Unsafe.Add(ref MemoryMarshal.GetReference(registers), length - 1);
        var key = new FrameKey(length);
        uint fullMask = length == 32 ? uint.MaxValue : (1u << length) - 1;
        if (reads == fullMask)
        {
            for (int i = 0; i < length; i++)
            {
                uint value = Unsafe.Add(ref regLast, -(nint)(uint)i);
                Unsafe.Add(ref dst, (nuint)(uint)i) = value;
                key.Add(value);
            }
        }
        else
        {
            for (int i = 0; i < length; i++, reads >>= 1)
            {
                uint value = (reads & 1) != 0 ? Unsafe.Add(ref regLast, -(nint)(uint)i) : DummyVal;
                Unsafe.Add(ref dst, (nuint)(uint)i) = value;
                key.Add(value);
            }
        }
        return InternFrame(MemoryMarshal.CreateReadOnlySpan(ref dst, length), key, staged: true);
    }

    // An initial chain of pushes can end in a dense frame. Leave sparse
    // tails and missing bindings to the usual checked traversal.
    internal uint TryProjectFrame(uint env, int length, uint reads)
    {
        ref EnvNode envBase = ref MemoryMarshal.GetArrayDataReference(Envs);
        if (length == 1)
        {
            ref readonly EnvNode single = ref Unsafe.Add(ref envBase, (nint)env);
            if (!single.IsFrame)
            {
                if (single.A == EmptyEnv && (reads & 1) != 0) return env;
                return EnvPush(EmptyEnv, (reads & 1) != 0 ? single.B : DummyVal);
            }
            if (!single.IsSparse && single.B >= 1)
                return EnvPush(EmptyEnv, (reads & 1) != 0 ? Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(EnvPool), (nint)single.A) : DummyVal);
            return EmptyEnv;
        }
        if ((uint)(length - 1) >= 32) return EmptyEnv;
        ref readonly EnvNode head = ref Unsafe.Add(ref envBase, (nint)env);
        if (head.IsFrame && !head.IsSparse && head.B == (uint)length
            && reads == (length == 32 ? uint.MaxValue : (1u << length) - 1))
            return env;
        if (env == _flat.EnvId && length <= _flat.PushLen)
            return TryRegisterFrame(MemoryMarshal.CreateReadOnlySpan(ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(_flatPool), _flat.Top - length + 1), length), reads);
        if (env == _alt.EnvId && env != 0 && length <= _alt.PushLen)
            return TryRegisterFrame(MemoryMarshal.CreateReadOnlySpan(ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(_flatPool), _alt.Top - length + 1), length), reads);
        if (length > EnvPool.Length - EnvPoolCount) return EmptyEnv;
        ref uint poolBase = ref MemoryMarshal.GetArrayDataReference(EnvPool);
        ref uint dst = ref Unsafe.Add(ref poolBase, EnvPoolCount);
        var key = new FrameKey(length);
        for (int i = 0; i < length; i++, reads >>= 1)
        {
            ref readonly EnvNode node = ref Unsafe.Add(ref envBase, (nint)env);
            if (node.IsFrame)
            {
                int rem = length - i;
                if (node.IsSparse || (uint)rem > node.B) return EmptyEnv;
                ref uint src = ref Unsafe.Add(ref poolBase, (nint)node.A);
                ref uint dstRem = ref Unsafe.Add(ref dst, (nuint)(uint)i);
                for (int j = 0; j < rem; j++, reads >>= 1)
                {
                    uint v = (reads & 1) != 0 ? Unsafe.Add(ref src, (nuint)(uint)j) : DummyVal;
                    Unsafe.Add(ref dstRem, (nuint)(uint)j) = v;
                    key.Add(v);
                }
                break;
            }
            uint value = (reads & 1) != 0 ? node.B : DummyVal;
            Unsafe.Add(ref dst, (nuint)(uint)i) = value;
            key.Add(value);
            env = node.A;
        }
        return InternFrame(MemoryMarshal.CreateReadOnlySpan(ref dst, length), key, staged: true);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal bool TryGetTrimCache(uint envId, uint mask, out uint trimmed)
    {
        Key2ValSlot[] slots = _trimSlots;
        ref readonly Key2ValSlot s = ref Unsafe.Add(
            ref MemoryMarshal.GetArrayDataReference(slots),
            (nint)(Hash2(envId, mask) & (uint)(slots.Length - 1)));
        trimmed = s.Val;
        return s.Epoch == _epoch && s.KeyA == envId && s.KeyB == mask;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal void PutTrimCache(uint envId, uint mask, uint trimmed)
    {
        Key2ValSlot[] slots = _trimSlots;
        Unsafe.Add(
            ref MemoryMarshal.GetArrayDataReference(slots),
            (nint)(Hash2(envId, mask) & (uint)(slots.Length - 1))) = new Key2ValSlot
        {
            Epoch = _epoch,
            KeyA = envId,
            KeyB = mask,
            Val = trimmed,
        };
    }

    // Project a narrow sparse mask directly into the unused tail of EnvPool
    // without allocating DummyVal padding or walking unused slots.
    internal uint TryProjectSparseFrame(uint env, uint mask)
    {
        if (mask == 0u || (mask & ExprArena.SupportWideBit) != 0) return EmptyEnv;
        int popCount = BitOperations.PopCount(mask);
        int pairsLen = popCount << 1;
        uint support = mask & ((1u << EnvNode.SparseWidth) - 1u);
        ref EnvNode envBase = ref MemoryMarshal.GetArrayDataReference(Envs);
        ref readonly EnvNode head = ref Unsafe.Add(ref envBase, (nint)env);

        // Identity fast path: env is already the exact canonical sparse frame for this mask.
        if (head.IsFrame && head.IsSparse && head.B == (uint)popCount
            && mask < (1u << EnvNode.SparseWidth)
            && (head.Meta >> EnvNode.SparseShift) == mask)
            return env;

        if (pairsLen > EnvPool.Length - EnvPoolCount) return EmptyEnv;
        ref uint poolBase = ref MemoryMarshal.GetArrayDataReference(EnvPool);
        ref uint dst = ref Unsafe.Add(ref poolBase, EnvPoolCount);
        var key = new SparseFrameKey(popCount);
        int high = BitOperations.Log2(mask);
        int p = 0;

        if (env == _flat.EnvId && high < _flat.PushLen)
        {
            ref uint flatLast = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(_flatPool), _flat.Top);
            uint m = mask;
            do
            {
                int k = BitOperations.TrailingZeroCount(m);
                uint v = Unsafe.Add(ref flatLast, -(nint)(uint)k);
                Unsafe.Add(ref dst, p++) = (uint)k;
                Unsafe.Add(ref dst, p++) = v;
                key.Add((uint)k, v);
                m &= m - 1;
            } while (m != 0);
        }
        else if (env == _alt.EnvId && env != 0 && high < _alt.PushLen)
        {
            ref uint altLast = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(_flatPool), _alt.Top);
            uint m = mask;
            do
            {
                int k = BitOperations.TrailingZeroCount(m);
                uint v = Unsafe.Add(ref altLast, -(nint)(uint)k);
                Unsafe.Add(ref dst, p++) = (uint)k;
                Unsafe.Add(ref dst, p++) = v;
                key.Add((uint)k, v);
                m &= m - 1;
            } while (m != 0);
        }
        else if (head.IsFrame && !head.IsSparse)
        {
            if ((uint)high >= head.B) return EmptyEnv;
            ref uint src = ref Unsafe.Add(ref poolBase, (nint)head.A);
            uint m = mask;
            do
            {
                int k = BitOperations.TrailingZeroCount(m);
                uint v = Unsafe.Add(ref src, k);
                Unsafe.Add(ref dst, p++) = (uint)k;
                Unsafe.Add(ref dst, p++) = v;
                key.Add((uint)k, v);
                m &= m - 1;
            } while (m != 0);
        }
        else if (head.IsFrame && head.IsSparse && high < EnvNode.SparseWidth)
        {
            uint headSupport = head.Meta >> EnvNode.SparseShift;
            if ((headSupport & mask) != mask) return EmptyEnv;
            ref uint src = ref Unsafe.Add(ref poolBase, (nint)head.A);
            uint m = mask;
            do
            {
                int k = BitOperations.TrailingZeroCount(m);
                int rank = BitOperations.PopCount(headSupport & ((1u << k) - 1u));
                uint v = Unsafe.Add(ref src, (rank << 1) + 1);
                Unsafe.Add(ref dst, p++) = (uint)k;
                Unsafe.Add(ref dst, p++) = v;
                key.Add((uint)k, v);
                m &= m - 1;
            } while (m != 0);
        }
        else
        {
            uint m = mask;
            do
            {
                int k = BitOperations.TrailingZeroCount(m);
                if (!TryEnvLookup(env, (uint)k, out uint v)) return EmptyEnv;
                Unsafe.Add(ref dst, p++) = (uint)k;
                Unsafe.Add(ref dst, p++) = v;
                key.Add((uint)k, v);
                m &= m - 1;
            } while (m != 0);
        }

        return InternSparseFrame(MemoryMarshal.CreateReadOnlySpan(ref dst, pairsLen), popCount, support, key, staged: true);
    }

    internal uint TryRegisterSparseFrame(ReadOnlySpan<uint> registers, uint mask)
    {
        if (mask == 0u || (mask & ExprArena.SupportWideBit) != 0) return EmptyEnv;
        int length = registers.Length;
        int high = BitOperations.Log2(mask);
        if (high >= length) return EmptyEnv;
        int popCount = BitOperations.PopCount(mask);
        int pairsLen = popCount << 1;
        if (pairsLen > EnvPool.Length - EnvPoolCount) return EmptyEnv;

        ref uint dst = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(EnvPool), EnvPoolCount);
        ref uint regLast = ref Unsafe.Add(ref MemoryMarshal.GetReference(registers), length - 1);
        var key = new SparseFrameKey(popCount);
        uint support = mask & ((1u << EnvNode.SparseWidth) - 1u);
        int p = 0;
        uint m = mask;
        do
        {
            int k = BitOperations.TrailingZeroCount(m);
            uint v = Unsafe.Add(ref regLast, -(nint)k);
            Unsafe.Add(ref dst, p++) = (uint)k;
            Unsafe.Add(ref dst, p++) = v;
            key.Add((uint)k, v);
            m &= m - 1;
        } while (m != 0);

        return InternSparseFrame(MemoryMarshal.CreateReadOnlySpan(ref dst, pairsLen), popCount, support, key, staged: true);
    }
#endif

    [MethodImpl(NativeCode.Inline)]
    public uint EnvFrame(ReadOnlySpan<uint> slots)
    {
        if (slots.Length == 0) return EmptyEnv;

#if DIESIS_V5
        if (slots.Length == 1) return EnvPush(EmptyEnv, slots[0]);
        var key = new FrameKey(slots.Length);
        foreach (uint value in slots) key.Add(value);
        return InternFrame(slots, key, staged: false);
    }

    // Projecting an environment already touches every output word.
    // Accumulate the same key there as for ordinary dense frames.
    private struct FrameKey(int length)
    {
        internal uint Hash = Seed(length);
        internal static uint Seed(int length) => unchecked((uint)length * 0x9E3779B1u);
        internal void Add(uint value) => Hash = BitOperations.Crc32C(Hash, value);
    }

    [MethodImpl(NativeCode.Inline)]
    private uint InternFrame(ReadOnlySpan<uint> slots, FrameKey key, bool staged)
    {
        // TryRegisterFrame hashes two words at a time, an odd one with a zero.
        uint hash = (slots.Length & 1) == 0 ? key.Hash : BitOperations.Crc32C(key.Hash, 0u);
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
        Slot[] frameSlots = _envFrameSlots;
        nuint mask = (uint)frameSlots.Length - 1;
        nuint slot = hash & mask;
        uint epoch = _epoch;
        ref Slot frameBase = ref MemoryMarshal.GetArrayDataReference(frameSlots);

        while (true)
        {
            ref Slot s = ref Unsafe.Add(ref frameBase, slot);
            if (s.Epoch != epoch)
            {
#if DIESIS_V5
                return AddFrame(ref s, hash, slots, staged);
#else
                if (!HasRoom(_envFrameCount, _envFrameSlots.Length))
                    throw StoreFull("environment frame table", _envFrameSlots.Length);
                int start = AllocEnvPool(slots);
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
#endif
            }

            if (s.Hash == hash)
            {
                ref readonly EnvNode n = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(Envs), (nint)s.Id);
                if (n.IsFrame && !n.IsSparse && n.B == (uint)slots.Length
#if DIESIS_V5
                    && SameWords(MemoryMarshal.CreateReadOnlySpan(ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(EnvPool), (nint)n.A), slots.Length), slots))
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

#if DIESIS_V5
    // The free slot stays where it is until the entry is written.
    [MethodImpl(NativeCode.InlineOnlyThere)]
    private uint AddFrame(ref Slot s, uint hash, ReadOnlySpan<uint> slots, bool staged)
    {
        if (!HasRoom(_envFrameCount, _envFrameSlots.Length))
            throw StoreFull("environment frame table", _envFrameSlots.Length);
        // A hit already carries its openness. Only retained slots
        // can make a new frame open.
        ref ValNode nodesBase = ref MemoryMarshal.GetArrayDataReference(Nodes);
        ref uint slotSrc = ref MemoryMarshal.GetReference(slots);
        uint openBits = 0u;
        int checkedSlots = 0;
        for (; checkedSlots <= slots.Length - 4; checkedSlots += 4)
        {
            openBits |= Unsafe.Add(ref nodesBase, (nint)Unsafe.Add(ref slotSrc, checkedSlots)).Meta
                | Unsafe.Add(ref nodesBase, (nint)Unsafe.Add(ref slotSrc, checkedSlots + 1)).Meta
                | Unsafe.Add(ref nodesBase, (nint)Unsafe.Add(ref slotSrc, checkedSlots + 2)).Meta
                | Unsafe.Add(ref nodesBase, (nint)Unsafe.Add(ref slotSrc, checkedSlots + 3)).Meta;
        }
        for (; checkedSlots < slots.Length; checkedSlots++)
            openBits |= Unsafe.Add(ref nodesBase, (nint)Unsafe.Add(ref slotSrc, checkedSlots)).Meta;
        bool open = (openBits & ValNode.OpenBit) != 0;
        int start = EnvPoolCount;
        if (staged) EnvPoolCount += slots.Length;
        else start = AllocEnvPool(slots);
        uint id = AllocEnv();
        Envs[id] = new EnvNode
        {
            Meta = EnvNode.FrameBit | (open ? EnvNode.OpenBit : 0u),
            A = (uint)start,
            B = (uint)slots.Length,
        };
        s.Epoch = _epoch;
        s.Hash = hash;
        s.Id = id;
        if (NeedsGrowth(++_envFrameCount, _envFrameSlots.Length)) GrowEnvFrame();
        return id;
    }
#endif

    /// <summary>
    /// Interns a sparse environment frame storing strictly ascending <c>(bvarIdx, valId)</c> pairs
    /// in <see cref="EnvPool"/>. Used when only a small fraction of slots below a high binder index
    /// are referenced, avoiding dense <c>DummyVal</c> padding for wide binder scopes.
    /// </summary>
    [MethodImpl(NativeCode.Inline)]
    public uint EnvFrameSparse(ReadOnlySpan<uint> pairs)
    {
        int pairCount = pairs.Length >> 1;
        if (pairCount == 0) return EmptyEnv;
#if DIESIS_V5
        uint support = 0;
        var key = new SparseFrameKey(pairCount);
        ref uint pairBase = ref MemoryMarshal.GetReference(pairs);
        for (int i = 0; i < pairs.Length; i += 2)
        {
            uint idx = Unsafe.Add(ref pairBase, i);
            if (idx < EnvNode.SparseWidth) support |= 1u << (int)idx;
            key.Add(idx, Unsafe.Add(ref pairBase, i + 1));
        }
        return InternSparseFrame(pairs, pairCount, support, key, staged: false);
    }

    private struct SparseFrameKey(int pairCount)
    {
        internal uint Hash = unchecked(0x53504152u ^ ((uint)pairCount * 0x9E3779B1u));
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        internal void Add(uint idx, uint value) => Hash = BitOperations.Crc32C(BitOperations.Crc32C(Hash, idx), value);
    }

    [MethodImpl(NativeCode.Inline)]
    private uint InternSparseFrame(ReadOnlySpan<uint> pairs, int pairCount, uint support, SparseFrameKey key, bool staged)
    {
        uint hash = key.Hash;
        Slot[] frameSlots = _envFrameSlots;
        nuint mask = (uint)frameSlots.Length - 1;
        nuint slot = hash & mask;
        uint epoch = _epoch;
        ref Slot frameBase = ref MemoryMarshal.GetArrayDataReference(frameSlots);

        while (true)
        {
            ref Slot s = ref Unsafe.Add(ref frameBase, slot);
            if (s.Epoch != epoch)
            {
                if (!HasRoom(_envFrameCount, _envFrameSlots.Length))
                    throw StoreFull("environment frame table", _envFrameSlots.Length);
                ref ValNode nodesBase = ref MemoryMarshal.GetArrayDataReference(Nodes);
                ref uint pairSrc = ref MemoryMarshal.GetReference(pairs);
                uint openBits = 0u;
                for (int i = 1; i < pairs.Length; i += 2)
                    openBits |= Unsafe.Add(ref nodesBase, (nint)Unsafe.Add(ref pairSrc, i)).Meta;
                bool open = (openBits & ValNode.OpenBit) != 0;
                int start = EnvPoolCount;
                if (staged) EnvPoolCount += pairs.Length;
                else start = AllocEnvPool(pairs);
                uint id = AllocEnv();
                Envs[id] = new EnvNode
                {
                    Meta = EnvNode.FrameBit | EnvNode.SparseBit | (open ? EnvNode.OpenBit : 0u)
                        | (support << EnvNode.SparseShift),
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
                ref readonly EnvNode n = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(Envs), (nint)s.Id);
                if (n.IsFrame && n.IsSparse && n.B == (uint)pairCount
                    && (n.Meta >> EnvNode.SparseShift) == support
                    && SameWords(MemoryMarshal.CreateReadOnlySpan(ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(EnvPool), (nint)n.A), pairs.Length), pairs))
                {
                    return s.Id;
                }
            }

            slot = (slot + 1) & mask;
        }
#else
        uint h;
        bool open = false;
        unchecked
        {
            h = 0x53504152u ^ ((uint)pairCount * 0x9E3779B1u);
            for (int i = 0; i < pairs.Length; i += 2)
            {
                uint idx = pairs[i];
                uint v = pairs[i + 1];
                h = (h ^ idx) * 0x85EBCA77u;
                h = (h ^ v) * 0xC2B2AE3Du;
                if (Nodes[v].IsOpen) open = true;
            }
        }
        uint hash = Mix(h);

        Slot[] frameSlots = _envFrameSlots;
        uint mask = (uint)frameSlots.Length - 1;
        uint slot = hash & mask;
        uint epoch = _epoch;
        ref Slot frameBase = ref MemoryMarshal.GetArrayDataReference(frameSlots);

        while (true)
        {
            ref Slot s = ref Unsafe.Add(ref frameBase, slot);
            if (s.Epoch != epoch)
            {
                if (!HasRoom(_envFrameCount, _envFrameSlots.Length))
                    throw StoreFull("environment frame table", _envFrameSlots.Length);
                int start = AllocEnvPool(pairs);
                uint id = AllocEnv();
                Envs[id] = new EnvNode
                {
                    Meta = EnvNode.FrameBit | EnvNode.SparseBit | (open ? EnvNode.OpenBit : 0u),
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
#endif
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
    // Both primary and secondary flat views live in halves of one _flatPool array
    // so swapping views only exchanges integer offsets without GC write barriers.
    // _flatPool[_flat.Top - k] == BVar(k) for k < _flat.PushLen.
    // Every field of one view sits together, so trading the two views is
    // one block move each way instead of eight word exchanges.
    private struct FlatView
    {
        internal uint EnvId;
        internal uint Parent;
        internal uint BaseEnv;
        internal int PushLen;
        internal int BaseStart;
        internal int BaseLen;
        internal int Off;
        internal int Top;
    }

    // The words before the first half and after the second are never written.
    // FindOrAddCaptured reads a whole block that ends at a binding, and
    // TryReadBindings one that starts there.
    private const int FlatLead = 8;

    private FlatView _flat = new() { Off = FlatLead, Top = FlatLead - 1 };
    private FlatView _alt = new() { Off = FlatLead + 64, Top = FlatLead + 63 };

    private int _flatStride = 64;
    private uint[] _flatPool = new uint[FlatLead + 128 + FlatLead];

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private void ClearFlatEnvs()
    {
        _flat.EnvId = 0;
        _flat.Parent = 0;
        _flat.BaseEnv = 0;
        _flat.PushLen = 0;
        _flat.BaseStart = 0;
        _flat.BaseLen = 0;
        _flat.Top = _flat.Off - 1;
        _alt.EnvId = 0;
        _alt.Parent = 0;
        _alt.BaseEnv = 0;
        _alt.PushLen = 0;
        _alt.BaseStart = 0;
        _alt.BaseLen = 0;
        _alt.Top = _alt.Off - 1;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal void ResetPrimaryFlatEnv()
    {
        if (_flat.EnvId == 0) return;
        SwapFlatEnvs();
        _flat.EnvId = 0;
        _flat.Parent = 0;
        _flat.BaseEnv = 0;
        _flat.PushLen = 0;
        _flat.BaseStart = 0;
        _flat.BaseLen = 0;
        _flat.Top = _flat.Off - 1;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private void SwapFlatEnvs()
    {
        FlatView primary = _flat;
        _flat = _alt;
        _alt = primary;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal void AdvanceFlatEnv(uint parent, uint child, uint value)
    {
        if (parent != _flat.EnvId) return;
        int len = _flat.PushLen;
        if (len == _flatStride) GrowFlatBuf(len + 1);
        int top = _flat.Top + 1;
        Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(_flatPool), (nuint)(uint)top) = value;
        _flat.Top = top;
        _flat.PushLen = len + 1;
        _flat.Parent = parent;
        _flat.EnvId = child;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal void AdvanceFlatEnvChild(uint parent, uint child)
    {
        if (parent == _flat.EnvId)
            AdvanceFlatEnv(parent, child, Envs[child].B);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private void GrowFlatBuf(int required)
    {
        int nextStride = _flatStride * 2;
        while (nextStride < required) nextStride *= 2;
        var next = new uint[FlatLead + nextStride * 2 + FlatLead];
        if (_flat.PushLen > 0)
            _flatPool.AsSpan(_flat.Off, _flat.PushLen).CopyTo(next.AsSpan(FlatLead, _flat.PushLen));
        if (_alt.PushLen > 0)
            _flatPool.AsSpan(_alt.Off, _alt.PushLen).CopyTo(next.AsSpan(FlatLead + nextStride, _alt.PushLen));
        _flatPool = next;
        _flatStride = nextStride;
        _flat.Off = FlatLead;
        _alt.Off = FlatLead + nextStride;
        _flat.Top = _flat.Off + _flat.PushLen - 1;
        _alt.Top = _alt.Off + _alt.PushLen - 1;
    }

    internal uint FlatEnvId => _flat.EnvId;
    internal int FlatPushLen => _flat.PushLen;
    internal uint[] FlatPool => _flatPool;
    internal int FlatTop => _flat.Top;
    internal ReadOnlySpan<uint> FlatPushSpan => _flatPool.AsSpan(_flat.Off, _flat.PushLen);
    internal int FlatBaseStart => _flat.BaseStart;
    internal int FlatBaseLen => _flat.BaseLen;

    // Writes bindings count-1 down to zero, the order of reversed registers.
    // False leaves a sparse or shorter environment to the ordinary lookup.
    // Words after the last binding may be written as far as the room goes.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal bool TryReadBindings(uint envId, ref uint target, int count, int room = 0)
    {
        if (envId != _flat.EnvId && !Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(Envs), (nuint)envId).IsFrame)
            SyncFlatEnv(envId);
        return TryCopyBindings(envId, ref target, count, room);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private bool TryCopyBindings(uint envId, ref uint target, int count, int room)
    {
        int start, length, pushed = 0;
        if (envId == _flat.EnvId)
        {
            pushed = Math.Min(count, _flat.PushLen);
            start = _flat.BaseStart;
            length = _flat.BaseLen;
        }
        else
        {
            ref readonly EnvNode node = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(Envs), (nuint)envId);
            if (node.IsSparse) return false;
            start = (int)node.A;
            length = (int)node.B;
        }
        int rest = count - pushed;
        if (rest > length) return false;
        ref uint frame = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(EnvPool), start);
        // The view starts with the last push, so its words are in order.
        ref uint source = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(_flatPool), _flat.Top - pushed + 1);
        // Whole blocks go up to seven words past the last binding, and read as
        // many words before the frame. Both must exist.
        if (PicksBlocks && count <= room - 7 && (rest == 0 || start >= 8))
        {
            int i = 0;
            for (; i < rest; i += 8)
                Reversed(ref Unsafe.Add(ref frame, rest - 8 - i)).StoreUnsafe(ref Unsafe.Add(ref target, i));
            target = ref Unsafe.Add(ref target, rest);
            for (i = 0; i < pushed; i += 8)
                Vector256.LoadUnsafe(ref Unsafe.Add(ref source, i)).StoreUnsafe(ref Unsafe.Add(ref target, i));
            return true;
        }
        for (int i = 0; i < rest; i++) Unsafe.Add(ref target, rest - 1 - i) = Unsafe.Add(ref frame, i);
        for (int i = 0; i < pushed; i++) Unsafe.Add(ref target, rest + i) = Unsafe.Add(ref source, i);
        return true;
    }

    // Most calls build a view of an environment with a known push depth that
    // fits the buffer. That needs no call and cannot throw, so it stands
    // apart from the cases that trade, extend or grow a view.
    [MethodImpl(NativeCode.Inline)]
    internal void SyncFlatEnv(uint envId)
    {
        ref EnvNode envBase = ref MemoryMarshal.GetArrayDataReference(Envs);
        ref readonly EnvNode head = ref Unsafe.Add(ref envBase, (nuint)envId);
        int left = (int)(head.Meta >> 3);
        uint parent = head.A;
        if (envId == _alt.EnvId || head.IsFrame || parent == _flat.EnvId || _flat.EnvId == 0
            || (uint)(left - 1) >= (uint)_flatStride)
        {
            SyncFlatEnvOther(envId);
            return;
        }

        // The current view moves to the second place. The new one takes the
        // half of the buffer that the second one had.
        int off = _alt.Off;
        _alt = _flat;
        _flat.EnvId = envId;
        _flat.Parent = parent;
        _flat.PushLen = left;
        _flat.Off = off;
        _flat.Top = off + left - 1;
        ref uint below = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(_flatPool), off - 1);
        nint rest = left;
        // The place of a node in bytes needs one scale for both its fields.
        nuint at = (nuint)envId * (nuint)Unsafe.SizeOf<EnvNode>();
        do
        {
            Unsafe.Add(ref below, rest) = Unsafe.AddByteOffset(ref envBase, at).B;
            at = (nuint)Unsafe.AddByteOffset(ref envBase, at).A * (nuint)Unsafe.SizeOf<EnvNode>();
        } while (--rest != 0);
        ref readonly EnvNode n = ref Unsafe.AddByteOffset(ref envBase, at);
        parent = (uint)(at / (nuint)Unsafe.SizeOf<EnvNode>());
        _flat.BaseEnv = parent;
        int start = 0, length = 0;
        if (parent != EmptyEnv && !n.IsSparse)
        {
            start = (int)n.A;
            length = (int)n.B;
        }
        _flat.BaseStart = start;
        _flat.BaseLen = length;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private void SyncFlatEnvOther(uint envId)
    {
        if (envId == _alt.EnvId && envId != 0)
        {
            SwapFlatEnvs();
            return;
        }
        ref EnvNode envBase = ref MemoryMarshal.GetArrayDataReference(Envs);
        ref readonly EnvNode head = ref Unsafe.Add(ref envBase, (nint)envId);

        // One push above the live view shares all of it. Only its own
        // binding is new, so there is nothing to walk again.
        if (!head.IsFrame && head.A == _flat.EnvId)
        {
            AdvanceFlatEnv(head.A, envId, head.B);
            return;
        }

        // Preserve current primary in secondary before overwriting.
        if (_flat.EnvId != 0) SwapFlatEnvs();

        int depth = (int)(head.Meta >> 3);
        if (depth == 0)
        {
            uint walk = envId;
            while (!Unsafe.Add(ref envBase, (nint)walk).IsFrame) { depth++; walk = Unsafe.Add(ref envBase, (nint)walk).A; }
        }
        if (depth > _flatStride) GrowFlatBuf(depth);
        int off = _flat.Off;
        ref uint bufBase = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(_flatPool), off);
        uint cur = envId;
        for (int i = depth - 1; i >= 0; i--)
        {
            ref readonly EnvNode n = ref Unsafe.Add(ref envBase, (nint)cur);
            Unsafe.Add(ref bufBase, (nuint)(uint)i) = n.B;
            cur = n.A;
        }
        _flat.EnvId = envId;
        _flat.Parent = head.A;
        _flat.PushLen = depth;
        _flat.Top = off + depth - 1;
        _flat.BaseEnv = cur;
        if (cur != EmptyEnv)
        {
            ref readonly EnvNode baseNode = ref Unsafe.Add(ref envBase, (nint)cur);
            if (!baseNode.IsSparse)
            {
                _flat.BaseStart = (int)baseNode.A;
                _flat.BaseLen = (int)baseNode.B;
                return;
            }
        }
        _flat.BaseStart = 0;
        _flat.BaseLen = 0;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public bool TryEnvLookup(uint envId, uint bvarIdx, out uint val)
    {
        if (envId == _flat.EnvId)
        {
            int pushLen = _flat.PushLen;
            if (bvarIdx < (uint)pushLen)
            {
                val = Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(_flatPool), (nuint)(uint)(_flat.Top - (int)bvarIdx));
                return true;
            }
            uint baseIdx = bvarIdx - (uint)pushLen;
            if (baseIdx < (uint)_flat.BaseLen)
            {
                val = Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(EnvPool), (nuint)(uint)(_flat.BaseStart + (int)baseIdx));
                return true;
            }
            if (_flat.BaseEnv == EmptyEnv) { val = 0; return false; }
            return TryFollowEnv(_flat.BaseEnv, baseIdx, out val);
        }
        ref EnvNode envBase = ref MemoryMarshal.GetArrayDataReference(Envs);
        ref readonly EnvNode n = ref Unsafe.Add(ref envBase, (nint)envId);
        if (!n.IsFrame)
        {
            if (bvarIdx == 0) { val = n.B; return true; }
            ref readonly EnvNode parent = ref Unsafe.Add(ref envBase, (nint)n.A);
            if ((parent.Meta & (EnvNode.FrameBit | EnvNode.SparseBit)) == EnvNode.FrameBit)
            {
                uint idx = bvarIdx - 1;
                if (idx < parent.B)
                {
                    val = Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(EnvPool), (nint)(parent.A + idx));
                    return true;
                }
                val = 0;
                return false;
            }
            if (!parent.IsFrame && bvarIdx == 1) { val = parent.B; return true; }
            return TryEnvLookupOther(envId, bvarIdx, out val);
        }
        if (!n.IsSparse)
        {
            if (bvarIdx < n.B)
            {
                val = Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(EnvPool), (nint)(n.A + bvarIdx));
                return true;
            }
            val = 0;
            return false;
        }
        return TryLookupSparseFrame(in n, bvarIdx, out val);
    }

    private bool TryEnvLookupOther(uint envId, uint bvarIdx, out uint val)
    {
        if (envId == _alt.EnvId && envId != 0)
        {
            SwapFlatEnvs();
            int pushLen = _flat.PushLen;
            if (bvarIdx < (uint)pushLen)
            {
                val = Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(_flatPool), (nuint)(uint)(_flat.Top - (int)bvarIdx));
                return true;
            }
            uint baseIdx = bvarIdx - (uint)pushLen;
            if (baseIdx < (uint)_flat.BaseLen)
            {
                val = Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(EnvPool), (nuint)(uint)(_flat.BaseStart + (int)baseIdx));
                return true;
            }
            if (_flat.BaseEnv == EmptyEnv) { val = 0; return false; }
            return TryFollowEnv(_flat.BaseEnv, baseIdx, out val);
        }
        ref EnvNode envBase = ref MemoryMarshal.GetArrayDataReference(Envs);
        ref readonly EnvNode n = ref Unsafe.Add(ref envBase, (nint)envId);
        if (!n.IsFrame)
        {
            if (bvarIdx == 0) { val = n.B; return true; }
            if (envId == _flat.Parent && _flat.PushLen > 0)
            {
                int pushLen = --_flat.PushLen;
                int top = --_flat.Top;
                _flat.EnvId = envId;
                _flat.Parent = n.A;
                if (bvarIdx < (uint)pushLen)
                {
                    val = Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(_flatPool), (nuint)(uint)(top - (int)bvarIdx));
                    return true;
                }
                uint baseIdx2 = bvarIdx - (uint)pushLen;
                if (baseIdx2 < (uint)_flat.BaseLen)
                {
                    val = Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(EnvPool), (nuint)(uint)(_flat.BaseStart + (int)baseIdx2));
                    return true;
                }
                if (_flat.BaseEnv == EmptyEnv) { val = 0; return false; }
                return TryFollowEnv(_flat.BaseEnv, baseIdx2, out val);
            }
            uint parentId = n.A;
            ref readonly EnvNode parent = ref Unsafe.Add(ref envBase, (nint)parentId);
            if (parent.IsFrame)
            {
                if (!parent.IsSparse)
                {
                    uint idx = bvarIdx - 1;
                    if (idx < parent.B)
                    {
                        val = Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(EnvPool), (nint)(parent.A + idx));
                        return true;
                    }
                    val = 0;
                    return false;
                }
                return TryLookupSparseFrame(in parent, bvarIdx - 1, out val);
            }
            if (bvarIdx == 1) { val = parent.B; return true; }
            SyncFlatEnv(envId);
            int pushLen3 = _flat.PushLen;
            if (bvarIdx < (uint)pushLen3)
            {
                val = Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(_flatPool), (nuint)(uint)(_flat.Top - (int)bvarIdx));
                return true;
            }
            uint baseIdx = bvarIdx - (uint)pushLen3;
            if (baseIdx < (uint)_flat.BaseLen)
            {
                val = Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(EnvPool), (nuint)(uint)(_flat.BaseStart + (int)baseIdx));
                return true;
            }
            if (_flat.BaseEnv == EmptyEnv) { val = 0; return false; }
            return TryFollowEnv(_flat.BaseEnv, baseIdx, out val);
        }
        if (!n.IsSparse)
        {
            if (bvarIdx < n.B)
            {
                val = Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(EnvPool), (nint)(n.A + bvarIdx));
                return true;
            }
            val = 0;
            return false;
        }
        return TryLookupSparseFrame(in n, bvarIdx, out val);
    }

    // Read two distinct bindings (first < last) from the same environment in one header check.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal bool TryEnvLookup2(uint envId, uint first, uint last, out uint v0, out uint v1)
    {
        if (envId == _flat.EnvId)
        {
            if (last < (uint)_flat.PushLen)
            {
                ref uint bufTop = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(_flatPool), _flat.Top);
                v0 = Unsafe.Add(ref bufTop, -(nint)first);
                v1 = Unsafe.Add(ref bufTop, -(nint)last);
                return true;
            }
            return TryEnvLookup2FlatTail(first, last, out v0, out v1);
        }
        ref readonly EnvNode n = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(Envs), (nint)envId);
        if ((n.Meta & (EnvNode.FrameBit | EnvNode.SparseBit)) == EnvNode.FrameBit)
        {
            if (last < n.B)
            {
                ref uint pool = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(EnvPool), (nint)n.A);
                v0 = Unsafe.Add(ref pool, (nuint)first);
                v1 = Unsafe.Add(ref pool, (nuint)last);
                return true;
            }
            v0 = 0;
            v1 = 0;
            return false;
        }
        return TryEnvLookup2Other(envId, first, last, out v0, out v1);
    }

    [MethodImpl(NativeCode.Inline)]
    private bool TryEnvLookup2FlatTail(uint first, uint last, out uint v0, out uint v1)
    {
        int pushLen = _flat.PushLen;
        if (first < (uint)pushLen)
        {
            v0 = Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(_flatPool), (nuint)(uint)(_flat.Top - (int)first));
        }
        else
        {
            uint b0 = first - (uint)pushLen;
            if (b0 < (uint)_flat.BaseLen) v0 = Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(EnvPool), (nuint)(uint)(_flat.BaseStart + (int)b0));
            else if (_flat.BaseEnv == EmptyEnv || !TryFollowEnv(_flat.BaseEnv, b0, out v0))
            {
                v0 = 0;
                v1 = 0;
                return false;
            }
        }
        uint b1 = last - (uint)pushLen;
        if (b1 < (uint)_flat.BaseLen)
        {
            v1 = Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(EnvPool), (nuint)(uint)(_flat.BaseStart + (int)b1));
            return true;
        }
        if (_flat.BaseEnv == EmptyEnv) { v0 = 0; v1 = 0; return false; }
        return TryFollowEnv(_flat.BaseEnv, b1, out v1);
    }

    private bool TryEnvLookup2Other(uint envId, uint first, uint last, out uint v0, out uint v1)
    {
        if (envId == _alt.EnvId && envId != 0)
        {
            SwapFlatEnvs();
            if (last < (uint)_flat.PushLen)
            {
                ref uint bufTop = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(_flatPool), _flat.Top);
                v0 = Unsafe.Add(ref bufTop, -(nint)first);
                v1 = Unsafe.Add(ref bufTop, -(nint)last);
                return true;
            }
            return TryEnvLookup2FlatTail(first, last, out v0, out v1);
        }
        ref EnvNode envBase = ref MemoryMarshal.GetArrayDataReference(Envs);
        ref readonly EnvNode n = ref Unsafe.Add(ref envBase, (nint)envId);
        if (!n.IsFrame)
        {
            if (envId == _flat.Parent && _flat.PushLen > 0)
            {
                int pushLen = --_flat.PushLen;
                int top = --_flat.Top;
                _flat.EnvId = envId;
                _flat.Parent = n.A;
                if (last < (uint)pushLen)
                {
                    ref uint bufTop = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(_flatPool), top);
                    v0 = Unsafe.Add(ref bufTop, -(nint)first);
                    v1 = Unsafe.Add(ref bufTop, -(nint)last);
                    return true;
                }
                return TryEnvLookup2FlatTail(first, last, out v0, out v1);
            }
            uint parentId = n.A;
            ref readonly EnvNode parent = ref Unsafe.Add(ref envBase, (nint)parentId);
            if (parent.IsFrame)
            {
                if (!parent.IsSparse)
                {
                    uint lastIdx = last - 1;
                    if (lastIdx < parent.B)
                    {
                        ref uint pool = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(EnvPool), (nint)parent.A);
                        v0 = first == 0 ? n.B : Unsafe.Add(ref pool, (nuint)(first - 1));
                        v1 = Unsafe.Add(ref pool, (nuint)lastIdx);
                        return true;
                    }
                    v0 = 0;
                    v1 = 0;
                    return false;
                }
                if (first == 0) v0 = n.B;
                else if (!TryLookupSparseFrame(in parent, first - 1, out v0)) { v1 = 0; return false; }
                return TryLookupSparseFrame(in parent, last - 1, out v1);
            }
            if (first == 0 && last == 1)
            {
                v0 = n.B;
                v1 = parent.B;
                return true;
            }
            SyncFlatEnv(envId);
            if (last < (uint)_flat.PushLen)
            {
                ref uint bufTop = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(_flatPool), _flat.Top);
                v0 = Unsafe.Add(ref bufTop, -(nint)first);
                v1 = Unsafe.Add(ref bufTop, -(nint)last);
                return true;
            }
            return TryEnvLookup2FlatTail(first, last, out v0, out v1);
        }
        if (!n.IsSparse)
        {
            if (last < n.B)
            {
                ref uint pool = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(EnvPool), (nint)n.A);
                v0 = Unsafe.Add(ref pool, (nuint)first);
                v1 = Unsafe.Add(ref pool, (nuint)last);
                return true;
            }
            v0 = 0;
            v1 = 0;
            return false;
        }
        if (last < EnvNode.SparseWidth)
        {
            uint support = n.Meta >> EnvNode.SparseShift;
            uint b0 = 1u << (int)first;
            uint b1 = 1u << (int)last;
            uint both = b0 | b1;
            if ((support & both) != both) { v0 = 0; v1 = 0; return false; }
            ref uint pool = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(EnvPool), (nint)n.A);
            v0 = Unsafe.Add(ref pool, (nuint)(uint)(2 * BitOperations.PopCount(support & (b0 - 1)) + 1));
            v1 = Unsafe.Add(ref pool, (nuint)(uint)(2 * BitOperations.PopCount(support & (b1 - 1)) + 1));
            return true;
        }
        if (!TryLookupSparseFrame(in n, first, out v0)) { v1 = 0; return false; }
        return TryLookupSparseFrame(in n, last, out v1);
    }

    // Value ids fit in 29 bits (< 2^31). Returning a non-negative packed long
    // avoids out-parameter stack locals and prolog zeroing in DemandNode.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal long TryEnvLookupPacked(uint envId, uint bvarIdx)
    {
        if (envId == _flat.EnvId)
        {
            int pushLen = _flat.PushLen;
            if (bvarIdx < (uint)pushLen)
                return Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(_flatPool), (nuint)(uint)(_flat.Top - (int)bvarIdx));
            uint baseIdx = bvarIdx - (uint)pushLen;
            if (baseIdx < (uint)_flat.BaseLen)
                return Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(EnvPool), (nuint)(uint)(_flat.BaseStart + (int)baseIdx));
            if (_flat.BaseEnv == EmptyEnv) return -1L;
            return TryFollowEnv(_flat.BaseEnv, baseIdx, out uint fv) ? (long)fv : -1L;
        }
        ref EnvNode envBase = ref MemoryMarshal.GetArrayDataReference(Envs);
        ref readonly EnvNode n = ref Unsafe.Add(ref envBase, (nint)envId);
        if (!n.IsFrame)
        {
            if (bvarIdx == 0) return n.B;
            ref readonly EnvNode parent = ref Unsafe.Add(ref envBase, (nint)n.A);
            if ((parent.Meta & (EnvNode.FrameBit | EnvNode.SparseBit)) == EnvNode.FrameBit)
            {
                uint idx = bvarIdx - 1;
                return idx < parent.B
                    ? Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(EnvPool), (nint)(parent.A + idx))
                    : -1L;
            }
            if (!parent.IsFrame && bvarIdx == 1) return parent.B;
            return TryEnvLookupPackedOther(envId, bvarIdx);
        }
        if (!n.IsSparse)
        {
            return bvarIdx < n.B
                ? Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(EnvPool), (nint)(n.A + bvarIdx))
                : -1L;
        }
        return TryLookupSparseFrame(in n, bvarIdx, out uint sv) ? (long)sv : -1L;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private long TryEnvLookupPackedOther(uint envId, uint bvarIdx)
        => TryEnvLookupOther(envId, bvarIdx, out uint v) ? (long)v : -1L;

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal long TryEnvLookup2Packed(uint envId, uint first, uint last)
    {
        if (envId == _flat.EnvId)
        {
            if (last < (uint)_flat.PushLen)
            {
                ref uint bufTop = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(_flatPool), _flat.Top);
                uint v0 = Unsafe.Add(ref bufTop, -(nint)first);
                uint v1 = Unsafe.Add(ref bufTop, -(nint)last);
                return ((long)v1 << 32) | v0;
            }
            return TryEnvLookup2PackedTail(first, last);
        }
        ref readonly EnvNode n = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(Envs), (nint)envId);
        if ((n.Meta & (EnvNode.FrameBit | EnvNode.SparseBit)) == EnvNode.FrameBit)
        {
            if (last < n.B)
            {
                ref uint pool = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(EnvPool), (nint)n.A);
                uint v0 = Unsafe.Add(ref pool, (nuint)first);
                uint v1 = Unsafe.Add(ref pool, (nuint)last);
                return ((long)v1 << 32) | v0;
            }
            return -1L;
        }
        return TryEnvLookup2PackedOther(envId, first, last);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private long TryEnvLookup2PackedTail(uint first, uint last)
        => TryEnvLookup2FlatTail(first, last, out uint v0, out uint v1) ? (((long)v1 << 32) | v0) : -1L;

    [MethodImpl(MethodImplOptions.NoInlining)]
    private long TryEnvLookup2PackedOther(uint envId, uint first, uint last)
    {
        if (envId == _alt.EnvId && envId != 0)
        {
            SwapFlatEnvs();
            if (last < (uint)_flat.PushLen)
            {
                ref uint bufTop = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(_flatPool), _flat.Top);
                uint v0 = Unsafe.Add(ref bufTop, -(nint)first);
                uint v1 = Unsafe.Add(ref bufTop, -(nint)last);
                return ((long)v1 << 32) | v0;
            }
            return TryEnvLookup2PackedTail(first, last);
        }
        return TryEnvLookup2Other(envId, first, last, out uint a, out uint b) ? (((long)b << 32) | a) : -1L;
    }

    [MethodImpl(NativeCode.Inline)]
    private bool TryFollowEnv(uint envId, uint bvarIdx, out uint val)
    {
        uint cur = envId;
        ref EnvNode envBase = ref MemoryMarshal.GetArrayDataReference(Envs);
        while (true)
        {
            ref readonly EnvNode n = ref Unsafe.Add(ref envBase, (nint)cur);
            if (!n.IsFrame)
            {
                if (bvarIdx == 0) { val = n.B; return true; }
                bvarIdx--;
                cur = n.A;
            }
            else if (!n.IsSparse)
            {
                if (bvarIdx >= n.B) { val = 0; return false; }
                val = Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(EnvPool), (nint)(n.A + bvarIdx));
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
        if (envId == _flat.EnvId)
        {
            int pushLen = _flat.PushLen;
            if (bvarIdx < (uint)pushLen)
                return Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(_flatPool), (nuint)(uint)(_flat.Top - (int)bvarIdx));
            uint baseIdx = bvarIdx - (uint)pushLen;
            if (baseIdx < (uint)_flat.BaseLen)
                return Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(EnvPool), (nuint)(uint)(_flat.BaseStart + (int)baseIdx));
            return FollowEnv(_flat.BaseEnv, baseIdx);
        }
        ref EnvNode envBase = ref MemoryMarshal.GetArrayDataReference(Envs);
        ref readonly EnvNode n = ref Unsafe.Add(ref envBase, (nint)envId);
        if (!n.IsFrame)
        {
            if (bvarIdx == 0) return n.B;
            ref readonly EnvNode parent = ref Unsafe.Add(ref envBase, (nint)n.A);
            if ((parent.Meta & (EnvNode.FrameBit | EnvNode.SparseBit)) == EnvNode.FrameBit)
            {
                uint idx = bvarIdx - 1;
                if (idx < parent.B)
                    return Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(EnvPool), (nint)(parent.A + idx));
            }
            else if (!parent.IsFrame && bvarIdx == 1)
            {
                return parent.B;
            }
            return EnvLookupOther(envId, bvarIdx);
        }
        if (!n.IsSparse && bvarIdx < n.B)
            return Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(EnvPool), (nint)(n.A + bvarIdx));
        return EnvLookupOther(envId, bvarIdx);
    }

    private uint EnvLookupOther(uint envId, uint bvarIdx)
    {
        if (envId == _alt.EnvId && envId != 0)
        {
            SwapFlatEnvs();
            int pushLen = _flat.PushLen;
            if (bvarIdx < (uint)pushLen)
                return Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(_flatPool), (nuint)(uint)(_flat.Top - (int)bvarIdx));
            uint baseIdx = bvarIdx - (uint)pushLen;
            if (baseIdx < (uint)_flat.BaseLen)
                return Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(EnvPool), (nuint)(uint)(_flat.BaseStart + (int)baseIdx));
            return FollowEnv(_flat.BaseEnv, baseIdx);
        }
        ref EnvNode envBase = ref MemoryMarshal.GetArrayDataReference(Envs);
        ref readonly EnvNode current = ref Unsafe.Add(ref envBase, (nint)envId);
        if (!current.IsFrame)
        {
            if (bvarIdx == 0) return current.B;
            if (envId == _flat.Parent && _flat.PushLen > 0)
            {
                int pushLen = --_flat.PushLen;
                int top = --_flat.Top;
                _flat.EnvId = envId;
                _flat.Parent = current.A;
                if (bvarIdx < (uint)pushLen)
                    return Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(_flatPool), (nuint)(uint)(top - (int)bvarIdx));
                uint baseIdx2 = bvarIdx - (uint)pushLen;
                if (baseIdx2 < (uint)_flat.BaseLen)
                    return Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(EnvPool), (nuint)(uint)(_flat.BaseStart + (int)baseIdx2));
                return FollowEnv(_flat.BaseEnv, baseIdx2);
            }
            uint parentId = current.A;
            ref readonly EnvNode parent = ref Unsafe.Add(ref envBase, (nint)parentId);
            if (parent.IsFrame)
            {
                if (!parent.IsSparse)
                {
                    uint idx = bvarIdx - 1;
                    if (idx < parent.B)
                        return Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(EnvPool), (nint)(parent.A + idx));
                    return LooseVariable(idx);
                }
                if (TryLookupSparseFrame(in parent, bvarIdx - 1, out uint sv)) return sv;
                return LooseVariable(bvarIdx - 1);
            }
            if (bvarIdx == 1) return parent.B;
            SyncFlatEnv(envId);
            int pushLen3 = _flat.PushLen;
            if (bvarIdx < (uint)pushLen3)
                return Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(_flatPool), (nuint)(uint)(_flat.Top - (int)bvarIdx));
            uint baseIdx = bvarIdx - (uint)pushLen3;
            if (baseIdx < (uint)_flat.BaseLen)
                return Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(EnvPool), (nuint)(uint)(_flat.BaseStart + (int)baseIdx));
            return FollowEnv(_flat.BaseEnv, baseIdx);
        }
        if (!current.IsSparse && bvarIdx < current.B)
            return Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(EnvPool), (nint)(current.A + bvarIdx));
        return FollowEnv(envId, bvarIdx);
    }
#else
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public bool TryEnvLookup(uint envId, uint bvarIdx, out uint val)
    {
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
        if (bvarIdx < 2 || Envs[envId].IsFrame)
            return FollowEnv(envId, bvarIdx);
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
#endif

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

#if DIESIS_V5
        if ((envA == _flat.EnvId && envB == _alt.EnvId && envB != 0)
            || (envB == _flat.EnvId && envA == _alt.EnvId && envA != 0))
        {
            int high = BitOperations.Log2(supportMask);
            if (high < _flat.PushLen && high < _alt.PushLen)
            {
                ref uint poolBase = ref MemoryMarshal.GetArrayDataReference(_flatPool);
                ref uint fTop = ref Unsafe.Add(ref poolBase, _flat.Top);
                ref uint aTop = ref Unsafe.Add(ref poolBase, _alt.Top);
                uint m = supportMask;
                do
                {
                    nuint k = (nuint)(uint)BitOperations.TrailingZeroCount(m);
                    if (Unsafe.Add(ref fTop, -(nint)k) != Unsafe.Add(ref aTop, -(nint)k)) return false;
                    m &= m - 1;
                } while (m != 0);
                return true;
            }
        }
#endif
        ref EnvNode envBase = ref MemoryMarshal.GetArrayDataReference(Envs);
        // Consume one support bit for each common push, stopping as soon
        // as the remaining environments are identical.
        while (true)
        {
            ref readonly EnvNode a = ref Unsafe.Add(ref envBase, (nint)envA);
            ref readonly EnvNode b = ref Unsafe.Add(ref envBase, (nint)envB);
            if (((a.Meta | b.Meta) & EnvNode.FrameBit) != 0)
            {
                if (a.IsSparse || b.IsSparse)
                    return EnvsAgreeOnSupportSparse(envA, envB, supportMask);
                if (!a.IsFrame) return PushesAgreeWithFrame(envA, in b, supportMask);
                if (!b.IsFrame) return PushesAgreeWithFrame(envB, in a, supportMask);
                return FramesAgree(in a, in b, supportMask);
            }
            if ((supportMask & 1) != 0 && a.B != b.B) return false;
            supportMask >>= 1;
            envA = a.A;
            envB = b.A;
            if (supportMask == 0 || envA == envB) return true;
        }
    }

    private bool PushesAgreeWithFrame(uint env, in EnvNode other, uint mask)
    {
        int high = BitOperations.Log2(mask);
        if (other.B <= (uint)high) return false;
#if DIESIS_V5
        if (env == _flat.EnvId && high < _flat.PushLen)
        {
            ref uint bufTop = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(_flatPool), _flat.Top);
            ref uint poolStart = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(EnvPool), (nint)other.A);
            do
            {
                nuint k = (nuint)(uint)BitOperations.TrailingZeroCount(mask);
                if (Unsafe.Add(ref bufTop, -(nint)k) != Unsafe.Add(ref poolStart, k)) return false;
                mask &= mask - 1;
            } while (mask != 0);
            return true;
        }
        if (env == _alt.EnvId && env != 0 && high < _alt.PushLen)
        {
            ref uint bufTop = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(_flatPool), _alt.Top);
            ref uint poolStart = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(EnvPool), (nint)other.A);
            do
            {
                nuint k = (nuint)(uint)BitOperations.TrailingZeroCount(mask);
                if (Unsafe.Add(ref bufTop, -(nint)k) != Unsafe.Add(ref poolStart, k)) return false;
                mask &= mask - 1;
            } while (mask != 0);
            return true;
        }
#endif
        ref EnvNode envBase = ref MemoryMarshal.GetArrayDataReference(Envs);
        ref uint poolWalkStart = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(EnvPool), (nint)other.A);
        int offset = 0;
        while (mask != 0)
        {
            ref readonly EnvNode node = ref Unsafe.Add(ref envBase, (nint)env);
            if (node.IsFrame)
            {
                if (!node.IsSparse) return FramesAgree(in node, in other, mask, offset);
                uint m = mask;
                while (m != 0)
                {
                    int k = BitOperations.TrailingZeroCount(m);
                    if (!TryLookupSparseFrame(in node, (uint)k, out uint va)
                        || va != Unsafe.Add(ref poolWalkStart, (nuint)(uint)(k + offset)))
                        return false;
                    m &= m - 1;
                }
                return true;
            }
            if ((mask & 1) != 0 && node.B != Unsafe.Add(ref poolWalkStart, (nuint)(uint)offset)) return false;
            env = node.A;
            offset++;
            mask >>= 1;
        }
        return true;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private bool FramesAgree(in EnvNode a, in EnvNode b, uint mask, int offsetB = 0)
    {
        int high = BitOperations.Log2(mask);
        if (a.B <= (uint)high || b.B <= (uint)(high + offsetB)) return false;
        ref uint poolBase = ref MemoryMarshal.GetArrayDataReference(EnvPool);
        ref uint first = ref Unsafe.Add(ref poolBase, (nint)a.A);
        ref uint second = ref Unsafe.Add(ref poolBase, (nint)b.A + offsetB);
        do
        {
            nuint k = (nuint)(uint)BitOperations.TrailingZeroCount(mask);
            if (Unsafe.Add(ref first, k) != Unsafe.Add(ref second, k)) return false;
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

#if DIESIS_V5
    private bool EnvsAgreeOnSupportDiff(uint envA, uint envB, uint supportMask, out int diffBit)
    {
        diffBit = -1;
        if (envA == envB || supportMask == 0u) return true;
        if ((supportMask & ExprArena.SupportWideBit) != 0) return false;

        if ((envA == _flat.EnvId && envB == _alt.EnvId && envB != 0)
            || (envB == _flat.EnvId && envA == _alt.EnvId && envA != 0))
        {
            int high = BitOperations.Log2(supportMask);
            if (high < _flat.PushLen && high < _alt.PushLen)
            {
                ref uint poolBase = ref MemoryMarshal.GetArrayDataReference(_flatPool);
                ref uint fTop = ref Unsafe.Add(ref poolBase, _flat.Top);
                ref uint aTop = ref Unsafe.Add(ref poolBase, _alt.Top);
                uint m = supportMask;
                do
                {
                    int k = BitOperations.TrailingZeroCount(m);
                    if (Unsafe.Add(ref fTop, -(nint)(uint)k) != Unsafe.Add(ref aTop, -(nint)(uint)k))
                    {
                        diffBit = k;
                        return false;
                    }
                    m &= m - 1;
                } while (m != 0);
                return true;
            }
        }

        ref EnvNode envBase = ref MemoryMarshal.GetArrayDataReference(Envs);
        int bit = 0;
        while (true)
        {
            ref readonly EnvNode a = ref Unsafe.Add(ref envBase, (nint)envA);
            ref readonly EnvNode b = ref Unsafe.Add(ref envBase, (nint)envB);
            if (((a.Meta | b.Meta) & EnvNode.FrameBit) != 0)
            {
                if (!a.IsSparse && !b.IsSparse)
                {
                    if (!a.IsFrame) return PushesAgreeWithFrameDiff(envA, in b, supportMask, bit, out diffBit);
                    if (!b.IsFrame) return PushesAgreeWithFrameDiff(envB, in a, supportMask, bit, out diffBit);
                    return FramesAgreeDiff(in a, in b, supportMask, bit, 0, out diffBit);
                }
                uint m = supportMask;
                while (m != 0)
                {
                    int k = BitOperations.TrailingZeroCount(m);
                    if (!TryEnvLookup(envA, (uint)k, out uint va)
                        || !TryEnvLookup(envB, (uint)k, out uint vb)
                        || va != vb)
                    {
                        diffBit = bit + k;
                        return false;
                    }
                    m &= m - 1;
                }
                return true;
            }
            if ((supportMask & 1) != 0 && a.B != b.B)
            {
                diffBit = bit;
                return false;
            }
            supportMask >>= 1;
            envA = a.A;
            envB = b.A;
            bit++;
            if (supportMask == 0 || envA == envB) return true;
        }
    }

    private bool FramesAgreeDiff(in EnvNode a, in EnvNode b, uint mask, int bitBase, int offsetB, out int diffBit)
    {
        diffBit = -1;
        ref uint poolBase = ref MemoryMarshal.GetArrayDataReference(EnvPool);
        ref uint first = ref Unsafe.Add(ref poolBase, (nint)a.A);
        ref uint second = ref Unsafe.Add(ref poolBase, (nint)b.A);
        uint aLen = a.B;
        uint bLen = b.B;
        do
        {
            int k = BitOperations.TrailingZeroCount(mask);
            if ((uint)k >= aLen || (uint)(k + offsetB) >= bLen
                || Unsafe.Add(ref first, k) != Unsafe.Add(ref second, k + offsetB))
            {
                diffBit = bitBase + k;
                return false;
            }
            mask &= mask - 1;
        } while (mask != 0);
        return true;
    }

    private bool PushesAgreeWithFrameDiff(uint env, in EnvNode other, uint mask, int bitBase, out int diffBit)
    {
        diffBit = -1;
        uint otherLen = other.B;
        ref uint poolStart = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(EnvPool), (nint)other.A);
        if (env == _flat.EnvId)
        {
            int high = BitOperations.Log2(mask);
            if (high < _flat.PushLen)
            {
                ref uint bufTop = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(_flatPool), _flat.Top);
                do
                {
                    int k = BitOperations.TrailingZeroCount(mask);
                    if ((uint)k >= otherLen || Unsafe.Add(ref bufTop, -(nint)(uint)k) != Unsafe.Add(ref poolStart, (nuint)(uint)k))
                    {
                        diffBit = bitBase + k;
                        return false;
                    }
                    mask &= mask - 1;
                } while (mask != 0);
                return true;
            }
        }
        else if (env == _alt.EnvId && env != 0)
        {
            int high = BitOperations.Log2(mask);
            if (high < _alt.PushLen)
            {
                ref uint bufTop = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(_flatPool), _alt.Top);
                do
                {
                    int k = BitOperations.TrailingZeroCount(mask);
                    if ((uint)k >= otherLen || Unsafe.Add(ref bufTop, -(nint)(uint)k) != Unsafe.Add(ref poolStart, (nuint)(uint)k))
                    {
                        diffBit = bitBase + k;
                        return false;
                    }
                    mask &= mask - 1;
                } while (mask != 0);
                return true;
            }
        }

        ref EnvNode envBase = ref MemoryMarshal.GetArrayDataReference(Envs);
        int offset = 0;
        while (mask != 0)
        {
            ref readonly EnvNode node = ref Unsafe.Add(ref envBase, (nint)env);
            if (node.IsFrame)
            {
                if (!node.IsSparse)
                    return FramesAgreeDiff(in node, in other, mask, bitBase + offset, offset, out diffBit);
                uint m = mask;
                while (m != 0)
                {
                    int k = BitOperations.TrailingZeroCount(m);
                    if ((uint)(k + offset) >= otherLen
                        || !TryLookupSparseFrame(in node, (uint)k, out uint va)
                        || va != Unsafe.Add(ref poolStart, k + offset))
                    {
                        diffBit = bitBase + offset + k;
                        return false;
                    }
                    m &= m - 1;
                }
                return true;
            }
            if ((mask & 1) != 0)
            {
                if ((uint)offset >= otherLen || node.B != Unsafe.Add(ref poolStart, offset))
                {
                    diffBit = bitBase + offset;
                    return false;
                }
            }
            env = node.A;
            offset++;
            mask >>= 1;
        }
        return true;
    }

    private bool EnvsAgreeOnWideSupportDiff(uint envA, uint envB, ulong mask, out int diffBit)
    {
        diffBit = -1;
        if (envA == envB || mask == 0UL) return true;
        int maxBit = BitOperations.Log2(mask);
        uint curA = envA;
        uint curB = envB;
        int idx = 0;
        ref EnvNode envBase = ref MemoryMarshal.GetArrayDataReference(Envs);
        while (idx <= maxBit)
        {
            if (curA == curB) return true;
            ref readonly EnvNode na = ref Unsafe.Add(ref envBase, (nint)curA);
            ref readonly EnvNode nb = ref Unsafe.Add(ref envBase, (nint)curB);
            if (((na.Meta | nb.Meta) & EnvNode.FrameBit) == 0)
            {
                if (((mask >> idx) & 1UL) != 0 && na.B != nb.B)
                {
                    diffBit = idx;
                    return false;
                }
                curA = na.A;
                curB = nb.A;
                idx++;
                continue;
            }
            ulong rem = mask & (~0UL << idx);
            while (rem != 0)
            {
                int tz = BitOperations.TrailingZeroCount(rem);
                uint b = (uint)(tz - idx);
                if (!TryEnvLookup(curA, b, out uint va)
                    || !TryEnvLookup(curB, b, out uint vb)
                    || va != vb)
                {
                    diffBit = tz;
                    return false;
                }
                rem &= rem - 1;
            }
            return true;
        }
        return true;
    }
#endif

#if DIESIS_V5
    // EnvsAgreeOnSupport for the first 64 variables.
    private bool EnvsAgreeOnWord(uint envA, uint envB, ulong support)
    {
        ref EnvNode envBase = ref MemoryMarshal.GetArrayDataReference(Envs);
        while (support != 0 && envA != envB)
        {
            ref readonly EnvNode a = ref Unsafe.Add(ref envBase, (nuint)envA);
            ref readonly EnvNode b = ref Unsafe.Add(ref envBase, (nuint)envB);
            uint either = a.Meta | b.Meta;
            if ((either & EnvNode.FrameBit) != 0)
            {
                if ((either & EnvNode.SparseBit) == 0 && (a.Meta & b.Meta & EnvNode.FrameBit) != 0)
                {
                    int high = BitOperations.Log2(support);
                    return high < (int)a.B && high < (int)b.B && WordsAgree(
                        ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(EnvPool), (nint)a.A),
                        ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(EnvPool), (nint)b.A), support);
                }
                return LookupsAgree(envA, envB, support);
            }
            if ((support & 1) != 0 && a.B != b.B) return false;
            support >>= 1;
            envA = a.A;
            envB = b.A;
        }
        return true;
    }

    private static bool WordsAgree(ref uint first, ref uint second, ulong wanted)
    {
        for (; wanted != 0; wanted &= wanted - 1)
        {
            nint at = BitOperations.TrailingZeroCount(wanted);
            if (Unsafe.Add(ref first, at) != Unsafe.Add(ref second, at)) return false;
        }
        return true;
    }

    private bool LookupsAgree(uint envA, uint envB, ulong support)
    {
        for (; support != 0; support &= support - 1)
        {
            uint at = (uint)BitOperations.TrailingZeroCount(support);
            if (!TryEnvLookup(envA, at, out uint a) || !TryEnvLookup(envB, at, out uint b) || a != b) return false;
        }
        return true;
    }
#endif

    /// <summary>
    /// Arbitrary-width counterpart to <see cref="EnvsAgreeOnSupport"/> for expressions with
    /// <c>LooseBVars &gt; 31</c>. Walks shared <c>EnvPush</c> prefixes in lockstep and short-circuits
    /// immediately on pointer equality (<c>curA == curB</c>), falling back to exact lookup only
    /// when a frame boundary is reached.
    /// </summary>
    public bool EnvsAgreeOnWideSupport(uint envA, uint envB, ReadOnlySpan<ulong> bits)
    {
        if (envA == envB) return true;
#if DIESIS_V5
        if (bits.Length == 1) return EnvsAgreeOnWord(envA, envB, bits[0]);
#endif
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
        _retired.Add(Envs);
        Envs = GrownPrefix(Envs, NextPoolCapacity(Envs.Length, id + 1), id);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private void GrowEnvPool(long required, int start)
    {
        if (required > Array.MaxLength)
            throw StoreFull("environment pool", Array.MaxLength);
        _retired.Add(EnvPool);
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
        var next = LargePages.NewArray<Slot>(newLen);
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
#if DIESIS_V5
        _retired.Add(old);
#endif
        _envFrameSlots = next;
    }

    // ---- level lists & substitutions -------------------------------------

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public ReadOnlySpan<LevelId> LevelListSpan(uint listId)
        => LevelPool.AsSpan(LevelListStart[listId], LevelListLen[listId]);

#if DIESIS_V5
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public uint InternLevelList1(LevelId level)
    {
        uint key = (uint)level.Value;
        ref MonoSlot slot = ref _lvlList1Slots[IdBucket(key) & (uint)(_lvlList1Slots.Length - 1)];
        if (slot.Epoch == _levelEpoch && slot.Key == key) return slot.ValId;
        return InternLevelList1Slow(level, ref slot);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint InternLevelList1Slow(LevelId level, ref MonoSlot fastSlot)
    {
        uint key = (uint)level.Value;
        uint hash = Mix((0x9E3779B1u ^ key) * 0x85EBCA77u);
        uint mask = (uint)_lvlListSlots.Length - 1;
        uint slot = hash & mask;
        uint epoch = _levelEpoch;
        while (true)
        {
            ref Slot s = ref _lvlListSlots[slot];
            if (s.Epoch != epoch)
            {
                if (!HasRoom(_lvlListTableCount, _lvlListSlots.Length))
                    throw StoreFull("level list table", _lvlListSlots.Length);
                int start = LevelPoolCount;
                long requiredPool = (long)start + 1;
                if (requiredPool > LevelPool.Length)
                {
                    if (requiredPool > Array.MaxLength)
                        throw StoreFull("level pool", Array.MaxLength);
                    LargePages.Resize(ref LevelPool, NextPoolCapacity(LevelPool.Length, (int)requiredPool));
                }
                int id = LevelListCount;
                if (id >= Array.MaxLength)
                    throw StoreFull("level lists", Array.MaxLength);
                if (id >= LevelListStart.Length)
                {
                    int next = NextPoolCapacity(LevelListStart.Length, id + 1);
                    LargePages.Resize(ref LevelListStart, next);
                    LargePages.Resize(ref LevelListLen, next);
                }
                LevelPool[start] = level;
                LevelPoolCount = (int)requiredPool;
                LevelListCount = id + 1;
                LevelListStart[id] = start;
                LevelListLen[id] = 1;
                s.Epoch = epoch;
                s.Hash = hash;
                s.Id = (uint)id;
                if (NeedsGrowth(++_lvlListTableCount, _lvlListSlots.Length)) GrowLevelLists();
                fastSlot = new MonoSlot { Epoch = epoch, Key = key, ValId = (uint)id };
                return (uint)id;
            }
            if (s.Hash == hash && LevelListLen[s.Id] == 1 && LevelPool[LevelListStart[s.Id]] == level)
            {
                fastSlot = new MonoSlot { Epoch = epoch, Key = key, ValId = s.Id };
                return s.Id;
            }
            slot = (slot + 1) & mask;
        }
    }
#endif

    [MethodImpl(NativeCode.Inline)]
    public uint InternLevelList(ReadOnlySpan<LevelId> levels)
    {
        int len = levels.Length;
        if (len == 0) return EmptyLevelList;
#if DIESIS_V5
        if (len == 1) return InternLevelList1(levels[0]);
#endif

        uint h;
        unchecked
        {
            h = (uint)len * 0x9E3779B1u;
            for (int i = 0; i < len; i++)
                h = (h ^ (uint)levels[i].Value) * 0x85EBCA77u;
        }
        uint hash = Mix(h);

        uint mask = (uint)_lvlListSlots.Length - 1;
        uint slot = hash & mask;
        uint epoch = _levelEpoch;

        while (true)
        {
            ref Slot s = ref _lvlListSlots[slot];
            if (s.Epoch != epoch)
            {
                if (!HasRoom(_lvlListTableCount, _lvlListSlots.Length))
                    throw StoreFull("level list table", _lvlListSlots.Length);
                int start = LevelPoolCount;
                long requiredPool = (long)start + len;
                if (requiredPool > LevelPool.Length)
                {
                    if (requiredPool > Array.MaxLength)
                        throw StoreFull("level pool", Array.MaxLength);
                    LargePages.Resize(ref LevelPool, NextPoolCapacity(LevelPool.Length, (int)requiredPool));
                }

                int id = LevelListCount;
                if (id >= Array.MaxLength)
                    throw StoreFull("level lists", Array.MaxLength);
                if (id >= LevelListStart.Length)
                {
                    int next = NextPoolCapacity(LevelListStart.Length, id + 1);
                    LargePages.Resize(ref LevelListStart, next);
                    LargePages.Resize(ref LevelListLen, next);
                }

                levels.CopyTo(LevelPool.AsSpan(start, len));
                LevelPoolCount = (int)requiredPool;
                LevelListCount = id + 1;
                LevelListStart[id] = start;
                LevelListLen[id] = len;

                s.Epoch = epoch;
                s.Hash = hash;
                s.Id = (uint)id;
                if (NeedsGrowth(++_lvlListTableCount, _lvlListSlots.Length)) GrowLevelLists();
                return (uint)id;
            }

            if (s.Hash == hash && LevelListLen[s.Id] == len)
            {
                int start = LevelListStart[s.Id];
                if (len == 2)
                {
                    if (LevelPool[start] == levels[0] && LevelPool[start + 1] == levels[1])
                        return s.Id;
                }
                else if (len == 3)
                {
                    if (LevelPool[start] == levels[0] && LevelPool[start + 1] == levels[1] && LevelPool[start + 2] == levels[2])
                        return s.Id;
                }
#if DIESIS_V5
                else if (SameWords(MemoryMarshal.Cast<LevelId, uint>(LevelPool.AsSpan(start, len)), MemoryMarshal.Cast<LevelId, uint>(levels)))
#else
                else if (LevelPool.AsSpan(start, len).SequenceEqual(levels))
#endif
                {
                    return s.Id;
                }
            }

            slot = (slot + 1) & mask;
        }
    }

    private void GrowLevelLists()
    {
        int newLen = _lvlListSlots.Length * 2;
        var next = LargePages.NewArray<Slot>(newLen);
        uint mask = (uint)newLen - 1;
        uint epoch = _levelEpoch;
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
        uint epoch = _levelEpoch;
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
        uint epoch = _levelEpoch;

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
#if DIESIS_V5
                ReadOnlySpan<LevelId> levels = LevelListSpan(levelListId);
                // Then it gives every term the value that the empty one gives, and
                // what was found under either serves the other.
                bool same = Shapes is { } checker && checker.StandForThemselves(levelParams, levels);
                Subs[id] = new LevelSubNode(levelParams, levelListId, levels, same ? EmptySub : (uint)id);
#else
                Subs[id] = new LevelSubNode(levelParams, levelListId);
#endif
                s.Epoch = epoch;
                s.Hash = hash;
                s.Id = (uint)id;
                if (NeedsGrowth(++_subTableCount, _subSlots.Length)) GrowSubs();
#if DIESIS_V5
                return Subs[id].Use;
#else
                return (uint)id;
#endif
            }

            if (s.Hash == hash)
            {
                ref readonly LevelSubNode existing = ref Subs[s.Id];
                if (existing.LevelListId == levelListId
                    && SameNames(existing.Params, levelParams))
#if DIESIS_V5
                    return existing.Use;
#else
                    return s.Id;
#endif
            }

            slot = (slot + 1) & mask;
        }
    }

    // Declarations have few level parameters, so compare them in place.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static bool SameNames(NameId[] stored, NameId[] wanted)
    {
        if (ReferenceEquals(stored, wanted)) return true;
        if (stored.Length != wanted.Length) return false;
        for (int i = 0; i < stored.Length; i++)
            if (stored[i].Value != wanted[i].Value) return false;
        return true;
    }

    private void GrowSubs()
    {
        int newLen = _subSlots.Length * 2;
        var next = LargePages.NewArray<Slot>(newLen);
        uint mask = (uint)newLen - 1;
        uint epoch = _levelEpoch;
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

#if DIESIS_V5
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal ref Key2ValSlot LevelSubstSlot(uint subId, LevelId src, out uint epoch)
    {
        epoch = _levelEpoch;
        return ref _lvlSubstSlots[Hash2(subId, (uint)src.Value) & LevelSubstMask];
    }
#endif

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public bool TryGetLevelSubst(uint subId, LevelId src, out LevelId dst)
    {
        ref readonly Key2ValSlot s = ref _lvlSubstSlots[Hash2(subId, (uint)src.Value) & LevelSubstMask];
        if (s.Epoch == _levelEpoch && s.KeyA == subId && s.KeyB == (uint)src.Value)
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
        s.Epoch = _levelEpoch;
        s.KeyA = subId;
        s.KeyB = (uint)src.Value;
        s.Val = (uint)dst.Value;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public bool TryGetLevelListSubst(uint subId, uint srcListId, out uint dstListId)
    {
        ref readonly Key2ValSlot s = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(_lvlListSubstSlots), (nuint)(Hash2(subId, srcListId) & LevelListSubstMask));
        if (s.Epoch == _levelEpoch && s.KeyA == subId && s.KeyB == srcListId)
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
        ref Key2ValSlot s = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(_lvlListSubstSlots), (nuint)(Hash2(subId, srcListId) & LevelListSubstMask));
        s.Epoch = _levelEpoch;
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
        => ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(_conversions), (nuint)(BucketHash(pair) & DefEqPosMask));

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal Conversion LookupConversion(ulong pair)
    {
        ref readonly ConversionEntry e = ref Entry(pair);
        return e.Pair == pair && (e.Stamp == _epoch || e.Stamp >= _failuresFrom) ? e.Result : Conversion.Unknown;
    }

#if DIESIS_V5
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal Conversion LookupConversion(ulong pair, out int slot)
    {
        slot = (int)(BucketHash(pair) & DefEqPosMask);
        ref readonly ConversionEntry e = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(_conversions), slot);
        return e.Pair == pair && (e.Stamp == _epoch || e.Stamp >= _failuresFrom) ? e.Result : Conversion.Unknown;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal void RememberConversionAt(int slot, ulong pair, Conversion result)
    {
        // _conversions is a readonly fixed-size array, so `slot` computed from
        // `BucketHash(pair) & DefEqPosMask` remains valid across arbitrary recursion.
        Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(_conversions), slot) = new ConversionEntry
        {
            Pair = pair, Result = result,
            Stamp = result == Conversion.Equal ? _epoch : _declEpoch | FailureStamp,
        };
    }
#endif

    internal void RememberConversion(ulong pair, Conversion result)
    {
        Entry(pair) = new ConversionEntry
        {
            Pair = pair, Result = result,
            Stamp = result == Conversion.Equal ? _epoch : _declEpoch | FailureStamp,
        };
    }

#if DIESIS_V5
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal int FirstDiffCongruent(in ValNode left, in ValNode right)
        => FirstDiffCongruent(in left, in right, out _);

    internal readonly record struct SpineMiss(uint Left, uint Right, ulong Pair, int Slot, Conversion Prior);

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal int FirstDiffCongruent(in ValNode left, in ValNode right, out SpineMiss miss)
    {
        int count = (int)left.C;
        if (count == 0) { miss = default; return -1; }
        ref uint pool = ref MemoryMarshal.GetArrayDataReference(SpinePool);
        ref uint lPtr = ref Unsafe.Add(ref pool, (nint)left.B);
        ref uint rPtr = ref Unsafe.Add(ref pool, (nint)right.B);
        for (nint i = 0; i < count; i++)
        {
            uint a = Unsafe.Add(ref lPtr, i);
            uint b = Unsafe.Add(ref rPtr, i);
            if (a == b) continue;
            ulong pair = ConversionKey(a, b);
            Conversion prior = LookupConversion(pair, out int slot);
            if (prior == Conversion.Equal) continue;
            miss = new SpineMiss(a, b, pair, slot, prior);
            return (int)i;
        }
        miss = default;
        return -1;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public bool HasDefEqPos(uint a, uint b)
    {
        ulong pair = ConversionKey(a, b);
        ref readonly ConversionEntry entry = ref Entry(pair);
        return entry.Pair == pair && entry.Result == Conversion.Equal && entry.Stamp == _epoch;
    }
#else
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public bool HasDefEqPos(uint a, uint b)
        => LookupConversion(ConversionKey(a, b)) == Conversion.Equal;
#endif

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
        ref readonly Key2ValSlot s = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(_constValSlots), (nuint)(Hash2((uint)name.Value, levelListId) & ConstCacheMask));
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
        ref Key2ValSlot s = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(_constValSlots), (nuint)(Hash2((uint)name.Value, levelListId) & ConstCacheMask));
        s.Epoch = _epoch;
        s.KeyA = (uint)name.Value;
        s.KeyB = levelListId;
        s.Val = val;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public bool TryGetConstType(NameId name, uint levelListId, out uint val)
    {
        ref readonly Key2ValSlot s = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(_constTypeSlots), (nuint)(Hash2((uint)name.Value, levelListId) & ConstCacheMask));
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
        ref Key2ValSlot s = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(_constTypeSlots), (nuint)(Hash2((uint)name.Value, levelListId) & ConstCacheMask));
        s.Epoch = _epoch;
        s.KeyA = (uint)name.Value;
        s.KeyB = levelListId;
        s.Val = val;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal uint EvalClosedPlus1(ExprId expr, uint subId)
    {
#if DIESIS_V5
        Key2ValSlot[] slots = _evalClosedSlots;
        uint slot = Hash2(expr.Value, subId) & ((uint)slots.Length - 1);
        ref readonly Key2ValSlot first = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(slots), (nuint)slot);
        if (first.Epoch != _epoch) return 0;
        if (first.KeyA == expr.Value && first.KeyB == subId) return first.Val + 1;
        return EvalClosedCollisionPlus1(expr.Value, subId, slot);
#else
        return TryGetEvalClosed(expr, subId, out uint val) ? val + 1 : 0;
#endif
    }

#if DIESIS_V5
    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint EvalClosedCollisionPlus1(uint exprVal, uint subId, uint slot)
    {
        Key2ValSlot[] slots = _evalClosedSlots;
        ref Key2ValSlot slotsRef = ref MemoryMarshal.GetArrayDataReference(slots);
        uint mask = (uint)slots.Length - 1;
        uint epoch = _epoch;
        while (true)
        {
            slot = (slot + 1) & mask;
            ref readonly Key2ValSlot s = ref Unsafe.Add(ref slotsRef, (nuint)slot);
            if (s.Epoch != epoch) return 0;
            if (s.KeyA == exprVal && s.KeyB == subId) return s.Val + 1;
        }
    }
#endif

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public bool TryGetEvalClosed(ExprId expr, uint subId, out uint val)
    {
#if DIESIS_V5
        Key2ValSlot[] slots = _evalClosedSlots;
        uint slot = Hash2(expr.Value, subId) & ((uint)slots.Length - 1);
        ref readonly Key2ValSlot first = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(slots), (nuint)slot);
        if (first.Epoch != _epoch)
        {
            val = 0;
            return false;
        }
        if (first.KeyA == expr.Value && first.KeyB == subId)
        {
            val = first.Val;
            return true;
        }
        // No value has the number zero.
        val = FindEvalClosedFurther(expr.Value, subId, slot);
        return val != 0;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint FindEvalClosedFurther(uint exprVal, uint subId, uint slot)
    {
        Key2ValSlot[] slots = _evalClosedSlots;
        ref Key2ValSlot slotsRef = ref MemoryMarshal.GetArrayDataReference(slots);
        uint mask = (uint)slots.Length - 1;
        uint epoch = _epoch;
        while (true)
        {
            slot = (slot + 1) & mask;
            ref readonly Key2ValSlot s = ref Unsafe.Add(ref slotsRef, (nuint)slot);
            if (s.Epoch != epoch) return 0;
            if (s.KeyA == exprVal && s.KeyB == subId) return s.Val;
        }
#else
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
#endif
    }

    public void PutEvalClosed(ExprId expr, uint subId, uint val)
    {
#if DIESIS_V5
        Key2ValSlot[] slots = _evalClosedSlots;
        ref Key2ValSlot slotsRef = ref MemoryMarshal.GetArrayDataReference(slots);
        uint mask = (uint)slots.Length - 1;
        uint slot = Hash2(expr.Value, subId) & mask;
        uint epoch = _epoch;
        while (true)
        {
            ref Key2ValSlot s = ref Unsafe.Add(ref slotsRef, (nuint)slot);
            if (s.Epoch != epoch)
            {
                if (!HasRoom(_evalClosedCount, slots.Length))
                    return;
                s.Epoch = epoch;
                s.KeyA = expr.Value;
                s.KeyB = subId;
                s.Val = val;
                if (NeedsGrowth(++_evalClosedCount, slots.Length)) GrowEvalClosed();
                return;
            }
            if (s.KeyA == expr.Value && s.KeyB == subId)
            {
                s.Val = val;
                return;
            }
            slot = (slot + 1) & mask;
        }
#else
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
#endif
    }

    private void GrowEvalClosed()
    {
        int newLen = _evalClosedSlots.Length * 2;
        var next = LargePages.NewArray<Key2ValSlot>(newLen);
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
#if DIESIS_V5
        _retired.Add(old);
#endif
        _evalClosedSlots = next;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static uint OpenGroup(uint expr, uint sub)
    {
#if DIESIS_V5
        return StartHash(expr, sub);
#else
        uint key = unchecked(expr * 0x9E3779B1u ^ sub * 0xC2B2AE3Du);
        return key ^ (key >> 16);
#endif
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
#if DIESIS_V5 && DIESIS_GRAPH
        if (_evalOpenExactSlots.Length == 0) { val = 0; candidateEnvId = 0; return false; }
#endif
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
#if DIESIS_V5 && DIESIS_GRAPH
        if (_evalOpenExactSlots.Length == 0)
        {
            _evalOpenExactSlots = new TripleKeySlot[2_048];
            _evalOpenSlots = new TripleKeySlot[(int)EvalOpenMask + 1];
        }
#endif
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
        var next = LargePages.NewArray<TripleKeySlot>(newLen);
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
#if DIESIS_V5 && DIESIS_GRAPH
        if (_inferCheckOpenExactSlots.Length == 0) { found = default; return false; }
#endif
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
#if DIESIS_V5
        => (CheckedOpenWord(expr) & (1UL << (int)expr.Value)) != 0;
#else
        => (Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(_checkedOpenBits), (nint)((expr.Value >> 6) & InferCheckOpenSupMask)) & (1UL << (int)expr.Value)) != 0;
#endif

#if DIESIS_V5
    // A term whose bit another one has set is numbered and looked up before its
    // first check instead of being staged, which costs far more than the bit.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal ref ulong CheckedOpenWord(ExprId expr)
    {
        ulong[] bits = _checkedOpenBits;
        return ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(bits), (nint)((expr.Value >> 6) & (uint)(bits.Length - 1)));
    }

    // A large file shares each bit of the small filter between many terms, so
    // the filter grows with the file. Every part of the wider one starts as a
    // copy, because the low bits of an id keep their meaning. A term that was
    // marked before stays marked. Only a new session clears the marks, so a
    // long one needs more places: up to 8 MB in place of 256 KB.
    internal void WidenCheckedOpen(int terms)
    {
        ulong[] bits = _checkedOpenBits;
        int words = Math.Min((int)BitOperations.RoundUpToPowerOf2(((uint)terms + 63) >> 6),
            _longSession ? CheckedOpenWordsOfLongSession : CheckedOpenWords);
        if (words <= bits.Length) return;
        ulong[] wide = LargePages.NewArray<ulong>(words);
        if (_longSession) LargePages.Advise(wide);
        // Mostly no term was marked yet, and then every page stays untouched.
        if (bits.AsSpan().ContainsAnyExcept(0UL))
            for (int at = 0; at < words; at += bits.Length) bits.CopyTo(wide, at);
        _checkedOpenBits = wide;
    }

    private const int CheckedOpenWords = 1 << 15, CheckedOpenWordsOfLongSession = 1 << 20;

    // The store has room for the values of a large part of a large file.
    private readonly bool _longSession;

    // A node keyed by its shape representative records its judgment under
    // that representative. Let lookups by the node's own id find it too.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal void MarkCheckedOpen(ExprId expr) => CheckedOpenWord(expr) |= 1UL << (int)expr.Value;

#endif
    public void PutInferCheckOpen(ExprId expr, uint envId, uint subId, uint typeVal, int maxConstOrder, uint uparamSetId)
    {
#if DIESIS_V5
        MarkCheckedOpen(expr);
#else
        _checkedOpenBits[(expr.Value >> 6) & InferCheckOpenSupMask] |= 1UL << (int)expr.Value;
#endif
#if DIESIS_V5 && DIESIS_GRAPH
        if (_inferCheckOpenExactSlots.Length == 0)
        {
            _inferCheckOpenExactSlots = new InferCheckOpenSlot[2_048];
            _inferCheckOpenSupSlots = new InferCheckOpenSlot[(int)InferCheckOpenSupMask + 1];
        }
#endif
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
        var next = LargePages.NewArray<InferCheckOpenSlot>(newLen);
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

    internal uint CheckedExprEpoch => _epoch;

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal ref readonly CheckedExprSlot CheckedExprSlotAt(ExprId expr)
        => ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(_checkedExprSlots), (nint)(IdBucket(expr.Value) & CheckedExprMask));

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

#if DIESIS_V5 && DIESIS_GRAPH
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public bool MayHaveCheckedClosed(ExprId expr)
        => (Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(_checkedClosedBits), (nint)((expr.Value >> 6) & 4095u)) & (1UL << (int)expr.Value)) != 0;

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public void MarkCheckedClosed(ExprId expr)
        => _checkedClosedBits[(expr.Value >> 6) & 4095u] |= 1UL << (int)expr.Value;
#endif

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public void PutCheckedExpr(ExprId expr, uint typeVal, int maxConstOrder, uint uparamSetId)
    {
#if DIESIS_V5 && DIESIS_GRAPH
        _checkedClosedBits[(expr.Value >> 6) & 4095u] |= 1UL << (int)expr.Value;
#endif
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
