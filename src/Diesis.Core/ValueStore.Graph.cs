#if DIESIS_GRAPH
using System;
#if DIESIS_V5
using System.Numerics;
#endif
using System.Runtime.CompilerServices;
using System.Runtime.InteropServices;
#if DIESIS_V5
using System.Runtime.Intrinsics;
#endif

namespace Diesis;

internal sealed partial class ValueStore
{
    // An unreduced closure is a node of the source DAG paired with its captures.
    // The children are implicit: follow the source edges in that environment.
    // Forcing may erase arguments. It can fill ValuePlusOne, never CheckedType.
    internal struct Closure
    {
        internal uint Expr, Env, Sub;
        internal uint ValuePlusOne, CheckedType;
        internal int MaxOrder;
        internal uint Parameters;
#if DIESIS_V4
        internal int Previous;
#endif
    }

    internal Closure[] Graph;
    private int[] _graphIndex;
    private readonly int[] _recentClosure;
    private int _graphCount;

#if DIESIS_V5
    // The node that an exact expression and environment resolved to under
    // the empty substitution. Within one epoch environments are append-only
    // and a node is never removed, so the handle stays one that DemandNode
    // may return for the pair. Every reset advances the epoch.
    internal struct ExactClosure
    {
        internal uint Expr, Env, Epoch;
        internal int Closure;
    }

    private ExactClosure[] _exactClosures = [];

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static uint ExactClosureHash(uint expr, uint env)
    {
        uint key = unchecked(expr + env * 0x85EBCA77u);
        return key ^ (key >> 15);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal ref ExactClosure ExactClosureSlot(ExprId expr, uint env)
    {
        ExactClosure[] slots = _exactClosures;
        return ref Unsafe.Add(
            ref MemoryMarshal.GetArrayDataReference(slots),
            (nint)(ExactClosureHash(expr.Value, env) & (uint)(slots.Length - 1)));
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal int ExactClosureFor(ExprId expr, uint env)
    {
        ref readonly ExactClosure slot = ref ExactClosureSlot(expr, env);
        return slot.Expr == expr.Value && slot.Env == env && slot.Epoch == _epoch ? slot.Closure : 0;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal void RememberExactClosure(ExprId expr, uint env, int closure)
    {
        ExactClosureSlot(expr, env) =
            new ExactClosure { Expr = expr.Value, Env = env, Epoch = _epoch, Closure = closure };
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static uint ClosureHash(uint expr, uint env, uint sub)
    {
        // Related syntax often has consecutive ids. Offset a run by its
        // environment and substitution to keep those probes close together.
        // Fold high bits down for widely separated expression ids.
        uint key = unchecked(expr + env * 0x85EBCA77u + sub * 0xC2B2AE3Du);
        return key ^ (key >> 15);
    }
#endif

#if DIESIS_V5
    // A value id fits in the low 31 bits. An environment id is an array
    // index and cannot have its high bit set. When the substitution is
    // empty and the expression reads at most two bindings, Env and Sub
    // can hold their exact values. A single binding occupies both words.
    // The tag keeps this key disjoint from the ordinary (env, sub) form.
    internal const uint CaptureTag = 1u << 31;
#endif

#if DIESIS_V5
    // Any other loaded term is keyed by the values of all its captures. They
    // lie in this pool in variable order behind their fingerprint, and Env is
    // the tagged index of that word. Sub is the bare tag, which no other key
    // form has: the second value of a pair and an ordinary substitution both
    // leave it clear. Expr is the shape and fixes the number of values. A key
    // never changes, so an entry stays exact until the graph and this pool
    // reset together.
    private uint[] _captures = new uint[4096];
    private int _captureCount;

    // The checker that numbers the shapes of the loaded terms. It names itself
    // before every declaration and direct request. A scratch store has none,
    // and a function there keeps its own term.
    internal ValueChecker? Shapes;

    // A support has one bit for each value.
    private const int MaxCaptures = 64;

    // Room behind the count: the hash, all values, and the rest of a block
    // that a comparison reads past the last one.
    private const int CaptureRoom = MaxCaptures + 1 + 8;

    [MethodImpl(MethodImplOptions.NoInlining)]
    private void GrowCaptures()
    {
        long required = (long)_captureCount + CaptureRoom + 1;
        if (required > Array.MaxLength) throw StoreFull("closure captures", Array.MaxLength);
        uint[] old = _captures;
        _captures = GrownPrefix(old, NextPoolCapacity(old.Length, (int)required), _captureCount);
        _retired.Add(old);
    }

    // The node of a shape under the values that the environment gives to the
    // support, in ascending order. The support is not empty. Zero means it
    // does not exist and was not to be made, and a negative answer that the
    // environment lacks a value.
    //
    // The values are staged behind the published keys. Nothing refers to them
    // before a new node moves the count, and everything that can throw comes
    // before the first published write.
    internal int FindOrAddCaptured(uint expr, uint env, ulong support, bool create)
    {
        int start = _captureCount;
        if (_captures.Length - start <= CaptureRoom) GrowCaptures();
        if (env != _flat.EnvId && !Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(Envs), (nint)env).IsFrame) SyncFlatEnv(env);
        ref uint pool = ref MemoryMarshal.GetArrayDataReference(_captures);
        ref uint staged = ref Unsafe.Add(ref pool, start + 1);
        ref uint end = ref staged;
        uint hash = unchecked(expr * 0x9E3779B1u);
        int last = 63 - BitOperations.LeadingZeroCount(support);
        if (env == _flat.EnvId && last - _flat.PushLen < _flat.BaseLen)
        {
            // An empty support counts 64 zeros, which ends the loop.
            int pushed = Math.Min(_flat.PushLen, MaxCaptures);
            ref uint top = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(_flatPool), _flat.Top);
            for (int i; (i = BitOperations.TrailingZeroCount(support)) < pushed; support &= support - 1)
            {
                uint value = Unsafe.Add(ref top, -(nint)i);
                end = value;
                end = ref Unsafe.Add(ref end, 1);
                hash = BitOperations.Crc32C(hash, value);
            }
            if (support != 0)
            {
                ref uint first = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(EnvPool), _flat.BaseStart);
                support >>= pushed;
                do
                {
                    uint value = Unsafe.Add(ref first, BitOperations.TrailingZeroCount(support));
                    end = value;
                    end = ref Unsafe.Add(ref end, 1);
                    hash = BitOperations.Crc32C(hash, value);
                    support &= support - 1;
                } while (support != 0);
            }
        }
        else
        {
            long read = TryReadCaptures(env, support, ref staged, hash);
            if (read < 0) return -1;
            hash = (uint)read;
            end = ref Unsafe.Add(ref staged, BitOperations.PopCount(support));
        }

        ref int head = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(_graphIndex),
            (nint)(CaptureBucket(hash) & (uint)(_graphIndex.Length - 1)));
        ref Closure graph = ref MemoryMarshal.GetArrayDataReference(Graph);
        for (int id = head; id != 0;)
        {
            ref readonly Closure n = ref Unsafe.Add(ref graph, (nuint)(uint)id);
            if (n.Expr == expr && n.Sub == CaptureTag)
            {
                // The shape fixes the number of values. What a block holds
                // past the last one does not count.
                ref uint stored = ref Unsafe.Add(ref pool, (nint)(n.Env & ~CaptureTag) + 1);
                nint count = Unsafe.ByteOffset(ref staged, ref end) >>> 2;
                nint i = 0;
                while (true)
                {
                    uint differ = Vector256.ExtractMostSignificantBits(
                        Vector256.Equals(Vector256.LoadUnsafe(ref stored, (nuint)i), Vector256.LoadUnsafe(ref staged, (nuint)i))) ^ 0xFF;
                    if (differ != 0)
                    {
                        if (i + BitOperations.TrailingZeroCount(differ) >= count) return id;
                        break;
                    }
                    if ((i += 8) >= count) return id;
                }
            }
            id = n.Previous;
        }
        if (!create) return 0;
        Unsafe.Add(ref pool, start) = hash;
        if (_graphCount + 1 == Graph.Length)
        {
            uint bucket = GrowGraph(new ExprId(expr), (uint)start | CaptureTag, CaptureTag);
            head = ref _graphIndex[bucket];
            graph = ref MemoryMarshal.GetArrayDataReference(Graph);
        }
        int added = ++_graphCount;
        _captureCount = (int)(Unsafe.ByteOffset(ref pool, ref end) >>> 2);
        Unsafe.Add(ref graph, (nuint)(uint)added) =
            new Closure { Expr = expr, Env = (uint)start | CaptureTag, Sub = CaptureTag, Previous = head };
        head = added;
        return added;
    }

    // The same values without a search, or false if one is missing.
    internal bool TryReadValues(uint env, ulong support, ref uint target)
    {
        if (env != _flat.EnvId && !Envs[env].IsFrame) SyncFlatEnv(env);
        return TryReadCaptures(env, support, ref target, 0) >= 0;
    }

    // The values from an environment that is no push over a dense frame with
    // room for all of them. Returns the new hash, or -1 if one is missing.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private long TryReadCaptures(uint env, ulong support, ref uint target, uint hash)
    {
        if (env == _flat.EnvId)
        {
            int pushed = Math.Min(_flat.PushLen, MaxCaptures);
            // Without pushes this stands before the first element and is not read.
            ref uint top = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(_flatPool), _flat.Top);
            for (int i; (i = BitOperations.TrailingZeroCount(support)) < pushed; support &= support - 1)
            {
                uint value = Unsafe.Add(ref top, -(nint)i);
                target = value;
                target = ref Unsafe.Add(ref target, 1);
                hash = BitOperations.Crc32C(hash, value);
            }
            return TryReadCapturesSparse(env, support, ref target, ref hash) ? hash : -1L;
        }
        ref readonly EnvNode n = ref Envs[env];
        if (n.IsSparse) return TryReadCapturesSparse(env, support, ref target, ref hash) ? hash : -1L;
        if (64 - BitOperations.LeadingZeroCount(support) > n.B) return -1;
        ref uint first = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(EnvPool), (nint)n.A);
        do
        {
            uint value = Unsafe.Add(ref first, BitOperations.TrailingZeroCount(support));
            target = value;
            target = ref Unsafe.Add(ref target, 1);
            hash = BitOperations.Crc32C(hash, value);
            support &= support - 1;
        } while (support != 0);
        return hash;
    }

    // A sparse frame lists its bindings in order. The bitmap of the first
    // positions gives the place of each, as in TryLookupSparseFrame.
    private bool TryReadCapturesSparse(uint env, ulong support, ref uint target, ref uint hash)
    {
        bool flat = env == _flat.EnvId;
        int pushed = flat ? _flat.PushLen : 0;
        ref readonly EnvNode frame = ref Envs[flat ? _flat.BaseEnv : env];
        uint h = hash;
        if (frame.IsSparse && 64 - BitOperations.LeadingZeroCount(support) - pushed <= EnvNode.SparseWidth)
        {
            uint wanted = (uint)(support >> pushed);
            uint held = frame.Meta >> EnvNode.SparseShift;
            if ((wanted & ~held) != 0) return false;
            ref uint pairs = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(EnvPool), (nint)frame.A + 1);
            do
            {
                uint below = (wanted & (0 - wanted)) - 1;
                uint value = Unsafe.Add(ref pairs, 2 * BitOperations.PopCount(held & below));
                target = value;
                target = ref Unsafe.Add(ref target, 1);
                h = BitOperations.Crc32C(h, value);
                wanted &= wanted - 1;
            } while (wanted != 0);
            hash = h;
            return true;
        }
        for (; support != 0; support &= support - 1)
        {
            if (!TryEnvLookup(env, (uint)BitOperations.TrailingZeroCount(support), out uint value)) return false;
            target = value;
            target = ref Unsafe.Add(ref target, 1);
            h = BitOperations.Crc32C(h, value);
        }
        hash = h;
        return true;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static uint CaptureBucket(uint hash) => hash ^ (hash >> 15);

    // The index position of a stored key of any form.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private uint StoredHash(uint expr, uint env, uint sub)
        => (sub & CaptureTag) != 0 ? CaptureBucket(_captures[env & ~CaptureTag]) : ClosureHash(expr, env, sub);
#endif

    // Node numbers survive recursive descent even if a child grows both arrays.
    // Index zero is reserved. A slot referring to a different environment is
    // only a suggestion until the caller has compared all free variables.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal int FindClosure(ExprId expr, uint env, uint sub, out uint bucket)
    {
        uint mask = (uint)_graphIndex.Length - 1;
#if DIESIS_V5
        bucket = ClosureHash(expr.Value, env, sub) & mask;
#else
        bucket = OpenExact(expr.Value, env, sub) & mask;
#endif
#if DIESIS_V4
        // The stable node is also its exact index entry. A miss leaves the
        // bucket ready for insertion without searching for an empty slot.
#if DIESIS_V5
        int id = Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(_graphIndex), (nint)bucket);
        ref Closure graphBase = ref MemoryMarshal.GetArrayDataReference(Graph);
        while (id != 0)
        {
            ref readonly Closure n = ref Unsafe.Add(ref graphBase, id);
            if (n.Expr == expr.Value && n.Env == env && n.Sub == sub) return id;
            id = n.Previous;
        }
#else
        int id = _graphIndex[bucket];
        while (id != 0)
        {
            ref readonly Closure n = ref Graph[id];
            if (n.Expr == expr.Value && n.Env == env && n.Sub == sub) return id;
            id = n.Previous;
        }
#endif
        return 0;
#else
        while (true)
        {
            int id = _graphIndex[bucket];
            if (id == 0) return 0;
            ref readonly Closure n = ref Graph[id];
            if (n.Expr == expr.Value && n.Env == env && n.Sub == sub) return id;
            bucket = (bucket + 1) & mask;
        }
#endif
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
#if DIESIS_V5
    internal ref int RecentClosure(ExprId expr, uint sub)
    {
        int[] recent = _recentClosure;
        return ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(recent), (nint)(OpenGroup(expr.Value, sub) & (uint)(recent.Length - 1)));
    }
#else
    internal int RecentClosure(ExprId expr, uint sub)
        => _recentClosure[OpenGroup(expr.Value, sub) & (uint)(_recentClosure.Length - 1)];
#endif

#if DIESIS_V5
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal int FindOrAddClosureNoRecent(ExprId expr, uint env, uint sub)
    {
        int[] index = _graphIndex;
        uint bucket = ClosureHash(expr.Value, env, sub) & (uint)(index.Length - 1);
        ref int idxSlot = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(index), (nint)bucket);
        int head = idxSlot;
        Closure[] graph = Graph;
        ref Closure graphBase = ref MemoryMarshal.GetArrayDataReference(graph);
        int id = head;
        while (id != 0)
        {
            ref readonly Closure n = ref Unsafe.Add(ref graphBase, (nuint)(uint)id);
            if (n.Expr == expr.Value && n.Env == env && n.Sub == sub) return id;
            id = n.Previous;
        }
        int next = _graphCount + 1;
        if (next < graph.Length)
        {
            _graphCount = next;
            Unsafe.Add(ref graphBase, (nuint)(uint)next) =
                new Closure { Expr = expr.Value, Env = env, Sub = sub, Previous = head };
            idxSlot = next;
            return next;
        }
        return AddClosureGrowNoRecent(expr, env, sub);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private int AddClosureGrowNoRecent(ExprId expr, uint env, uint sub)
    {
        uint bucket = GrowGraph(expr, env, sub);
        int id = ++_graphCount;
        ref int idxSlot = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(_graphIndex), (nint)bucket);
        Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(Graph), (nuint)(uint)id) =
            new Closure { Expr = expr.Value, Env = env, Sub = sub, Previous = idxSlot };
        idxSlot = id;
        return id;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal int FindOrAddClosure(ExprId expr, uint env, uint sub, ref int recent)
    {
        int[] index = _graphIndex;
        uint bucket = ClosureHash(expr.Value, env, sub) & (uint)(index.Length - 1);
        ref int idxSlot = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(index), (nint)bucket);
        int head = idxSlot;
        Closure[] graph = Graph;
        ref Closure graphBase = ref MemoryMarshal.GetArrayDataReference(graph);
        int id = head;
        while (id != 0)
        {
            ref readonly Closure n = ref Unsafe.Add(ref graphBase, (nuint)(uint)id);
            if (n.Expr == expr.Value && n.Env == env && n.Sub == sub) return id;
            id = n.Previous;
        }
        int next = _graphCount + 1;
        if (next < graph.Length)
        {
            _graphCount = next;
            Unsafe.Add(ref graphBase, (nuint)(uint)next) =
                new Closure { Expr = expr.Value, Env = env, Sub = sub, Previous = head };
            idxSlot = next;
            recent = next;
            return next;
        }
        return AddClosureGrow(expr, env, sub, ref recent);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private int AddClosureGrow(ExprId expr, uint env, uint sub, ref int recent)
    {
        uint bucket = GrowGraph(expr, env, sub);
        int id = ++_graphCount;
        ref int idxSlot = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(_graphIndex), (nint)bucket);
        Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(Graph), (nuint)(uint)id) =
            new Closure { Expr = expr.Value, Env = env, Sub = sub, Previous = idxSlot };
        idxSlot = id;
        recent = id;
        return id;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal int AddClosureNoRecent(ExprId expr, uint env, uint sub, uint bucket)
    {
        if (_graphCount + 1 == Graph.Length) bucket = GrowGraph(expr, env, sub);
        int id = ++_graphCount;
        ref int idxSlot = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(_graphIndex), (nint)bucket);
        Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(Graph), id) =
            new Closure { Expr = expr.Value, Env = env, Sub = sub, Previous = idxSlot };
        idxSlot = id;
        return id;
    }

#endif
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal int AddClosure(ExprId expr, uint env, uint sub, uint bucket)
#if DIESIS_V5
        => AddClosure(expr, env, sub, bucket, ref RecentClosure(expr, sub));

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal int AddClosure(ExprId expr, uint env, uint sub, uint bucket, ref int recent)
#endif
    {
        if (_graphCount + 1 == Graph.Length) bucket = GrowGraph(expr, env, sub);
        int id = ++_graphCount;
#if DIESIS_V5
        ref int idxSlot = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(_graphIndex), (nint)bucket);
        Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(Graph), id) =
            new Closure { Expr = expr.Value, Env = env, Sub = sub, Previous = idxSlot };
        idxSlot = id;
        recent = id;
#else
#if DIESIS_V4
        Graph[id] = new Closure { Expr = expr.Value, Env = env, Sub = sub, Previous = _graphIndex[bucket] };
#else
        Graph[id] = new Closure { Expr = expr.Value, Env = env, Sub = sub };
#endif
        _graphIndex[bucket] = id;
        _recentClosure[OpenGroup(expr.Value, sub) & (uint)(_recentClosure.Length - 1)] = id;
#endif
        return id;
    }

    private uint GrowGraph(ExprId expr, uint env, uint sub)
    {
        if (Graph.Length >= MaxTableSlots / 2) throw StoreFull("closure graph", Graph.Length);
#if DIESIS_V5
        int oldLen = Graph.Length;
        int factor = oldLen < 131_072 ? 4 : 2;
        int newGraphLen = Math.Min(MaxTableSlots / 2, oldLen * factor);
        int newIndexLen = newGraphLen * 2;
        _retired.Add(Graph);
        _retired.Add(_graphIndex);
        Graph = GrownPrefix(Graph, newGraphLen, _graphCount + 1);
        var next = new int[newIndexLen];
#else
        Array.Resize(ref Graph, Graph.Length * 2);
        var next = new int[_graphIndex.Length * 2];
#endif
        uint mask = (uint)next.Length - 1;
#if DIESIS_V5
        ref Closure gBase = ref MemoryMarshal.GetArrayDataReference(Graph);
        ref int nBase = ref MemoryMarshal.GetArrayDataReference(next);
        int gCount = _graphCount;
        for (int i = 1; i <= gCount; i++)
        {
            ref Closure n = ref Unsafe.Add(ref gBase, i);
            uint j = StoredHash(n.Expr, n.Env, n.Sub) & mask;
            n.Previous = Unsafe.Add(ref nBase, (nint)j);
            Unsafe.Add(ref nBase, (nint)j) = i;
        }
#else
        for (int i = 1; i <= _graphCount; i++)
        {
            ref readonly Closure n = ref Graph[i];
#if DIESIS_V5
            uint j = ClosureHash(n.Expr, n.Env, n.Sub) & mask;
#else
            uint j = OpenExact(n.Expr, n.Env, n.Sub) & mask;
#endif
#if DIESIS_V4
            Graph[i].Previous = next[j];
#else
            while (next[j] != 0) j = (j + 1) & mask;
#endif
            next[j] = i;
        }
#endif
        _graphIndex = next;
#if DIESIS_V5
        uint bucket = StoredHash(expr.Value, env, sub) & mask;
#else
        uint bucket = OpenExact(expr.Value, env, sub) & mask;
#endif
#if !DIESIS_V4
        while (next[bucket] != 0) bucket = (bucket + 1) & mask;
#endif
        return bucket;
    }

#if DIESIS_V5
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal void CheckClosure(int id, uint type, int order, uint parameters)
    {
        ref Closure n = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(Graph), id);
        MarkCheckedOpen(new ExprId(n.Expr));
        if (n.CheckedType == 0) _inferCheckOpenExactCount++;
        n.CheckedType = type;
        n.MaxOrder = order;
        n.Parameters = parameters;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal void ForceClosure(int id, uint value)
    {
        ref Closure node = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(Graph), id);
        if (node.ValuePlusOne == 0) _evalOpenExactCount++;
        node.ValuePlusOne = value + 1;
    }
#else
    internal void CheckClosure(int id, uint type, int order, uint parameters)
    {
        ref Closure n = ref Graph[id];
        _checkedOpenBits[(n.Expr >> 6) & (uint)InferCheckOpenSupMask] |= 1UL << (int)n.Expr;
        if (n.CheckedType == 0) _inferCheckOpenExactCount++;
        n.CheckedType = type;
        n.MaxOrder = order;
        n.Parameters = parameters;
    }

    internal void ForceClosure(int id, uint value)
    {
        ref Closure node = ref Graph[id];
        if (node.ValuePlusOne == 0) _evalOpenExactCount++;
        node.ValuePlusOne = value + 1;
    }
#endif

    // Every pushed binding has one identity for this session. Frames are
    // already interned by content. An id can only be reused after a reset.
    // V5 keeps the first child on its parent and indexes only siblings.
#if DIESIS_V5
    private Key2ValSlot[] _pushSlots;
    private int _pushCount;
    private int _growPushAt;

    private void SetPushThreshold()
        => _growPushAt = _pushSlots.Length == MaxTableSlots ? int.MaxValue : _pushSlots.Length / 2;

    // Store push depth above the base frame in bits 3..31 of Meta (0 on overflow).
    // SyncFlatEnv uses this to allocate and fill the flat view in a single pass.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private uint PushMetaFrom(in EnvNode p, uint value)
    {
        uint open = (p.Meta & EnvNode.OpenBit)
            | ((Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(Nodes), (nuint)value).Meta & ValNode.OpenBit) != 0 ? EnvNode.OpenBit : 0u);
        uint pd = p.Meta >> 3;
        uint depth = p.IsFrame ? 1u : (pd != 0 && pd < (1u << 29) - 1u ? pd + 1u : 0u);
        return open | (depth << 3);
    }
#else
    private uint[] _pushIndex;
    private int _pushCount;
#endif

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private uint InternBinding(uint parent, uint value)
    {
#if DIESIS_V5
        // The first binding below each parent lives outside the overflow
        // index. It never moves until the session ends.
        ref EnvNode envBase = ref MemoryMarshal.GetArrayDataReference(Envs);
        ref EnvNode parentNode = ref Unsafe.Add(ref envBase, (nuint)parent);
        uint first = parentNode.FirstChild;
        if (first == 0)
        {
            uint meta = PushMetaFrom(in parentNode, value);
            uint id = AllocEnv();
            ref EnvNode newBase = ref MemoryMarshal.GetArrayDataReference(Envs);
            Unsafe.Add(ref newBase, (nuint)id) = new EnvNode
            {
                Meta = meta,
                A = parent, B = value,
            };
            Unsafe.Add(ref newBase, (nuint)parent).FirstChild = id;
            AdvanceFlatEnv(parent, id, value);
            return id;
        }
        if (Unsafe.Add(ref envBase, (nuint)first).B == value)
        {
            AdvanceFlatEnv(parent, first, value);
            return first;
        }
        return InternOverflow(parent, value);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private uint InternOverflow(uint parent, uint value)
    {
        uint epoch = _epoch;
        Key2ValSlot[] slots = _pushSlots;
        ref Key2ValSlot slotsRef = ref MemoryMarshal.GetArrayDataReference(slots);
        uint mask = (uint)slots.Length - 1;
        uint bucket = Hash2(parent, value) & mask;
        while (true)
        {
            ref Key2ValSlot s = ref Unsafe.Add(ref slotsRef, (nuint)bucket);
            if (s.Epoch != epoch)
            {
                if (!HasRoom(_pushCount, slots.Length))
                    throw StoreFull("binding index", slots.Length);
                ref readonly EnvNode parentNode = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(Envs), (nuint)parent);
                uint meta = PushMetaFrom(in parentNode, value);
                uint fresh = AllocEnv();
                Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(Envs), (nuint)fresh) = new EnvNode
                {
                    Meta = meta,
                    A = parent, B = value,
                };
                AdvanceFlatEnv(parent, fresh, value);
                s.Epoch = epoch;
                s.KeyA = parent;
                s.KeyB = value;
                s.Val = fresh;
                if (++_pushCount >= _growPushAt) GrowPushIndex();
                return fresh;
            }
            if (s.KeyA == parent && s.KeyB == value)
            {
                AdvanceFlatEnv(parent, s.Val, value);
                return s.Val;
            }
            bucket = (bucket + 1) & mask;
        }
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private void GrowPushIndex()
    {
        int oldLen = _pushSlots.Length;
        if (oldLen >= MaxTableSlots) throw StoreFull("binding index", MaxTableSlots);
        int newLen = oldLen < 262_144 ? oldLen * 4 : oldLen * 2;
        if (newLen > MaxTableSlots || newLen <= 0) newLen = MaxTableSlots;
        var next = new Key2ValSlot[newLen];
        uint mask = (uint)newLen - 1;
        uint epoch = _epoch;
        Key2ValSlot[] old = _pushSlots;
        ref Key2ValSlot oldBase = ref MemoryMarshal.GetArrayDataReference(old);
        ref Key2ValSlot nextBase = ref MemoryMarshal.GetArrayDataReference(next);
        for (int i = 0; i < old.Length; i++)
        {
            Key2ValSlot entry = Unsafe.Add(ref oldBase, i);
            if (entry.Epoch != epoch) continue;
            uint bucket = Hash2(entry.KeyA, entry.KeyB) & mask;
            while (Unsafe.Add(ref nextBase, (nuint)bucket).Epoch == epoch) bucket = (bucket + 1) & mask;
            Unsafe.Add(ref nextBase, (nuint)bucket) = entry;
        }
        _retired.Add(old);
        _pushSlots = next;
        SetPushThreshold();
    }
#else
        uint mask = (uint)_pushIndex.Length - 1;
        uint bucket = Hash2(parent, value) & mask;
        while (true)
        {
            uint id = _pushIndex[bucket];
            if (id == 0) break;
            ref readonly EnvNode n = ref Envs[id];
            if (n.A == parent && n.B == value)
                return id;
            bucket = (bucket + 1) & mask;
        }
        uint fresh = AllocEnv();
        Envs[fresh] = new EnvNode
        {
            Meta = Envs[parent].IsOpen || Nodes[value].IsOpen ? EnvNode.OpenBit : 0u,
            A = parent, B = value,
        };
        _pushIndex[bucket] = fresh;
        if (++_pushCount * 10L >= _pushIndex.Length * 7L) GrowPushIndex();
        return fresh;
    }

    private void GrowPushIndex()
    {
        if (_pushIndex.Length >= MaxTableSlots) throw StoreFull("binding index", MaxTableSlots);
        var next = new uint[_pushIndex.Length * 2];
        uint mask = (uint)next.Length - 1;
        foreach (uint id in _pushIndex)
        {
            if (id == 0) continue;
            ref readonly EnvNode n = ref Envs[id];
            uint bucket = Hash2(n.A, n.B) & mask;
            while (next[bucket] != 0) bucket = (bucket + 1) & mask;
            next[bucket] = id;
        }
        _pushIndex = next;
    }
#endif

#if DIESIS_V5
    // Different expressions can ask about the same pair of immutable
    // environments. A set bit means the two bindings at that position
    // have already agreed by value id. No conversion results enter here.
    private struct CaptureAgreement
    {
        internal uint Epoch, Env, Other;
        internal ulong Equal, Differ;
    }

    private readonly CaptureAgreement[] _agreements;

    // The caller expands the conservative wide marker before passing a
    // single exact word. Bit 31 here denotes an actual variable.
    internal bool AgreeOnCaptures(uint env, uint other, ulong support)
    {
        CaptureAgreement[] agreements = _agreements;
        ref CaptureAgreement row = ref Unsafe.Add(
            ref MemoryMarshal.GetArrayDataReference(agreements),
            (nint)(Hash2(env, other) & (uint)(agreements.Length - 1)));
        ulong knownEq = 0;
        ulong knownDiff = 0;
        if (row.Epoch == _epoch && row.Env == env && row.Other == other)
        {
            knownDiff = row.Differ;
            if ((support & knownDiff) != 0) return false;
            knownEq = row.Equal;
            if ((support & ~knownEq) == 0) return true;
        }
        return AgreeOnCapturesMiss(env, other, support, ref row, knownEq, knownDiff);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private bool AgreeOnCapturesMiss(uint env, uint other, ulong support, ref CaptureAgreement row, ulong knownEq, ulong knownDiff)
    {
        ulong missing = support & ~knownEq;
        bool equal = missing < ExprArena.SupportWideBit
            ? EnvsAgreeOnSupportDiff(env, other, (uint)missing, out int diffBit)
            : EnvsAgreeOnWideSupportDiff(env, other, missing, out diffBit);
        if (!equal)
        {
            if ((uint)diffBit < 64u)
            {
                row = new CaptureAgreement
                {
                    Epoch = _epoch, Env = env, Other = other,
                    Equal = knownEq, Differ = knownDiff | (1UL << diffBit),
                };
            }
            return false;
        }
        row = new CaptureAgreement
        {
            Epoch = _epoch, Env = env, Other = other,
            Equal = knownEq | support, Differ = knownDiff,
        };
        return true;
    }
#endif

    private void ResetGraph()
    {
#if DIESIS_V5
        _pushCount = 0;
#else
        if (_pushCount != 0)
        {
            _pushCount = 0;
            Array.Clear(_pushIndex);
        }
#endif
#if DIESIS_V5
        ClearFlatEnvs();
#endif
        if (_graphCount == 0) return;
#if DIESIS_V5
        int count = _graphCount;
        _graphCount = 0;
        if (count * 8 < _graphIndex.Length)
        {
            uint mask = (uint)_graphIndex.Length - 1;
            int[] index = _graphIndex;
            Closure[] graph = Graph;
            for (int i = 1; i <= count; i++)
            {
                ref readonly Closure n = ref graph[i];
                index[StoredHash(n.Expr, n.Env, n.Sub) & mask] = 0;
            }
        }
        else
        {
            Array.Clear(_graphIndex);
        }
        if (count * 8 < _recentClosure.Length)
        {
            uint rmask = (uint)_recentClosure.Length - 1;
            int[] recent = _recentClosure;
            Closure[] graph = Graph;
            for (int i = 1; i <= count; i++)
            {
                ref readonly Closure n = ref graph[i];
                recent[OpenGroup(n.Expr, n.Sub) & rmask] = 0;
            }
        }
        else
        {
            Array.Clear(_recentClosure);
        }
        _captureCount = 0;
#else
        _graphCount = 0;
        Array.Clear(_graphIndex);
        Array.Clear(_recentClosure);
#endif
    }
}

internal sealed partial class ValueChecker
{
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private int OpenClosure(ExprId expr, uint env, uint sub, bool create)
#if DIESIS_V5
        => DemandNode(expr, in _a[expr], env, sub, create);

    // An open node carries both a delayed computation and its independent
    // judgment. Resolve the existing handle before allocating or rehashing.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private int DemandNode(ExprId expr, in Node syntax, uint env, uint sub, bool create)
    {
        // Check the complete support. A large index shifted down under
        // binders can leave conservative bits even when LooseBVars is small.
        if (sub == ValueStore.EmptySub)
        {
            uint capEnv = 0;
            uint capSub = 0;
            bool captured = false;
            if ((syntax.Flags & ExprTraits.InlineSupportOverflow) == 0)
            {
                uint mask = (uint)syntax.Flags >> 4;
                if (mask != 0)
                {
                    uint rem = mask & (mask - 1);
                    if ((rem & (rem - 1)) == 0)
                    {
                        uint last = syntax.LooseBVars - 1;
                        if (rem == 0)
                        {
                            long a = _store.TryEnvLookupPacked(env, last);
                            if (a >= 0) { capEnv = (uint)a | ValueStore.CaptureTag; capSub = (uint)a; captured = true; }
                        }
                        else
                        {
                            uint first = (uint)BitOperations.TrailingZeroCount(mask);
                            long pair = _store.TryEnvLookup2Packed(env, first, last);
                            if (pair >= 0) { capEnv = (uint)pair | ValueStore.CaptureTag; capSub = (uint)(pair >> 32); captured = true; }
                        }
                    }
                }
            }
            else
            {
                uint code = ((uint)syntax.Flags >> 5) & 31u;
                if (code < ExprArena.OverflowCaptureMany)
                {
                    uint last = syntax.LooseBVars - 1;
                    if (code == ExprArena.OverflowCaptureSingle)
                    {
                        long a = _store.TryEnvLookupPacked(env, last);
                        if (a >= 0) { capEnv = (uint)a | ValueStore.CaptureTag; capSub = (uint)a; captured = true; }
                    }
                    else
                    {
                        long pair = _store.TryEnvLookup2Packed(env, code, last);
                        if (pair >= 0) { capEnv = (uint)pair | ValueStore.CaptureTag; capSub = (uint)(pair >> 32); captured = true; }
                    }
                }
            }
            if (captured)
            {
                ExprId key = ShapeOf(expr, in syntax);
                return create
                    ? _store.FindOrAddClosureNoRecent(key, capEnv, capSub)
                    : _store.FindClosure(key, capEnv, capSub, out _);
            }
        }

        // A term that was numbered before goes straight to the search.
        if (sub == ValueStore.EmptySub)
        {
            ref readonly ShapeMemo m = ref ShapeMemoSlot(expr.Value);
            if (m.Expr != expr.Value || m.Support == 0) return DemandCaptures(expr, in syntax, env, create);
            int id = _store.FindOrAddCaptured(m.Rep, env, m.Support, create);
            if (id >= 0) return id;
        }
        return DemandEnvironment(expr, in syntax, env, sub, create);
    }

    // Key a loaded term of more captures by its shape and all their values. A
    // copy of the term at another binder depth, or the same term in another
    // environment, then finds the first node with its value and judgment.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private int DemandCaptures(ExprId expr, in Node syntax, uint env, bool create)
    {
        if (Shaped(syntax.Tag))
        {
            // Without a memo entry the term keeps its own form of key.
            uint rep = ShapeOfFirst(expr, in syntax).Value;
            ref readonly ShapeMemo m = ref ShapeMemoSlot(expr.Value);
            if (m.Expr == expr.Value && m.Support != 0)
            {
                int id = _store.FindOrAddCaptured(rep, env, m.Support, create);
                if (id >= 0) return id;
            }
        }
        return DemandEnvironment(expr, in syntax, env, ValueStore.EmptySub, create);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private int DemandEnvironment(ExprId expr, in Node syntax, uint env, uint sub, bool create)
    {
        // This fixed table survives graph growth. Keep the probed slot
        // through an exact miss so admission need not look it up again.
        ref int recent = ref _store.RecentClosure(expr, sub);
        int id = recent;
        if (id != 0)
        {
            ref readonly ValueStore.Closure entry = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(_store.Graph), (nuint)(uint)id);
            if (entry.Expr == expr.Value && entry.Sub == sub &&
                (entry.Env == env
                 || (!TopBindingsDiffer(in syntax, env, entry.Env) && SameBindings(expr, in syntax, env, entry.Env)))) return id;
        }
        return create
            ? _store.FindOrAddClosure(expr, env, sub, ref recent)
            : _store.FindClosure(expr, env, sub, out _);
    }

    // A captured node is keyed by its capture values, never by the slots
    // that held them. Two loaded terms whose loose variables differ only by
    // an order-preserving renaming denote the same term once the variables
    // receive the same values in order. ShapeOf maps each such term to one
    // representative loaded term of its class.
    //
    // Number the loose variables of a term by rank. A part of it reads a
    // subset of them, and its relation is that subset as a bit set of ranks.
    // Below a binder the relation has one more low bit for the bound variable.
    // Two terms get one representative only if they have the same kind and
    // fields, and each pair of parts has the same key and relation. A part
    // keys as follows: a closed or unshaped one by its own id, a bare variable
    // by a mark of its own, any other one by its representative. Equal keys then mean
    // equal parts up to such a renaming, and equal relations hand both parts
    // the same values in the same order. By induction a representative equals
    // the term under every tuple of capture values, so the closure, its
    // judgment, scope, parameters and value are those of the term. Supports
    // must be exact for this. A term whose support is not known exactly, or
    // has too many variables, keeps its own id.
    //
    // The parts of an application are its arguments and its head. The words
    // that describe a term lie in a pool, and the table finds them by hash.
    //
    // Only loaded terms take part. Their ids survive every rollback a
    // checker performs. A memo entry holds a term, its representative and its
    // exact support, or zero if that is not known. All three speak of loaded
    // nodes and none of a value, so they last as long as the loaded array.
    // Memo and table are lossy, so a replaced entry only gives a new
    // representative. The pool starts over with a new epoch of the table, so
    // no live entry names reused words.
    private struct ShapeMemo
    {
        internal uint Expr, Rep;
        internal ulong Support;
    }

    private struct ShapeEntry
    {
        internal uint Hash, Epoch, Rep;
        internal int Start;
    }

    private const int ShapeBits = 19;
    private const uint ShapeVar = uint.MaxValue;
    private const int ShapeDepth = 48;
    // A relation has to fit in one word together with a bound variable.
    private const uint ShapeCaptures = 31;
    // Shared subterms of a DAG can be revisited when their memo slots are
    // replaced. Each top-level request may visit at most this many children
    // by recursion. Past it a child keys by its own id, which stays sound.
    private const int ShapeVisits = 1024;
    private const int ShapeWords = 1 << 20;
    private int _shapeBudget;
    private ShapeMemo[] _shapeMemo = new ShapeMemo[1];
    private ShapeEntry[] _shapeTable = [];
    private ulong[] _shapeWords = [];
    private int _shapeWordCount;
    private bool _shapesUsed;
    private uint _shapeEpoch = 1;
    private Node[] _shapeLoaded = [];

    // Shape classes name nodes of the loaded array they were read from. Only
    // a rollback that cuts the loaded prefix or a new arena replaces that
    // array, and a rollback inside a check never reaches below the node
    // count. Every entry into checking, by declaration or by direct request,
    // calls this before reading a shape.
    private void SyncShapeLoaded()
    {
        _store.Shapes = this;
        if (ReferenceEquals(_a.LoadedNodes, _shapeLoaded)) return;
        _shapeLoaded = _a.LoadedNodes;
        ClearShapes();
        // Last, because it allocates: no shape of another array may outlive a failure.
        _store.WidenCheckedOpen(_shapeLoaded.Length);
    }

    // The checker calls this when its store starts over, which ends no shape,
    // and when it lets go of the loaded array, which ends all of them.
    private void NextShapeEpoch()
    {
        if (_shapeLoaded.Length == 0) ClearShapes();
    }

    private void ClearShapes()
    {
        // Every numbered term leaves words or a memo entry behind.
        if (!_shapesUsed) return;
        Array.Clear(_shapeMemo);
        _shapeWordCount = 0;
        if (++_shapeEpoch == 0)
        {
            Array.Clear(_shapeTable);
            _shapeEpoch = 1;
        }
        _shapesUsed = false;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private ref ShapeMemo ShapeMemoSlot(uint expr)
    {
        ShapeMemo[] memo = _shapeMemo;
        return ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(memo), (nint)(expr & (uint)(memo.Length - 1)));
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private ExprId ShapeOf(ExprId expr, in Node syntax)
    {
        if (!Shaped(syntax.Tag)) return expr;
        ref readonly ShapeMemo m = ref ShapeMemoSlot(expr.Value);
        return m.Expr == expr.Value ? new ExprId(m.Rep) : ShapeOfFirst(expr, in syntax);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static bool Shaped(ExprKind tag)
        => tag is ExprKind.App or ExprKind.Proj or ExprKind.Lam or ExprKind.ForallE;

    [MethodImpl(MethodImplOptions.NoInlining)]
    private ExprId ShapeOfFirst(ExprId expr, in Node syntax)
    {
        // Every node may represent itself. A short session would not repay
        // the tables.
        if (_compact || expr.Value >= (uint)_shapeLoaded.Length) return expr;
        if (_shapeMemo.Length == 1)
        {
            // The memo is the sign that all of them exist, so it comes last.
            _shapeStage = new ulong[(ShapeDepth + 1) * ShapeRow];
            _shapeWords = new ulong[1 << 12];
            _shapeTable = new ShapeEntry[1 << ShapeBits];
            _shapeMemo = new ShapeMemo[1 << ShapeBits];
        }
        _shapesUsed = true;
        _shapeBudget = ShapeVisits;
        Describe(expr.Value, in syntax, ref MemoryMarshal.GetArrayDataReference(_shapeStage));
        return new ExprId(ShapeMemoSlot(expr.Value).Rep);
    }

    // The words of the terms being described, one row for each level: the kind
    // and number of words, the words, and room for a whole last block.
    private const int ShapeSpan = 15;
    private const int ShapeRow = 20;
    private ulong[] _shapeStage = [];

    // Number a loaded term and leave the answer in its memo slot. The caller
    // has probed the memo. Children of a loaded node precede it, so they are
    // loaded too. A deeper term uses the next row.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private void Describe(uint expr, in Node syntax, ref ulong row)
    {
        if (syntax.Tag == ExprKind.App) DescribeApp(expr, in syntax, ref row);
        else DescribeOther(expr, in syntax, ref row);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private void DescribeApp(uint expr, in Node syntax, ref ulong row)
    {
        ulong support = ExactSupport(new ExprId(expr), in syntax);
        uint rep = expr;
        if ((uint)(BitOperations.PopCount(support) - 1) < ShapeCaptures)
        {
            // The first word holds the term until the row is complete. That
            // leaves a register to the loop.
            row = expr;
            ref readonly Node p = ref syntax;
            ref ulong word = ref row;
            uint hash = (uint)ExprKind.App;
            while (true)
            {
                ulong part = ShapePart(p.B, support, ref row);
                word = ref Unsafe.Add(ref word, 1);
                word = part;
                hash = (uint)BitOperations.Crc32C(hash, part);
                uint fn = p.A;
                p = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(_shapeLoaded), (nint)fn);
                if (p.LooseBVars == 0)
                {
                    part = fn;
                }
                else
                {
                    if (p.Tag == ExprKind.App && !Unsafe.AreSame(ref word, ref Unsafe.Add(ref row, ShapeSpan))) continue;
                    part = ShapePart(fn, support, ref row);
                }
                word = ref Unsafe.Add(ref word, 1);
                word = part;
                hash = (uint)BitOperations.Crc32C(hash, part);
                break;
            }
            expr = (uint)row;
            rep = InternShape(ref row, ref word, (uint)ExprKind.App, hash, expr);
        }
        // Recursion over children may have replaced the memo slot.
        ShapeMemoSlot(expr) = new ShapeMemo { Expr = expr, Rep = rep, Support = support };
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private void DescribeOther(uint expr, in Node syntax, ref ulong row)
    {
        ulong support = ExactSupport(new ExprId(expr), in syntax);
        uint rep = expr;
        bool projection = syntax.Tag == ExprKind.Proj;
        if ((uint)(BitOperations.PopCount(support) - 1) < ShapeCaptures
            && (projection || _shapeLoaded[syntax.B].LooseBVars <= 64))
        {
            ref ulong word = ref Unsafe.Add(ref row, 1);
            ulong part = ShapePart(projection ? syntax.C : syntax.A, support, ref row);
            word = part;
            uint hash = (uint)BitOperations.Crc32C((uint)syntax.Tag, part);
            if (projection)
            {
                part = syntax.A | ((ulong)syntax.B << 32);
            }
            else
            {
                part = ShapeBody(syntax.B, support, ref row);
                word = ref Unsafe.Add(ref word, 1);
                word = part;
                hash = (uint)BitOperations.Crc32C(hash, part);
                part = syntax.C | ((ulong)syntax.Binder << 32);
            }
            word = ref Unsafe.Add(ref word, 1);
            word = part;
            hash = (uint)BitOperations.Crc32C(hash, part);
            rep = InternShape(ref row, ref word, (uint)syntax.Tag, hash, expr);
        }
        ShapeMemoSlot(expr) = new ShapeMemo { Expr = expr, Rep = rep, Support = support };
    }

    // Whether the representative of a term is unknown or another term.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal bool MayBeCopy(ExprId expr)
    {
        ref readonly ShapeMemo m = ref ShapeMemoSlot(expr.Value);
        return m.Expr != expr.Value || m.Rep != expr.Value;
    }

    // The representative of a loaded function, and the frame that gives each
    // of its variables the value that the term reads in the same place. The
    // frame has the layout of every trimmed one, so a function made from the
    // representative itself is the same value. Any other term keeps its own.
    internal ExprId Representative(ValueStore store, ExprId expr, ref uint env)
    {
        ref readonly ShapeMemo m = ref ShapeMemoSlot(expr.Value);
        if (m.Expr != expr.Value)
        {
            if (expr.Value >= (uint)_shapeLoaded.Length || _compact) return expr;
            ShapeOfFirst(expr, in _shapeLoaded[expr.Value]);
            m = ref ShapeMemoSlot(expr.Value);
        }
        if (m.Expr != expr.Value || m.Rep == expr.Value || m.Support == 0) return expr;
        ref readonly Node node = ref _shapeLoaded[m.Rep];
        if (node.LooseBVars > 31) return expr;
        uint mask = (uint)ExactSupport(new ExprId(m.Rep), in node);
        Unsafe.SkipInit(out Spine32Val valueBuf);
        Span<uint> values = valueBuf;
        if (mask == 0 || !store.TryReadValues(env, m.Support, ref MemoryMarshal.GetReference(values))) return expr;
        int length = (int)node.LooseBVars;
        Unsafe.SkipInit(out Spine32Val frameBuf);
        Span<uint> frame = frameBuf;
        int next = 0;
        if (DenseSupport((uint)length, mask))
        {
            for (int i = 0; i < length; i++) frame[i] = (mask >> i & 1) != 0 ? values[next++] : ValueStore.DummyVal;
            env = store.EnvFrame(frame[..length]);
        }
        else
        {
            for (; mask != 0; mask &= mask - 1, next++)
            {
                frame[2 * next] = (uint)BitOperations.TrailingZeroCount(mask);
                frame[2 * next + 1] = values[next];
            }
            env = store.EnvFrameSparse(frame[..(2 * next)]);
        }
        return new ExprId(m.Rep);
    }

    // The key of a part in the low word and its relation in the high word. The
    // support is that of the whole term. A closed part has no relation. A bare
    // variable is the complement of its relation. That sets the whole high
    // word, which the relation of at most 31 variables never does.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private ulong ShapePart(uint part, ulong support, ref ulong row)
    {
        ref readonly Node c = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(_shapeLoaded), (nint)part);
        if (c.LooseBVars == 0) return part;
        if (c.Tag == ExprKind.BVar) return ~Ranks(1UL << (int)c.A, support);
        uint key = ShapeKey(part, in c, ref row, out ulong own);
        return (Ranks(own, support) << 32) | key;
    }

    // The support is that of the whole binder. Index zero of the body is
    // the bound variable and takes the lowest bit of the relation. The
    // caller has excluded a body whose support is unknown.
    private ulong ShapeBody(uint body, ulong support, ref ulong row)
    {
        ref readonly Node c = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(_shapeLoaded), (nint)body);
        if (c.LooseBVars == 0) return body;
        ulong own = 1UL << (int)c.A;
        uint key = c.Tag == ExprKind.BVar ? ShapeVar : ShapeKey(body, in c, ref row, out own);
        ulong relation = (Ranks(own >> 1, support) << 1) | (own & 1);
        return (relation << 32) | key;
    }

    // The key of an open part that is no bare variable, and its exact support.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private uint ShapeKey(uint part, in Node c, ref ulong row, out ulong support)
    {
        ref readonly ShapeMemo m = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(_shapeMemo),
            (nint)(part & ((1u << ShapeBits) - 1)));
        if (m.Expr != part)
        {
            if (!Shaped(c.Tag) || --_shapeBudget < 0
                || Unsafe.AreSame(ref row, ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(_shapeStage), ShapeDepth * ShapeRow)))
            {
                support = ExactSupport(new ExprId(part), in c);
                return part;
            }
            // This fills the slot last of all.
            Describe(part, in c, ref Unsafe.Add(ref row, ShapeRow));
        }
        support = m.Support;
        return m.Rep;
    }

    // The pool holds the rows without the rest of their last block. Whole
    // blocks are read and written, and the pool keeps room for them.
    //
    // The table is probed, and no entry gives way to another. If one did, its
    // members would keep their representative in the memo while the next copy
    // got a new one, and every term above them would be split in two as well.
    // A row has at least three words, so the pool starts over, and with it
    // the table and the memo, before two thirds of the slots are in use.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private uint InternShape(ref ulong row, ref ulong last, uint kind, uint hash, uint candidate)
    {
        // The first word holds the length, so a row that agrees over its own
        // length is equal.
        nint length = (Unsafe.ByteOffset(ref row, ref last) >>> 3) + 1;
        row = kind | ((ulong)length << 32);
        // This can begin a new epoch, so it comes before the search.
        int start = _shapeWordCount;
        if (_shapeWords.Length - start < ShapeRow) start = GrowShapeWords();
        ref ulong words = ref MemoryMarshal.GetArrayDataReference(_shapeWords);
        ref ShapeEntry table = ref MemoryMarshal.GetArrayDataReference(_shapeTable);
        uint epoch = _shapeEpoch;
        uint slot = hash & ((1u << ShapeBits) - 1);
        ref ShapeEntry e = ref Unsafe.Add(ref table, (nint)slot);
        while (e.Epoch == epoch)
        {
            if (e.Hash == hash && SameRow(ref Unsafe.Add(ref words, e.Start), ref row, length))
            {
                // Another member came first, so a check of this term may
                // find a judgment. The bit is a hint that only asks for a
                // lookup by the full key.
                _store.MarkCheckedOpen(new ExprId(candidate));
                return e.Rep;
            }
            slot = (slot + 1) & ((1u << ShapeBits) - 1);
            e = ref Unsafe.Add(ref table, (nint)slot);
        }
        ref ulong target = ref Unsafe.Add(ref words, start);
        for (nint i = 0; i < length; i += 4)
            Vector256.LoadUnsafe(ref row, (nuint)i).StoreUnsafe(ref target, (nuint)i);
        _shapeWordCount = start + (int)length;
        e = new ShapeEntry { Hash = hash, Epoch = epoch, Rep = candidate, Start = start };
        return candidate;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static bool SameRow(ref ulong known, ref ulong row, nint length)
    {
        nint i = 0;
        while (true)
        {
            uint differ = Vector256.ExtractMostSignificantBits(
                Vector256.Equals(Vector256.LoadUnsafe(ref known, (nuint)i), Vector256.LoadUnsafe(ref row, (nuint)i))) ^ 15;
            if (differ != 0) return i + BitOperations.TrailingZeroCount(differ) >= length;
            if ((i += 4) >= length) return true;
        }
    }

    // Twice the room, or a new epoch at the limit. Returns the first free word.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private int GrowShapeWords()
    {
        if (_shapeWords.Length < ShapeWords)
            _shapeWords = ValueStore.GrownPrefix(_shapeWords, _shapeWords.Length * 2, _shapeWordCount);
        else
        {
            ClearShapes();
            // The description in progress goes on to fill the new epoch.
            _shapesUsed = true;
        }
        return _shapeWordCount;
    }

    // One bit per loose variable, or zero if an index passes 63.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private ulong ExactSupport(ExprId expr, in Node syntax)
        => (syntax.Flags & ExprTraits.InlineSupportOverflow) == 0
            ? (uint)syntax.Flags >> 4
            : FewSupport(expr, in syntax);

    // The flags of an overflowing term still name one or two variables.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private ulong FewSupport(ExprId expr, in Node syntax)
    {
        uint code = ((uint)syntax.Flags >> 5) & 31u;
        if (code == ExprArena.OverflowCaptureMany) return ExactSupportOverflow(expr, in syntax);
        ulong last = 1UL << (int)(syntax.LooseBVars - 1);
        return code == ExprArena.OverflowCaptureSingle ? last : last | (1UL << (int)code);
    }

    // A set wide marker is conservative, so those terms use their wide support.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private ulong ExactSupportOverflow(ExprId expr, in Node syntax)
    {
        uint support = _a.SupportAt(expr.Value, syntax.Flags);
        if ((support & ExprArena.SupportWideBit) == 0) return support;
        return syntax.LooseBVars <= 64 ? GetWide1Support(expr) : 0;
    }

    // Name each variable of the subset by its rank in the whole support.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static ulong Ranks(ulong subset, ulong support)
        => System.Runtime.Intrinsics.X86.Bmi2.X64.IsSupported
            ? System.Runtime.Intrinsics.X86.Bmi2.X64.ParallelBitExtract(subset, support)
            : RanksPortable(subset, support);

    internal static uint RanksPortable(ulong subset, ulong support)
    {
        uint ranks = 0;
        for (int i = 0; support != 0; i++, support &= support - 1)
            if ((subset & support & (0 - support)) != 0) ranks |= 1u << i;
        return ranks;
    }

    // Most failed comparisons differ in the innermost binding. When the
    // term reads variable 0 and both environments end in a push, unequal
    // values there already decide what SameBindings would return.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private bool TopBindingsDiffer(in Node syntax, uint env, uint other)
    {
        if ((syntax.Flags & ExprTraits.InlineSupportOverflow) != 0 || (((uint)syntax.Flags >> 4) & 1u) == 0)
            return false;
        ref EnvNode envBase = ref MemoryMarshal.GetArrayDataReference(_store.Envs);
        ref readonly EnvNode a = ref Unsafe.Add(ref envBase, (nint)env);
        ref readonly EnvNode b = ref Unsafe.Add(ref envBase, (nint)other);
        return ((a.Meta | b.Meta) & EnvNode.FrameBit) == 0 && a.B != b.B;
    }

    private bool SameBindings(ExprId expr, in Node syntax, uint env, uint other)
    {
        // The short walk usually stops on the first binding. Reserve
        // the agreement table for terms with more distant captures.
        if ((syntax.Flags & ExprTraits.InlineSupportOverflow) == 0)
            return _store.EnvsAgreeOnSupport(env, other, (uint)syntax.Flags >> 4);
        return SameBindingsOverflow(expr, in syntax, env, other);
    }

    // Most terms keep their support inline and need only the call above.
    // Keep the overflow cases out of line so that call needs no saved registers.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private bool SameBindingsOverflow(ExprId expr, in Node syntax, uint env, uint other)
    {
        uint support = _a.SupportAt(expr.Value, syntax.Flags);
        if ((support & ExprArena.SupportWideBit) == 0)
            return _store.AgreeOnCaptures(env, other, support);

        if (syntax.LooseBVars <= 64)
            return _store.AgreeOnCaptures(env, other, GetWide1Support(expr));
        ulong[] words = GetWideSupport(expr);
        return words.Length == 1
            ? _store.AgreeOnCaptures(env, other, words[0])
            : _store.EnvsAgreeOnWideSupport(env, other, words);
    }
#else
    {
        int id;
#if !DIESIS_V3
        id = _store.FindClosure(expr, env, sub, out uint bucket);
        if (id != 0) return id;
#endif
        id = _store.RecentClosure(expr, sub);
        if (id != 0)
        {
            ref readonly ValueStore.Closure other = ref _store.Graph[id];
            if (other.Expr == expr.Value && other.Sub == sub && EnvsAgreeOnExprSupport(expr, env, other.Env))
                return id;
        }
#if DIESIS_V3
        // Identical captures can satisfy the request before probing the
        // full table. Keep every exact entry for shared subexpressions.
        id = _store.FindClosure(expr, env, sub, out uint bucket);
        if (id != 0) return id;
#endif
        return create ? _store.AddClosure(expr, env, sub, bucket) : 0;
    }
#endif
}
#endif
