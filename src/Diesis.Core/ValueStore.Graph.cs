#if DIESIS_GRAPH
using System;
#if DIESIS_V5
using System.Numerics;
#endif
using System.Runtime.CompilerServices;
using System.Runtime.InteropServices;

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
            uint j = ClosureHash(n.Expr, n.Env, n.Sub) & mask;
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
        uint bucket = ClosureHash(expr.Value, env, sub) & mask;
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
        Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(_checkedOpenBits), (nint)((n.Expr >> 6) & (uint)InferCheckOpenSupMask)) |= 1UL << (int)n.Expr;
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
                index[ClosureHash(n.Expr, n.Env, n.Sub) & mask] = 0;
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
    // that held them. Two loaded applications or projections whose bound
    // variables differ only by a shift denote the same term once the outermost
    // capture and the other capture receive the same values. ShapeOf maps
    // each such node to one representative loaded node of its class.
    //
    // Label each variable of a node H if it is the outermost loose index,
    // otherwise L. With at most two captures every L variable is the same
    // index. Two nodes get one representative only if they have the same
    // kind and fields, and each pair of children has the same key and the
    // same relation to its parent's outermost index. A child key k for c
    // means c equals node k up to that labeling: a closed or unshaped child
    // keys by its own id, a bare variable by ShapeVar, and an application
    // or projection by its representative. A child whose outermost index
    // is below its parent's contains only the parent's L variable, so the
    // relation bit relabels it consistently. By induction a representative
    // equals the node under every pair of capture values, so the closure,
    // its judgment, scope, parameters and value are those of the node.
    //
    // Only loaded nodes take part. Their ids survive every rollback a
    // checker performs. Both tables are lossy caches stamped with the
    // session, so a replaced entry only gives a new representative.
    private struct ShapeMemo
    {
        internal uint Expr, Rep, Epoch;
    }

    private struct ShapeEntry
    {
        internal uint Meta, X, Y, Z, Rep, Epoch;
    }

    private const int ShapeBits = 19;
    private const uint ShapeVar = uint.MaxValue;
    private const int ShapeDepth = 48;
    // Shared subterms of a DAG can be revisited when their memo slots are
    // replaced. Each top-level request may visit at most this many children
    // by recursion. Past it a child keys by its own id, which stays sound.
    private const int ShapeVisits = 128;
    private int _shapeBudget;
    private ShapeMemo[] _shapeMemo = [];
    private ShapeEntry[] _shapeTable = [];
    private uint _shapeEpoch = 1;
    private Node[] _shapeLoaded = [];

    // Shape classes name nodes of the loaded array they were read from. Only
    // a rollback that cuts the loaded prefix or a new arena replaces that
    // array, and a rollback inside a check never reaches below the node
    // count. Every entry into checking, by declaration or by direct request,
    // calls this before reading a shape.
    private void SyncShapeLoaded()
    {
        if (ReferenceEquals(_a.LoadedNodes, _shapeLoaded)) return;
        _shapeLoaded = _a.LoadedNodes;
        NextShapeEpoch();
    }

    private void NextShapeEpoch()
    {
        if (++_shapeEpoch == 0)
        {
            Array.Clear(_shapeMemo);
            Array.Clear(_shapeTable);
            _shapeEpoch = 1;
        }
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private ExprId ShapeOf(ExprId expr, in Node syntax)
    {
        if (syntax.Tag is not (ExprKind.App or ExprKind.Proj)) return expr;
        ShapeMemo[] memo = _shapeMemo;
        if (memo.Length != 0)
        {
            ref readonly ShapeMemo m = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(memo),
                (nint)(ShapeMemoHash(expr.Value) & (uint)(memo.Length - 1)));
            if (m.Expr == expr.Value && m.Epoch == _shapeEpoch) return new ExprId(m.Rep);
        }
        _shapeBudget = ShapeVisits;
        return ShapeOfSlow(expr, in syntax, 0);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static uint ShapeMemoHash(uint expr) => expr;

    [MethodImpl(MethodImplOptions.NoInlining)]
    private ExprId ShapeOfSlow(ExprId expr, in Node syntax, int depth)
    {
        Node[] loaded = _shapeLoaded;
        // Every node may represent itself. A short session would not repay
        // the two tables.
        if (_compact || expr.Value >= (uint)loaded.Length) return expr;
        if (_shapeMemo.Length == 0)
        {
            _shapeMemo = new ShapeMemo[1 << ShapeBits];
            _shapeTable = new ShapeEntry[1 << ShapeBits];
        }
        uint slot = ShapeMemoHash(expr.Value) & ((1u << ShapeBits) - 1);
        // Both callers already probed the memo. If it was unallocated,
        // it has just been initialized with empty slots.
        uint rep;
        if (syntax.Tag == ExprKind.App)
        {
            rep = ShapeSpine(expr, in syntax, depth, loaded);
        }
        else
        {
            uint z = ShapeChild(new ExprId(syntax.C), syntax.LooseBVars, depth, out uint cl, loaded);
            rep = InternShape(2u | (cl << 2), syntax.A, syntax.B, z, expr.Value);
        }
        // Recursion over children may have replaced the memo slot.
        Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(_shapeMemo), (nint)slot) =
            new ShapeMemo { Expr = expr.Value, Rep = rep, Epoch = _shapeEpoch };
        return new ExprId(rep);
    }

    private const int ShapePrefix = 16;

    [InlineArray(ShapePrefix)]
    private struct ShapePrefixBuffer
    {
        private uint _first;
    }

    // An application's key is that of its function child and argument. Walk
    // the open prefixes of the spine instead of recursing into each of them.
    // An open prefix is a subexpression with the same shape rule as a
    // standalone application. Stop at a known prefix and remember new ones.
    private uint ShapeSpine(ExprId expr, in Node syntax, int depth, Node[] loaded)
    {
        // The loaded prefix, both shape tables and the epoch stay the same
        // through the walk and its recursion. Name them once. Both tables
        // have 1 << ShapeBits entries, which the masks below rely on.
        ref Node nodes = ref MemoryMarshal.GetArrayDataReference(loaded);
        ref ShapeMemo memo = ref MemoryMarshal.GetArrayDataReference(_shapeMemo);
        uint epoch = _shapeEpoch;
        Unsafe.SkipInit(out ShapePrefixBuffer buffer);
        ref uint spine = ref Unsafe.As<ShapePrefixBuffer, uint>(ref buffer);
        int n = 0;
        uint cur = expr.Value;
        while (true)
        {
            Unsafe.Add(ref spine, n++) = cur;
            uint fn = Unsafe.Add(ref nodes, (nint)cur).A;
            ref readonly Node fnNode = ref Unsafe.Add(ref nodes, (nint)fn);
            if (fnNode.Tag != ExprKind.App || fnNode.LooseBVars == 0 || n == ShapePrefix) break;
            ref readonly ShapeMemo m = ref Unsafe.Add(ref memo, (nint)(ShapeMemoHash(fn) & ((1u << ShapeBits) - 1)));
            if (m.Expr == fn && m.Epoch == epoch) break;
            cur = fn;
        }

        int i = n - 1;
        cur = Unsafe.Add(ref spine, i);
        ref readonly Node p = ref Unsafe.Add(ref nodes, (nint)cur);
        uint key = ShapeChild(new ExprId(p.A), p.LooseBVars, depth, out uint rel, loaded);
        while (true)
        {
            uint loose = p.LooseBVars;
            uint arg = ShapeChild(new ExprId(p.B), loose, depth, out uint argRel, loaded);
            key = InternAppShape(1u | (rel << 2) | (argRel << 4), key, arg, cur, epoch);
            if (i == 0) return key;
            Unsafe.Add(ref memo, (nint)(ShapeMemoHash(cur) & ((1u << ShapeBits) - 1))) =
                new ShapeMemo { Expr = cur, Rep = key, Epoch = epoch };
            cur = Unsafe.Add(ref spine, --i);
            p = ref Unsafe.Add(ref nodes, (nint)cur);
            rel = loose == p.LooseBVars ? 1u : 2u;
        }
    }

    // An application has no third word. Its kind, in the low bits of meta,
    // already tells its entries apart from projections, so their zero third
    // word needs no comparison. The hash still covers it.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private uint InternAppShape(uint meta, uint x, uint y, uint candidate, uint epoch)
    {
        uint h = BitOperations.Crc32C(BitOperations.Crc32C(BitOperations.Crc32C(unchecked(meta * 0x9E3779B1u), x), y), 0u);
        ref ShapeEntry e = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(_shapeTable),
            (nint)(h & ((1u << ShapeBits) - 1)));
        if (e.Epoch == epoch && e.Meta == meta && e.X == x && e.Y == y)
            return e.Rep;
        e = new ShapeEntry { Meta = meta, X = x, Y = y, Rep = candidate, Epoch = epoch };
        return candidate;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private uint InternShape(uint meta, uint x, uint y, uint z, uint candidate)
    {
        uint h = BitOperations.Crc32C(BitOperations.Crc32C(BitOperations.Crc32C(unchecked(meta * 0x9E3779B1u), x), y), z);
        ref ShapeEntry e = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(_shapeTable),
            (nint)(h & ((1u << ShapeBits) - 1)));
        if (e.Epoch == _shapeEpoch && e.Meta == meta && e.X == x && e.Y == y && e.Z == z)
            return e.Rep;
        e = new ShapeEntry { Meta = meta, X = x, Y = y, Z = z, Rep = candidate, Epoch = _shapeEpoch };
        return candidate;
    }

    // Relation: 0 closed, 1 shares the parent's outermost index, 2 lies below it.
    // Children of a loaded node precede it, so they are loaded too.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private uint ShapeChild(ExprId child, uint parentLoose, int depth, out uint relation, Node[] loaded)
    {
        ref readonly Node c = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(loaded), (nint)child.Value);
        if (c.LooseBVars == 0)
        {
            relation = 0;
            return child.Value;
        }
        relation = c.LooseBVars == parentLoose ? 1u : 2u;
        if (c.Tag == ExprKind.BVar) return ShapeVar;
        if (c.Tag is not (ExprKind.App or ExprKind.Proj) || depth >= ShapeDepth || --_shapeBudget < 0)
            return child.Value;
        ref readonly ShapeMemo m = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(_shapeMemo),
            (nint)(ShapeMemoHash(child.Value) & ((1u << ShapeBits) - 1)));
        if (m.Expr == child.Value && m.Epoch == _shapeEpoch) return m.Rep;
        return ShapeOfSlow(child, in c, depth + 1).Value;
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
