#if DIESIS_GRAPH
using System;
using System.Runtime.CompilerServices;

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

    internal Closure[] Graph = new Closure[2048];
    private int[] _graphIndex = new int[4096];
    private readonly int[] _recentClosure = new int[16384];
    private int _graphCount;

    // Node numbers survive recursive descent even if a child grows both arrays.
    // Index zero is reserved. A slot referring to a different environment is
    // only a suggestion until the caller has compared all free variables.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal int FindClosure(ExprId expr, uint env, uint sub, out uint bucket)
    {
        uint mask = (uint)_graphIndex.Length - 1;
        bucket = OpenExact(expr.Value, env, sub) & mask;
#if DIESIS_V4
        // The stable node is also its exact index entry. A miss leaves the
        // bucket ready for insertion without searching for an empty slot.
        for (int id = _graphIndex[bucket]; id != 0; id = Graph[id].Previous)
        {
            ref readonly Closure n = ref Graph[id];
            if (n.Expr == expr.Value && n.Env == env && n.Sub == sub) return id;
        }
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
    internal int RecentClosure(ExprId expr, uint sub)
        => _recentClosure[OpenGroup(expr.Value, sub) & (uint)(_recentClosure.Length - 1)];

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal int AddClosure(ExprId expr, uint env, uint sub, uint bucket)
    {
        if (_graphCount + 1 == Graph.Length) bucket = GrowGraph(expr, env, sub);
        int id = ++_graphCount;
#if DIESIS_V4
        Graph[id] = new Closure { Expr = expr.Value, Env = env, Sub = sub, Previous = _graphIndex[bucket] };
#else
        Graph[id] = new Closure { Expr = expr.Value, Env = env, Sub = sub };
#endif
        _graphIndex[bucket] = id;
        _recentClosure[OpenGroup(expr.Value, sub) & (uint)(_recentClosure.Length - 1)] = id;
        return id;
    }

    private uint GrowGraph(ExprId expr, uint env, uint sub)
    {
        if (Graph.Length >= MaxTableSlots / 2) throw StoreFull("closure graph", Graph.Length);
        Array.Resize(ref Graph, Graph.Length * 2);
        var next = new int[_graphIndex.Length * 2];
        uint mask = (uint)next.Length - 1;
        for (int i = 1; i <= _graphCount; i++)
        {
            ref readonly Closure n = ref Graph[i];
            uint j = OpenExact(n.Expr, n.Env, n.Sub) & mask;
#if DIESIS_V4
            Graph[i].Previous = next[j];
#else
            while (next[j] != 0) j = (j + 1) & mask;
#endif
            next[j] = i;
        }
        _graphIndex = next;
        uint bucket = OpenExact(expr.Value, env, sub) & mask;
#if !DIESIS_V4
        while (next[bucket] != 0) bucket = (bucket + 1) & mask;
#endif
        return bucket;
    }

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

    // Every pushed binding has one identity for this session. Frames are
    // already interned by content. An id can only be reused after a reset.
    private uint[] _pushIndex = new uint[2048];
    private int _pushCount;

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private uint InternBinding(uint parent, uint value)
    {
        uint mask = (uint)_pushIndex.Length - 1;
        uint bucket = Hash2(parent, value) & mask;
        while (true)
        {
            uint id = _pushIndex[bucket];
            if (id == 0) break;
            ref readonly EnvNode n = ref Envs[id];
            if (n.A == parent && n.B == value) return id;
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

    private void ResetGraph()
    {
        if (_pushCount != 0)
        {
            _pushCount = 0;
            Array.Clear(_pushIndex);
        }
        if (_graphCount == 0) return;
        _graphCount = 0;
        Array.Clear(_graphIndex);
        Array.Clear(_recentClosure);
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
        int id = _store.RecentClosure(expr, sub);
        if (id != 0)
        {
            ref readonly ValueStore.Closure entry = ref _store.Graph[id];
            if (entry.Expr == expr.Value && entry.Sub == sub &&
                (entry.Env == env || SameBindings(expr, in syntax, env, entry.Env))) return id;
        }
        return ResolveNode(expr, env, sub, create);
    }

    private bool SameBindings(ExprId expr, in Node syntax, uint env, uint other)
    {
        if ((syntax.Flags & ExprTraits.InlineSupportOverflow) != 0)
            return EnvsAgreeOnExprSupport(expr, env, other);
        return _store.EnvsAgreeOnSupport(env, other, (uint)syntax.Flags >> 4);
    }

    private int ResolveNode(ExprId expr, uint env, uint sub, bool create)
    {
        int id = _store.FindClosure(expr, env, sub, out uint bucket);
        if (id != 0) return id;
        return create ? _store.AddClosure(expr, env, sub, bucket) : 0;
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
