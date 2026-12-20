#if DIESIS_GRAPH
using System;
#if DIESIS_V5
using System.Numerics;
#endif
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

#if DIESIS_V5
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
#if DIESIS_V5
    internal ref int RecentClosure(ExprId expr, uint sub)
        => ref _recentClosure[OpenGroup(expr.Value, sub) & (uint)(_recentClosure.Length - 1)];
#else
    internal int RecentClosure(ExprId expr, uint sub)
        => _recentClosure[OpenGroup(expr.Value, sub) & (uint)(_recentClosure.Length - 1)];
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
#if DIESIS_V4
        Graph[id] = new Closure { Expr = expr.Value, Env = env, Sub = sub, Previous = _graphIndex[bucket] };
#else
        Graph[id] = new Closure { Expr = expr.Value, Env = env, Sub = sub };
#endif
        _graphIndex[bucket] = id;
#if DIESIS_V5
        recent = id;
#else
        _recentClosure[OpenGroup(expr.Value, sub) & (uint)(_recentClosure.Length - 1)] = id;
#endif
        return id;
    }

    private uint GrowGraph(ExprId expr, uint env, uint sub)
    {
        if (Graph.Length >= MaxTableSlots / 2) throw StoreFull("closure graph", Graph.Length);
#if DIESIS_V5
        Graph = GrownPrefix(Graph, Graph.Length * 2, _graphCount + 1);
#else
        Array.Resize(ref Graph, Graph.Length * 2);
#endif
        var next = new int[_graphIndex.Length * 2];
        uint mask = (uint)next.Length - 1;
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
#endif
    internal void CheckClosure(int id, uint type, int order, uint parameters)
    {
        ref Closure n = ref Graph[id];
        _checkedOpenBits[(n.Expr >> 6) & (uint)InferCheckOpenSupMask] |= 1UL << (int)n.Expr;
        if (n.CheckedType == 0) _inferCheckOpenExactCount++;
        n.CheckedType = type;
        n.MaxOrder = order;
        n.Parameters = parameters;
    }

#if DIESIS_V5
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
#endif
    internal void ForceClosure(int id, uint value)
    {
        ref Closure node = ref Graph[id];
        if (node.ValuePlusOne == 0) _evalOpenExactCount++;
        node.ValuePlusOne = value + 1;
    }

    // Every pushed binding has one identity for this session. Frames are
    // already interned by content. An id can only be reused after a reset.
    // V5 keeps the first child on its parent and indexes only siblings.
    private uint[] _pushIndex = new uint[2048];
    private int _pushCount;

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private uint InternBinding(uint parent, uint value)
    {
#if DIESIS_V5
        // The first binding below each parent lives outside the overflow
        // index. It never moves until the session ends.
        uint first = Envs[parent].FirstChild;
        if (first == 0)
        {
            uint id = AllocEnv();
            Envs[id] = new EnvNode
            {
                Meta = Envs[parent].IsOpen || Nodes[value].IsOpen ? EnvNode.OpenBit : 0u,
                A = parent, B = value,
            };
            Envs[parent].FirstChild = id;
            return id;
        }
        if (Envs[first].B == value) return first;
        return InternOverflow(parent, value);
    }

    private uint InternOverflow(uint parent, uint value)
    {
#endif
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

#if DIESIS_V5
    // Different expressions can ask about the same pair of immutable
    // environments. A set bit means the two bindings at that position
    // have already agreed by value id. No conversion results enter here.
    private struct CaptureAgreement
    {
        internal uint Epoch, Env, Other;
        internal ulong Equal;
    }

    private readonly CaptureAgreement[] _agreements = new CaptureAgreement[256];

    // The caller expands the conservative wide marker before passing a
    // single exact word. Bit 31 here denotes an actual variable.
    internal bool AgreeOnCaptures(uint env, uint other, ulong support)
    {
        ref CaptureAgreement row = ref _agreements[(env * 31 + other) & (uint)(_agreements.Length - 1)];
        ulong known = row.Epoch == _epoch && row.Env == env && row.Other == other ? row.Equal : 0;
        ulong missing = support & ~known;
        if (missing == 0) return true;
        bool equal = missing < ExprArena.SupportWideBit
            ? EnvsAgreeOnSupport(env, other, (uint)missing)
            : EnvsAgreeOnWideSupport(env, other, new ReadOnlySpan<ulong>(in missing));
        if (!equal) return false;
        row = new CaptureAgreement { Epoch = _epoch, Env = env, Other = other, Equal = known | support };
        return true;
    }
#endif

    private void ResetGraph()
    {
        if (_pushCount != 0)
        {
            _pushCount = 0;
            Array.Clear(_pushIndex);
        }
#if DIESIS_V5
        // First children bypass the index. Their cached reads must expire
        // even when no parent acquired a second child.
        if (EnvCount > 1) Array.Clear(_bindingReads);
#endif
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
        // Check the complete support. A large index shifted down under
        // binders can leave conservative bits even when LooseBVars is small.
        uint mask = (uint)syntax.Flags >> 4;
        if ((syntax.Flags & ExprTraits.InlineSupportOverflow) == 0 && sub == ValueStore.EmptySub
            && BitOperations.PopCount(mask) is 1 or 2)
        {
            uint first = (uint)BitOperations.TrailingZeroCount(mask);
            uint last = syntax.LooseBVars - 1;
            if (_store.TryEnvLookup(env, first, out uint a))
            {
                uint b = a;
                if (first == last || _store.TryEnvLookup(env, last, out b))
                {
                    // The tagged key never uses a recent environment slot.
                    int ignored = 0;
                    return ResolveNode(expr, a | ValueStore.CaptureTag, b, create, ref ignored);
                }
            }
        }

        // This fixed table survives graph growth. Keep the probed slot
        // through an exact miss so admission need not look it up again.
        ref int recent = ref _store.RecentClosure(expr, sub);
        int id = recent;
        if (id != 0)
        {
            ref readonly ValueStore.Closure entry = ref _store.Graph[id];
            if (entry.Expr == expr.Value && entry.Sub == sub &&
                (entry.Env == env || SameBindings(expr, in syntax, env, entry.Env))) return id;
        }
        return ResolveNode(expr, env, sub, create, ref recent);
    }

    private bool SameBindings(ExprId expr, in Node syntax, uint env, uint other)
    {
        // The short walk usually stops on the first binding. Reserve
        // the agreement table for terms with more distant captures.
        if ((syntax.Flags & ExprTraits.InlineSupportOverflow) == 0)
            return _store.EnvsAgreeOnSupport(env, other, (uint)syntax.Flags >> 4);
        uint support = _a.SupportAt(expr.Value, syntax.Flags);
        if ((support & ExprArena.SupportWideBit) == 0)
            return _store.AgreeOnCaptures(env, other, support);

        ulong[] words = GetWideSupport(expr);
        return words.Length == 1
            ? _store.AgreeOnCaptures(env, other, words[0])
            : _store.EnvsAgreeOnWideSupport(env, other, words);
    }

    // Both requests in DemandNode end here. A call would save the caller's
    // registers around one exact probe on every miss of the recent slot.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private int ResolveNode(ExprId expr, uint env, uint sub, bool create, ref int recent)
    {
        int id = _store.FindClosure(expr, env, sub, out uint bucket);
        if (id != 0) return id;
        return create ? _store.AddClosure(expr, env, sub, bucket, ref recent) : 0;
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
