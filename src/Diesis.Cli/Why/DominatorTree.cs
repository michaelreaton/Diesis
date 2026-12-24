// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;

namespace Diesis.Cli.Why;

/// <summary>
/// The dominator tree of a directed graph from node 0: node X dominates node T when every path
/// from node 0 to T passes X, so that T cannot be reached once X is taken out.
/// </summary>
/// <remarks>
/// The algorithm of Lengauer and Tarjan (1979) with path compression, in time proportional to
/// m log n for any graph, cycles included. Every walk has its own stack, so the depth of the graph
/// costs memory only.
/// </remarks>
internal sealed class DominatorTree
{
    private readonly int[] _enter;
    private readonly int[] _size;

    /// <summary>
    /// The edges in compressed form: those from node <c>n</c> are <c>next[start[n]..start[n + 1]]</c>,
    /// and those into it <c>before[into[n]..into[n + 1]]</c>.
    /// </summary>
    public DominatorTree(ReadOnlySpan<int> start, ReadOnlySpan<int> next, ReadOnlySpan<int> into, ReadOnlySpan<int> before)
    {
        int n = start.Length - 1;
        Parent = new int[n];
        Array.Fill(Parent, -1);

        // Depth first from node 0. From here on a node goes by its place in this order.
        var number = new int[n];
        Array.Fill(number, -1);
        var order = new int[n];
        var parent = new int[n];
        var position = start[..n].ToArray();
        int count = 1, top = 0;
        number[0] = 0;
        while (top >= 0)
        {
            int v = order[top];
            if (position[v] == start[v + 1])
            {
                top = parent[top];
                if (v == 0) break;
                continue;
            }
            int w = next[position[v]++];
            if (number[w] >= 0) continue;
            number[w] = count;
            order[count] = w;
            parent[count] = top;
            top = count++;
        }
        Order = order.AsSpan(0, count).ToArray();

        var semi = new int[count];
        var label = new int[count];
        var ancestor = new int[count];
        var dominator = new int[count];
        var bucket = new int[count];
        var following = new int[count];
        var path = new int[count];
        for (int i = 0; i < count; i++) semi[i] = label[i] = i;
        Array.Fill(ancestor, -1);
        Array.Fill(bucket, -1);

        // The node with the least semidominator on the way up from v in the forest built so far.
        int Least(int v)
        {
            if (ancestor[v] < 0) return v;
            int length = 0;
            for (int u = v; ancestor[ancestor[u]] >= 0; u = ancestor[u]) path[length++] = u;
            while (length > 0)
            {
                int u = path[--length], above = ancestor[u];
                if (semi[label[above]] < semi[label[u]]) label[u] = label[above];
                ancestor[u] = ancestor[above];
            }
            return label[v];
        }

        for (int i = count - 1; i > 0; i--)
        {
            int node = order[i];
            for (int e = into[node]; e < into[node + 1]; e++)
            {
                int from = number[before[e]];
                if (from >= 0) semi[i] = Math.Min(semi[i], semi[Least(from)]);
            }
            following[i] = bucket[semi[i]];
            bucket[semi[i]] = i;
            int p = parent[i];
            ancestor[i] = p;
            for (int v = bucket[p]; v >= 0; v = following[v])
            {
                int u = Least(v);
                dominator[v] = semi[u] < semi[v] ? u : p;
            }
            bucket[p] = -1;
        }
        for (int i = 1; i < count; i++)
        {
            if (dominator[i] != semi[i]) dominator[i] = dominator[dominator[i]];
            Parent[order[i]] = order[dominator[i]];
        }

        // A dominator comes before what it dominates in the order.
        _size = new int[n];
        _enter = new int[n];
        for (int i = count - 1; i >= 0; i--)
        {
            _size[order[i]]++;
            if (i > 0) _size[Parent[order[i]]] += _size[order[i]];
        }
        var free = new int[n];
        free[0] = 1;
        for (int i = 1; i < count; i++)
        {
            int node = order[i];
            _enter[node] = free[Parent[node]];
            free[Parent[node]] += _size[node];
            free[node] = _enter[node] + 1;
        }
    }

    /// <summary>The nearest dominator of each node other than itself; -1 for node 0 and for a node out of reach.</summary>
    public int[] Parent { get; }

    /// <summary>The nodes in reach of node 0, each after its dominators.</summary>
    public int[] Order { get; }

    /// <summary>Whether every path from node 0 to <paramref name="node"/> passes <paramref name="above"/>. Both must be in reach.</summary>
    public bool Dominates(int above, int node)
        => _enter[node] >= _enter[above] && _enter[node] < _enter[above] + _size[above];

    /// <summary>Adds up a weight over everything each node dominates, itself included.</summary>
    public int[] Sum(ReadOnlySpan<int> weights)
    {
        int[] sum = weights.ToArray();
        for (int i = Order.Length - 1; i > 0; i--) sum[Parent[Order[i]]] += sum[Order[i]];
        return sum;
    }
}
