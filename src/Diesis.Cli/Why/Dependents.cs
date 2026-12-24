// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;

namespace Diesis.Cli.Why;

/// <summary>What is counted about one declaration that rests on the subject.</summary>
/// <param name="Frees">Theorems that would stop resting on the subject if the thing the entry names were gone.</param>
/// <param name="Above">Theorems that rest on the subject through this declaration, by any path; itself included if it is one.</param>
internal readonly record struct Worth(int Node, int Frees, int Above);

/// <summary>
/// The answers of <c>--why</c>, over the graph of what rests on the subject.
/// </summary>
/// <remarks>
/// Turned round, each edge leads from a constant to one that names it. A theorem rests on the subject
/// if it can be reached from it that way, and only through X if X is on every path, that is if X
/// dominates it. So the theorems that would stop resting on the subject if X did are those in X's
/// part of the dominator tree. <c>docs/design.md</c>, section 13, gives the argument.
/// </remarks>
internal sealed class Dependents
{
    private readonly DependentGraph _graph;
    private readonly DominatorTree _tree;
    private readonly int[] _theoremsUnder;
    private readonly List<int> _entries = [];
    private readonly bool[] _isEntry;
    private readonly bool[] _otherWays;

    public Dependents(DependentGraph graph)
    {
        _graph = graph;
        _tree = new DominatorTree(graph.UserStart, graph.UserNodes, graph.NamedStart, graph.NamedNodes);
        var theorem = new int[graph.Count];
        for (int i = 1; i < theorem.Length; i++) theorem[i] = graph[i].Kind == ConstantKind.Theorem ? 1 : 0;
        _theoremsUnder = _tree.Sum(theorem);

        _isEntry = new bool[graph.Count];
        _otherWays = new bool[graph.Count];
        for (int i = 1; i < graph.Count; i++)
        {
            foreach (int to in graph.Named(i))
            {
                if (to == 0) _isEntry[i] = true;
                else if (!_tree.Dominates(i, to)) _otherWays[i] = true;
            }
            if (!_isEntry[i]) continue;
            _entries.Add(i);
            if (!_otherWays[i]) FreedByOneUse += _theoremsUnder[i];
        }
    }

    /// <summary>The theorems that rest on the subject.</summary>
    public int Theorems => _theoremsUnder[0];

    /// <summary>The declarations that name the subject themselves, in file order.</summary>
    public IReadOnlyList<int> Entries => _entries;

    /// <summary>
    /// How many theorems the removal of some one use frees. No theorem is freed by two different
    /// ones, so the numbers of the entries add up to this.
    /// </summary>
    public int FreedByOneUse { get; }

    public bool IsEntry(int node) => _isEntry[node];

    /// <summary>
    /// Whether a declaration that names the subject would still rest on it without that use,
    /// through something else it names.
    /// </summary>
    public bool RestsOtherwise(int entry) => _otherWays[entry];

    /// <summary>The nodes a declaration names that rest on the subject without it.</summary>
    public List<int> OtherWays(int node)
    {
        var ways = new List<int>();
        foreach (int to in _graph.Named(node))
            if (to != 0 && !_tree.Dominates(node, to)) ways.Add(to);
        return ways;
    }

    /// <summary>Whether the type of a declaration rests on the subject, so that another value or proof would not free it.</summary>
    public bool InType(int node)
    {
        foreach (NamedIn where in _graph.NamedWhere(node))
            if ((where & NamedIn.Type) != 0) return true;
        return false;
    }

    /// <summary>The nearest declaration that every path from the subject to a node passes; 0 when there is none.</summary>
    public int NearestOnEveryPath(int node) => _tree.Parent[node];

    /// <summary>Theorems freed if the subject were no longer named by an entry, everything else as it is.</summary>
    private int FreedByUse(int entry) => _otherWays[entry] ? 0 : _theoremsUnder[entry];

    /// <summary>The entries, the most valuable first, up to a number of them.</summary>
    public List<Worth> RankEntries(int most) => Rank(_entries, FreedByUse, most);

    /// <summary>
    /// The declarations that pass the subject on and that some other theorem rests on it only
    /// through. An entry is among them only if it also rests on the subject in another way:
    /// otherwise its use of the subject is all there is to remove.
    /// </summary>
    public List<Worth> RankPassedOn(int most, out int count)
    {
        var nodes = new List<int>();
        for (int i = 1; i < _graph.Count; i++)
        {
            int itself = _graph[i].Kind == ConstantKind.Theorem ? 1 : 0;
            if (_theoremsUnder[i] > itself && (!_isEntry[i] || _otherWays[i])) nodes.Add(i);
        }
        count = nodes.Count;
        return Rank(nodes, node => _theoremsUnder[node], most);
    }

    private List<Worth> Rank(List<int> nodes, Func<int, int> frees, int most)
    {
        // Counting what is above a node takes a walk, so only those are counted that can be shown.
        List<int> kept = nodes;
        if (nodes.Count > most)
        {
            int[] sorted = [.. nodes.Select(frees)];
            Array.Sort(sorted);
            int least = sorted[^most];
            kept = nodes.FindAll(n => frees(n) >= least);
        }
        int[] above = TheoremsAbove(kept);
        var worth = new List<Worth>(kept.Count);
        for (int i = 0; i < kept.Count; i++) worth.Add(new Worth(kept[i], frees(kept[i]), above[i]));
        worth.Sort((x, y) => x.Frees != y.Frees ? y.Frees.CompareTo(x.Frees)
            : x.Above != y.Above ? y.Above.CompareTo(x.Above) : x.Node.CompareTo(y.Node));
        if (worth.Count > most) worth.RemoveRange(most, worth.Count - most);
        return worth;
    }

    /// <summary>
    /// For each of some nodes, how many theorems can be reached from it, itself included. One bit for
    /// each of 64 of them is passed on at a time. A node comes after what it names except in an
    /// inductive declaration, so that two or three passes over the graph are enough.
    /// </summary>
    private int[] TheoremsAbove(List<int> nodes)
    {
        var counts = new int[nodes.Count];
        for (int first = 0; first < nodes.Count; first += 64)
        {
            int batch = Math.Min(64, nodes.Count - first);
            var reached = new ulong[_graph.Count];
            for (int bit = 0; bit < batch; bit++) reached[nodes[first + bit]] = 1UL << bit;
            bool more = true;
            while (more)
            {
                more = false;
                for (int node = 1; node < reached.Length; node++)
                {
                    ulong bits = reached[node];
                    foreach (int to in _graph.Named(node)) bits |= reached[to];
                    if (bits == reached[node]) continue;
                    reached[node] = bits;
                    more = true;
                }
            }
            for (int node = 1; node < reached.Length; node++)
            {
                if (_graph[node].Kind != ConstantKind.Theorem) continue;
                for (ulong bits = reached[node]; bits != 0; bits &= bits - 1)
                    counts[first + System.Numerics.BitOperations.TrailingZeroCount(bits)]++;
            }
        }
        return counts;
    }

    // ---- one target --------------------------------------------------------------------------

    /// <summary>A shortest path from a node to the subject, both included, and where each names the next.</summary>
    public List<(int Node, NamedIn NamesNext)> PathFrom(int target)
    {
        var via = new Dictionary<int, int> { [target] = -1 };
        var queue = new Queue<int>();
        queue.Enqueue(target);
        while (!via.ContainsKey(0))
        {
            int node = queue.Dequeue();
            foreach (int to in _graph.Named(node))
                if (via.TryAdd(to, node)) queue.Enqueue(to);
        }
        var path = new List<(int, NamedIn)>();
        NamedIn where = NamedIn.None;
        for (int node = 0; node >= 0; node = via[node])
        {
            path.Add((node, where));
            if (via[node] < 0) break;
            where = _graph.NamedWhere(via[node])[_graph.Named(via[node]).IndexOf(node)];
        }
        path.Reverse();
        return path;
    }

    /// <summary>The declarations every path from a node to the subject passes, the nearest to the node first, both ends left out.</summary>
    public List<int> OnEveryPathFrom(int target)
    {
        var all = new List<int>();
        for (int node = _tree.Parent[target]; node > 0; node = _tree.Parent[node]) all.Add(node);
        return all;
    }

    /// <summary>The entries a node rests on, in file order: it is freed when none of them names the subject any more.</summary>
    public List<int> EntriesUnder(int target)
    {
        var seen = new HashSet<int> { 0, target };
        var stack = new Stack<int>();
        stack.Push(target);
        var entries = new List<int>();
        while (stack.TryPop(out int node))
        {
            if (_isEntry[node]) entries.Add(node);
            foreach (int to in _graph.Named(node))
                if (seen.Add(to)) stack.Push(to);
        }
        entries.Sort();
        return entries;
    }
}
