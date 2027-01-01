// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <summary>
/// A <c>goto</c> can lead into the middle of a loop. A model has a function for the rounds of a loop, and that function begins at one instruction. So what runs from the jump to the beginning of the
/// next round is written once more in front of the loop, and the jump leads there. The method does the same steps in the same order as before.
/// </summary>
/// <param name="code">The instructions. Copies are added at the end.</param>
/// <param name="copiedFrom">Is told for each copy where the instruction is that it was made from.</param>
/// <param name="handlers">For an instruction, where the blocks begin that catch its exceptions.</param>
internal sealed class LoopEntries(List<CilInstruction> code, Dictionary<int, int> copiedFrom, Func<int, int[]> handlers)
{
    /// <summary>With more instructions than that, the copies would be of copies.</summary>
    private const int MostInstructions = 20_000;

    /// <summary>For each block, the index of its first instruction, in the order of the code.</summary>
    private List<int> _first = [];
    private List<int>[] _next = [];
    private List<int>[] _caught = [];

    /// <summary>Copies until each loop is entered at one instruction.</summary>
    /// <returns>False when that cannot be reached. The code is of no use then.</returns>
    public bool MakeSingle()
    {
        while (true)
        {
            FindBlocks();
            if (FindEntered() is not var (loop, entries)) return true;
            if (!Separate(loop, entries) || code.Count > MostInstructions) return false;
        }
    }

    private void FindBlocks()
    {
        var indexAt = new Dictionary<int, int>();
        for (int i = 0; i < code.Count; i++) indexAt.Add(code[i].Offset, i);
        var starts = new SortedSet<int> { 0 };
        int[] before = [];
        for (int i = 0; i < code.Count; i++)
        {
            CilInstruction instruction = code[i];
            if (instruction.IsBranch) starts.Add(indexAt[(int)instruction.Operand]);
            foreach (int target in instruction.Targets) starts.Add(indexAt[target]);
            if ((instruction.IsBranch || instruction.Operation == ILOpCode.Switch || !instruction.FallsThrough) && i + 1 < code.Count) starts.Add(i + 1);
            int[] now = [.. handlers(instruction.Offset).Select(h => indexAt[h])];
            if (!now.AsSpan().SequenceEqual(before)) starts.Add(i);
            starts.UnionWith(now);
            before = now;
        }
        _first = [.. starts];
        var blockAt = new Dictionary<int, int>();
        for (int b = 0; b < _first.Count; b++) blockAt.Add(_first[b], b);
        _next = new List<int>[_first.Count];
        _caught = new List<int>[_first.Count];
        for (int b = 0; b < _first.Count; b++)
        {
            CilInstruction end = code[LastOf(b)];
            _next[b] = [];
            if (end.IsBranch) _next[b].Add(blockAt[indexAt[(int)end.Operand]]);
            foreach (int target in end.Targets) _next[b].Add(blockAt[indexAt[target]]);
            if (end.FallsThrough) _next[b].Add(b + 1);
            _caught[b] = [.. handlers(code[_first[b]].Offset).Select(h => blockAt[indexAt[h]])];
        }
    }

    private int LastOf(int block) => (block + 1 < _first.Count ? _first[block + 1] : code.Count) - 1;

    /// <summary>A part of the code that leads back to itself, and is entered in more than one place. Null when there is none.</summary>
    private (HashSet<int> Loop, List<int> Entries)? FindEntered()
    {
        var reached = new HashSet<int> { 0 };
        for (var open = new Stack<int>([0]); open.TryPop(out int block);)
            foreach (int next in _next[block].Concat(_caught[block]))
                if (reached.Add(next)) open.Push(next);
        // Who leads to a block. A method can have thousands of loops, so nobody looks at all blocks for each of them.
        var from = reached.ToDictionary(static b => b, static _ => new List<int>());
        foreach (int block in reached)
            foreach (int next in _next[block].Concat(_caught[block])) from[next].Add(block);
        var within = new Stack<HashSet<int>>([reached]);
        // Without the block where its rounds begin, a loop falls into the loops in it.
        while (within.TryPop(out HashSet<int>? blocks))
        {
            foreach (HashSet<int> loop in LoopsIn(blocks))
            {
                List<int> entries = [.. loop.Where(b => b == 0 || from[b].Exists(f => !loop.Contains(f))).Order()];
                if (entries.Count > 1) return (loop, entries);
                loop.Remove(entries[0]);
                within.Push(loop);
            }
        }
        return null;
    }

    /// <summary>The largest sets of blocks in which each leads to each other, and that are not left on the way.</summary>
    private List<HashSet<int>> LoopsIn(HashSet<int> blocks)
    {
        var before = blocks.ToDictionary(static b => b, static _ => new List<int>());
        foreach (int block in blocks)
            foreach (int next in _next[block].Concat(_caught[block]))
                if (blocks.Contains(next)) before[next].Add(block);
        // First all blocks in the order in which nothing more is found behind them, then backwards from the last one.
        var seen = new HashSet<int>();
        var left = new List<int>();
        foreach (int start in blocks.Order())
        {
            if (!seen.Add(start)) continue;
            var open = new Stack<(int Block, int Done)>([(start, 0)]);
            while (open.TryPop(out (int Block, int Done) top))
            {
                int[] next = [.. _next[top.Block].Concat(_caught[top.Block]).Where(blocks.Contains)];
                if (top.Done == next.Length)
                {
                    left.Add(top.Block);
                    continue;
                }
                open.Push(top with { Done = top.Done + 1 });
                if (seen.Add(next[top.Done])) open.Push((next[top.Done], 0));
            }
        }
        var found = new List<HashSet<int>>();
        seen.Clear();
        foreach (int start in Enumerable.Reverse(left))
        {
            if (!seen.Add(start)) continue;
            var loop = new HashSet<int> { start };
            for (var open = new Stack<int>([start]); open.TryPop(out int block);)
                foreach (int from in before[block])
                    if (seen.Add(from) && loop.Add(from)) open.Push(from);
            if (loop.Count > 1 || before[start].Contains(start)) found.Add(loop);
        }
        return found;
    }

    /// <summary>Leaves the loop with one entry: what the others lead to is copied up to there.</summary>
    /// <returns>False when an exception leads into the loop, or from one part of it to another. Where it is caught belongs to the code and not to a copy of it.</returns>
    private bool Separate(HashSet<int> loop, List<int> entries)
    {
        // The entry with which the least has to be copied. Nothing can stand before the beginning of the method.
        (int _, HashSet<int> copied) = entries.Where(e => e == 0 || entries[0] != 0).Select(e => (Entry: e, Copied: UpTo(e))).MinBy(c => (c.Copied.Sum(b => LastOf(b) - _first[b] + 1), c.Entry));
        int[] blocks = [.. copied.Order()];
        if (blocks.Any(b => _caught[b].Exists(loop.Contains))) return false;
        if (Enumerable.Range(0, _first.Count).Any(b => !loop.Contains(b) && _caught[b].Exists(copied.Contains))) return false;

        int fresh = code.Max(static i => i.Next);
        var offsets = new Dictionary<int, int>();
        foreach (int block in blocks)
        {
            offsets.Add(code[_first[block]].Offset, fresh);
            // One more for a jump to what follows.
            fresh += LastOf(block) - _first[block] + 2;
        }
        int Moved(int target) => offsets.GetValueOrDefault(target, target);

        var copies = new List<CilInstruction>();
        foreach (int block in blocks)
        {
            int at = offsets[code[_first[block]].Offset];
            for (int i = _first[block]; i <= LastOf(block); i++, at++)
            {
                CilInstruction original = code[i];
                CilInstruction copy = original with { Offset = at, Next = at + 1, Targets = [.. original.Targets.Select(Moved)] };
                if (original.IsBranch) copy = copy with { Operand = Moved((int)original.Operand) };
                copies.Add(copy);
                copiedFrom.Add(at, copiedFrom.GetValueOrDefault(original.Offset, original.Offset));
            }
            if (code[LastOf(block)] is { FallsThrough: true } end) copies.Add(JumpTo(Moved(end.Next), at, end.Offset));
        }

        // The ways into the loop from outside lead to the copies.
        var into = new List<(int Index, CilInstruction Jump)>();
        for (int block = 0; block < _first.Count; block++)
        {
            if (loop.Contains(block)) continue;
            int last = LastOf(block);
            CilInstruction end = code[last];
            if (end.IsBranch) end = end with { Operand = Moved((int)end.Operand) };
            if (end.Targets.Length > 0) end = end with { Targets = [.. end.Targets.Select(Moved)] };
            if (end.FallsThrough && offsets.TryGetValue(end.Next, out int copy))
            {
                into.Add((last + 1, JumpTo(copy, fresh, end.Offset)));
                end = end with { Next = fresh++ };
            }
            code[last] = end;
        }
        foreach ((int index, CilInstruction jump) in Enumerable.Reverse(into)) code.Insert(index, jump);
        code.AddRange(copies);
        return true;

        CilInstruction JumpTo(int target, int at, int after)
        {
            copiedFrom.Add(at, copiedFrom.GetValueOrDefault(after, after));
            return new CilInstruction(at, at + 1, ILOpCode.Br, target, []);
        }

        // What runs from the other entries on until the kept one is reached.
        HashSet<int> UpTo(int keptEntry)
        {
            var found = new HashSet<int>(entries.Where(e => e != keptEntry));
            for (var open = new Stack<int>(found); open.TryPop(out int block);)
                foreach (int next in _next[block].Concat(_caught[block]))
                    if (next != keptEntry && loop.Contains(next) && found.Add(next)) open.Push(next);
            return found;
        }
    }
}
