// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <summary>The code of a method in blocks that are entered only at the top, numbered so that a block comes before those it leads to.</summary>
internal sealed class CodeBlocks
{
    private readonly List<CilInstruction> _code;
    private readonly Dictionary<int, int> _indexAt = [];
    private readonly HashSet<int> _starts = [];

    /// <summary>For each block in order, the index of its first instruction.</summary>
    private readonly List<int> _first = [];
    private readonly Dictionary<int, int> _blockAt = [];
    private readonly List<int[]> _next = [];
    private bool[][] _live = [];

    /// <summary>For the first block of each loop, whether each variable is written anywhere in the loop.</summary>
    private readonly Dictionary<int, bool[]> _loops = [];

    /// <summary>For the first block of each loop, all blocks from which there is another round.</summary>
    private readonly Dictionary<int, HashSet<int>> _inLoop = [];

    /// <summary>
    /// The variables that instructions can reach without naming them, through a reference. They are read and written wherever the code
    /// goes.
    /// </summary>
    private readonly bool[] _referred;

    /// <summary>How many of the variables have a number in the code. The others are what a parameter refers to.</summary>
    private readonly int _named;
    private readonly bool[] _liveReferred;

    private readonly int _arguments;

    /// <summary>For the first instruction of each block in a <c>try</c>, where the blocks begin that an exception can lead to.</summary>
    private readonly Dictionary<int, int[]> _handlers = [];

    /// <param name="code">The instructions of the method.</param>
    /// <param name="arguments">How many arguments it has, with <c>this</c>.</param>
    /// <param name="locals">How many local variables it has.</param>
    /// <param name="places">How many further variables there are, after the locals, that are always reached through a reference.</param>
    /// <param name="method">Its name, for a refusal.</param>
    /// <param name="handlers">For an instruction, where the blocks begin that catch its exceptions. Null in a method without any.</param>
    /// <param name="directOnly">Locals whose address is only taken for a call, where the code names them. With each, whether that is known in loops, too. One that is still read later, by a reference, has no value then, and the method is refused.</param>
    /// <param name="references">Locals with a reference to one of those that are known in loops, as <c>ref Span&lt;T&gt;</c>. Where such a one may still be read, they may be, too. C# writes <c>part[2..]</c> with one that is not read for long.</param>
    public CodeBlocks(List<CilInstruction> code, int arguments, int locals, int places, string method, Func<int, int[]>? handlers = null, Dictionary<int, bool>? directOnly = null, int[]? references = null)
    {
        _code = code;
        _arguments = arguments;
        _referred = new bool[arguments + locals + places];
        Array.Fill(_referred, true, arguments + locals, places);
        _named = arguments + locals;
        foreach (CilInstruction instruction in code)
        {
            if (instruction.Operation is ILOpCode.Ldarga or ILOpCode.Ldarga_s or ILOpCode.Ldloca or ILOpCode.Ldloca_s
                && VariableOf(instruction, arguments).Variable is var referred && referred < _referred.Length)
                _referred[referred] = true;
        }
        _liveReferred = [.. _referred];
        for (int i = 0; i < code.Count; i++) _indexAt.Add(code[i].Offset, i);
        if (code.Count == 0 || code[^1].FallsThrough) throw new NotModeledException("code that runs past its end", method);

        _starts.Add(0);
        foreach (CilInstruction instruction in code)
        {
            bool splits = instruction.IsBranch || instruction.Operation == ILOpCode.Switch;
            if (instruction.IsBranch) _starts.Add(IndexOf((int)instruction.Operand));
            foreach (int target in instruction.Targets) _starts.Add(IndexOf(target));
            if (splits && instruction.FallsThrough) _starts.Add(IndexOf(instruction.Next));
        }
        if (handlers is not null) AddHandlers(handlers);
        Order();
        HashSet<int> inLoop = FindLoops(arguments);
        if (JumpIntoLoop is not null) return;
        foreach ((int v, bool alsoInLoops) in directOnly ?? [])
            if (v < _liveReferred.Length && (alsoInLoops || !inLoop.Contains(v))) _liveReferred[v] = false;
        FindLive(arguments, references ?? [], [.. (directOnly ?? []).Where(d => d.Value && d.Key < _liveReferred.Length).Select(static d => d.Key)]);

        int IndexOf(int offset) => _indexAt.TryGetValue(offset, out int index) ? index
            : throw new NotModeledException("a branch into the middle of an instruction", method);
    }

    /// <summary>A block is in a <c>try</c> as a whole or not at all, and an exception can lead from anywhere in it to the blocks that catch it.</summary>
    private void AddHandlers(Func<int, int[]> handlers)
    {
        int[] before = [];
        for (int i = 0; i < _code.Count; i++)
        {
            int[] now = [.. handlers(_code[i].Offset).Select(h => _indexAt[h])];
            if (!now.AsSpan().SequenceEqual(before)) _starts.Add(i);
            _starts.UnionWith(now);
            before = now;
        }
        foreach (int start in _starts)
            if (handlers(_code[start].Offset) is { Length: > 0 } some) _handlers.Add(start, [.. some.Select(h => _indexAt[h])]);
    }

    /// <summary>Where a loop begins that is entered in the middle as well. Null when there is none. The blocks are of no use otherwise.</summary>
    public int? JumpIntoLoop { get; private set; }

    public int Count => _first.Count;

    /// <summary>The block that begins at an offset.</summary>
    public int BlockAt(int offset) => _blockAt[_indexAt[offset]];

    /// <summary>The blocks to which normal execution (excluding exception handlers) can go from <paramref name="block"/>.</summary>
    public int[] NormalNext(int block)
    {
        int last = _first[block];
        while (!IsLast(last)) last++;
        CilInstruction end = _code[last];
        var next = new List<int>();
        if (end.IsBranch) next.Add(_blockAt[_indexAt[(int)end.Operand]]);
        foreach (int target in end.Targets) next.Add(_blockAt[_indexAt[target]]);
        if (end.FallsThrough) next.Add(_blockAt[last + 1]);
        return [.. next];
    }

    public IEnumerable<CilInstruction> Instructions(int block) => From(_first[block]);

    /// <summary>What comes after an instruction in its block.</summary>
    public IEnumerable<CilInstruction> After(int offset) => IsLast(_indexAt[offset]) ? [] : From(_indexAt[offset] + 1);

    /// <summary>
    /// Whether a value on the stack is one that nothing but the code itself could change: an instruction loaded it from a variable to which no reference leads, or it is a text in the code, null, or what a <c>static readonly</c> field has, the only ones with a model. All that lies
    /// above it was loaded after it, right before the instruction at <paramref name="offset"/>.
    /// </summary>
    /// <param name="offset">The instruction that takes the value.</param>
    /// <param name="above">How many values lie above it.</param>
    /// <param name="isFollowed">Whether some way comes to the instruction. Only then it is known that the static constructor of a class ends of which a field is loaded.</param>
    public bool IsLoadedAsItIs(int offset, int above, bool isFollowed = true)
    {
        int last = _indexAt[offset] - 1, own = last - above;
        for (int i = last; i >= own; i--)
            if (i < 0 || IsLast(i) || !Loads(_code[i].Operation) || (!isFollowed && _code[i].Operation == ILOpCode.Ldsfld)) return false;
        return _code[own].Operation is ILOpCode.Ldstr or ILOpCode.Ldnull or ILOpCode.Ldsfld || (VariableOf(_code[own], _arguments).Variable is >= 0 and var variable && !_referred[variable]);

        static bool Loads(ILOpCode operation) => operation is (>= ILOpCode.Ldarg_0 and <= ILOpCode.Ldloc_3) or ILOpCode.Ldarg or ILOpCode.Ldarg_s or ILOpCode.Ldloc or ILOpCode.Ldloc_s
            or (>= ILOpCode.Ldnull and <= ILOpCode.Ldc_r8) or ILOpCode.Ldstr or ILOpCode.Ldsfld;
    }

    /// <summary>Whether the value on top of the stack is made with a variable to which a reference leads. What another block has put there is finished.</summary>
    /// <param name="offset">The instruction that takes the value.</param>
    /// <param name="stack">How many values an instruction takes and puts there.</param>
    public bool OperandNamesReferred(int offset, Func<CilInstruction, (int Takes, int Puts)> stack)
    {
        bool isAny = _referred.AsSpan(0, _named).Contains(true);
        int needed = 1;
        for (int i = _indexAt[offset] - 1; i >= 0 && needed > 0; i--)
        {
            if (IsLast(i)) return !IsSeenByDotnet(_blockAt[i + 1]) && isAny;
            // Of a value that is there twice nobody follows here where it came from.
            if ((_code[i].Operation == ILOpCode.Dup && isAny) || (VariableOf(_code[i], _arguments).Variable is >= 0 and var variable && _referred[variable])) return true;
            (int takes, int puts) = stack(_code[i]);
            needed += takes - puts;
        }
        return false;
    }

    /// <summary>The instructions behind one in its block, as long as something of what is on the stack before it, or of what it puts there, may still be on the stack.</summary>
    /// <param name="offset">The instruction.</param>
    /// <param name="depth">How many values are on the stack before it.</param>
    /// <param name="stack">How many values an instruction takes and puts there.</param>
    /// <returns>Each with how many values are on the stack before it, and the fewest that were there since the first one.</returns>
    public IEnumerable<(CilInstruction Instruction, int Lowest, int Depth)> WhileOnStack(int offset, int depth, Func<CilInstruction, (int Takes, int Puts)> stack)
    {
        int lowest = int.MaxValue;
        for (int i = _indexAt[offset]; !IsLast(i) || (i + 1 < _code.Count && !IsSeenByDotnet(_blockAt[i + 1])); i++)
        {
            (int takes, int puts) = stack(_code[i]);
            depth += puts - takes;
            if (depth <= 0) yield break;
            lowest = Math.Min(lowest, depth);
            yield return (_code[i + 1], lowest, depth);
        }
    }

    public IReadOnlyList<CilInstruction> Code => _code;

    /// <summary>
    /// Whether .NET sees that a block begins there, and has finished with what is on the stack. It does not see a jump to the next instruction, which C# only writes where nothing is on the stack.
    /// </summary>
    public bool IsSeenByDotnet(int block)
    {
        int first = _first[block];
        if (first == 0 || !IsToTheNext(first - 1)) return true;
        for (int i = 0; i < _code.Count; i++)
            if ((_code[i].IsBranch && (int)_code[i].Operand == _code[first].Offset && !IsToTheNext(i)) || _code[i].Targets.Contains(_code[first].Offset)) return true;
        return false;

        bool IsToTheNext(int index) => _code[index].Operation is ILOpCode.Br or ILOpCode.Br_s && index + 1 < _code.Count && (int)_code[index].Operand == _code[index + 1].Offset;
    }

    /// <summary>What stands behind an instruction in the code, and whether it begins a block, so that another way can lead there too. Null for the last one.</summary>
    public (CilInstruction Instruction, bool BeginsBlock)? Following(int offset)
        => _indexAt[offset] + 1 is int next && next < _code.Count ? (_code[next], _starts.Contains(next)) : null;

    private IEnumerable<CilInstruction> From(int index)
    {
        for (int i = index; ; i++)
        {
            yield return _code[i];
            if (IsLast(i)) yield break;
        }
    }

    /// <summary>Whether a variable of the code may still be read after the beginning of a block. Arguments come first, then locals, then the places that arguments refer to.</summary>
    public bool IsLive(int block, int variable) => _live[block][variable];

    /// <summary>Whether what a variable has after an instruction may still be read.</summary>
    public bool IsLiveAfter(int offset, int variable)
    {
        int first = _indexAt[offset];
        while (!_blockAt.ContainsKey(first)) first--;
        int block = _blockAt[first];
        if (_liveReferred[variable] || _handlers.GetValueOrDefault(first, []).Any(h => _live[_blockAt[h]][variable])) return true;
        foreach (CilInstruction instruction in After(offset))
            if (VariableOf(instruction, _arguments) is var (used, writes) && used == variable) return !writes;
        return NormalNext(block).Any(next => _live[next][variable]);
    }

    /// <summary>Whether a block is where the rounds of a loop begin.</summary>
    public bool BeginsLoop(int block) => _loops.ContainsKey(block);

    public bool HasLoops => _loops.Count > 0;

    public bool IsInLoop(int first, int block) => _inLoop[first].Contains(block);

    /// <summary>All instructions of the loop that begins with this block.</summary>
    public IEnumerable<CilInstruction> InLoop(int first) => _inLoop[first].SelectMany(Instructions);

    /// <summary>Whether an instruction runs again in a loop.</summary>
    /// <param name="offset">Where it is.</param>
    public bool IsInAnyLoop(int offset)
    {
        int first = _indexAt[offset];
        while (!_blockAt.ContainsKey(first)) first--;
        return _inLoop.Values.Any(loop => loop.Contains(_blockAt[first]));
    }

    /// <summary>Whether a variable can have another value in the next round of the loop that begins at a block.</summary>
    public bool ChangesInLoop(int block, int variable) => _loops[block][variable];

    private bool IsLast(int index)
        => !_code[index].FallsThrough || _code[index].IsBranch || _code[index].Operation == ILOpCode.Switch || _starts.Contains(index + 1);

    private List<int> NextOf(int first)
    {
        int last = first;
        while (!IsLast(last)) last++;
        CilInstruction end = _code[last];
        var next = new List<int>();
        if (end.IsBranch) next.Add(_indexAt[(int)end.Operand]);
        foreach (int target in end.Targets) next.Add(_indexAt[target]);
        if (end.FallsThrough) next.Add(last + 1);
        if (_handlers.TryGetValue(first, out int[]? handlers)) next.AddRange(handlers);
        return next;
    }

    /// <summary>Whether the code can get from one instruction to another without running a third one again. An exception of the third one counts as a way.</summary>
    public bool LeadsTo(int from, int to, int without)
    {
        var seen = new HashSet<int>();
        var open = new Stack<int>(NextAt(_indexAt[from]));
        while (open.TryPop(out int index))
        {
            if (_code[index].Offset == to) return true;
            if (!seen.Add(index)) continue;
            foreach (int next in _code[index].Offset == without ? HandlersAt(index) : NextAt(index)) open.Push(next);
        }
        return false;
    }

    private IEnumerable<int> NextAt(int index)
    {
        CilInstruction instruction = _code[index];
        if (instruction.IsBranch) yield return _indexAt[(int)instruction.Operand];
        foreach (int target in instruction.Targets) yield return _indexAt[target];
        if (instruction.FallsThrough) yield return index + 1;
        foreach (int handler in HandlersAt(index)) yield return handler;
    }

    private int[] HandlersAt(int index)
    {
        while (!_starts.Contains(index)) index--;
        return _handlers.GetValueOrDefault(index, []);
    }

    // Depth first, and numbered backwards when a block is left. Only a way back in a loop leads to a lower number.
    private void Order()
    {
        var seen = new HashSet<int> { 0 };
        var left = new List<int>();
        var open = new Stack<(int First, List<int> Next, int Done)>();
        open.Push((0, NextOf(0), 0));
        while (open.TryPop(out (int First, List<int> Next, int Done) top))
        {
            if (top.Done == top.Next.Count)
            {
                left.Add(top.First);
                continue;
            }
            open.Push(top with { Done = top.Done + 1 });
            int next = top.Next[top.Done];
            if (seen.Add(next)) open.Push((next, NextOf(next), 0));
        }
        left.Reverse();
        foreach (int first in left)
        {
            _blockAt.Add(first, _first.Count);
            _first.Add(first);
        }
        foreach (int first in _first) _next.Add([.. NextOf(first).ConvertAll(n => _blockAt[n])]);
    }

    private HashSet<int> FindLoops(int arguments)
    {
        var touchedInLoop = new HashSet<int>();
        // The nearest block that every way to a block leads through.
        var above = new int[Count];
        Array.Fill(above, -1);
        above[0] = 0;
        var before = new List<int>[Count];
        for (int b = 0; b < Count; b++) before[b] = [];
        for (int b = 0; b < Count; b++)
            foreach (int next in _next[b]) before[next].Add(b);
        for (bool changed = true; changed;)
        {
            changed = false;
            for (int b = 1; b < Count; b++)
            {
                int common = -1;
                foreach (int from in before[b])
                {
                    if (above[from] < 0) continue;
                    int other = from;
                    if (common < 0) common = from;
                    while (common != other)
                        if (common > other) common = above[common];
                        else other = above[other];
                }
                if (above[b] == common) continue;
                above[b] = common;
                changed = true;
            }
        }

        for (int b = 0; b < Count; b++)
        {
            foreach (int first in _next[b])
            {
                if (first > b) continue;
                int way = b;
                while (way > first) way = above[way];
                // C# has no such loop but with goto.
                if (way != first)
                {
                    JumpIntoLoop = _code[_first[first]].Offset;
                    return touchedInLoop;
                }

                if (!_loops.TryGetValue(first, out bool[]? written)) _loops.Add(first, written = [.. _referred]);
                var inside = new HashSet<int> { first };
                var open = new Stack<int>([b]);
                while (open.TryPop(out int block))
                    if (inside.Add(block))
                        foreach (int from in before[block]) open.Push(from);
                if (_inLoop.TryGetValue(first, out HashSet<int>? known)) known.UnionWith(inside);
                else _inLoop.Add(first, [.. inside]);
                foreach (int block in inside)
                {
                    foreach (CilInstruction instruction in Instructions(block))
                    {
                        (int variable, bool writes) = VariableOf(instruction, arguments);
                        if (variable >= 0 && variable < written.Length && (writes || instruction.Operation is ILOpCode.Ldloca or ILOpCode.Ldloca_s))
                            touchedInLoop.Add(variable);
                        if (writes && variable < written.Length) written[variable] = true;
                    }
                }
            }
        }
        return touchedInLoop;
    }

    private void FindLive(int arguments, int[] references, int[] shown)
    {
        _live = new bool[Count][];
        for (int b = 0; b < Count; b++) _live[b] = [.. _liveReferred];
        bool changed = true;
        while (changed)
        {
            changed = false;
            for (int b = Count - 1; b >= 0; b--)
            {
                bool[] live = [.. _liveReferred];
                foreach (int next in _next[b])
                    for (int v = 0; v < live.Length; v++) live[v] |= _live[next][v];
                var own = new List<CilInstruction>(Instructions(b));
                for (int i = own.Count - 1; i >= 0; i--)
                {
                    (int variable, bool writes) = VariableOf(own[i], arguments);
                    // A number that no signature has is refused when the instruction is reached.
                    if (variable >= 0 && variable < live.Length && !_liveReferred[variable]) live[variable] = !writes;
                }
                // What is written in the block may not be written yet when an exception ends it.
                if (_handlers.TryGetValue(_first[b], out int[]? handlers))
                    foreach (int handler in handlers)
                        for (int v = 0; v < live.Length; v++) live[v] |= _live[_blockAt[handler]][v];
                if (references.Any(r => live[r]))
                    foreach (int v in shown) live[v] = true;
                if (live.AsSpan().SequenceEqual(_live[b])) continue;
                _live[b] = live;
                changed = true;
            }
        }
    }

    /// <summary>The variable an instruction reads or writes, or -1.</summary>
    private static (int Variable, bool Writes) VariableOf(CilInstruction instruction, int arguments) => instruction.Operation switch
    {
        >= ILOpCode.Ldarg_0 and <= ILOpCode.Ldarg_3 => (instruction.Operation - ILOpCode.Ldarg_0, false),
        ILOpCode.Ldarg or ILOpCode.Ldarg_s or ILOpCode.Ldarga or ILOpCode.Ldarga_s => ((int)instruction.Operand, false),
        ILOpCode.Starg or ILOpCode.Starg_s => ((int)instruction.Operand, true),
        >= ILOpCode.Ldloc_0 and <= ILOpCode.Ldloc_3 => (arguments + (instruction.Operation - ILOpCode.Ldloc_0), false),
        ILOpCode.Ldloc or ILOpCode.Ldloc_s or ILOpCode.Ldloca or ILOpCode.Ldloca_s => (arguments + (int)instruction.Operand, false),
        >= ILOpCode.Stloc_0 and <= ILOpCode.Stloc_3 => (arguments + (instruction.Operation - ILOpCode.Stloc_0), true),
        ILOpCode.Stloc or ILOpCode.Stloc_s => (arguments + (int)instruction.Operand, true),
        _ => (-1, false),
    };
}
