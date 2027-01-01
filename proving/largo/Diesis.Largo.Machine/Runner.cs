// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Numerics;
using System.Runtime.CompilerServices;

namespace Diesis.Largo;

/// <summary>Runs a program. Its calls stand on a stack of its own, and what some functions have given is remembered.</summary>
/// <remarks>What does not fit is refused with an exception, and so is a stack that gets too large. Do not use an object any more in which a call has thrown.</remarks>
internal sealed class Runner
{
    private const int StackLimit = 1 << 28;
    /// <summary>No frame has more values than this.</summary>
    private const int FrameLimit = 256;
    private const int Bottom = 4;
    private const int LookedUp = 1 << 20;

    private readonly int[] _code;
    private readonly int[] _starts;
    private readonly int[] _counts;
    /// <summary>For each function: 0 if nothing is remembered, 1 if all is, 2 if only for a while.</summary>
    private readonly int[] _remembered;
    private int[] _constants = [];
    private readonly TreeTable _trees = new();
    private AnswerTable _answers = new();
    /// <summary>The list that <see cref="_index"/> is about, or <see cref="AnswerTable.None"/>.</summary>
    private int _indexed = AnswerTable.None;
    private readonly ListIndex _index = new();

    /// <summary>The frames. Below each frame stand the place in the program where the one before goes on, where that one begins, and the function of this frame.</summary>
    private int[] _stack = new int[1 << 16];
    private int _frame;
    private int _top;
    private int _at;
    private int _result;

    /// <param name="code">The instructions of all functions.</param>
    /// <param name="starts">For each function: where it begins.</param>
    /// <param name="counts">For each function: how many values it takes.</param>
    /// <param name="remembered">For each function: 0 if nothing is remembered, 1 if all is, 2 if only for a while.</param>
    /// <param name="constants">How to make the values that stand in the program: see <see cref="MakeConstants"/>.</param>
    public Runner(int[] code, int[] starts, int[] counts, int[] remembered, int[] constants)
    {
        _code = Copy(code);
        _starts = Copy(starts);
        _counts = Copy(counts);
        _remembered = Copy(remembered);
        MakeConstants(constants);
    }

    public int Tag(int value) => _trees.Tag(value);
    public int Branches(int value) => _trees.Branches(value);
    public int Branch(int value, int branch) => _trees.Branch(value, branch);
    public bool IsNumber(int value) => _trees.IsNumber(value);
    public BigInteger GetNumber(int value) => _trees.GetNumber(value);
    public bool AreSame(int one, int other) => _trees.AreSame(one, other);
    public int End() => _trees.End();
    public int Answers() => _answers.Count();
    public int Number(BigInteger number) => _trees.Number(number);
    public int Tree(int tag, int[] branches) => _trees.Tree(tag, branches, 0, branches.Length);
    public int Tree1(int tag, int first) => _trees.Tree1(tag, first);
    public int Tree2(int tag, int first, int second) => _trees.Tree2(tag, first, second);

    /// <summary>One of the values that the function at work was given or has made. After an exception it is the function that has thrown.</summary>
    public int ValueAtWork(int place) => GetValue(place);

    /// <summary>Whether the function at work has come to a place where no rule says that it gives anything.</summary>
    public bool HasNoRule() => _code[_at] >= (int)Instruction.Never;

    /// <summary>Forgets what functions have given. The values stay.</summary>
    public void Forget() => _answers = new AnswerTable();

    private static int[] Copy(int[] numbers)
    {
        int[] copy = new int[numbers.Length];
        for (int i = 0; i < numbers.Length; i++) copy[i] = numbers[i];
        return copy;
    }

    /// <summary>Makes the values that stand in the program, one for every four numbers. The first of the four says how it is made of the other ones: as a number, as a longer number whose upper part is a value made before,
    /// as a tree with this tag and none, one or two branches that were made before, or not at all: then a value made before is the next constant.</summary>
    private void MakeConstants(int[] steps)
    {
        int[] made = new int[steps.Length];
        int[] constants = new int[steps.Length];
        int count = 0;
        for (int at = 0; at + 3 < steps.Length; at += 4)
        {
            int kind = steps[at];
            int one = steps[at + 1];
            int two = steps[at + 2];
            if (kind == 5)
            {
                constants[count] = made[one];
                count++;
            }
            else
            {
                made[at >> 2] = MakeConstant(kind, one, two, steps[at + 3], made);
            }
        }
        int[] all = new int[count];
        Array.Copy(constants, all, count);
        _constants = all;
    }

    private int MakeConstant(int kind, int one, int two, int three, int[] made)
    {
        if (kind == 0) return _trees.Number(one);
        if (kind == 1) return _trees.Number(_trees.GetNumber(made[one]) * TreeTable.SmallLimit + two);
        if (kind == 2) return _trees.Tree(one, made, 0, 0);
        if (kind == 3) return _trees.Tree1(one, made[two]);
        if (kind == 4) return _trees.Tree2(one, made[two], made[three]);
        throw new ArgumentOutOfRangeException(nameof(kind));
    }

    /// <summary>What a function gives for these values.</summary>
    public int Run(int function, int[] values)
    {
        if (values.Length != _counts[function]) throw new ArgumentException("The function takes another number of values.", nameof(values));
        Begin(function, values);
        while (_frame != 0) Step();
        return _result;
    }

    /// <summary>Makes the first frame.</summary>
    private void Begin(int function, int[] values)
    {
        for (int i = 0; i < values.Length; i++) _stack[Bottom + i] = values[i];
        _stack[Bottom - 1] = function;
        _frame = Bottom;
        _top = Bottom + values.Length;
        _at = _starts[function];
    }

    /// <summary>One instruction.</summary>
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private void Step()
    {
        int at = _at;
        switch ((Instruction)_code[at])
        {
            case Instruction.Make: Make(at); break;
            case Instruction.Call: Call(at); break;
            case Instruction.LastCall: LastCall(at); break;
            case Instruction.Return: Return(GetValue(_code[at + 1])); break;
            case Instruction.Match: Match(at); break;
            case Instruction.IfZero: _at = GetValue(_code[at + 1]) == ~0 ? at + 3 : _code[at + 2]; break;
            case Instruction.Before:
                Push(BeforeNumber(GetValue(_code[at + 1])));
                _at = at + 2;
                break;
            case Instruction.Operate: Operate(at); break;
            case Instruction.Join: Join(at); break;
            case Instruction.IfSame: IfSame(at); break;
            case Instruction.IfLess: IfLess(at); break;
            default: throw new InvalidOperationException("The program gives nothing here.");
        }
    }

    private void IfSame(int at)
    {
        int elsewhere = _code[at + 3];
        _at = _trees.AreSame(GetValue(_code[at + 1]), GetValue(_code[at + 2])) ? at + 4 : elsewhere;
    }

    private void IfLess(int at)
    {
        int elsewhere = _code[at + 3];
        _at = IsLess(GetValue(_code[at + 1]), GetValue(_code[at + 2])) ? at + 4 : elsewhere;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private int GetValue(int place)
    {
        if (place < 0) return _constants[~place];
        if (_frame + place >= _top) throw new InvalidOperationException("The frame has no such value.");
        return _stack[_frame + place];
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private void Push(int value)
    {
        _stack[_top] = value;
        _top++;
    }

    /// <summary>Copies the values in places of the program to a place of the stack.</summary>
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private void Collect(int places, int count, int to)
    {
        for (int i = 0; i < count; i++) _stack[to + i] = GetValue(_code[places + i]);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private void Make(int at)
    {
        int tag = _code[at + 1];
        int count = _code[at + 2];
        Collect(at + 3, count, _top);
        Push(_trees.Tree(tag, _stack, _top, count));
        _at = at + 3 + count;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private void Match(int at)
    {
        int value = GetValue(_code[at + 1]);
        int tag = _trees.Tag(value);
        if (tag < 0 || tag >= _code[at + 2]) throw new InvalidOperationException("The program has no branch for this tree.");
        int count = _code[at + 4 + 2 * tag];
        if (_trees.Branches(value) != count) throw new InvalidOperationException("The program takes another number of branches.");
        Open(value, count);
        _top += count;
        _at = _code[at + 3 + 2 * tag];
    }

    /// <summary>Copies the branches of a tree to the end of the frame.</summary>
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private void Open(int value, int count)
    {
        for (int i = 0; i < count; i++) _stack[_top + i] = _trees.Branch(value, i);
    }

    private void Join(int at)
    {
        int place = _code[at + 1];
        if (place < _counts[_stack[_frame - 1]] || _frame + place > _top) throw new InvalidOperationException("The program ends a part at a wrong place.");
        int value = GetValue(_code[at + 2]);
        _stack[_frame + place] = value;
        _top = _frame + place + 1;
        _at = _code[at + 3];
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private void Call(int at)
    {
        int function = _code[at + 1];
        int count = _code[at + 2];
        int frame = _top + 3;
        Collect(at + 3, count, frame);
        int known = Know(function, frame, count);
        if (known != AnswerTable.None)
        {
            Push(known);
            _at = at + 3 + count;
            return;
        }
        if (frame + 2 * FrameLimit > _stack.Length) MakeRoom();
        _stack[_top] = at + 3 + count;
        _stack[_top + 1] = _frame;
        _stack[_top + 2] = function;
        _frame = frame;
        _top = frame + count;
        _at = _starts[function];
    }

    private void MakeRoom()
    {
        if (_stack.Length >= StackLimit) throw new InvalidOperationException("The stack is full.");
        int[] stack = new int[_stack.Length * 2];
        Array.Copy(_stack, stack, _stack.Length);
        _stack = stack;
    }

    private void LastCall(int at)
    {
        int function = _code[at + 1];
        int count = _code[at + 2];
        Collect(at + 3, count, _top);
        int known = Know(function, _top, count);
        if (known != AnswerTable.None)
        {
            Return(known);
            return;
        }
        Move(count);
        _stack[_frame - 1] = function;
        _top = _frame + count;
        _at = _starts[function];
    }

    /// <summary>Copies the values after the frame to its beginning.</summary>
    private void Move(int count)
    {
        for (int i = 0; i < count; i++) _stack[_frame + i] = _stack[_top + i];
    }

    /// <summary>What the function gives for these values, if that can be said without its program.</summary>
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private int Know(int function, int start, int count)
    {
        if (count != _counts[function]) throw new InvalidOperationException("The function takes another number of values.");
        int remembered = _remembered[function];
        if (remembered == 0) return AnswerTable.None;
        if (remembered == 1) return _answers.Known(function, _stack, start, count);
        if (count != 3) throw new InvalidOperationException("Only a function of three values is remembered for a while.");
        return _answers.Recent(function, _stack[start], _stack[start + 1], _stack[start + 2]);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private void Return(int value)
    {
        Learn(value);
        if (_frame == Bottom)
        {
            _result = value;
            _frame = 0;
            return;
        }
        int top = _frame - 3;
        _at = _stack[top];
        _frame = _stack[top + 1];
        _stack[top] = value;
        _top = top + 1;
    }

    /// <summary>Remembers what the function of this frame gives.</summary>
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private void Learn(int value)
    {
        int function = _stack[_frame - 1];
        int remembered = _remembered[function];
        if (remembered == 1) _answers.Learn(function, _stack, _frame, _counts[function], value);
        else if (remembered == 2 && _counts[function] == 3) _answers.LearnRecent(function, _stack[_frame], _stack[_frame + 1], _stack[_frame + 2], value);
    }

    private bool IsLess(int one, int other) => one < 0 && other < 0 ? one > other : _trees.GetNumber(one) < _trees.GetNumber(other);

    private int BeforeNumber(int value)
    {
        if (value == ~0) throw new InvalidOperationException("There is no number before zero.");
        return value < 0 ? value + 1 : _trees.Number(_trees.GetNumber(value) - 1);
    }

    private void Operate(int at)
    {
        int operation = _code[at + 1];
        int count = _code[at + 2];
        int one = GetValue(_code[at + 3]);
        if (count == 1) Push(Calculate(operation, one));
        else if (count == 2) Push(Calculate(operation, one, GetValue(_code[at + 4])));
        else throw new InvalidOperationException("No operation takes so many values.");
        _at = at + 3 + count;
    }

    private int Truth(bool truth) => _trees.Tree(truth ? 1 : 0, _stack, 0, 0);

    /// <summary>The operations on one value.</summary>
    private int Calculate(int operation, int one)
    {
        if (operation == 18) return _trees.IsNumber(one) ? ~0 : ~(_trees.Tag(one) + 1);
        if (operation == 22) return ~_trees.LooseBound(one);
        if (operation == 23) return ~_trees.FreeBound(one);
        if (operation == 24) return _trees.HasParameter(one) ? ~1 : ~0;
        BigInteger number = _trees.GetNumber(one);
        if (operation == 20) return one;
        if (operation == 17 && number.GetBitLength() <= TreeTable.SmallLimit) return number.IsZero ? ~0 : ~(int)(number.GetBitLength() - 1);
        throw new InvalidOperationException("There is no such operation on one value.");
    }

    /// <summary>The operations on two values.</summary>
    private int Calculate(int operation, int one, int other)
    {
        if (operation == 0) return Truth(_trees.AreSame(one, other));
        if (operation == 1 && one < 0 && other < 0)
        {
            int sum = ~one + ~other;
            if (sum >= 0 && sum < TreeTable.SmallLimit) return ~sum;
        }
        if (operation == 2 && one < 0 && other < 0) return one >= other ? ~0 : ~(~one - ~other);
        if (operation == 6) return Truth(IsLess(one, other));
        if (operation == 7) return Truth(!IsLess(other, one));
        if (operation == 19)
        {
            if (_trees.IsNumber(one) || other >= 0 || ~other >= _trees.Branches(one)) throw new InvalidOperationException("The tree has no such branch.");
            return _trees.Branch(one, ~other);
        }
        if (operation == 21) return LookUp(one, other);
        return _trees.Number(Calculator.Calculate(operation, _trees.GetNumber(one), _trees.GetNumber(other)));
    }

    /// <summary>The entry of a list with this key, remembered for a while.</summary>
    private int LookUp(int list, int key)
    {
        int known = _answers.Recent(LookedUp, list, key, 0);
        if (known != AnswerTable.None) return known;
        int found = Find(list, key);
        _answers.LearnRecent(LookedUp, list, key, 0, found);
        return found;
    }

    private int Find(int list, int key)
    {
        int rest = list;
        while (rest != _indexed && _trees.Tag(rest) == 1 && _trees.Branches(rest) == 2)
        {
            int item = _trees.Branch(rest, 0);
            if (_trees.AreSame(Head(Head(item)), key)) return _trees.Tree1(1, item);
            rest = _trees.Branch(rest, 1);
        }
        if (rest == _indexed)
        {
            int entry = FindEntry(key);
            return entry == 0 ? _trees.Tree(0, _stack, 0, 0) : _trees.Tree1(1, _index.Item(entry));
        }
        if (_trees.Tag(rest) != 0 || _trees.Branches(rest) != 0) throw new InvalidOperationException("This is no list.");
        return rest;
    }

    /// <summary>The newest entry of the index with this key, or zero.</summary>
    private int FindEntry(int key)
    {
        uint mark = _trees.MarkOfName(key);
        int entry = _index.First(mark);
        while (entry != 0 && !_trees.AreSame(_index.Key(entry), key)) entry = _index.Next(entry, mark);
        return entry;
    }

    /// <summary>From now on a search in this list takes no longer than in a short one. The list is the empty one, or it has the list of the last time as its end. If not, nothing changes.</summary>
    public void Index(int list)
    {
        if (_indexed == AnswerTable.None)
        {
            if (_trees.Tag(list) == 0 && _trees.Branches(list) == 0) _indexed = list;
            return;
        }
        bool found = true;
        while (_indexed != list && found) found = IndexOneMore(list);
    }

    /// <summary>Finds the item that stands before the list with the index, and adds it.</summary>
    private bool IndexOneMore(int list)
    {
        int rest = list;
        while (_trees.Tag(rest) == 1 && _trees.Branches(rest) == 2)
        {
            int next = _trees.Branch(rest, 1);
            if (next == _indexed)
            {
                int item = _trees.Branch(rest, 0);
                int key = Head(Head(item));
                _index.Add(_trees.MarkOfName(key), key, item);
                _indexed = rest;
                return true;
            }
            rest = next;
        }
        return false;
    }

    private int Head(int value)
    {
        if (_trees.IsNumber(value) || _trees.Branches(value) == 0) throw new InvalidOperationException("This tree has no branches.");
        return _trees.Branch(value, 0);
    }
}
