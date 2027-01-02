// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Collections.Immutable;
using System.Linq;
using System.Reflection;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;

namespace Diesis.Proving;

/// <summary>What each instruction does with one memory.</summary>
internal sealed partial class MemoryTranslator
{
    private void FollowBlock(int block, MemoryState state, StepPlace from)
    {
        // Without a variable in memory there is no object for them, and the method is followed again at once.
        for (MemoryState? before = state.Frame is null ? null : state.Copy(); ; state = before.Copy())
        {
            try
            {
                FollowOnce(block, state, from);
                return;
            }
            catch (NeedsPlace need) when (before is not null && PutInPlace(need.Variable, before))
            {
                // The block is followed again with it, as what was written of it does not count.
            }
        }
    }

    private void FollowOnce(int block, MemoryState state, StepPlace from)
    {
        StepPlace? at = from;
        CilInstruction last = default;
        foreach (CilInstruction instruction in _blocks.Instructions(block))
        {
            last = _now = instruction;
            if (_stops.TryGetValue(instruction.Offset, out NotModeledException? why))
            {
                EndUnknown(instruction.Offset, why, 0, state, at!);
                return;
            }
            _before[instruction.Offset] = new Before(at!, state.Memory, state.Stack is [.., { Kind: StackKind.Real }], _isAskedAbout.Contains(instruction.Offset) ? state.Variables.Copy() : null);
            if (_code.Ordered.TryGetValue(instruction.Offset, out OrderedCall? ordered)) AskOrder(ordered, state, at!);
            Begin(_code.OriginOf(instruction).Method);
            if (!TryStep(instruction.Offset, () => Step(instruction, state, ref at))) return;
        }
        TryStep(last.Next, () =>
        {
            Jump(at!, _blocks.BlockAt(last.Next), state);
            return false;
        });

        // When this cannot be followed, the method does here what nobody knows, with what it had before.
        bool TryStep(int offset, Func<bool> step)
        {
            if (_ends is null) return step();
            (MemoryState before, StepPlace here) = (state.Copy(), at!);
            try
            {
                return step();
            }
            catch (NotModeledException problem)
            {
                EndUnknown(offset, problem, 0, before, here);
                return false;
            }
        }
    }

    /// <summary>Follows one instruction.</summary>
    /// <returns>Whether the block goes on behind it.</returns>
    private bool Step(CilInstruction instruction, MemoryState state, ref StepPlace? at)
    {
        switch (instruction.Operation)
        {
            case ILOpCode.Ret:
                Return(state, instruction, at!);
                return false;
            case ILOpCode.Br or ILOpCode.Br_s:
                Jump(at!, _blocks.BlockAt((int)instruction.Operand), state);
                return false;
            case ILOpCode.Switch:
                Switch(instruction, state, at!);
                return false;
            case ILOpCode.Throw:
            {
                MemorySlot thrown = Pop(state, instruction);
                if (thrown.Kind != StackKind.Object) throw Refuse("an exception that is no object", instruction);
                if (instruction.Operand != MemoryCode.IsThrownAgain)
                {
                    if (!AskForObject(thrown.Single, state, ref at)) return false;
                    // .NET puts anything else into an exception of its own, or not, as the assembly says. No C# throws such a thing.
                    CilType exception = CoreType("System.Exception");
                    if (!(thrown.Layout is { Type: var type } && IsBelow(type, exception)) && !Require(IsKind(state, thrown.Single, exception, instruction), ref at, Lost, state)) return false;
                }
                Throw(thrown.Single, Thrown(state.Memory, thrown.Single), state, at!, ExactOf(thrown.Single, state));
                return false;
            }
        }
        if (instruction.IsBranch)
        {
            if (instruction.Operation is ILOpCode.Leave or ILOpCode.Leave_s)
            {
                state.Stack.Clear();
                Jump(at!, _blocks.BlockAt((int)instruction.Operand), state);
            }
            else if (ConditionOf(instruction, state, ref at) is { } condition) Choose(condition, _blocks.BlockAt((int)instruction.Operand), _blocks.BlockAt(instruction.Next), state, at!);
            return false;
        }
        _taken.Clear();
        Execute(instruction, state, ref at);
        if (_taken.Count > 0 && !KeepsHere(instruction, state)) state.Forget([.. _taken]);
        return at is not null;
    }

    /// <summary>The arrays among <see cref="MemoryState.Filled"/> that the instruction has taken from the stack.</summary>
    private readonly HashSet<ModelValue> _taken = [];

    /// <summary>Whether an instruction gives what it takes from the stack to nobody else. One that writes into an array says itself what it does.</summary>
    private bool KeepsHere(CilInstruction instruction, MemoryState state) => instruction.Operation switch
    {
        ILOpCode.Pop or ILOpCode.Ldlen or ILOpCode.Ldelem_ref or (>= ILOpCode.Stelem_i and <= ILOpCode.Stelem_ref) or ILOpCode.Stelem => true,
        // For an object these are questions.
        ILOpCode.Ckfinite => true,
        // A variable that stands in memory can be read and written by others.
        ILOpCode.Stloc => state.Variables[(int)instruction.Operand] is { } held && _taken.All(held.Leaves.Contains),
        _ => false,
    };

    private void Return(MemoryState state, CilInstruction instruction, StepPlace at)
    {
        ModelValue? value = null;
        MemorySlot? given = null;
        if (!_returns.Type.Is(PrimitiveTypeCode.Void))
        {
            StepPlace? there = at;
            if (For(_returns, Pop(state, instruction), state, ref there) is not { } returned) return;
            at = there!;
            if (MemoryCode.MakesText(_method) && returned.Kind == StackKind.Object) FinishText(returned.Single, state);
            if (Holds) returned = Released(returned, null, state.Memory, state);
            if (_returns.Leaves.Length > 0) value = _values.Tuple([.. Written(Narrow(returned, _returns, instruction), state, instruction)]);
            PassOn(returned, _returns);
            given = returned;
        }
        if (state.Stack.Count > 0) throw Refuse("values that are left on the stack", instruction);
        LeaveOwnLock(state, ref at);
        ModelValue end = _values.EndValue(_result, value, WithoutFrame(state.Memory, state));
        if (given is not null) NoteSeen(end, given, state);
        at.Step = new ReturnStep(end);
    }

    /// <summary>The parts of a value that goes to somebody else. A part that .NET has not cleared and nobody has written is whatever was there, and the variable with it gets a place in memory.</summary>
    private ModelValue[] Written(ModelValue?[] leaves, MemoryState state, CilInstruction instruction)
        => !leaves.Contains(null) ? [.. AsObjects(leaves, state).Select(static l => l!)] : throw (WithoutValue(state, leaves) is { } variable ? new NeedsPlace(variable) : Refuse("a struct with a field that is read before it is written", instruction));

    /// <summary>A variable that has a part without a value: the one with the same parts, or else any. Null when there is none.</summary>
    private static int? WithoutValue(MemoryState state, ModelValue?[]? same = null)
    {
        int? found = null;
        for (int i = 0; i < state.Variables.Length; i++)
        {
            if (state.Variables[i] is not { Variable: null } variable || !variable.Leaves.Contains(null)) continue;
            if (same is not null && variable.Leaves.AsSpan().SequenceEqual(same)) return i;
            found ??= i;
        }
        return found;
    }

    private void Switch(CilInstruction instruction, MemoryState state, StepPlace at)
    {
        MemorySlot by = NumberOfEnum(Pop(state, instruction), StackKind.Int32, state, instruction);
        if (by.Kind != StackKind.Int32) throw Refuse("a switch over something that is no int", instruction);
        for (int i = 0; i < instruction.Targets.Length; i++)
        {
            ModelValue isOne = Known(_values.Equal(by.Single, _values.Literal(32, (ulong)i)), at);
            int target = _blocks.BlockAt(instruction.Targets[i]);
            if (isOne == _values.False) continue;
            if (isOne == _values.True)
            {
                Jump(at, target, state);
                return;
            }
            StepPlace first = at.Below(), second = at.Below();
            at.Step = new ChoiceStep(isOne, first, second);
            Jump(first, target, state);
            at = second;
        }
        Jump(at, _blocks.BlockAt(instruction.Next), state);
    }

    // ---- the stack ------------------------------------------------------------------------

    private MemorySlot Pop(MemoryState state, CilInstruction instruction)
    {
        if (state.Stack.Count == 0) throw Refuse("an empty stack", instruction);
        MemorySlot value = state.Stack[^1];
        state.Stack.RemoveAt(state.Stack.Count - 1);
        if (!state.Filled.IsEmpty) _taken.UnionWith(value.Leaves.OfType<ModelValue>().Where(state.Filled.ContainsKey));
        return value;
    }

    private static void Push(MemoryState state, MemorySlot value) => state.Stack.Add(value);

    private static void Push(MemoryState state, StackKind kind, ModelValue value) => state.Stack.Add(new MemorySlot(kind, [value]));

    private void PushBool(MemoryState state, ModelValue condition) => Push(state, StackKind.Int32, _values.FromBool(condition));

    private static void PushObject(MemoryState state, ModelValue number) => Push(state, StackKind.Object, number);

    private ModelValue PopObject(MemoryState state, CilInstruction instruction)
        => Pop(state, instruction) is { Kind: StackKind.Object } value ? value.Single : throw Refuse("a value that is no object where one has to be", instruction);

    private MemorySlot PopPlace(MemoryState state, CilInstruction instruction)
    {
        MemorySlot value = Pop(state, instruction);
        return value.Kind == StackKind.Place ? value : value.Kind == StackKind.Native ? PointerTo(value.Single, state) : throw Refuse("a value that is no reference where one has to be", instruction);
    }

    private static bool IsWhole(StackKind kind) => kind is StackKind.Int32 or StackKind.Int64 or StackKind.Native;

    // ---- questions ------------------------------------------------------------------------

    /// <returns>Null when the way ends here.</returns>
    private ModelValue? ConditionOf(CilInstruction instruction, MemoryState state, ref StepPlace? at)
    {
        switch (instruction.Operation)
        {
            case ILOpCode.Brtrue or ILOpCode.Brtrue_s or ILOpCode.Brfalse or ILOpCode.Brfalse_s:
                if (Sure(NumberOfEnum(Pop(state, instruction), StackKind.Int64, state, instruction), state, ref at) is not { } tested) return null;
                return instruction.Operation is ILOpCode.Brtrue or ILOpCode.Brtrue_s ? IsNotZero(tested, instruction) : _values.Not(IsNotZero(tested, instruction));
        }
        (ILOpCode question, bool negated) = instruction.Operation switch
        {
            ILOpCode.Beq or ILOpCode.Beq_s => (ILOpCode.Ceq, false),
            ILOpCode.Bne_un or ILOpCode.Bne_un_s => (ILOpCode.Ceq, true),
            ILOpCode.Blt or ILOpCode.Blt_s => (ILOpCode.Clt, false),
            ILOpCode.Blt_un or ILOpCode.Blt_un_s => (ILOpCode.Clt_un, false),
            ILOpCode.Bgt or ILOpCode.Bgt_s => (ILOpCode.Cgt, false),
            ILOpCode.Bgt_un or ILOpCode.Bgt_un_s => (ILOpCode.Cgt_un, false),
            ILOpCode.Bge or ILOpCode.Bge_s => (ILOpCode.Clt, true),
            ILOpCode.Bge_un or ILOpCode.Bge_un_s => (ILOpCode.Clt_un, true),
            ILOpCode.Ble or ILOpCode.Ble_s => (ILOpCode.Cgt, true),
            ILOpCode.Ble_un or ILOpCode.Ble_un_s => (ILOpCode.Cgt_un, true),
            _ => throw Refuse($"the instruction {instruction.Name}", instruction),
        };
        MemorySlot b = Pop(state, instruction), a = Pop(state, instruction);
        // "Not less" is true of a value that is no number, and "greater or equal" is not. So with real numbers the opposite of one question is the other one of its pair.
        if (negated && a.Kind == StackKind.Real)
        {
            question = question switch
            {
                ILOpCode.Clt => ILOpCode.Clt_un,
                ILOpCode.Clt_un => ILOpCode.Clt,
                ILOpCode.Cgt => ILOpCode.Cgt_un,
                ILOpCode.Cgt_un => ILOpCode.Cgt,
                _ => question,
            };
        }
        return Compare(question, a, b, instruction, state, ref at) is not { } answer ? null : negated ? _values.Not(answer) : answer;
    }

    private ModelValue IsNotZero(MemorySlot value, CilInstruction instruction)
    {
        // A variable of the method has a place, and so has everything that `ldflda` and `ldelema` give.
        if (value.Variable is not null) return _values.True;
        if (value.Kind == StackKind.Object) return IsNew(value.Single) ? _values.True : _values.Not(_values.Equal(value.Single, Number(0)));
        if (value.Kind == StackKind.Place) return _values.Not(IsNullPlace(value));
        if (!IsWhole(value.Kind)) throw Refuse(value.Kind == StackKind.Known ? KnownText(value) : "a test of a struct", instruction);
        return _values.AsBool(value.Single) ?? _values.Not(_values.Equal(value.Single, _values.Literal(value.Single.Type.Width, 0)));
    }

    /// <summary>Whether a reference is the null of a pointer or of <c>Unsafe.NullRef</c>. An object with the number 0 has no places, so an offset from it is no null.</summary>
    private ModelValue IsNullPlace(MemorySlot place)
        => IsNew(place.Leaves[0]!) ? _values.False : _values.And(_values.Equal(place.Leaves[0]!, Number(0)), _values.And(EqualCells(place.Leaves[1]!, Number(0)), _values.Equal(place.Leaves[2]!, Number(0))));

    private ModelValue EqualCells(ModelValue a, ModelValue b) => IsNumber(a) && IsNumber(b) ? _values.Bool(a.Literal == b.Literal) : _values.Equal(a, b);

    private static bool IsNumber(ModelValue value) => value.Operation is ModelOperation.Literal or ModelOperation.CellNumber;

    /// <returns>Null when the way ends here.</returns>
    private ModelValue? Compare(ILOpCode question, MemorySlot a, MemorySlot b, CilInstruction instruction, MemoryState state, ref StepPlace? at, CilType? of = null)
    {
        // Two pointers that were made from numbers are as these numbers are. Where they lead is no matter.
        if (question is ILOpCode.Ceq or ILOpCode.Clt_un or ILOpCode.Cgt_un && IsPointer(a) && IsPointer(b) && NumberOf(a) is { } one && NumberOf(b) is { } other)
            return question == ILOpCode.Ceq ? _values.Equal(one, other) : question == ILOpCode.Clt_un ? UnsignedLess(one, other) : UnsignedLess(other, one);
        if (Sure(a, state, ref at) is not { } sureA || Sure(b, state, ref at) is not { } sureB) return null;
        // Two numbers of one enum are as far apart as they are with 64 bits.
        (a, b) = (NumberOfEnum(sureA, sureB.Kind, state, instruction), NumberOfEnum(sureB, sureA.Kind, state, instruction));
        if (a.Kind == StackKind.Known || b.Kind == StackKind.Known)
        {
            throw Refuse(KnownText(a.Kind == StackKind.Known ? a : b), instruction);
        }
        if (a.Kind == StackKind.Object && b.Kind == StackKind.Object)
        {
            // "Greater than null" is how the compiler asks whether there is an object.
            if (question == ILOpCode.Cgt_un && b.Single.IsLiteral && b.Single.Literal == 0) return IsNotZero(a, instruction);
            if (question != ILOpCode.Ceq) throw Refuse("a comparison of objects", instruction);
            return IsOneObject(a.Single, b.Single);
        }
        if (a.Kind == StackKind.Place && b.Kind == StackKind.Place) return ComparePlaces(question, a, b, instruction, state, at, of);
        if (a.Kind == StackKind.Place && b.Kind != StackKind.Place && IsWhole(b.Kind) && b.Single.IsLiteral && b.Single.Literal == 0)
        {
            if (question == ILOpCode.Ceq) return _values.Not(IsNotZero(a, instruction));
            if (question == ILOpCode.Cgt_un) return IsNotZero(a, instruction);
        }
        if (a.Kind == StackKind.Real && b.Kind == StackKind.Real && a.Single.Type == b.Single.Type) return CompareReals(question, a.Single, b.Single);
        // A pointer and a number.
        if (AsNumber(a, state, ref at) is not { } numberA || AsNumber(b, state, ref at) is not { } numberB) return null;
        (a, b) = (numberA, numberB);
        if (!IsWhole(a.Kind) || !IsWhole(b.Kind)) throw Refuse("a comparison of values of different types", instruction);
        (ModelValue first, ModelValue second, _) = Pair(a, b, instruction);
        switch (question)
        {
            case ILOpCode.Ceq:
                return !(first.IsLiteral && second.IsLiteral) && _values.AsBool(first) is { } p && _values.AsBool(second) is { } q ? _values.Equal(p, q) : _values.Equal(first, second);
            case ILOpCode.Clt:
                return Less(ModelOperation.SignedLess, first, second);
            case ILOpCode.Cgt:
                return Less(ModelOperation.SignedLess, second, first);
            case ILOpCode.Clt_un:
                return UnsignedLess(first, second);
            default:
                return UnsignedLess(second, first);
        }
    }

    private ModelValue UnsignedLess(ModelValue x, ModelValue y)
        => x.IsLiteral && x.Literal == 0 ? _values.AsBool(y) ?? _values.Not(_values.Equal(y, _values.Literal(y.Type.Width, 0)))
            : y.IsLiteral && y.Literal == 0 ? _values.False : Less(ModelOperation.UnsignedLess, x, y);

    /// <summary>Which of two numbers is less. Of two known ones it is known.</summary>
    private ModelValue Less(ModelOperation operation, ModelValue a, ModelValue b)
    {
        if (!a.IsLiteral || !b.IsLiteral) return a == b ? _values.False : _values.Compare(operation, a, b);
        int up = 128 - a.Type.Width;
        return _values.Bool(operation == ModelOperation.UnsignedLess ? a.Literal < b.Literal : (Int128)(a.Literal << up) < (Int128)(b.Literal << up));
    }

    private ModelValue CompareReals(ILOpCode question, ModelValue a, ModelValue b)
    {
        ModelValue unordered = _values.Calculate(RealFunction.Of(a.Type, "unordered"), a, b);
        return question switch
        {
            ILOpCode.Ceq => _values.Calculate(RealFunction.Of(a.Type, "eq"), a, b),
            ILOpCode.Clt => _values.Calculate(RealFunction.Of(a.Type, "lt"), a, b),
            ILOpCode.Cgt => _values.Calculate(RealFunction.Of(a.Type, "lt"), b, a),
            ILOpCode.Clt_un => _values.Or(_values.Calculate(RealFunction.Of(a.Type, "lt"), a, b), unordered),
            _ => _values.Or(_values.Calculate(RealFunction.Of(a.Type, "lt"), b, a), unordered),
        };
    }

    /// <summary>
    /// Two references. Those to one cell are as far apart as their offsets say. For others .NET compares two addresses, and nobody knows these: the collector moves objects, and behind the end of one the next can begin.
    /// </summary>
    /// <param name="question">The instruction.</param>
    /// <param name="a">The first one.</param>
    /// <param name="b">The second one.</param>
    /// <param name="instruction">Who asks.</param>
    /// <param name="state">The state before, and then the one after it.</param>
    /// <param name="at">The place in the model.</param>
    /// <param name="of">What they lead to, when the code says it.</param>
    private ModelValue? ComparePlaces(ILOpCode question, MemorySlot a, MemorySlot b, CilInstruction instruction, MemoryState state, StepPlace? at, CilType? of)
    {
        if (IsStructBesideField(a, b, state)) throw Refuse("whether a struct and one of its fields stand at the same place", instruction);
        if (a.Variable is { } x && b.Variable is { } y && question == ILOpCode.Ceq && a.Variable.Layout.Leaves.Length > 0 && b.Variable.Layout.Leaves.Length > 0)
            return _values.Bool(x.Variable == y.Variable && x.First == y.First);
        if ((a.Variable ?? b.Variable) is { } variable) throw new NeedsPlace(variable.Variable);
        if (question is not (ILOpCode.Ceq or ILOpCode.Clt_un or ILOpCode.Cgt_un)) throw Refuse("a comparison of references with a sign", instruction);
        if (question == ILOpCode.Cgt_un) (a, b) = (b, a);
        if (question == ILOpCode.Ceq && IsNull(a)) return IsNullPlace(b);
        if (question == ILOpCode.Ceq && IsNull(b)) return IsNullPlace(a);
        ModelValue known = question == ILOpCode.Ceq ? _values.Equal(a.Leaves[2]!, b.Leaves[2]!) : UnsignedLess(a.Leaves[2]!, b.Leaves[2]!);
        ModelValue isKnown = InOneCell(a, b, at);
        if (isKnown == _values.True) return known;
        if (question != ILOpCode.Ceq && of is not null && ArrayOfObjects(of, instruction) is { } array)
            (isKnown, known) = (InOneArray(a, b, array, isKnown, state), _values.Select(EqualCells(a.Leaves[1]!, b.Leaves[1]!), known, UnsignedLess(a.Leaves[1]!, b.Leaves[1]!)));
        (ModelValue first, ModelValue second) = (AddressIn(state, a), AddressIn(state, b));
        // Two values that are there are two, wherever the collector has put them.
        ModelValue others = question == ILOpCode.Ceq ? _values.And(_values.Not(_values.And(IsThere(a), IsThere(b))), _values.Equal(first, second)) : UnsignedLess(first, second);
        state.Memory = Of("askUnless", state.Memory, isKnown);
        return _values.Select(isKnown, known, others);

        ModelValue IsThere(MemorySlot place) => (of is null ? place.Safe ?? place.Slot : LayoutOf(of, instruction))?.Cells switch
        {
            null => _values.Or(IsByte(place), HoldsReference(state, place)),
            [MemoryLayout.ObjectCell, ..] => Of("holdsObject", WithoutNumbers(state.Memory), place.Leaves[0]!, place.Leaves[1]!, place.Leaves[2]!),
            [MemoryLayout.PlaceCell, ..] => Of("holdsPlace", WithoutNumbers(state.Memory), place.Leaves[0]!, place.Leaves[1]!, place.Leaves[2]!),
            _ => IsByte(place),
        };

        ModelValue IsByte(MemorySlot place) => Of("holds", WithoutNumbers(state.Memory), place.Leaves[0]!, place.Leaves[1]!, place.Leaves[2]!, Number(1));
    }

    /// <summary>
    /// Whether one reference may come from a struct, and the other one from a field of it. In a variable, .NET can keep the fields of a struct apart, and a new array or object can be one. So two references into one object are compared only when
    /// both are known to lead to the same kind of thing, or when nothing says that they lead into a struct.
    /// </summary>
    private bool IsStructBesideField(MemorySlot a, MemorySlot b, MemoryState state)
    {
        if (a.Variable is { } x && b.Variable is { } y) return x.Variable == y.Variable && x.First == y.First && !MemoryLayouts.StandAlike(x.Layout, y.Layout);
        if (a.Variable is not null || b.Variable is not null || a.Leaves[0] != b.Leaves[0]) return false;
        if (a.Leaves[2] is { IsLiteral: true } first && b.Leaves[2] is { IsLiteral: true } second && first.Literal != second.Literal) return false;
        if (a.Safe is { } one && b.Safe is { } other) return !MemoryLayouts.StandAlike(one, other);
        return IsInStruct(a, state) || IsInStruct(b, state);
    }

    /// <summary>Whether a place is in a variable of the method, or may be, that is a struct with fields of its own.</summary>
    private bool IsInStruct(MemorySlot place, MemoryState state)
    {
        if (place.Leaves[0] != state.Frame) return false;
        if (!IsNumber(place.Leaves[1]!)) return true;
        int cell = (int)place.Leaves[1]!.Literal;
        return _homes.Any(h => !_rows.ContainsKey(h.Key) && h.Value <= cell && cell < h.Value + LayoutOf(h.Key).Cells.Length && LayoutOf(h.Key) is { IsStruct: true, Times: null });
    }

    /// <summary>The type of an array when each of its elements is one cell with an object. Such elements stand one behind the other, so the order of the cells is that of the addresses.</summary>
    /// <returns>Null for elements of another kind.</returns>
    private ModelValue? ArrayOfObjects(CilType element, CilInstruction instruction)
        => LayoutOf(element, instruction) is { IsBytes: false, Cells: [MemoryLayout.ObjectCell] } ? NameIn(_method.Assembly.Types.GetSZArrayType(element), instruction) : null;

    /// <summary>Whether two references lead into one cell, or both to elements of one array of this type or right behind the last one.</summary>
    private ModelValue InOneArray(MemorySlot a, MemorySlot b, ModelValue array, ModelValue inOneCell, MemoryState state)
    {
        ModelValue memory = WithoutWrites(state.Memory);
        return _values.Or(inOneCell, _values.And(_values.Equal(a.Leaves[0]!, b.Leaves[0]!), _values.And(IsElement(a), IsElement(b))));

        ModelValue IsElement(MemorySlot place) => HoldsElements(memory, place.Leaves[0]!, array, place.Leaves[1]!, place.Leaves[2]!, Number(0), null);
    }

    /// <summary>Whether an object, or a reference, stands in a place.</summary>
    private ModelValue HoldsReference(MemoryState state, MemorySlot place)
    {
        ModelValue memory = WithoutNumbers(state.Memory);
        return _values.Or(Of("holdsObject", memory, place.Leaves[0]!, place.Leaves[1]!, place.Leaves[2]!), Of("holdsPlace", memory, place.Leaves[0]!, place.Leaves[1]!, place.Leaves[2]!));
    }

    /// <summary>Whether two references lead into one cell, as far as it is known at a place of the model.</summary>
    private ModelValue InOneCell(MemorySlot a, MemorySlot b, StepPlace? at)
    {
        ModelValue isOne = _values.And(_values.Equal(a.Leaves[0]!, b.Leaves[0]!), EqualCells(a.Leaves[1]!, b.Leaves[1]!));
        return at is null ? isOne : Known(isOne, at);
    }

    /// <summary>Two numbers for one calculation. With an <c>int</c> and a native number, the first is made longer.</summary>
    private (ModelValue A, ModelValue B, StackKind Kind) Pair(MemorySlot a, MemorySlot b, CilInstruction instruction)
    {
        if (!IsWhole(a.Kind) || !IsWhole(b.Kind)) throw Refuse("arithmetic with something that is no number", instruction);
        if (a.Kind == StackKind.Native && b.Kind == StackKind.Int32) return (a.Single, _values.Resize(b.Single, 64, signed: true), StackKind.Native);
        if (b.Kind == StackKind.Native && a.Kind == StackKind.Int32) return (_values.Resize(a.Single, 64, signed: true), b.Single, StackKind.Native);
        if (a.Single.Type != b.Single.Type) throw Refuse("arithmetic with numbers of two sizes", instruction);
        return (a.Single, b.Single, a.Kind == StackKind.Native || b.Kind == StackKind.Native ? StackKind.Native : a.Kind);
    }

    // ---- fields and types -----------------------------------------------------------------

    private CilType TypeAt(CilInstruction instruction)
    {
        if (_code.TypeAt(instruction) is { } known) return known;
        CodeOrigin origin = _code.OriginOf(instruction);
        try
        {
            return CodeTypes.AsInSignature(CilMethod.TypeAt(origin.Method.Assembly, CilStack.TokenOf(instruction), origin.Method.Context));
        }
        catch (Exception problem) when (problem is NotModeledException or BadImageFormatException)
        {
            throw Refuse(problem is NotModeledException refused ? refused.Construct : "a damaged token", instruction);
        }
    }

    private MemoryLayout LayoutOf(CilType type, CilInstruction instruction)
    {
        try
        {
            return _layouts.Of(type);
        }
        catch (NotModeledException problem) when (problem.Method is null)
        {
            throw Refuse(problem.Construct, instruction);
        }
    }

    /// <summary>The field that an instruction names, the type that it stands in, and whether it is one for all objects.</summary>
    private (CilType Owner, CodeAssembly Assembly, FieldDefinitionHandle Handle, FieldDefinition Definition) FieldAt(CilInstruction instruction)
    {
        CodeOrigin origin = _code.OriginOf(instruction);
        CodeAssembly from = origin.Method.Assembly;
        try
        {
            EntityHandle token = CilStack.TokenOf(instruction);
            (CodeAssembly assembly, FieldDefinitionHandle handle) = CodeTypes.FieldOf(from, token);
            FieldDefinition definition = assembly.Metadata.GetFieldDefinition(handle);
            CilType owner = token.Kind == HandleKind.MemberReference
                ? CodeTypes.AsInSignature(CilMethod.TypeAt(from, from.Metadata.GetMemberReference((MemberReferenceHandle)token).Parent, origin.Method.Context))
                : CodeTypes.AsInSignature(from.Types.GetTypeFromDefinition(from.Metadata, definition.GetDeclaringType(), 0));
            return (owner, assembly, handle, definition);
        }
        catch (Exception problem) when (problem is NotModeledException { Method: null } or BadImageFormatException)
        {
            throw Refuse(problem is NotModeledException refused ? refused.Construct : "a damaged token", instruction);
        }
    }

    private MemoryField FieldIn(MemoryLayout layout, CodeAssembly assembly, FieldDefinitionHandle handle, CilInstruction instruction)
        => assembly.IsMissing && instruction.Operation is ILOpCode.Stfld or ILOpCode.Stsfld or ILOpCode.Ldflda or ILOpCode.Ldsflda && assembly.Library.HasTwoNames(assembly.Metadata.GetString(assembly.Metadata.GetFieldDefinition(handle).Name))
                ? throw Refuse("a write to a field of a library whose file is not there, which another of its classes can have as well", instruction)
            : layout.Fields.TryGetValue((assembly, handle), out MemoryField? field) ? field : throw Refuse($"the field {assembly.Metadata.GetString(assembly.Metadata.GetFieldDefinition(handle).Name)} of another type", instruction);

    /// <summary>The place of a field.</summary>
    /// <returns>Null when the way ends here.</returns>
    private MemorySlot? PlaceOfField(MemorySlot of, CilInstruction instruction, MemoryState state, ref StepPlace? at)
    {
        (CilType owner, CodeAssembly assembly, FieldDefinitionHandle handle, FieldDefinition definition) = FieldAt(instruction);
        if ((definition.Attributes & FieldAttributes.Static) != 0) return PlaceOfStatic(owner, assembly, handle, instruction, state);
        if (of.Kind == StackKind.Object && owner.Is(PrimitiveTypeCode.String) && assembly.Metadata.StringComparer.Equals(definition.Name, "_firstChar"))
        {
            // Behind the last character stands a zero, so there is always one to read.
            return AskForObject(of.Single, state, ref at) ? PlaceAt(of.Single, Number(0), Number(0), FieldLayout(instruction)) : null;
        }
        if (of.Kind == StackKind.Object)
        {
            MemoryLayout all = ObjectLayout(owner, instruction);
            MemoryField field = FieldIn(all, assembly, handle, instruction);
            if (!AskForObject(of.Single, state, ref at)) return null;
            MemorySlot there = PlaceAt(of.Single, IsText(assembly, definition.GetDeclaringType()) ? Number(0) : _values.CellNumber(all.Begin + (ulong)field.Cell, field.Name), Number((ulong)field.Offset), field.Layout) with { IsInObject = true };
            if (field.IsShared) return AsField(there, field, instruction, state, ref at);
            // What .NET writes into an exception is not in the code, so nobody knows whether something is known about it.
            return !IsWrittenByRuntime(assembly, definition.GetDeclaringType()) || KnowField(of.Single, there, field, instruction, state) ? there : there with { Safe = null };
        }
        if (of.Kind == StackKind.Native) of = PointerTo(of.Single, state);
        if (of.Kind != StackKind.Place) throw Refuse("a field of something that has none", instruction);
        MemoryField inside = FieldIn(LayoutOf(owner, instruction), assembly, handle, instruction);
        if (of.Variable is { } variable)
        {
            if (!variable.Layout.BeginsWith(LayoutOf(owner, instruction), 0) || LayoutOf(owner, instruction).IsRaw || inside.IsShared) throw new NeedsPlace(variable.Variable);
            return new MemorySlot(StackKind.Place, []) { Variable = new VariablePlace(variable.Variable, variable.First + inside.First, inside.Layout) };
        }
        // .NET asks for null before it reads a field through a reference, and C# has no such null but by Unsafe. Nothing stands there, so that is lost.
        MemoryLayout? safe = of.Safe is { } known && Covers(known, LayoutOf(owner, instruction)) ? inside.Layout : null;
        MemorySlot place = PlaceAt(of.Leaves[0]!, inside.Cell == 0 ? of.Leaves[1]! : CellAfter(of.Leaves[1]!, inside.Cell, inside.Name), Plus(of.Leaves[2]!, Number((ulong)inside.Offset)), safe) with
        {
            // Fields that lie over each other can do so in part.
            IsInObject = of.IsInObject,
            IsSlotGiven = of.IsSlotGiven,
            Slot = of.Slot is { IsRaw: false } whole && whole == LayoutOf(owner, instruction) ? inside.Layout : null,
            Moved = of.Moved is { } moved ? moved with { Beyond = moved.Beyond + (moved.Array is null ? inside.Offset : inside.Cell) } : null,
        };
        return AsField(place, inside, instruction, state, ref at);
    }

    /// <summary>The place of a field that another one can share with it, once the objects there are of its types. Null when the way ends here.</summary>
    private MemorySlot? AsField(MemorySlot place, MemoryField field, CilInstruction instruction, MemoryState state, ref StepPlace? at)
    {
        // To write to it is right in any case.
        if (!field.IsShared || instruction.Operation == ILOpCode.Stfld) return place;
        ModelValue?[] now = Read(state, place, field.Layout, ref at);
        return at is not null && AskForTypes(now, field.Layout, instruction, state, ref at) ? place : null;
    }

    /// <summary>Asks whether the objects in a value are of the types that they have in it. .NET does not look, and what it does with an object of another type nobody says.</summary>
    /// <returns>False when the way ends here.</returns>
    private bool AskForTypes(ModelValue?[] leaves, MemoryLayout layout, CilInstruction instruction, MemoryState state, ref StepPlace? at)
    {
        if (layout.IsObject)
        {
            if (leaves[0] is not { } number) throw Refuse("a variable that is read before it is written", instruction);
            return Require(_values.Or(IsNull(number), IsKind(state, number, layout.Type, instruction)), ref at, Lost, state);
        }
        if (layout.Times is { } times)
        {
            MemoryLayout one = layout.First!;
            for (int i = 0; i < times && one.Cells.Contains(MemoryLayout.ObjectCell); i++)
                if (!AskForTypes(leaves[(i * one.Leaves.Length)..((i + 1) * one.Leaves.Length)], one, instruction, state, ref at)) return false;
            return true;
        }
        foreach (MemoryField field in layout.Fields.Values)
        {
            if (field.Layout.Cells.Contains(MemoryLayout.ObjectCell) && !AskForTypes(leaves[field.First..(field.First + field.Layout.Leaves.Length)], field.Layout, instruction, state, ref at)) return false;
        }
        return true;
    }

    private MemoryLayout ObjectLayout(CilType type, CilInstruction instruction)
    {
        try
        {
            return _layouts.OfObject(type);
        }
        catch (NotModeledException problem) when (problem.Method is null)
        {
            throw Refuse(problem.Construct, instruction);
        }
    }

    /// <summary>Whether the runtime itself makes objects of a class, or writes to them: the exceptions of .NET.</summary>
    private static bool IsWrittenByRuntime(CodeAssembly assembly, TypeDefinitionHandle type)
    {
        if (!assembly.IsPartOfDotnet) return false;
        for (int i = 0; i < 100; i++)
        {
            if (assembly.NameOf(type) == "System.Exception") return true;
            EntityHandle below = assembly.Metadata.GetTypeDefinition(type).BaseType;
            if (below.IsNil || below.Kind == HandleKind.TypeSpecification) return false;
            (assembly, type) = assembly.Resolve(below);
        }
        return false;
    }

    private MemorySlot PlaceOfStatic(CilType owner, CodeAssembly assembly, FieldDefinitionHandle handle, CilInstruction instruction, MemoryState state)
    {
        if ((assembly.Metadata.GetFieldDefinition(handle).Attributes & FieldAttributes.HasFieldRVA) != 0) return PlaceOfData(assembly, handle, instruction, state, out _);
        MemoryLayout statics;
        try
        {
            statics = _layouts.OfStatics(owner);
        }
        catch (NotModeledException problem) when (problem.Method is null)
        {
            throw Refuse(problem.Construct, instruction);
        }
        MemoryField field = FieldIn(statics, assembly, handle, instruction);
        Start(assembly, assembly.Metadata.GetFieldDefinition(handle).GetDeclaringType(), owner);
        // A field of a thread is another one in each. The model is about one thread, and that has one.
        bool isOfThread = assembly.HasAttribute(assembly.Metadata.GetFieldDefinition(handle).GetCustomAttributes(), "System.ThreadStaticAttribute");
        ModelValue name = isOfThread ? _values.Joined(NameIn(owner, instruction), Constant(" (of a thread)")) : NameIn(owner, instruction);
        return PlaceAt(_values.Calculate(RealFunction.Named("Dotnet.staticsOf"), name), _values.CellNumber((ulong)field.Cell, field.Name), Number(0), field.Layout) with { IsInObject = true };
    }

    private void LoadField(CilInstruction instruction, MemoryState state, ref StepPlace? at)
    {
        MemorySlot of = Pop(state, instruction);
        if (of.Known is LargeValue large)
        {
            // It is read where the value stood, in the memory of that time.
            ModelValue now = state.Memory;
            state.GoOnWith(large.Memory);
            if (PlaceOfField(large.Place, instruction, state, ref at) is { } part) Load(part, FieldLayout(instruction), instruction, state, ref at);
            if (state.Memory != large.Memory) throw Refuse(KnownText(of), instruction);
            state.GoOnWith(now);
            return;
        }
        if (of.Kind == StackKind.Struct)
        {
            (CilType owner, CodeAssembly assembly, FieldDefinitionHandle handle, _) = FieldAt(instruction);
            MemoryLayout layout = LayoutOf(owner, instruction);
            MemoryField field = FieldIn(layout, assembly, handle, instruction);
            if (!of.Layout!.BeginsWith(layout, 0)) throw Refuse("a field of another struct", instruction);
            ModelValue?[] parts = layout.IsRaw ? PartsOf(of, layout, field, instruction) : of.Leaves[field.First..(field.First + field.Layout.Leaves.Length)];
            if (!field.IsShared || AskForTypes(parts, field.Layout, instruction, state, ref at)) Push(state, OnStack(field.Layout, parts, instruction) with { Source = layout.IsRaw && of.Source != ValueSource.Own ? null : PartOf(of.Source, layout, field.First, field.Layout) });
            return;
        }
        if (of.Kind == StackKind.Object && FieldAt(instruction) is var (text, home, _, length) && text.Is(PrimitiveTypeCode.String) && home.Metadata.StringComparer.Equals(length.Name, "_stringLength"))
        {
            if (AskForObject(of.Single, state, ref at)) Push(state, StackKind.Int32, LengthOf(state, of.Single));
            return;
        }
        if (PlaceOfField(of, instruction, state, ref at) is not { } place) return;
        Load(place, FieldLayout(instruction), instruction, state, ref at);
    }

    /// <summary>Notes the class of the object that was read from a field just now.</summary>
    private void NoteClassOfField(CilInstruction instruction, MemoryState state)
    {
        if (state.Stack is not [.., { Kind: StackKind.Object, Leaves: [{ } number] }]) return;
        (CilType owner, CodeAssembly assembly, FieldDefinitionHandle handle, _) = FieldAt(instruction);
        _notes.Add(number, AccessBy(instruction, FieldLayout(instruction), 0));
        ClassesGiven.Answer answer = assembly.Library.ClassesGiven.In(assembly, handle, owner.Arguments);
        NoteClass(number, answer, [], state);
        NoteSealed(state.Stack[^1], state);
    }

    private static bool IsText(CodeAssembly assembly, TypeDefinitionHandle type) => assembly.Name == "System.Private.CoreLib" && assembly.NameOf(type) == "System.String";

    /// <summary>What a field has in it.</summary>
    private MemoryLayout FieldLayout(CilInstruction instruction)
    {
        (CilType owner, CodeAssembly assembly, FieldDefinitionHandle handle, FieldDefinition definition) = FieldAt(instruction);
        return LayoutOf(definition.DecodeSignature(assembly.Types, new CilContext(owner.Arguments, [])), instruction);
    }

    private void Load(MemorySlot place, MemoryLayout layout, CilInstruction instruction, MemoryState state, ref StepPlace? at)
    {
        if (instruction.Operation == ILOpCode.Ldind_u1 && _code.Instructions.Exists(i => i.Offset == instruction.Next && i.Operation == ILOpCode.Pop))
        {
            // Nobody uses the byte. The compiler only asks in this way whether a reference leads anywhere, and it can lead to an object as well.
            if (place.Variable is null && place.Safe is null)
            {
                if (!Require(_values.Or(Inside(state.Memory, place, layout), HoldsReference(state, place)), ref at, Lost, state)) return;
            }
            Push(state, OnStack(layout, Zeros(layout), instruction));
            return;
        }
        if (instruction.Operation != ILOpCode.Ldloc) AskForNoHandler(layout, instruction);
        if (!layout.HasLeaves)
        {
            if (place.Variable is { } variable) throw new NeedsPlace(variable.Variable);
            if (Ask(state, place, layout, ref at)) Push(state, new MemorySlot(StackKind.Known, []) { Known = new LargeValue(state.Memory, place, layout) });
            return;
        }
        ModelValue?[] leaves = Read(state, place, layout, ref at);
        if (at is not null) Push(state, OnStack(layout, leaves, instruction) with { Source = SourceAt(state, place, layout) });
    }

    private void Store(MemorySlot place, MemoryLayout layout, MemorySlot value, CilInstruction instruction, MemoryState state, ref StepPlace? at)
    {
        if (value.Known is LargeValue large)
        {
            if (!WriteLarge(state, place, layout, large, instruction, ref at)) at = null;
            return;
        }
        if (For(layout, value, state, ref at) is not { } sure) return;
        ModelValue?[] leaves = Narrow(sure, layout, instruction);
        if (!Write(state, place, layout, leaves, value.Source, instruction, ref at)) at = null;
        else if (place.Variable is null) NoteSeen(state.Memory, value, state);
    }

    // ---- arrays ---------------------------------------------------------------------------

    /// <summary>The struct of a library whose file is not there that an array has as elements.</summary>
    private MemoryLayout? ElementOfMissing(MemorySlot array) => array.Layout?.Type is { Kind: CilTypeKind.Array, Element: { IsReference: false } of } && _layouts.Of(of) is { IsUnknown: true, IsStruct: true } missing ? missing : null;

    private ModelValue LengthOf(MemoryState state, ModelValue array) => state.Classes.GetValueOrDefault(array)?.Length ?? _lengths.GetValueOrDefault(array) ?? (KnownTextOf(array) is { } text ? _values.Literal(32, (UInt128)text.Length) : Of("length", WithoutWrites(state.Memory), array));

    /// <summary>The place of an element, after .NET has asked whether there is one.</summary>
    /// <returns>Null when the way ends here.</returns>
    private MemorySlot? PlaceOfElement(ModelValue array, MemorySlot index, MemoryLayout element, CilInstruction instruction, MemoryState state, ref StepPlace? at)
    {
        if (!IsWhole(index.Kind) || index.Kind == StackKind.Int64) throw Refuse("an index of another type", instruction);
        if (!AskForObject(array, state, ref at)) return null;
        ModelValue length = LengthOf(state, array);
        ModelValue inside = index.Kind == StackKind.Int32 ? UnsignedLess(index.Single, length) : UnsignedLess(index.Single, _values.Resize(length, 64, signed: false));
        if (!Fails(_values.Not(inside), "System.IndexOutOfRangeException", state, ref at)) return null;
        ModelValue number = _values.Resize(index.Single, 64, signed: false);
        return (element.IsBytes ? PlaceAt(array, Number(0), Times(number, (ulong)element.Size), element) : PlaceAt(array, Times(number, (ulong)element.Cells.Length), Number(0), element)) with { IsInObject = true };
    }

    /// <summary>Whether a place is known to be one for numbers, and not for a pointer.</summary>
    private bool IsForNumbers(MemorySlot place)
        => (place.Variable?.Layout ?? place.Safe ?? (place.Layout?.Type.Element is { } element && !element.Is(PrimitiveTypeCode.Void) ? _layouts.Of(element) : null)) is { IsBytes: true };

    /// <summary>The type of the elements that an instruction has in its own name.</summary>
    private MemoryLayout ElementOf(CilInstruction instruction) => _layouts.Of(_method.Assembly.Types.GetPrimitiveType(instruction.Operation switch
    {
        ILOpCode.Ldelem_i1 or ILOpCode.Ldind_i1 or ILOpCode.Stelem_i1 or ILOpCode.Stind_i1 => PrimitiveTypeCode.SByte,
        ILOpCode.Ldelem_u1 or ILOpCode.Ldind_u1 => PrimitiveTypeCode.Byte,
        ILOpCode.Ldelem_i2 or ILOpCode.Ldind_i2 or ILOpCode.Stelem_i2 or ILOpCode.Stind_i2 => PrimitiveTypeCode.Int16,
        ILOpCode.Ldelem_u2 or ILOpCode.Ldind_u2 => PrimitiveTypeCode.UInt16,
        ILOpCode.Ldelem_i4 or ILOpCode.Ldind_i4 or ILOpCode.Stelem_i4 or ILOpCode.Stind_i4 => PrimitiveTypeCode.Int32,
        ILOpCode.Ldelem_u4 or ILOpCode.Ldind_u4 => PrimitiveTypeCode.UInt32,
        ILOpCode.Ldelem_i8 or ILOpCode.Ldind_i8 or ILOpCode.Stelem_i8 or ILOpCode.Stind_i8 => PrimitiveTypeCode.Int64,
        ILOpCode.Ldelem_i or ILOpCode.Ldind_i or ILOpCode.Stelem_i or ILOpCode.Stind_i => PrimitiveTypeCode.IntPtr,
        ILOpCode.Ldelem_r4 or ILOpCode.Ldind_r4 or ILOpCode.Stelem_r4 or ILOpCode.Stind_r4 => PrimitiveTypeCode.Single,
        ILOpCode.Ldelem_r8 or ILOpCode.Ldind_r8 or ILOpCode.Stelem_r8 or ILOpCode.Stind_r8 => PrimitiveTypeCode.Double,
        _ => PrimitiveTypeCode.Object,
    }));

    /// <summary>
    /// An array of objects can be one of a more exact type: a <c>string[]</c> in a variable of the type <c>object[]</c>. Who wants a reference to an element, which takes any object of the variable's type, gets an exception for such a one.
    /// </summary>
    /// <returns>False when the way ends here.</returns>
    private bool AskForExactArray(ModelValue array, CilType type, CilInstruction instruction, MemoryState state, ref StepPlace? at)
        => !CanBeOfDerived(type) || Fails(_values.Not(IsExactly(state, array, type, instruction)), "System.ArrayTypeMismatchException", state, ref at);

    private bool CanBeOfDerived(CilType array) => _layouts.Of(array.Element!).IsObject && !IsSealed(array.Element!);

    /// <summary>The same for an object that is written to an element: an array of a more exact type takes only some.</summary>
    private bool AskForRoom(ModelValue array, CilType? type, ModelValue value, CilInstruction instruction, MemoryState state, ref StepPlace? at)
    {
        if (type is not null && !CanBeOfDerived(type) || value.IsLiteral && value.Literal == 0) return true;
        ModelValue takes = Of("canHold", WithoutWrites(state.Memory), array, value);
        // What the compiler lets the code write fits into an array that is exactly what the variable says.
        ModelValue fits = type is null ? takes : _values.Or(IsExactly(state, array, type, instruction), takes);
        // .NET asks an object again that says itself which interfaces it has. Behind `object[]` there can be an array of an interface, too.
        AskWhoSaysInterfaces(ExactOf(value, state), type?.Element is not { } element || CanBeInterface(element) || (fits != _values.True && element.Is(PrimitiveTypeCode.Object)), instruction);
        return Fails(_values.Not(fits), "System.ArrayTypeMismatchException", state, ref at);
    }

    /// <summary>
    /// Whether an object that a variable of the type can have is exactly of it. An array of numbers or of an enum is not: .NET lets an <c>int[]</c> into a variable for an array of an enum with the same numbers, and a <c>uint[]</c> as well.
    /// </summary>
    public static bool IsSealed(CilType type)
    {
        if (type.Is(PrimitiveTypeCode.String)) return true;
        if (type is { Kind: CilTypeKind.Array, Element: { } element })
        {
            // An `int[]` can also be a `uint[]`, or an array of an enum with the same numbers, and the other way round. The same goes for `int*[]`.
            if (element.Called.Length > 0) return true;
            bool isPointer = IsPointer(element);
            while (IsPointer(element)) element = element.Element!;
            return CodeTypes.IsStruct(element) ? CodeTypes.Underlying(element).Kind != CilTypeKind.Primitive : !isPointer && IsSealed(element);
        }
        CilType named = type.Kind == CilTypeKind.Generic ? type.Element! : type;
        if (named is not { Kind: CilTypeKind.Named, Assembly: { } from }) return false;
        (CodeAssembly assembly, TypeDefinitionHandle handle) = from.Resolve(named.Handle);
        return (assembly.Metadata.GetTypeDefinition(handle).Attributes & (TypeAttributes.Sealed | TypeAttributes.Interface)) == TypeAttributes.Sealed && !CodeTypes.IsDelegate(assembly, handle);
    }

    private void NewArray(CilType element, MemorySlot length, CilInstruction instruction, MemoryState state, ref StepPlace? at)
    {
        if (!IsWhole(length.Kind) || length.Kind == StackKind.Int64) throw Refuse("a length of another type", instruction);
        ModelValue number = length.Single;
        if (length.Kind == StackKind.Native)
        {
            if (number.Operation is ModelOperation.SignExtend or ModelOperation.ZeroExtend && number.Arguments[0].Type == ModelType.Bits32) number = number.Arguments[0];
            else
            {
                // No array has more elements, and a number below 0 is one more of those here.
                if (!Fails(_values.Not(UnsignedLess(number, Number(1UL << 31))), "System.OverflowException", state, ref at)) return;
                number = _values.Resize(number, 32, signed: false);
            }
        }
        if (!Fails(Less(ModelOperation.SignedLess, number, _values.Literal(32, 0)), "System.OverflowException", state, ref at)) return;
        Push(state, OnObject(_method.Assembly.Types.GetSZArrayType(element), AddArray(element, number, instruction, state)));
    }

    /// <summary>A new array, of which every element is zero or null.</summary>
    private ModelValue AddArray(CilType element, ModelValue length, CilInstruction instruction, MemoryState state)
    {
        MemoryLayout layout = LayoutOf(element, instruction);
        CilType array = _method.Assembly.Types.GetSZArrayType(element);
        ModelValue name = NameIn(array, instruction);
        ModelValue made = New(state);
        state.Classes = state.Classes.SetItem(made, new KnownClass(array, Length: length.IsLiteral ? length : null));
        state.Memory = layout.IsBytes ? Of("addNumbers", state.Memory, name, Number((ulong)layout.Size), length)
            : Of("addArray", state.Memory, name, _values.Cells(MemoryLayout.TextOf(layout.Cells)), length);
        return made;
    }

    /// <summary>The number that the next object gets.</summary>
    private ModelValue New(MemoryState state)
    {
        ModelValue made = Of("next", state.Memory);
        _new.Add(made);
        return made;
    }

    // ---- one instruction ------------------------------------------------------------------

    private void Execute(CilInstruction instruction, MemoryState state, ref StepPlace? at)
    {
        ILOpCode operation = instruction.Operation;
        switch (operation)
        {
            case ILOpCode.Nop or ILOpCode.Break or ILOpCode.Readonly or ILOpCode.Tail or ILOpCode.Unaligned:
                return;
            case ILOpCode.Volatile:
                _conditions.Add(ConditionKind.OneThread);
                return;
            case ILOpCode.Dup:
                if (state.Stack is [.., { Kind: StackKind.Struct, Layout: { } twice }]) AskForNoHandler(twice, instruction);
                Push(state, state.Stack.Count > 0 ? state.Stack[^1] : throw Refuse("an empty stack", instruction));
                return;
            case ILOpCode.Pop:
                Pop(state, instruction);
                return;
            case ILOpCode.Arglist when _code.TypeAt(instruction) is { } type:
            {
                MemoryLayout layout = LayoutOf(type, instruction);
                if (instruction.Operand == MemoryCode.AnyValue) Push(state, OnStack(layout, [.. layout.Leaves.Select(l => AnyValue(l, instruction, state))], instruction));
                else Push(state, InVariable(layout, instruction.Operand == 0 ? Zeros(layout) : Unwritten(layout)) with { Source = ValueSource.Own });
                return;
            }
            case ILOpCode.Ckfinite when instruction.Operand == MemoryCode.AskForObject:
                AskForObject(PopObject(state, instruction), state, ref at);
                return;

            case ILOpCode.Ckfinite when instruction.Operand == MemoryCode.GivesText:
                if (state.Stack[^1] is { Kind: StackKind.Object } given) FinishText(given.Single, state);
                return;

            case ILOpCode.Ckfinite when instruction.Operand == MemoryCode.AskForClass:
            {
                ModelValue number = PopObject(state, instruction);
                CilType type = _code.TypeAt(instruction)!;
                PushBool(state, type.IsAnyArray ? IsArray(state, number, type, instruction) : IsExactly(state, number, type, instruction));
                return;
            }
            case ILOpCode.Ckfinite when instruction.Operand == MemoryCode.IsOfThatClass:
            {
                ModelValue number = PopObject(state, instruction);
                CilType type = _code.TypeAt(instruction)!;
                if (ExactOf(number, state) is null) state.Classes = state.Classes.SetItem(number, ClassOf(number, state) is { } known && CodeLibrary.IsOne(known.Type, type) ? known with { OrNull = false } : new KnownClass(type));
                return;
            }
            case ILOpCode.Ckfinite when instruction.Operand == MemoryCode.AskForCode:
                PushBool(state, IsCode(PopObject(state, instruction), _code.MethodAt(instruction)!, instruction, state));
                return;
            case ILOpCode.Ckfinite when instruction.Operand == MemoryCode.TargetOf:
                Push(state, OnObject(_code.TypeAt(instruction)!, Of("readObject", WithoutWrites(state.Memory), PopObject(state, instruction), _values.CellNumber(0, "object"))));
                return;
            case ILOpCode.Ckfinite when instruction.Operand == MemoryCode.OfDimensions:
                CallArrayMethod(instruction, state, ref at);
                return;
            case ILOpCode.Ckfinite when instruction.Operand == MemoryCode.RentArray:
                Rent(instruction, state, ref at);
                return;
            case ILOpCode.Ckfinite when instruction.Operand is MemoryCode.AnswerOfCondition or MemoryCode.AnswerOutside:
                // .NET has asked it earlier, so the answer depends on all that led to here.
                if (!_begin.HasFlag(Beginning.IsTold)) throw new NeedsBegin(Beginning.IsTold);
                PushBool(state, Says(instruction.Operand == MemoryCode.AnswerOutside ? "whether the condition of a catch holds in the middle of a call" : "whether the condition of a catch holds", state));
                return;
            case ILOpCode.Ckfinite when instruction.Operand == MemoryCode.ConditionThatChanges:
                CallCondition(instruction, state, ref at);
                return;
            case ILOpCode.Localloc:
                Reserve(instruction, state);
                return;
            case ILOpCode.Ldftn:
            {
                CodeOrigin origin = _code.OriginOf(instruction);
                CilMethod method = _code.MethodAt(instruction) ?? CilMethod.Resolve(origin.Method.Assembly, CilStack.TokenOf(instruction), origin.Method.Context);
                if (_code.Instructions.Find(i => i.Offset == instruction.Next) is { Operation: ILOpCode.Newobj }) Push(state, new MemorySlot(StackKind.Known, []) { Known = method });
                else
                {
                    // `&Method` in C#. .NET does not promise that it is the same number each time.
                    ModelValue address = Answer($"the address of the code of {_method.Assembly.Library.NameOf(method) ?? throw Refuse("a method that nobody can tell from others", instruction)}", state);
                    _addressOfCode.TryAdd(address, method);
                    Push(state, StackKind.Native, address);
                }
                return;
            }
            case ILOpCode.Ldvirtftn:
            {
                CodeOrigin origin = _code.OriginOf(instruction);
                CilMethod called = CilMethod.Resolve(origin.Method.Assembly, CilStack.TokenOf(instruction), origin.Method.Context);
                if (Pop(state, instruction) is not { Kind: StackKind.Object } self) throw Refuse("a value that is no object where one has to be", instruction);
                if (AskForObject(self.Single, state, ref at)) Push(state, new MemorySlot(StackKind.Known, []) { Known = called.IsOverridable ? new VirtualCode(called, self.Single, origin, _code.AskedBefore(instruction)) : called });
                return;
            }
            case ILOpCode.Calli:
                CallByAddress(instruction, state, ref at);
                return;
            case ILOpCode.Ckfinite when instruction.Operand == MemoryCode.IsRefused:
                if (!_code.IsForOneClass(instruction)) throw _code.RefusalAt(instruction);
                EndUnknown(instruction.Offset, _code.RefusalAt(instruction), 0, state, at!);
                at = null;
                return;

            case ILOpCode.Ldloc:
            {
                int variable = (int)instruction.Operand;
                MemoryLayout layout = LayoutOf(variable);
                CopyVariable(variable, layout, state, instruction);
                if (_homes.ContainsKey(variable)) Load(HomeOf(state, variable), layout, instruction, state, ref at);
                else if (state.Variables[variable] is not { } value) throw Refuse("a variable that is read before it is written", instruction);
                // .NET does not clear it, as with [SkipLocalsInit]. In memory it has whatever was there. So it is with a vector that is only written where the processor has some instructions, and read where it has them.
                else if (value.Leaves.Contains(null) && (VectorOf(layout.Type) is not null || value.Kind != StackKind.Struct)) throw new NeedsPlace(variable);
                else if (value.Kind is StackKind.Place or StackKind.Object && IsHeld(variable)) Push(state, value with { IsPinned = true });
                else Push(state, value.Kind is StackKind.Place or StackKind.Known or StackKind.Object ? value : OnStack(layout, value.Leaves, instruction) with { Source = value.Source });
                return;
            }
            case ILOpCode.Stloc:
            {
                int variable = (int)instruction.Operand;
                MemorySlot value = Pop(state, instruction);
                if (value.Kind == StackKind.Known && !_homes.ContainsKey(variable))
                {
                    state.Variables[variable] = value;
                    return;
                }
                MemoryLayout layout = LayoutOf(variable);
                if (IsHeld(variable)) Release(variable, instruction, state);
                if (_homes.ContainsKey(variable)) Store(HomeOf(state, variable), layout, value, instruction, state, ref at);
                // A reference to a variable stays what it is as long as it is only in variables.
                else if (value.Kind == StackKind.Place && layout.IsPlace) state.Variables[variable] = value with { Layout = layout };
                else if (value.Kind == StackKind.Known) throw Refuse(KnownText(value), instruction);
                else if (For(layout, value, state, ref at) is { } fits)
                {
                    state.Variables[variable] = InVariable(layout, Narrow(fits, layout, instruction)) with { Source = value.Source };
                    state.Copied = state.Copied.Remove(variable);
                }
                return;
            }
            case ILOpCode.Ldloca:
            {
                int variable = (int)instruction.Operand;
                Push(state, _homes.ContainsKey(variable) ? HomeOf(state, variable) : new MemorySlot(StackKind.Place, []) { Variable = new VariablePlace(variable, 0, LayoutOf(variable)) });
                return;
            }

            case >= ILOpCode.Ldc_i4_m1 and <= ILOpCode.Ldc_i4_8:
                Push(state, StackKind.Int32, _values.Literal(32, (ulong)((int)operation - (int)ILOpCode.Ldc_i4_0)));
                return;
            case ILOpCode.Ldc_i4 or ILOpCode.Ldc_i4_s:
                Push(state, StackKind.Int32, _values.Literal(32, (ulong)instruction.Operand));
                return;
            case ILOpCode.Ldc_i8:
                Push(state, StackKind.Int64, _values.Literal(64, (ulong)instruction.Operand));
                return;
            case ILOpCode.Ldc_r8:
                Push(state, StackKind.Real, _values.Real(ModelType.Double, (ulong)instruction.Operand));
                return;
            case ILOpCode.Ldc_r4:
                Push(state, StackKind.Real, _values.Real(ModelType.Single, (uint)instruction.Operand));
                return;
            case ILOpCode.Ldnull:
                PushObject(state, Number(0));
                return;
            case ILOpCode.Ldstr:
            {
                ModelValue text = LiteralOf(_code.OriginOf(instruction).Method.Assembly, instruction);
                _classesOfValues.TryAdd(text, _method.Assembly.Types.GetPrimitiveType(PrimitiveTypeCode.String));
                Push(state, OnObject(TypeOfText, text));
                return;
            }
            case ILOpCode.Ldtoken:
                Push(state, HandleAt(instruction, state));
                return;
            case ILOpCode.Sizeof:
                Push(state, StackKind.Int32, _values.Literal(32, SizeOf(TypeAt(instruction), instruction)));
                return;

            case (>= ILOpCode.Add and <= ILOpCode.Xor) or (>= ILOpCode.Add_ovf and <= ILOpCode.Sub_ovf_un):
                Calculate(instruction, state, ref at);
                return;
            case ILOpCode.Shl or ILOpCode.Shr or ILOpCode.Shr_un:
                Shift(instruction, state);
                return;
            case ILOpCode.Neg or ILOpCode.Not:
            {
                if (AsNumber(Pop(state, instruction), state, ref at) is not { } a) return;
                if (IsOfMissing(a) && operation == ILOpCode.Not)
                {
                    Push(state, a with { Leaves = [_values.Unary(ModelOperation.Complement, NumberOfEnum(a, StackKind.Int64, state, instruction).Single)] });
                    return;
                }
                if (a.Kind == StackKind.Real && operation == ILOpCode.Neg) Push(state, StackKind.Real, _values.Calculate(RealFunction.Of(a.Single.Type, "neg"), a.Single));
                else if (IsWhole(a.Kind)) Push(state, a.Kind, Folded(_values.Unary(operation == ILOpCode.Neg ? ModelOperation.Negate : ModelOperation.Complement, a.Single)));
                else throw Refuse("arithmetic with something that is no number", instruction);
                return;
            }
            case ILOpCode.Ceq or ILOpCode.Cgt or ILOpCode.Cgt_un or ILOpCode.Clt or ILOpCode.Clt_un:
            {
                MemorySlot b = Pop(state, instruction), a = Pop(state, instruction);
                if (Compare(operation, a, b, instruction, state, ref at) is { } answer) PushBool(state, answer);
                return;
            }

            case ILOpCode.Ldfld:
                if (state.Stack is [.., { Known: SeenAs { IsSure: true } sure }]) state.Stack[^1] = sure.Place with { Layout = null, Slot = null };
                LoadField(instruction, state, ref at);
                if (at is not null) NoteClassOfField(instruction, state);
                return;
            case ILOpCode.Ldflda:
                if (PlaceOfField(Pop(state, instruction), instruction, state, ref at) is { } field) Push(state, field);
                return;
            case ILOpCode.Stfld:
            {
                MemorySlot value = Pop(state, instruction);
                if (PlaceOfField(Pop(state, instruction), instruction, state, ref at) is { } into) Store(into, FieldLayout(instruction), value, instruction, state, ref at);
                return;
            }
            case ILOpCode.Ldsfld or ILOpCode.Ldsflda or ILOpCode.Stsfld:
            {
                (CilType owner, CodeAssembly assembly, FieldDefinitionHandle handle, _) = FieldAt(instruction);
                MemorySlot place = PlaceOfStatic(owner, assembly, handle, instruction, state);
                if (operation == ILOpCode.Ldsflda) Push(state, place);
                else if (operation == ILOpCode.Ldsfld)
                {
                    if (!LoadOnce(owner, assembly, handle, place, instruction, state)) Load(place, FieldLayout(instruction), instruction, state, ref at);
                    // .NET has made it before anybody can ask, and nothing writes there later.
                    if (at is null) return;
                    NoteChoice(owner, assembly, handle, state.Stack[^1], state);
                    NoteClassOfField(instruction, state);
                }
                else Store(place, FieldLayout(instruction), Pop(state, instruction), instruction, state, ref at);
                return;
            }

            case ILOpCode.Ldobj or ILOpCode.Ldind_ref when PopSeenAs(state) is { } seen:
                if (operation == ILOpCode.Ldobj ? !IsOne(LayoutOf(TypeAt(instruction), instruction), seen.To) : !seen.To.IsObject) throw Refuse(AsAnotherClass, instruction);
                LoadAsAnother(seen.Place, seen.From, seen.To, instruction, state, ref at);
                return;
            case ILOpCode.Ldobj:
                Load(PopPlace(state, instruction), LayoutOf(TypeAt(instruction), instruction), instruction, state, ref at);
                return;
            case (>= ILOpCode.Ldind_i1 and <= ILOpCode.Ldind_ref):
            {
                MemorySlot place = PopPlace(state, instruction);
                // The instruction names no class, but the variable with the reference does.
                bool isKnown = place.Layout?.Type is { Element: { } to } from && (from.IsPlace || IsPointer(from)) && ((operation == ILOpCode.Ldind_ref && _layouts.Of(to).IsObject) || (operation == ILOpCode.Ldind_i && IsPointer(to)));
                Load(place, MissingAt(place) ?? (isKnown ? _layouts.Of(place.Layout!.Type.Element!) : ElementOf(instruction)), instruction, state, ref at);
                return;
            }
            case ILOpCode.Stobj:
            {
                MemorySlot value = Pop(state, instruction);
                if (PopSeenAs(state) is { } seen) StoreAsAnother(seen, LayoutOf(TypeAt(instruction), instruction), value, instruction, state, ref at);
                else Store(PopPlace(state, instruction), LayoutOf(TypeAt(instruction), instruction), value, instruction, state, ref at);
                return;
            }
            case (>= ILOpCode.Stind_ref and <= ILOpCode.Stind_r8) or ILOpCode.Stind_i:
            {
                MemorySlot value = Pop(state, instruction);
                if (PopSeenAs(state) is { } seen)
                {
                    if (operation != ILOpCode.Stind_ref) throw Refuse(AsAnotherClass, instruction);
                    StoreAsAnother(seen, seen.To, value, instruction, state, ref at);
                    return;
                }
                MemorySlot into = PopPlace(state, instruction);
                // Of a pointer the instruction says that it is a native number. It becomes one where the place is for a number.
                Store(into, MissingAt(into) is { } missing ? missing : operation == ILOpCode.Stind_i && IsPointer(value) && !IsForNumbers(into) ? _layouts.Of(_method.Assembly.Types.GetPointerType(_method.Assembly.Types.GetPrimitiveType(PrimitiveTypeCode.Void))) : ElementOf(instruction), value, instruction, state, ref at);
                return;
            }
            case ILOpCode.Cpblk or ILOpCode.Initblk:
            {
                MemorySlot bytes = Pop(state, instruction), second = Pop(state, instruction), into = PopPlace(state, instruction);
                if (bytes.Kind != StackKind.Int32) throw Refuse("a number of another type than its parameter", instruction);
                if (operation == ILOpCode.Initblk) FillBlock(into, second.Single, bytes.Single, instruction, state, ref at);
                else CopyBlock(into, second.Kind == StackKind.Native ? PointerTo(second.Single, state) : second, bytes.Single, instruction, state, ref at);
                return;
            }
            case ILOpCode.Cpobj:
            {
                MemorySlot from = PopPlace(state, instruction), into = PopPlace(state, instruction);
                MemoryLayout layout = LayoutOf(TypeAt(instruction), instruction);
                AskForNoHandler(layout, instruction);
                ModelValue?[] leaves = Read(state, from, layout, ref at);
                if (at is not null) Write(state, into, layout, leaves, SourceAt(state, from, layout), instruction, ref at);
                return;
            }
            case ILOpCode.Initobj:
            {
                MemorySlot into = PopPlace(state, instruction);
                MemoryLayout layout = LayoutOf(TypeAt(instruction), instruction);
                if (layout.HasLeaves) Write(state, into, layout, Zeros(layout), ValueSource.Own, instruction, ref at);
                else if (Ask(state, into, layout, ref at))
                    state.Memory = layout.IsBytes ? Of("clear", state.Memory, into.Leaves[0]!, into.Leaves[1]!, into.Leaves[2]!, Number((ulong)layout.Size))
                        : Of("clearCells", state.Memory, into.Leaves[0]!, into.Leaves[1]!, Number((ulong)layout.Cells.Length), _values.Cells(MemoryLayout.TextOf(layout.Cells)));
                return;
            }

            case ILOpCode.Newarr:
                NewArray(TypeAt(instruction), Pop(state, instruction), instruction, state, ref at);
                if (at is not null && _layouts.Of(TypeAt(instruction)).IsObject) state.Filled = state.Filled.SetItem(state.Stack[^1].Single, ImmutableDictionary<ulong, ModelValue>.Empty);
                return;
            case ILOpCode.Ldlen:
            {
                ModelValue array = PopObject(state, instruction);
                if (AskForObject(array, state, ref at)) Push(state, StackKind.Native, _values.Resize(LengthOf(state, array), 64, signed: false));
                return;
            }
            case (>= ILOpCode.Ldelem_i1 and <= ILOpCode.Ldelem_ref) or ILOpCode.Ldelem:
            {
                MemoryLayout element = operation == ILOpCode.Ldelem ? LayoutOf(TypeAt(instruction), instruction) : ElementOf(instruction);
                MemorySlot index = Pop(state, instruction), array = Pop(state, instruction);
                if (array.Kind != StackKind.Object) throw Refuse("a value that is no object where one has to be", instruction);
                // The instruction names no class, but the variable with the array does.
                if (operation == ILOpCode.Ldelem_ref && array.Layout?.Type is { Kind: CilTypeKind.Array, Element: { } of } && _layouts.Of(of) is { IsObject: true } known) element = known;
                if (ElementOfMissing(array) is { } missing) element = missing;
                if (PlaceOfElement(array.Single, index, element, instruction, state, ref at) is not { } place) return;
                Load(place, element, instruction, state, ref at);
                if (at is not null) NoteSealed(state.Stack[^1], state);
                return;
            }
            case ILOpCode.Ldelema:
            {
                CilType type = TypeAt(instruction);
                MemorySlot index = Pop(state, instruction);
                ModelValue array = PopObject(state, instruction);
                if (PlaceOfElement(array, index, LayoutOf(type, instruction), instruction, state, ref at) is { } place && (_code.IsReadOnly(instruction) || AskForExactArray(array, _method.Assembly.Types.GetSZArrayType(type), instruction, state, ref at)) && at is not null) Push(state, place);
                return;
            }
            case (>= ILOpCode.Stelem_i and <= ILOpCode.Stelem_ref) or ILOpCode.Stelem:
            {
                MemorySlot value = Pop(state, instruction), index = Pop(state, instruction);
                MemorySlot array = Pop(state, instruction);
                if (array.Kind != StackKind.Object) throw Refuse("a value that is no object where one has to be", instruction);
                if (operation == ILOpCode.Stelem_ref)
                {
                    StoreObject(array, index, value, instruction, state, ref at);
                    return;
                }
                CilType? type = operation == ILOpCode.Stelem ? TypeAt(instruction) : null;
                MemoryLayout element = type is not null ? LayoutOf(type, instruction) : ElementOfMissing(array) ?? ElementOf(instruction);
                if (element.IsObject)
                {
                    StoreObject(array, index, value, instruction, state, ref at);
                    return;
                }
                if (PlaceOfElement(array.Single, index, element, instruction, state, ref at) is { } into) Store(into, element, value, instruction, state, ref at);
                return;
            }

            case ILOpCode.Call or ILOpCode.Callvirt or ILOpCode.Newobj:
                Call(instruction, state, ref at);
                return;

            case ILOpCode.Box:
                Box(instruction, state, ref at);
                return;
            case ILOpCode.Unbox or ILOpCode.Unbox_any:
                Unbox(instruction, state, ref at);
                return;
            case ILOpCode.Castclass:
                Cast(TypeAt(instruction), instruction, state, ref at);
                return;
            case ILOpCode.Isinst:
            {
                CilType type = TypeAt(instruction);
                ModelValue number = PopObject(state, instruction);
                ModelValue isOne = _values.And(IsNotZero(OnObject(type, number), instruction), IsKind(state, number, type, instruction));
                // A box stays an object of any type for the code that follows.
                Push(state, OnObject(CodeTypes.IsStruct(type) ? _method.Assembly.Types.GetPrimitiveType(PrimitiveTypeCode.Object) : type, _values.Select(Known(isOne, at!), number, Number(0))));
                return;
            }

            default:
                if (operation is >= ILOpCode.Conv_i1 and <= ILOpCode.Conv_u8 or ILOpCode.Conv_r_un or (>= ILOpCode.Conv_ovf_i1_un and <= ILOpCode.Conv_ovf_u_un) or (>= ILOpCode.Conv_ovf_i1 and <= ILOpCode.Conv_ovf_u8)
                    or (>= ILOpCode.Conv_u2 and <= ILOpCode.Conv_ovf_u) or ILOpCode.Conv_u)
                {
                    Convert(instruction, state, ref at);
                    return;
                }
                throw Refuse($"the instruction {instruction.Name}", instruction);
        }
    }

    /// <summary>Writes an object to an element of an array. What type the array has decides whether that may be.</summary>
    private void StoreObject(MemorySlot array, MemorySlot index, MemorySlot value, CilInstruction instruction, MemoryState state, ref StepPlace? at)
    {
        if (value.Kind != StackKind.Object) throw Refuse("a value that is no object where one has to be", instruction);
        MemoryLayout element = ElementOf(instruction with { Operation = ILOpCode.Ldelem_ref });
        if (PlaceOfElement(array.Single, index, element, instruction, state, ref at) is not { } place) return;
        if (!AskForRoom(array.Single, array.Layout?.Type is { Kind: CilTypeKind.Array } type ? type : null, value.Single, instruction, state, ref at)) return;
        KeepClass(value, state);
        Write(state, place, element, [value.Single], ValueSource.Own, instruction, ref at);
        NoteSeen(state.Memory, value, state);
        // From here on somebody can find the one that is written.
        state.Forget([value.Single]);
        if (!state.Filled.TryGetValue(array.Single, out ImmutableDictionary<ulong, ModelValue>? filled)) return;
        if (index.Single.IsLiteral) state.Filled = state.Filled.SetItem(array.Single, filled.SetItem((ulong)index.Single.Literal, value.Single));
        else state.Forget([array.Single]);
    }

    /// <summary>A number or an object of which nobody knows which one it is.</summary>
    private ModelValue AnyValue(MemoryLeaf leaf, CilInstruction instruction, MemoryState state)
    {
        if (leaf.Kind == LeafKind.Place || leaf.Width > 64) throw Refuse("a value that nobody knows, and that is more than one number", instruction);
        ModelValue number = Answer("what a condition of a catch leaves in a variable", state);
        return leaf.Kind switch
        {
            LeafKind.Object => number,
            LeafKind.Real => RealOfBits(leaf.Type, _values.Resize(number, leaf.Width, signed: false)),
            _ => _values.Resize(number, leaf.Width, signed: false),
        };
    }

    /// <summary>The handle of a type, a method or a field. Expression trees are made of them.</summary>
    private MemorySlot HandleAt(CilInstruction instruction, MemoryState state)
    {
        EntityHandle token = CilStack.TokenOf(instruction);
        if (token.Kind is HandleKind.TypeDefinition or HandleKind.TypeReference or HandleKind.TypeSpecification) return HandleOfType(ObjectOfType(TypeAt(instruction), instruction));
        CodeOrigin origin = _code.OriginOf(instruction);
        bool isField = token.Kind == HandleKind.FieldDefinition
            || (token.Kind == HandleKind.MemberReference && origin.Method.Assembly.Metadata.GetMemberReference((MemberReferenceHandle)token).GetKind() == MemberReferenceKind.Field);
        if (!isField) return HandleOf("System.RuntimeMethodHandle", NameIn(CilMethod.Resolve(origin.Method.Assembly, token, origin.Method.Context), instruction), state);
        (CilType owner, CodeAssembly assembly, FieldDefinitionHandle handle, _) = FieldAt(instruction);
        return new MemorySlot(StackKind.Known, []) { Known = new FieldToken(assembly, handle, owner) };
    }

    /// <summary>A field that the code names. When it is one with a table in the file, some methods of .NET take the table.</summary>
    private sealed record FieldToken(CodeAssembly Assembly, FieldDefinitionHandle Field, CilType Owner);

    private ModelValue NameIn(FieldToken field, CilInstruction instruction)
        => _values.Joined(NameIn(field.Owner, instruction), Constant("." + field.Assembly.Metadata.GetString(field.Assembly.Metadata.GetFieldDefinition(field.Field).Name)));

    /// <summary>The handle of a method or a field. It has one object of the runtime in it, and nobody knows which.</summary>
    private MemorySlot HandleOf(string type, ModelValue name, MemoryState state)
    {
        Tell(name, state);
        return new MemorySlot(StackKind.Struct, [Answer("the object in a handle", state)]) { Layout = _layouts.Of(CoreType(type)) };
    }

    private ulong SizeOf(CilType type, CilInstruction instruction)
    {
        MemoryLayout layout = LayoutOf(type, instruction);
        if (layout.IsObject || layout.IsPlace) return 8;
        return layout.IsBytes ? (ulong)layout.Size : StructSizes.Of(layout) is { } known ? (ulong)known : throw Refuse($"the number of bytes of {type.Text}", instruction);
    }

    /// <summary>The same as a value. How .NET puts the fields of a struct with objects one behind the other is not said anywhere, only that it is the same each time.</summary>
    private ModelValue BytesOf(CilType type, CilInstruction instruction)
        => LayoutOf(type, instruction) is { IsObject: false, IsPlace: false, IsBytes: false, InNet: null } ? _values.Calculate(RealFunction.Named("Dotnet.bytesOf"), NameIn(type, instruction)) : _values.Literal(32, SizeOf(type, instruction));

    // ---- arithmetic -----------------------------------------------------------------------

    /// <summary>The number itself, where something is calculated with two known ones, as with the length of a vector.</summary>
    private ModelValue Folded(ModelValue value)
        => value.Operation is >= ModelOperation.Add and <= ModelOperation.UnsignedShiftRight && value.Arguments.All(static a => a.IsLiteral) ? _values.Literal(value.Type.Width, (UInt128)ModelRunner.OfConstant(value)) : value;

    private void Calculate(CilInstruction instruction, MemoryState state, ref StepPlace? at)
    {
        ILOpCode operation = instruction.Operation;
        MemorySlot b = Pop(state, instruction), a = Pop(state, instruction);
        if (a.Kind == StackKind.Place || b.Kind == StackKind.Place)
        {
            if (MovedPlace(operation, a, b, instruction, state, ref at) is { } moved) Push(state, moved);
            return;
        }
        if (IsOfMissing(a) && IsOfMissing(b))
        {
            if (operation is not (ILOpCode.And or ILOpCode.Or or ILOpCode.Xor)) throw Refuse("arithmetic with two numbers of an enum whose file is not there", instruction);
            Push(state, a with { Leaves = [Bitwise(operation, NumberOfEnum(a, StackKind.Int64, state, instruction).Single, NumberOfEnum(b, StackKind.Int64, state, instruction).Single)] });
            return;
        }
        (a, b) = (NumberOfEnum(a, b.Kind, state, instruction), NumberOfEnum(b, a.Kind, state, instruction));
        if (a.Kind == StackKind.Real && b.Kind == StackKind.Real && a.Single.Type == b.Single.Type)
        {
            string name = operation switch { ILOpCode.Add => "add", ILOpCode.Sub => "sub", ILOpCode.Mul => "mul", ILOpCode.Div => "div", ILOpCode.Rem => "rem", _ => throw Refuse("arithmetic with something that is no number", instruction) };
            Push(state, StackKind.Real, _values.Calculate(RealFunction.Of(a.Single.Type, name), a.Single, b.Single));
            return;
        }
        (ModelValue x, ModelValue y, StackKind kind) = Pair(a, b, instruction);
        switch (operation)
        {
            case ILOpCode.Add:
                Push(state, kind, Plus(x, y));
                return;
            case ILOpCode.Sub:
                Push(state, kind, x.IsLiteral && y.IsLiteral ? _values.Literal(x.Type.Width, x.Literal - y.Literal) : _values.Binary(ModelOperation.Subtract, x, y));
                return;
            case ILOpCode.Mul:
                Push(state, kind, x.IsLiteral && y.IsLiteral ? _values.Literal(x.Type.Width, x.Literal * y.Literal) : _values.Binary(ModelOperation.Multiply, x, y));
                return;
            case ILOpCode.And or ILOpCode.Or or ILOpCode.Xor:
                Push(state, kind, Bitwise(operation, x, y));
                return;
            case ILOpCode.Div or ILOpCode.Div_un or ILOpCode.Rem or ILOpCode.Rem_un:
                Divide(operation, x, y, kind, state, ref at);
                return;
        }
        (ModelOperation compute, ModelOperation overflows) = operation switch
        {
            ILOpCode.Add_ovf => (ModelOperation.Add, ModelOperation.SignedAddOverflows),
            ILOpCode.Add_ovf_un => (ModelOperation.Add, ModelOperation.UnsignedAddOverflows),
            ILOpCode.Sub_ovf => (ModelOperation.Subtract, ModelOperation.SignedSubtractOverflows),
            ILOpCode.Sub_ovf_un => (ModelOperation.Subtract, ModelOperation.UnsignedSubtractOverflows),
            ILOpCode.Mul_ovf => (ModelOperation.Multiply, ModelOperation.SignedMultiplyOverflows),
            _ => (ModelOperation.Multiply, ModelOperation.UnsignedMultiplyOverflows),
        };
        if (Fails(_values.Compare(overflows, x, y), "System.OverflowException", state, ref at)) Push(state, kind, Folded(_values.Binary(compute, x, y)));
    }

    private ModelValue Bitwise(ILOpCode operation, ModelValue x, ModelValue y)
    {
        if (x.IsLiteral && y.IsLiteral)
            return _values.Literal(x.Type.Width, operation == ILOpCode.And ? x.Literal & y.Literal : operation == ILOpCode.Or ? x.Literal | y.Literal : x.Literal ^ y.Literal);
        if (x.Type == ModelType.Bits32 && _values.AsBool(x) is { } first && _values.AsBool(y) is { } second)
            return _values.FromBool(operation == ILOpCode.And ? _values.And(first, second) : operation == ILOpCode.Or ? _values.Or(first, second) : _values.Not(_values.Equal(first, second)));
        if (operation == ILOpCode.And && x.Type.Width == 64 && ((y.IsLiteral ? PartOfHandle(x, (ulong)y.Literal) : x.IsLiteral ? PartOfHandle(y, (ulong)x.Literal) : null) is { } part)) return part;
        return _values.Binary(operation == ILOpCode.And ? ModelOperation.And : operation == ILOpCode.Or ? ModelOperation.Or : ModelOperation.Xor, x, y);
    }

    private void Divide(ILOpCode operation, ModelValue x, ModelValue y, StackKind kind, MemoryState state, ref StepPlace? at)
    {
        int width = y.Type.Width;
        if (!Fails(_values.Equal(y, _values.Literal(width, 0)), "System.DivideByZeroException", state, ref at)) return;
        bool isSigned = operation is ILOpCode.Div or ILOpCode.Rem, isMinusOne = y == _values.Literal(width, UInt128.MaxValue);
        // The smallest number divided by -1 has no result.
        if (isSigned && (!y.IsLiteral || isMinusOne) && !Fails(_values.Compare(ModelOperation.SignedDivideOverflows, x, y), "System.OverflowException", state, ref at)) return;
        Push(state, kind, Folded(_values.Binary(operation switch
        {
            ILOpCode.Div => ModelOperation.SignedDivide,
            ILOpCode.Div_un => ModelOperation.UnsignedDivide,
            ILOpCode.Rem => ModelOperation.SignedRemainder,
            _ => ModelOperation.UnsignedRemainder,
        }, x, y)));
    }

    private void Shift(CilInstruction instruction, MemoryState state)
    {
        MemorySlot by = Pop(state, instruction), a = Pop(state, instruction);
        if (!IsWhole(a.Kind) || by.Kind != StackKind.Int32) throw Refuse("a shift of something that is no number", instruction);
        // By how much the processor shifts then is not defined. The compiler of C# never leaves it open.
        uint most = (uint)a.Single.Type.Width - 1;
        bool fits = by.Single.IsLiteral ? by.Single.Literal <= most : by.Single.Operation == ModelOperation.And && by.Single.Arguments.Any(x => x.IsLiteral && x.Literal <= most);
        if (!fits) throw Refuse("a shift by a number of bits that may be too large", instruction);
        Push(state, a.Kind, Folded(_values.Shift(instruction.Operation switch
        {
            ILOpCode.Shl => ModelOperation.ShiftLeft,
            ILOpCode.Shr => ModelOperation.SignedShiftRight,
            _ => ModelOperation.UnsignedShiftRight,
        }, a.Single, by.Single)));
    }

    /// <summary>The first character of a text stands so many bytes behind the beginning of its object.</summary>
    private const int TextStart = 12;

    private void Convert(CilInstruction instruction, MemoryState state, ref StepPlace? at)
    {
        MemorySlot a = Pop(state, instruction);
        ILOpCode operation = instruction.Operation;
        if (a.Kind == StackKind.Place && operation is ILOpCode.Conv_u or ILOpCode.Conv_i)
        {
            // A pointer can be used as one to any type, and no instruction says so.
            if ((a.Variable?.Layout ?? a.Safe) is { IsBeginKnown: false }) throw Refuse(OrderOfNet, instruction);
            if (a.Layout?.Type.Element is { } element) AskForKnownBegin(element, instruction);
            if (AsPointer(a, state, ref at) is { } pointer) Push(state, pointer);
            return;
        }
        if (a is { Kind: StackKind.Object, IsPinned: true } && a.Layout?.Type.Is(PrimitiveTypeCode.String) == true && operation is ILOpCode.Conv_u or ILOpCode.Conv_i)
        {
            // This is how compilers wrote `fixed` with a text: the address of the object, and then so many bytes more. Null stays null.
            ModelValue isNull = IsNull(a.Single);
            ModelValue before = _values.Select(isNull, Number(0), Number(unchecked((ulong)-TextStart)));
            Push(state, PlaceAt(a.Single, Number(0), before, null) with { IsPinned = true });
            return;
        }
        if (a.Kind == StackKind.Place)
        {
            if (AddressOf(a, state, ref at) is not { } address) return;
            a = new MemorySlot(StackKind.Int64, [address]);
        }
        if (IsOfMissing(a))
        {
            // With the sign that it has on the stack, the number is the same with 32 and with 64 bits. Without one it is not.
            if (operation is ILOpCode.Conv_u8 or ILOpCode.Conv_u or ILOpCode.Conv_r_un or ILOpCode.Conv_ovf_i1_un or ILOpCode.Conv_ovf_u1_un or ILOpCode.Conv_ovf_i2_un or ILOpCode.Conv_ovf_u2_un or ILOpCode.Conv_ovf_i4_un or ILOpCode.Conv_ovf_u4_un
                or ILOpCode.Conv_ovf_i8_un or ILOpCode.Conv_ovf_u8_un or ILOpCode.Conv_ovf_i_un or ILOpCode.Conv_ovf_u_un) throw Refuse("a conversion of an enum whose file is not there, as a number without a sign", instruction);
            a = NumberOfEnum(a, StackKind.Int64, state, instruction);
        }
        if (operation is ILOpCode.Conv_r4 or ILOpCode.Conv_r8 or ILOpCode.Conv_r_un)
        {
            ToReal(a, instruction, state);
            return;
        }
        if (a.Kind == StackKind.Real)
        {
            FromReal(a.Single, instruction, state, ref at);
            return;
        }
        if (!IsWhole(a.Kind)) throw Refuse(a.Kind == StackKind.Place ? "an address as a number" : "a conversion of something that is no number", instruction);
        // Native numbers have 64 bits.
        (int width, bool signed, bool isChecked, bool fromUnsigned) = operation switch
        {
            ILOpCode.Conv_i1 => (8, true, false, false),
            ILOpCode.Conv_u1 => (8, false, false, false),
            ILOpCode.Conv_i2 => (16, true, false, false),
            ILOpCode.Conv_u2 => (16, false, false, false),
            ILOpCode.Conv_i4 => (32, true, false, false),
            ILOpCode.Conv_u4 => (32, false, false, false),
            ILOpCode.Conv_i8 or ILOpCode.Conv_i => (64, true, false, false),
            ILOpCode.Conv_u8 or ILOpCode.Conv_u => (64, false, false, false),
            ILOpCode.Conv_ovf_i1 => (8, true, true, false),
            ILOpCode.Conv_ovf_u1 => (8, false, true, false),
            ILOpCode.Conv_ovf_i2 => (16, true, true, false),
            ILOpCode.Conv_ovf_u2 => (16, false, true, false),
            ILOpCode.Conv_ovf_i4 => (32, true, true, false),
            ILOpCode.Conv_ovf_u4 => (32, false, true, false),
            ILOpCode.Conv_ovf_i8 or ILOpCode.Conv_ovf_i => (64, true, true, false),
            ILOpCode.Conv_ovf_u8 or ILOpCode.Conv_ovf_u => (64, false, true, false),
            ILOpCode.Conv_ovf_i1_un => (8, true, true, true),
            ILOpCode.Conv_ovf_u1_un => (8, false, true, true),
            ILOpCode.Conv_ovf_i2_un => (16, true, true, true),
            ILOpCode.Conv_ovf_u2_un => (16, false, true, true),
            ILOpCode.Conv_ovf_i4_un => (32, true, true, true),
            ILOpCode.Conv_ovf_u4_un => (32, false, true, true),
            ILOpCode.Conv_ovf_i8_un or ILOpCode.Conv_ovf_i_un => (64, true, true, true),
            ILOpCode.Conv_ovf_u8_un or ILOpCode.Conv_ovf_u_un => (64, false, true, true),
            _ => throw Refuse($"the instruction {instruction.Name}", instruction),
        };
        ModelValue number = _values.Resize(a.Single, width, isChecked ? !fromUnsigned : signed);
        if (isChecked && !Fails(_values.Not(Fits(a.Single, number, width, signed, fromUnsigned)), "System.OverflowException", state, ref at)) return;
        bool isNative = operation is ILOpCode.Conv_i or ILOpCode.Conv_u or ILOpCode.Conv_ovf_i or ILOpCode.Conv_ovf_u or ILOpCode.Conv_ovf_i_un or ILOpCode.Conv_ovf_u_un;
        Push(state, isNative ? StackKind.Native : width == 64 ? StackKind.Int64 : StackKind.Int32, width < 32 ? Widen(number, signed) : number);
    }

    /// <summary>Whether a number is one that the type of a conversion has.</summary>
    private ModelValue Fits(ModelValue a, ModelValue number, int width, bool signed, bool fromUnsigned)
    {
        int from = a.Type.Width;
        // It fits when the way back gives the same number.
        if (!fromUnsigned && (signed || width < from)) return width >= from ? _values.True : _values.Equal(_values.Resize(number, from, signed), a);
        if (!fromUnsigned) return _values.Not(Less(ModelOperation.SignedLess, a, _values.Literal(from, 0)));
        if (signed && width <= from) return Less(ModelOperation.UnsignedLess, a, _values.Literal(from, UInt128.One << (width - 1)));
        return width >= from ? _values.True : _values.Equal(_values.Resize(number, from, signed: false), a);
    }
}
