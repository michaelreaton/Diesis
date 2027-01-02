// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System.Collections.Generic;
using System.Linq;
using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <summary>References that code calculates with: moved ones, pointers, and their addresses.</summary>
internal sealed partial class MemoryTranslator
{
    /// <summary>The objects that stay where they are as long as the method runs, since a pointer among its parameters leads to them.</summary>
    private readonly HashSet<ModelValue> _fixed = [];

    private static bool IsPointer(CilType type) => type.Text.EndsWith('*');

    /// <summary>Whether a reference is a pointer. The collector does not look at it, so between two uses it can be outside of its object.</summary>
    private static bool IsPointer(MemorySlot value) => value.Kind == StackKind.Place && (value.IsPinned || (value.Layout is { } layout && IsPointer(layout.Type)));

    /// <summary>A pointer as a number, where the code has one: in a variable for numbers, or in a calculation with them.</summary>
    /// <returns>Null when the way ends here.</returns>
    private MemorySlot? AsNumber(MemorySlot value, MemoryState state, ref StepPlace? at)
        => !IsPointer(value) ? value : AddressOf(value, state, ref at) is { } address ? new MemorySlot(StackKind.Native, [address]) : null;

    /// <summary>A value for a variable, a parameter or a field of a type. With a number, a pointer becomes one.</summary>
    /// <returns>Null when the way ends here.</returns>
    private MemorySlot? For(MemoryLayout layout, MemorySlot value, MemoryState state, ref StepPlace? at)
        => value.Kind == StackKind.Place && KindOf(layout) == StackKind.Native ? AsNumber(value, state, ref at)
            : value.Kind is StackKind.Native or StackKind.Int64 && IsPointer(layout.Type) ? PointerTo(value.Single, state) with { Layout = layout }
            : value.Known is CilMethod && KindOf(layout) == StackKind.Native ? AddressOfCode(value, state)
            : value.Known is FieldToken field && layout.Type.Text == "System.RuntimeFieldHandle" ? HandleOf(layout.Type.Text, NameIn(field, _now), state)
            : Sure(value, state, ref at);

    private MemorySlot AddressOfCode(MemorySlot method, MemoryState state)
    {
        Tell(method, _now, state);
        return new MemorySlot(StackKind.Native, [Answer("the address of the code of a method", state)]);
    }

    /// <summary>A number as a pointer. Where an address leads nobody knows, so an access asks for everything that has to be there. As a number again, it is the one that it was.</summary>
    private MemorySlot PointerTo(ModelValue address, MemoryState state)
    {
        if (address.IsLiteral && address.Literal == 0) return NullPlace();
        if (BlockAt(address) is { } block) return block;
        ModelValue place = Of("placeAt", state.Memory, address);
        return PlaceAt(_values.Part(place, 0), _values.Part(place, 1), _values.Part(place, 2), null) with { IsPinned = true };
    }

    /// <summary>The place in a block of this method that an address leads to. Null for another address, and when nobody knows it.</summary>
    private MemorySlot? BlockAt(ModelValue address)
    {
        (ModelValue begin, ModelValue offset) = address is { Operation: ModelOperation.Add, Arguments: [{ } first, { } more] } ? (first, more) : (address, Number(0));
        return begin.Operation == ModelOperation.Calculate && RealFunction.All[(int)begin.Literal].Name == "Dotnet.Memory.addressOf" && _ofSystem.Contains(begin.Arguments[1]) ? PlaceAt(begin.Arguments[1], begin.Arguments[2], offset, null) with { IsPinned = true } : null;
    }

    /// <summary>The number that a pointer was made from, with what was added to it since then. Null for one that was not made from a number.</summary>
    private ModelValue? NumberOf(MemorySlot pointer)
    {
        if (pointer.Leaves is not [{ Operation: ModelOperation.Part } on, { Operation: ModelOperation.Part } cell, { } offset] || on.Arguments[0] is not { Operation: ModelOperation.Calculate } place
            || RealFunction.All[(int)place.Literal].Name != "Dotnet.Memory.placeAt" || cell != _values.Part(place, 1)) return null;
        return After(offset);

        ModelValue? After(ModelValue there) => there == _values.Part(place, 2) ? place.Arguments[1]
            : there.Operation == ModelOperation.Add && After(there.Arguments[0]) is { } more ? Plus(more, there.Arguments[1])
            : there.Operation == ModelOperation.Subtract && After(there.Arguments[0]) is { } less ? _values.Binary(ModelOperation.Subtract, less, there.Arguments[1]) : null;
    }

    /// <summary>Whether an object is the variables of the method, or one of them. The collector does not move these.</summary>
    private static bool IsOfMethod(ModelValue number, MemoryState state) => number == state.Frame || state.Rows.Contains(number);

    /// <summary>The address of a place, as a number. There is no way back from it to the place.</summary>
    /// <returns>Null when the way ends here.</returns>
    private ModelValue? AddressOf(MemorySlot place, MemoryState state, ref StepPlace? at)
    {
        if (place.Variable is { } variable) throw new NeedsPlace(variable.Variable);
        if (NumberOf(place) is { } number) return number;
        if (!IsPointer(place) && Sure(place, state, ref at) is null) return null;
        // As a number, nobody would see that the address of a struct is compared with the one of a field.
        if (IsInStruct(place, state) && !IsAloneAsNumber(place)) throw Refuse("the address of a struct in a variable as a number", _now);
        ModelValue address = AddressIn(state, place);
        state.Memory = Of("ask", state.Memory);
        return address;
    }

    /// <summary>
    /// Whether the address of a struct in a variable, or of something in one, can be a number. One number has to be right for each struct that begins there and for the field in that cell, and all such numbers of one variable have to come
    /// from places of one kind, or from fields that are no structs.
    /// </summary>
    private bool IsAloneAsNumber(MemorySlot place)
    {
        bool isField = place.Safe is { IsStruct: false };
        if (!IsNumber(place.Leaves[1]!)) return isField;
        int cell = (int)place.Leaves[1]!.Literal;
        (int variable, int first) = _homes.Where(h => !_rows.ContainsKey(h.Key) && h.Value <= cell).MaxBy(static h => h.Value);
        if (!isField && (place.Safe is null || !IsOneAddress(variable, cell, first))) return false;
        if (!_asNumbers.TryGetValue(variable, out MemoryLayout? earlier)) _asNumbers.Add(variable, earlier = place.Safe!);
        return isField ? !earlier.IsStruct : MemoryLayouts.StandAlike(earlier, place.Safe!);
    }

    /// <summary>Whether each struct that begins at a place in a variable has the address of its field in that cell, so that one number is right for both.</summary>
    private bool IsOneAddress(int variable, int cell, int first)
    {
        MemoryLayout at = LayoutOf(variable);
        cell -= first;
        while (at is { IsStruct: true, IsApart: true, Times: null })
        {
            if (cell == 0 && !at.IsBeginKnown) return false;
            if (at.Fields.Values.FirstOrDefault(f => f.Cell <= cell && cell < f.Cell + f.Layout.Cells.Length) is not { } field) return false;
            cell -= field.Cell;
            at = field.Layout;
        }
        return at.Times is null;
    }

    /// <summary>The address that a place has now. Who uses it has to ask the memory afterwards, since the collector may move it until the next time.</summary>
    private ModelValue AddressIn(MemoryState state, MemorySlot place)
    {
        if (NumberOf(place) is { } number) return number;
        // Of what stays where it is, the address is the same one each time. It is asked as if at the beginning, where all addresses that anybody asked for before have other numbers.
        bool stays = IsOfMethod(place.Leaves[0]!, state) || _fixed.Contains(place.Leaves[0]!);
        if (stays && state.Begin is null) throw new NeedsBegin(Beginning.IsKept);
        return Plus(Of("addressOf", stays ? state.Begin! : state.Memory, place.Leaves[0]!, place.Leaves[1]!), place.Leaves[2]!);
    }

    /// <summary>A reference and a number of bytes, as pointers are moved.</summary>
    private MemorySlot? MovedPlace(ILOpCode operation, MemorySlot a, MemorySlot b, CilInstruction instruction, MemoryState state, ref StepPlace? at)
    {
        bool isOfNumber = (a.Kind == StackKind.Place && NumberOf(a) is not null) || (b.Kind == StackKind.Place && NumberOf(b) is not null);
        if (operation == ILOpCode.Sub && a.Kind == StackKind.Place && b.Kind == StackKind.Place && !isOfNumber) return Distance(b, a, state, ref at) is { } bytes ? new MemorySlot(StackKind.Native, [bytes]) : null;
        if (operation is ILOpCode.Add or ILOpCode.And or ILOpCode.Add_ovf_un && a.Kind != StackKind.Place) (a, b) = (b, a);
        if (operation is not (ILOpCode.Add or ILOpCode.Sub or ILOpCode.And or ILOpCode.Add_ovf_un or ILOpCode.Sub_ovf_un) || a.Kind != StackKind.Place || b.Kind is not (StackKind.Int32 or StackKind.Native))
        {
            // Any other calculation is one with the address.
            if ((a.Kind == StackKind.Place && !IsPointer(a)) || (b.Kind == StackKind.Place && !IsPointer(b))) throw Refuse("arithmetic with references", instruction);
            if (AsNumber(a, state, ref at) is not { } x || AsNumber(b, state, ref at) is not { } y) return null;
            Push(state, x);
            Push(state, y);
            Calculate(instruction, state, ref at);
            return at is null ? null : Pop(state, instruction);
        }
        ModelValue number = _values.Resize(b.Single, 64, signed: true);
        if (operation is ILOpCode.Add_ovf_un or ILOpCode.Sub_ovf_un)
        {
            // `checked` in C#. Whether the address goes over an end of all memory, nobody knows.
            if (b.Kind == StackKind.Int32 && !(b.Single.IsLiteral && b.Single.Literal <= int.MaxValue)) throw Refuse("a checked calculation with an address and an int", instruction);
            if (AddressOf(a, state, ref at) is not { } address) return null;
            bool isBack = operation == ILOpCode.Sub_ovf_un;
            return Fails(_values.Compare(isBack ? ModelOperation.UnsignedSubtractOverflows : ModelOperation.UnsignedAddOverflows, address, number), "System.OverflowException", state, ref at) ? Moved(a, number, isBack, state, ref at) : null;
        }
        return operation == ILOpCode.And ? Masked(a, number, state, ref at) : Moved(a, number, operation == ILOpCode.Sub, state, ref at);
    }

    /// <summary>Some bits of an address. When only the lowest ones are left out, that is again a pointer, a little before the other one. Everything else is a number.</summary>
    private MemorySlot? Masked(MemorySlot place, ModelValue mask, MemoryState state, ref StepPlace? at)
    {
        if (AddressOf(place, state, ref at) is not { } address) return null;
        ModelValue some = _values.Binary(ModelOperation.And, address, mask);
        if (!mask.IsLiteral || (long)(ulong)mask.Literal >= 0) return new MemorySlot(StackKind.Native, [some]);
        ModelValue left = _values.Binary(ModelOperation.And, address, _values.Literal(64, ~(ulong)mask.Literal));
        return Moved(place, left, true, state, ref at);
    }

    /// <summary>A reference so many bytes further on. Whether it is still in its object is asked when it is used.</summary>
    /// <returns>Null when the way ends here.</returns>
    private MemorySlot? Moved(MemorySlot place, ModelValue bytes, bool back, MemoryState state, ref StepPlace? at)
    {
        if (bytes.IsLiteral && bytes.Literal == 0) return place;
        if (place.Variable is { } variable) throw new NeedsPlace(variable.Variable);
        if (!IsPointer(place) && Sure(place, state, ref at) is null) return null;
        ModelValue offset = place.Leaves[2]!;
        offset = back ? bytes.IsLiteral ? Plus(offset, _values.Literal(64, 0 - bytes.Literal)) : _values.Binary(ModelOperation.Subtract, offset, bytes) : Plus(offset, bytes);
        return PlaceAt(place.Leaves[0]!, place.Leaves[1]!, offset, null) with { Moved = new PlaceMove(offset, 0, null), IsPinned = IsPointer(place), IsInObject = place.IsInObject, IsSlotGiven = place.IsSlotGiven };
    }

    /// <summary>A pointer is a reference that the collector does not follow. So the object has to stay where it is: a variable of a method does, and what <c>fixed</c> holds.</summary>
    /// <returns>Null when the way ends here.</returns>
    private MemorySlot? AsPointer(MemorySlot place, MemoryState state, ref StepPlace? at)
    {
        bool stays = place.IsPinned || place.Variable is not null || (place.Layout is { } layout && IsPointer(layout.Type)) || IsOfMethod(place.Leaves[0]!, state) || _fixed.Contains(place.Leaves[0]!) || IsNull(place)
            || state.Variables.Where((v, i) => v is { Kind: StackKind.Place or StackKind.Object, Variable: null } && IsHeld(i) && v.Leaves[0] == place.Leaves[0]).Any();
        if (stays) return place with { IsPinned = true };
        if (Sure(place, state, ref at) is null) return null;
        // It is the address of now. The collector may move the object at any time, so nobody knows where the pointer leads afterwards.
        ModelValue address = Plus(Of("addressOf", state.Memory, place.Leaves[0]!, place.Leaves[1]!), place.Leaves[2]!);
        state.Memory = Of("ask", state.Memory);
        return PointerTo(address, state);
    }

    /// <summary>The objects behind pointers that were read from a place, and what such pointers become behind a choice. Whoever wrote one there had to ask how long it is good.</summary>
    private readonly HashSet<ModelValue> _readAsPointer = [];

    private bool? _holds;

    /// <summary>Whether the method holds an object with <c>fixed</c> anywhere. Without that, no pointer in it is good for a shorter time than the method runs.</summary>
    private bool Holds => _holds ??= Enumerable.Range(0, _code.Variables.Count).Any(IsHeld);

    /// <summary>
    /// Whether it is known that what a pointer leads to stays where it is, however long somebody has the pointer: it leads to nothing, to variables, to a block of the system or to data of a library, it is a number, or it was read from a place.
    /// Any other can lead to an object that only a <c>fixed</c> holds, here or in a method that calls this one.
    /// </summary>
    private bool StaysAlways(ModelValue on, MemoryState state)
        => (on.IsLiteral && on.Literal == 0) || IsOfMethod(on, state) || _ofSystem.Contains(on) || _readAsPointer.Contains(on) || (on.Operation == ModelOperation.Select && StaysAlways(on.Arguments[1], state) && StaysAlways(on.Arguments[2], state))
            || (on.Operation == ModelOperation.Calculate && RealFunction.All[(int)on.Literal].Name == "Dotnet.dataOf")
            || (on is { Operation: ModelOperation.Part, Arguments: [{ Operation: ModelOperation.Calculate } place] } && RealFunction.All[(int)place.Literal].Name == "Dotnet.Memory.placeAt");

    /// <summary>Where the pointers in a value stand among its parts. A reference is none: the collector follows it.</summary>
    private static IEnumerable<int> PointersIn(MemorySlot value)
    {
        if (value.Variable is not null || value.Known is not null) yield break;
        if (value.Kind == StackKind.Place)
        {
            if (IsPointer(value) && value.Leaves[0] is not null) yield return 0;
            yield break;
        }
        if (value.Layout is not { } layout) yield break;
        for (int i = 0; i < layout.Leaves.Length; i++)
        {
            if (layout.Leaves[i].Kind != LeafKind.Place) continue;
            if (value.Leaves[i] is not null && (layout.TypeOf(i) is not { } type || IsPointer(type))) yield return i;
            i += 2;
        }
    }

    /// <summary>Asks that nobody uses a pointer for too long that is put into an object.</summary>
    private void AskForEnd(MemoryLayout layout, ModelValue?[] leaves, MemoryState state)
    {
        if (!_conditions.Contains(ConditionKind.AddressesEnd) && PointersIn(new MemorySlot(layout.IsPlace ? StackKind.Place : StackKind.Struct, leaves) { Layout = layout }).Any(i => !StaysAlways(leaves[i]!, state))) _conditions.Add(ConditionKind.AddressesEnd);
    }

    /// <summary>A value behind the end of a <c>fixed</c>. Each pointer to an object that is not held any more is an address from then on, and nobody knows where it leads: the collector may move the object at any time.</summary>
    /// <param name="value">The value.</param>
    /// <param name="held">The variable that lets go of its object, or null when all of them do.</param>
    /// <param name="before">The memory in which the addresses are asked for.</param>
    /// <param name="state">What there is.</param>
    private MemorySlot Released(MemorySlot value, int? held, ModelValue before, MemoryState state)
    {
        foreach (int i in PointersIn(value))
        {
            ModelValue on = value.Leaves[i]!;
            if (IsStillThere(on)) continue;
            if (state.Memory == before) state.Memory = Of("ask", before);
            MemorySlot address = PointerTo(Plus(Of("addressOf", before, on, value.Leaves[i + 1]!), value.Leaves[i + 2]!), state);
            value = value with { Leaves = [.. value.Leaves[..i], .. address.Leaves, .. value.Leaves[(i + 3)..]], Moved = null, Safe = null };
        }
        return value;

        // With an empty array, `fixed` gives a null pointer.
        bool IsStillThere(ModelValue on)
            => _fixed.Contains(on) || StaysAlways(on, state) || (on.Operation == ModelOperation.Select && IsStillThere(on.Arguments[1]) && IsStillThere(on.Arguments[2]))
                || (held is not null && state.Variables.Where((v, k) => k != held && IsHeld(k) && v is { Variable: null, Leaves: [{ } other, ..] } && other == on).Any());
    }

    /// <summary>The same for everything that the code can still use.</summary>
    private void Release(int held, CilInstruction instruction, MemoryState state)
    {
        if (state.Variables[held] is not { Variable: null, Leaves: [{ } there, ..] } || (there.IsLiteral && there.Literal == 0)) return;
        ModelValue before = state.Memory;
        for (int i = 0; i < state.Variables.Length; i++)
            if (!IsHeld(i) && state.Variables[i] is { } value && PointersIn(value).Any() && _blocks.IsLiveAfter(instruction.Offset, i)) state.Variables[i] = Released(value, held, before, state);
        for (int i = 0; i < state.Stack.Count; i++) state.Stack[i] = Released(state.Stack[i], held, before, state);
    }

    /// <summary>Whether what a variable leads to stays where it is, as long as the variable has it.</summary>
    private bool IsHeld(int variable) => _code.Variables[variable].IsHeld;

    // ---- vectors --------------------------------------------------------------------------

    /// <summary>Goes on where the address of a place is a multiple of a power of two. Where it is not, the instruction ends the process.</summary>
    /// <returns>False when the way ends here.</returns>
    private bool AskForAligned(MemorySlot place, int bytes, MemoryState state, ref StepPlace? at)
        => AddressOf(place, state, ref at) is { } address && Require(_values.Equal(_values.Binary(ModelOperation.And, address, Number((ulong)bytes - 1)), Number(0)), ref at, Lost, state);

    /// <summary>Reads a vector from a place, which may have to be a multiple of its length.</summary>
    private void LoadLanes(MemoryCall call, int number, bool isAligned, MemoryState state, ref StepPlace? at)
    {
        MemoryLayout layout = LayoutOf(call.Method.Signature.ReturnType, call.Instruction);
        if (PlaceOfLanes(call, number, state, ref at) is { } place && (!isAligned || AskForAligned(place, layout.Size, state, ref at))) Load(place, layout, call.Instruction, state, ref at);
    }

    /// <summary>Writes a vector, or its lowest 64 bits, to a place.</summary>
    private void StoreLanes(MemoryCall call, int vector, int number, bool isAligned, bool isLower, MemoryState state, ref StepPlace? at)
    {
        MemoryLayout layout = LayoutOf(call.Method.Signature.ParameterTypes[vector], call.Instruction);
        if (PlaceOfLanes(call, number, state, ref at) is not { } place || (isAligned && !AskForAligned(place, layout.Size, state, ref at))) return;
        if (!isLower)
        {
            Store(place, layout, call.Given[vector], call.Instruction, state, ref at);
            return;
        }
        Store(place, LayoutOf(_method.Assembly.Types.GetPrimitiveType(PrimitiveTypeCode.UInt64), call.Instruction), new MemorySlot(StackKind.Int64, [BlocksIn(call, vector)[0]]), call.Instruction, state, ref at);
    }
}
