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
    private MemorySlot? For(MemoryLayout layout, MemorySlot value, MemoryState state, ref StepPlace? at) => value.Kind == StackKind.Place && KindOf(layout) == StackKind.Native ? AsNumber(value, state, ref at) : Sure(value, state, ref at);

    /// <summary>The address of a place, as a number. There is no way back from it to the place.</summary>
    /// <returns>Null when the way ends here.</returns>
    private ModelValue? AddressOf(MemorySlot place, MemoryState state, ref StepPlace? at)
    {
        if (place.Variable is { } variable) throw new NeedsPlace(variable.Variable);
        if (!IsPointer(place) && Sure(place, state, ref at) is null) return null;
        ModelValue address = AddressIn(state, place);
        state.Memory = Of("ask", state.Memory);
        return address;
    }

    /// <summary>The address that a place has now. Who uses it has to ask the memory afterwards, since the collector may move it until the next time.</summary>
    private ModelValue AddressIn(MemoryState state, MemorySlot place)
    {
        // Of what stays where it is, the address is the same one each time. It is asked as if at the beginning, where all addresses that anybody asked for before have other numbers.
        bool stays = place.Leaves[0] == state.Frame || _fixed.Contains(place.Leaves[0]!);
        if (stays && state.Begin is null) throw new NeedsBegin();
        return Plus(Of("addressOf", stays ? state.Begin! : state.Memory, place.Leaves[0]!, place.Leaves[1]!), place.Leaves[2]!);
    }

    /// <summary>A reference and a number of bytes, as pointers are moved.</summary>
    private MemorySlot? MovedPlace(ILOpCode operation, MemorySlot a, MemorySlot b, CilInstruction instruction, MemoryState state, ref StepPlace? at)
    {
        if (operation == ILOpCode.Sub && a.Kind == StackKind.Place && b.Kind == StackKind.Place) return Distance(b, a, state, ref at) is { } bytes ? new MemorySlot(StackKind.Native, [bytes]) : null;
        if (operation is ILOpCode.Add or ILOpCode.And && a.Kind != StackKind.Place) (a, b) = (b, a);
        if (operation is not (ILOpCode.Add or ILOpCode.Sub or ILOpCode.And) || a.Kind != StackKind.Place || b.Kind is not (StackKind.Int32 or StackKind.Native))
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
    private MemorySlot AsPointer(MemorySlot place, CilInstruction instruction, MemoryState state)
    {
        bool stays = place.IsPinned || place.Variable is not null || (place.Layout is { } layout && IsPointer(layout.Type)) || place.Leaves[0] == state.Frame || _fixed.Contains(place.Leaves[0]!) || IsNull(place)
            || state.Variables.Where((v, i) => v is { Kind: StackKind.Place or StackKind.Object, Variable: null } && IsHeld(i) && v.Leaves[0] == place.Leaves[0]).Any();
        return stays ? place with { IsPinned = true } : throw Refuse("the address of something that can move", instruction);
    }

    /// <summary>Whether what a variable leads to stays where it is, as long as the variable has it.</summary>
    private bool IsHeld(int variable) => _code.Variables[variable].Type.Text.StartsWith("pinned ", System.StringComparison.Ordinal);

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
