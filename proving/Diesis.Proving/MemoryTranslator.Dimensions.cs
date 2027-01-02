// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <summary>Arrays with several dimensions. Their elements stand one after the other as in any other array, the last index changes first, and each dimension has a first index, which is 0 for all that C# makes.</summary>
internal sealed partial class MemoryTranslator
{
    private void CallArrayMethod(CilInstruction instruction, MemoryState state, ref StepPlace? at)
    {
        ArrayMethod method = _code.ArrayMethodAt(instruction);
        MemoryLayout element = LayoutOf(method.Array.Element!, instruction);
        MemorySlot? value = method.Name == "Set" ? Pop(state, instruction) : null;
        var numbers = new ModelValue[method.Dimensions];
        for (int i = numbers.Length - 1; i >= 0; i--) numbers[i] = Pop(state, instruction) is { Kind: StackKind.Int32 } index ? index.Single : throw Refuse("an index of another type", instruction);
        if (method.Name == ".ctor")
        {
            NewArrayOfDimensions(method, element, numbers, instruction, state, ref at);
            return;
        }
        MemorySlot array = Pop(state, instruction);
        if (array.Kind != StackKind.Object) throw Refuse("a value that is no object where one has to be", instruction);
        if (!AskForObject(array.Single, state, ref at)) return;
        ModelValue inside = _values.True, number = Number(0);
        for (int i = 0; i < numbers.Length; i++)
        {
            (ModelValue count, ModelValue first) = DimensionOf(state, array.Single, Number((ulong)i));
            ModelValue index = first.IsLiteral && first.Literal == 0 ? numbers[i] : _values.Binary(ModelOperation.Subtract, numbers[i], first);
            inside = _values.And(inside, UnsignedLess(index, count));
            ModelValue wide = _values.Resize(index, 64, signed: false);
            number = i == 0 ? wide : Plus(_values.Binary(ModelOperation.Multiply, number, _values.Resize(count, 64, signed: false)), wide);
        }
        if (!Fails(_values.Not(inside), "System.IndexOutOfRangeException", state, ref at)) return;
        if (value is null ? method.Name != "Get" && !AskForExactArray(array.Single, method.Array, instruction, state, ref at)
            : value.Kind == StackKind.Object && !AskForRoom(array.Single, method.Array, value.Single, instruction, state, ref at)) return;
        MemorySlot place = element.IsBytes ? PlaceAt(array.Single, Number(0), Times(number, (ulong)element.Size), element) : PlaceAt(array.Single, Times(number, (ulong)element.Cells.Length), Number(0), element);
        if (value is not null) Store(place, element, value, instruction, state, ref at);
        else if (method.Name == "Get") Load(place, element, instruction, state, ref at);
        else Push(state, place);
    }

    private void NewArrayOfDimensions(ArrayMethod method, MemoryLayout element, ModelValue[] counts, CilInstruction instruction, MemoryState state, ref StepPlace? at)
    {
        // .NET takes one number after the other.
        if (!Fails(IsNegative(counts[0]), "System.OverflowException", state, ref at)) return;
        ModelValue all = counts[0];
        for (int i = 1; i < counts.Length; i++)
        {
            if (!Fails(IsNegative(counts[i]), "System.OverflowException", state, ref at)) return;
            ModelValue product = all.IsLiteral && counts[i].IsLiteral ? Number((ulong)(all.Literal * counts[i].Literal)) : _values.Binary(ModelOperation.Multiply, _values.Resize(all, 64, signed: false), _values.Resize(counts[i], 64, signed: false));
            // No array has more elements, also when one of the other dimensions has none.
            if (!Fails(_values.Not(UnsignedLess(product, Number(1UL << 32))), "System.OutOfMemoryException", state, ref at)) return;
            all = _values.Resize(product, 32, signed: false);
        }
        ModelValue name = NameIn(method.Array, instruction), made = New(state);
        IsOfClass(made, method.Array, state);
        state.Memory = element.IsBytes ? Of("addNumbers", state.Memory, name, Number((ulong)element.Size), all) : Of("addArray", state.Memory, name, _values.Cells(MemoryLayout.TextOf(element.Cells)), all);
        for (int i = 0; i < counts.Length; i++) state.Memory = Of("setDimension", state.Memory, made, Number((ulong)i), counts[i]);
        Push(state, OnObject(method.Array, made));
    }

    /// <summary>How many elements a dimension has, and its first index. No write changes them.</summary>
    private (ModelValue Count, ModelValue First) DimensionOf(MemoryState state, ModelValue array, ModelValue dimension)
    {
        ModelValue memory = WithoutWrites(state.Memory);
        while (dimension.IsLiteral && memory.Operation == ModelOperation.Calculate && RealFunction.All[(int)memory.Literal].Name == "Dotnet.Memory.setDimension" && memory.Arguments[1] == array)
        {
            if (memory.Arguments[2] == dimension) return (memory.Arguments[3], _values.Literal(32, 0));
            memory = WithoutWrites(memory.Arguments[0]);
        }
        memory = WithoutWrites(state.Memory);
        return (Of("dimension", memory, array, dimension), Of("firstIndex", memory, array, dimension));
    }

    /// <summary><c>GetLength</c>, <c>GetLowerBound</c> and <c>GetUpperBound</c>, which go by the number of a dimension.</summary>
    private static void AskForDimension(MemoryTranslator t, MemoryCall call, MemoryState state, ref StepPlace? at)
    {
        (CilType? type, ModelValue array, ModelValue number) = (call.Given[0].Layout?.Type, call.Given[0].Single, call.Given[1].Single);
        int dimensions = type?.Kind == CilTypeKind.Array ? 1 : ArrayMethod.DimensionsOf(type);
        if (dimensions == 0)
        {
            t.CallAsItIs(call, state, ref at);
            return;
        }
        if (!t.Fails(t._values.Not(t.UnsignedLess(number, t._values.Literal(32, (ulong)dimensions))), "System.IndexOutOfRangeException", state, ref at)) return;
        (ModelValue count, ModelValue first) = dimensions == 1 ? (t.LengthOf(state, array), t._values.Literal(32, 0)) : t.DimensionOf(state, array, t._values.Resize(number, 64, signed: false));
        ModelValue last = t._values.Binary(ModelOperation.Subtract, count, t._values.Literal(32, 1));
        Push(state, StackKind.Int32, call.Method.Name switch { "GetLength" => count, "GetLowerBound" => first, _ => first.IsLiteral && first.Literal == 0 ? last : t.Plus(first, last) });
    }
}
