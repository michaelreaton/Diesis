// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Linq;
using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <summary>Many elements at once: copies, comparisons, and what makes or empties an array. .NET does these in code of its own for each processor.</summary>
internal sealed partial class MemoryTranslator
{
    private static void Lost(MemoryTranslator t, MemoryState state, StepPlace there) => there.Step = new ReturnStep(t._values.EndLost(t._result));

    /// <summary>A number of elements as a number of bytes or of cells.</summary>
    private ModelValue CountOf(ModelValue elements, MemoryLayout layout) => Times(elements, (ulong)(layout.IsBytes ? layout.Size : layout.Cells.Length));

    /// <summary>Whether so many elements stand at a place. With none, it does not matter where it is.</summary>
    private ModelValue HasElements(ModelValue memory, MemorySlot place, ModelValue count, MemoryLayout layout, CilInstruction instruction)
    {
        (ModelValue on, ModelValue cell, ModelValue offset) = (place.Leaves[0]!, place.Leaves[1]!, place.Leaves[2]!);
        if (layout.IsBytes) return Of("holds", WithoutNumbers(memory), on, cell, offset, count);
        string name = NameOf(_method.Assembly.Types.GetSZArrayType(layout.Type), instruction);
        return Of("holdsCells", WithoutWrites(memory), on, _values.Text(ModelType.Text, name), cell, offset, count, Number((ulong)layout.Cells.Length));
    }

    /// <summary>Copies elements, as if all were read before one is written.</summary>
    /// <returns>False when the way ends here.</returns>
    private bool CopyElements(MemorySlot to, MemorySlot from, ModelValue elements, MemoryLayout layout, CilInstruction instruction, MemoryState state, ref StepPlace? at)
    {
        if ((to.Variable ?? from.Variable) is { } variable) throw new NeedsPlace(variable.Variable);
        ModelValue count = CountOf(elements, layout);
        ModelValue isInside = _values.And(HasElements(state.Memory, from, count, layout, instruction), HasElements(state.Memory, to, count, layout, instruction));
        if (!Require(_values.Or(_values.Equal(elements, Number(0)), isInside), ref at, Lost, state)) return false;
        state.Memory = layout.IsBytes
            ? Of("copy", state.Memory, to.Leaves[0]!, to.Leaves[1]!, to.Leaves[2]!, from.Leaves[0]!, from.Leaves[1]!, from.Leaves[2]!, count)
            : Of("copyCells", state.Memory, to.Leaves[0]!, to.Leaves[1]!, from.Leaves[0]!, from.Leaves[1]!, count);
        return true;
    }

    /// <summary>Writes zeros and nulls over elements.</summary>
    private void ClearElements(MemorySlot place, ModelValue elements, MemoryLayout layout, CilInstruction instruction, MemoryState state, ref StepPlace? at)
    {
        if (place.Variable is { } variable) throw new NeedsPlace(variable.Variable);
        ModelValue count = CountOf(elements, layout);
        if (!Require(_values.Or(_values.Equal(elements, Number(0)), HasElements(state.Memory, place, count, layout, instruction)), ref at, Lost, state)) return;
        state.Memory = layout.IsBytes ? Of("clear", state.Memory, place.Leaves[0]!, place.Leaves[1]!, place.Leaves[2]!, count)
            : Of("clearCells", state.Memory, place.Leaves[0]!, place.Leaves[1]!, count, _values.Cells(MemoryLayout.TextOf(layout.Cells)));
    }

    /// <summary><c>cpblk</c> and <c>initblk</c>: a block of bytes that is copied, or gets one value.</summary>
    private void Block(CilInstruction instruction, MemoryState state, ref StepPlace? at)
    {
        MemorySlot size = Pop(state, instruction);
        if (instruction.Operation == ILOpCode.Cpblk)
        {
            MemorySlot from = PopPlace(state, instruction), into = PopPlace(state, instruction);
            CopyBlock(into, from, size, instruction, state, ref at);
            return;
        }
        MemorySlot value = Pop(state, instruction), place = PopPlace(state, instruction);
        FillBlock(place, value, size, instruction, state, ref at);
    }

    private void CopyBlock(MemorySlot into, MemorySlot from, MemorySlot size, CilInstruction instruction, MemoryState state, ref StepPlace? at)
    {
        ModelValue bytes = SizeOf(size, instruction);
        // Which byte is read first is not said anywhere, so two blocks that share some may give anything.
        if (from.Variable is null && into.Variable is null && !Require(_values.Or(_values.Equal(bytes, Number(0)), AreApart(from, into, bytes)), ref at, Lost, state)) return;
        CopyElements(into, from, bytes, _layouts.Of(_method.Assembly.Types.GetPrimitiveType(PrimitiveTypeCode.Byte)), instruction, state, ref at);
    }

    private void FillBlock(MemorySlot place, MemorySlot value, MemorySlot size, CilInstruction instruction, MemoryState state, ref StepPlace? at)
    {
        ModelValue bytes = SizeOf(size, instruction);
        if (value.Kind != StackKind.Int32) throw Refuse("a number of another type than its parameter", instruction);
        if (place.Variable is { } variable) throw new NeedsPlace(variable.Variable);
        MemoryLayout one = _layouts.Of(_method.Assembly.Types.GetPrimitiveType(PrimitiveTypeCode.Byte));
        if (!Require(_values.Or(_values.Equal(bytes, Number(0)), HasElements(state.Memory, place, bytes, one, instruction)), ref at, Lost, state)) return;
        state.Memory = Of("fill", state.Memory, place.Leaves[0]!, place.Leaves[1]!, place.Leaves[2]!, _values.Resize(_values.Resize(value.Single, 8, signed: false), 64, signed: false), Number(1), bytes);
    }

    private ModelValue SizeOf(MemorySlot size, CilInstruction instruction)
        => size.Kind == StackKind.Int32 ? _values.Resize(size.Single, 64, signed: false) : throw Refuse("a number of another type than its parameter", instruction);

    /// <summary>Whether two blocks of bytes share none.</summary>
    private ModelValue AreApart(MemorySlot a, MemorySlot b, ModelValue bytes)
    {
        ModelValue isOne = _values.And(_values.Equal(a.Leaves[0]!, b.Leaves[0]!), EqualCells(a.Leaves[1]!, b.Leaves[1]!));
        ModelValue isBefore = _values.Not(UnsignedLess(b.Leaves[2]!, Plus(a.Leaves[2]!, bytes))), isBehind = _values.Not(UnsignedLess(a.Leaves[2]!, Plus(b.Leaves[2]!, bytes)));
        return _values.Or(_values.Not(isOne), _values.Or(isBefore, isBehind));
    }

    /// <summary>Whether an object has elements: an array, or a text.</summary>
    private ModelValue HasElements(ModelValue number, MemoryState state, CilInstruction instruction)
    {
        if (_exactTypes.TryGetValue(number, out CilType? exact)) return _values.Bool(exact.Kind == CilTypeKind.Array || exact.Is(PrimitiveTypeCode.String));
        ModelValue memory = WithoutWrites(state.Memory);
        return _values.Or(Of("isOf", memory, number, _values.Text(ModelType.Text, "string")), IsKind(memory, number, CoreType("System.Array"), instruction));
    }

    /// <summary><c>Buffer.BlockCopy</c>: bytes of one array of numbers into another one.</summary>
    private static void CopyBytes(MemoryTranslator t, MemoryCall call, MemoryState state, ref StepPlace? at)
    {
        (MemorySlot from, MemorySlot to) = (call.Given[0], call.Given[2]);
        MemoryLayout first = t.ElementsOf(from, call.Instruction), second = t.ElementsOf(to, call.Instruction);
        if (first.Type.Kind != CilTypeKind.Primitive || second.Type.Kind != CilTypeKind.Primitive || !first.IsBytes || !second.IsBytes) throw t.Refuse("a copy of the bytes of something that is no number", call.Instruction);
        if (!t.Fails(t.IsNull(from.Single), "System.ArgumentNullException", state, ref at) || !t.Fails(t.IsNull(to.Single), "System.ArgumentNullException", state, ref at)) return;
        ModelValue begin = call.Given[1].Single, into = call.Given[3].Single, count = call.Given[4].Single;
        if (!t.Fails(t._values.Or(t.IsNegative(begin), t._values.Or(t.IsNegative(into), t.IsNegative(count))), "System.ArgumentOutOfRangeException", state, ref at)) return;
        ModelValue bytes = Long(count), isLong = t._values.Or(t.UnsignedLess(BytesIn(from, first), t.Plus(Long(begin), bytes)), t.UnsignedLess(BytesIn(to, second), t.Plus(Long(into), bytes)));
        if (!t.Fails(isLong, "System.ArgumentException", state, ref at)) return;
        t.CopyElements(PlaceAt(to.Single, t.Number(0), Long(into), null), PlaceAt(from.Single, t.Number(0), Long(begin), null), bytes, t._layouts.Of(t._method.Assembly.Types.GetPrimitiveType(PrimitiveTypeCode.Byte)), call.Instruction, state, ref at);

        ModelValue Long(ModelValue number) => t._values.Resize(number, 64, signed: false);

        ModelValue BytesIn(MemorySlot array, MemoryLayout element) => t.Times(Long(t.LengthOf(state, array.Single)), (ulong)element.Size);
    }

    private static Meaning? MeaningOfBuffer(CilMethod called, int count) => called.Name switch
    {
        "BlockCopy" when count == 5 && called.Signature.ParameterTypes[0].Text == "System.Array" => CopyBytes,
        "Memmove" or "BulkMoveWithWriteBarrier" when count == 3 => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) =>
        {
            MemoryLayout layout = c.Method.TypeArguments.Count == 1 ? t.LayoutOf(c.TypeArgument, c.Instruction) : t._layouts.Of(t._method.Assembly.Types.GetPrimitiveType(PrimitiveTypeCode.Byte));
            t.CopyElements(t.PlaceIn(c, 0), t.PlaceIn(c, 1), t.NativeIn(c, 2), layout, c.Instruction, s, ref at);
        },
        "ClearWithoutReferences" when count == 2 => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at)
            => t.ClearElements(t.PlaceIn(c, 0), t.NativeIn(c, 1), t._layouts.Of(t._method.Assembly.Types.GetPrimitiveType(PrimitiveTypeCode.Byte)), c.Instruction, s, ref at),
        "Fill" when count == 3 && called.TypeArguments.Count == 1 => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) =>
        {
            MemoryLayout layout = t.LayoutOf(c.TypeArgument, c.Instruction);
            if (!layout.IsBytes || layout.Leaves is not [{ Offset: 0, Kind: LeafKind.Number, Width: <= 64 } only] || only.Bytes != layout.Size) throw t.Refuse("many elements that get a value of more than one part", c.Instruction);
            (MemorySlot place, ModelValue elements) = (t.PlaceIn(c, 0), t.NativeIn(c, 1));
            if (place.Variable is { } variable) throw new NeedsPlace(variable.Variable);
            if (!t.Require(t._values.Or(t._values.Equal(elements, t.Number(0)), t.HasElements(s.Memory, place, t.CountOf(elements, layout), layout, c.Instruction)), ref at, Lost, s)) return;
            ModelValue value = t._values.Resize(t.Narrow(c.Given[2], layout, c.Instruction)[0]!, 64, signed: false);
            s.Memory = t.Of("fill", s.Memory, place.Leaves[0]!, place.Leaves[1]!, place.Leaves[2]!, value, t.Number((ulong)layout.Size), elements);
        },
        "SequenceEqual" when count == 3 && called.TypeArguments.Count == 0 => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) =>
        {
            (MemorySlot a, MemorySlot b, ModelValue bytes) = (t.PlaceIn(c, 0), t.PlaceIn(c, 1), t.NativeIn(c, 2));
            if ((a.Variable ?? b.Variable) is { } variable) throw new NeedsPlace(variable.Variable);
            MemoryLayout one = t._layouts.Of(t._method.Assembly.Types.GetPrimitiveType(PrimitiveTypeCode.Byte));
            ModelValue isInside = t._values.And(t.HasElements(s.Memory, a, bytes, one, c.Instruction), t.HasElements(s.Memory, b, bytes, one, c.Instruction));
            if (t.Require(t._values.Or(t._values.Equal(bytes, t.Number(0)), isInside), ref at, Lost, s))
                t.PushBool(s, t.Of("sameBytes", s.Memory, a.Leaves[0]!, a.Leaves[1]!, a.Leaves[2]!, b.Leaves[0]!, b.Leaves[1]!, b.Leaves[2]!, bytes));
        },
        _ => null,
    };

    /// <summary><c>Span&lt;T&gt;.Clear</c> for elements with objects. For the others its code is followed.</summary>
    private static Meaning? MeaningOfSpan(CilMethod called) => called.Name == "Clear" && !called.IsOpen && !called.Assembly.Library.MemoryLayouts.Of(called.Context.OfType[0]).IsBytes
        ? static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) =>
        {
            MemoryLayout span = t.LayoutOf(MemoryCode.TypeOf(c.Method), c.Instruction);
            ModelValue?[] leaves = t.Read(s, t.PlaceIn(c, 0), span, ref at);
            if (at is null) return;
            MemoryField first = span.Fields.Values.Single(static f => f.Layout.IsPlace), length = span.Fields.Values.Single(static f => !f.Layout.IsPlace);
            t.ClearElements(PlaceAt(leaves[first.First]!, leaves[first.First + 1]!, leaves[first.First + 2]!, null), t._values.Resize(leaves[length.First]!, 64, signed: false), t.LayoutOf(c.Method.Context.OfType[0], c.Instruction), c.Instruction, s, ref at);
        }
        : null;

    // ---- arrays ---------------------------------------------------------------------------

    /// <summary>The elements of an array that is given as an <c>Array</c>. What it has is known from the variable that it comes from.</summary>
    private MemoryLayout ElementsOf(MemorySlot array, CilInstruction instruction)
        => array is { Kind: StackKind.Object, Layout.Type: { Kind: CilTypeKind.Array, Element: { } element } } ? LayoutOf(element, instruction) : throw Refuse("an array of which the code does not say the type", instruction);

    private ModelValue IsNull(ModelValue number) => IsNew(number) ? _values.False : _values.Equal(number, Number(0));

    private ModelValue IsNegative(ModelValue number) => Less(ModelOperation.SignedLess, number, _values.Literal(number.Type.Width, 0));

    private static Meaning? MeaningOfArray(CilMethod called, int count) => called.Name switch
    {
        "get_Length" when count == 0 => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) =>
        {
            t.ElementsOf(c.Given[0], c.Instruction);
            Push(s, StackKind.Int32, t.LengthOf(s, c.Given[0].Single));
        },
        "Clear" when count == 1 => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) =>
        {
            MemoryLayout layout = t.ElementsOf(c.Given[0], c.Instruction);
            ModelValue array = c.Given[0].Single;
            if (!t.Fails(t.IsNull(array), "System.ArgumentNullException", s, ref at) || !t.IsExact(c.Given[0], c.Instruction, s, ref at)) return;
            t.ClearElements(PlaceAt(array, t.Number(0), t.Number(0), null), t._values.Resize(t.LengthOf(s, array), 64, signed: false), layout, c.Instruction, s, ref at);
        },
        "Clear" when count == 3 => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) =>
        {
            MemoryLayout layout = t.ElementsOf(c.Given[0], c.Instruction);
            (ModelValue array, ModelValue index, ModelValue length) = (c.Given[0].Single, c.Given[1].Single, c.Given[2].Single);
            if (!t.Fails(t.IsNull(array), "System.ArgumentNullException", s, ref at) || !t.IsExact(c.Given[0], c.Instruction, s, ref at)) return;
            ModelValue outside = t._values.Or(t._values.Or(t.IsNegative(index), t.IsNegative(length)), t.UnsignedLess(t.LengthOf(s, array), t.Plus(index, length)));
            if (!t.Fails(outside, "System.IndexOutOfRangeException", s, ref at)) return;
            t.ClearElements(t.ElementAt(array, index, layout), t._values.Resize(length, 64, signed: false), layout, c.Instruction, s, ref at);
        },
        "Clone" when count == 0 => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? _) =>
        {
            t.ElementsOf(c.Given[0], c.Instruction);
            ModelValue copy = t.New(s);
            if (t._exactTypes.TryGetValue(c.Given[0].Single, out CilType? exact)) t._exactTypes.TryAdd(copy, exact);
            s.Memory = t.Of("addCopy", s.Memory, c.Given[0].Single);
            Push(s, c.Given[0] with { Leaves = [copy] });
        },
        "CopyTo" when count == 2 && called.Signature.ParameterTypes[1].Is(PrimitiveTypeCode.Int32) => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) =>
        {
            ModelValue length = t.LengthOf(s, c.Given[0].Single);
            CopyArray(t, c with { Given = [c.Given[0], new MemorySlot(StackKind.Int32, [t._values.Literal(32, 0)]), c.Given[1], c.Given[2], new MemorySlot(StackKind.Int32, [length])] }, s, ref at);
        },
        "Copy" when count is 3 or 5 && called.Signature.ParameterTypes[^1].Is(PrimitiveTypeCode.Int32) => CopyArray,
        _ => null,
    };

    /// <summary>An array of objects can be one of a more exact type. What is done with many elements then is another thing, and the model does not say it.</summary>
    private bool IsExact(MemorySlot array, CilInstruction instruction, MemoryState state, ref StepPlace? at) => AskForExactArray(array.Single, array.Layout!.Type.Element!, instruction, state, ref at);

    private MemorySlot ElementAt(ModelValue array, ModelValue index, MemoryLayout layout)
        => layout.IsBytes ? PlaceAt(array, Number(0), CountOf(_values.Resize(index, 64, signed: false), layout), null) : PlaceAt(array, CountOf(_values.Resize(index, 64, signed: false), layout), Number(0), null);

    private static void CopyArray(MemoryTranslator t, MemoryCall call, MemoryState state, ref StepPlace? at)
    {
        bool isShort = call.Given.Length == 3;
        (MemorySlot from, MemorySlot to) = (call.Given[0], call.Given[isShort ? 1 : 2]);
        ModelValue zero = t._values.Literal(32, 0), first = isShort ? zero : call.Given[1].Single, second = isShort ? zero : call.Given[3].Single, length = call.Given[^1].Single;
        MemoryLayout layout = t.ElementsOf(from, call.Instruction);
        if (!t.ElementsOf(to, call.Instruction).Type.SameAs(layout.Type)) throw t.Refuse("a copy between arrays of two types", call.Instruction);
        if (!t.Fails(t.IsNull(from.Single), "System.ArgumentNullException", state, ref at) || !t.Fails(t.IsNull(to.Single), "System.ArgumentNullException", state, ref at)) return;
        if (!t.IsExact(from, call.Instruction, state, ref at) || !t.IsExact(to, call.Instruction, state, ref at)) return;
        ModelValue negative = t._values.Or(t.IsNegative(length), t._values.Or(t.IsNegative(first), t.IsNegative(second)));
        if (!t.Fails(negative, "System.ArgumentOutOfRangeException", state, ref at)) return;
        // Two numbers that are not negative have a sum below 2^32.
        ModelValue tooLong = t._values.Or(t.UnsignedLess(t.LengthOf(state, from.Single), t.Plus(first, length)), t.UnsignedLess(t.LengthOf(state, to.Single), t.Plus(second, length)));
        if (!t.Fails(tooLong, "System.ArgumentException", state, ref at)) return;
        t.CopyElements(t.ElementAt(to.Single, second, layout), t.ElementAt(from.Single, first, layout), t._values.Resize(length, 64, signed: false), layout, call.Instruction, state, ref at);
    }

    /// <summary><c>GC.AllocateArray</c> and <c>GC.AllocateUninitializedArray</c>.</summary>
    private static void NewArrayOfCollector(MemoryTranslator t, MemoryCall call, MemoryState state, ref StepPlace? at)
    {
        ModelValue length = call.Given[0].Single;
        if (!t.Fails(t.IsNegative(length), "System.OverflowException", state, ref at)) return;
        MemoryLayout layout = t.LayoutOf(call.TypeArgument, call.Instruction);
        ModelValue array = t.AddArray(call.TypeArgument, length, call.Instruction, state);
        // What is in the memory that .NET does not clear, nobody knows. An array with objects is always cleared.
        if (call.Method.Name == "AllocateUninitializedArray" && layout.IsBytes) state.Memory = t.Of("forget", state.Memory, array, t.Number(0), t.Number(0), t.CountOf(t._values.Resize(length, 64, signed: false), layout));
        Push(state, t.OnObject(t._method.Assembly.Types.GetSZArrayType(call.TypeArgument), array));
    }

    // ---- texts ----------------------------------------------------------------------------

    private static Meaning? MeaningOfTextEquality(CilMethod called) => called.Signature.ParameterTypes.All(static p => p.Is(PrimitiveTypeCode.String)) && called.Signature.ParameterTypes.Length == (called.IsStatic ? 2 : 1)
        ? static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) =>
        {
            ModelValue same = t.Of("sameText", s.Memory, c.Given[0].Single, c.Given[1].Single);
            t.PushBool(s, c.Method.Name == "op_Inequality" ? t._values.Not(same) : same);
        }
        : null;

    /// <summary>The kinds of <c>StringComparison</c>: two for the culture of the user, two for none, and two that go by the numbers of the characters.</summary>
    private const int LastOfUser = 1, ByNumbers = 4, LastComparison = 5;

    /// <summary><c>string.Equals</c> with a kind of comparison. What two texts are in a culture nobody knows, but a text is always equal to itself, and never to null.</summary>
    private static void EqualTexts(MemoryTranslator t, MemoryCall call, MemoryState state, ref StepPlace? at)
    {
        ModelValue a = call.Given[0].Single, b = call.Given[1].Single, kind = call.Given[2].Single;
        if (!t.Fails(t.UnsignedLess(t._values.Literal(32, LastComparison), kind), "System.ArgumentException", state, ref at)) return;
        ModelValue byNumbers = t.Of("sameText", state.Memory, a, b), isByNumbers = t._values.Equal(kind, t._values.Literal(32, ByNumbers));
        if (kind.IsLiteral && kind.Literal == ByNumbers)
        {
            t.PushBool(state, byNumbers);
            return;
        }
        ModelValue isSame = t._values.Or(t.IsOneObject(a, b), t._values.And(t._values.And(t._values.Not(t.IsNull(a)), t._values.Not(t.IsNull(b))), t.Says("whether two texts are equal in a culture", state)));
        // The first question for the culture of the user leaves the answer in static fields.
        if (!kind.IsLiteral || kind.Literal <= LastOfUser) t.ForgetStatics("System.Globalization.CultureInfo", call.Instruction, state);
        t.PushBool(state, kind.IsLiteral ? isSame : t._values.Select(isByNumbers, byNumbers, isSame));
    }

    /// <summary>Forgets the static fields of a type of .NET, also those of this thread.</summary>
    private void ForgetStatics(string name, CilInstruction instruction, MemoryState state)
    {
        CilType type = CoreType(name);
        ModelValue count = Number((ulong)_layouts.OfStatics(type).Cells.Length);
        string own = NameOf(type, instruction);
        foreach (string one in (string[])[own, own + " (of a thread)"]) state.Memory = Of("forgetCells", state.Memory, _values.Calculate(RealFunction.Named("Dotnet.staticsOf"), _values.Text(ModelType.Text, one)), Number(0), count);
    }

    // ---- comparers ------------------------------------------------------------------------

    /// <summary>Whether two values of a type are equal when they are the same number or text. Of two numbers that are no number, <c>==</c> says something else than <c>Equals</c>.</summary>
    public static bool ComparedAsIs(CilType type) => CodeTypes.Underlying(type) is { Kind: CilTypeKind.Primitive } under && under.Primitive is not (PrimitiveTypeCode.Single or PrimitiveTypeCode.Double or PrimitiveTypeCode.Object or PrimitiveTypeCode.Void);
}
