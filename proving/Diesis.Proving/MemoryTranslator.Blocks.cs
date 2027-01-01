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
    private ModelValue HasElements(MemoryState state, MemorySlot place, ModelValue count, MemoryLayout layout, CilInstruction instruction)
    {
        (ModelValue on, ModelValue cell, ModelValue offset) = (place.Leaves[0]!, place.Leaves[1]!, place.Leaves[2]!);
        if (layout.IsBytes) return Of("holds", WithoutNumbers(state.Memory), on, cell, offset, count);
        AskForRow(on, cell, state);
        CilType array = _method.Assembly.Types.GetSZArrayType(layout.Type);
        // A variable that is an array has as many cells as its type says.
        if (CellsInRow(on, array, state) is { } row && (cell.IsLiteral || cell.Operation == ModelOperation.CellNumber) && offset.IsLiteral && offset.Literal == 0 && count.IsLiteral && cell.Literal + count.Literal <= (ulong)row) return _values.True;
        // The same cells are in an array of a more exact type.
        if (ExactOf(on, state) is { } exact && IsArrayLike(exact, array)) array = exact;
        return HoldsElements(WithoutWrites(state.Memory), on, NameIn(array, instruction), cell, offset, count, CanBeOfDerived(array) ? null : layout.Cells.Length);
    }

    /// <summary>
    /// Whether so many cells stand in an array of a type. Without the number of cells that an element has, they are objects, and the array can also be one of a more exact type. They stand in it in the same way.
    /// </summary>
    private ModelValue HoldsElements(ModelValue memory, ModelValue on, ModelValue array, ModelValue cell, ModelValue offset, ModelValue count, int? each)
        => each is { } cells ? Of("holdsCells", memory, on, array, cell, offset, count, Number((ulong)cells)) : Of("holdsObjects", memory, on, array, cell, offset, count);

    /// <summary>Copies elements, as if all were read before one is written.</summary>
    /// <returns>False when the way ends here.</returns>
    private bool CopyElements(MemorySlot to, MemorySlot from, ModelValue elements, MemoryLayout layout, CilInstruction instruction, MemoryState state, ref StepPlace? at, MemoryLayout? taken = null)
    {
        if ((to.Variable ?? from.Variable) is { } variable) throw new NeedsPlace(variable.Variable);
        ModelValue count = CountOf(elements, layout);
        ModelValue isInside = _values.And(HasElements(state, from, count, taken ?? layout, instruction), HasElements(state, to, count, layout, instruction));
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
        if (!Require(_values.Or(_values.Equal(elements, Number(0)), HasElements(state, place, count, layout, instruction)), ref at, Lost, state)) return;
        state.Memory = layout.IsBytes ? Of("clear", state.Memory, place.Leaves[0]!, place.Leaves[1]!, place.Leaves[2]!, count)
            : Of("clearCells", state.Memory, place.Leaves[0]!, place.Leaves[1]!, count, _values.Cells(MemoryLayout.TextOf(layout.Cells)));
    }

    private MemoryLayout OneByte => _layouts.Of(_method.Assembly.Types.GetPrimitiveType(PrimitiveTypeCode.Byte));

    /// <summary>The instruction that copies bytes. Nobody says what it does with two blocks of which one begins in the other, or with null.</summary>
    private void CopyBlock(MemorySlot to, MemorySlot from, ModelValue bytes, CilInstruction instruction, MemoryState state, ref StepPlace? at)
    {
        if (Sure(to, state, ref at) is not { } there || Sure(from, state, ref at) is not { } here) return;
        if ((there.Variable ?? here.Variable) is { } variable) throw new NeedsPlace(variable.Variable);
        ModelValue count = _values.Resize(bytes, 64, signed: false);
        ModelValue isOneCell = _values.And(_values.Equal(there.Leaves[0]!, here.Leaves[0]!), _values.Equal(there.Leaves[1]!, here.Leaves[1]!));
        ModelValue isApart = _values.Or(_values.Not(isOneCell), _values.Or(IsBehind(there.Leaves[2]!, here.Leaves[2]!), IsBehind(here.Leaves[2]!, there.Leaves[2]!)));
        if (Require(_values.And(_values.And(IsNotZero(there, instruction), IsNotZero(here, instruction)), isApart), ref at, Lost, state)) CopyElements(there, here, count, OneByte, instruction, state, ref at);

        ModelValue IsBehind(ModelValue one, ModelValue other) => _values.Not(UnsignedLess(one, _values.Binary(ModelOperation.Add, other, count)));
    }

    /// <summary>The instruction that writes one byte many times.</summary>
    private void FillBlock(MemorySlot place, ModelValue value, ModelValue bytes, CilInstruction instruction, MemoryState state, ref StepPlace? at)
    {
        if (Sure(place, state, ref at) is not { } there) return;
        if (there.Variable is { } variable) throw new NeedsPlace(variable.Variable);
        ModelValue count = _values.Resize(bytes, 64, signed: false);
        if (!Require(_values.And(IsNotZero(there, instruction), _values.Or(_values.Equal(count, Number(0)), HasElements(state, there, count, OneByte, instruction))), ref at, Lost, state)) return;
        state.Memory = Of("fill", state.Memory, there.Leaves[0]!, there.Leaves[1]!, there.Leaves[2]!, _values.Resize(_values.Resize(value, 8, signed: false), 64, signed: false), Number(1), count);
    }

    /// <summary>Whether an object has elements: an array, or a text.</summary>
    private ModelValue HasElements(ModelValue number, MemoryState state, CilInstruction instruction)
    {
        if (ExactOf(number, state) is { } exact && exact.Kind != CilTypeKind.AnyClass) return _values.Bool(exact.Kind == CilTypeKind.Array || exact.Is(PrimitiveTypeCode.String));
        return _values.Or(Of("isOf", WithoutWrites(state.Memory), number, _values.Text(ModelType.Text, "string")), IsKind(state, number, CoreType("System.Array"), instruction));
    }

    /// <summary><c>Buffer.BlockCopy</c>: bytes of one array of numbers into another one.</summary>
    private static void CopyBytes(MemoryTranslator t, MemoryCall call, MemoryState state, ref StepPlace? at)
    {
        (MemorySlot from, MemorySlot to) = (call.Given[0], call.Given[2]);
        if (!(t.ElementsIfKnown(from, call.Instruction, ofAny: true) is { IsBytes: true, Type.Kind: CilTypeKind.Primitive } first) || !(t.ElementsIfKnown(to, call.Instruction, ofAny: true) is { IsBytes: true, Type.Kind: CilTypeKind.Primitive } second))
        {
            t.CallAsItIs(call, state, ref at);
            return;
        }
        if (!t.Fails(t.IsNull(from.Single), "System.ArgumentNullException", state, ref at) || !t.Fails(t.IsNull(to.Single), "System.ArgumentNullException", state, ref at)) return;
        ModelValue begin = call.Given[1].Single, into = call.Given[3].Single, count = call.Given[4].Single;
        if (!t.Fails(t._values.Or(t.IsNegative(begin), t._values.Or(t.IsNegative(into), t.IsNegative(count))), "System.ArgumentOutOfRangeException", state, ref at)) return;
        ModelValue bytes = Long(count), isLong = t._values.Or(t.UnsignedLess(BytesIn(from, first), t.Plus(Long(begin), bytes)), t.UnsignedLess(BytesIn(to, second), t.Plus(Long(into), bytes)));
        if (!t.Fails(isLong, "System.ArgumentException", state, ref at)) return;
        t.CopyElements(PlaceAt(to.Single, t.Number(0), Long(into), null), PlaceAt(from.Single, t.Number(0), Long(begin), null), bytes, t.OneByte, call.Instruction, state, ref at);

        ModelValue Long(ModelValue number) => t._values.Resize(number, 64, signed: false);

        ModelValue BytesIn(MemorySlot array, MemoryLayout element) => t.Times(Long(t.LengthOf(state, array.Single)), (ulong)element.Size);
    }

    private static Meaning? MeaningOfBuffer(CilMethod called, int count) => called.Name switch
    {
        "BlockCopy" when count == 5 && called.Signature.ParameterTypes[0].Text == "System.Array" => CopyBytes,
        "Memmove" or "BulkMoveWithWriteBarrier" when count == 3 => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) =>
        {
            MemoryLayout layout = c.Method.TypeArguments.Count == 1 ? t.LayoutOf(c.TypeArgument, c.Instruction) : t.OneByte;
            t.CopyElements(t.PlaceIn(c, 0), t.PlaceIn(c, 1), t.NativeIn(c, 2), layout, c.Instruction, s, ref at);
        },
        "ClearWithoutReferences" when count == 2 => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at)
            => t.ClearElements(t.PlaceIn(c, 0), t.NativeIn(c, 1), t.OneByte, c.Instruction, s, ref at),
        "Fill" when count == 3 && called.TypeArguments.Count == 1 => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) =>
        {
            MemoryLayout layout = t.LayoutOf(c.TypeArgument, c.Instruction);
            if (!layout.IsBytes || layout.Leaves is not [{ Offset: 0, Kind: LeafKind.Number, Width: <= 64 } only] || only.Bytes != layout.Size) throw t.Refuse("many elements that get a value of more than one part", c.Instruction);
            (MemorySlot place, ModelValue elements) = (t.PlaceIn(c, 0), t.NativeIn(c, 1));
            if (place.Variable is { } variable) throw new NeedsPlace(variable.Variable);
            if (!t.Require(t._values.Or(t._values.Equal(elements, t.Number(0)), t.HasElements(s, place, t.CountOf(elements, layout), layout, c.Instruction)), ref at, Lost, s)) return;
            ModelValue value = t._values.Resize(t.Narrow(c.Given[2], layout, c.Instruction)[0]!, 64, signed: false);
            s.Memory = t.Of("fill", s.Memory, place.Leaves[0]!, place.Leaves[1]!, place.Leaves[2]!, value, t.Number((ulong)layout.Size), elements);
        },
        "SequenceEqual" when count == 3 && called.TypeArguments.Count == 0 => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) =>
        {
            (MemorySlot a, MemorySlot b, ModelValue bytes) = (t.PlaceIn(c, 0), t.PlaceIn(c, 1), t.NativeIn(c, 2));
            if ((a.Variable ?? b.Variable) is { } variable) throw new NeedsPlace(variable.Variable);
            MemoryLayout one = t.OneByte;
            ModelValue isInside = t._values.And(t.HasElements(s, a, bytes, one, c.Instruction), t.HasElements(s, b, bytes, one, c.Instruction));
            if (t.Require(t._values.Or(t._values.Equal(bytes, t.Number(0)), isInside), ref at, Lost, s))
                t.PushBool(s, t.Of("sameBytes", s.Memory, a.Leaves[0]!, a.Leaves[1]!, a.Leaves[2]!, b.Leaves[0]!, b.Leaves[1]!, b.Leaves[2]!, bytes));
        },
        "SequenceCompareTo" or "IndexOf" or "LastIndexOf" when count == 4 && called.TypeArguments.Count == 0 && called.Signature.ParameterTypes[0].Text == "char&" => OnTwoTexts,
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

    /// <summary>Whether two spans have a place in common. .NET takes the difference of two addresses for that, which nobody knows for two objects. But it never puts one over the other.</summary>
    private static void AreOverEachOther(MemoryTranslator t, MemoryCall call, MemoryState state, ref StepPlace? at)
    {
        MemoryLayout element = t.LayoutOf(call.Method.TypeArguments[0], call.Instruction);
        // Of one that is longer than its object nobody knows what it lies over.
        if (t.SpanIn(call.Given[0], call.Method.TypeArguments[0], call, state, ref at) is not { } a || t.SpanIn(call.Given[1], call.Method.TypeArguments[0], call, state, ref at) is not { } b) return;
        ModelValue none = t._values.Literal(32, 0), from = t._values.Binary(ModelOperation.Subtract, b[2], a[2]);
        ModelValue isInFirst = t.UnsignedLess(from, Bytes(a[3])), isInSecond = t.UnsignedLess(t._values.Binary(ModelOperation.Subtract, t.Number(0), Bytes(b[3])), from);
        t.PushBool(state, new[] { t._values.Not(t._values.Equal(b[3], none)), t._values.Equal(a[0], b[0]), t._values.Equal(a[1], b[1]), t._values.Or(isInFirst, isInSecond) }.Aggregate(t._values.Not(t._values.Equal(a[3], none)), t._values.And));

        ModelValue Bytes(ModelValue length) => t.Times(t._values.Resize(length, 64, signed: false), (ulong)element.Size);
    }

    /// <summary>The object, the cell, the offset and the length of a <c>ReadOnlySpan&lt;T&gt;</c>.</summary>
    private ModelValue[] PartsOfSpan(MemorySlot span, CilType element, MemoryState state, CilInstruction instruction)
        => Written(Narrow(span, LayoutOf(_method.Assembly.Library.Load(RunMemory.CoreLibrary).Types.GetGenericInstantiation(CoreType("System.ReadOnlySpan`1"), [element]), instruction), instruction), state, instruction);

    /// <summary>
    /// The same of a span that a call is given, when all its elements are there. Only the code that made a span says how long it is, and with <c>MemoryMarshal.CreateSpan</c> it can say more than there is. .NET does not look then, and reads or
    /// writes what stands behind.
    /// </summary>
    /// <returns>Null when the way ends here.</returns>
    private ModelValue[]? SpanIn(MemorySlot span, CilType element, MemoryCall call, MemoryState state, ref StepPlace? at)
    {
        ModelValue[] parts = PartsOfSpan(span, element, state, call.Instruction);
        return AskForAll(parts, LayoutOf(element, call.Instruction), call.Instruction, state, ref at) ? parts : null;
    }

    /// <summary>Goes on only where all elements are there that a span says it has.</summary>
    /// <param name="span">Its object, its cell, its offset and its length.</param>
    /// <param name="element">What an element is.</param>
    /// <param name="instruction">Who asks.</param>
    /// <param name="state">What there is.</param>
    /// <param name="at">Where steps are written.</param>
    private bool AskForAll(ModelValue[] span, MemoryLayout element, CilInstruction instruction, MemoryState state, ref StepPlace? at)
    {
        if (IsWhole(span, element.Type, state)) return true;
        MemorySlot first = PlaceAt(span[0], span[1], span[2], null);
        ModelValue areThere = HasElements(state, first, CountOf(_values.Resize(span[3], 64, signed: false), element), element, instruction);
        // More than one object stand in an array. One alone can stand anywhere, as in a field.
        if (areThere != _values.True && span[3].IsLiteral && span[3].Literal == 1) areThere = Inside(state.Memory, first, element);
        return Require(_values.Or(_values.Equal(span[3], _values.Literal(32, 0)), areThere), ref at, Lost, state);
    }

    /// <summary>Whether a span is a whole text or a whole array, as it is when the code makes one of these. Then nobody has to ask.</summary>
    private bool IsWhole(ModelValue[] span, CilType element, MemoryState state)
        => span is [{ } on, { IsLiteral: true, Literal: var cell }, { IsLiteral: true, Literal: var offset }, { } length] && cell == 0 && offset == 0 && IsLengthOf(on, length, state)
            && ExactOrNull(on, state) is { } type && (type.Is(PrimitiveTypeCode.String) ? element.Is(PrimitiveTypeCode.Char) : type.Kind == CilTypeKind.Array && type.Element!.SameAs(element));

    /// <summary>Whether a number says how long an object is. That never changes, so it does not matter when it was asked.</summary>
    private bool IsLengthOf(ModelValue on, ModelValue length, MemoryState state)
    {
        if (length.Operation == ModelOperation.Select && length.Arguments[0] == IsNull(on) && length.Arguments[1] == _values.Literal(32, 0)) length = length.Arguments[2];
        return length == LengthOf(state, on) || (length.Operation == ModelOperation.Calculate && RealFunction.All[(int)length.Literal].Name == "Dotnet.Memory.length" && length.Arguments[1] == on);
    }

    // ---- arrays ---------------------------------------------------------------------------

    /// <summary>The elements of an array that is given as an <c>Array</c>. What it has is known from the variable that it comes from.</summary>
    /// <param name="array">The array.</param>
    /// <param name="instruction">Who asks.</param>
    /// <param name="ofAny">Whether an array with several dimensions will do. What is done with some of its elements has other rules there.</param>
    private MemoryLayout ElementsOf(MemorySlot array, CilInstruction instruction, bool ofAny = false)
        => ElementsIfKnown(array, instruction, ofAny) ?? throw Refuse("an array of which the code does not say the type", instruction);

    /// <summary>The same, or null when the variable only says that it is an array.</summary>
    private MemoryLayout? ElementsIfKnown(MemorySlot array, CilInstruction instruction, bool ofAny = false)
        => array is { Kind: StackKind.Object, Layout.Type: { Element: { } element } type } && (type.Kind == CilTypeKind.Array || (ofAny && ArrayMethod.DimensionsOf(type) > 0)) ? LayoutOf(element, instruction) : null;

    /// <summary>For what is the same with every array. A variable that has one as an <c>Array</c> will do.</summary>
    private void AskForArray(MemoryCall call)
    {
        if (call.Given[0].Layout?.Type.Text != "System.Array") ElementsOf(call.Given[0], call.Instruction, ofAny: true);
    }

    private ModelValue IsNull(ModelValue number) => IsNew(number) ? _values.False : _values.Equal(number, Number(0));

    private ModelValue IsNegative(ModelValue number) => Less(ModelOperation.SignedLess, number, _values.Literal(number.Type.Width, 0));

    private static Meaning? MeaningOfArray(CilMethod called, int count) => called.Name switch
    {
        "get_Length" when count == 0 => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) =>
        {
            t.AskForArray(c);
            ModelValue length = t.LengthOf(s, c.Given[0].Single);
            // An array with several dimensions can have more elements than an int says.
            if (c.Given[0].Layout?.Type.Kind != CilTypeKind.Array && !t.Fails(t.IsNegative(length), "System.OverflowException", s, ref at)) return;
            Push(s, StackKind.Int32, length);
        },
        "Clear" when count == 1 => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) =>
        {
            if (t.ElementsIfKnown(c.Given[0], c.Instruction, ofAny: true) is not { } layout)
            {
                t.CallAsItIs(c, s, ref at);
                return;
            }
            ModelValue array = c.Given[0].Single;
            if (!t.Fails(t.IsNull(array), "System.ArgumentNullException", s, ref at)) return;
            t.ClearElements(PlaceAt(array, t.Number(0), t.Number(0), null), t._values.Resize(t.LengthOf(s, array), 64, signed: false), layout, c.Instruction, s, ref at);
        },
        "Clear" when count == 3 => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) =>
        {
            if (t.ElementsIfKnown(c.Given[0], c.Instruction) is not { } layout)
            {
                t.CallAsItIs(c, s, ref at);
                return;
            }
            (ModelValue array, ModelValue index, ModelValue length) = (c.Given[0].Single, c.Given[1].Single, c.Given[2].Single);
            if (!t.Fails(t.IsNull(array), "System.ArgumentNullException", s, ref at)) return;
            ModelValue outside = t._values.Or(t._values.Or(t.IsNegative(index), t.IsNegative(length)), t.UnsignedLess(t.LengthOf(s, array), t.Plus(index, length)));
            if (!t.Fails(outside, "System.IndexOutOfRangeException", s, ref at)) return;
            t.ClearElements(t.ElementAt(array, index, layout), t._values.Resize(length, 64, signed: false), layout, c.Instruction, s, ref at);
        },
        "Clone" when count == 0 => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? _) =>
        {
            t.AskForArray(c);
            t.AddCopy(c.Given[0], s);
        },
        "CopyTo" when count == 2 && called.Signature.ParameterTypes[1].Is(PrimitiveTypeCode.Int32) => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) =>
        {
            if (!t.CanBeCopied(c.Given[0], c.Given[1], c.Instruction))
            {
                t.CallAsItIs(c, s, ref at);
                return;
            }
            ModelValue length = t.LengthOf(s, c.Given[0].Single);
            CopyArray(t, c with { Given = [c.Given[0], new MemorySlot(StackKind.Int32, [t._values.Literal(32, 0)]), c.Given[1], c.Given[2], new MemorySlot(StackKind.Int32, [length])] }, s, ref at);
        },
        "GetLength" or "GetLowerBound" or "GetUpperBound" when count == 1 => AskForDimension,
        "get_Rank" when count == 0 => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) =>
        {
            int dimensions = c.Given[0].Layout?.Type is { } type ? type.Kind == CilTypeKind.Array ? 1 : ArrayMethod.DimensionsOf(type) : 0;
            if (dimensions == 0) t.CallAsItIs(c, s, ref at);
            else Push(s, StackKind.Int32, t._values.Literal(32, (ulong)dimensions));
        },
        "CreateInstance" when count == 2 && called.Signature.ParameterTypes is [{ Text: "System.Type" }, var length] && length.Is(PrimitiveTypeCode.Int32) => NewArrayOfType,
        "Copy" when count is 3 or 5 && called.Signature.ParameterTypes[^1].Is(PrimitiveTypeCode.Int32) => CopyArray,
        _ => null,
    };

    private MemorySlot ElementAt(ModelValue array, ModelValue index, MemoryLayout layout)
        => layout.IsBytes ? PlaceAt(array, Number(0), CountOf(_values.Resize(index, 64, signed: false), layout), null) : PlaceAt(array, CountOf(_values.Resize(index, 64, signed: false), layout), Number(0), null);

    /// <summary>Whether two arrays have elements of one type, or both have objects. Of numbers and structs of two types, .NET makes one of the other where it can.</summary>
    private bool CanBeCopied(MemorySlot from, MemorySlot to, CilInstruction instruction)
        => ElementsIfKnown(from, instruction) is { } first && ElementsIfKnown(to, instruction) is { } second && (second.Type.SameAs(first.Type) || (first.IsObject && second.IsObject));

    private static void CopyArray(MemoryTranslator t, MemoryCall call, MemoryState state, ref StepPlace? at)
    {
        bool isShort = call.Given.Length == 3;
        (MemorySlot from, MemorySlot to) = (call.Given[0], call.Given[isShort ? 1 : 2]);
        ModelValue zero = t._values.Literal(32, 0), first = isShort ? zero : call.Given[1].Single, second = isShort ? zero : call.Given[3].Single, length = call.Given[^1].Single;
        if (!t.CanBeCopied(from, to, call.Instruction))
        {
            t.CallAsItIs(call, state, ref at);
            return;
        }
        MemoryLayout layout = t.ElementsOf(from, call.Instruction);
        if (!t.Fails(t.IsNull(from.Single), "System.ArgumentNullException", state, ref at) || !t.Fails(t.IsNull(to.Single), "System.ArgumentNullException", state, ref at)) return;
        // .NET looks at one array after the other. Two numbers that are not negative have a sum below 2^32.
        if (!t.Fails(t._values.Or(t.IsNegative(length), t.IsNegative(first)), "System.ArgumentOutOfRangeException", state, ref at)) return;
        if (!t.Fails(t.UnsignedLess(t.LengthOf(state, from.Single), t.Plus(first, length)), "System.ArgumentException", state, ref at)) return;
        if (!t.Fails(t.IsNegative(second), "System.ArgumentOutOfRangeException", state, ref at)) return;
        if (!t.Fails(t.UnsignedLess(t.LengthOf(state, to.Single), t.Plus(second, length)), "System.ArgumentException", state, ref at)) return;
        ModelValue count = t._values.Resize(length, 64, signed: false);
        bool isOfOneType = t.ElementsOf(to, call.Instruction).Type.SameAs(layout.Type);
        if (isOfOneType && !t.CanBeOfDerived(to.Layout!.Type))
        {
            t.CopyElements(t.ElementAt(to.Single, second, layout), t.ElementAt(from.Single, first, layout), count, layout, call.Instruction, state, ref at);
            return;
        }
        // An array of a more exact type does not take every object. Where .NET cannot say it from the two types, it looks at one object after the other, and those before the first wrong one are copied then.
        ModelValue memory = WithoutWrites(state.Memory);
        ModelValue takesAll = t._values.Or(isOfOneType ? t.IsExactly(state, to.Single, to.Layout!.Type, call.Instruction) : t._values.False, t._values.Or(t.Of("isSameType", memory, from.Single, to.Single), t.Of("isBelowTypeOf", memory, from.Single, to.Single)));
        ModelValue looks = t._values.Calculate(RealFunction.Named("Dotnet.typeSays"), t.Of("typeOf", memory, from.Single), t._values.Text(ModelType.Text, "CanBeCastInto"), t.Of("typeOf", memory, to.Single));
        if (!t.Fails(t._values.Not(t._values.Or(takesAll, looks)), "System.ArrayTypeMismatchException", state, ref at)) return;
        ModelValue fitting = t._values.Select(takesAll, count, t.Of("fitting", state.Memory, to.Single, from.Single, t._values.Resize(first, 64, signed: false), count));
        t.CopyElements(t.ElementAt(to.Single, second, layout), t.ElementAt(from.Single, first, layout), fitting, t.ElementsOf(to, call.Instruction), call.Instruction, state, ref at, layout);
        if (at is not null) t.Fails(t._values.Not(t._values.Equal(fitting, count)), "System.InvalidCastException", state, ref at);
    }

    /// <summary><c>Array.CreateInstance</c> with a type and a length. What the elements are, a model says when the type stands in the code. Else the type decides it.</summary>
    private static void NewArrayOfType(MemoryTranslator t, MemoryCall call, MemoryState state, ref StepPlace? at)
    {
        ModelValue length = call.Given[1].Single;
        if (!t.Fails(t.IsNull(call.Given[0].Single), "System.ArgumentNullException", state, ref at) || !t.Fails(t.IsNegative(length), "System.ArgumentOutOfRangeException", state, ref at)) return;
        if (t.TypeIn(call, 0, state, ref at) is not { } type) return;
        if (t.NamedType(type) is { } known && CanBeElement(known))
        {
            Push(state, t.OnObject(t._method.Assembly.Types.GetSZArrayType(known), t.AddArray(known, length, call.Instruction, state)));
            return;
        }
        // No array has spans in it, or what stands for a type that is not given yet.
        if (!t.Fails(t.SaysOf(type, "CannotBeElement"), "System.NotSupportedException", state, ref at)) return;
        ModelValue made = t.New(state);
        state.Memory = t.Of("addArrayOf", state.Memory, type, length);
        Push(state, t.OnObject(t.CoreType("System.Array"), made));
    }

    /// <summary>Whether it is sure that there are arrays of a type that the code names.</summary>
    private static bool CanBeElement(CilType type)
    {
        if (type.Kind is CilTypeKind.AnyClass or CilTypeKind.Array) return true;
        if (type.Kind is not (CilTypeKind.Named or CilTypeKind.Generic)) return type.Kind == CilTypeKind.Primitive && IsPrimitive(type);
        (CodeAssembly assembly, TypeDefinitionHandle handle) = (type.Element ?? type).Assembly!.Resolve((type.Element ?? type).Handle);
        return !assembly.IsMissing && !CodeTypes.IsRefStruct(assembly, handle) && assembly.Metadata.GetTypeDefinition(handle).GetGenericParameters().Count == type.Arguments.Length;
    }

    private const string UnclearedPointers = "an array with pointers that .NET does not clear";

    /// <summary><c>GC.AllocateArray</c> and <c>GC.AllocateUninitializedArray</c>.</summary>
    private static void NewArrayOfCollector(MemoryTranslator t, MemoryCall call, MemoryState state, ref StepPlace? at)
    {
        ModelValue length = call.Given[0].Single;
        if (!t.Fails(t.IsNegative(length), "System.OverflowException", state, ref at)) return;
        MemoryLayout layout = t.LayoutOf(call.TypeArgument, call.Instruction);
        // .NET clears no array of these either, and where a pointer in it leads then nobody knows.
        if (call.Method.Name == "AllocateUninitializedArray" && !layout.IsBytes && !layout.HasReferences) throw t.Refuse(UnclearedPointers, call.Instruction);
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

    /// <summary>The two kinds of <c>StringComparison</c> that go by the numbers of the characters. The second takes a small and a large letter for the same.</summary>
    private const int ByNumbers = 4, ByNumbersOfAnyCase = 5;

    /// <summary>
    /// <c>Equals</c>, <c>StartsWith</c> and <c>EndsWith</c> of a text with a kind of comparison that stands in the code and goes by the numbers of the characters. What the others say is a question to a culture, and that of the user can
    /// be a class of the program.
    /// </summary>
    private static void CompareTexts(MemoryTranslator t, MemoryCall call, MemoryState state, ref StepPlace? at)
    {
        ModelValue a = call.Given[0].Single, b = call.Given[1].Single, kind = call.Given[2].Single;
        if (!kind.IsLiteral || (kind.Literal != ByNumbers && kind.Literal != ByNumbersOfAnyCase))
        {
            t.CallAsItIs(call, state, ref at);
            return;
        }
        bool isWhole = call.Method.Name == "Equals", isAnyCase = kind.Literal == ByNumbersOfAnyCase;
        if (!isWhole && (!t.AskForObject(a, state, ref at) || !t.Fails(t.IsNull(b), "System.ArgumentNullException", state, ref at))) return;
        ModelValue result;
        if (isWhole && !isAnyCase) result = t.Of("sameText", state.Memory, a, b);
        else
        {
            ModelValue lengthA = t.LengthOf(state, a), lengthB = t.LengthOf(state, b);
            ModelValue fits = isWhole ? t._values.Equal(lengthA, lengthB) : t._values.Not(t.UnsignedLess(lengthA, lengthB));
            ModelValue from = call.Method.Name == "EndsWith" ? t.Times(t._values.Resize(t._values.Binary(ModelOperation.Subtract, lengthA, lengthB), 64, signed: false), 2) : t.Number(0);
            ModelValue isThere = isAnyCase ? t.AreSameLetters(isWhole ? t.UnitsOf(a, state) : t.Of("unitsAt", state.Memory, a, t.Number(0), from, lengthB), t.UnitsOf(b, state))
                : t.Of("sameBytes", state.Memory, a, t.Number(0), from, b, t.Number(0), t.Number(0), t.Times(t._values.Resize(lengthB, 64, signed: false), 2));
            result = t._values.And(fits, isThere);
            if (isAnyCase) result = t._values.Or(t.IsOneObject(a, b), isWhole ? t._values.And(t._values.And(t._values.Not(t.IsNull(a)), t._values.Not(t.IsNull(b))), result) : result);
        }
        t.PushBool(state, result);
    }

    /// <summary>A new object that is of the same class as another one and has in it what that one has now.</summary>
    private void AddCopy(MemorySlot of, MemoryState state)
    {
        ModelValue copy = New(state);
        // What the copy does for a character that it does not have can be changed, and not so for an encoding that a constructor has made.
        if (state.Classes.TryGetValue(of.Single, out KnownClass? known)) state.Classes = state.Classes.SetItem(copy, known with { IsStrict = null });
        else if ((ExactOf(of.Single, state) ?? (of.Layout?.Type is { } type && !CodeTypes.IsStruct(type) && IsSealed(type) ? type : null)) is { } exact) IsOfClass(copy, exact, state);
        state.Memory = Of("addCopy", state.Memory, of.Single);
        Push(state, of with { Leaves = [copy] });
    }

    /// <summary><c>MemberwiseClone</c>. The lock of an object and its hash code are its own, and no copy has them.</summary>
    private static void CopyOfObject(MemoryTranslator t, MemoryCall call, MemoryState state, ref StepPlace? at)
    {
        ModelValue of = t.ObjectIn(call);
        if (t.AskForObject(of, state, ref at)) t.AddCopy(call.Given[0], state);
    }

    /// <summary>Forgets the static fields of a type of .NET, also those of this thread.</summary>
    private void ForgetStatics(string name, CilInstruction instruction, MemoryState state)
    {
        CilType type = CoreType(name);
        ModelValue count = Number((ulong)_layouts.OfStatics(type).Cells.Length);
        ModelValue own = NameIn(type, instruction);
        foreach (ModelValue one in (ModelValue[])[own, _values.Joined(own, Constant(" (of a thread)"))]) state.Memory = Of("forgetCells", state.Memory, _values.Calculate(RealFunction.Named("Dotnet.staticsOf"), one), Number(0), count);
    }

    // ---- comparers ------------------------------------------------------------------------

    /// <summary>Whether two values of a type are equal when they are the same number or text. Of two numbers that are no number, <c>==</c> says something else than <c>Equals</c>.</summary>
    public static bool ComparedAsIs(CilType type) => CodeTypes.Underlying(type) is { Kind: CilTypeKind.Primitive } under && under.Primitive is not (PrimitiveTypeCode.Single or PrimitiveTypeCode.Double or PrimitiveTypeCode.Object or PrimitiveTypeCode.Void);
}
