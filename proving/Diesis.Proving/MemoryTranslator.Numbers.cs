// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System.Linq;
using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <remarks>Whole numbers out of texts: <c>int.Parse</c>, <c>TryParse</c> and all that ends in the same loop of .NET over the digits. A model has one function of the library for that loop.</remarks>
internal sealed partial class MemoryTranslator
{
    private static Meaning? MeaningOfNumbers(CilMethod called, int count)
        => called is { Name: "TryParseBinaryIntegerStyle", TypeArguments: [var unit, var number] } && count is 4 or 5 && unit.Is(PrimitiveTypeCode.Char) && IsWholeNumber(number) ? ReadWholeNumber : null;

    /// <summary>The loop over the digits. Since .NET 11 it also gives how many characters it has read.</summary>
    private static void ReadWholeNumber(MemoryTranslator t, MemoryCall call, MemoryState state, ref StepPlace? at)
    {
        CilType type = call.Method.TypeArguments[1];
        MemoryLayout layout = t.LayoutOf(type, call.Instruction), length = t.LayoutOf(t._method.Assembly.Types.GetPrimitiveType(PrimitiveTypeCode.Int32), call.Instruction);
        ModelValue styles = call.Given[1].Single, info = call.Given[2].Single;
        int bits = layout.Leaves[0].Width;
        if (t.UnitsOfSpan(call.Given[0], call, state, ref at) is not { } units) return;
        bool isNewer = call.Given.Length == 5, isSigned = type.Primitive is PrimitiveTypeCode.SByte or PrimitiveTypeCode.Int16 or PrimitiveTypeCode.Int32 or PrimitiveTypeCode.Int64 or PrimitiveTypeCode.IntPtr;
        // Without a sign, the culture is not asked.
        ModelValue hasSign = t._values.Not(t._values.Equal(t._values.Binary(ModelOperation.And, styles, t._values.Literal(32, 4)), t._values.Literal(32, 0)));
        if (!t.Fails(t._values.And(hasSign, t.IsNull(info)), "System.NullReferenceException", state, ref at)) return;
        ModelValue[] signs = t.SourceOf(info, state) == FormatSource.Invariant ? [t._values.True, t._values.False, t.UnitsOf("+"), t.UnitsOf("-")]
            : [HasField("_hasInvariantNumberSigns"), HasField("_allowHyphenDuringParsing"), TextIn("_positiveSign"), TextIn("_negativeSign")];
        ModelValue read = t._values.Calculate(RealFunction.Named("Dotnet.readWhole"), [t._values.Bool(isNewer), t._values.Literal(32, (uint)bits), t._values.Bool(isSigned), styles, .. signs, units]);
        if (!t.Write(state, t.PlaceIn(call, 3), layout, [t._values.Resize(t._values.Part(read, 1), bits, signed: false)], ValueSource.Own, call.Instruction, ref at)) return;
        if (isNewer && !t.Write(state, t.PlaceIn(call, 4), length, [t._values.Part(read, 2)], ValueSource.Own, call.Instruction, ref at)) return;
        Push(state, StackKind.Int32, t._values.Part(read, 0));

        ModelValue HasField(string name) => t._values.Not(t._values.Equal(t.Of("read8", state.Memory, info, CellOf(name), t.Number((ulong)FieldNamed(name).Offset)), t._values.Literal(8, 0)));

        ModelValue TextIn(string name) => t.UnitsOf(t.Of("readObject", state.Memory, info, CellOf(name)), state);

        ModelValue CellOf(string name) => t._values.CellNumber((ulong)FieldNamed(name).Cell, name);

        MemoryField FieldNamed(string name) => t._layouts.OfObject(t.CoreType(ClassOfNumberFormats)).Fields.Values.Single(f => f.Name == name);
    }
}
