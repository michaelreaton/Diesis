// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System.Linq;
using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <remarks>Bytes as text and back: base64 and hexadecimal. .NET has loops for each width that a processor can have, and a model has functions of the library.</remarks>
internal sealed partial class MemoryTranslator
{
    private const string NoFormat = "System.FormatException";

    private static Meaning? MeaningOfBytesAsText(CilMethod called, int count) => (called.TypeName, called.Name, count) switch
    {
        ("System.Convert", "ToBase64String", 2) when called.Signature.ParameterTypes[0].Kind == CilTypeKind.Generic => static (MemoryTranslator t, MemoryCall call, MemoryState state, ref StepPlace? at) =>
        {
            ModelValue options = call.Given[1].Single;
            if (!t.Fails(t.Less(ModelOperation.UnsignedLess, t._values.Literal(32, 1), options), "System.ArgumentException", state, ref at)) return;
            t.PushBase64(t._values.False, t._values.Equal(options, t._values.Literal(32, 1)), call, state);
        },
        ("System.Buffers.Text.Base64", "EncodeToString", 1) => static (MemoryTranslator t, MemoryCall call, MemoryState state, ref StepPlace? at) => t.PushBase64(t._values.False, t._values.False, call, state),
        ("System.Buffers.Text.Base64Url", "EncodeToString", 1) => static (MemoryTranslator t, MemoryCall call, MemoryState state, ref StepPlace? at) => t.PushBase64(t._values.True, t._values.False, call, state),
        ("System.Convert", "FromBase64String", 1) => static (MemoryTranslator t, MemoryCall call, MemoryState state, ref StepPlace? at) =>
        {
            ModelValue text = call.Given[0].Single;
            if (!t.Fails(t.IsNull(text), "System.ArgumentNullException", state, ref at)) return;
            // Before .NET 11 it makes an array even for no byte, and does not look at bits that belong to no byte.
            bool isOlder = CilMethod.OfType(call.Method.Assembly, call.Method.DeclaringType).Any(static m => m.Name == "FromBase64CharPtr");
            ModelValue read = t._values.Calculate(RealFunction.Named("Dotnet.fromBase64"), t._values.Bool(!isOlder), t.UnitsOf(text, state));
            if (!t.Fails(t._values.Not(t._values.Part(read, 0)), NoFormat, state, ref at)) return;
            t.PushNewBytes(t._values.Part(read, 1), canBeShared: !isOlder, call, state);
        },
        ("System.HexConverter", "ToString", 2) => static (MemoryTranslator t, MemoryCall call, MemoryState state, ref StepPlace? at) =>
            t.PushNewText(t._values.Calculate(RealFunction.Named("Dotnet.toHex"), t.IsLower(call.Given[1]), t.BytesOfSpan(call.Given[0], call, state)), state),
        ("System.HexConverter", "EncodeToUtf16", 3) => static (MemoryTranslator t, MemoryCall call, MemoryState state, ref StepPlace? at) =>
        {
            ModelValue[] from = t.PartsOfSpan(call.Given[0], t.ByteOfBytes, state, call.Instruction), to = t.PartsOfSpan(call.Given[1], CharacterOf(t), state, call.Instruction);
            // .NET does not ask whether there is room, and bytes that stand where the text goes can change on the way.
            ModelValue needs = t._values.Binary(ModelOperation.Multiply, from[3], t._values.Literal(32, 2)), isNothing = t._values.Equal(from[3], t._values.Literal(32, 0));
            ModelValue hasRoom = t._values.And(Not(t.Less(ModelOperation.UnsignedLess, t._values.Literal(32, 0x3FFF_FFFF), from[3])), Not(t.Less(ModelOperation.UnsignedLess, to[3], needs)));
            if (!t.Require(t._values.And(hasRoom, t._values.Or(isNothing, Not(t._values.Equal(from[0], to[0])))), ref at, Lost, state)) return;
            state.Memory = t.Of("writeUnits", state.Memory, to[0], to[1], to[2], t._values.Calculate(RealFunction.Named("Dotnet.toHex"), t.IsLower(call.Given[2]), t.BytesOfSpan(call.Given[0], call, state)));

            ModelValue Not(ModelValue value) => t._values.Not(value);

            static CilType CharacterOf(MemoryTranslator t) => t.CharacterOfText;
        },
        ("System.Convert", "FromHexString", 1) when called.Signature.ParameterTypes[0].Kind == CilTypeKind.Generic && called.Signature.ParameterTypes[0].Arguments[0].Is(PrimitiveTypeCode.Char) => static (MemoryTranslator t, MemoryCall call, MemoryState state, ref StepPlace? at) =>
        {
            ModelValue read = t._values.Calculate(RealFunction.Named("Dotnet.fromHex"), t.UnitsOfSpan(call.Given[0], call, state));
            if (t.Fails(t._values.Not(t._values.Part(read, 0)), NoFormat, state, ref at)) t.PushNewBytes(t._values.Part(read, 1), canBeShared: true, call, state);
        },
        _ => null,
    };

    private void PushBase64(ModelValue isForUrl, ModelValue hasLines, MemoryCall call, MemoryState state)
        => PushNewText(_values.Calculate(RealFunction.Named("Dotnet.toBase64"), isForUrl, hasLines, BytesOfSpan(call.Given[0], call, state)), state);

    private ModelValue IsLower(MemorySlot casing) => _values.Not(_values.Equal(casing.Single, _values.Literal(32, 0)));

    private ModelValue BytesOfSpan(MemorySlot span, MemoryCall call, MemoryState state)
    {
        ModelValue[] parts = PartsOfSpan(span, ByteOfBytes, state, call.Instruction);
        return Of("bytesAt", state.Memory, parts[0], parts[1], parts[2], parts[3]);
    }

    private void PushNewBytes(ModelValue bytes, bool canBeShared, MemoryCall call, MemoryState state)
        => Push(state, OnObject(_method.Assembly.Types.GetSZArrayType(ByteOfBytes), NewArrayOf(ByteOfBytes, bytes, canBeShared, call.Instruction, state)));
}
