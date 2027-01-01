// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <remarks>
/// Encodings. .NET has loops for each width that a processor can have, and a second way for what an encoding does not have. Where the code says which encoding it is, a model has functions of the library for all of that.
/// </remarks>
internal sealed partial class MemoryTranslator
{
    private const string ClassOfEncodings = "System.Text.Encoding", ClassOfUtf8 = "System.Text.UTF8Encoding", ClassOfUtf16 = "System.Text.UnicodeEncoding";

    /// <summary>What a model knows of an encoding.</summary>
    /// <param name="Number">The number that .NET gives it.</param>
    /// <param name="IsStrict">Whether it throws for what it does not have.</param>
    /// <param name="Other">The characters that stand for that in any other case.</param>
    /// <param name="IsOfNet">Whether .NET itself decides about that, and no class of the program, and the characters have no zero in them. Null when that is sure.</param>
    private sealed record KnownEncoding(uint Number, ModelValue IsStrict, ModelValue Other, ModelValue? IsOfNet = null);

    /// <summary>Whether a method turns characters into bytes or back for the encoding that it is called on.</summary>
    private static bool IsOfEncoding(CilMethod called)
        => called is { Assembly.Name: "System.Private.CoreLib", IsStatic: false, TypeName: ClassOfEncodings or ClassOfUtf8 or ClassOfUtf8 + ".UTF8EncodingSealed" or "System.Text.ASCIIEncoding" or "System.Text.ASCIIEncoding.ASCIIEncodingSealed" or "System.Text.Latin1Encoding" or "System.Text.Latin1Encoding.Latin1EncodingSealed" or ClassOfUtf16 }
            && (called.Assembly.Metadata.GetMethodDefinition(called.Handle).Attributes & MethodAttributes.MemberAccessMask) == MethodAttributes.Public
            && called.Name is "GetByteCount" or "GetBytes" or "TryGetBytes" or "GetCharCount" or "GetChars" or "TryGetChars" or "GetString" or "GetMaxByteCount" or "GetMaxCharCount"
            && !called.Signature.ParameterTypes.Any(IsPointer);

    private static Meaning? MeaningOfEncoding(CilMethod called) => called is { Name: ".ctor", TypeName: ClassOfUtf8 or "System.Text.ASCIIEncoding" } ? MakeEncoding : !IsOfEncoding(called) ? null : static (MemoryTranslator t, MemoryCall call, MemoryState state, ref StepPlace? at) =>
    {
        string name = call.Method.Name;
        bool isMost = name.StartsWith("GetMax", System.StringComparison.Ordinal), isOptional = name.StartsWith("Try", System.StringComparison.Ordinal);
        ModelValue self = call.Given[0].Single;
        if (t.EncodingOf(self, isDecoding: name is not ("GetByteCount" or "GetBytes" or "TryGetBytes"), state) is not { } encoding || (encoding.IsOfNet is not null && (isMost || isOptional)))
        {
            t.CallAsItIs(call, state, ref at);
            return;
        }
        if (!t.AskForObject(self, state, ref at)) return;
        if (isMost)
        {
            t.MostOf(encoding.Number, call, state, ref at);
            return;
        }
        ModelValue? found = encoding.IsOfNet is not { } isOfNet ? t.Coded(encoding, call, state, ref at)
            : t.Either(isOfNet, state, ref at, (MemoryState s, ref StepPlace? there) => t.Coded(encoding, call, s, ref there), (MemoryState s, ref StepPlace? there) =>
            {
                // A class of the program says what stands for a character that the encoding does not have, or .NET loses its way in a text with a zero.
                t.CallUnknown("virtual " + ProgramBorder.NameOf(call.Method, isNew: false, isOfAnyClass: false), call.Method, call.Given, call.Instruction, s, ref there);
                return there is null ? null : Pop(s).Single;
            });
        if (at is null || found is null) return;
        if (!isOptional)
        {
            Push(state, call.Method.Signature.ReturnType is var type && type.Is(PrimitiveTypeCode.Int32) ? new MemorySlot(StackKind.Int32, [found]) : t.OnObject(type, found));
            return;
        }
        ModelValue hasRoom = t._values.Not(t._values.Equal(found, t._values.Literal(32, uint.MaxValue)));
        MemoryLayout count = t.LayoutOf(t._method.Assembly.Types.GetPrimitiveType(PrimitiveTypeCode.Int32), call.Instruction);
        if (t.Write(state, t.PlaceIn(call, 3), count, [t._values.Select(hasRoom, found, t._values.Literal(32, 0))], ValueSource.Own, call.Instruction, ref at)) t.PushBool(state, hasRoom);

        static MemorySlot Pop(MemoryState s)
        {
            MemorySlot last = s.Stack[^1];
            s.Stack.RemoveAt(s.Stack.Count - 1);
            return last;
        }
    };

    // ---- which encoding it is -------------------------------------------------------------

    /// <summary>What is known of the encoding that a method is called on. Null when its class is not known, or when it is one without functions in the library.</summary>
    private KnownEncoding? EncodingOf(ModelValue number, bool isDecoding, MemoryState state)
    {
        if (ExactOf(number, state) is not { Text: { } name }) return null;
        ModelValue replaced = UnitsOf("\uFFFD");
        ModelValue? isStrict = state.Classes.GetValueOrDefault(number)?.IsStrict;
        switch (name)
        {
            // There is one object of it for `Encoding.UTF8` and one for `Encoding.Default`, and nobody can change them.
            case ClassOfUtf8 + ".UTF8EncodingSealed":
                return new KnownEncoding(Encodings.Utf8, _values.False, replaced);
            case ClassOfUtf8:
                return isStrict is not null ? new KnownEncoding(Encodings.Utf8, isStrict, replaced) : OfAnyErrors();
            case "System.Text.ASCIIEncoding.ASCIIEncodingSealed":
            case "System.Text.ASCIIEncoding" when isStrict is not null:
                return new KnownEncoding(Encodings.Ascii, _values.False, UnitsOf("?"));
            // For a character that it does not have, it takes one that looks alike.
            case "System.Text.Latin1Encoding.Latin1EncodingSealed" when isDecoding:
                return new KnownEncoding(Encodings.Latin1, _values.False, replaced);
            case ClassOfUtf16 when IsOnceSet(number, ClassOfUtf16, "s_littleEndianDefault"):
                return new KnownEncoding(Encodings.Utf16, _values.False, replaced);
            case ClassOfUtf16 when IsOnceSet(number, ClassOfUtf16, "s_bigEndianDefault"):
                return new KnownEncoding(Encodings.Utf16Large, _values.False, replaced);
            default:
                return null;
        }

        // The object says in a field what it does then. Only a copy of an encoding can have something else there than what the constructor has put there.
        KnownEncoding OfAnyErrors()
        {
            string kind = isDecoding ? "Decoder" : "Encoder", field = isDecoding ? "decoderFallback" : "encoderFallback";
            ModelValue errors = ReadField(number, ClassOfUtf8, field), memory = WithoutWrites(state.Memory);
            ModelValue throws = Of("isOf", memory, errors, _values.Text(ModelType.Text, $"System.Text.{kind}ExceptionFallback")), replaces = Of("isOf", memory, errors, _values.Text(ModelType.Text, $"System.Text.{kind}ReplacementFallback"));
            ModelValue other = UnitsOf(ReadField(errors, $"System.Text.{kind}ReplacementFallback", "_strDefault"), state);
            return new KnownEncoding(Encodings.Utf8, throws, _values.Select(throws, _values.EmptyArray(other.Type.Element!), other), _values.Or(throws, _values.And(replaces, _values.Not(_values.Calculate(RealFunction.Named("Dotnet.hasZero"), other)))));
        }

        ModelValue ReadField(ModelValue on, string type, string field)
        {
            MemoryField its = _layouts.OfObject(CoreType(type)).Fields.Values.Single(f => f.Name == field);
            return Of("readObject", state.Memory, on, _values.CellNumber((ulong)its.Cell, field));
        }
    }

    /// <summary><c>new UTF8Encoding(...)</c>. The constructor of <c>Encoding</c> asks the new object itself what stands for a character that it does not have, and here it is known whose answer that is.</summary>
    private static void MakeEncoding(MemoryTranslator t, MemoryCall call, MemoryState state, ref StepPlace? at)
    {
        if (call.Instruction.Operation != ILOpCode.Newobj)
        {
            t.CallAsItIs(call, state, ref at);
            return;
        }
        CilType type = MemoryCode.TypeOf(call.Method);
        ModelValue made = t.New(state);
        t.IsOfClass(made, type, state);
        MemoryLayout layout = t.ObjectLayout(type, call.Instruction);
        state.Memory = t.Of("addObject", state.Memory, t.NameIn(type, call.Instruction), t._values.Cells(MemoryLayout.TextOf(layout.Cells)));
        CilMethod answer = CilMethod.OfType(call.Method.Assembly, call.Method.DeclaringType).Single(static m => m.Name == "SetDefaultFallbacks");
        t.WriteField(made, layout, "_isReadOnly", t._values.Literal(8, 1), call.Instruction, state, ref at);
        t.WriteField(made, layout, "_codePage", t._values.Literal(32, call.Method.TypeName == ClassOfUtf8 ? Encodings.Utf8 : Encodings.Ascii), call.Instruction, state, ref at);
        if (at is null || !Ask(t, state, ref at)) return;
        if (call.Given.Length > 0) t.WriteField(made, layout, "_emitUTF8Identifier", t._values.Resize(call.Given[0].Single, 8, signed: false), call.Instruction, state, ref at);
        ModelValue isStrict = t.StrictBy(call.Method, call.Given)!;
        if (call.Given.Length > 1)
        {
            t.WriteField(made, layout, "_isThrowException", t._values.Resize(call.Given[1].Single, 8, signed: false), call.Instruction, state, ref at);
            if (at is null || t.Either(isStrict, state, ref at, (MemoryState s, ref StepPlace? there) => Ask(t, s, ref there) ? made : null, (MemoryState _, ref StepPlace? _) => made) is null) return;
        }
        if (at is null) return;
        // .NET itself can let others change it, as its `Clone` does: that makes a new one and says that it is not for reading alone.
        bool isForGood = t._code.OriginOf(call.Instruction).Method.Assembly.Name != "System.Private.CoreLib";
        state.Classes = state.Classes.SetItem(made, new KnownClass(type, IsStrict: isForGood ? isStrict : null));
        Push(state, t.OnObject(type, made));

        bool Ask(MemoryTranslator t, MemoryState s, ref StepPlace? there)
        {
            t.CallAsItIs(new MemoryCall(call.Instruction, answer, [t.OnObject(type, made)]), s, ref there);
            return there is not null;
        }
    }

    private void WriteField(ModelValue on, MemoryLayout layout, string name, ModelValue value, CilInstruction instruction, MemoryState state, ref StepPlace? at)
    {
        if (at is null) return;
        MemoryField field = layout.Fields.Values.Single(f => f.Name == name);
        Write(state, PlaceAt(on, _values.CellNumber((ulong)field.Cell, field.Name), Number((ulong)field.Offset), field.Layout), field.Layout, [value], ValueSource.Own, instruction, ref at);
    }

    /// <summary>Whether a new encoding throws for what it does not have. Null for an object that is none.</summary>
    private ModelValue? StrictBy(CilMethod constructor, MemorySlot[] given) => constructor.TypeName switch
    {
        ClassOfUtf8 when given.Length == 2 => _values.Not(_values.Equal(given[1].Single, _values.Literal(32, 0))),
        ClassOfUtf8 or "System.Text.ASCIIEncoding" => _values.False,
        _ => null,
    };

    // ---- what it does ---------------------------------------------------------------------

    /// <summary>Most bytes for so many characters, or most characters for so many bytes.</summary>
    private void MostOf(uint encoding, MemoryCall call, MemoryState state, ref StepPlace? at)
    {
        bool isForBytes = call.Method.Name == "GetMaxByteCount";
        ModelValue count = call.Given[1].Single, one = _values.Literal(32, 1);
        uint most = (encoding, isForBytes) switch
        {
            (Encodings.Utf8, true) => 715_827_881,
            (Encodings.Utf16 or Encodings.Utf16Large, true) => 1_073_741_822,
            (Encodings.Utf8, false) or (_, true) => int.MaxValue - 1,
            _ => int.MaxValue,
        };
        if (!Fails(Less(ModelOperation.UnsignedLess, _values.Literal(32, most), count), "System.ArgumentOutOfRangeException", state, ref at)) return;
        Push(state, StackKind.Int32, (encoding, isForBytes) switch
        {
            (Encodings.Utf8, true) => _values.Binary(ModelOperation.Add, _values.Binary(ModelOperation.Multiply, count, _values.Literal(32, 3)), _values.Literal(32, 3)),
            (Encodings.Utf16 or Encodings.Utf16Large, true) => _values.Binary(ModelOperation.Add, _values.Binary(ModelOperation.Multiply, count, _values.Literal(32, 2)), _values.Literal(32, 2)),
            (Encodings.Utf16 or Encodings.Utf16Large, false) => _values.Binary(ModelOperation.Add, _values.Binary(ModelOperation.Add, _values.Shift(ModelOperation.UnsignedShiftRight, count, one), _values.Binary(ModelOperation.And, count, one)), one),
            (Encodings.Utf8, false) or (_, true) => _values.Binary(ModelOperation.Add, count, one),
            _ => count,
        });
    }

    /// <summary>Takes characters or bytes, and gives them as the other kind.</summary>
    /// <returns>The object or the number that the method gives: -1 when it says that there is no room. Null when the way ends here.</returns>
    private ModelValue? Coded(KnownEncoding encoding, MemoryCall call, MemoryState state, ref StepPlace? at)
    {
        const string wrongPart = "System.ArgumentOutOfRangeException";
        CilType[] types = [.. call.Method.Signature.ParameterTypes];
        MemorySlot[] given = [.. call.Given.Skip(1)];
        string name = call.Method.Name;
        bool isDecoding = name is "GetCharCount" or "GetChars" or "TryGetChars" or "GetString", hasPart = types.Length > 2 && types[1].Is(PrimitiveTypeCode.Int32) && types[2].Is(PrimitiveTypeCode.Int32);
        bool isText = types[0].Is(PrimitiveTypeCode.String), isSpan = !isText && types[0].Kind != CilTypeKind.Array;
        int into = hasPart ? 3 : 1;
        bool hasRoomGiven = types.Length > into, intoArray = hasRoomGiven && types[into].Kind == CilTypeKind.Array;
        ulong size = isDecoding ? 1u : 2u, otherSize = 3 - size;
        ModelValue none = _values.Literal(32, 0);

        // What is read.
        if (!isSpan && !Fails(_values.Or(IsNull(given[0].Single), intoArray ? IsNull(given[into].Single) : _values.False), "System.ArgumentNullException", state, ref at)) return null;
        string? inCode = isSpan && !isDecoding ? KnownTextOf(given[0]) : null;
        ModelValue[]? from = !isSpan ? [given[0].Single, Number(0), Number(0), LengthOf(state, given[0].Single)]
            : inCode is not null ? PartsOfSpan(given[0], CharacterOfText, state, call.Instruction) : SpanIn(given[0], isDecoding ? ByteOfBytes : CharacterOfText, call, state, ref at);
        if (from is null) return null;
        if (hasPart)
        {
            (ModelValue first, ModelValue count) = (given[1].Single, given[2].Single);
            if (!Fails(_values.Or(Less(ModelOperation.SignedLess, first, none), Less(ModelOperation.SignedLess, count, none)), wrongPart, state, ref at)) return null;
            if (!Fails(Less(ModelOperation.SignedLess, _values.Binary(ModelOperation.Subtract, from[3], first), count), wrongPart, state, ref at)) return null;
            from = [from[0], from[1], Times(_values.Resize(first, 64, signed: false), size), count];
        }

        // Where it goes.
        (ModelValue on, ModelValue cell, ModelValue offset, ModelValue room) = (none, none, none, none);
        if (intoArray)
        {
            (ModelValue length, ModelValue first) = (LengthOf(state, given[into].Single), given[into + 1].Single);
            if (!Fails(Less(ModelOperation.UnsignedLess, length, first), wrongPart, state, ref at)) return null;
            (on, cell, offset, room) = (given[into].Single, Number(0), Times(_values.Resize(first, 64, signed: false), otherSize), _values.Binary(ModelOperation.Subtract, length, first));
        }
        else if (hasRoomGiven)
        {
            if (SpanIn(given[into], isDecoding ? CharacterOfText : ByteOfBytes, call, state, ref at) is not { } span) return null;
            (on, cell, offset, room) = (span[0], span[1], span[2], span[3]);
            // What is written could change what is still to be read.
            if (!Require(_values.Or(_values.Equal(room, none), _values.Not(_values.Equal(from[0], on))), ref at, Lost, state)) return null;
        }

        ModelValue read = isText && !hasPart ? UnitsOf(given[0].Single, state) : inCode is not null ? UnitsOf(inCode) : isDecoding ? BytesAt(from, state) : UnitsAt(from, state);
        ModelValue number = _values.Literal(32, encoding.Number);
        string wrong = isDecoding ? "System.Text.DecoderFallbackException" : "System.Text.EncoderFallbackException";
        if (hasRoomGiven)
        {
            ModelValue done = _values.Calculate(RealFunction.Named(isDecoding ? "Dotnet.decodedInto" : "Dotnet.encodedInto"), number, encoding.IsStrict, encoding.Other, room, read);
            ModelValue status = _values.Part(done, 0), written = _values.Part(done, 1);
            bool isOptional = name.StartsWith("Try", System.StringComparison.Ordinal);
            // UTF-16 counts first when it is only to try.
            if (isOptional && encoding.Number is Encodings.Utf16 or Encodings.Utf16Large) written = _values.Select(_values.Equal(status, none), written, _values.EmptyArray(written.Type.Element!));
            state.Memory = Of(isDecoding ? "writeUnits" : "writeBytes", state.Memory, on, cell, offset, written);
            if (!Fails(_values.Equal(status, _values.Literal(32, 2)), wrong, state, ref at)) return null;
            if (isOptional) return _values.Select(_values.Equal(status, none), _values.Length(written), _values.Literal(32, uint.MaxValue));
            return Fails(_values.Equal(status, _values.Literal(32, 1)), "System.ArgumentException", state, ref at) ? _values.Length(written) : null;
        }

        ModelValue made = _values.Calculate(RealFunction.Named(isDecoding ? "Dotnet.decoded" : "Dotnet.encoded"), number, encoding.Other, read);
        if (!Fails(_values.And(encoding.IsStrict, _values.Calculate(RealFunction.Named(isDecoding ? "Dotnet.isBroken" : "Dotnet.hasNoCode"), number, read)), wrong, state, ref at)) return null;
        // No text is so long that it has more bytes than an `int` can count but in UTF-8, and no character for one byte is more than one but where the program says so.
        bool canBeTooMany = isDecoding ? encoding.IsOfNet is not null : encoding.Number != Encodings.Ascii;
        if (canBeTooMany && !Fails(_values.Calculate(RealFunction.Named(isDecoding ? "Dotnet.areTooManyUnits" : "Dotnet.areTooMany"), made), encoding.Number is Encodings.Utf8 ? "System.ArgumentException" : wrongPart, state, ref at)) return null;
        switch (name)
        {
            case "GetByteCount" or "GetCharCount":
                return _values.Length(made);
            case "GetString":
            {
                // Latin-1 makes an object for an array without a byte too, where all others give the one text without a character.
                if (encoding.Number == Encodings.Latin1 && !isSpan) PushText(Of("next", state.Memory), made, Of("addText", state.Memory, _values.TextOf(made)), state);
                else PushNewText(made, state);
                return PopObject(state, _now);
            }
            default:
            {
                CilType element = isDecoding ? CharacterOfText : ByteOfBytes;
                // Without an element, some of them give the array that .NET has for that.
                bool isShared = (!isDecoding && isText && (hasPart || call.Method.TypeName == ClassOfUtf8 + ".UTF8EncodingSealed")) || (isDecoding && encoding.Number == Encodings.Latin1 && !hasPart);
                return NewArrayOf(element, made, isShared, call.Instruction, state);
            }
        }
    }

    private CilType ByteOfBytes => _method.Assembly.Types.GetPrimitiveType(PrimitiveTypeCode.Byte);

    /// <summary>An array with these bytes or characters. With <paramref name="canBeShared"/> it is the one that .NET has when there is none.</summary>
    private ModelValue NewArrayOf(CilType element, ModelValue made, bool canBeShared, CilInstruction instruction, MemoryState state)
    {
        ModelValue isEmpty = canBeShared ? _values.Equal(_values.Length(made), _values.Literal(32, 0)) : _values.False;
        ModelValue array = _values.Select(isEmpty, canBeShared ? EmptyArrayOf(element, instruction, state) : Number(0), New(state));
        state.Memory = _values.Select(isEmpty, state.Memory, Of(element.Is(PrimitiveTypeCode.Char) ? "addUnits" : "addBytes", state.Memory, made));
        _new.Add(array);
        state.Classes = state.Classes.SetItem(array, new KnownClass(_method.Assembly.Types.GetSZArrayType(element), Length: _values.Length(made)));
        return array;
    }

    /// <summary>What <c>Array.Empty</c> gives.</summary>
    private ModelValue EmptyArrayOf(CilType element, CilInstruction instruction, MemoryState state)
        => StandsIn(_method.Assembly.Library.Load(RunMemory.CoreLibrary).Types.GetGenericInstantiation(CoreType("System.Array.EmptyArray`1"), [element]), "System.Array.EmptyArray`1", "Value", instruction, state);

    /// <summary>The object that a field of a class of .NET has from the beginning.</summary>
    private ModelValue StandsIn(CilType type, string name, string field, CilInstruction instruction, MemoryState state)
    {
        CodeAssembly core = _method.Assembly.Library.Load(RunMemory.CoreLibrary);
        if (!core.TryFindType(name, out TypeDefinitionHandle handle)) throw new NotModeledException($"the type {name}", _method.Display);
        FieldDefinitionHandle found = core.Metadata.GetTypeDefinition(handle).GetFields().Single(f => core.Metadata.StringComparer.Equals(core.Metadata.GetFieldDefinition(f).Name, field));
        MemorySlot place = PlaceOfStatic(type, core, found, instruction, state);
        return _values.Calculate(RealFunction.Named("Dotnet.onceSet"), place.Leaves[0]!.Arguments[0], place.Leaves[1]!);
    }
}
