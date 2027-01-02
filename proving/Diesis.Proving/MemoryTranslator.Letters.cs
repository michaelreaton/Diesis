// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Linq;
using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <remarks>
/// Small and large letters, and the order that a culture gives to texts. What .NET does with the letters of ASCII stands in its own code. For all others it asks a library of the system, with a table for each culture. A model has a function
/// for that answer: it is always the same for the same text, and nobody says more about it.
/// </remarks>
internal sealed partial class MemoryTranslator
{
    private const string ClassOfLetters = "System.Globalization.TextInfo", ClassOfOrder = "System.Globalization.CompareInfo";

    /// <summary>The object that says for a culture which letters are small and large. Null for the invariant culture, where the library has functions of their own.</summary>
    private ModelValue? LettersOf(ModelValue culture, MemoryState state)
        => SourceOf(culture, state) == FormatSource.Invariant ? null : OfCulture("lettersOf", ClassOfLetters, WithoutNewObjects(state.Memory), culture);

    /// <summary>Whether this is what the invariant culture has for letters, or what .NET has for it in a field.</summary>
    private bool IsOfInvariantLetters(ModelValue letters)
        => IsOnceSet(letters, ClassOfLetters, "Invariant") || (letters.Operation == ModelOperation.Calculate && RealFunction.All[(int)letters.Literal].Name == "Dotnet.Memory.lettersOf" && IsInvariantCulture(letters.Arguments[1]));

    private ModelValue CurrentCulture(MemoryState state) => OfCulture("currentCulture", ClassOfCultures, WithoutNewObjects(state.Memory));

    private static Meaning? MeaningOfLetters(CilMethod called, int count)
    {
        if (!called.IsStatic && called.TypeName == ClassOfLetters && (called.Name, count) is ("get_IsAsciiCasingSameAsInvariant", 0)) return HasPlainLetters;
        if (!called.IsStatic && called.TypeName == ClassOfLetters && (called.Name, count) is ("ChangeCaseCore", 5)) return ChangeLetters;
        bool isLarge = called.Name.StartsWith("ToUpper", StringComparison.Ordinal);
        if (!isLarge && !called.Name.StartsWith("ToLower", StringComparison.Ordinal)) return null;
        CilType[] parameters = [.. called.Signature.ParameterTypes];
        switch (called.Assembly.NameOf(called.DeclaringType))
        {
            case "System.String" when !called.IsStatic && count == 0 && called.Name.EndsWith("Invariant", StringComparison.Ordinal):
            case "System.Char" when called.IsStatic && count == 1 && called.Name.EndsWith("Invariant", StringComparison.Ordinal):
            case ClassOfLetters when called.IsStatic && count == 1 && called.Name.EndsWith("Invariant", StringComparison.Ordinal) && parameters[0].Is(PrimitiveTypeCode.Char):
                return (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) => t.PushInCase(c.Given[0], null, isLarge, s, ref at);
            case "System.String" when !called.IsStatic && count == 0:
            case "System.Char" when called.IsStatic && count == 1:
                return (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) => t.PushInCase(c.Given[0], t.LettersOf(t.CurrentCulture(s), s), isLarge, s, ref at);
            case "System.String" when !called.IsStatic && count == 1 && parameters[0].Text == ClassOfCultures:
            case "System.Char" when called.IsStatic && count == 2 && parameters[1].Text == ClassOfCultures:
                return (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) =>
                {
                    ModelValue culture = c.Given[1].Single;
                    if (t.SourceOf(culture, s) is not (FormatSource.Invariant or FormatSource.Culture)) t.CallAsItIs(c, s, ref at);
                    else t.PushInCase(c.Given[0], t.LettersOf(culture, s), isLarge, s, ref at);
                };
            case ClassOfLetters when !called.IsStatic && count == 1 && (parameters[0].Is(PrimitiveTypeCode.Char) || parameters[0].Is(PrimitiveTypeCode.String)):
                return (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) =>
                {
                    ModelValue letters = t.ObjectIn(c);
                    if (!t.AskForObject(letters, s, ref at)) return;
                    if (c.Method.Signature.ParameterTypes[0].Is(PrimitiveTypeCode.String) && !t.Fails(t.IsNull(c.Given[1].Single), "System.ArgumentNullException", s, ref at)) return;
                    t.PushInCase(c.Given[1], t.IsOfInvariantLetters(letters) ? null : letters, isLarge, s, ref at);
                };
            default:
                return null;
        }
    }

    /// <summary>Whether a culture has the letters of ASCII as the invariant one has them. .NET asks the system for that once, and keeps the answer.</summary>
    private static void HasPlainLetters(MemoryTranslator t, MemoryCall call, MemoryState state, ref StepPlace? at)
    {
        ModelValue letters = t.ObjectIn(call);
        if (!t.AskForObject(letters, state, ref at)) return;
        t._conditions.Add(ConditionKind.PlainCulture);
        t.PushBool(state, t.IsOfInvariantLetters(letters) ? t._values.True : t.Of("hasPlainLetters", WithoutNewObjects(state.Memory), letters));
    }

    /// <summary>Where .NET gives characters to the library of the system, which writes the others to a second place.</summary>
    private static void ChangeLetters(MemoryTranslator t, MemoryCall call, MemoryState state, ref StepPlace? at)
    {
        ModelValue letters = t.ObjectIn(call), length = call.Given[2].Single, large = t._values.Not(t._values.Equal(call.Given[5].Single, t._values.Literal(32, 0)));
        if (!t.AskForObject(letters, state, ref at) || t.UnitsBehind(t.PlaceIn(call, 1), length, call.Instruction, state, ref at) is not { } units || t.Sure(t.PlaceIn(call, 3), state, ref at) is not { } there) return;
        ModelValue changed = t.IsOfInvariantLetters(letters) ? t._values.Calculate(RealFunction.Named("Dotnet.inCase"), large, units) : t.Of("inCase", WithoutNewObjects(state.Memory), letters, large, units);
        t.WriteUnits(there, changed, length, call.Instruction, state, ref at);
    }

    /// <summary>Gives a text or a character with small or with large letters. A text that has them already and is of ASCII alone is given back itself.</summary>
    private void PushInCase(MemorySlot value, ModelValue? letters, bool isLarge, MemoryState state, ref StepPlace? at)
    {
        ModelValue memory = letters is null ? state.Memory : WithoutNewObjects(state.Memory), large = _values.Bool(isLarge);
        if (value.Kind != StackKind.Object)
        {
            ModelValue letter = _values.Resize(value.Single, 16, signed: false);
            Push(state, StackKind.Int32, _values.Resize(Say("letterInCase", letter), 32, signed: false));
            return;
        }
        ModelValue text = value.Single;
        if (!AskForObject(text, state, ref at)) return;
        ModelValue units = UnitsOf(text, state), changed = Say("inCase", units), stays = Say("isInCase", units), before = state.Memory;
        PushText(_values.Select(stays, text, Of("next", before)), changed, _values.Select(stays, before, Of("addText", before, _values.TextOf(changed))), state);

        ModelValue Say(string function, ModelValue of) => letters is null ? _values.Calculate(RealFunction.Named("Dotnet." + function), large, of) : Of(function, memory, letters, large, of);
    }

    // ---- small and large letters as the same ----------------------------------------------

    /// <summary>What goes by the numbers of the characters and takes a small and a large letter for the same.</summary>
    private static Meaning? MeaningOfOrdinal(CilMethod called, int count) => (called.Name, count) switch
    {
        ("EqualsIgnoreCase", 3) => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) =>
        {
            ModelValue length = c.Given[2].Single;
            if (t.UnitsBehind(t.PlaceIn(c, 0), length, c.Instruction, s, ref at) is not { } a || t.UnitsBehind(t.PlaceIn(c, 1), length, c.Instruction, s, ref at) is not { } b) return;
            t.PushBool(s, t.AreSameLetters(a, b));
        },
        ("IndexOfOrdinalIgnoreCase" or "LastIndexOfOrdinalIgnoreCase", 2) => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) =>
        {
            if (t.UnitsOfSpan(c.Given[0], c, s, ref at) is { } all && t.UnitsOfSpan(c.Given[1], c, s, ref at) is { } part) Push(s, StackKind.Int32, t._values.Calculate(RealFunction.Named("Dotnet.indexOfLetters"), t._values.Bool(c.Method.Name[0] == 'L'), all, part));
        },
        _ => null,
    };

    /// <summary>The tables of letters. One is a part of .NET. The other one .NET fills with what the system says of a letter, and asks it only here: it is not in the memory of a model.</summary>
    private static Meaning? MeaningOfTableOfLetters(CilMethod called, int count)
    {
        bool isOfSystem = called.TypeName == "System.Globalization.OrdinalCasing";
        return (called.Name, count) switch
        {
            ("ToUpper" or "ToLower", 1) when isOfSystem => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? _)
                => Push(s, StackKind.Int32, t._values.Resize(t._values.Calculate(RealFunction.Named("Dotnet.ordinalLetter"), t._values.Bool(c.Method.Name == "ToUpper"), t._values.Resize(c.Given[0].Single, 16, signed: false)), 32, signed: false)),
            ("ToUpperOrdinal" or "ToLowerOrdinal", 2) when isOfSystem => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) =>
            {
                if (t.UnitsOfSpan(c.Given[0], c, s, ref at) is { } units) t.WriteUnits(c.Given[1], t._values.Calculate(RealFunction.Named("Dotnet.ordinalInCase"), t._values.Bool(c.Method.Name == "ToUpperOrdinal"), units), t.LengthOfSpan(c.Given[0], s, c), c, s, ref at);
            },
            ("ToUpper" or "ToLower", 1) when called.Signature.ParameterTypes[0] is { Kind: CilTypeKind.Primitive } of && (of.Is(PrimitiveTypeCode.Char) || of.Is(PrimitiveTypeCode.UInt32)) => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) =>
            {
                bool isCharacter = c.Method.Signature.ParameterTypes[0].Is(PrimitiveTypeCode.Char);
                ModelValue letter = isCharacter ? t._values.Resize(t._values.Resize(c.Given[0].Single, 16, signed: false), 32, signed: false) : c.Given[0].Single;
                if (!isCharacter && !t.Fails(t.Less(ModelOperation.UnsignedLess, t._values.Literal(32, 0x10FFFF), letter), "System.ArgumentOutOfRangeException", s, ref at)) return;
                ModelValue other = t._values.Calculate(RealFunction.Named("Dotnet.unicodeLetter"), t._values.Bool(c.Method.Name == "ToUpper"), letter);
                Push(s, StackKind.Int32, isCharacter ? t._values.Resize(t._values.Resize(other, 16, signed: false), 32, signed: false) : other);
            },
            _ => null,
        };
    }

    /// <summary>Writes so many characters into a span that has room for them.</summary>
    private void WriteUnits(MemorySlot span, ModelValue units, ModelValue length, MemoryCall call, MemoryState state, ref StepPlace? at)
    {
        ModelValue[] leaves = Written(Narrow(span, LayoutOf(call.Method.Signature.ParameterTypes[1], call.Instruction), call.Instruction), state, call.Instruction);
        WriteUnits(PlaceAt(leaves[0], leaves[1], leaves[2], null), units, length, call.Instruction, state, ref at);
    }

    private void WriteUnits(MemorySlot place, ModelValue units, ModelValue length, CilInstruction instruction, MemoryState state, ref StepPlace? at)
    {
        if (place.Variable is { } variable) throw new NeedsPlace(variable.Variable);
        ModelValue bytes = Times(_values.Resize(length, 64, signed: false), 2);
        if (Require(_values.Or(_values.Equal(length, _values.Literal(32, 0)), HasElements(state, place, bytes, OneByte, instruction)), ref at, Lost, state))
            state.Memory = Of("writeUnits", state.Memory, place.Leaves[0]!, place.Leaves[1]!, place.Leaves[2]!, units);
    }

    private ModelValue LengthOfSpan(MemorySlot span, MemoryState state, MemoryCall call) => PartsOfSpan(span, CharacterOfText, state, call.Instruction)[3];

    /// <summary>The order of two texts by the numbers of their characters, or the place of one in the other. .NET compares many characters at once, in loops for each width that a processor can have.</summary>
    private static void OnTwoTexts(MemoryTranslator t, MemoryCall call, MemoryState state, ref StepPlace? at)
    {
        if (t.UnitsBehind(t.PlaceIn(call, 0), call.Given[1].Single, call.Instruction, state, ref at) is { } a && t.UnitsBehind(t.PlaceIn(call, 2), call.Given[3].Single, call.Instruction, state, ref at) is { } b)
            Push(state, StackKind.Int32, call.Method.Name == "SequenceCompareTo" ? t._values.Calculate(RealFunction.Named("Dotnet.compareUnits"), a, b) : t._values.Calculate(RealFunction.Named("Dotnet.indexOfUnits"), t._values.Bool(call.Method.Name == "LastIndexOf"), a, b));
    }

    private ModelValue AreSameLetters(ModelValue a, ModelValue b) => _values.Calculate(RealFunction.Named("Dotnet.sameLetters"), a, b);

    /// <summary>So many characters behind a reference.</summary>
    /// <returns>Null when the way ends here.</returns>
    private ModelValue? UnitsBehind(MemorySlot place, ModelValue length, CilInstruction instruction, MemoryState state, ref StepPlace? at)
    {
        if (Sure(place, state, ref at) is not { } there) return null;
        if (there.Variable is { } variable) throw new NeedsPlace(variable.Variable);
        ModelValue none = _values.Literal(32, 0), bytes = Times(_values.Resize(length, 64, signed: false), 2);
        if (!Require(_values.Or(_values.Equal(length, none), HasElements(state, there, bytes, OneByte, instruction)), ref at, Lost, state)) return null;
        return Of("unitsAt", state.Memory, there.Leaves[0]!, there.Leaves[1]!, there.Leaves[2]!, length);
    }

    /// <summary>The characters that stand in a span.</summary>
    /// <returns>Null when the way ends here.</returns>
    private ModelValue? UnitsOfSpan(MemorySlot span, MemoryCall call, MemoryState state, ref StepPlace? at)
        => KnownTextOf(span) is { } known ? UnitsOf(known) : SpanIn(span, CharacterOfText, call, state, ref at) is { } parts ? UnitsAt(parts, state) : null;

    private ModelValue UnitsAt(ModelValue[] span, MemoryState state) => Of("unitsAt", state.Memory, span[0], span[1], span[2], span[3]);

    private CilType CharacterOfText => _method.Assembly.Types.GetPrimitiveType(PrimitiveTypeCode.Char);

    // ---- the order of texts in a culture --------------------------------------------------

    /// <summary>Where .NET asks the library of the system about two texts. What it says without a question, for the same text and for one without a character, stands in the code around it.</summary>
    private static Meaning? MeaningOfOrder(CilMethod called, int count) => (called.Name, count) switch
    {
        ("CompareStringCore", 3) => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) =>
        {
            if (t.TwoTextsIn(c, s, ref at) is var (first, second)) Push(s, StackKind.Int32, t.Of("compareTexts", WithoutNewObjects(s.Memory), t.ObjectIn(c), c.Given[3].Single, first, second));
        },
        ("StartsWithCore" or "EndsWithCore", 4) when IsSpanOfCharacters(called.Signature.ParameterTypes[0]) => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) =>
        {
            if (t.TwoTextsIn(c, s, ref at) is not var (text, part)) return;
            ModelValue[] asked = [t.ObjectIn(c), c.Given[3].Single, t._values.Bool(c.Method.Name == "EndsWithCore"), text, part];
            ModelValue isThere = t.Of("beginsWith", [WithoutNewObjects(s.Memory), .. asked]);
            if (t.WriteLength(c, 4, isThere, isAtEdge: true, asked, s, ref at)) t.PushBool(s, isThere);
        },
        ("IndexOfCore", 5) when IsSpanOfCharacters(called.Signature.ParameterTypes[0]) => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) =>
        {
            if (t.TwoTextsIn(c, s, ref at) is not var (text, part)) return;
            ModelValue isFromEnd = t._values.Equal(c.Given[5].Single, t._values.Literal(32, 0));
            ModelValue[] asked = [t.ObjectIn(c), c.Given[3].Single, isFromEnd, text, part];
            ModelValue index = t.Of("indexInCulture", [WithoutNewObjects(s.Memory), .. asked]);
            if (t.WriteLength(c, 4, t._values.Not(t.Less(ModelOperation.SignedLess, index, t._values.Literal(32, 0))), isAtEdge: false, asked, s, ref at)) Push(s, StackKind.Int32, index);
        },
        _ => null,
    };

    /// <summary>The characters of the first two parameters of a method, which are spans.</summary>
    /// <returns>Null when the way ends here.</returns>
    private (ModelValue First, ModelValue Second)? TwoTextsIn(MemoryCall call, MemoryState state, ref StepPlace? at)
        => UnitsOfSpan(call.Given[1], call, state, ref at) is { } first && UnitsOfSpan(call.Given[2], call, state, ref at) is { } second ? (first, second) : null;

    private static bool IsSpanOfCharacters(CilType type) => type is { Kind: CilTypeKind.Generic, Element.Text: "System.ReadOnlySpan`1", Arguments: [var unit] } && unit.Is(PrimitiveTypeCode.Char);

    /// <summary>Writes how long the piece is that was found, where the call is given a pointer for that.</summary>
    /// <returns>False when the way ends here.</returns>
    private bool WriteLength(MemoryCall call, int parameter, ModelValue isFound, bool isAtEdge, ModelValue[] asked, MemoryState state, ref StepPlace? at)
    {
        MemorySlot pointer = PlaceIn(call, parameter);
        if (Sure(pointer, state, ref at) is not { } there) return false;
        ModelValue wanted = _values.And(IsNotZero(there, call.Instruction), isFound);
        if (wanted == _values.False) return true;
        if (there.Variable is { } variable) throw new NeedsPlace(variable.Variable);
        (ModelValue on, ModelValue cell, ModelValue offset) = (there.Leaves[0]!, there.Leaves[1]!, there.Leaves[2]!);
        if (!Require(_values.Or(_values.Not(IsNotZero(there, call.Instruction)), HasElements(state, there, Number(4), OneByte, call.Instruction)), ref at, Lost, state)) return false;
        state.Memory = _values.Select(wanted, Of("write32", state.Memory, on, cell, offset, Of("lengthInCulture", [WithoutNewObjects(state.Memory), .. asked[..2], _values.Bool(isAtEdge), .. asked[2..]])), state.Memory);
        return true;
    }
}
