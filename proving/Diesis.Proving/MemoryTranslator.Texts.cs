// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Collections.Immutable;
using System.Globalization;
using System.Linq;
using System.Reflection.Metadata;
using System.Text;

namespace Diesis.Proving;

/// <remarks>
/// Texts that are made of others and of numbers: <c>a + b</c>, <c>$"{count} of {limit}"</c>, <c>string.Format</c> and <c>ToString()</c> of a whole number. .NET writes the characters into a buffer and makes a text of that at the end. A
/// model has only the text, by its characters. They are a value of the model and stand in no memory until then.
/// </remarks>
internal sealed partial class MemoryTranslator
{
    private static readonly ModelType CharactersOfText = ModelType.ArrayOf(ModelType.Bits16);

    private ModelValue NoCharacters => _values.EmptyArray(ModelType.Bits16);

    // ---- characters -----------------------------------------------------------------------

    /// <summary>Characters that stand in the code.</summary>
    private ModelValue UnitsOf(string text) => text.Length == 0 ? NoCharacters : _values.Units(_values.Characters(text));

    /// <summary>The text that characters are which stand in the code. Null when they come from elsewhere.</summary>
    private static string? KnownUnits(ModelValue units)
        => units.Operation == ModelOperation.EmptyArray ? "" : units is { Operation: ModelOperation.Units, Arguments: [{ Operation: ModelOperation.Text, Name: { } text }] } ? text : null;

    /// <summary>The text of the code that an object is. Null when it is another one, or not known.</summary>
    private static string? KnownTextOf(ModelValue number)
        => number is { Operation: ModelOperation.Calculate, Arguments: [_, { Operation: ModelOperation.Text, Name: { } text }] } && RealFunction.All[(int)number.Literal].Name == "Dotnet.literal" ? text : null;

    /// <summary>The characters of a text. Null has none.</summary>
    private ModelValue UnitsOf(ModelValue text, MemoryState state)
        => text.IsLiteral && text.Literal == 0 ? NoCharacters : KnownTextOf(text) is { } known ? UnitsOf(known) : state.Classes.GetValueOrDefault(text)?.Units ?? Of("unitsOf", state.Memory, text);

    /// <summary>Some characters with others behind them. Those of the code that come together are one text.</summary>
    private ModelValue Joined(ModelValue units, ModelValue more)
    {
        if (KnownUnits(more) is not { } second) return _values.Append(units, more);
        if (KnownUnits(units) is { } first) return UnitsOf(first + second);
        return units.Operation == ModelOperation.Append && KnownUnits(units.Arguments[1]) is { } last ? _values.Append(units.Arguments[0], UnitsOf(last + second)) : _values.Append(units, more);
    }

    /// <summary>Whether there is at least one character, as far as the code itself says it.</summary>
    private static bool IsSurelyNotEmpty(ModelValue units) => units.Operation switch
    {
        ModelOperation.Append => units.Arguments.Any(IsSurelyNotEmpty),
        ModelOperation.Select => units.Arguments.Skip(1).All(IsSurelyNotEmpty),
        ModelOperation.Elements => true,
        ModelOperation.Calculate => RealFunction.All[(int)units.Literal].Name switch
        {
            "Dotnet.decimal" or "Dotnet.hexadecimal" or "Dotnet.binary" or "Dotnet.signed" => true,
            "Dotnet.enumUnits" => IsSurelyNotEmpty(units.Arguments[4]),
            "Dotnet.aligned" => (units.Arguments[1].IsLiteral && units.Arguments[1].Literal != 0) || IsSurelyNotEmpty(units.Arguments[0]),
            _ => false,
        },
        _ => KnownUnits(units) is { Length: > 0 },
    };

    private CilType TypeOfText => _method.Assembly.Types.GetPrimitiveType(PrimitiveTypeCode.String);

    /// <summary>Gives a text of which the characters are known.</summary>
    /// <param name="text">The object.</param>
    /// <param name="units">Its characters.</param>
    /// <param name="memory">The memory with it.</param>
    /// <param name="state">What there is.</param>
    /// <param name="canBeNull">Whether the object is null on some way. Then it has no characters there.</param>
    private void PushText(ModelValue text, ModelValue units, ModelValue memory, MemoryState state, bool canBeNull = false)
    {
        if (!canBeNull) _new.Add(text);
        // Two texts that are made on two ways can have the same number.
        state.Classes = state.Classes.SetItem(text, new KnownClass(TypeOfText, OrNull: canBeNull, Length: KnownUnits(units) is { } known ? _values.Literal(32, (UInt128)known.Length) : _values.Length(units), Units: units));
        state.Memory = memory;
        Push(state, OnObject(TypeOfText, text));
    }

    /// <summary>A new text with these characters. Without one it is the one that .NET has for that.</summary>
    private void PushNewText(ModelValue units, MemoryState state)
    {
        if (units.Operation == ModelOperation.EmptyArray) PushText(_values.Calculate(RealFunction.Named("Dotnet.emptyText")), units, Of("makeText", state.Memory, units), state);
        else if (IsSurelyNotEmpty(units)) PushText(Of("next", state.Memory), units, Of("addText", state.Memory, _values.TextOf(units)), state);
        else PushText(Of("madeText", state.Memory, units), units, Of("makeText", state.Memory, units), state);
    }

    /// <summary>Characters of which nobody says what they are. They depend on the value, on its format and on who says how a number is written.</summary>
    private ModelValue SomeUnits(IEnumerable<ModelValue> value, string? format, ModelValue provider, MemoryState state)
    {
        foreach (ModelValue one in value) Tell(one, state);
        Tell(provider, state);
        Tell(_values.Text(ModelType.Text, format ?? ""), state);
        ModelValue units = _values.Units(Of("unknownText", state.Memory));
        state.Memory = Of("ask", state.Memory);
        return units;
    }

    // ---- a + b ----------------------------------------------------------------------------

    /// <summary><c>string.Concat</c> of some texts. When all but one have no character, .NET gives that one, and no new text.</summary>
    private static void JoinTexts(MemoryTranslator t, MemoryCall call, MemoryState state, ref StepPlace? at)
    {
        ModelValue[] parts = [.. call.Given.Select(static g => g.Single).Where(p => !(p.IsLiteral && p.Literal == 0) && KnownTextOf(p) != "")];
        ModelValue[] units = [.. parts.Select(p => t.UnitsOf(p, state))];
        ModelValue all = units.Aggregate(t.NoCharacters, t.Joined);
        if (units.Count(IsSurelyNotEmpty) > 1 || parts.Length == 0)
        {
            t.PushNewText(all, state);
            return;
        }
        ModelValue before = state.Memory, made = Of("next"), with = Of("addText", t._values.TextOf(all)), none = t._values.Calculate(RealFunction.Named("Dotnet.emptyText"));
        ModelValue[] isEmpty = [.. parts.Select((p, i) => IsSurelyNotEmpty(units[i]) ? t._values.False : t._values.Or(t.IsNull(p), t._values.Equal(t.LengthOf(state, p), t._values.Literal(32, 0))))];
        // From the last part to the first: what it is when those before have no character.
        (ModelValue text, ModelValue memory, ModelValue areEmpty) = (none, Of("makeText", t.NoCharacters), t._values.True);
        for (int i = parts.Length - 1; i >= 0; i--)
        {
            text = t._values.Select(isEmpty[i], text, t._values.Select(areEmpty, parts[i], made));
            memory = t._values.Select(isEmpty[i], memory, t._values.Select(areEmpty, before, with));
            areEmpty = t._values.And(isEmpty[i], areEmpty);
        }
        t.PushText(text, all, memory, state);

        ModelValue Of(string function, params ModelValue[] arguments) => t.Of(function, [before, .. arguments]);
    }

    // ---- who says how a number is written -------------------------------------------------

    private const string ClassOfCultures = "System.Globalization.CultureInfo", ClassOfNumberFormats = "System.Globalization.NumberFormatInfo", ClassOfDateFormats = "System.Globalization.DateTimeFormatInfo";

    /// <summary>What a model knows of an <c>IFormatProvider</c>.</summary>
    private enum FormatSource
    {
        /// <summary>It is null, and the culture of the thread says it.</summary>
        Thread,

        /// <summary><c>CultureInfo.InvariantCulture</c>, which nobody can change.</summary>
        Invariant,
        Culture,
        Numbers,
        Dates,

        /// <summary>It can be of a class of the program.</summary>
        Unknown,
    }

    private FormatSource SourceOf(ModelValue provider, MemoryState state)
        => provider.IsLiteral && provider.Literal == 0 ? FormatSource.Thread : IsInvariantCulture(provider) || provider == _values.Calculate(RealFunction.Named("Dotnet.invariantNumbers")) ? FormatSource.Invariant : ExactOf(provider, state)?.Text switch
        {
            ClassOfCultures => FormatSource.Culture,
            ClassOfNumberFormats => FormatSource.Numbers,
            // It knows nothing of numbers, and then the thread is asked.
            ClassOfDateFormats => FormatSource.Thread,
            _ => FormatSource.Unknown,
        };

    /// <summary>Whether it is a class of .NET that only has the signs and the names with which numbers and dates are written.</summary>
    public static bool IsFormatOfNet(CilType type) => type is { Kind: CilTypeKind.Named, Text: ClassOfCultures or ClassOfNumberFormats or ClassOfDateFormats, Assembly: { } from } && CilMethod.DefinitionOf(type, from).Assembly.IsPartOfDotnet;

    private bool IsInvariantCulture(ModelValue number) => IsOnceSet(number, ClassOfCultures, "s_InvariantCultureInfo");

    /// <summary>Whether this is the object that stands in a field of a class of .NET from the beginning.</summary>
    private bool IsOnceSet(ModelValue number, string name, string field)
        => number is { Operation: ModelOperation.Calculate, Arguments: [{ Name: { } its }, { } cell] } && its == name && RealFunction.All[(int)number.Literal].Name == "Dotnet.onceSet"
            && _layouts.OfStatics(CoreType(name)).Fields.Values.Any(f => f.Name == field && (ulong)f.Cell == (ulong)cell.Literal);

    /// <summary>An object that only the system knows or that .NET has made before, and that is of exactly this class.</summary>
    private ModelValue OfCulture(string function, string name, params ModelValue[] arguments) => OfCulture(Of(function, arguments), name);

    private ModelValue OfInvariantCulture(string function, string name) => OfCulture(_values.Calculate(RealFunction.Named(function)), name);

    private ModelValue OfCulture(ModelValue found, string name)
    {
        _conditions.Add(ConditionKind.PlainCulture);
        _new.Add(found);
        _classesOfValues.TryAdd(found, CoreType(name));
        return found;
    }

    /// <summary>The memory before new objects were made in it. They do not change the culture of the thread, and neither does what is written into them.</summary>
    private static ModelValue WithoutNewObjects(ModelValue memory)
    {
        while (memory.Operation == ModelOperation.Calculate && RealFunction.All[(int)memory.Literal].Name["Dotnet.Memory.".Length..] is var name
            && (IsQuestion("Dotnet.Memory." + name) || name is "addText" or "makeText" or "makeNumberText" or "makeEnumText" or "makeWrittenNumber" or "withText" or "giveText" or "addObject" or "addNumbers" or "addArray" or "addArrayOf" or "addBytes" or "addUnits" or "addThrown" or "addBlankText" or "push" or "pushBytes" or "pushArray"
                || (name.StartsWith("write", StringComparison.Ordinal) && IsNext(memory.Arguments[1])))) memory = memory.Arguments[0];
        return memory;

        static bool IsNext(ModelValue number) => number.Operation == ModelOperation.Calculate && RealFunction.All[(int)number.Literal].Name is "Dotnet.Memory.next" or "Dotnet.Memory.top";
    }

    /// <summary>What stands in front of a number below zero.</summary>
    private ModelValue MinusSign(ModelValue provider, MemoryState state)
    {
        FormatSource source = SourceOf(provider, state);
        if (source == FormatSource.Invariant) return UnitsOf("-");
        ModelValue memory = WithoutNewObjects(state.Memory);
        ModelValue numbers = source switch
        {
            FormatSource.Thread => OfCulture("currentNumbers", ClassOfNumberFormats, memory),
            FormatSource.Culture => OfCulture("numbersOf", ClassOfNumberFormats, memory, provider),
            FormatSource.Numbers => provider,
            _ => throw new InvalidOperationException("Nobody knows how this writes a number."),
        };
        MemoryField sign = _layouts.OfObject(CoreType(ClassOfNumberFormats)).Fields.Values.Single(static f => f.Name == "_negativeSign");
        return Of("unitsOf", memory, Of("readObject", memory, numbers, _values.CellNumber((ulong)sign.Cell, sign.Name)));
    }

    // ---- a value as characters ------------------------------------------------------------

    /// <summary>A format for a whole number that does not ask the culture for more than a sign: what it writes, and at least how many digits.</summary>
    private static (char Kind, int Least)? WholeFormat(string? format)
    {
        if (string.IsNullOrEmpty(format)) return ('D', 1);
        if (format.Length > 3 || !format.AsSpan(1).ToString().All(char.IsAsciiDigit)) return null;
        int least = format.Length == 1 ? 0 : int.Parse(format.AsSpan(1), NumberStyles.None, CultureInfo.InvariantCulture);
        return format[0] switch
        {
            'D' or 'd' => ('D', Math.Max(least, 1)),
            'G' or 'g' when least == 0 => ('D', 1),
            'X' or 'x' or 'B' => (format[0], Math.Max(least, 1)),
            'b' => ('B', Math.Max(least, 1)),
            _ => null,
        };
    }

    /// <summary>
    /// Whether .NET writes a number in a format without an exception and without any code of the program, though the model does not say which characters these are. It is so for the formats with one letter, which ask a culture for its signs.
    /// </summary>
    private static bool IsSurelyWritten(CilType type, string? format)
    {
        if (type.Kind != CilTypeKind.Primitive) return false;
        bool isReal = type.Primitive is PrimitiveTypeCode.Single or PrimitiveTypeCode.Double;
        if (!isReal && !IsWholeNumber(type)) return false;
        if (string.IsNullOrEmpty(format)) return true;
        return format.Length <= 3 && (isReal ? "CEFGNPRcefgnpr" : "CDEFGNPXcdefgnpx").Contains(format[0], StringComparison.Ordinal) && format.AsSpan(1).IndexOfAnyExceptInRange('0', '9') < 0;
    }

    /// <summary>Whether the characters for a value can be said without a call: a text, a character, a <c>bool</c>, a whole number or an enum.</summary>
    private bool IsWrittenHere(CilType type, string? format)
        => type.Kind == CilTypeKind.Primitive ? type.Primitive is PrimitiveTypeCode.String or PrimitiveTypeCode.Char or PrimitiveTypeCode.Boolean || (IsWholeNumber(type) && WholeFormat(format) is not null)
            : TableOf(type) is not null && EnumFormat(format) is not null;

    /// <summary>The characters for such a value.</summary>
    /// <param name="leaf">The value as a variable of its type has it.</param>
    /// <param name="type">Its type.</param>
    /// <param name="format">The format, when the code has one.</param>
    /// <param name="provider">Who says how a number is written.</param>
    /// <param name="state">What there is.</param>
    private ModelValue UnitsFor(ModelValue leaf, CilType type, string? format, ModelValue provider, MemoryState state)
    {
        if (type.Kind != CilTypeKind.Primitive) return UnitsForEnum(leaf, type, format, state)!;
        switch (type.Primitive)
        {
            case PrimitiveTypeCode.String: return UnitsOf(leaf, state);
            case PrimitiveTypeCode.Char: return leaf.IsLiteral ? UnitsOf(((char)leaf.Literal).ToString()) : _values.Elements(ModelType.Bits16, [leaf]);
            case PrimitiveTypeCode.Boolean: return _values.Select(_values.Equal(leaf, _values.Literal(leaf.Type.Width, 0)), UnitsOf("False"), UnitsOf("True"));
        }
        (char kind, int digits) = WholeFormat(format)!.Value;
        bool isSigned = type.Primitive is PrimitiveTypeCode.SByte or PrimitiveTypeCode.Int16 or PrimitiveTypeCode.Int32 or PrimitiveTypeCode.Int64 or PrimitiveTypeCode.IntPtr;
        ModelValue least = _values.Literal(32, (UInt128)digits), number = _values.Resize(leaf, 64, signed: false);
        return kind switch
        {
            'X' or 'x' => _values.Calculate(RealFunction.Named("Dotnet.hexadecimal"), number, _values.Bool(kind == 'X'), least),
            'B' => _values.Calculate(RealFunction.Named("Dotnet.binary"), number, least),
            _ when isSigned && !(leaf.IsLiteral && leaf.Literal >> (leaf.Type.Width - 1) == 0) => _values.Calculate(RealFunction.Named("Dotnet.signed"), MinusSign(provider, state), _values.Resize(leaf, 64, signed: true), least),
            _ when leaf.IsLiteral => UnitsOf(((ulong)leaf.Literal).ToString("D" + digits.ToString(CultureInfo.InvariantCulture), CultureInfo.InvariantCulture)),
            _ => _values.Calculate(RealFunction.Named("Dotnet.decimal"), number, least),
        };
    }

    private ModelValue Aligned(ModelValue units, ModelValue width)
        => width.IsLiteral && (width.Literal == 0 || KnownUnits(units) is { } known && known.Length >= Math.Abs((long)(int)(uint)width.Literal)) ? units : _values.Calculate(RealFunction.Named("Dotnet.aligned"), units, width);

    // ---- ToString() of a whole number -----------------------------------------------------

    /// <summary><c>ToString</c> of a whole number, with a format and a provider that the code says.</summary>
    private static Meaning? MeaningOfWrittenNumber(CilMethod called, int count)
        => called is { Name: "TryFormat", IsStatic: false } && count == 4 && called.Signature.ParameterTypes[0] is { Kind: CilTypeKind.Generic, Arguments: [{ } unit] } && unit.Is(PrimitiveTypeCode.Char) ? WriteNumber
            : called.Name != "ToString" || called.IsStatic || count > 2 ? null : static (MemoryTranslator t, MemoryCall call, MemoryState state, ref StepPlace? at) =>
        {
            CilType[] parameters = [.. call.Method.Signature.ParameterTypes];
            CilType type = t.NumberOf(MemoryCode.TypeOf(call.Method));
            ModelValue provider = t.Number(0);
            string? format = null;
            bool isKnown = true;
            for (int i = 0; i < parameters.Length; i++)
            {
                ModelValue given = call.Given[i + 1].Single;
                if (!parameters[i].Is(PrimitiveTypeCode.String)) provider = given;
                else if (!(given.IsLiteral && given.Literal == 0) && (format = KnownTextOf(given)) is null) isKnown = false;
            }
            if (!isKnown || WholeFormat(format) is not { } written || t.SourceOf(provider, state) == FormatSource.Unknown)
            {
                t.CallAsItIs(call, state, ref at);
                return;
            }
            if (t.Read(state, t.PlaceIn(call, 0), t.LayoutOf(type, call.Instruction), ref at) is not [{ } number] || at is null) return;
            ModelValue units = t.UnitsFor(number, type, format, provider, state);
            if (written is not ('D', 1))
            {
                t.PushNewText(units, state);
                return;
            }
            // .NET keeps the texts of small numbers.
            ModelValue before = state.Memory, wide = t._values.Resize(number, 64, signed: false), zero = t._values.Literal(number.Type.Width, 0);
            ModelValue isBelow = units.Operation == ModelOperation.Calculate && RealFunction.All[(int)units.Literal].Name == "Dotnet.signed" ? t.Less(ModelOperation.SignedLess, number, zero) : t._values.False;
            t.PushText(t._values.Select(isBelow, t.Of("next", before), t.Of("numberText", before, wide)), units,
                t._values.Select(isBelow, t.Of("addText", before, t._values.TextOf(units)), t.Of("makeNumberText", before, wide)), state);
        };

    /// <summary><c>TryFormat</c> of a whole number: writes its characters into a span when there is enough place.</summary>
    private static void WriteNumber(MemoryTranslator t, MemoryCall call, MemoryState state, ref StepPlace? at)
    {
        ModelValue provider = call.Given[4].Single;
        if (KnownTextOf(call.Given[3]) is not { } format || WholeFormat(format) is null || t.SourceOf(provider, state) == FormatSource.Unknown)
        {
            t.CallAsItIs(call, state, ref at);
            return;
        }
        CilType type = t.NumberOf(MemoryCode.TypeOf(call.Method)), number = t._method.Assembly.Types.GetPrimitiveType(PrimitiveTypeCode.Int32);
        if (t.Read(state, t.PlaceIn(call, 0), t.LayoutOf(type, call.Instruction), ref at) is not [{ } value] || at is null) return;
        ModelValue units = t.UnitsFor(value, type, format, provider, state), count = t._values.Length(units);
        if (t.SpanIn(call.Given[1], t.CharacterOfText, call, state, ref at) is not { } into) return;
        ModelValue fits = t._values.Not(t.UnsignedLess(into[3], count));
        state.Memory = t._values.Select(fits, t.Of("writeUnits", state.Memory, into[0], into[1], into[2], units), state.Memory);
        if (t.Write(state, t.PlaceIn(call, 2), t.LayoutOf(number, call.Instruction), [t._values.Select(fits, count, t._values.Literal(32, 0))], ValueSource.Own, call.Instruction, ref at)) t.PushBool(state, fits);
    }

    /// <summary>A text as a span: its characters are where they were. Of null it is the empty one.</summary>
    private static void SpanOfText(MemoryTranslator t, MemoryCall call, MemoryState state, ref StepPlace? at)
    {
        ModelValue text = call.Given[0].Single;
        ModelValue length = KnownTextOf(text) is null ? t._values.Select(t.Known(t.IsNull(text), at!), t._values.Literal(32, 0), t.LengthOf(state, text)) : t.LengthOf(state, text);
        Push(state, t.OnStack(t.LayoutOf(call.Method.Signature.ReturnType, call.Instruction), [text, t.Number(0), t.Number(0), length], call.Instruction));
    }

    /// <summary>The characters of a span that has a text of the code in it. Null when it is another one, or not known.</summary>
    private static string? KnownTextOf(MemorySlot span)
    {
        if (span.Leaves is not [{ } on, { IsLiteral: true, Literal: var cell }, { IsLiteral: true, Literal: var offset }, { IsLiteral: true, Literal: var length }]) return null;
        return length == 0 ? "" : cell == 0 && KnownTextOf(on) is { } text && offset % 2 == 0 && (offset / 2) + length <= (UInt128)text.Length ? text.Substring((int)(offset / 2), (int)length) : null;
    }

    /// <summary>The type of a whole number by the name that its own methods have for it.</summary>
    private CilType NumberOf(CilType type) => _method.Assembly.Types.GetPrimitiveType(type.Text switch
    {
        "System.SByte" => PrimitiveTypeCode.SByte,
        "System.Byte" => PrimitiveTypeCode.Byte,
        "System.Int16" => PrimitiveTypeCode.Int16,
        "System.UInt16" => PrimitiveTypeCode.UInt16,
        "System.Int32" => PrimitiveTypeCode.Int32,
        "System.UInt32" => PrimitiveTypeCode.UInt32,
        "System.Int64" => PrimitiveTypeCode.Int64,
        "System.UInt64" => PrimitiveTypeCode.UInt64,
        "System.IntPtr" => PrimitiveTypeCode.IntPtr,
        "System.UIntPtr" => PrimitiveTypeCode.UIntPtr,
        _ => type.Primitive,
    });

    /// <summary>What the methods of a culture give that ask the system, or look for what .NET keeps of an earlier question.</summary>
    private static Meaning? MeaningOfCulture(CilMethod called, int count) => (called.Assembly.NameOf(called.DeclaringType), called.Name, count) switch
    {
        (ClassOfCultures, "get_CurrentCulture", 0) => static (MemoryTranslator t, MemoryCall _, MemoryState s, ref StepPlace? _) =>
            Push(s, t.OnObject(t.CoreType(ClassOfCultures), t.OfCulture("currentCulture", ClassOfCultures, WithoutNewObjects(s.Memory)))),
        (ClassOfNumberFormats, "get_CurrentInfo", 0) => static (MemoryTranslator t, MemoryCall _, MemoryState s, ref StepPlace? _) =>
            Push(s, t.OnObject(t.CoreType(ClassOfNumberFormats), t.OfCulture("currentNumbers", ClassOfNumberFormats, WithoutNewObjects(s.Memory)))),
        (ClassOfDateFormats, "get_CurrentInfo", 0) => static (MemoryTranslator t, MemoryCall _, MemoryState s, ref StepPlace? _) =>
            Push(s, t.OnObject(t.CoreType(ClassOfDateFormats), t.OfCulture("datesOf", ClassOfDateFormats, WithoutNewObjects(s.Memory), t.OfCulture("currentCulture", ClassOfCultures, WithoutNewObjects(s.Memory))))),
        (ClassOfNumberFormats, "get_InvariantInfo", 0) => static (MemoryTranslator t, MemoryCall _, MemoryState s, ref StepPlace? _) => Push(s, t.OnObject(t.CoreType(ClassOfNumberFormats), t.OfInvariantCulture("Dotnet.invariantNumbers", ClassOfNumberFormats))),
        (ClassOfDateFormats, "get_InvariantInfo", 0) => static (MemoryTranslator t, MemoryCall _, MemoryState s, ref StepPlace? _) => Push(s, t.OnObject(t.CoreType(ClassOfDateFormats), t.OfInvariantCulture("Dotnet.invariantDates", ClassOfDateFormats))),
        (ClassOfCultures, "get_NumberFormat" or "get_DateTimeFormat" or "get_TextInfo" or "get_CompareInfo", 0) => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) =>
        {
            ModelValue culture = t.ObjectIn(c);
            (string function, string name) = c.Method.Name switch
            {
                "get_NumberFormat" => ("numbersOf", ClassOfNumberFormats),
                "get_DateTimeFormat" => ("datesOf", ClassOfDateFormats),
                "get_TextInfo" => ("lettersOf", ClassOfLetters),
                _ => ("orderOf", ClassOfOrder),
            };
            if (t.AskForObject(culture, s, ref at)) Push(s, t.OnObject(t.CoreType(name), t.OfCulture(function, name, WithoutNewObjects(s.Memory), culture)));
        },
        _ => null,
    };

    // ---- $"..." ---------------------------------------------------------------------------

    private const string Interpolation = "System.Runtime.CompilerServices.DefaultInterpolatedStringHandler";

    /// <summary>
    /// The fields of a handler in which the model keeps what it needs: the provider, and in place of the buffer the text so far. Nobody but .NET can see the buffer. In a variable these are the characters, and in a memory it is a text.
    /// The code can also give it a room to begin with, such as one on the stack. As long as the text fits into it, it stands there and nowhere else, and everybody can read it and write to it. What was in the room before is then lost.
    /// </summary>
    private const string ProviderOfHandler = "_provider", BufferOfHandler = "_arrayToReturnToPool", RoomOfHandler = "_chars";

    /// <summary>The parts of a value as the place keeps them: a variable that is a handler has the characters, and any other place has a text for them.</summary>
    private ModelValue?[] AsKeptIn(MemorySlot place, ModelValue?[] leaves, MemoryState state)
    {
        if (place.Variable is not { } variable || LayoutOf(variable.Variable) is not { Type.Text: Interpolation } handler || leaves.Length != handler.Leaves.Length) return AsObjects(leaves, state);
        int at = FieldOf(handler, BufferOfHandler).First;
        return leaves[at] is not { } text || text.Type == CharactersOfText ? leaves : [.. leaves.Select((l, i) => i == at ? UnitsOf(text, state) : l)];
    }

    /// <summary>The same with a text for the characters of each handler.</summary>
    private ModelValue?[] AsObjects(ModelValue?[] leaves, MemoryState state) => Array.TrueForAll(leaves, static l => l?.Type != CharactersOfText) ? leaves : [.. leaves.Select(l =>
    {
        if (l?.Type != CharactersOfText) return l;
        PushNewText(l, state);
        return PopObject(state, _now);
    })];

    private static MemoryField FieldOf(MemoryLayout handler, string name) => handler.Fields.Values.Single(f => f.Name == name);

    /// <summary>The characters that a handler has so far, its provider, and the room that it was given.</summary>
    /// <returns>Null when the way ends here.</returns>
    private (ModelValue Units, ModelValue Provider, ModelValue[] Room)? ReadHandler(MemorySlot handler, MemoryLayout layout, CilInstruction instruction, MemoryState state, ref StepPlace? at)
    {
        AskForNoCopy(handler, state, instruction);
        ModelValue?[] leaves = Read(state, handler, layout, ref at);
        if (at is null) return null;
        if (leaves[FieldOf(layout, BufferOfHandler).First] is not { } buffer || leaves[FieldOf(layout, ProviderOfHandler).First] is not { } provider) throw Refuse("a variable that is read before it is written", instruction);
        MemoryField its = FieldOf(layout, RoomOfHandler);
        ModelValue[] room = Written(leaves[its.First..(its.First + its.Layout.Leaves.Length)], state, instruction);
        // What it was given to begin with is a span as any other.
        if (RoomIn(room, instruction, state) is { } parts && !AskForAll(parts, LayoutOf(CharacterOfText, instruction), instruction, state, ref at)) return null;
        return (buffer.Type == CharactersOfText ? buffer : UnitsOf(buffer, state), provider, room);
    }

    private void WriteHandler(MemorySlot handler, MemoryLayout layout, ModelValue units, ModelValue provider, CilInstruction instruction, MemoryState state, ref StepPlace? at, ModelValue[]? room = null)
    {
        ModelValue?[] leaves = NewHandler(provider, room);
        leaves[FieldOf(layout, BufferOfHandler).First] = units;
        if (!Write(state, handler, layout, leaves, ValueSource.Own, instruction, ref at)) at = null;
    }

    /// <summary>What <c>$"..."</c> is compiled to. All methods of the handler have a meaning, since it does not stand in the memory of a model as it does in .NET.</summary>
    private static Meaning MeaningOfHandler(CilMethod called, int count) => called.Name switch
    {
        ".ctor" when count is 2 or 3 or 4 && called.Signature.ParameterTypes[0].Is(PrimitiveTypeCode.Int32) && called.Signature.ParameterTypes[1].Is(PrimitiveTypeCode.Int32) => StartOfHandler,
        "AppendLiteral" or "AppendFormatted" => AppendToHandler,
        "ToStringAndClear" or "ToString" when count == 0 => TextOfHandler,
        _ => static (MemoryTranslator t, MemoryCall c, MemoryState _, ref StepPlace? _) => throw t.Refuse($"the method {c.Method.Display}", c.Instruction),
    };

    private MemoryLayout LayoutOfHandler => _layouts.Of(CoreType(Interpolation));

    private static void StartOfHandler(MemoryTranslator t, MemoryCall call, MemoryState state, ref StepPlace? at)
    {
        MemoryLayout layout = t.LayoutOfHandler;
        bool isNew = call.Instruction.Operation == ILOpCode.Newobj;
        int first = isNew ? 0 : 1;
        ModelValue provider = call.Given.Length >= first + 3 ? call.Given[first + 2].Single : t.Number(0);
        ModelValue[]? room = null;
        if (call.Given.Length == first + 4)
        {
            MemorySlot given = call.Given[first + 3];
            if (given.Kind == StackKind.Known) throw t.Refuse(KnownText(given), call.Instruction);
            room = t.Written(given.Leaves, state, call.Instruction);
            t.PassOn(given, FieldOf(layout, RoomOfHandler).Layout);
        }
        if (!isNew)
        {
            t.WriteHandler(t.PlaceIn(call, 0), layout, t.NoCharacters, provider, call.Instruction, state, ref at, room);
            return;
        }
        Push(state, t.OnStack(layout, t.NewHandler(provider, room), call.Instruction) with { Source = ValueSource.Own });
    }

    /// <summary>In which memories a text stands in the room of its handler, if it fits into it.</summary>
    private readonly HashSet<(ModelValue Memory, ModelValue On, ModelValue Cell, ModelValue Offset, ModelValue Units)> _inRoom = [];

    /// <summary>The characters of a handler as they are now. Those in its room somebody can have written to since.</summary>
    private ModelValue TextNow(ModelValue units, ModelValue[] room, CilInstruction instruction, MemoryState state)
    {
        if (KnownUnits(units) is "" || RoomIn(room, instruction, state) is not [var on, var cell, var offset, var length] || _inRoom.Contains((state.Memory, on, cell, offset, units))) return units;
        ModelValue count = _values.Length(units);
        return _values.Select(UnsignedLess(length, count), units, Of("unitsAt", state.Memory, on, cell, offset, count));
    }

    /// <summary>The object, the cell, the offset and the length of a room. Null when it has no place at all.</summary>
    private ModelValue[]? RoomIn(ModelValue[] room, CilInstruction instruction, MemoryState state)
        => PartsOfSpan(OnStack(FieldOf(LayoutOfHandler, RoomOfHandler).Layout, room, instruction), CharacterOfText, state, instruction) is var parts && !(parts[3].IsLiteral && parts[3].Literal == 0) ? parts : null;

    /// <summary>A handler writes a part into its room when there is enough place. If not, nobody says what it leaves behind there, and from then on the text stands somewhere else.</summary>
    /// <param name="room">The room.</param>
    /// <param name="before">The text without the part.</param>
    /// <param name="part">The part.</param>
    /// <param name="all">The text with it.</param>
    /// <param name="instruction">Who appends.</param>
    /// <param name="state">What there is.</param>
    private void WriteToRoom(ModelValue[] room, ModelValue before, ModelValue part, ModelValue all, CilInstruction instruction, MemoryState state)
    {
        if (KnownUnits(part) is "" || RoomIn(room, instruction, state) is not [var on, var cell, var offset, var length]) return;
        ModelValue begin = _values.Length(before), behind = Plus(offset, Times(_values.Resize(begin, 64, signed: false), 2)), rest = Times(_values.Resize(_values.Binary(ModelOperation.Subtract, length, begin), 64, signed: false), 2);
        state.Memory = _values.Select(UnsignedLess(length, _values.Length(all)),
            _values.Select(UnsignedLess(begin, length), Of("forget", state.Memory, on, cell, behind, rest), state.Memory),
            Of("writeUnits", state.Memory, on, cell, behind, part));
        _inRoom.Add((state.Memory, on, cell, offset, all));
    }

    /// <summary>What a variable with a handler has before the first part.</summary>
    private ModelValue?[] NewHandler(ModelValue provider, ModelValue[]? room = null)
    {
        MemoryLayout layout = LayoutOfHandler;
        ModelValue?[] leaves = Zeros(layout);
        room?.CopyTo(leaves, FieldOf(layout, RoomOfHandler).First);
        leaves[FieldOf(layout, BufferOfHandler).First] = NoCharacters;
        leaves[FieldOf(layout, ProviderOfHandler).First] = provider;
        return leaves;
    }

    private static void TextOfHandler(MemoryTranslator t, MemoryCall call, MemoryState state, ref StepPlace? at)
    {
        MemorySlot handler = t.PlaceIn(call, call.Given.Length - 1);
        if (t.ReadHandler(handler, t.LayoutOfHandler, call.Instruction, state, ref at) is not { } has) return;
        t.PushNewText(t.TextNow(has.Units, has.Room, call.Instruction, state), state);
        if (call.Method.Name == "ToString") return;
        // It has no buffer any more, and nobody gives it one.
        MemorySlot text = t.Pop(state, call.Instruction);
        t.WriteHandler(handler, t.LayoutOfHandler, t.NoCharacters, has.Provider, call.Instruction, state, ref at);
        if (at is not null) Push(state, text);
    }

    private static void AppendToHandler(MemoryTranslator t, MemoryCall call, MemoryState state, ref StepPlace? at)
    {
        MemorySlot handler = t.PlaceIn(call, 0);
        if (t.ReadHandler(handler, t.LayoutOfHandler, call.Instruction, state, ref at) is not { } has) return;
        CilType[] parameters = [.. call.Method.Signature.ParameterTypes];
        CilType type = call.Method.TypeArguments is [var only] ? only : parameters[0];
        ModelValue width = t._values.Literal(32, 0);
        (string? format, bool isKnown) = (null, true);
        for (int i = 1; i < parameters.Length; i++)
        {
            if (parameters[i].Is(PrimitiveTypeCode.Int32)) width = call.Given[i + 1].Single;
            else if (call.Given[i + 1].Single is var given && !(given.IsLiteral && given.Literal == 0)) isKnown = (format = KnownTextOf(given)) is not null;
        }
        // The code of the compiler gives it a text that is there.
        if (call.Method.Name == "AppendLiteral" && !t.AskForObject(call.Given[1].Single, state, ref at)) return;
        if (!isKnown) throw t.Refuse("a part of a text in a format that the code does not say", call.Instruction);
        t._decidesItself = false;
        ModelValue? part = call.Method.Name == "AppendLiteral" ? t.UnitsOf(call.Given[1].Single, state)
            // Of a handler that the method was given nobody knows the provider. Most have none.
            : t.SourceOf(has.Provider, state) != FormatSource.Unknown || t.IsNull(has.Provider) == t._values.False ? t.UnitsOfPart(call.Given[1], type, format, has.Provider, call, state, ref at)
            : t.Either(t.IsNull(has.Provider), state, ref at, (MemoryState s, ref StepPlace? there) => t.UnitsOfPart(call.Given[1], type, format, t.Number(0), call, s, ref there), (MemoryState s, ref StepPlace? there) => t.UnitsOfPart(call.Given[1], type, format, has.Provider, call, s, ref there));
        if (part is null || at is null) return;
        // Whether such an object says that it has enough place, only it knows.
        if (t._decidesItself && t.RoomIn(has.Room, call.Instruction, state) is [.., var length] && !t.Require(t._values.Equal(length, t._values.Literal(32, 0)), ref at, Lost, state)) return;
        ModelValue before = t.TextNow(has.Units, has.Room, call.Instruction, state), aligned = t.Aligned(part, width), all = t.Joined(before, aligned);
        t.WriteToRoom(has.Room, before, aligned, all, call.Instruction, state);
        t.WriteHandler(handler, t.LayoutOfHandler, all, has.Provider, call.Instruction, state, ref at, has.Room);
    }

    /// <summary>Whether a part was written by an object that can have a way of its own to write into a span.</summary>
    private bool _decidesItself;

    /// <summary>The characters that .NET writes for a value in a hole of a text.</summary>
    /// <param name="value">The value.</param>
    /// <param name="type">The type that the code says.</param>
    /// <param name="format">The format, or null when the code has none.</param>
    /// <param name="provider">Who says how a number is written.</param>
    /// <param name="call">The call that is looked at.</param>
    /// <param name="state">What there is.</param>
    /// <param name="at">Where steps are written.</param>
    /// <returns>Null when the way ends here.</returns>
    private ModelValue? UnitsOfPart(MemorySlot value, CilType type, string? format, ModelValue provider, MemoryCall call, MemoryState state, ref StepPlace? at)
    {
        if (value.Kind == StackKind.Known) throw Refuse(KnownText(value), call.Instruction);
        if (DateKindOf(type) is { } date && DateSourceOf(provider, state) is not FormatSource.Unknown and var source && PlanOf(date, format, source == FormatSource.Invariant) is { } plan)
            return UnitsOfDate(date, Written(Narrow(value, LayoutOf(type, call.Instruction), call.Instruction), state, call.Instruction), plan, provider, state, ref at);
        bool isOfMachine = SourceOf(provider, state) != FormatSource.Unknown;
        if (isOfMachine && IsWrittenHere(type, format)) return UnitsFor(Written(Narrow(value, LayoutOf(type, call.Instruction), call.Instruction), state, call.Instruction)[0], type, format, provider, state);
        if (isOfMachine && type is { Kind: CilTypeKind.Generic, Element.Text: "System.Nullable`1", Arguments: [var some] } && IsWrittenHere(some, format))
        {
            MemoryLayout layout = LayoutOf(type, call.Instruction);
            ModelValue[] leaves = Written(Narrow(value, layout, call.Instruction), state, call.Instruction);
            return _values.Select(_values.Equal(leaves[FieldOf(layout, "hasValue").First], _values.Literal(8, 0)), NoCharacters, UnitsFor(leaves[FieldOf(layout, "value").First], some, format, provider, state));
        }
        if (isOfMachine && IsSurelyWritten(type, format))
            return SomeUnits(Written(Narrow(value, LayoutOf(type, call.Instruction), call.Instruction), state, call.Instruction), format, provider, state);
        if (type is { Kind: CilTypeKind.Generic, Element.Text: "System.Nullable`1", Arguments: [var inside] })
        {
            MemoryLayout layout = LayoutOf(type, call.Instruction);
            ModelValue[] leaves = Written(Narrow(value, layout, call.Instruction), state, call.Instruction);
            MemoryField own = FieldOf(layout, "value");
            return Either(_values.Equal(leaves[FieldOf(layout, "hasValue").First], _values.Literal(8, 0)), state, ref at, (MemoryState _, ref StepPlace? _) => NoCharacters,
                (MemoryState s, ref StepPlace? there) => UnitsOfPart(OnStack(LayoutOf(inside, call.Instruction), leaves[own.First..(own.First + own.Layout.Leaves.Length)], call.Instruction), inside, format, provider, call, s, ref there));
        }
        if (type is { Kind: CilTypeKind.Generic, Element.Text: "System.ReadOnlySpan`1", Arguments: [var element] } && element.Is(PrimitiveTypeCode.Char)) return UnitsOfSpan(value, call, state, ref at);
        ModelValue number = value.Kind == StackKind.Object ? value.Single : BoxOf(type, value, call.Instruction, state, ref at);
        if (number.IsLiteral && number.Literal == 0 && isOfMachine) return NoCharacters;
        if (ExactOf(number, state) is { } exact) return isOfMachine ? UnitsOfObject(number, exact, format, provider, call, state, ref at) : UnitsByCall(number, null, type, format, provider, call, state, ref at);
        // Of a class that no other is derived from, all but null is known.
        if (ExactOrNull(number, state) is { } known) type = known;
        if (isOfMachine && type.Is(PrimitiveTypeCode.String)) return UnitsOf(number, state);
        if (!isOfMachine || !IsSealed(type)) return UnitsByCall(number, null, type, format, provider, call, state, ref at);
        return Either(IsNull(number), state, ref at, (MemoryState _, ref StepPlace? _) => NoCharacters, (MemoryState s, ref StepPlace? there) => UnitsOfObject(number, type, format, provider, call, s, ref there));
    }

    /// <summary>The same for an object of a class that is known.</summary>
    private ModelValue? UnitsOfObject(ModelValue number, CilType exact, string? format, ModelValue provider, MemoryCall call, MemoryState state, ref StepPlace? at)
    {
        if (exact.Is(PrimitiveTypeCode.String)) return UnitsOf(number, state);
        if (exact.Kind == CilTypeKind.Array)
        {
            PushTextOfType(ObjectOfType(exact, call.Instruction), "ToString", state);
            return UnitsOf(PopObject(state, call.Instruction), state);
        }
        // Nobody writes to a box while it is read.
        if (IsWrittenHere(exact, format)) return UnitsFor(ReadAt(state.Memory, PlaceAt(number, Number(0), Number(0), null), LayoutOf(exact, call.Instruction))[0]!, exact, format, provider, state);
        if (DateKindOf(exact) is { } date && DateSourceOf(provider, state) is not FormatSource.Unknown and var source && PlanOf(date, format, source == FormatSource.Invariant) is { } plan)
            return UnitsOfDate(date, [.. ReadAt(state.Memory, PlaceAt(number, Number(0), Number(0), null), LayoutOf(exact, call.Instruction)).Select(static l => l!)], plan, provider, state, ref at);
        if (IsSurelyWritten(exact, format)) return SomeUnits([number], format, provider, state);
        if (AskedForText(exact) is { } asked && _code.MethodFor(asked, exact) is { } runs)
        {
            _decidesItself |= IsBelow(exact, CoreType("System.ISpanFormattable")) && CilMethod.DefinitionOf(exact, _method.Assembly).Assembly.Name != RunMemory.CoreLibrary;
            return AskForText(number, exact, asked, runs, format, provider, call, state, ref at) is { } text ? UnitsOf(text, state) : null;
        }
        return UnitsByCall(number, exact, exact, format, provider, call, state, ref at);
    }

    /// <summary>The text that an object gives when it is asked for one.</summary>
    /// <returns>Null when the way ends here.</returns>
    private ModelValue? AskForText(ModelValue number, CilType exact, CilMethod asked, CilMethod runs, string? format, ModelValue provider, MemoryCall call, MemoryState state, ref StepPlace? at)
    {
        MemorySlot self = CodeTypes.IsStruct(exact) && MemoryCode.TypeOf(runs) is { } its && CodeTypes.IsStruct(its)
            ? PlaceAt(number, Number(0), Number(0), LayoutOf(exact, call.Instruction)) with { IsInObject = true } : OnObject(_method.Assembly.Types.GetPrimitiveType(PrimitiveTypeCode.Object), number);
        MemorySlot[] given = asked.Signature.ParameterTypes.Length == 0 ? [self]
            : [self, OnObject(TypeOfText, format is null ? Number(0) : LiteralOf(_method.Assembly.Library.Load(RunMemory.CoreLibrary), format)), OnObject(asked.Signature.ParameterTypes[1], provider)];
        CallKnown(runs, given, call.Instruction, state, ref at);
        return at is null ? null : PopObject(state, call.Instruction);
    }

    /// <summary>The method by which .NET asks an object of this class for its text. Null for a class that writes into a span in a way of its own.</summary>
    private CilMethod? AskedForText(CilType exact)
    {
        if (exact.Kind is not (CilTypeKind.Named or CilTypeKind.Generic or CilTypeKind.Primitive) || CodeTypes.Underlying(exact) != exact) return null;
        bool isFormattable = IsBelow(exact, CoreType("System.IFormattable"));
        // The two ways of a class of .NET write the same.
        if (isFormattable && IsBelow(exact, CoreType("System.ISpanFormattable")) && !CilMethod.DefinitionOf(exact, _method.Assembly).Assembly.IsPartOfDotnet) return null;
        CodeAssembly core = _method.Assembly.Library.Load(RunMemory.CoreLibrary);
        return core.TryFindType(isFormattable ? "System.IFormattable" : "System.Object", out TypeDefinitionHandle asked) ? CilMethod.OfType(core, asked).Single(static m => m.Name == "ToString") : null;
    }

    /// <summary>
    /// The same by a call that nobody knows: <c>string.Format</c> with one hole. It asks an object with <c>IFormattable</c> or <c>ISpanFormattable</c> by these, and any other by its <c>ToString()</c>, and so does all code that fills a hole.
    /// </summary>
    /// <param name="number">The object.</param>
    /// <param name="exact">Its class. Null when it can be any.</param>
    /// <param name="type">The type behind which it stands.</param>
    /// <param name="format">The format, or null when the code has none.</param>
    /// <param name="provider">Who says how a number is written.</param>
    /// <param name="call">The call that is looked at.</param>
    /// <param name="state">What there is.</param>
    /// <param name="at">Where steps are written.</param>
    /// <returns>Null when the way ends here.</returns>
    private ModelValue? UnitsByCall(ModelValue number, CilType? exact, CilType type, string? format, ModelValue provider, MemoryCall call, MemoryState state, ref StepPlace? at)
    {
        _decidesItself = true;
        CodeAssembly core = _method.Assembly.Library.Load(RunMemory.CoreLibrary);
        if (!core.TryFindType("System.String", out TypeDefinitionHandle text)) throw Refuse("string.Format", call.Instruction);
        CilMethod one = CilMethod.OfType(core, text).Single(static m => m.Name == "Format" && m.Signature.ParameterTypes is [{ Text: "System.IFormatProvider" }, { Primitive: PrimitiveTypeCode.String }, { Kind: CilTypeKind.Primitive, Primitive: PrimitiveTypeCode.Object }]);
        CilType any = core.Types.GetPrimitiveType(PrimitiveTypeCode.Object);
        MemorySlot hole = OnObject(TypeOfText, LiteralOf(core, format is null or "" ? "{0}" : $"{{0:{format}}}"));
        // A handler looks for the formatter of a provider in its own way.
        string name = (exact is null or { Kind: CilTypeKind.AnyClass } ? "virtual " : "") + ProgramBorder.NameOf(one, isNew: false, isOfAnyClass: false) + (SourceOf(provider, state) == FormatSource.Unknown && call.Method.TypeName == Interpolation ? " as string.Create does it" : "");
        // Of an object of a known class it is code that is there, and the model does not follow it.
        (int, CilType?)[]? decidedBy = ExactOrNull(number, state) is not null ? null : SourceOf(provider, state) == FormatSource.Unknown ? [(0, one.Signature.ParameterTypes[0]), (2, type)] : [(2, type)];
        CallUnknown(name, one, [OnObject(one.Signature.ParameterTypes[0], provider), hole, OnObject(any, number)], call.Instruction, state, ref at, decidedBy: decidedBy);
        return at is null ? null : UnitsOf(PopObject(state, call.Instruction), state);
    }

    private ModelValue BoxOf(CilType type, MemorySlot value, CilInstruction instruction, MemoryState state, ref StepPlace? at)
    {
        MemoryLayout layout = LayoutOf(type, instruction);
        ModelValue[] leaves = Written(Narrow(value, layout, instruction), state, instruction);
        PassOn(value, layout);
        ModelValue made = New(state);
        IsOfClass(made, type, state);
        state.Memory = Of("addObject", state.Memory, NameIn(type, instruction), _values.Cells(MemoryLayout.TextOf(layout.Cells)));
        Write(state, PlaceAt(made, Number(0), Number(0), layout), layout, leaves, ValueSource.Own, instruction, ref at);
        return made;
    }

    private delegate ModelValue? Part(MemoryState state, ref StepPlace? at);

    /// <summary>Goes one of two ways to a value, and goes on where they meet.</summary>
    /// <returns>Null when both end before.</returns>
    private ModelValue? Either(ModelValue condition, MemoryState state, ref StepPlace? at, Part whenTrue, Part whenFalse)
    {
        condition = Known(condition, at!);
        if (condition == _values.True) return whenTrue(state, ref at);
        if (condition == _values.False) return whenFalse(state, ref at);
        var join = new JoinStep(at!.Below(), at.Below());
        StepPlace first = join.Rest.Below(), second = join.Rest.Below();
        join.Rest.Step = new ChoiceStep(condition, first, second);
        at.Step = join;
        StepPlace?[] ends = [first, second];
        MemoryState[] states = [state.Copy(), state.Copy()];
        ModelValue?[] values = [whenTrue(states[0], ref ends[0]), whenFalse(states[1], ref ends[1])];
        int[] open = [.. Enumerable.Range(0, 2).Where(i => ends[i] is not null && values[i] is not null)];
        if (open.Length == 0)
        {
            // Nothing leads to where they would meet.
            StepPlace alone = at;
            alone.Step = join.Rest.Step;
            first.MoveUnder(alone);
            second.MoveUnder(alone);
            at = null;
            return null;
        }
        ModelValue value = values[open[0]]!, memory = states[open[0]].Memory;
        var arguments = open.Select(static _ => new List<ModelValue>()).ToArray();
        if (open.Any(i => values[i] != value)) value = Parameter(i => values[i]!, null);
        if (open.Any(i => states[i].Memory != memory)) memory = Parameter(i => states[i].Memory, "m");
        for (int k = 0; k < open.Length; k++) ends[open[k]]!.Step = new GoStep(join, arguments[k]);
        state.GoOnWith(memory);
        state.Classes = open.Select(i => states[i].Classes).Aggregate(MemoryState.ClassesOfBoth);
        state.Copied = [.. open.SelectMany(i => states[i].Copied)];
        at = join.Joined;
        return value;

        ModelValue Parameter(Func<int, ModelValue> of, string? name)
        {
            ModelValue parameter = _values.Variable(of(open[0]).Type, name);
            join.Parameters.Add(parameter);
            for (int k = 0; k < open.Length; k++) arguments[k].Add(of(open[k]));
            return parameter;
        }
    }

    // ---- string.Format --------------------------------------------------------------------

    /// <summary>A piece of the format that <c>string.Format</c> is given: characters, or a hole for one of the objects.</summary>
    public readonly record struct FormatPiece(string Text, int? Hole, int Width, string? Format);

    /// <summary>Takes a format apart as .NET does it.</summary>
    /// <returns>Null for one that .NET does not take.</returns>
    public static List<FormatPiece>? PiecesOf(string format)
    {
        const int most = 1_000_000;
        var pieces = new List<FormatPiece>();
        var text = new StringBuilder();
        int i = 0;
        while (i < format.Length)
        {
            char c = format[i++];
            if (c is not ('{' or '}'))
            {
                text.Append(c);
                continue;
            }
            if (i < format.Length && format[i] == c)
            {
                // .NET appends the text before it, and then this one.
                Close();
                pieces.Add(new FormatPiece(c.ToString(), null, 0, null));
                i++;
                continue;
            }
            if (c == '}' || Digits() is not { } hole) return null;
            Spaces();
            int width = 0;
            if (Take(','))
            {
                Spaces();
                bool isBelow = Take('-');
                if (Digits() is not { } wide) return null;
                width = isBelow ? -wide : wide;
                Spaces();
            }
            string? how = null;
            if (Take(':'))
            {
                int end = format.AsSpan(i).IndexOfAny('{', '}');
                if (end < 0) return null;
                how = format.Substring(i, end);
                i += end;
            }
            if (!Take('}')) return null;
            Close();
            pieces.Add(new FormatPiece("", hole, width, how is "" ? null : how));
        }
        Close();
        return pieces;

        void Close()
        {
            if (text.Length > 0) pieces.Add(new FormatPiece(text.ToString(), null, 0, null));
            text.Clear();
        }

        bool Take(char wanted)
        {
            if (i >= format.Length || format[i] != wanted) return false;
            i++;
            return true;
        }

        void Spaces()
        {
            while (Take(' ')) { }
        }

        int? Digits()
        {
            if (i >= format.Length || !char.IsAsciiDigit(format[i])) return null;
            int number = 0;
            while (i < format.Length && char.IsAsciiDigit(format[i]) && number < most) number = (number * 10) + format[i++] - '0';
            return number < most ? number : null;
        }
    }

    private static Meaning? MeaningOfFormat(CilMethod called)
    {
        CilType[] parameters = [.. called.Signature.ParameterTypes];
        int first = parameters is [{ Text: "System.IFormatProvider" }, ..] ? 1 : 0;
        return called.IsStatic && HasFormatAt(parameters, first) ? FormatText : null;
    }

    private static bool HasFormatAt(CilType[] parameters, int first)
        => parameters.Length > first + 1 && parameters[first].Is(PrimitiveTypeCode.String) && (parameters[(first + 1)..].All(static p => p.Is(PrimitiveTypeCode.Object)) || (parameters.Length == first + 2 && IsRowOfObjects(parameters[^1])));

    private static bool IsRowOfObjects(CilType type)
        => (type.Kind == CilTypeKind.Array && type.Element!.Is(PrimitiveTypeCode.Object)) || (type is { Kind: CilTypeKind.Generic, Element.Text: "System.ReadOnlySpan`1", Arguments: [var element] } && element.Is(PrimitiveTypeCode.Object));

    /// <summary><c>string.Format</c> with a format that stands in the code.</summary>
    private static void FormatText(MemoryTranslator t, MemoryCall call, MemoryState state, ref StepPlace? at)
    {
        int first = call.Method.Signature.ParameterTypes[0].Is(PrimitiveTypeCode.String) ? 0 : 1;
        ModelValue provider = first == 0 ? t.Number(0) : call.Given[0].Single;
        if (KnownTextOf(call.Given[first].Single) is not { } format || PiecesOf(format) is not { } pieces || t.ObjectsIn(call, first + 1, state, ref at) is not { } objects || pieces.Exists(p => p.Hole >= objects.Length))
        {
            if (at is not null) t.CallAsItIs(call, state, ref at);
            return;
        }
        if (t.UnitsOfFormat(pieces, objects, provider, call, state, ref at) is { } units) t.PushNewText(units, state);
    }

    /// <summary>The characters that .NET makes of a format and its objects.</summary>
    /// <returns>Null when the way ends here.</returns>
    private ModelValue? UnitsOfFormat(List<FormatPiece> pieces, ModelValue[] objects, ModelValue provider, MemoryCall call, MemoryState state, ref StepPlace? at)
    {
        CilType any = _method.Assembly.Types.GetPrimitiveType(PrimitiveTypeCode.Object);
        ModelValue units = NoCharacters;
        foreach (FormatPiece piece in pieces)
        {
            if (piece.Hole is not { } hole)
            {
                units = Joined(units, UnitsOf(piece.Text));
                continue;
            }
            if (UnitsOfPart(OnObject(any, objects[hole]), any, piece.Format, provider, call, state, ref at) is not { } part || at is null) return null;
            units = Joined(units, Aligned(part, _values.Literal(32, (uint)piece.Width)));
        }
        return units;
    }

    // ---- FormattableString ----------------------------------------------------------------

    private const string ClassThatMakesFormattable = "System.Runtime.CompilerServices.FormattableStringFactory", ClassOfFormattable = "System.FormattableString";

    /// <summary>What <c>FormattableString.Invariant($"...")</c> is compiled to: an object with the format and an array with the values, and a call that makes a text of it.</summary>
    private static Meaning? MeaningOfFormattable(CilMethod called, int count) => (called.Name, count) switch
    {
        ("Create", 2) => MakeFormattable,
        ("Invariant" or "CurrentCulture", 1) when called.IsStatic => static (MemoryTranslator t, MemoryCall call, MemoryState state, ref StepPlace? at) => TextOfFormattable(t, call, null, state, ref at),
        ("ToString", 1) when called.TypeName != ClassOfFormattable => static (MemoryTranslator t, MemoryCall call, MemoryState state, ref StepPlace? at) => TextOfFormattable(t, call, call.Given[1].Single, state, ref at),
        _ => null,
    };

    private static void MakeFormattable(MemoryTranslator t, MemoryCall call, MemoryState state, ref StepPlace? at)
    {
        ModelValue format = call.Given[0].Single, row = call.Given[1].Single;
        bool isKnown = KnownTextOf(format) is not null && state.Filled.ContainsKey(row);
        t.CallAsItIs(call, state, ref at);
        if (!isKnown || at is null) return;
        // Nobody but the new object has the array.
        t._taken.Remove(row);
        state.Filled = state.Filled.SetItem(state.Stack[^1].Single, ImmutableDictionary<ulong, ModelValue>.Empty.Add(0, format).Add(1, row));
    }

    private static void TextOfFormattable(MemoryTranslator t, MemoryCall call, ModelValue? provider, MemoryState state, ref StepPlace? at)
    {
        if (!state.Filled.TryGetValue(call.Given[0].Single, out ImmutableDictionary<ulong, ModelValue>? made) || KnownTextOf(made[0]) is not { } format || PiecesOf(format) is not { } pieces || t.ObjectsOf(made[1], state) is not { } objects || pieces.Exists(p => p.Hole >= objects.Length))
        {
            t.CallAsItIs(call, state, ref at);
            return;
        }
        if (provider is null && call.Method.Name == "Invariant") provider = t.StandsIn(t.CoreType(ClassOfCultures), ClassOfCultures, "s_InvariantCultureInfo", call.Instruction, state);
        if (provider is null)
        {
            CilMethod culture = CilMethod.OfType(call.Method.Assembly, CilMethod.DefinitionOf(t.CoreType(ClassOfCultures), call.Method.Assembly).Type).Single(static m => m.Name == "get_CurrentCulture");
            t.CallKnown(culture, [], call.Instruction, state, ref at);
            if (at is null) return;
            provider = t.PopObject(state, call.Instruction);
        }
        if (t.UnitsOfFormat(pieces, objects, provider, call, state, ref at) is { } units) t.PushNewText(units, state);
    }

    // ---- StringBuilder --------------------------------------------------------------------

    private const string ClassOfBuilders = "System.Text.StringBuilder", HandlerOfBuilder = "System.Text.StringBuilder.AppendInterpolatedStringHandler";

    /// <summary>What a <c>StringBuilder</c> does with a value that is no text yet. How it keeps characters says its own code.</summary>
    private static Meaning? MeaningOfBuilder(CilMethod called, int count)
    {
        if (called.IsStatic) return null;
        CilType[] parameters = [.. called.Signature.ParameterTypes];
        if (called.Name == "Append" && count == 1 && parameters[0].Kind == CilTypeKind.Primitive && (IsWholeNumber(parameters[0]) || parameters[0].Primitive is PrimitiveTypeCode.Single or PrimitiveTypeCode.Double)) return AppendNumber;
        int first = parameters is [{ Text: "System.IFormatProvider" }, ..] ? 1 : 0;
        return called.Name == "AppendFormat" && HasFormatAt(parameters, first) ? AppendFormat : null;
    }

    private static void AppendNumber(MemoryTranslator t, MemoryCall call, MemoryState state, ref StepPlace? at)
    {
        ModelValue builder = t.ObjectIn(call);
        if (!t.AskForObject(builder, state, ref at)) return;
        if (t.UnitsOfPart(call.Given[1], call.Method.Signature.ParameterTypes[0], null, t.Number(0), call, state, ref at) is { } units && at is not null && t.AppendTo(builder, units, call, state, ref at)) Push(state, call.Given[0]);
    }

    private static void AppendFormat(MemoryTranslator t, MemoryCall call, MemoryState state, ref StepPlace? at)
    {
        int first = call.Method.Signature.ParameterTypes[0].Is(PrimitiveTypeCode.String) ? 1 : 2;
        ModelValue provider = first == 1 ? t.Number(0) : call.Given[1].Single, builder = t.ObjectIn(call);
        if (t.SourceOf(provider, state) == FormatSource.Unknown || KnownTextOf(call.Given[first].Single) is not { } format || PiecesOf(format) is not { } pieces || t.ObjectsIn(call, first + 1, state, ref at) is not { } objects || pieces.Exists(p => p.Hole >= objects.Length))
        {
            if (at is not null) t.CallAsItIs(call, state, ref at);
            return;
        }
        if (!t.AskForObject(builder, state, ref at)) return;
        CilType any = t._method.Assembly.Types.GetPrimitiveType(PrimitiveTypeCode.Object);
        foreach (FormatPiece piece in pieces)
        {
            bool isInPieces = piece.Hole is { } own && t.IsWrittenInPieces(t.OnObject(any, objects[own]), any, piece.Format, provider, state);
            ModelValue? units = piece.Hole is not { } hole ? t.UnitsOf(piece.Text) : t.UnitsOfPart(t.OnObject(any, objects[hole]), any, piece.Format, provider, call, state, ref at);
            if (units is null || at is null || !t.AppendTo(builder, units, piece.Width, isInPieces, call, state, ref at)) return;
        }
        Push(state, call.Given[0]);
    }

    /// <summary>What <c>builder.Append($"...")</c> is compiled to: the builder gets each part at once.</summary>
    private static Meaning? MeaningOfBuilderHandler(CilMethod called) => called.Name != "AppendFormatted" || called.Signature.ParameterTypes[0].Kind == CilTypeKind.Generic ? null : static (MemoryTranslator t, MemoryCall call, MemoryState state, ref StepPlace? at) =>
    {
        CilType[] parameters = [.. call.Method.Signature.ParameterTypes];
        CilType type = call.Method.TypeArguments is [var only] ? only : parameters[0];
        MemoryLayout layout = t._layouts.Of(MemoryCode.TypeOf(call.Method));
        int width = 0;
        string? format = null;
        bool isKnown = true;
        for (int i = 1; i < parameters.Length; i++)
        {
            ModelValue given = call.Given[i + 1].Single;
            if (parameters[i].Is(PrimitiveTypeCode.Int32)) (width, isKnown) = ((int)(uint)(given.IsLiteral ? given.Literal : 0), isKnown && given.IsLiteral);
            else if (!(given.IsLiteral && given.Literal == 0)) isKnown &= (format = KnownTextOf(given)) is not null;
        }
        if (!isKnown)
        {
            t.CallAsItIs(call, state, ref at);
            return;
        }
        ModelValue?[] leaves = t.Read(state, t.PlaceIn(call, 0), layout, ref at);
        if (at is null) return;
        if (leaves[FieldOf(layout, "_stringBuilder").First] is not { } builder || leaves[FieldOf(layout, ProviderOfHandler).First] is not { } provider) throw t.Refuse("a variable that is read before it is written", call.Instruction);
        bool isInPieces = t.IsWrittenInPieces(call.Given[1], type, format, provider, state);
        if (t.UnitsOfPart(call.Given[1], type, format, provider, call, state, ref at) is { } units && at is not null && t.AskForObject(builder, state, ref at)) t.AppendTo(builder, units, width, isInPieces, call, state, ref at);
    };

    /// <summary>
    /// Whether .NET writes a part into the room that the builder has left before it knows that all of it fits. It does so for a date in a format that it goes through letter by letter.
    /// </summary>
    private bool IsWrittenInPieces(MemorySlot value, CilType type, string? format, ModelValue provider, MemoryState state)
    {
        if (type is { Kind: CilTypeKind.Generic, Element.Text: "System.Nullable`1", Arguments: [var inside] }) type = inside;
        else if (value.Kind == StackKind.Object && ExactOf(value.Single, state) is { } exact) type = exact;
        return DateKindOf(type) is { } date and not DateKind.Length && PlanOf(date, format, DateSourceOf(provider, state) == FormatSource.Invariant) is not { IsFixed: true };
    }

    /// <summary>Gives characters to a builder, with spaces to a width: these are a text of their own.</summary>
    /// <param name="builder">The builder.</param>
    /// <param name="units">The characters.</param>
    /// <param name="width">How wide the part is at least. Below zero the spaces come behind it.</param>
    /// <param name="isInPieces">Whether the characters were written before .NET knew that there is room for them.</param>
    /// <param name="call">The call that is looked at.</param>
    /// <param name="state">What there is.</param>
    /// <param name="at">Where steps are written.</param>
    /// <returns>False when the way ends here.</returns>
    private bool AppendTo(ModelValue builder, ModelValue units, int width, bool isInPieces, MemoryCall call, MemoryState state, ref StepPlace? at)
    {
        // With spaces in front the part is written elsewhere first.
        if (isInPieces && width <= 0 && !ForgetRoom(builder, units, call, state, ref at)) return false;
        if (width == 0) return AppendTo(builder, units, call, state, ref at);
        ModelValue spaces = _values.Calculate(RealFunction.Named("Dotnet.spaces"), units, _values.Literal(32, (uint)width));
        return width < 0 ? AppendTo(builder, units, call, state, ref at) && AppendTo(builder, spaces, call, state, ref at) : AppendTo(builder, spaces, call, state, ref at) && AppendTo(builder, units, call, state, ref at);
    }

    /// <summary>Where a part does not fit, some of it stays in the room behind the last character. The builder writes over it, except when it may not grow.</summary>
    /// <returns>False when the way ends here.</returns>
    private bool ForgetRoom(ModelValue builder, ModelValue units, MemoryCall call, MemoryState state, ref StepPlace? at)
    {
        MemoryLayout layout = ObjectLayout(CoreType(ClassOfBuilders), call.Instruction);
        ModelValue characters = Of("readObject", state.Memory, builder, CellOf(layout, "m_ChunkChars")), used = Of("read32", state.Memory, builder, CellOf(layout, "m_ChunkLength"), Number(0));
        if (!AskForObject(characters, state, ref at)) return false;
        ModelValue all = LengthOf(state, characters), room = _values.Binary(ModelOperation.Subtract, all, used);
        if (!Fails(UnsignedLess(all, used), "System.ArgumentOutOfRangeException", state, ref at)) return false;
        state.Memory = _values.Select(Less(ModelOperation.SignedLess, room, _values.Length(units)), Of("forget", state.Memory, characters, Number(0), Times(_values.Resize(used, 64, signed: true), 2), Times(_values.Resize(room, 64, signed: true), 2)), state.Memory);
        return true;
    }

    private ModelValue CellOf(MemoryLayout layout, string name) => _values.CellNumber((ulong)layout.Fields.Values.Single(f => f.Name == name).Cell, name);

    private bool AppendTo(ModelValue builder, ModelValue units, MemoryCall call, MemoryState state, ref StepPlace? at)
    {
        if (units.Operation == ModelOperation.EmptyArray) return true;
        CodeAssembly core = _method.Assembly.Library.Load(RunMemory.CoreLibrary);
        if (!core.TryFindType(ClassOfBuilders, out TypeDefinitionHandle type)) throw Refuse(ClassOfBuilders, call.Instruction);
        CilMethod append = CilMethod.OfType(core, type).Single(static m => m.Name == "Append" && m.Signature.ParameterTypes is [{ Kind: CilTypeKind.Primitive, Primitive: PrimitiveTypeCode.String }]);
        PushNewText(units, state);
        MemorySlot text = Pop(state, call.Instruction);
        CallKnown(append, [OnObject(CoreType(ClassOfBuilders), builder), text], call.Instruction, state, ref at);
        if (at is null) return false;
        Pop(state, call.Instruction);
        return true;
    }

    /// <summary>The objects that a call is given behind some other values: one by one, or in an array or a span of which the code says how long it is.</summary>
    /// <returns>Null when the code does not say how many they are, and when the way ends here.</returns>
    private ModelValue[]? ObjectsIn(MemoryCall call, int first, MemoryState state, ref StepPlace? at)
    {
        if (!IsRowOfObjects(call.Method.Signature.ParameterTypes[^1]))
        {
            foreach (MemorySlot one in call.Given[first..]) KeepClass(one, state);
            return [.. call.Given[first..].Select(static g => g.Single)];
        }
        MemorySlot row = call.Given[^1];
        (ModelValue? array, ModelValue? cell, ModelValue? count) = row.Kind == StackKind.Object ? (row.Single, Number(0), IsNew(row.Single) ? LengthOf(state, row.Single) : null) : (row.Leaves[0], row.Leaves[1], row.Leaves[3]);
        if (count is not { IsLiteral: true } || (ulong)count.Literal > 64 || array is null || cell is null) return null;
        if (row.Kind == StackKind.Object && ObjectsOf(array, state) is { } known) return known;
        // A span can say that it has more of them than there are.
        if (row.Kind != StackKind.Object && !AskForAll([array, cell, row.Leaves[2]!, count], LayoutOf(_method.Assembly.Types.GetPrimitiveType(PrimitiveTypeCode.Object), call.Instruction), call.Instruction, state, ref at)) return null;
        return [.. Enumerable.Range(0, (int)count.Literal).Select(i => ObjectAt(state.Memory, array, CellAfter(cell, i)))];
    }

    /// <summary>The objects in an array that only the evaluation stack has.</summary>
    private ModelValue[]? ObjectsOf(ModelValue array, MemoryState state)
        => state.Filled.TryGetValue(array, out ImmutableDictionary<ulong, ModelValue>? filled) && state.Classes.GetValueOrDefault(array)?.Length is { } count && (ulong)count.Literal <= 64
            ? [.. Enumerable.Range(0, (int)count.Literal).Select(i => filled.GetValueOrDefault((ulong)i) ?? Number(0))] : null;

    /// <summary>The object that stands in a cell. Where the memory says itself what was written there, it is that.</summary>
    private ModelValue ObjectAt(ModelValue memory, ModelValue on, ModelValue cell)
    {
        for (ModelValue now = memory; now.Operation == ModelOperation.Calculate; now = now.Arguments[0])
        {
            string name = RealFunction.All[(int)now.Literal].Name["Dotnet.Memory.".Length..];
            if (name == "writeObject")
            {
                if (now.Arguments[1] != on)
                {
                    if (AreTwoNew(now.Arguments[1], on)) continue;
                    break;
                }
                if (NumberOf(now.Arguments[2]) is not { } there || NumberOf(cell) is not { } wanted) break;
                if (there == wanted) return now.Arguments[3];
            }
            // A number is never written over an object.
            else if (!IsQuestion("Dotnet.Memory." + name) && !name.StartsWith("write", StringComparison.Ordinal) && !(name is "addObject" or "addNumbers" or "addArray" or "addArrayOf" or "addBytes" or "addUnits" or "addText" or "makeText" or "makeNumberText" or "makeEnumText" or "makeWrittenNumber" or "withText" or "addThrown" && !(IsNextOf(on) == now.Arguments[0]))) break;
        }
        return Of("readObject", memory, on, cell);

        static ulong? NumberOf(ModelValue number) => number.IsLiteral || number.Operation == ModelOperation.CellNumber ? (ulong)number.Literal : null;
        static ModelValue? IsNextOf(ModelValue number) => number.Operation == ModelOperation.Calculate && RealFunction.All[(int)number.Literal].Name == "Dotnet.Memory.next" ? number.Arguments[0] : null;
        static bool AreTwoNew(ModelValue a, ModelValue b) => IsNextOf(a) is { } before && IsNextOf(b) is { } other && before != other;
    }
}
