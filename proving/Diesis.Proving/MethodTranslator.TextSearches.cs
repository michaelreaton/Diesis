// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System.Linq;
using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <remarks>
/// The methods of <c>string</c> that look for something in a text and compare characters by their numbers. .NET asks the same code for them as for a span of characters, so they have the
/// models of <c>MemoryExtensions</c> here. Without <c>StringComparison.Ordinal</c> or <c>OrdinalIgnoreCase</c>, a search for a text goes by the rules of a language and is refused, apart from <c>Contains</c> and <c>Replace</c>.
/// </remarks>
internal sealed partial class MethodTranslator
{
    private static readonly ModelType Letters = ModelType.ArrayOf(ModelType.Bits16);

    /// <summary>A search in a text. Null when the method is another one, or when it goes by a language.</summary>
    private bool? SearchInText(CilMethod callee, CilType[] types, CilInstruction instruction, CodeState state, ref StepPlace? place)
    {
        bool saysHow = types is [.., var last] && last.Text == "System.StringComparison";
        string kinds = string.Concat(types.SkipLast(saysHow ? 1 : 0).Select(static t => t.Is(PrimitiveTypeCode.Char) ? 'c' : IsString(t) ? 's' : t.Is(PrimitiveTypeCode.Int32) ? 'i' : '?'));
        bool isKnown = (callee.Name, kinds) switch
        {
            ("Contains", "c" or "s") or ("Replace", "ss") => true,
            ("IndexOf", "c" or "ci" or "cii") or ("LastIndexOf", "c") => true,
            ("Replace", "cc") or ("Trim" or "TrimStart" or "TrimEnd", "" or "c") => !saysHow,
            ("IndexOf", "s" or "si" or "sii") or ("LastIndexOf", "s") or ("StartsWith" or "EndsWith", "c" or "s") => saysHow,
            _ => false,
        };
        if (!isKnown) return null;

        bool ignoresCase = false;
        if (saysHow && callee.Name == "Replace") RequireOrdinal(callee, Pop(state, instruction), instruction);
        else if (saysHow) ignoresCase = IgnoresCase(callee, Pop(state, instruction), instruction);
        var given = new ModelValue[kinds.Length];
        for (int i = given.Length - 1; i >= 0; i--)
        {
            given[i] = kinds[i] switch
            {
                's' => PopText(state, instruction),
                'c' => _values.Resize(PopNumber(state, instruction), 16, signed: false),
                _ => PopNumber(state, instruction),
            };
        }
        ModelValue text = PopText(state, instruction);
        if (place is null) return false;

        // Here .NET writes the comparison out only when the text that is looked for is a constant.
        if (callee.Name is "StartsWith" or "EndsWith" && kinds == "s") RequireInOrder(callee, given[0], text, types.Length, true, state, instruction);
        if (!Fails(_values.IsNull(text), "System.NullReferenceException", ref place)) return false;
        if (place is null) return true;
        if (kinds.StartsWith('s') && !Fails(_values.IsNull(given[0]), "System.ArgumentNullException", ref place)) return false;
        if (place is null) return true;

        ModelValue units = _values.Units(text), none = _values.Literal(32, NotFound);
        if (callee.Name is "Replace" or "Trim" or "TrimStart" or "TrimEnd")
        {
            ModelValue[] letters = [.. given.Select((g, i) => kinds[i] == 's' ? _values.Units(g) : g)];
            if (kinds == "ss" && !Fails(_values.Equal(_values.Length(letters[0]), _values.Literal(32, 0)), "System.ArgumentException", ref place)) return false;
            if (place is null) return true;
            Push(state, Search(WithoutComparison(callee, types, saysHow, instruction), [units, .. letters], instruction, ref place));
            return true;
        }

        ModelValue? start = kinds.Length > 1 ? given[1] : null;
        if (start is not null)
        {
            ModelValue length = _values.Length(units), rest = _values.Binary(ModelOperation.Subtract, length, start);
            ModelValue isOutside = _values.Compare(ModelOperation.UnsignedLess, length, start);
            if (kinds.Length == 3) isOutside = _values.Or(isOutside, _values.Compare(ModelOperation.UnsignedLess, rest, given[2]));
            if (!Fails(isOutside, "System.ArgumentOutOfRangeException", ref place)) return false;
            if (place is null) return true;
            units = PartOf(_values, units, start, kinds.Length == 3 ? given[2] : rest);
        }
        if (ignoresCase)
        {
            ModelValue wanted = kinds[0] == 'c' ? _values.Elements(ModelType.Bits16, [given[0]]) : _values.Units(given[0]);
            if (callee.Name is "StartsWith" or "EndsWith")
            {
                Push(state, _values.FromBool(HasAtItsEdgeIgnoringCase(units, wanted, callee.Name == "EndsWith")));
                return true;
            }
            PushPlace(PlaceIgnoringCase(callee, callee.Name == "LastIndexOf", units, wanted, instruction, ref place));
            return true;
        }
        if (kinds == "c" && callee.Name is "StartsWith" or "EndsWith")
        {
            Push(state, _values.FromBool(HasAtItsEdge(units, given[0], callee.Name == "EndsWith")));
            return true;
        }
        string name = callee.Name == "Contains" ? "IndexOf" : callee.Name;
        ModelValue found = kinds[0] == 'c' ? NumberOf(name, callee, types[0], units, given[0], instruction, ref place)
            : Search(FindCharSpanSearch(callee.Assembly, name) ?? throw Refuse($"the method {callee.Display}", instruction), [units, _values.Units(given[0])], instruction, ref place);
        if (callee.Name is "StartsWith" or "EndsWith") Push(state, _values.FromBool(found));
        else PushPlace(found);
        return true;

        void PushPlace(ModelValue found) => Push(state, callee.Name == "Contains" ? _values.FromBool(_values.Not(_values.Equal(found, none)))
            : start is null ? found : _values.Select(_values.Equal(found, none), none, _values.Binary(ModelOperation.Add, start, found)));
    }

    /// <summary>Whether an array of characters begins or ends with a character.</summary>
    private ModelValue HasAtItsEdge(ModelValue units, ModelValue letter, bool atEnd)
    {
        ModelValue at = atEnd ? _values.Binary(ModelOperation.Subtract, _values.Length(units), _values.Literal(32, 1)) : _values.Literal(32, 0);
        return _values.And(_values.InRange(at, units), _values.Equal(_values.Element(units, at), letter));
    }

    /// <summary><c>Replace(string, string, StringComparison)</c> does with <c>Ordinal</c> what the method without the third argument does.</summary>
    private CilMethod WithoutComparison(CilMethod callee, CilType[] types, bool saysHow, CilInstruction instruction)
    {
        if (!saysHow) return callee;
        MetadataReader metadata = callee.Assembly.Metadata;
        return metadata.GetTypeDefinition(callee.DeclaringType).GetMethods().Where(m => metadata.StringComparer.Equals(metadata.GetMethodDefinition(m).Name, callee.Name))
            .Select(m => new CilMethod(callee.Assembly, m, callee.Context)).SingleOrDefault(m => m.Signature.ParameterTypes.Length == types.Length - 1 && m.Signature.ParameterTypes.Zip(types).All(static p => p.First.SameAs(p.Second)))
            ?? throw Refuse($"the method {callee.Display}", instruction);
    }

    /// <summary>So many elements from a number on. They have to be there.</summary>
    private static ModelValue PartOf(ModelValues values, ModelValue array, ModelValue start, ModelValue many)
        => values.Copy(array, start, values.NewArray(array.Type.Element!, many), values.Literal(32, 0), many);

    // ---- models ---------------------------------------------------------------------------

    /// <summary>
    /// The model of a method that makes a text out of another one, or null when it is not one of these. The text on which it is called stands in it as an array of characters: who calls it has asked whether it is
    /// null, and whether the text to replace is null.
    /// </summary>
    private static MethodModel? ChangedTextModel(CilMethod method)
    {
        if (method is not { IsStatic: false, TypeName: "System.String" } || method.Assembly.Name != "System.Private.CoreLib") return null;
        CilType[] types = [.. method.Signature.ParameterTypes];
        bool isPlain = types.Length == 0 || (types.Length == 1 && types[0].Is(PrimitiveTypeCode.Char));
        MethodModel? model = method.Name switch
        {
            "Replace" when types.Length == 2 && types.All(static t => t.Is(PrimitiveTypeCode.Char)) => BuildReplace(method),
            "Replace" when types.Length == 2 && types.All(IsString) => BuildReplaceText(method),
            "Trim" when isPlain => BuildTrim(method, atStart: true, atEnd: true),
            "TrimStart" when isPlain => BuildTrim(method, atStart: true, atEnd: false),
            "TrimEnd" when isPlain => BuildTrim(method, atStart: false, atEnd: true),
            _ => null,
        };
        // Only a text in place of another one can make it longer.
        return model is null || (method.Name == "Replace" && IsString(types[0])) ? model : model with { MakesNoLonger = true };
    }

    private static MethodModel BuildReplace(CilMethod method)
    {
        var values = new ModelValues();
        ModelValue[] parameters = [values.Variable(Letters, "units"), values.Variable(ModelType.Bits16, "oldChar"), values.Variable(ModelType.Bits16, "newChar")];
        ModelValue one = values.Literal(32, 1);
        var root = new StepPlace(null);
        var loop = new LoopStep(0, root);
        ModelValue[] known = Keep(values, loop, parameters[1..]);
        ModelValue i = values.Variable(ModelType.Bits32, "i"), made = values.Variable(Letters, "made");
        loop.State.Add(new LoopVariable(i, values.Literal(32, 0), 3, []));
        loop.State.Add(new LoopVariable(made, parameters[0], 4, []));

        StepPlace inside = loop.Round.Below(), done = loop.Round.Below();
        loop.Round.Step = new ChoiceStep(values.Compare(ModelOperation.UnsignedLess, i, values.Length(made)), inside, done);
        done.Step = new ReturnStep(values.TextOf(made));
        StepPlace same = inside.Below(), other = inside.Below();
        inside.Step = new ChoiceStep(values.Equal(values.Element(made, i), known[0]), same, other);
        ModelValue next = values.Binary(ModelOperation.Add, i, one);
        same.Step = new NextStep(loop, [next, values.SetElement(made, i, known[1])]);
        other.Step = new NextStep(loop, [next, made]);
        root.Step = loop;
        return new MethodModel(method, parameters, ModelType.Characters, root, parameters, [], false, false, [], []);
    }

    /// <summary>From the left to the right: where the old text stands, the new one is written and the search goes on behind the old one, else one character is taken over.</summary>
    private static MethodModel BuildReplaceText(CilMethod method)
    {
        var values = new ModelValues();
        ModelValue[] parameters = [values.Variable(Letters, "units"), values.Variable(Letters, "oldValue"), values.Variable(Letters, "newValue")];
        ModelValue zero = values.Literal(32, 0), one = values.Literal(32, 1);
        var root = new StepPlace(null);
        var loop = new LoopStep(0, root);
        ModelValue[] known = Keep(values, loop, parameters);
        ModelValue pos = values.Variable(ModelType.Bits32, "pos"), j = values.Variable(ModelType.Bits32, "j"), made = values.Variable(Letters, "made");
        loop.State.Add(new LoopVariable(pos, zero, 3, []));
        loop.State.Add(new LoopVariable(j, zero, 4, []));
        loop.State.Add(new LoopVariable(made, values.EmptyArray(ModelType.Bits16), 5, []));

        StepPlace done = loop.Round.Below(), inside = loop.Round.Below();
        loop.Round.Step = new ChoiceStep(values.Equal(pos, values.Length(known[0])), done, inside);
        done.Step = new ReturnStep(values.TextOf(made));
        StepPlace found = inside.Below(), looking = inside.Below();
        inside.Step = new ChoiceStep(values.Equal(j, values.Length(known[1])), found, looking);
        found.Step = new NextStep(loop, [values.Binary(ModelOperation.Add, pos, j), zero, values.Append(made, known[2])]);
        StepPlace same = looking.Below(), other = looking.Below();
        ModelValue at = values.Binary(ModelOperation.Add, pos, j);
        looking.Step = new ChoiceStep(values.And(values.InRange(at, known[0]), values.Equal(values.Element(known[0], at), values.Element(known[1], j))), same, other);
        same.Step = new NextStep(loop, [pos, values.Binary(ModelOperation.Add, j, one), made]);
        other.Step = new NextStep(loop, [values.Binary(ModelOperation.Add, pos, one), zero, values.Push(made, values.Element(known[0], pos))]);
        // Who calls it has asked this before. A theorem about the method itself is told.
        StepPlace isEmpty = root.Below(), has = root.Below();
        root.Step = new ChoiceStep(values.Equal(values.Length(parameters[1]), zero), isEmpty, has);
        isEmpty.Step = new ThrowStep("System.ArgumentException") { IsAskedBefore = true };
        has.Step = loop;
        return new MethodModel(method, parameters, ModelType.Characters, root, parameters, [], false, false, [], []);
    }

    /// <summary>Without a character given, white space is taken off.</summary>
    private static MethodModel BuildTrim(CilMethod method, bool atStart, bool atEnd)
    {
        var values = new ModelValues();
        ModelValue units = values.Variable(Letters, "units");
        ModelValue[] parameters = method.Signature.ParameterTypes.Length == 0 ? [units] : [units, values.Variable(ModelType.Bits16, "trimChar")];
        ModelValue zero = values.Literal(32, 0), one = values.Literal(32, 1);
        var root = new StepPlace(null);
        if (!atStart) FromTheEnd(root, root, parameters, zero);
        else
        {
            var loop = new LoopStep(0, root);
            ModelValue[] known = Keep(values, loop, parameters);
            ModelValue i = values.Variable(ModelType.Bits32, "i");
            loop.State.Add(new LoopVariable(i, zero, known.Length, []));
            StepPlace inside = loop.Round.Below(), nothing = loop.Round.Below();
            loop.Round.Step = new ChoiceStep(values.Compare(ModelOperation.UnsignedLess, i, values.Length(known[0])), inside, nothing);
            nothing.Step = new ReturnStep(values.Characters(""));
            StepPlace off = inside.Below(), stays = inside.Below();
            inside.Step = new ChoiceStep(IsTakenOff(known, i), off, stays);
            off.Step = new NextStep(loop, [values.Binary(ModelOperation.Add, i, one)]);
            if (atEnd) FromTheEnd(stays, loop.Round, known, i);
            else stays.Step = new ReturnStep(Part(known[0], i, values.Length(known[0])));
            root.Step = loop;
        }
        return new MethodModel(method, parameters, ModelType.Characters, root, parameters, [], false, false, [], []);

        void FromTheEnd(StepPlace place, StepPlace outside, ModelValue[] given, ModelValue start)
        {
            var loop = new LoopStep(1, outside);
            ModelValue[] known = Keep(values, loop, start.IsLiteral ? given : [.. given, start]);
            ModelValue first = start.IsLiteral ? start : known[^1], end = values.Variable(ModelType.Bits32, "end");
            loop.State.Add(new LoopVariable(end, values.Length(given[0]), known.Length, []));
            StepPlace nothing = loop.Round.Below(), inside = loop.Round.Below();
            loop.Round.Step = new ChoiceStep(values.Equal(end, first), nothing, inside);
            nothing.Step = new ReturnStep(values.Characters(""));
            StepPlace off = inside.Below(), stays = inside.Below();
            ModelValue last = values.Binary(ModelOperation.Subtract, end, one);
            inside.Step = new ChoiceStep(IsTakenOff(known, last), off, stays);
            off.Step = new NextStep(loop, [last]);
            stays.Step = new ReturnStep(Part(known[0], first, end));
            place.Step = loop;
        }

        ModelValue IsTakenOff(ModelValue[] known, ModelValue at)
        {
            ModelValue letter = values.Element(known[0], at);
            return parameters.Length == 1 ? values.Calculate(RealFunction.IsWhiteSpace, letter) : values.Equal(letter, known[1]);
        }

        ModelValue Part(ModelValue array, ModelValue start, ModelValue end) => values.TextOf(PartOf(values, array, start, values.Binary(ModelOperation.Subtract, end, start)));
    }

    /// <summary>The variables with which a round knows what no round changes.</summary>
    private static ModelValue[] Keep(ModelValues values, LoopStep loop, ModelValue[] outside)
    {
        var known = new ModelValue[outside.Length];
        for (int i = 0; i < known.Length; i++)
        {
            known[i] = values.Variable(outside[i].Type, outside[i].Name);
            loop.Kept.Add(new LoopVariable(known[i], outside[i], loop.Kept.Count, []));
        }
        return known;
    }
}
