// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Linq;
using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <remarks>
/// <c>StringComparison.OrdinalIgnoreCase</c>, which of two texts comes first with it and with <c>Ordinal</c>, and the comparers that say the same.
/// Without regard to case .NET compares the upper case of the characters, which it has from a table of its own for ASCII, and for the others from the library of the computer: ICU, Windows, or with
/// <c>InvariantGlobalization</c> a table of .NET again. So <c>Dotnet.Unicode.sameIgnoringCase</c> knows the upper case of ASCII, and has an unknown function for every other character.
/// .NET has several ways to one answer, for short and long texts and with a constant. They all give what is equal for the whole part that is compared: a search is the first or last place where the part that begins there is equal.
/// </remarks>
internal sealed partial class MethodTranslator
{
    private const ulong OrdinalIgnoreCase = (ulong)StringComparison.OrdinalIgnoreCase;
    private const string OrdinalType = "System.Globalization.Ordinal";
    private const string EqualityComparer = "System.Collections.Generic.IEqualityComparer`1";

    /// <summary>Whether a method that can go without regard to case does. That it goes by a language, or that only the caller says how, is refused.</summary>
    private bool IgnoresCase(CilMethod callee, ModelValue comparison, CilInstruction instruction)
    {
        if (SaysIgnoreCase(comparison)) return true;
        if (!comparison.IsLiteral || comparison.Literal != Ordinal) throw Refuse($"the method {callee.Display} with another comparison than StringComparison.Ordinal or OrdinalIgnoreCase", instruction);
        return false;
    }

    private static bool SaysIgnoreCase(ModelValue comparison) => comparison.IsLiteral && comparison.Literal == OrdinalIgnoreCase;

    /// <summary>Whether two arrays of characters are equal without regard to case.</summary>
    private ModelValue SameIgnoringCase(ModelValue a, ModelValue b) => _values.Calculate(RealFunction.SameIgnoringCase, a, b);

    /// <summary>The same for two texts. Null is equal to null alone.</summary>
    private ModelValue SameTextIgnoringCase(ModelValue a, ModelValue b)
        => _values.Select(_values.IsNull(a), _values.IsNull(b), _values.And(_values.Not(_values.IsNull(b)), SameIgnoringCase(_values.Units(a), _values.Units(b))));

    /// <summary>Whether an array of characters begins or ends with another one. The part is cut out first: half of a character at its edge stands alone then.</summary>
    private ModelValue HasAtItsEdgeIgnoringCase(ModelValue units, ModelValue part, bool atEnd)
    {
        ModelValue length = _values.Length(units), many = _values.Length(part);
        ModelValue start = atEnd ? _values.Binary(ModelOperation.Subtract, length, many) : _values.Literal(32, 0);
        return _values.And(_values.Not(_values.Compare(ModelOperation.UnsignedLess, length, many)), SameIgnoringCase(PartOf(_values, units, start, many), part));
    }

    /// <summary>The first or last place at which an array of characters has another one, or -1.</summary>
    private ModelValue PlaceIgnoringCase(CilMethod callee, bool fromEnd, ModelValue units, ModelValue part, CilInstruction instruction, ref StepPlace place)
        => Search(FindSearchIgnoringCase(callee.Assembly, fromEnd) ?? throw Refuse($"the method {callee.Display}", instruction), [units, part], instruction, ref place);

    /// <summary>
    /// What <c>string.Compare</c> or <c>string.CompareOrdinal</c> gives for two texts, or null when it is another method. Of a number that is not 0 no more is known than its sign, and not always that: .NET promises no more, and
    /// gives other numbers on Windows than with ICU.
    /// </summary>
    private bool? CompareOfTexts(CilMethod callee, CilType[] types, CilInstruction instruction, CodeState state)
    {
        bool saysHow = types is [_, _, var how] && how.Text == "System.StringComparison";
        if (!callee.IsStatic || types.Length != (saysHow ? 3 : 2) || callee.Name != (saysHow ? "Compare" : "CompareOrdinal") || !IsString(types[0]) || !IsString(types[1])) return null;
        bool ignoresCase = saysHow && IgnoresCase(callee, Pop(state, instruction), instruction);
        ModelValue b = PopText(state, instruction), a = PopText(state, instruction);
        Push(state, OrderOfTexts(a, b, saysHow ? TextOrder.Compare : TextOrder.CompareOrdinal, ignoresCase));
        return true;
    }

    /// <summary>Null comes before every text. Of the number for it no more is known than its sign either.</summary>
    private ModelValue OrderOfTexts(ModelValue a, ModelValue b, TextOrder way, bool ignoresCase)
    {
        ModelValue first = _values.Units(a), second = _values.Units(b);
        return _values.Select(_values.IsNull(a), _values.Select(_values.IsNull(b), _values.Literal(32, 0), _values.Calculate(RealFunction.OrderOfNull(way, ignoresCase, isFirst: true), second)),
            _values.Select(_values.IsNull(b), _values.Calculate(RealFunction.OrderOfNull(way, ignoresCase, isFirst: false), first), _values.Calculate(RealFunction.Order(way, ignoresCase), first, second)));
    }

    /// <summary>Whether a value is <c>StringComparer.Ordinal</c> or <c>StringComparer.OrdinalIgnoreCase</c>.</summary>
    private bool IsComparer(ModelValue value) => value == _ordinal || value == _ignoringCase;

    /// <summary>Whether a variable or field is for one that compares two texts.</summary>
    private static bool IsForComparer(CilType type)
        => type.Text == "System.StringComparer" || (type is { Kind: CilTypeKind.Generic, Element.Text: EqualityComparer or "System.Collections.Generic.IComparer`1" } && IsString(type.Arguments[0]));

    /// <summary>
    /// <c>StringComparer.Ordinal</c> and <c>StringComparer.OrdinalIgnoreCase</c>, and what they say of two texts. Each is one object of .NET, which nobody can change. Whoever hands it on to anything that is not read here is refused there.
    /// </summary>
    private bool? CallOfStringComparer(CilMethod callee, CilInstruction instruction, CodeState state)
    {
        if (callee.Assembly.Name != "System.Private.CoreLib") return null;
        if (callee is { IsStatic: true, TypeName: "System.StringComparer", Name: "get_Ordinal" or "get_OrdinalIgnoreCase" })
        {
            Push(state, callee.Name == "get_Ordinal" ? _ordinal : _ignoringCase);
            return true;
        }
        if (callee.IsStatic || callee.Signature.ParameterTypes is not [var one, var other] || state.Stack.Count < 3) return null;
        ModelValue comparer = state.Stack[^3];
        if (!IsComparer(comparer)) return null;
        // `Equals` and `Compare` for two objects ask what the objects are, and a hash code says nothing that is the same in two runs.
        if (!IsString(one) || !IsString(other) || callee.Name is not ("Equals" or "Compare")) throw Refuse($"the method {callee.Display}", instruction);
        ModelValue b = PopText(state, instruction), a = PopText(state, instruction);
        Pop(state, instruction);
        Push(state, callee.Name == "Compare" ? OrderOfTexts(a, b, TextOrder.Comparer, comparer == _ignoringCase) : _values.FromBool(comparer == _ordinal ? _values.Equal(a, b) : SameTextIgnoringCase(a, b)));
        return true;
    }

    /// <summary>A question of <c>MemoryExtensions</c> about two spans of characters, without regard to case.</summary>
    private void CompareSpansIgnoringCase(CilMethod callee, ModelValue first, ModelValue second, CilInstruction instruction, CodeState state, ref StepPlace place)
    {
        switch (callee.Name)
        {
            case "Equals":
                Push(state, _values.FromBool(SameIgnoringCase(first, second)));
                break;
            case "StartsWith" or "EndsWith":
                Push(state, _values.FromBool(HasAtItsEdgeIgnoringCase(first, second, callee.Name == "EndsWith")));
                break;
            default:
                ModelValue found = PlaceIgnoringCase(callee, callee.Name == "LastIndexOf", first, second, instruction, ref place);
                Push(state, callee.Name == "Contains" ? _values.FromBool(_values.Not(_values.Equal(found, _values.Literal(32, NotFound)))) : found);
                break;
        }
    }

    // ---- models ---------------------------------------------------------------------------

    /// <summary>The method of .NET to which every search without regard to case goes.</summary>
    private static CilMethod? FindSearchIgnoringCase(CodeAssembly core, bool fromEnd)
    {
        if (!core.TryFindType(OrdinalType, out TypeDefinitionHandle type)) return null;
        string name = fromEnd ? "LastIndexOfOrdinalIgnoreCase" : "IndexOfOrdinalIgnoreCase";
        return core.Metadata.GetTypeDefinition(type).GetMethods().Where(m => core.Metadata.StringComparer.Equals(core.Metadata.GetMethodDefinition(m).Name, name))
            .Select(m => new CilMethod(core, m, CilContext.None)).SingleOrDefault(static m => SearchIgnoringCaseModel(m) is not null);
    }

    private static MethodModel? SearchIgnoringCaseModel(CilMethod method)
    {
        if (method is not { IsStatic: true, TypeName: OrdinalType } || method.Assembly.Name != "System.Private.CoreLib" || method.Name is not ("IndexOfOrdinalIgnoreCase" or "LastIndexOfOrdinalIgnoreCase")) return null;
        if (method.Signature.ParameterTypes is not [var source, var value] || !IsCharReadOnlySpan(source) || !IsCharReadOnlySpan(value)) return null;
        bool fromEnd = method.Name == "LastIndexOfOrdinalIgnoreCase";

        var values = new ModelValues();
        ModelValue[] parameters = [values.Variable(Letters, "source"), values.Variable(Letters, "value")];
        ModelValue zero = values.Literal(32, 0), one = values.Literal(32, 1), none = values.Literal(32, NotFound);
        ModelValue length = values.Length(parameters[0]), many = values.Length(parameters[1]);
        var root = new StepPlace(null);
        StepPlace tooShort = root.Below(), longEnough = root.Below();
        root.Step = new ChoiceStep(values.Compare(ModelOperation.UnsignedLess, length, many), tooShort, longEnough);
        tooShort.Step = new ReturnStep(none);

        ModelValue last = values.Binary(ModelOperation.Subtract, length, many);
        var loop = new LoopStep(0, root);
        ModelValue[] known = Keep(values, loop, parameters);
        ModelValue pos = values.Variable(ModelType.Bits32, "pos");
        loop.State.Add(new LoopVariable(pos, fromEnd ? last : zero, 2, []));
        StepPlace found = loop.Round.Below(), other = loop.Round.Below();
        // With nothing to look for, the first place that is asked is the answer: 0, or from the end the length.
        loop.Round.Step = new ChoiceStep(values.Calculate(RealFunction.SameIgnoringCase, PartOf(values, known[0], pos, values.Length(known[1])), known[1]), found, other);
        found.Step = new ReturnStep(pos);
        StepPlace onward = other.Below(), nowhere = other.Below();
        ModelValue hasMore = fromEnd ? values.Not(values.Equal(pos, zero)) : values.Compare(ModelOperation.UnsignedLess, pos, values.Binary(ModelOperation.Subtract, values.Length(known[0]), values.Length(known[1])));
        other.Step = new ChoiceStep(hasMore, onward, nowhere);
        onward.Step = new NextStep(loop, [values.Binary(fromEnd ? ModelOperation.Subtract : ModelOperation.Add, pos, one)]);
        nowhere.Step = new ReturnStep(none);
        longEnough.Step = loop;
        return new MethodModel(method, parameters, ModelType.Bits32, root, parameters, [], false, false, [], []);
    }
}
