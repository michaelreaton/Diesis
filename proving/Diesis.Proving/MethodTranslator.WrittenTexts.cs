// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection.Metadata;
using System.Text.RegularExpressions;

namespace Diesis.Proving;

/// <remarks>
/// Texts with values in them, as in <c>$"{count} of {limit}"</c>. What such a text says depends on the culture of the thread, so a model knows nothing of it. The text can only become part of the message of an
/// exception, or not be used at all. That is right only when it can be made without an exception and without the code of anybody else, so each value is one that .NET itself writes: a number, a <c>bool</c>, a
/// <c>char</c>, an enum or a text, with a format that exists for it. Everything else is refused by name.
/// </remarks>
internal sealed partial class MethodTranslator
{
    private const string Interpolation = "System.Runtime.CompilerServices.DefaultInterpolatedStringHandler";
    private const string Culture = "System.Globalization.CultureInfo";
    private const string FormatProvider = "System.IFormatProvider";

    [GeneratedRegex("^([CEFGNPcefgnp][0-9]{0,2}|[0#][0#.,]{0,40})\\z", RegexOptions.CultureInvariant)]
    private static partial Regex FormatOfNumber();

    [GeneratedRegex("^[DFGXdfgx]\\z", RegexOptions.CultureInvariant)]
    private static partial Regex FormatOfEnum();

    /// <summary>The types with a <c>ToString</c> that is that of a number.</summary>
    private static readonly HashSet<string> Numbers = ["System.SByte", "System.Byte", "System.Int16", "System.UInt16", "System.Int32", "System.UInt32", "System.Int64", "System.UInt64", "System.IntPtr", "System.UIntPtr",
        "System.Int128", "System.UInt128", "System.Double", "System.Single", "System.Decimal"];

    [GeneratedRegex("^[BDXbdx][0-9]{0,2}\\z", RegexOptions.CultureInvariant)]
    private static partial Regex FormatOfWholeNumber();

    /// <summary>One step in which the compiler puts such a text together. It uses a variable of its own for it, and nobody else has that.</summary>
    private bool CallOfInterpolation(CilMethod callee, CilInstruction instruction, CodeState state)
    {
        if (callee.TypeName != Interpolation || callee.Assembly.Name != "System.Private.CoreLib") return false;
        CilType[] types = [.. callee.Signature.ParameterTypes];
        if (state.Stack.Count <= types.Length) throw Refuse($"the method {callee.Display}", instruction);
        ModelValue[] given = [.. Enumerable.Range(0, types.Length).Select(i => state.Stack[^(types.Length - i)])];
        switch (callee.Name)
        {
            case ".ctor" when IsStartOfInterpolation(types, given):
            case "ToStringAndClear" when types.Length == 0:
                break;
            // Null would fail here. The compiler gives only what stands in the code.
            case "AppendLiteral" when given is [{ Operation: ModelOperation.Text, Name: not null }]:
                break;
            case "AppendFormatted" when types.Length > 0 && (callee.TypeArguments.Count == 1 || types[0].Is(PrimitiveTypeCode.String)):
                RequireWritten(callee.TypeArguments is [var only] ? only : types[0], types[1..], given[1..], instruction);
                break;
            default:
                throw Refuse($"the method {callee.Display}", instruction);
        }
        for (int i = 0; i < types.Length; i++) Pop(state, instruction);
        int variable = RequireInterpolation(Pop(state, instruction), instruction);
        switch (callee.Name)
        {
            case ".ctor":
                state.Written = state.Written.SetItem(variable, 0);
                break;
            case "ToStringAndClear":
                Push(state, Finish(state, variable, instruction));
                break;
            default:
                // A text can have a width, too.
                AddTo(state, variable, callee.Name == "AppendLiteral" ? MostOfPart(given[0]) : MostOfPart(given[0], callee.TypeArguments is [var written] ? written : types[0]) + MostFormatAlignment, instruction);
                break;
        }
        return true;
    }

    /// <summary>The same first step where the code is in a <c>try</c>: the compiler makes the value first and stores it then.</summary>
    private bool NewInterpolation(CilMethod constructor, CilInstruction instruction, CodeState state)
    {
        if (constructor.TypeName != Interpolation || constructor.Assembly.Name != "System.Private.CoreLib") return false;
        CilType[] types = [.. constructor.Signature.ParameterTypes];
        if (!IsStartOfInterpolation(types, [.. state.Stack.TakeLast(types.Length)])) throw Refuse($"the method {constructor.Display}", instruction);
        foreach (CilType _ in types) Pop(state, instruction);
        Push(state, _unknown.OfAnyLength());
        NeedsNoRoom();
        return true;
    }

    /// <summary>How many characters and values the text has, and perhaps for which culture it is. .NET takes room for as many at once, and there is none for a very large number.</summary>
    private bool IsStartOfInterpolation(CilType[] types, ModelValue[] given)
        => types.Length is 2 or 3 && types[0].Is(PrimitiveTypeCode.Int32) && types[1].Is(PrimitiveTypeCode.Int32) && given[..2].All(static g => g.IsLiteral && g.Literal <= MostHandlerInitialCount) && (types.Length == 2 || IsCulture(given[2]));

    /// <summary>A culture of .NET, for which a text is written. A model knows only that it is one.</summary>
    private bool CallOfCulture(CilMethod callee, CilInstruction instruction, CodeState state)
    {
        if (callee is not { IsStatic: true, Assembly.Name: "System.Private.CoreLib" }) return false;
        if (callee is { TypeName: Culture, Name: "get_InvariantCulture" or "get_CurrentCulture" or "get_CurrentUICulture" })
        {
            Push(state, callee.Name == "get_InvariantCulture" ? _invariantCulture : _culture);
            return true;
        }
        if (callee is not { TypeName: "System.String", Name: "Create" } || callee.Signature.ParameterTypes is not [var provider, { IsPlace: true } text]
            || provider.Text != FormatProvider || text.Element?.Text != Interpolation) return false;
        int variable = RequireInterpolation(Pop(state, instruction), instruction);
        if (!IsCulture(Pop(state, instruction))) throw Refuse($"the method {callee.Display} with another culture than one of .NET", instruction);
        Push(state, Finish(state, variable, instruction));
        return true;
    }

    private bool IsCulture(ModelValue value) => value == _culture || value == _invariantCulture || value == _null;

    /// <returns>The number of that variable.</returns>
    private int RequireInterpolation(ModelValue address, CilInstruction instruction)
    {
        int variable = address is { Type.Kind: ModelTypeKind.Address, Place: { Path.IsEmpty: true } place } ? place.Variable - _parameters.Count : -1;
        if (variable < 0 || variable >= _localTypes.Length || _localTypes[variable].Text != Interpolation) throw Refuse("an interpolated text in another place than a variable", instruction);
        return _parameters.Count + variable;
    }

    // ---- five parts or more with a plus ---------------------------------------------------

    /// <summary>The new arrays that only hold the parts of one text until <c>string.Concat</c> puts them together, by the number of their place.</summary>
    private readonly HashSet<int> _arraysOfParts = [];

    /// <summary>Those among them in which nothing is known of a part, and how many characters the longest of these has at most.</summary>
    private readonly Dictionary<int, int> _unknownParts = [];

    /// <summary>
    /// Finds the arrays that the compiler makes for <c>a + b + c + d + e</c>. Nobody else ever sees one: it stays on the stack, its elements are stored, and the next instruction that takes it is the call of
    /// <c>string.Concat</c>.
    /// </summary>
    private void FindArraysOfParts(List<CilInstruction> code)
    {
        if (!code.Any(static i => i.Operation == ILOpCode.Newarr)) return;
        int[] depths = CilStack.DepthsBefore(_assembly, code);
        for (int i = 0; i < code.Count; i++)
            if (code[i].Operation == ILOpCode.Newarr && i > 0 && code[i - 1].Operation is >= ILOpCode.Ldc_i4_0 and <= ILOpCode.Ldc_i4 && CallThatTakes(code, depths, i) is { } call && IsJoinOfArray(call)) _arraysOfParts.Add(PlaceMadeAt(code[i]));
    }

    /// <summary>The call that takes a new array of which until then only elements are stored. Null when anything else happens to it.</summary>
    private CilInstruction? CallThatTakes(List<CilInstruction> code, int[] depths, int made)
    {
        // How many values there are with the array on top of them. A copy of the reference, for the next element, is one above.
        int height = depths[made];
        var targets = new List<int>();
        for (int i = made + 1; i < code.Count; i++)
        {
            CilInstruction instruction = code[i];
            int below = depths[i] - CilStack.Of(_assembly, instruction).Takes;
            if (instruction.Operation == ILOpCode.Call && depths[i] == height && below == height - 1) return targets.All(t => t > code[made].Offset && t <= instruction.Offset) ? instruction : null;
            if (below <= height && !(instruction.Operation == ILOpCode.Nop || (instruction.Operation == ILOpCode.Dup && depths[i] == height) || (instruction.Operation == ILOpCode.Stelem_ref && below == height))) return null;
            targets.AddRange(instruction.IsBranch ? [(int)instruction.Operand] : instruction.Targets);
        }
        return null;
    }

    private bool IsJoinOfArray(CilInstruction call)
    {
        try
        {
            return CilMethod.Resolve(_assembly, Token(call), _method.Context) is { TypeName: "System.String", Name: "Concat", IsStatic: true, Assembly.Name: "System.Private.CoreLib" } callee
                && callee.Signature.ParameterTypes is [{ Kind: CilTypeKind.Array, Element: { } element }] && IsString(element);
        }
        catch (NotModeledException)
        {
            return false;
        }
    }

    /// <summary>Stores a part in such an array. Its length and the place of the part stand in the code, so nothing can fail. One of which nothing is known goes in as the empty text, and then nothing is known of the whole.</summary>
    private bool IsStoredAsPart(ModelValue value, CodeState state)
    {
        if (state.Stack.Count < 2 || state.Stack[^2].Place is not { Path.IsEmpty: true } place || !_arraysOfParts.Contains(place.Variable) || state.Variable(place.Variable) is not { } array || !state.Stack[^1].IsLiteral || state.Stack[^1].Type != ModelType.Bits32) return false;
        ModelValue whole = array;
        while (whole.Operation == ModelOperation.SetElement) whole = whole.Arguments[0];
        if (whole.Operation != ModelOperation.NewArray || !whole.Arguments[0].IsLiteral || state.Stack[^1].Literal >= whole.Arguments[0].Literal) return false;
        if (_unknown.MostOf(value) is { } most) _unknownParts[place.Variable] = Math.Max(most, _unknownParts.GetValueOrDefault(place.Variable));
        ModelValue part = IsAnyText(value) ? _values.Characters("") : OrNull(value);
        if (!IsCharacters(part)) return false;
        state.Variable(place.Variable) = _values.SetElement(array, state.Stack[^1], part);
        state.Stack.RemoveRange(state.Stack.Count - 2, 2);
        return true;
    }

    /// <summary>The text of all parts in such an array. A null among them adds nothing.</summary>
    private ModelValue Joined(ModelValue parts, int place, CilInstruction instruction)
    {
        // The last thing that was stored is the outermost. Each element is stored once.
        var stored = new SortedDictionary<UInt128, ModelValue>();
        ModelValue array = parts;
        for (; array.Operation == ModelOperation.SetElement; array = array.Arguments[0])
            if (!array.Arguments[1].IsLiteral || !stored.TryAdd(array.Arguments[1].Literal, array.Arguments[2])) throw Refuse("a text of parts that are not stored one by one", instruction);
        if (array.Operation != ModelOperation.NewArray) throw Refuse("a text of parts that are not stored one by one", instruction);
        if (_unknownParts.TryGetValue(place, out int most))
        {
            // Those that are not stored here are the ones of which nothing is known.
            return NewUnknownText(IsShort(array.Arguments[0]) ? stored.Values.Sum(part => (long)MostOfPart(part)) + ((long)array.Arguments[0].Literal * most) : Long, instruction);
        }
        ModelValue all = stored.Values.Aggregate(_values.EmptyArray(ModelType.Bits16), (before, part) => _values.Append(before, _values.Units(part)));
        RequireRoomForText(all, instruction);
        return _values.TextOf(all);
    }

    /// <summary><c>ToString()</c> of a number, also with a format or a culture, and of one that can be missing.</summary>
    private bool CallOfWrittenNumber(CilMethod callee, CilInstruction instruction, CodeState state)
    {
        if (callee is not { Name: "ToString", IsStatic: false, Assembly.Name: "System.Private.CoreLib" }) return false;
        CilType[] types = [.. callee.Signature.ParameterTypes];
        if (types.Length == 0 && SomeOf(callee.Parameters[0].Type) is var some && !some.SameAs(callee.Parameters[0].Type) && IsWrittenByDotnet(some))
        {
            Pop(state, instruction);
            Push(state, _unknown.Of(MostWritten(some)));
            return true;
        }
        if (!Numbers.Contains(callee.TypeName) || types.Length > 2 || state.Stack.Count <= types.Length) return false;
        for (int i = 0; i < types.Length; i++)
        {
            ModelValue given = state.Stack[^(types.Length - i)];
            if (IsString(types[i])) RequireKnownFormat(callee.Parameters[0].Type, given, instruction);
            else if (types[i].Text != FormatProvider || !IsCulture(given)) throw Refuse($"the method {callee.Display} with another culture than one of .NET", instruction);
        }
        for (int i = 0; i <= types.Length; i++) Pop(state, instruction);
        Push(state, _unknown.Of(MostOfNumber));
        return true;
    }

    /// <summary><c>ToString()</c> of an enum, for which the code names the method of <c>object</c>.</summary>
    private bool CallOfWrittenEnum(CilType written, CilInstruction instruction, CodeState state)
    {
        if (CodeTypes.Underlying(written).SameAs(written) || Token(instruction) is not { Kind: HandleKind.MemberReference } token) return false;
        MemberReference member = _assembly.Metadata.GetMemberReference((MemberReferenceHandle)token);
        if (_assembly.Metadata.GetString(member.Name) != "ToString" || member.Parent.Kind == HandleKind.TypeSpecification || _assembly.NameOf(member.Parent) != "System.Object" || !_assembly.IsOfCoreLib(member.Parent)) return false;
        Pop(state, instruction);
        Push(state, _unknown.Of(MostWritten(written)));
        return true;
    }

    /// <summary>Refuses a value whose text needs the code of somebody else, or can fail.</summary>
    /// <param name="type">Its type.</param>
    /// <param name="how">What else the method takes: a width, a format, or both.</param>
    /// <param name="given">The values for these.</param>
    /// <param name="instruction">Where it is written.</param>
    private void RequireWritten(CilType type, CilType[] how, ModelValue[] given, CilInstruction instruction)
    {
        type = SomeOf(type);
        if (!IsWrittenByDotnet(type)) throw Refuse($"the text of a value of the type {type.Text}", instruction);
        for (int i = 0; i < how.Length; i++)
        {
            if (how[i].Is(PrimitiveTypeCode.Int32))
            {
                RequireWidth(given[i], instruction);
            }
            else
            {
                RequireKnownFormat(type, given[i], instruction);
            }
        }
    }

    /// <summary>A text can be too long for .NET, and nobody means such a width.</summary>
    private void RequireWidth(ModelValue given, CilInstruction instruction)
    {
        if (!given.IsLiteral || (int)(uint)given.Literal is < -MostFormatAlignment or > MostFormatAlignment) throw Refuse("a text with a width that is not known or too large", instruction);
    }

    /// <summary>A format that .NET does not have for a type is an exception. A text or a <c>bool</c> does not look at it, but nobody means that.</summary>
    private void RequireKnownFormat(CilType type, ModelValue given, CilInstruction instruction)
    {
        if (given == _null || (given is { Operation: ModelOperation.Text, Name: { } format } && HasFormat(SomeOf(type), format))) return;
        throw Refuse("a text with a format that is not known", instruction);
    }

    /// <summary>Whether .NET has a format for a type, in every culture and for every value.</summary>
    internal static bool HasFormat(bool isNumber, bool isWhole, bool isEnum, string format)
        => format.Length == 0 || (isNumber && (FormatOfNumber().IsMatch(format) || (isWhole && FormatOfWholeNumber().IsMatch(format)))) || (isEnum && FormatOfEnum().IsMatch(format));

    private static bool HasFormat(CilType type, string format)
    {
        // The code of a number's own method has the number behind a name, and not as the type that an instruction knows.
        bool isNumber = IsNumber(type) || (Numbers.Contains(type.Text) && IsCoreNamed(type));
        return HasFormat(isNumber, type.Text is not ("double" or "float" or "System.Double" or "System.Single" or "System.Decimal"), !CodeTypes.Underlying(type).SameAs(type), format);
    }

    /// <summary>Of an <c>int?</c> the <c>int</c>. Without a value its text is empty.</summary>
    private static CilType SomeOf(CilType type) => type is { Kind: CilTypeKind.Generic, Element: { Text: "System.Nullable`1" } element, Arguments: [var some] } && IsCoreNamed(element) ? some : type;

    private static bool IsWrittenByDotnet(CilType type)
        => IsNumber(type) || type.Is(PrimitiveTypeCode.String) || type.Is(PrimitiveTypeCode.Boolean) || type.Is(PrimitiveTypeCode.Char) || !CodeTypes.Underlying(type).SameAs(type);

    /// <summary>Whether a call in the constructor of an exception only writes a text, as in <c>: Exception($"no row {row}")</c>.</summary>
    /// <param name="called">The method.</param>
    /// <param name="onVariable">Whether it is called on a variable of the constructor.</param>
    /// <param name="given">What it takes.</param>
    private static bool OnlyWritesText(CilMethod called, bool onVariable, CtorSlot[] given)
    {
        string? literal = given is [.., { Kind: CtorSlotKind.Literal } last] ? last.Text : null;
        if (!onVariable || called.IsStatic || called.Assembly.Name != "System.Private.CoreLib") return false;
        CilType[] types = [.. called.Signature.ParameterTypes];
        if (called.TypeName != Interpolation) return called.Name == "ToString" && types.Length == 0 && Numbers.Contains(called.TypeName);
        return called.Name switch
        {
            ".ctor" => types.Length == 2 && given.All(static g => g is { Kind: CtorSlotKind.Number, Number: >= 0 and <= MostHandlerInitialCount }),
            "AppendLiteral" => literal is not null,
            "AppendFormatted" => (called.TypeArguments is [var only] ? IsWrittenByDotnet(SomeOf(only)) : types[0].Is(PrimitiveTypeCode.String))
                && (types.Length == 1 || (types.Length == 2 && IsString(types[1]) && literal is not null && HasFormat(SomeOf(called.TypeArguments is [var one] ? one : types[0]), literal))),
            "ToStringAndClear" => true,
            _ => false,
        };
    }

    private static bool IsNumber(CilType type)
        => type.Text is "System.Decimal" or "System.Int128" or "System.UInt128" ? type.Kind == CilTypeKind.Named && type.Assembly is { } from && from.Resolve(type.Handle).Assembly.Name == "System.Private.CoreLib"
            : type.Kind == CilTypeKind.Primitive && type.Primitive is (>= PrimitiveTypeCode.SByte and <= PrimitiveTypeCode.UInt64) or PrimitiveTypeCode.Double or PrimitiveTypeCode.Single or PrimitiveTypeCode.IntPtr or PrimitiveTypeCode.UIntPtr;
}
