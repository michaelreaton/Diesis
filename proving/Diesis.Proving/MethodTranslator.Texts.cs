// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <remarks>
/// A <c>string</c> is a value: null, or its characters of 16 bits. Nothing can change one, so whether two variables have the same object could only be seen by a comparison of
/// references, and that is refused. The methods here have their meaning from this file and not from their code, since the runtime replaces them or reads the memory behind them.
/// <c>CompiledCodeTests</c> runs each of them beside its model. A method that goes by the rules of a language or of the machine it runs on is refused.
/// </remarks>
internal sealed partial class MethodTranslator
{
    /// <summary>For each method on a text the number of <see cref="StringComparison"/> that compares character by character.</summary>
    private const ulong Ordinal = (ulong)StringComparison.Ordinal;

    private static bool IsString(CilType type) => type.Is(PrimitiveTypeCode.String);

    private static bool IsCharacters(ModelValue value) => value.Type == ModelType.Characters;

    /// <summary>Drops the texts that a method is given and of which nothing depends. A model has no place for them.</summary>
    private void DropUnreadTexts(ModelValue?[] inputs, System.Collections.Generic.HashSet<ModelValue> used)
    {
        for (int i = 0; i < inputs.Length; i++)
            if (!_parameters[i].IsPlace && inputs[i] is { } input && IsCharacters(input) && !used.Contains(input)) inputs[i] = null;
    }

    /// <summary>One of two values of which one is a text: null is one too, and with a text of which nothing is known the choice is not known either.</summary>
    /// <returns>False when they are something else.</returns>
    private bool AsTexts(ref ModelValue a, ref ModelValue b)
    {
        if (IsAnyText(a) || IsAnyText(b) || IsBoxedValue(a) || IsBoxedValue(b))
        {
            if (!(IsAnyText(a) || IsBoxedValue(a) || IsCharacters(a) || a == _null) || !(IsAnyText(b) || IsBoxedValue(b) || IsCharacters(b) || b == _null)) return false;
            NoteUnknown(a);
            NoteUnknown(b);
            a = b = _opaque;
            return true;
        }
        if (!IsCharacters(a) && !IsCharacters(b)) return false;
        a = OrNull(a);
        b = OrNull(b);
        return IsCharacters(a) && IsCharacters(b);
    }

    private ModelValue OrNull(ModelValue value) => value == _null ? _values.Characters(null) : value;

    /// <summary>The same for any number of ways that meet.</summary>
    private void AsTexts(ModelValue[] ways)
    {
        if (!ways.Any(w => IsAnyText(w) || IsBoxedValue(w) || IsCharacters(w)) || !ways.All(w => IsAnyText(w) || IsBoxedValue(w) || IsCharacters(w) || w == _null)) return;
        bool isKnown = !ways.Any(w => IsAnyText(w) || IsBoxedValue(w));
        for (int i = 0; i < ways.Length; i++)
        {
            if (!isKnown) NoteUnknown(ways[i]);
            ways[i] = isKnown ? OrNull(ways[i]) : _opaque;
        }
    }

    /// <summary>A known text of any length that becomes one of which nothing is known.</summary>
    private void NoteUnknown(ModelValue text)
    {
        if (IsCharacters(text)) NoteUnknown(MostOf(text));
    }

    /// <summary>A text as a variable of the type <c>string</c> or <c>object</c> has it. Null when it is no text.</summary>
    private ModelValue? NarrowText(ModelValue value, CilType type)
    {
        if (IsString(type)) return value == _null ? _values.Characters(null) : IsCharacters(value) || IsAnyText(value) ? value : null;
        if (!IsCharacters(value) || !type.Is(PrimitiveTypeCode.Object)) return null;
        NoteUnknown(value);
        return _opaque;
    }

    /// <summary>A text whose characters are read or compared.</summary>
    private ModelValue PopText(CodeState state, CilInstruction instruction)
    {
        ModelValue text = OrNull(Pop(state, instruction));
        return IsCharacters(text) ? text : throw Refuse("a text that is not known", instruction);
    }

    /// <summary>The characters of a text on which a method is called. With null, .NET fails there.</summary>
    /// <returns>Null when there is a step to write and no place for it, or when it always fails.</returns>
    private ModelValue? UnitsOf(ModelValue text, ref StepPlace? place)
        => Fails(_values.IsNull(text), "System.NullReferenceException", ref place) ? _values.Units(text) : null;

    /// <summary>
    /// The characters of several spans in a row, as a new text. .NET adds the lengths up with <c>checked</c>, so a sum that an <c>int</c> cannot say is an exception. Where the parts are whole texts, which are never that long,
    /// this cannot happen, and the model does not ask.
    /// </summary>
    private bool JoinOfSpans(int count, CilInstruction instruction, CodeState state, ref StepPlace? place)
    {
        var parts = new ModelValue[count];
        for (int i = count - 1; i >= 0; i--) parts[i] = Read(state, SpanOf(Pop(state, instruction), state, instruction), instruction);
        if (place is null) return false;
        bool mayOverflow = parts.Sum(MostCharacters) > int.MaxValue;
        ModelValue all = parts[0], length = _values.Length(parts[0]);
        foreach (ModelValue part in parts.Skip(1))
        {
            all = _values.Append(all, part);
            length = _values.Binary(ModelOperation.Add, length, _values.Length(part));
            // Neither of the two is negative, and their sum is less than 2^32. So it is below zero exactly when it is too large.
            if (mayOverflow && !Fails(_values.Compare(ModelOperation.SignedLess, length, _values.Literal(32, 0)), "System.OverflowException", ref place)) return false;
            if (place is null) return true;
        }
        PushText(all, state, instruction);
        return true;
    }

    /// <summary>Puts a new text on the stack. Every one goes this way that may be longer than what it is made of.</summary>
    private void PushText(ModelValue units, CodeState state, CilInstruction instruction)
    {
        RequireRoomForText(units, instruction);
        Push(state, _values.TextOf(units));
    }

    /// <summary>The largest number of characters that an array of them can have: for those of a whole text the limit of .NET, which is the same in all its versions for 64 bits, and for any other what an <c>int</c> can say.</summary>
    private static long MostCharacters(ModelValue units) => units.Operation switch
    {
        ModelOperation.Units => units.Arguments[0] is { Operation: ModelOperation.Text, Name: { } known } ? known.Length : 0x3FFFFFDF,
        _ => int.MaxValue,
    };

    /// <summary>
    /// With a constant text, .NET writes a comparison out where it is called, and all of it runs before the operands that stand to its left, though these come first. So the other text has to be one that they cannot
    /// change, and if the comparison fails for null, it has to be there. The constant can also be handed over, when .NET puts the method in the place of a call.
    /// </summary>
    /// <param name="callee">The comparison.</param>
    /// <param name="constant">The text that may be a constant.</param>
    /// <param name="other">The one that it is compared with.</param>
    /// <param name="above">How many values lie above the other text on the stack.</param>
    /// <param name="failsForNull">Whether it is the text on which the method is called. That it is there has to be known without the operands to the left.</param>
    /// <param name="state">What is on the stack below the operands of the call.</param>
    /// <param name="instruction">The call.</param>
    private void RequireInOrder(CilMethod callee, ModelValue constant, ModelValue other, int above, bool failsForNull, CodeState state, CilInstruction instruction)
    {
        if (!MayBeConstant(constant)) return;
        // On a way that ends before, the text may be another one, and what reads it may fail there.
        if (failsForNull || !_blocks.IsLoadedAsItIs(instruction.Offset, above)) _comesFirst.Add(instruction.Offset);
        if (state.HasEffectBelow() && !(_blocks.IsLoadedAsItIs(instruction.Offset, above) && (!failsForNull || (state.BeforeOperands is { } before && Known(_values.IsNull(other), before) == _values.False))))
            throw Refuse(OutOfOrder(callee), instruction);
    }

    /// <summary>What is read from an object or an array, or made of characters, is no constant for .NET when it asks.</summary>
    private static bool MayBeConstant(ModelValue text) => text.Operation switch
    {
        ModelOperation.Text => text.Name is not null,
        ModelOperation.Part or ModelOperation.Element or ModelOperation.TextOf => false,
        _ => true,
    };

    /// <summary>The same for such a comparison that is called on null: .NET fails before it has done anything for the operands to the left. All other methods of <c>string</c> wait for these.</summary>
    private void RequireNoOrderWithNull(CilMethod callee, CilInstruction instruction, CodeState state)
    {
        if (callee.IsStatic || !ComparesWithAText(callee) || !MayBeConstant(OrNull(state.Stack[^callee.Signature.ParameterTypes.Length]))) return;
        _comesFirst.Add(instruction.Offset);
        if (state.HasEffectBelow(callee.Signature.ParameterTypes.Length + 1)) throw Refuse(OutOfOrder(callee), instruction);
    }

    /// <summary>Whether a method is one of the comparisons that .NET writes out where they are called when the other text is a constant. All but the <c>static</c> one fail for null.</summary>
    private static bool ComparesWithAText(CilMethod callee)
        => callee is { TypeName: "System.String", Name: "Equals" or "StartsWith" or "EndsWith", Assembly.Name: "System.Private.CoreLib" } && callee.Signature.ParameterTypes is [var first, ..] && IsString(first);

    private static string OutOfOrder(CilMethod callee) => $"string.{callee.Name} with a constant text after an operand that has an effect";

    /// <summary>The calls that some way comes to, and those that .NET may run before the operands to their left and that fail there for null.</summary>
    private readonly HashSet<int> _calls = [], _comesFirst = [];

    /// <summary>How many operands were on the stack before the instruction that is followed.</summary>
    private int _operands;

    /// <summary>For each instruction at which a way ends since it always fails there, how many operands were on the stack.</summary>
    private readonly Dictionary<int, int> _ended = [];

    /// <summary>
    /// A way that ends in the middle of a statement does not come to the calls behind it. Where .NET runs one of these first, or leaves the operand that fails out, the method ends in another way than the model.
    /// </summary>
    private void RequireOrderWhereItEnds()
    {
        foreach ((int offset, int operands) in _ended)
        {
            foreach ((CilInstruction call, int lowest, int depth) in _blocks.WhileOnStack(offset, operands, i => CilStack.Of(_assembly, i)))
            {
                // What the call takes for itself comes before it in any case.
                if (call.Operation is not (ILOpCode.Call or ILOpCode.Callvirt) || lowest > depth - CilStack.Of(_assembly, call).Takes) continue;
                if ((_comesFirst.Contains(call.Offset) || !_calls.Contains(call.Offset)) && NamedBy(call) is { } callee && ComparesWithAText(callee) && !IsOfTwoTextsAsTheyAre(callee, call)) throw Refuse(OutOfOrder(callee), call);
            }
            foreach (CilInstruction call in _blocks.Code)
                if (call.Operation == ILOpCode.Call && !_calls.Contains(call.Offset) && NamedBy(call) is { } callee && (IsReplacedForReals(callee) || IsLogarithm(callee)) && _blocks.LeadsTo(offset, call.Offset, without: -1))
                    throw Refuse(callee.Name is "Min" or "Max" ? LeavesOut : "a method that the runtime replaces", call);
        }

        // Such a comparison says nothing else when it runs first, and cannot fail.
        bool IsOfTwoTextsAsTheyAre(CilMethod callee, CilInstruction call)
            => callee.IsStatic && callee.Signature.ParameterTypes.Length is var given && _blocks.IsLoadedAsItIs(call.Offset, given - 1, _calls.Contains(call.Offset)) && _blocks.IsLoadedAsItIs(call.Offset, given - 2, _calls.Contains(call.Offset));

        // .NET leaves an operand of some of these out, with all that it does, when the other one is a constant that is not a number: of MathF.Min, Math.MinMagnitude, Vector128.Max and more. Its list of them is written nowhere.
        // Where a way comes to such a call, most of them have no model at all. One with a single operand, such as Math.Abs, has none that could be left out. For a type parameter the code names the method of an interface.
        static bool IsReplacedForReals(CilMethod callee)
            => (callee.IsIntrinsic || CodeTypes.IsInterface(callee.Assembly, callee.DeclaringType) || callee.Assembly.HasAttribute(callee.Assembly.Metadata.GetTypeDefinition(callee.DeclaringType).GetCustomAttributes(), "System.Runtime.CompilerServices.IntrinsicAttribute"))
                && callee.Signature.ParameterTypes.Length > (callee.IsStatic ? 1 : 0) && callee.Signature.ParameterTypes.Any(MayBeReal);

        // .NET fails for a negative number before it comes to what stands to the left. For a type parameter, that is known only when the program runs.
        static bool IsLogarithm(CilMethod callee) => IsSignedLogarithm(callee) || (callee.Name == "Log2" && CodeTypes.IsInterface(callee.Assembly, callee.DeclaringType));

        static bool MayBeReal(CilType type) => type.Kind switch
        {
            CilTypeKind.Primitive => type.Primitive is PrimitiveTypeCode.Double or PrimitiveTypeCode.Single,
            CilTypeKind.Generic => type.Element!.IsValueType && CodeTypes.ElementOfSpan(type) is null,
            CilTypeKind.Named => type.IsValueType && (type.Text != "System.RuntimeTypeHandle" || !IsCoreNamed(type)) && CodeTypes.Underlying(type).Kind != CilTypeKind.Primitive,
            _ => type.Kind == CilTypeKind.Other,
        };

        CilMethod? NamedBy(CilInstruction call)
        {
            try
            {
                return CilMethod.Resolve(_assembly, Token(call), _method.Context) is { Assembly.Name: "System.Private.CoreLib" } callee ? callee : null;
            }
            catch (NotModeledException)
            {
                return null;
            }
        }
    }

    /// <summary>A call of a method of <c>string</c>. Null when it is of something else, or of one that is read from its code.</summary>
    private bool? CallOfText(CilMethod callee, CilInstruction instruction, CodeState state, ref StepPlace? place)
    {
        if (callee.Assembly.Name != "System.Private.CoreLib") return null;
        CilType[] types = [.. callee.Signature.ParameterTypes];
        // Its only question is whether its first argument is null.
        if (callee is { TypeName: "System.ArgumentNullException", Name: "ThrowIfNull" } && types.Length == 2 && state.Stack.Count >= 2 && IsCharacters(state.Stack[^2]))
        {
            Pop(state, instruction);
            return Fails(_values.IsNull(Pop(state, instruction)), "System.ArgumentNullException", ref place);
        }
        if (callee.TypeName != "System.String") return null;
        // The compiler of C# writes `call` only where a text is there. What such a method does with null is another thing for each of them.
        if (instruction.Operation == ILOpCode.Call && !callee.IsStatic && state.Stack.Count > types.Length && OrNull(state.Stack[^(types.Length + 1)]) is var called && IsCharacters(called))
        {
            if (place is null) return false;
            if (Known(_values.IsNull(called), place) != _values.False) throw Refuse("a method of string that is called without asking for null", instruction);
        }
        if (!callee.IsStatic && SearchInText(callee, types, instruction, state, ref place) is { } searched) return searched;
        switch (callee.Name)
        {
            case "get_Length":
            {
                if (UnitsOf(PopText(state, instruction), ref place) is not { } units) return false;
                Push(state, _values.Length(units));
                return true;
            }
            case "get_Chars":
            {
                ModelValue index = PopNumber(state, instruction);
                if (UnitsOf(PopText(state, instruction), ref place) is not { } units) return false;
                if (!Fails(_values.Not(_values.InRange(index, units)), "System.IndexOutOfRangeException", ref place)) return false;
                Push(state, _values.Resize(_values.Element(units, index), 32, signed: false));
                return true;
            }
            case "op_Equality" or "op_Inequality":
            {
                ModelValue b = PopText(state, instruction), a = PopText(state, instruction);
                Push(state, _values.FromBool(callee.Name == "op_Equality" ? _values.Equal(a, b) : _values.Not(_values.Equal(a, b))));
                return true;
            }
            case "Equals" when types.Length == (callee.IsStatic ? 2 : 1) || (types.Length == (callee.IsStatic ? 3 : 2) && types[^1].Text == "System.StringComparison"):
            {
                bool ignoresCase = types[^1].Text == "System.StringComparison" && IgnoresCase(callee, Pop(state, instruction), instruction);
                ModelValue b = PopText(state, instruction), a = PopText(state, instruction);
                if (place is null) return false;
                int above = types.Length - (callee.IsStatic ? 2 : 1);
                RequireInOrder(callee, b, a, above + 1, !callee.IsStatic, state, instruction);
                RequireInOrder(callee, a, b, above, false, state, instruction);
                if (!callee.IsStatic && !Fails(_values.IsNull(a), "System.NullReferenceException", ref place)) return false;
                Push(state, _values.FromBool(ignoresCase ? SameTextIgnoringCase(a, b) : _values.Equal(a, b)));
                return true;
            }
            case "Compare" or "CompareOrdinal" when CompareOfTexts(callee, types, instruction, state) is { } compared:
                return compared;
            case "ToString" when types.Length == 0:
            {
                ModelValue text = PopText(state, instruction);
                if (!Fails(_values.IsNull(text), "System.NullReferenceException", ref place)) return false;
                Push(state, text);
                return true;
            }
            case "ToCharArray" when types.Length == 0:
            {
                if (UnitsOf(PopText(state, instruction), ref place) is not { } units) return false;
                Make(units, callee.Signature.ReturnType, instruction, state);
                return true;
            }
            // With one character, these compare it by its number.
            case "StartsWith" or "EndsWith" when types is [var only] && only.Is(PrimitiveTypeCode.Char):
            {
                ModelValue letter = _values.Resize(PopNumber(state, instruction), 16, signed: false);
                if (UnitsOf(PopText(state, instruction), ref place) is not { } units) return false;
                Push(state, _values.FromBool(HasAtItsEdge(units, letter, callee.Name == "EndsWith")));
                return true;
            }
            case "Substring":
            {
                ModelValue? given = types.Length == 2 ? PopNumber(state, instruction) : null;
                ModelValue start = PopNumber(state, instruction);
                if (UnitsOf(PopText(state, instruction), ref place) is not { } units) return false;
                const string Outside = "System.ArgumentOutOfRangeException";
                // A number below zero is a large one here, as in .NET.
                if (!Fails(_values.Compare(ModelOperation.UnsignedLess, _values.Length(units), start), Outside, ref place)) return false;
                ModelValue rest = _values.Binary(ModelOperation.Subtract, _values.Length(units), start);
                if (given is not null && !Fails(_values.Compare(ModelOperation.UnsignedLess, rest, given), Outside, ref place)) return false;
                ModelValue many = given ?? rest;
                Push(state, _values.TextOf(_values.Copy(units, start, _values.NewArray(ModelType.Bits16, many), _values.Literal(32, 0), many)));
                return true;
            }
            case "Remove" when types.Length is 1 or 2 && types.All(static t => t.Is(PrimitiveTypeCode.Int32)):
            {
                ModelValue? told = types.Length == 2 ? PopNumber(state, instruction) : null;
                ModelValue start = PopNumber(state, instruction);
                if (UnitsOf(PopText(state, instruction), ref place) is not { } units) return false;
                ModelValue length = _values.Length(units), rest = _values.Binary(ModelOperation.Subtract, length, start), many = told ?? rest, zero = _values.Literal(32, 0);
                ModelValue isOutside = told is null ? _values.Compare(ModelOperation.UnsignedLess, length, start)
                    : _values.Or(_values.Or(_values.Compare(ModelOperation.SignedLess, start, zero), _values.Compare(ModelOperation.SignedLess, told, zero)), _values.Compare(ModelOperation.SignedLess, rest, told));
                if (!Fails(isOutside, "System.ArgumentOutOfRangeException", ref place)) return false;
                ModelValue before = PartOf(_values, units, zero, start);
                Push(state, _values.TextOf(told is null ? before : _values.Append(before, PartOf(_values, units, _values.Binary(ModelOperation.Add, start, many), _values.Binary(ModelOperation.Subtract, rest, many)))));
                return true;
            }
            case "Insert" when types.Length == 2:
            {
                ModelValue other = PopText(state, instruction), start = PopNumber(state, instruction);
                if (UnitsOf(PopText(state, instruction), ref place) is not { } units) return false;
                if (!Fails(_values.IsNull(other), "System.ArgumentNullException", ref place)) return false;
                if (!Fails(_values.Compare(ModelOperation.UnsignedLess, _values.Length(units), start), "System.ArgumentOutOfRangeException", ref place)) return false;
                ModelValue before = PartOf(_values, units, _values.Literal(32, 0), start), after = PartOf(_values, units, start, _values.Binary(ModelOperation.Subtract, _values.Length(units), start));
                PushText(_values.Append(_values.Append(before, _values.Units(other)), after), state, instruction);
                return true;
            }
            case "PadLeft" or "PadRight" when types.Length is 1 or 2:
            {
                ModelValue letter = types.Length == 2 ? _values.Resize(PopNumber(state, instruction), 16, signed: false) : _values.Literal(16, ' '), wide = PopNumber(state, instruction);
                if (UnitsOf(PopText(state, instruction), ref place) is not { } units) return false;
                ModelValue zero = _values.Literal(32, 0);
                if (!Fails(_values.Compare(ModelOperation.SignedLess, wide, zero), "System.ArgumentOutOfRangeException", ref place)) return false;
                // It is as long as this number says, or as long as the text.
                RequireRoom(IsShort(wide), AnyText, instruction);
                ModelValue missing = _values.Binary(ModelOperation.Subtract, wide, _values.Length(units));
                missing = _values.Select(_values.Compare(ModelOperation.SignedLess, zero, missing), missing, zero);
                ModelValue room = _values.Fill(_values.NewArray(ModelType.Bits16, missing), letter);
                Push(state, _values.TextOf(callee.Name == "PadLeft" ? _values.Append(room, units) : _values.Append(units, room)));
                return true;
            }
            case "Concat" when callee.IsStatic && types.All(IsString) && state.Stack.TakeLast(types.Length).Any(IsAnyText):
            {
                long most = 0;
                foreach (CilType _ in types)
                {
                    ModelValue part = OrNull(Pop(state, instruction));
                    if (!IsAnyText(part) && !IsCharacters(part)) throw Refuse("a text that is not known", instruction);
                    most += MostOfPart(part);
                }
                RequireRoomForUnknown(most, instruction);
                Push(state, _opaque);
                return true;
            }
            case "Concat" when callee.IsStatic && types.Length == 1 && state.Stack[^1].Place is { } parts && _arraysOfParts.Contains(parts.Variable):
            {
                Push(state, Joined(Read(state, Pop(state, instruction), instruction), parts.Variable, instruction));
                return true;
            }
            case "Concat" when callee.IsStatic && types.All(IsString):
            {
                // A null among them adds nothing, and the result is never null.
                ModelValue all = _values.EmptyArray(ModelType.Bits16);
                foreach (ModelValue part in types.Select(_ => PopText(state, instruction)).Reverse().ToArray()) all = _values.Append(all, _values.Units(part));
                PushText(all, state, instruction);
                return true;
            }
            case "Concat" when callee.IsStatic && types.Length is >= 2 and <= 5 && types.All(IsCharReadOnlySpan):
                return JoinOfSpans(types.Length, instruction, state, ref place);
            case "op_Implicit" when callee.IsStatic && types is [var only] && IsString(only) && CodeTypes.ElementOfSpan(callee.Signature.ReturnType) is { } elem && elem.Is(PrimitiveTypeCode.Char):
            {
                MakeImmutableSpan(_values.Units(PopText(state, instruction)), callee.Signature.ReturnType, instruction, state);
                return true;
            }
            case "CopyTo" when !callee.IsStatic && types is [var dstType] && CodeTypes.ElementOfSpan(dstType) is { } dstElem && dstElem.Is(PrimitiveTypeCode.Char):
            {
                ModelValue destination = SpanOf(Pop(state, instruction), state, instruction);
                if (UnitsOf(PopText(state, instruction), ref place) is not { } units) return false;
                if (place is null) return true;
                ModelValue dstContent = Read(state, destination, instruction);
                ModelValue srcLen = _values.Length(units);
                if (!Fails(_values.Compare(ModelOperation.UnsignedLess, _values.Length(dstContent), srcLen), "System.ArgumentException", ref place)) return false;
                if (place is not null) Write(state, destination, _values.Copy(units, _values.Literal(32, 0), dstContent, _values.Literal(32, 0), srcLen), instruction);
                return true;
            }
            case "TryCopyTo" when !callee.IsStatic && types is [var dstType] && CodeTypes.ElementOfSpan(dstType) is { } dstElem && dstElem.Is(PrimitiveTypeCode.Char):
            {
                ModelValue destination = SpanOf(Pop(state, instruction), state, instruction);
                if (UnitsOf(PopText(state, instruction), ref place) is not { } units) return false;
                if (place is null) return true;
                ModelValue dstContent = Read(state, destination, instruction);
                ModelValue srcLen = _values.Length(units);
                ModelValue fits = _values.Not(_values.Compare(ModelOperation.UnsignedLess, _values.Length(dstContent), srcLen));
                ModelValue copied = _values.Copy(units, _values.Literal(32, 0), dstContent, _values.Literal(32, 0), srcLen);
                Write(state, destination, _values.Select(fits, copied, dstContent), instruction);
                Push(state, _values.FromBool(fits));
                return true;
            }
            default:
                if (CallOfStringOp(callee, types, instruction, state, ref place) is { } op) return op;
                // What has an object reads the memory behind it. What has none may ask nothing but what is above.
                return callee.IsStatic ? null : throw Refuse($"the method {callee.Display}", instruction);
        }
    }

    private void RequireOrdinal(CilMethod callee, ModelValue comparison, CilInstruction instruction)
    {
        if (!comparison.IsLiteral || comparison.Literal != Ordinal) throw Refuse($"the method {callee.Display} with another comparison than StringComparison.Ordinal", instruction);
    }

    /// <summary>A new text from an array or span of characters, or from one that is repeated. Null when it is made in another way.</summary>
    private bool? NewText(CilMethod constructor, CilInstruction instruction, CodeState state, ref StepPlace? place)
    {
        if (constructor.TypeName != "System.String" || constructor.Assembly.Name != "System.Private.CoreLib") return null;
        if (constructor.Signature.ParameterTypes is [var letter, var times] && letter.Is(PrimitiveTypeCode.Char) && times.Is(PrimitiveTypeCode.Int32))
        {
            ModelValue many = PopNumber(state, instruction), one = _values.Resize(PopNumber(state, instruction), 16, signed: false);
            if (!Fails(_values.Compare(ModelOperation.SignedLess, many, _values.Literal(32, 0)), "System.ArgumentOutOfRangeException", ref place)) return false;
            RequireRoom(IsShort(many), AnyText, instruction);
            Push(state, _values.TextOf(_values.Fill(_values.NewArray(ModelType.Bits16, many), one)));
            return true;
        }
        if (constructor.Signature.ParameterTypes is [var spanType] && CodeTypes.ElementOfSpan(spanType) is { } spanElem && spanElem.Is(PrimitiveTypeCode.Char))
        {
            ModelValue span = SpanOf(Pop(state, instruction), state, instruction);
            PushText(Read(state, span, instruction), state, instruction);
            return true;
        }
        if (constructor.Signature.ParameterTypes is not [{ Kind: CilTypeKind.Array } only] || !only.Element!.Is(PrimitiveTypeCode.Char)) throw Refuse($"the method {constructor.Display}", instruction);
        ModelValue array = Pop(state, instruction);
        // Without an array it is the empty text.
        if (array == _null) Push(state, _values.Characters(""));
        else PushText(Read(state, array, instruction), state, instruction);
        return true;
    }
}
