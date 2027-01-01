// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Globalization;
using System.Linq;
using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <summary>What <c>$"..."</c> is compiled to: a struct that writes one part after the other into an array.</summary>
/// <remarks>
/// Nobody says what the text is, since numbers are written in the culture of the thread. So nobody knows either how much is in the array, or whether the struct has taken a larger one. A part that writes itself is given the rest of the array
/// and can see that.
/// </remarks>
internal sealed partial class MemoryTranslator
{
    private const string ProviderField = "_provider", FormatterField = "_hasCustomFormatter";

    private static Meaning? MeaningOfHandler(CilMethod called, int count, CilType? first) => called.Name switch
    {
        ".ctor" when count == 2 => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) => t.WritePart(c, t.Zeros(t.HandlerOf(c)), s, ref at),
        "AppendLiteral" => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) => t.WritePart(c, t.Read(s, c.Given[0], t.HandlerOf(c), ref at), s, ref at),
        // To write an object can run a method of the program. To write a number does not, but the provider can.
        "AppendFormatted" when called.TypeArguments.Count == 0 && first!.Is(PrimitiveTypeCode.String) => PartByProvider,
        "AppendFormatted" when called.TypeArguments is [var only] && (only.Is(PrimitiveTypeCode.String) || IsNumber(only)) => PartByProvider,
        "ToStringAndClear" or "ToString" when count == 0 => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) =>
        {
            t.WritePart(c, t.Read(s, c.Given[0], t.HandlerOf(c), ref at), s, ref at);
            if (at is not null) t.PushText(s);
        },
        _ => null,
    };

    private MemoryLayout HandlerOf(MemoryCall call) => LayoutOf(MemoryCode.TypeOf(call.Method), call.Instruction);

    /// <summary>Writes a text or a number. .NET asks the provider how, and that can be an object of the program.</summary>
    private static void PartByProvider(MemoryTranslator t, MemoryCall call, MemoryState state, ref StepPlace? at)
    {
        MemoryLayout handler = t.HandlerOf(call);
        ModelValue?[] now = t.Read(state, call.Given[0], handler, ref at);
        if (at is null) return;
        ModelValue? provider = now[FieldOf(handler, ProviderField).First], hasFormatter = now[FieldOf(handler, FormatterField).First];
        bool isOfDotnet = (provider is { IsLiteral: true, Literal: var none } && none == 0) || (provider is not null && t.ExactOf(provider, state) is { Text: "System.Globalization.CultureInfo" or "System.Globalization.NumberFormatInfo" });
        bool hasNoFormatter = hasFormatter is { IsLiteral: true, Literal: var no } && no == 0;
        CilType given = call.Method.Signature.ParameterTypes[0];
        // A text is only handed to a formatter. Not every format is one.
        if ((isOfDotnet || (hasNoFormatter && given.Is(PrimitiveTypeCode.String))) && call.Given.Skip(2).All(IsSmallOrFormat)) t.WritePart(call, now, state, ref at);
        else t.CallAsItIs(call, state, ref at);

        // How wide the part is to be, or the format.
        bool IsSmallOrFormat(MemorySlot one)
        {
            if (one.Kind == StackKind.Int32) return one.Single is { IsLiteral: true } width && Math.Abs((long)(int)(uint)width.Literal) <= MostWidth;
            if (one.Kind != StackKind.Object) return false;
            if (one.Single is { IsLiteral: true, Literal: var none } && none == 0) return true;
            return TextIn(one.Single) is [var letter, .. { Length: <= 2 } digits] && digits.All(char.IsAsciiDigit) && IsPrimitive(given)
                && (IsWholeNumber(given) && !given.Is(PrimitiveTypeCode.Char) ? "CDEFGNPXcdefgnpx" : given.Is(PrimitiveTypeCode.Double) || given.Is(PrimitiveTypeCode.Single) ? "CEFGNPRcefgnpr" : "").Contains(letter, StringComparison.Ordinal);
        }
    }

    /// <summary>With more, the array can be too small for any computer.</summary>
    private const int MostWidth = 1000;

    /// <summary>The text that a number stands for, when it is one that is written in the code.</summary>
    private static string? TextIn(ModelValue number)
        => number is { Operation: ModelOperation.Calculate, Arguments: [_, { Name: { } text }] } && RealFunction.All[(int)number.Literal].Name == "Dotnet.literal" ? text : null;

    private static MemoryField FieldOf(MemoryLayout handler, string name) => handler.Fields.Values.First(f => f.Name == name);

    /// <summary>Notes that something was written. Of the struct, only the provider and what is known about it stay.</summary>
    /// <param name="call">The call that writes.</param>
    /// <param name="now">What the struct has before it.</param>
    /// <param name="state">What there is before it.</param>
    /// <param name="at">Where steps are written.</param>
    private void WritePart(MemoryCall call, ModelValue?[] now, MemoryState state, ref StepPlace? at)
    {
        if (at is null) return;
        MemoryLayout handler = HandlerOf(call);
        MemorySlot place = call.Given[0];
        _asking = null;
        Tell(NameIn(call.Method, call.Instruction), state);
        // What else is in the struct are answers from this memory.
        if (place.Variable is { } variable) Tell(Number((ulong)variable.Variable), state);
        else foreach (ModelValue? leaf in place.Leaves) Tell(leaf!, state);
        if (now[FieldOf(handler, ProviderField).First] is { IsLiteral: false } provider) Tell(provider, state);
        foreach (MemorySlot part in call.Given.Skip(1)) Tell(part, call.Instruction, state);

        ModelValue?[] after = [.. now];
        foreach (MemoryField field in handler.Fields.Values)
        {
            if (field.Name is ProviderField or FormatterField) continue;
            for (int i = field.First; i < field.First + field.Layout.Leaves.Length; i++)
                after[i] = _values.Resize(Of("answer64", state.Memory, _values.Text(ModelType.Text, $"{field.Name} of a text that is not finished, part {(i - field.First + 1).ToString(CultureInfo.InvariantCulture)}")), handler.Leaves[i].Type.Width, signed: false);
        }
        state.Memory = Of("ask", state.Memory);
        if (!Write(state, place, handler, after, null, call.Instruction, ref at)) at = null;
    }
}
