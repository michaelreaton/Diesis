// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Globalization;
using System.Linq;
using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <summary>What is asked outside of all code that can be read. <see cref="Surroundings"/> says what that is.</summary>
internal sealed partial class MemoryTranslator
{
    private static Meaning? MeaningOfSurroundings(CilMethod called) => Surroundings.Of(called)?.Effect switch
    {
        Surroundings.Effect.Nothing when !called.Signature.ParameterTypes.Any(IsAddress) => Nothing,
        Surroundings.Effect.Nothing when called.Signature.ReturnType.Is(PrimitiveTypeCode.Void) => AskForNumber,
        Surroundings.Effect.Ends => Stop,
        Surroundings.Effect.Number when called.Signature.ReturnType is { IsPlace: false } => AskForNumber,
        Surroundings.Effect.HandsOver => HandOver,
        Surroundings.Effect.Text when called.ReturnsText => SomeText,
        // One with the same name writes the text into something else.
        Surroundings.Effect.Text => AskSurroundings,
        Surroundings.Effect.TextOrNull => TextOrNull,
        Surroundings.Effect.Characters => AskForCharacters,
        Surroundings.Effect.Anything => AskSurroundings,
        _ => null,
    };

    /// <summary>Another thread gets what the call is given. From here on it belongs to others as well, and the condition says that they begin with it when the method has ended.</summary>
    private static void HandOver(MemoryTranslator t, MemoryCall call, MemoryState state, ref StepPlace? at)
    {
        t._conditions.Add(ConditionKind.OneThread);
        t.TellCall(state);
    }

    /// <summary>The thread sleeps. Nothing happens meanwhile that this method could see, as the condition says, and without an end to the sleep nothing comes after it.</summary>
    private static void Sleep(MemoryTranslator t, MemoryCall call, MemoryState state, ref StepPlace? at)
    {
        t._conditions.Add(ConditionKind.OneThread);
        // Timeout.Infinite
        t.Require(t._values.Not(t._values.Equal(call.Given[0].Single, t._values.Literal(32, uint.MaxValue))), ref at, static (_, _, place) => place.Step = new StopStep(), state);
    }

    /// <summary>The program is ended here, or the thread waits for ever.</summary>
    private static void Stop(MemoryTranslator t, MemoryCall call, MemoryState state, ref StepPlace? at)
    {
        at!.Step = new StopStep();
        at = null;
    }

    /// <summary>A function that gives a number of which nobody knows anything, and writes only what stands beside it in the list.</summary>
    private static void AskForNumber(MemoryTranslator t, MemoryCall call, MemoryState state, ref StepPlace? at)
    {
        Surroundings.Entry entry = Surroundings.Of(call.Method)!;
        if (t.WrittenBy(call, entry, state, ref at) is not { } written) return;
        // Also one without parameters says here which it is. An address is its three numbers, and a function of the system has the name that it has there.
        t._asking = null;
        t.Tell(call.Method.Foreign is { } foreign ? t.Name(foreign.Function) : t.NameIn(call.Method, call.Instruction), state);
        foreach (MemorySlot given in call.Given) t.Tell(given with { Moved = null }, call.Instruction, state);
        foreach ((MemorySlot to, ModelValue bytes, int cells) in written)
        {
            ModelValue after = cells > 0 ? t.Of("forgetSome", state.Memory, to.Leaves[0]!, to.Leaves[1]!, t.Number((ulong)cells)) : t.Of("forget", state.Memory, to.Leaves[0]!, to.Leaves[1]!, to.Leaves[2]!, bytes);
            state.Memory = t._values.Select(t.IsNullPlace(to), state.Memory, after);
        }
        CilType returns = call.Method.Signature.ReturnType;
        if (returns.Is(PrimitiveTypeCode.Void)) return;
        if (IsPointer(returns))
        {
            t.PushWritten(call, entry, written is [var only] ? only : throw t.Refuse($"the method {call.Method.Display}", call.Instruction), state);
            return;
        }
        MemoryLayout layout = t.LayoutOf(returns, call.Instruction);
        if (layout.Leaves is not [{ Width: <= 64 } leaf]) throw t.Refuse($"the method {call.Method.Display}", call.Instruction);
        ModelValue answer = t._values.Resize(t.Answer(entry.Asks, state), leaf.Width, signed: false);
        Push(state, t.OnStack(layout, [leaf.Kind switch
        {
            LeafKind.Number => answer,
            LeafKind.Real => t.RealOfBits(leaf.Type, answer),
            _ => throw t.Refuse($"the method {call.Method.Display}", call.Instruction),
        }], call.Instruction));
    }

    /// <summary>Where a function of the list writes, and how many bytes at most. What stands beside it says so for each address. A struct with an address in it has cells in place of bytes.</summary>
    /// <returns>Null when the way ends here.</returns>
    private List<(MemorySlot To, ModelValue Bytes, int Cells)>? WrittenBy(MemoryCall call, Surroundings.Entry entry, MemoryState state, ref StepPlace? at)
    {
        var written = new List<(MemorySlot, ModelValue, int)>();
        string[] uses = entry.Pointers.Split(' ', StringSplitOptions.RemoveEmptyEntries);
        // `this` stands before the parameters, and it is an object.
        int next = 0, own = call.Method.IsStatic ? 0 : 1;
        for (int i = own; i < call.Given.Length; i++)
        {
            CilType type = call.Method.Signature.ParameterTypes[i - own];
            if (!IsAddress(type)) continue;
            if (call.Given[i].Variable is { } variable) throw new NeedsPlace(variable.Variable);
            string use = next < uses.Length ? uses[next++] : throw Refuse($"the method {call.Method.Display}", call.Instruction);
            if (use == "reads") continue;
            if (use == "calls")
            {
                _conditions.Add(ConditionKind.OneThread);
                continue;
            }
            if (Sure(PlaceIn(call, i), state, ref at) is not { } there) return null;
            if (use == "one" && !type.Element!.Is(PrimitiveTypeCode.Void) && LayoutOf(type.Element, call.Instruction) is { IsBytes: false, IsUnknown: false, IsRaw: false } whole && !whole.Cells.Contains(MemoryLayout.ObjectCell))
            {
                if (!Require(_values.Not(IsNullPlace(there)), ref at, Lost, state) || !Ask(state, there, whole, ref at)) return null;
                written.Add((there, Number((ulong)whole.Size), whole.Cells.Length));
                continue;
            }
            ModelValue elements = use switch
            {
                "one" => Number(1),
                "two" => Number(2),
                _ => _values.Resize(call.Given[own + int.Parse(use.AsSpan("into:".Length), CultureInfo.InvariantCulture)].Single, 64, signed: false),
            };
            ModelValue bytes = Times(elements, SizeOf(type.Element!, call.Instruction));
            if (!Require(_values.Or(_values.Or(IsNullPlace(there), _values.Equal(bytes, Number(0))), HasElements(state, there, bytes, OneByte, call.Instruction)), ref at, Lost, state)) return null;
            written.Add((there, bytes, 0));
        }
        return written;
    }

    /// <summary>The address of a text that a function has written, or null. Its end is the first zero, and there is one.</summary>
    private void PushWritten(MemoryCall call, Surroundings.Entry entry, (MemorySlot To, ModelValue Bytes, int Cells) written, MemoryState state)
    {
        ModelValue hasFailed = _values.Or(IsNullPlace(written.To), _values.Or(_values.Equal(written.Bytes, Number(0)), Says("whether nothing is there: " + entry.Asks, state)));
        ModelValue end = _values.Binary(ModelOperation.UnsignedRemainder, Answer("how long the text is", state), written.Bytes);
        (ModelValue on, ModelValue cell, ModelValue offset) = (written.To.Leaves[0]!, written.To.Leaves[1]!, written.To.Leaves[2]!);
        state.Memory = _values.Select(hasFailed, state.Memory, Of("write8", state.Memory, on, cell, Plus(offset, end), _values.Literal(8, 0)));
        Push(state, PlaceAt(_values.Select(hasFailed, Number(0), on), _values.Select(hasFailed, Number(0), cell), _values.Select(hasFailed, Number(0), offset), null));
    }

    /// <summary>
    /// The system has a text at an address of its own. .NET makes characters of it in the span that it is given, and gives back the part that has them. It has room there for every name that the system allows.
    /// </summary>
    private static void AskForCharacters(MemoryTranslator t, MemoryCall call, MemoryState state, ref StepPlace? at)
    {
        MemoryLayout given = t.LayoutOf(call.Method.Signature.ParameterTypes[^1], call.Instruction), returns = t.LayoutOf(call.Method.Signature.ReturnType, call.Instruction);
        (MemoryField first, MemoryField length) = PartsOf(given);
        ModelValue?[] all = call.Given[^1].Leaves;
        MemorySlot there = PlaceAt(all[first.First]!, all[first.First + 1]!, all[first.First + 2]!, null);
        ModelValue count = t._values.Resize(all[length.First]!, 64, signed: false), bytes = t.Times(count, 2);
        if (!t.Require(t.HasElements(state, there, bytes, t.OneByte, call.Instruction), ref at, Lost, state)) return;
        t.TellCall(state);
        state.Memory = t.Of("forget", state.Memory, there.Leaves[0]!, there.Leaves[1]!, there.Leaves[2]!, bytes);
        ModelValue taken = t._values.Binary(ModelOperation.UnsignedRemainder, t.Answer("how long the text is", state), t.Plus(count, t.Number(1)));
        var leaves = new ModelValue?[returns.Leaves.Length];
        (first, length) = PartsOf(returns);
        there.Leaves.CopyTo(leaves, first.First);
        leaves[length.First] = t._values.Resize(taken, 32, signed: false);
        Push(state, new MemorySlot(StackKind.Struct, leaves) { Layout = returns });

        static (MemoryField First, MemoryField Length) PartsOf(MemoryLayout span) => (span.Fields.Values.Single(static f => f.Layout.IsPlace), span.Fields.Values.Single(static f => !f.Layout.IsPlace));
    }

    private static bool IsAddress(CilType type) => type.Text == CilTypeReader.FunctionPointer || IsPointer(type);

    /// <summary>A call of .NET of which a model says only what it asks.</summary>
    private static void AskSurroundings(MemoryTranslator t, MemoryCall call, MemoryState state, ref StepPlace? at)
        => t.CallUnknown(ProgramBorder.NameOf(call.Method, call.Instruction.Operation == ILOpCode.Newobj, isOfAnyClass: false), call.Method, call.Given, call.Instruction, state, ref at);

    // ---- exceptions -----------------------------------------------------------------------

    private static Meaning? MeaningOfException(CilMethod called) => called.Name switch
    {
        // Such a one, as for a program without memory, is there from the beginning, and .NET writes nothing into it.
        "IsImmutableAgileException" => static (MemoryTranslator t, MemoryCall _, MemoryState s, ref StepPlace? _) => t.PushBool(s, t.Says("whether an exception is one that .NET has from the beginning", s)),
        _ => null,
    };

    /// <summary>The runtime writes into a variable what it has noted of the calls through which an exception came. Only the runtime can read that.</summary>
    private static void GiveTrace(MemoryTranslator t, MemoryCall call, MemoryState state, ref StepPlace? at)
        => t.Write(state, t.Behind(call, 1), t._layouts.Of(t._method.Assembly.Types.GetPrimitiveType(PrimitiveTypeCode.Object)), [t.Answer("where the runtime has the trace of an exception", state)], ValueSource.Own, call.Instruction, ref at);

    /// <summary>The variable behind an <c>ObjectHandleOnStack</c> or a <c>StringHandleOnStack</c>, in which the runtime finds an object or writes one.</summary>
    private MemorySlot Behind(MemoryCall call, int number)
        => call.Given[number] is { Leaves: [{ } on, { } cell, { } offset] } ? PlaceAt(on, cell, offset, null) : throw Refuse($"the method {call.Method.Display}", call.Instruction);

    private ModelValue? ObjectBehind(MemoryCall call, int number, MemoryState state, ref StepPlace? at)
    {
        ModelValue?[] there = Read(state, Behind(call, number), _layouts.Of(_method.Assembly.Types.GetPrimitiveType(PrimitiveTypeCode.Object)), ref at);
        return at is null ? null : there[0];
    }

    // ---- texts and bytes of the system ----------------------------------------------------

    /// <summary>A text, or null.</summary>
    private static void TextOrNull(MemoryTranslator t, MemoryCall call, MemoryState state, ref StepPlace? at)
    {
        ModelValue isNull = t.Says("whether there is no " + Surroundings.Of(call.Method)!.Asks, state), text = t.Of("givenText", state.Memory);
        state.Memory = t.Of("giveText", state.Memory);
        Push(state, t.OnObject(t._method.Assembly.Types.GetPrimitiveType(PrimitiveTypeCode.String), t._values.Select(isNull, t.Number(0), text)));
    }

    /// <summary>A setting of whoever has started the program. The runtime writes it into a variable, when there is one.</summary>
    private static void GiveSetting(MemoryTranslator t, MemoryCall call, MemoryState state, ref StepPlace? at)
    {
        CilType type = t._method.Assembly.Types.GetPrimitiveType(PrimitiveTypeCode.String);
        MemorySlot place = t.Behind(call, 1);
        ModelValue?[] before = t.Read(state, place, t._layouts.Of(type), ref at);
        if (at is null) return;
        ModelValue isThere = t.Says("whether a setting was made when the program began", state), text = t.Of("givenText", state.Memory);
        state.Memory = t.Of("giveText", state.Memory);
        if (t.Write(state, place, t._layouts.Of(type), [t._values.Select(isThere, text, before[0]!)], ValueSource.Own, call.Instruction, ref at)) t.PushBool(state, isThere);
    }
}
