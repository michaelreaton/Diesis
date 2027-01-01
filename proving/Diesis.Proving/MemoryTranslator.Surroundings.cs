// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <summary>What is asked outside of all code that can be read. <see cref="Surroundings"/> says what that is.</summary>
internal sealed partial class MemoryTranslator
{
    private static Meaning? MeaningOfSurroundings(CilMethod called) => Surroundings.Of(called)?.Effect switch
    {
        Surroundings.Effect.Nothing => Nothing,
        Surroundings.Effect.Ends => Stop,
        Surroundings.Effect.Number when called.Signature.ReturnType is { IsPlace: false } => AskForNumber,
        Surroundings.Effect.HandsOver => HandOver,
        Surroundings.Effect.Text when called.ReturnsText => SomeText,
        // One with the same name writes the text into something else.
        Surroundings.Effect.Text => AskSurroundings,
        Surroundings.Effect.TextOrNull => TextOrNull,
        Surroundings.Effect.Bytes => FillUnknown,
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

    /// <summary>A function that gives a number of which nobody knows anything, and does nothing else.</summary>
    private static void AskForNumber(MemoryTranslator t, MemoryCall call, MemoryState state, ref StepPlace? at)
    {
        MemoryLayout layout = t.LayoutOf(call.Method.Signature.ReturnType, call.Instruction);
        if (layout.Leaves is not [{ Kind: LeafKind.Number, Width: <= 64 } leaf]) throw t.Refuse($"the method {call.Method.Display}", call.Instruction);
        // Also one without parameters says here which it is.
        t.TellCall(state);
        ModelValue answer = t.Answer(Surroundings.Of(call.Method)!.Asks, state);
        Push(state, t.OnStack(layout, [t._values.Resize(answer, leaf.Width, signed: false)], call.Instruction));
    }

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

    /// <summary>A function that writes bytes of which nobody knows anything: as many as it is asked for, to an address.</summary>
    private static void FillUnknown(MemoryTranslator t, MemoryCall call, MemoryState state, ref StepPlace? at)
    {
        if (call.Given is not [{ Kind: StackKind.Place } to, { Kind: StackKind.Int32 } length]) throw t.Refuse($"the method {call.Method.Display}", call.Instruction);
        if (t.Sure(to, state, ref at) is not { } there) return;
        if (there.Variable is { } variable) throw new NeedsPlace(variable.Variable);
        ModelValue count = t._values.Resize(length.Single, 64, signed: false);
        if (!t.Require(t._values.And(t.IsNotZero(there, call.Instruction), t._values.Or(t._values.Equal(count, t.Number(0)), t.HasElements(state, there, count, t.OneByte, call.Instruction))), ref at, Lost, state)) return;
        t.TellCall(state);
        state.Memory = t.Of("forget", state.Memory, there.Leaves[0]!, there.Leaves[1]!, there.Leaves[2]!, count);
        if (!call.Method.Signature.ReturnType.Is(PrimitiveTypeCode.Void)) Push(state, StackKind.Int32, t._values.Resize(t.Answer("whether the system has that many bytes", state), 32, signed: false));
    }
}
