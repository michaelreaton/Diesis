// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <summary>What the system and the runtime answer, and what they do with memory: handles, addresses and functions of the C library.</summary>
internal sealed partial class MemoryTranslator
{
    private const string RoomOnStack = "whether there is room on the stack";

    // ---- addresses and handles ------------------------------------------------------------

    /// <summary><c>Marshal.UnsafeAddrOfPinnedArrayElement</c>. The number says nothing of the array, so it does not matter here whether the array can move.</summary>
    private static void AddressOfElement(MemoryTranslator t, MemoryCall call, MemoryState state, ref StepPlace? at)
    {
        ModelValue array = call.Given[0].Kind == StackKind.Object ? call.Given[0].Single : throw t.Refuse("a value that is no object where one has to be", call.Instruction);
        if (!t.Fails(t._values.Equal(array, t.Number(0)), "System.ArgumentNullException", state, ref at)) return;
        ModelValue begin = t.AddressOf(PlaceAt(array, t.Number(0), t.Number(0), null), state, ref at)!;
        Push(state, StackKind.Native, t.Plus(begin, t.Times(t._values.Resize(call.Given[1].Single, 64, signed: false), t.SizeOf(call.TypeArgument, call.Instruction))));
    }

    // ---- functions of the C library -------------------------------------------------------

    private static Meaning? MeaningOfForeign(CilMethod called, string library, string name) => (library, name, called.Signature.ParameterTypes.Length) switch
    {
        ("QCall", "ThreadNative_GetThreadState", 1) => static (MemoryTranslator t, MemoryCall _, MemoryState s, ref StepPlace? _) => Push(s, StackKind.Int32, t._values.Resize(t.Answer("what a thread does now", s), 32, signed: false)),
        ("QCall", "ExceptionNative_GetFrozenStackTrace", 2) => GiveTrace,
        // What a debugger does then is not said anywhere.
        ("QCall", "DebugDebugger_CustomNotification" or "DebugDebugger_Break", _) => SaysNothing,
        // What a thread is called and how it is treated stands in no object. The code asks for it each time.
        ("QCall", "ThreadNative_SetIsBackground" or "ThreadNative_InformThreadNameChange", _) => Nothing,
        // The new thread runs beside this one, and the condition says that it changes nothing that this one sees.
        ("QCall", "ThreadNative_Start", _) => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) =>
        {
            t._conditions.Add(ConditionKind.OneThread);
            if (!t.Fails(t.Says("whether a thread was started before", s), "System.Threading.ThreadStateException", s, ref at) || !t.Fails(t.Says("whether the system has no room for a new thread", s), "System.OutOfMemoryException", s, ref at)) return;
            if (c.Method.Signature.ReturnType.Is(PrimitiveTypeCode.Void)) return;
            // Since .NET 11 it says so, and the one that calls it throws this.
            if (t.Fails(t.Says("whether a new thread has failed before it began", s), "System.Threading.ThreadStartException", s, ref at)) Push(s, StackKind.Int32, t._values.Literal(32, 1));
        },
        ("QCall", "ThreadNative_Sleep", 1) => Sleep,
        // Nobody gets here while no other thread has a lock. It enters all the same.
        ("QCall", "Monitor_TryEnter_Slowpath", 2) => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) =>
        {
            if (t.ObjectBehind(c, 0, s, ref at) is not { } on) return;
            t.TakeFreeLock(on, s);
            Push(s, StackKind.Int32, t._values.Literal(32, 1));
        },
        ("QCall", "ThreadNative_Join", 2) => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? _) => Push(s, StackKind.Int32, t._values.FromBool(t.EndsInTime(c.Given[1].Single, s))),
        ("QCall", "GCInterface_WaitForPendingFinalizers", 0) => static (MemoryTranslator t, MemoryCall _, MemoryState _, ref StepPlace? _) => t._conditions.Add(ConditionKind.OneThread),
        ("QCall", "DebugDebugger_IsManagedDebuggerAttached", 0) => static (MemoryTranslator t, MemoryCall _, MemoryState s, ref StepPlace? _) => Push(s, StackKind.Int32, t._values.FromBool(t.Says("whether there is a debugger", s))),
        // It changes no object that anybody can still ask for. What becomes of the others is asked where somebody can see it.
        ("QCall", "GCInterface_Collect", _) => Nothing,
        ("QCall", "GCInterface_GetTotalMemory", 0) => static (MemoryTranslator t, MemoryCall _, MemoryState s, ref StepPlace? _) => Push(s, StackKind.Int64, t.Answer("how many bytes the collector has", s)),
        ("libSystem.Native", "SystemNative_GetSystemTimeAsTicks", 0) => static (MemoryTranslator t, MemoryCall _, MemoryState s, ref StepPlace? _) => Push(s, StackKind.Int64, t.Answer("the time in ticks", s)),
        ("libSystem.Native", "SystemNative_GetTimestamp", 0) => static (MemoryTranslator t, MemoryCall _, MemoryState s, ref StepPlace? _) => Push(s, StackKind.Int64, t.Answer("the time of the clock that never goes back", s)),
        ("libSystem.Native", _, var count) when MeaningOfSystemMemory(name, count) is { } ofMemory => ofMemory,
        ("libc", "madvise", 3) when called.Signature.ReturnType.Is(PrimitiveTypeCode.Int32) => AdviseMemory,
        _ => null,
    };

    /// <summary>What .NET throws when a library or a function of it is not there. It is asked before each call, though only the first one can fail.</summary>
    /// <returns>False when the way ends here.</returns>
    private bool AskForForeign(string library, string name, MemoryState state, ref StepPlace? at)
        => Fails(Says($"whether the library {library} is missing", state), "System.DllNotFoundException", state, ref at)
            && Fails(Says($"whether {library} has no function {name}", state), "System.EntryPointNotFoundException", state, ref at);

    /// <summary><c>madvise</c> of Linux. Advice about pages changes nothing in them. With <c>MADV_DONTNEED</c> their contents are gone, unless the system refuses it.</summary>
    private static void AdviseMemory(MemoryTranslator t, MemoryCall call, MemoryState state, ref StepPlace? at)
    {
        ModelValue advice = call.Given[2].Single, from = call.Given[0].Single, length = call.Given[1].Single;
        if (!advice.IsLiteral || from.Type.Width != 64 || length.Type.Width != 64)
        {
            // With some advice the contents are gone afterwards.
            t.CallAsItIs(call, state, ref at);
            return;
        }
        if (!t.AskForForeign("libc", "madvise", state, ref at)) return;
        switch ((ulong)advice.Literal)
        {
            // MADV_NORMAL, MADV_RANDOM, MADV_SEQUENTIAL, MADV_WILLNEED, MADV_HUGEPAGE, MADV_NOHUGEPAGE
            case 0 or 1 or 2 or 3 or 14 or 15:
                break;
            // MADV_DONTNEED
            case 4:
            {
                // Which object it is about is known when its address was taken here, and it is sure to be there still when it is held.
                if (ObjectOf(from) is not { } begin || !state.Pins.ContainsValue(begin.Arguments[1]))
                {
                    t.CallAsItIs(call, state, ref at);
                    return;
                }
                (ModelValue on, ModelValue cell) = (begin.Arguments[1], begin.Arguments[2]);
                // The system goes on to the end of the last page.
                ModelValue page = t._values.Resize(t._values.Calculate(RealFunction.Named("Dotnet.Processor.pageSize")), 64, signed: false), last = t.Plus(page, t._values.Literal(64, ulong.MaxValue));
                ModelValue whole = t._values.Binary(ModelOperation.And, t.Plus(length, last), t._values.Unary(ModelOperation.Complement, last)), offset = t._values.Binary(ModelOperation.Subtract, from, begin);
                if (!t.Require(t.Of("holds", t.WithoutNumbers(state.Memory), on, cell, offset, whole), ref at, Lost, state)) return;
                state.Memory = t.Of("forget", state.Memory, on, cell, offset, whole);
                break;
            }
            default:
                t.CallAsItIs(call, state, ref at);
                return;
        }
        Push(state, StackKind.Int32, t._values.Select(t.Says("whether the system refuses this advice about memory", state), t._values.Literal(32, uint.MaxValue), t._values.Literal(32, 0)));
    }

    /// <summary>The one address of an object that a number was calculated from, or null.</summary>
    private static ModelValue? ObjectOf(ModelValue number)
    {
        ModelValue? found = null;
        var seen = new HashSet<ModelValue>();
        var open = new Stack<ModelValue>([number]);
        while (open.TryPop(out ModelValue? next))
        {
            if (!seen.Add(next)) continue;
            if (next.Operation == ModelOperation.Calculate && RealFunction.All[(int)next.Literal].Name == "Dotnet.Memory.addressOf")
            {
                if (found is not null && found != next) return null;
                found = next;
                continue;
            }
            foreach (ModelValue part in next.Arguments) open.Push(part);
        }
        return found;
    }
}
