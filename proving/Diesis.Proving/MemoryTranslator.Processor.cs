// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <summary>Instructions of the processor, and what threads do to a number in one step.</summary>
internal sealed partial class MemoryTranslator
{
    private const string InstructionsOfX86 = "System.Runtime.Intrinsics.X86.";

    /// <summary>Whether the processor has a group of instructions. Nobody knows, but the answer is always the same.</summary>
    private ModelValue Has(string group) => group == "Bmi2.X64" ? _values.Calculate(RealFunction.HasBmi2X64) : _values.Calculate(RealFunction.Named("Dotnet.Processor.has"), _values.Text(ModelType.Text, group));

    /// <summary>Goes on where the processor has the instructions. Where it does not, .NET throws.</summary>
    private bool AskForInstructions(MemoryCall call, MemoryState state, ref StepPlace? at) => Fails(_values.Not(Has(GroupOf(call.Method))), "System.PlatformNotSupportedException", state, ref at);

    private static string GroupOf(CilMethod called) => called.Assembly.NameOf(called.DeclaringType)[InstructionsOfX86.Length..];

    private static Meaning? MeaningOfInstruction(CilMethod called, string group, int count)
    {
        if (called.Name == "get_IsSupported") return static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? _) => t.PushBool(s, t.Has(GroupOf(c.Method)));
        return (group, called.Name) switch
        {
            ("Bmi1" or "Bmi1.X64", "TrailingZeroCount") => CountOfInstruction,
            ("Lzcnt" or "Lzcnt.X64", "LeadingZeroCount") => CountOfInstruction,
            ("Popcnt" or "Popcnt.X64", "PopCount") => CountOfInstruction,
            ("Bmi2" or "Bmi2.X64", "ZeroHighBits") => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) =>
            {
                if (!t.AskForInstructions(c, s, ref at)) return;
                ModelValue number = c.Given[0].Single, all = t._values.Literal(number.Type.Width, UInt128.MaxValue);
                int width = number.Type.Width;
                // Only the lowest eight bits of the second number count.
                ModelValue from = t._values.Resize(t._values.Resize(c.Given[1].Single, 8, signed: false), 32, signed: false);
                ModelValue low = t._values.Unary(ModelOperation.Complement, t._values.Shift(ModelOperation.ShiftLeft, all, from));
                Push(s, c.Given[0].Kind, t._values.Select(t.UnsignedLess(from, t._values.Literal(32, (ulong)width)), t._values.Binary(ModelOperation.And, number, low), number));
            },
            // The lowest bit that is set: without it, alone, or with all those below.
            ("Bmi1" or "Bmi1.X64", "ResetLowestSetBit" or "ExtractLowestSetBit" or "GetMaskUpToLowestSetBit") => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) =>
            {
                if (!t.AskForInstructions(c, s, ref at)) return;
                ModelValue number = c.Given[0].Single, before = t.Plus(number, t._values.Literal(number.Type.Width, UInt128.MaxValue));
                Push(s, c.Given[0].Kind, c.Method.Name switch
                {
                    "ResetLowestSetBit" => t._values.Binary(ModelOperation.And, number, before),
                    "ExtractLowestSetBit" => t._values.Binary(ModelOperation.And, number, t._values.Unary(ModelOperation.Negate, number)),
                    _ => t._values.Binary(ModelOperation.Xor, number, before),
                });
            },
            ("Bmi1" or "Bmi1.X64", "AndNot") when count == 2 => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) =>
            {
                if (t.AskForInstructions(c, s, ref at)) Push(s, c.Given[0].Kind, t._values.Binary(ModelOperation.And, t._values.Unary(ModelOperation.Complement, c.Given[0].Single), c.Given[1].Single));
            },
            ("Bmi2" or "Bmi2.X64", "ParallelBitExtract" or "ParallelBitDeposit") => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) =>
            {
                if (!t.AskForInstructions(c, s, ref at)) return;
                string name = c.Method.Name == "ParallelBitExtract" ? "gather" : "scatter";
                Push(s, c.Given[0].Kind, t._values.Calculate(RealFunction.OfBits(name, c.Given[0].Single.Type.Width), c.Given[0].Single, c.Given[1].Single));
            },
            ("Bmi2" or "Bmi2.X64", "MultiplyNoFlags") when count == 2 => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) =>
            {
                if (!t.AskForInstructions(c, s, ref at)) return;
                int width = c.Given[0].Single.Type.Width;
                ModelValue product = t._values.Binary(ModelOperation.Multiply, t._values.Resize(c.Given[0].Single, 2 * width, signed: false), t._values.Resize(c.Given[1].Single, 2 * width, signed: false));
                Push(s, c.Given[0].Kind, t._values.Resize(t._values.Shift(ModelOperation.UnsignedShiftRight, product, t._values.Literal(32, (ulong)width)), width, signed: false));
            },
            ("Sse42" or "Sse42.X64", "Crc32") => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) =>
            {
                if (!t.AskForInstructions(c, s, ref at)) return;
                MemoryLayout data = t.LayoutOf(c.Method.Signature.ParameterTypes[1], c.Instruction);
                ModelValue before = t._values.Resize(c.Given[0].Single, 32, signed: false);
                ModelValue after = t._values.Calculate(RealFunction.Named($"Dotnet.BitOperations.crc32C{data.Leaves[0].Width}"), before, t.Narrow(c.Given[1], data, c.Instruction)[0]!);
                Push(s, c.Given[0].Kind, t._values.Resize(after, c.Given[0].Single.Type.Width, signed: false));
            },
            ("X86Base" or "X86Base.X64", "BigMul" or "DivRem") => MeaningOfLongNumbers(called, count),
            _ => MeaningOfVectorInstruction(called, group, count),
        };
    }

    private static void CountOfInstruction(MemoryTranslator t, MemoryCall call, MemoryState state, ref StepPlace? at)
    {
        if (!t.AskForInstructions(call, state, ref at)) return;
        ModelValue number = call.Given[0].Single;
        string name = call.Method.Name switch { "TrailingZeroCount" => "trailingZeros", "LeadingZeroCount" => "leadingZeros", _ => "popCount" };
        Push(state, call.Given[0].Kind, t._values.Resize(t._values.Calculate(RealFunction.OfBits(name, number.Type.Width), number), number.Type.Width, signed: false));
    }

    // ---- threads --------------------------------------------------------------------------

    /// <summary>With one thread each of these is a read and a write. The others of <c>Interlocked</c> are made of them.</summary>
    private static Meaning? MeaningOfInterlocked(CilMethod called, int count) => called.Name switch
    {
        "MemoryBarrier" when count == 0 => static (MemoryTranslator t, MemoryCall _, MemoryState _, ref StepPlace? _) => t._conditions.Add(ConditionKind.OneThread),
        "CompareExchange" when count == 3 => InOneStep,
        "Exchange" or "ExchangeAdd" or "And" or "Or" when count == 2 => InOneStep,
        _ => null,
    };

    private static void InOneStep(MemoryTranslator t, MemoryCall call, MemoryState state, ref StepPlace? at)
    {
        t._conditions.Add(ConditionKind.OneThread);
        MemorySlot place = t.PlaceIn(call, 0);
        MemoryLayout layout = t.LayoutOf(call.Method.Signature.ParameterTypes[0].Element!, call.Instruction);
        if (layout.IsStruct || layout.IsPlace || layout.Leaves.Length != 1 || layout.Leaves[0].Kind == LeafKind.Real) throw t.Refuse($"the method {call.Method.Display}", call.Instruction);
        ModelValue?[] before = t.Read(state, place, layout, ref at);
        if (at is null) return;
        ModelValue was = before[0]!, given = t.Narrow(call.Given[1], layout, call.Instruction)[0]!;
        ModelValue after = call.Method.Name switch
        {
            "Exchange" => given,
            "ExchangeAdd" => t.Plus(was, given),
            "And" => t._values.Binary(ModelOperation.And, was, given),
            "Or" => t._values.Binary(ModelOperation.Or, was, given),
            _ => t._values.Select(t._values.Equal(was, t.Narrow(call.Given[2], layout, call.Instruction)[0]!), given, was),
        };
        if (t.Write(state, place, layout, [after], ValueSource.Own, call.Instruction, ref at)) Push(state, t.OnStack(layout, before, call.Instruction));
    }
}
