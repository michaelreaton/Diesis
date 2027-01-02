// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <summary>What .NET does with the operands of a call in another order than the code says.</summary>
internal enum OrderKind
{
    /// <summary>A comparison of texts that .NET writes out where it is called, when one of them is a constant. All of it runs before the operands that stand to its left.</summary>
    Texts,

    /// <summary>A count of zeros. On a processor without an instruction for it, .NET takes the number before it does anything for the operands that stand to the left.</summary>
    Zeros,

    /// <summary>One of several operands can be left out with all that it does, when .NET finds that another one is no number while it reads the code: https://github.com/dotnet/runtime/issues/133718.</summary>
    Reals,
}

/// <summary>A call of which .NET may run a part too early, or leave a part out.</summary>
/// <param name="Kind">What it may do.</param>
/// <param name="Called">The method, as the code names it.</param>
/// <param name="Call">The first instruction that stands for the call.</param>
/// <param name="Statement">The first instruction of what the block has done for all values that are on the stack of the method, or <see cref="MemoryCode.NotHere"/>.</param>
/// <param name="Operands">The same for each operand of the call itself. -1 for one from an earlier block: .NET has put it into a variable then.</param>
internal sealed record OrderedCall(OrderKind Kind, CilMethod Called, int Call, int Statement, int[] Operands)
{
    /// <summary>Whether an operand is a variable or a text of the code, and nothing else changes the variable until the call.</summary>
    public required bool[] IsAsItIs { get; init; }

    /// <summary>Whether .NET can take an operand for a constant. What is read from an object or an array is none when it asks.</summary>
    public required bool[] MayBeConstant { get; init; }

    /// <summary>Whether an operand is made with a variable to which a reference leads.</summary>
    public required bool NamesReferred { get; init; }

    /// <summary>How many variables there were before the first operand. Those behind them belong to methods that are written out in between, and nobody sees them later.</summary>
    public required int Variables { get; init; }

    /// <summary>The variables that the method itself sets between the beginning of the statement and its operands, each with the instruction behind the last time. .NET does not change the order of these.</summary>
    public required (int Variable, int Behind)[] Stored { get; init; }
}

internal sealed partial class MemoryCode
{
    private readonly Dictionary<int, OrderedCall> _ordered = [];

    /// <summary>How many variables there are, from which instruction on.</summary>
    private readonly List<(int From, int Count)> _made = [];

    /// <summary>The calls of which .NET may run a part too early, by the first instruction that stands for each.</summary>
    public IReadOnlyDictionary<int, OrderedCall> Ordered => _ordered;

    /// <summary>Notes such a call.</summary>
    /// <param name="body">The method that has it.</param>
    /// <param name="at">Which one of its instructions it is.</param>
    /// <param name="copy">The part of the method that is written now.</param>
    /// <param name="constrained">The type on which the call is made, when the code names it.</param>
    /// <exception cref="NotModeledException">.NET has no order for this one.</exception>
    private void NoteOrder(Body body, int at, Copy copy, CilType? constrained)
    {
        CilMethod called;
        try
        {
            called = Named(body.Method, body.Code[at]);
        }
        catch (NotModeledException)
        {
            return;
        }
        if (called.Assembly.Name != "System.Private.CoreLib") return;
        if (MethodTranslator.IsSignedLogarithm(called) || (called.Name == "Log2" && constrained is { Kind: CilTypeKind.Primitive, Primitive: PrimitiveTypeCode.Int32 or PrimitiveTypeCode.Int64 or PrimitiveTypeCode.IntPtr }))
            throw new NotModeledException(MethodTranslator.SignedLogarithm, body.Method.Display, body.Code[at].Offset);
        // StartsWith and EndsWith without a StringComparison ask the culture, and .NET does not write these out.
        OrderKind? kind = MethodTranslator.ComparesWithAText(called) && (called.Name == "Equals" || called.Signature.ParameterTypes.Length > 1) ? OrderKind.Texts
            : called.Name is "LeadingZeroCount" or "TrailingZeroCount" ? OrderKind.Zeros
            : IsOfTheLarger(called) && MethodTranslator.IsReplacedForReals(called) && !called.Signature.ParameterTypes.All(IsOfWholeNumbers) ? OrderKind.Reals : null;
        if (kind is null) return;
        int count = called.Signature.ParameterTypes.Length + (called.IsStatic ? 0 : 1);
        if (BeginningsOf(body, at, count) is not var (statement, operands)) return;
        // Without an operand to its left, nothing can run before it. Those from an earlier block are in variables that nobody else sets.
        if (kind != OrderKind.Reals && statement == operands.First(static o => o >= 0)) return;
        bool[] isReferred = ReferredIn(body);
        CilInstruction[][] parts = [.. operands.Select((o, i) => o < 0 ? [] : body.Code[o..(i + 1 < count ? operands[i + 1] : at)].Where(static i => i.Operation is not (ILOpCode.Nop or ILOpCode.Constrained or ILOpCode.Tail)).ToArray())];
        int begins = WrittenAt(statement);
        _ordered.Add(_next, new OrderedCall(kind.Value, called, _next, begins, [.. operands.Select(WrittenAt)])
        {
            Variables = begins < 0 ? _variables.Count : _made.FindLast(m => m.From <= begins).Count,
            IsAsItIs = [.. parts.Select(p => p is [var only] && IsStill(only))],
            MayBeConstant = [.. parts.Select(static p => p is not [.., { Operation: ILOpCode.Ldfld or ILOpCode.Ldelem or ILOpCode.Ldelem_ref or ILOpCode.Ldind_ref or ILOpCode.Ldobj }])],
            Stored = [.. Enumerable.Range(statement, Math.Max(operands[0] - statement, 0)).Where(i => IsStore(body.Code[i].Operation)).GroupBy(i => WrittenVariable(body.Code[i])).Select(g => (g.Key, WrittenAt(g.Max() + 1)))],
            NamesReferred = parts.Any(p => p.Length == 0 || p.Any(i => (i.Operation == ILOpCode.Dup && isReferred.Contains(true)) || (NumberOf(body, i) is { } variable && isReferred[variable]))),
        });

        // Of all that the runtime replaces, .NET leaves an operand out only where it looks for the larger or the smaller one.
        static bool IsOfTheLarger(CilMethod called) => called.Name.StartsWith("Max", StringComparison.Ordinal) || called.Name.StartsWith("Min", StringComparison.Ordinal);

        int WrittenVariable(CilInstruction store) => CilStack.ArgumentOf(store) is { } argument ? body.Arguments + argument : body.Locals + CilStack.LocalOf(store)!.Value;

        int WrittenAt(int index) => index < 0 ? -1 : copy.At.GetValueOrDefault(body.Code[index].Offset, NotHere);

        bool IsStill(CilInstruction load) => load.Operation is ILOpCode.Ldstr or ILOpCode.Ldnull
            || (NumberOf(body, load) is { } variable && !isReferred[variable] && !IsStore(load.Operation) && !body.Code[statement..at].Exists(i => IsStore(i.Operation) && NumberOf(body, i) == variable));
    }

    /// <summary>Notes the same for copies. What belongs to a copy of the call stands right before it.</summary>
    private void CopyOrder(Dictionary<int, int> copiedFrom)
    {
        if (_ordered.Count == 0) return;
        // A jump that was added stands for the instruction before it, and is none of these.
        var added = _code.Where(static i => i.Operation == ILOpCode.Br).Select(static i => i.Offset).ToHashSet();
        foreach ((int copy, int from) in copiedFrom)
        {
            if (!added.Contains(copy) && _ordered.TryGetValue(from, out OrderedCall? call)) _ordered.Add(copy, call with { Call = copy, Statement = OwnOf(call.Statement), Operands = [.. call.Operands.Select(OwnOf)], Stored = [.. call.Stored.Select(s => (s.Variable, OwnOf(s.Behind)))] });

            int OwnOf(int original)
            {
                if (original < 0) return original;
                for (int i = copy; copiedFrom.TryGetValue(i, out int there) && there <= from; i--)
                    if (there == original && !added.Contains(i)) return i;
                return NotHere;
            }
        }
    }

    /// <summary>Stands for an instruction of which nobody can say where it is.</summary>
    public const int NotHere = -2;

    /// <summary>Where the operands of a call begin, and where the first of the values begins that are on the stack.</summary>
    /// <returns>Indices in the code of the method. -1 for an operand that was there when the block began. Null when all of them were.</returns>
    private static (int Statement, int[] Operands)? BeginningsOf(Body body, int call, int count)
    {
        var operands = new int[count];
        Array.Fill(operands, -1);
        HashSet<int> starts = StartsOf(body);
        // How many values there are, above those to the left of the operands.
        int depth = count, lowest = 0, statement = -1;
        for (int i = call; i > 0 && !starts.Contains(body.Code[i].Offset);)
        {
            (int takes, int puts) = CilStack.Of(body.Method.Assembly, body.Code[--i]);
            // Nobody knows here how many a call through a pointer takes. Everything in the block counts as made for each of them then.
            if (takes == int.MaxValue) (takes, puts) = (count + depth + 1, 0);
            depth += takes - puts;
            for (int k = 0; k < count; k++)
                if (operands[k] < 0 && depth <= k) operands[k] = i;
            if (depth >= lowest) continue;
            (lowest, statement) = (depth, i);
        }
        int own = Array.FindIndex(operands, static o => o >= 0);
        return own < 0 ? null : (statement < 0 ? operands[own] : statement, operands);
    }

    /// <summary>Where the blocks of a method begin, as .NET sees them. It does not see a jump to the next instruction.</summary>
    private static HashSet<int> StartsOf(Body body)
    {
        var starts = new HashSet<int>();
        foreach (CilInstruction instruction in body.Code)
        {
            if (instruction.IsBranch && instruction.Operand != instruction.Next) starts.Add((int)instruction.Operand);
            starts.UnionWith(instruction.Targets);
            if (instruction.Operation == ILOpCode.Switch || (instruction.IsBranch && instruction.Operand != instruction.Next) || (!instruction.IsBranch && !instruction.FallsThrough)) starts.Add(instruction.Next);
        }
        foreach (ExceptionRegion region in body.Regions)
        {
            starts.UnionWith([region.TryOffset, region.TryOffset + region.TryLength, region.HandlerOffset, region.HandlerOffset + region.HandlerLength]);
            if (region.Kind == ExceptionRegionKind.Filter) starts.Add(region.FilterOffset);
        }
        return starts;
    }

    /// <summary>The variable that an instruction names, the parameters first.</summary>
    private static int? NumberOf(Body body, CilInstruction instruction)
        => CilStack.ArgumentOf(instruction) ?? (CilStack.LocalOf(instruction) is { } local ? local + ParametersOf(body.Method).Count() : null);

    /// <summary>To which variables of a method a reference leads.</summary>
    private static bool[] ReferredIn(Body body)
    {
        int[] referred = [.. body.Code.Where(static i => i.Operation is ILOpCode.Ldarga or ILOpCode.Ldarga_s or ILOpCode.Ldloca or ILOpCode.Ldloca_s).Select(i => NumberOf(body, i)!.Value)];
        var all = new bool[ParametersOf(body.Method).Count() + 1 + body.Code.Max(static i => CilStack.LocalOf(i) ?? 0)];
        foreach (int variable in referred) all[variable] = true;
        return all;
    }

    /// <summary>Whether a value of a type is a whole number, or is made of nothing else.</summary>
    private static bool IsOfWholeNumbers(CilType type)
        => type.Kind == CilTypeKind.Generic ? type.Arguments.All(IsOfWholeNumbers) : type.Kind == CilTypeKind.Primitive && type.Primitive is (>= PrimitiveTypeCode.SByte and <= PrimitiveTypeCode.UInt64) or PrimitiveTypeCode.IntPtr or PrimitiveTypeCode.UIntPtr;
}
