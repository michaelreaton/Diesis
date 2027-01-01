// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;

namespace Diesis.Proving;

/// <summary>
/// Calls for which .NET does not keep to the order of the code. What is said of a statement then holds only when nobody can see the difference. Otherwise every way ends before the first operand, and nothing is said of the statement.
/// </summary>
internal sealed partial class MemoryTranslator
{
    /// <summary>A way has to end before an instruction that could be followed.</summary>
    private sealed class NeedsStop(int offset, NotModeledException reason) : Exception
    {
        public int Offset { get; } = offset;

        public NotModeledException Reason { get; } = reason;
    }

    /// <summary>The instructions at which each way ends, with the reason.</summary>
    private readonly IReadOnlyDictionary<int, NotModeledException> _stops;

    /// <summary>What there is before an instruction that was followed.</summary>
    /// <param name="At">Where its steps are written.</param>
    /// <param name="Memory">The memory.</param>
    /// <param name="IsOnReal">Whether the last value on the stack is a real number.</param>
    /// <param name="Variables">What the variables have, where a question about the order begins or ends. Elsewhere null.</param>
    private readonly record struct Before(StepPlace At, ModelValue Memory, bool IsOnReal, MemoryVariables? Variables);

    /// <summary>The instructions at which a question about the order begins or ends.</summary>
    private readonly HashSet<int> _isAskedAbout;

    private readonly Dictionary<int, Before> _before = [];

    /// <summary>The places at which the model asks whether an object is null and fails with a <c>NullReferenceException</c> then, each with what there is.</summary>
    private readonly Dictionary<StepPlace, (ModelValue Object, ModelValue Memory, MemoryVariables Variables)> _askedForNull = [];

    /// <summary>Asks whether anybody can see that .NET runs a part of a call before the operands to its left, or leaves one of its operands out.</summary>
    /// <param name="call">The call.</param>
    /// <param name="state">What there is right before it.</param>
    /// <param name="at">Where its steps will stand.</param>
    private void AskOrder(OrderedCall call, MemoryState state, StepPlace at)
    {
        var now = new Before(at, state.Memory, false, state.Variables);
        if (call.Kind != OrderKind.Reals)
        {
            if (HasActed(call, Known(call.Statement), Known(call.Operands[0])) && !IsInAnyOrder(call, state)) Stop(call, call.Statement);
            return;
        }
        int[] operands = call.Operands;
        int first = Array.FindIndex(operands, static o => o != -1);
        MemorySlot[] given = [.. state.Stack.Skip(state.Stack.Count - operands.Length)];
        for (int i = first; i < operands.Length; i++)
        {
            if (!HasActed(call, Known(operands[i]), i + 1 < operands.Length ? Known(operands[i + 1]) : now)) continue;
            for (int other = first; other < operands.Length; other++)
            {
                if (other == i || IsHidden(given[other], operands[other], other + 1 < operands.Length ? operands[other + 1] : call.Call)) continue;
                // The code itself has a value that is no number, or nobody knows what it has.
                if (MayHaveNoNumber(given[other])) Stop(call, operands[first]);
                // Only a caller could give it one. The model is one for a .NET that leaves out nothing, and says so.
                _conditions.Add(ConditionKind.OperandsKept);
            }
        }
    }

    /// <summary>Whether the code itself has a real number that is none, alone or as a lane of a vector, or the operand is of a type that nobody knows here.</summary>
    private bool MayHaveNoNumber(MemorySlot operand)
    {
        if (operand.Kind == StackKind.Real) return IsNoNumber(operand.Single) == _values.True;
        if (operand.Layout is not { } layout || ShapeOf(layout.Type) is not { } shape || operand.Leaves.Length != layout.Leaves.Length) return true;
        ModelType type = shape.Lane.Width == 64 ? ModelType.Double : ModelType.Single;
        return shape.IsReal && operand.Leaves.Any(b => b is null || Enumerable.Range(0, shape.Lane.InBlock).Any(i => LaneOfBlock(b, shape.Lane, i) is { IsLiteral: true } lane && double.IsNaN(MethodTranslator.NumberOf(type, (ulong)lane.Literal))));
    }

    /// <summary>
    /// Asks the same about the calls to which no way came, though one came to what stands to their left. An operand that always fails ends its way before the call, and .NET may run the call first, or leave the operand out.
    /// </summary>
    private void AskOrderWhereNoWayCame()
    {
        foreach (OrderedCall call in _code.Ordered.Values)
        {
            if (_before.ContainsKey(call.Call)) continue;
            int first = call.Kind == OrderKind.Reals ? Array.Find(call.Operands, static o => o != -1) : call.Statement;
            if (first == MemoryCode.NotHere ? _before.Count == 0 : !_before.ContainsKey(first)) continue;
            if (call.Kind == OrderKind.Reals ? call.Operands.Length > 1 : HasActed(call, Known(first), Known(call.Operands[0])) && !IsInAnyOrder(call, null)) Stop(call, first);
        }
    }

    /// <summary>Whether a comparison or a count says the same before the operands to its left and behind them.</summary>
    /// <param name="call">The call.</param>
    /// <param name="state">What there is right before it. Null when no way comes there.</param>
    private bool IsInAnyOrder(OrderedCall call, MemoryState? state)
    {
        if (call.Kind == OrderKind.Zeros) return !call.NamesReferred;
        // .NET writes the comparison out for a constant on either side, and asks of the other text whether it is there.
        return (!call.MayBeConstant[1] || (call.IsAsItIs[0] && (call.Called.IsStatic || IsThereBefore()))) && (!call.MayBeConstant[0] || call.IsAsItIs[1]);

        bool IsThereBefore()
        {
            if (state is null || Known(call.Statement) is not { } before) return false;
            ModelValue text = state.Stack[^call.Operands.Length].Single;
            if (IsNew(text) || (text.IsLiteral ? text.Literal != 0 : Known(_values.Equal(text, Number(0)), before.At) == _values.False)) return true;
            // When the first operand begins with the same question, it fails as the comparison does, and nothing was done before.
            return before.Variables is { } variables && _askedForNull.TryGetValue(before.At, out (ModelValue Object, ModelValue Memory, MemoryVariables Variables) asked) && asked.Object == text && asked.Memory == before.Memory
                && Enumerable.Range(0, variables.Length).All(i => AreSame(variables[i], asked.Variables[i]));
        }
    }

    private void Stop(OrderedCall call, int offset)
        => throw new NeedsStop(offset, Refuse(call.Kind switch
        {
            OrderKind.Texts => MethodTranslator.OutOfOrder(call.Called),
            OrderKind.Zeros => $"{call.Called.Name} beside a variable that another operand may change",
            _ => "Math.Min or Math.Max with NaN and an operand that has an effect",
        }, _blocks.Code.First(i => i.Offset == call.Call)));

    private Before? Known(int offset) => _before.TryGetValue(offset, out Before known) ? known : null;

    /// <summary>Whether something was written, asked or called between two instructions, or a variable was set that somebody can read later. What nobody has followed counts as well.</summary>
    private bool HasActed(OrderedCall call, Before? from, Before? to)
    {
        if (from is not { Variables: { } before } a || to is not { Variables: { } after } b || a.At != b.At || a.Memory != b.Memory) return true;
        for (int i = 0; i < call.Variables; i++)
            if (!AreSame(before[i], after[i]) && !IsStored(i)) return true;
        return false;

        // What the method sets itself is done before .NET looks at the operands. Only what a call changes through a reference can come too late.
        bool IsStored(int variable)
            => call.Kind != OrderKind.Reals && call.Stored.Any(s => s.Variable == variable && Known(s.Behind) is { Variables: { } stored } && AreSame(stored[variable], after[variable]));
    }

    private static bool AreSame(MemorySlot? one, MemorySlot? other) => one is null ? other is null : other is not null && one.Same(other);
}
