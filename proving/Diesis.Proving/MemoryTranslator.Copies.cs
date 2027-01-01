// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System.Collections.Generic;
using System.Collections.Immutable;
using System.Linq;
using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <summary>
/// The copies of a handler of <c>$"..."</c>. In .NET they write into one array, and what one of them appends can stand in the text of the other. In a model each has characters of its own.
/// So the one that was copied must not be used again. C# writes such code only when a program does it by hand.
/// </summary>
internal sealed partial class MemoryTranslator
{
    private const string UsedCopy = "a handler of an interpolated text that is used after it was copied";

    private readonly Dictionary<MemoryLayout, int> _handlersIn = [];

    /// <summary>How many handlers are in a value, or in the place that a reference leads to.</summary>
    private int HandlersIn(MemoryLayout layout)
    {
        if (_handlersIn.TryGetValue(layout, out int known)) return known;
        _handlersIn[layout] = 0;
        int count = layout.Type.Text == Interpolation ? 1
            : layout.IsPlace ? layout.Type.Element is { } to && CodeTypes.IsStruct(to) && _layouts.Of(to) is var there ? HandlersIn(there) : 0
            : layout.IsStruct ? (layout.Times ?? 1) * layout.Fields.Values.Sum(f => HandlersIn(f.Layout)) : 0;
        return _handlersIn[layout] = count;
    }

    /// <summary>Which variable of this method a place is in. Null when it is somewhere else, as behind a reference that the method was given.</summary>
    private int? VariableAt(MemorySlot place, MemoryState state)
    {
        if (place.Variable is { } variable) return variable.Variable;
        if (place.Leaves is not [{ } on, { Operation: ModelOperation.Literal or ModelOperation.CellNumber, Literal: var cell }, ..] || on != state.Frame) return null;
        foreach ((int home, int first) in _homes)
            if (!_rows.ContainsKey(home) && cell >= (uint)first && cell < (uint)(first + LayoutOf(home).Cells.Length)) return home;
        return null;
    }

    /// <summary>A handler is used that stands at a place.</summary>
    private void AskForNoCopy(MemorySlot place, MemoryState state, CilInstruction instruction)
    {
        if (!state.Copied.IsEmpty && (VariableAt(place, state) is not { } variable || state.Copied.Contains(variable))) throw Refuse(UsedCopy, instruction);
    }

    /// <summary>A variable is read as a whole.</summary>
    private void CopyVariable(int variable, MemoryLayout layout, MemoryState state, CilInstruction instruction)
    {
        if (layout.IsPlace || HandlersIn(layout) == 0) return;
        if (state.Copied.Contains(variable)) throw Refuse(UsedCopy, instruction);
        state.Copied = state.Copied.Add(variable);
    }

    /// <summary>A value is read from behind a reference. Nobody knows who uses what stands there afterwards.</summary>
    private void AskForNoHandler(MemoryLayout layout, CilInstruction instruction)
    {
        if (!layout.IsPlace && HandlersIn(layout) > 0) throw Refuse("a copy of a handler of an interpolated text that stands behind a reference", instruction);
    }

    /// <summary>A variable, or a part of it, has a new value.</summary>
    private void BeginAnew(MemorySlot place, MemoryLayout layout, MemoryState state)
    {
        if (!state.Copied.IsEmpty && VariableAt(place, state) is { } variable && HandlersIn(layout) == HandlersIn(LayoutOf(variable))) state.Copied = state.Copied.Remove(variable);
    }

    /// <summary>A call gets a reference to a variable that was copied. A constructor gives all its fields a value, but for one that C# is told not to look at.</summary>
    private void AskForNoCopies(CilMethod called, MemorySlot[] given, CilInstruction instruction, MemoryState state)
    {
        for (int i = 0; i < given.Length && !state.Copied.IsEmpty; i++)
        {
            if (given[i].Kind != StackKind.Place || VariableAt(given[i], state) is not { } variable || !state.Copied.Contains(variable)) continue;
            if (i > 0 || called.Name != ".ctor" || (called.TypeName != Interpolation && SkipsFields(called))) throw Refuse(UsedCopy, instruction);
            BeginAnew(given[i], LayoutOf(MemoryCode.TypeOf(called), instruction), state);
        }
    }

    private static bool SkipsFields(CilMethod constructor)
        => MemoryCode.HasNoCode(constructor) || CilCode.Read(constructor.Assembly.BodyAt(constructor.Address).GetILReader(), constructor.Display).Exists(i => i.Operation is ILOpCode.Call && CilMethod.Resolve(constructor.Assembly, CilStack.TokenOf(i), constructor.Context) is { } called && called.Name is "SkipInit" or ".ctor" && called.TypeName != Interpolation);

    private const string TwoHandlers = "two handlers of interpolated texts that can be copies of one another";

    /// <summary>Who calls a method can give it a handler and a copy of it. And code that nobody knows can copy one that it gets into another one, or into what it gives back.</summary>
    private bool HasTwoHandlers(IEnumerable<MemoryLayout> layouts) => layouts.Sum(HandlersIn) > 1;

    /// <summary>The variables that are copied somewhere in a loop. At its begin they may be.</summary>
    private ImmutableHashSet<int> CopiedInLoop(int block, ImmutableHashSet<int> before)
        => before.Union(_blocks.InLoop(block).Where(static i => i.Operation == ILOpCode.Ldloc).Select(static i => (int)i.Operand).Distinct().Where(v => HasLayout(v) && LayoutOf(v) is var layout && !layout.IsPlace && HandlersIn(layout) > 0));
}
