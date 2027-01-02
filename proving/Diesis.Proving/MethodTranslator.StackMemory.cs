// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System.Collections.Generic;
using System.Linq;

namespace Diesis.Proving;

/// <remarks>
/// <c>Span&lt;int&gt; few = stackalloc int[4]</c> is a span over a new array of zeros. The memory itself has no model, only the one span that is made of all of it: whoever writes to the memory in another way,
/// or makes two spans of it, is refused. The zeros are there because the method says that its variables are cleared, which C# writes unless somebody asks for the opposite.
/// </remarks>
internal sealed partial class MethodTranslator
{
    /// <summary>For what stands on the stack for a number of bytes as large as an address, the number.</summary>
    private readonly Dictionary<ModelValue, ulong> _sizes = [];

    /// <summary>For what stands on the stack for new memory of the method, how many bytes it has. It is taken out when a span is made of it.</summary>
    private readonly Dictionary<ModelValue, ulong> _memory = [];

    /// <summary>A number of bytes. Only a number that is known has a model, and only <see cref="NewMemory"/> takes it.</summary>
    private void SizeOfMemory(CilInstruction instruction, CodeState state)
    {
        if (state.Stack.Count == 0 || state.Stack[^1] is not { IsLiteral: true } number || number.Type != ModelType.Bits32 || number.Literal > int.MaxValue) throw Refuse($"the instruction {instruction.Name}", instruction);
        Pop(state, instruction);
        ModelValue size = _values.Variable(ModelType.Opaque, null);
        _sizes.Add(size, (ulong)number.Literal);
        Push(state, size);
    }

    private void NewMemory(CilInstruction instruction, CodeState state)
    {
        if (!_sizes.TryGetValue(Pop(state, instruction), out ulong bytes)) throw Refuse($"the instruction {instruction.Name}", instruction);
        if (!_localsAreZero) throw Refuse("memory that is not cleared", instruction);
        // Every round takes more of it, until there is none left and .NET ends the program.
        if (_blocks.IsInAnyLoop(instruction.Offset)) throw Refuse("memory on the stack in a loop", instruction);
        ModelValue memory = _values.Variable(ModelType.Opaque, null);
        _memory.Add(memory, bytes);
        Push(state, memory);
    }

    /// <summary>The constructor of a span that takes memory and a length, which are on the stack.</summary>
    private void SpanOfMemory(CilType type, CilInstruction instruction, CodeState state)
    {
        ModelValue length = PopNumber(state, instruction), memory = Pop(state, instruction);
        CilType listed = type.Arguments[0];
        ModelType element = TypeOf(listed, instruction);
        // Nobody may have the memory afterwards. A second span of it would be the same place, also in the next round of a loop, where this one instruction makes it.
        if (state.Arguments.Concat(state.Locals).Concat(state.Places).Concat(state.Stack).Contains(memory)) throw Refuse("a span over memory", instruction);
        if (!_memory.Remove(memory, out ulong bytes) || !length.IsLiteral || length.Literal * (ulong)SizeOf(element, listed, instruction) != bytes) throw Refuse("a span over memory", instruction);
        if (CodeTypes.ElementOfSpan(_method.Signature.ReturnType) is not null) throw Refuse("a span in a method that gives one back", instruction);
        Make(_values.NewArray(element, length), type, instruction, state);
    }
}
