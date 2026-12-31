// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System.Collections.Generic;
using System.Globalization;
using System.Linq;
using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <summary>What a model says of a call when nobody knows what it does.</summary>
/// <remarks>
/// It says <c>m.unknown</c>: any result, any exception, or no end at all, and a memory of which only that is known which no code can change. The answer is a function of the whole memory and of all that is given to the call. The memory after
/// it is never one that was there before, so nothing says that a second call gives the same.
/// </remarks>
internal sealed partial class MemoryTranslator
{
    /// <param name="name">What the call is named.</param>
    /// <param name="called">The method.</param>
    /// <param name="given">What it is given.</param>
    /// <param name="instruction">Where the call is.</param>
    /// <param name="state">What there is before it.</param>
    /// <param name="at">Where steps are written.</param>
    /// <param name="on">The type parameter that decides which static method it is.</param>
    private void CallUnknown(string name, CilMethod called, MemorySlot[] given, CilInstruction instruction, MemoryState state, ref StepPlace? at, CilType? on = null)
    {
        // `new T()` in C# is a call of this method.
        bool isNewOfAny = called is { Name: "CreateInstance", TypeName: "System.Activator", TypeArguments: [{ Kind: CilTypeKind.AnyClass }], Signature.ParameterTypes.Length: 0 };
        bool isNew = instruction.Operation == ILOpCode.Newobj;
        CilType type = isNew ? MemoryCode.TypeOf(called) : called.Signature.ReturnType;
        CilType[] parameters = [.. MemoryCode.ParametersOf(called).Skip(isNew ? 1 : 0).Select(static p => p.Type)];
        // Two methods with one name would have one answer.
        foreach (CilType one in called.TypeArguments.Prepend(MemoryCode.TypeOf(called))) NameIn(one, instruction);
        if (instruction.Operation == ILOpCode.Callvirt && !called.IsStatic && given[0].Kind == StackKind.Object && !AskForObject(given[0].Single, state, ref at)) return;
        if (ArgumentsOf(parameters, given, instruction, state, ref at) is not { } arguments) return;
        // It may start a thread, and give that whatever it can reach.
        if ((!called.IsStatic && !isNew) || !parameters.Append(type).All(t => IsForNobodyElse(t, 0))) _conditions.Add(ConditionKind.OneThread);
        ModelValue? result = AddCall(called, arguments, LayoutOf(type, instruction), name, instruction, state, ref at, on);
        if ((!isNew && !isNewOfAny) || CodeTypes.IsStruct(type)) return;
        // `new` gives an object, and one of exactly this class.
        _new.Add(result!);
        _exactTypes.TryAdd(result!, type);
    }

    /// <summary>Ends the way with what nobody knows: the rest of the method cannot be followed from here. It depends on all that the method has in its hands.</summary>
    private void EndUnknown(CilInstruction instruction, MemoryState state, StepPlace at)
    {
        _conditions.Add(ConditionKind.OneThread);
        ModelValue[] given = [.. _names.Values, state.Memory, .. state.Variables.Concat(state.Stack).Where(static s => s is not null).SelectMany(static s => s!.Leaves).Where(static l => l is not null).Select(static l => l!)];
        ModelValue result = _values.Variable(_result, null), memory = _values.Variable(ModelType.Memory, "m"), exception = _values.Variable(ModelType.Bits64, "e"), after = _values.Variable(ModelType.Memory, "m");
        StepPlace next = at.Below(), failed = at.Below();
        at.Step = new MemoryCallStep(_method, given, result, memory, next, exception, after, failed) { Unknown = $"what {_method.NameInCode} does from {instruction.Offset.ToString(CultureInfo.InvariantCulture)} on" };
        next.Step = new ReturnStep(_values.EndValue(_result, _returns.Leaves.Length == 0 ? null : result, WithoutFrame(memory, state)));
        failed.Step = new ReturnStep(_values.EndThrows(_result, exception, WithoutFrame(after, state)));
    }

    /// <summary>Whether whoever is given a value of a type can do nothing with it on another thread that anybody could see: it has numbers and texts in it, and nothing that has code or that others have as well.</summary>
    private bool IsForNobodyElse(CilType type, int depth)
    {
        type = MemoryLayouts.Unmarked(type);
        if (type.Is(PrimitiveTypeCode.String)) return true;
        if (type.IsPlace || type.Text.EndsWith('*')) return type.Element is { } element && !type.Text.EndsWith('*') && IsForNobodyElse(element, depth + 1);
        MemoryLayout layout = _layouts.Of(type);
        if (layout.IsObject || depth > 4) return false;
        return layout.Fields.Values.All(f => IsForNobodyElse(f.Layout.Type, depth + 1));
    }
}
