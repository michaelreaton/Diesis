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
    private void CallUnknown(string name, CilMethod called, MemorySlot[] given, CilInstruction instruction, MemoryState state, ref StepPlace? at)
    {
        bool isNew = instruction.Operation == ILOpCode.Newobj;
        CilType type = isNew ? MemoryCode.TypeOf(called) : called.Signature.ReturnType;
        CilType[] parameters = [.. MemoryCode.ParametersOf(called).Skip(isNew ? 1 : 0).Select(static p => p.Type)];
        if (instruction.Operation == ILOpCode.Callvirt && !called.IsStatic && given[0].Kind == StackKind.Object && !AskForObject(given[0].Single, state, ref at)) return;
        if (ArgumentsOf(parameters, given, instruction, state, ref at) is not { } arguments) return;
        // It may start a thread, and give that whatever it can reach.
        if ((!called.IsStatic && !isNew) || !parameters.Append(type).All(t => IsForNobodyElse(t, 0))) _conditions.Add(ConditionKind.OneThread);
        ModelValue? result = AddCall(called, arguments, LayoutOf(type, instruction), name, instruction, state, ref at);
        if (!isNew || CodeTypes.IsStruct(type)) return;
        // `new` gives an object, and one of exactly this class.
        _new.Add(result!);
        _exactTypes.TryAdd(result!, type);
    }

    /// <summary>A call of the code at an address. Nobody knows which code that is.</summary>
    private void CallByAddress(CilInstruction instruction, MemoryState state, ref StepPlace? at)
    {
        CodeOrigin origin = _code.OriginOf(instruction);
        CodeAssembly from = origin.Method.Assembly;
        if (CilStack.TokenOf(instruction) is not { Kind: HandleKind.StandaloneSignature } token) throw Refuse("a damaged token", instruction);
        MethodSignature<CilType> signature = from.Metadata.GetStandaloneSignature((StandaloneSignatureHandle)token).DecodeMethodSignature(from.Types, origin.Method.Context);
        if (!from.Library.IsOfProgram(from) || signature.Header.IsInstance || signature.Header.CallingConvention == SignatureCallingConvention.VarArgs) throw Refuse("a call by an address", instruction);
        MemorySlot address = Pop(state, instruction);
        var given = new MemorySlot[signature.ParameterTypes.Length + 1];
        for (int i = given.Length - 2; i >= 0; i--) given[i] = Pop(state, instruction);
        given[^1] = address;
        CilType number = from.Types.GetPrimitiveType(PrimitiveTypeCode.IntPtr);
        if (ArgumentsOf([.. signature.ParameterTypes, number], given, instruction, state, ref at) is not { } arguments) return;
        _conditions.Add(ConditionKind.OneThread);
        string name = $"the code at an address, as {NameOf(signature.ReturnType)}({string.Join(", ", signature.ParameterTypes.Select(NameOf))})";
        AddCall(_method, arguments, LayoutOf(signature.ReturnType, instruction), name, instruction, state, ref at);

        string NameOf(CilType type) => type.Is(PrimitiveTypeCode.Void) ? type.Text : from.Library.NameOf(MemoryLayouts.Unmarked(type)) ?? throw Refuse("a type that nobody can tell from others", instruction);
    }

    /// <summary>Ends the way with what nobody knows: the rest of the method cannot be followed from here. It depends on all that the method has in its hands.</summary>
    /// <param name="offset">Where the rest begins.</param>
    /// <param name="why">Why it cannot be followed.</param>
    /// <param name="way">The number of the way when several end at one place. Each can have something else in its hands.</param>
    /// <param name="state">What there is.</param>
    /// <param name="at">Where the way ends.</param>
    private void EndUnknown(int offset, NotModeledException why, int way, MemoryState state, StepPlace at)
    {
        _conditions.Add(ConditionKind.OneThread);
        ModelValue[] given = [state.Memory, .. state.Variables.Concat(state.Stack).Where(static s => s is not null).SelectMany(static s => s!.Moved is { } moved ? [.. s.Leaves, moved.From] : s.Leaves).Where(static l => l is not null).Select(static l => l!)];
        ModelValue result = _values.Variable(_result, null), memory = _values.Variable(ModelType.Memory, "m"), exception = _values.Variable(ModelType.Bits64, "e"), after = _values.Variable(ModelType.Memory, "m");
        StepPlace next = at.Below(), failed = at.Below();
        string name = _method.Assembly.Library.NameOf(_method) ?? throw new NotModeledException("a method that nobody can tell from others", _method.Display);
        string from = offset.ToString(CultureInfo.InvariantCulture) + (way == 0 ? "" : $" on way {(way + 1).ToString(CultureInfo.InvariantCulture)}");
        at.Step = new MemoryCallStep(_method, given, result, memory, next, exception, after, failed) { Unknown = $"what {name} does from {from} on, because of {why.Construct}" };
        next.Step = new ReturnStep(_values.EndValue(_result, _returns.Leaves.Length == 0 ? null : result, WithoutFrame(memory, state)));
        failed.Step = new ReturnStep(_values.EndThrows(_result, exception, WithoutFrame(after, state)));
    }

    /// <summary>Ends all ways that lead to a block where they cannot be brought together.</summary>
    private void EndBefore(int block, List<StepPlace> places, NotModeledException why)
    {
        int way = 0, offset = _blocks.Instructions(block).First().Offset;
        foreach (StepPlace place in places.Distinct())
            if (IsThere(place) && place.Step is MemoryJump jump && jump.Target == block) EndUnknown(offset, why, way++, jump.State, place);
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
