// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Collections.Immutable;
using System.Linq;
using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <summary>What the variables of a method and its evaluation stack can have at some instruction.</summary>
/// <typeparam name="T">One of the things that a variable can have. It has each of them on some way to the instruction.</typeparam>
internal sealed class CodeState<T>(ImmutableHashSet<T>[] variables, List<ImmutableHashSet<T>> stack)
{
    public ImmutableHashSet<T>[] Variables { get; } = variables;

    public List<ImmutableHashSet<T>> Stack { get; } = stack;

    public CodeState<T> With(IEnumerable<ImmutableHashSet<T>> stack) => new([.. Variables], [.. stack]);

    public ImmutableHashSet<T> Pop()
    {
        if (Stack.Count == 0) throw new BadImageFormatException("The evaluation stack is empty.");
        ImmutableHashSet<T> top = Stack[^1];
        Stack.RemoveAt(Stack.Count - 1);
        return top;
    }

    /// <summary>Adds what the variables can have on another way to the same instruction.</summary>
    public bool Join(CodeState<T> other)
    {
        if (Stack.Count != other.Stack.Count) throw new BadImageFormatException("Two ways to one instruction have different stacks.");
        bool hasChanged = false;
        for (int i = 0; i < Variables.Length; i++) hasChanged |= Add(Variables[i], other.Variables[i], out Variables[i]);
        for (int i = 0; i < Stack.Count; i++)
        {
            hasChanged |= Add(Stack[i], other.Stack[i], out ImmutableHashSet<T> both);
            Stack[i] = both;
        }
        return hasChanged;
    }

    private static bool Add(ImmutableHashSet<T> one, ImmutableHashSet<T> other, out ImmutableHashSet<T> both)
    {
        both = ReferenceEquals(one, other) ? one : one.Union(other);
        return both.Count != one.Count;
    }

    /// <summary>Puts another thing wherever one is.</summary>
    public void Replace(T before, T after)
    {
        for (int i = 0; i < Variables.Length; i++) Variables[i] = In(Variables[i]);
        for (int i = 0; i < Stack.Count; i++) Stack[i] = In(Stack[i]);

        ImmutableHashSet<T> In(ImmutableHashSet<T> value) => value.Remove(before) is var without && ReferenceEquals(without, value) ? value : without.Add(after);
    }
}

/// <summary>Goes through the code of a method on every way that control can take, with everything that each variable can have there.</summary>
/// <typeparam name="T">One of the things that a variable can have.</typeparam>
internal abstract class CodeWalk<T>
{
    private readonly Dictionary<int, int> _numbers = [];
    private readonly ImmutableArray<ExceptionRegion> _regions;

    /// <summary>The instructions to which control can come from elsewhere than the one before, each with what the variables have there.</summary>
    private readonly Dictionary<int, CodeState<T>?> _entries = [];

    /// <summary>Those that are to be gone through again. From the first one on, the way is shortest.</summary>
    private readonly SortedSet<int> _open = [];

    /// <summary>Where control goes when it leaves a <c>try</c>. A <c>finally</c> runs before, and which way goes through which is not asked.</summary>
    private readonly HashSet<int> _left = [];

    protected CodeWalk(CilMethod method)
    {
        Method = method;
        MethodBodyBlock body = method.Assembly.BodyAt(method.Address);
        Code = CilCode.Read(body.GetILReader(), method.Display);
        for (int i = 0; i < Code.Count; i++) _numbers.Add(Code[i].Offset, i);
        _regions = body.ExceptionRegions;
        Arguments = method.Signature.ParameterTypes.Length + (method.IsStatic ? 0 : 1);
        Locals = body.LocalSignature.IsNil ? [] : method.Assembly.Metadata.GetStandaloneSignature(body.LocalSignature).DecodeLocalSignature(method.Assembly.Types, method.Context);
        foreach (CilInstruction instruction in Code)
        {
            if (instruction.Operation is ILOpCode.Ldarga or ILOpCode.Ldarga_s or ILOpCode.Ldloca or ILOpCode.Ldloca_s) Referred.Add(VariableOf(instruction)!.Value);
            if (instruction.IsBranch) _entries[(int)instruction.Operand] = null;
            foreach (int target in instruction.Targets) _entries[target] = null;
            if (instruction.Operation is ILOpCode.Leave or ILOpCode.Leave_s) _left.Add((int)instruction.Operand);
        }
        foreach (ExceptionRegion region in _regions)
        {
            _entries[region.TryOffset] = _entries[region.HandlerOffset] = null;
            if (region.Kind == ExceptionRegionKind.Filter) _entries[region.FilterOffset] = null;
        }
    }

    protected CilMethod Method { get; }

    protected List<CilInstruction> Code { get; }

    /// <summary>How many arguments there are, <c>this</c> first. Among the variables the local ones come behind them.</summary>
    protected int Arguments { get; }

    /// <summary>The types of the local variables.</summary>
    protected ImmutableArray<CilType> Locals { get; }

    /// <summary>The variables to which the method has a reference. What is in them is read and written in other ways as well.</summary>
    protected HashSet<int> Referred { get; } = [];

    /// <summary>Goes through the code from its beginning.</summary>
    protected void Go(ImmutableHashSet<T>[] variables)
    {
        if (Code.Count == 0) return;
        foreach (int entry in _entries.Keys.ToArray()) _entries[entry] = null;
        Enter(Code[0].Offset, new CodeState<T>(variables, []));
        while (_open.Count > 0)
        {
            int start = _open.Min;
            _open.Remove(start);
            From(start);
        }
    }

    /// <summary>What an instruction does to the variables and the stack.</summary>
    protected abstract void Do(CilInstruction instruction, int number, CodeState<T> state);

    /// <summary>What a block for exceptions begins with.</summary>
    protected abstract ImmutableHashSet<T> ExceptionIn(ExceptionRegion region);

    /// <summary>Whether an instruction can change what a variable has. Otherwise a block for exceptions sees nothing new after it.</summary>
    protected virtual bool ChangesVariables(CilInstruction instruction) => true;

    protected int? VariableOf(CilInstruction instruction)
    {
        int? variable = CilStack.ArgumentOf(instruction) ?? CilStack.LocalOf(instruction) + Arguments;
        return variable is null || (variable < Arguments + Locals.Length && (CilStack.LocalOf(instruction) is not null || variable < Arguments)) ? variable : throw new BadImageFormatException("There is no such variable.");
    }

    private void Enter(int offset, CodeState<T> state)
    {
        if (!_numbers.ContainsKey(offset)) throw new BadImageFormatException("A jump goes into an instruction.");
        if (_entries.GetValueOrDefault(offset) is { } known)
        {
            if (known.Join(state)) _open.Add(offset);
            return;
        }
        _entries[offset] = state.With(state.Stack);
        _open.Add(offset);
    }

    /// <summary>Goes on from an instruction up to the next one to which there are more ways.</summary>
    private void From(int start)
    {
        CodeState<T> state = _entries[start]!.With(_entries[start]!.Stack);
        for (int i = _numbers[start]; ; i++)
        {
            if (i == Code.Count) throw new BadImageFormatException("Control goes behind the end of a method.");
            CilInstruction instruction = Code[i];
            if (instruction.Offset != start && _entries.ContainsKey(instruction.Offset))
            {
                Enter(instruction.Offset, state);
                return;
            }
            // An exception can come before the instruction has done anything, and when it has done all. In whole code the next instruction of the block says the second as well.
            bool changes = ChangesVariables(instruction);
            if (changes || instruction.Offset == start) EnterHandlers(instruction, state);
            Do(instruction, i, state);
            if (changes) EnterHandlers(instruction, state);
            if (instruction.IsBranch) Enter((int)instruction.Operand, instruction.Operation is ILOpCode.Leave or ILOpCode.Leave_s ? state.With([]) : state);
            foreach (int target in instruction.Targets) Enter(target, state);
            if (instruction.Operation == ILOpCode.Endfinally)
                foreach (int target in _left) Enter(target, state.With([]));
            if (instruction.Operation == ILOpCode.Endfilter)
                foreach (ExceptionRegion region in _regions.Where(static r => r.Kind == ExceptionRegionKind.Filter)) Enter(region.HandlerOffset, state.With([ExceptionIn(region)]));
            if (!instruction.FallsThrough) return;
        }
    }

    private void EnterHandlers(CilInstruction instruction, CodeState<T> state)
    {
        foreach (ExceptionRegion region in _regions)
        {
            if (!IsIn(instruction.Offset, region) && !_regions.Any(r => IsInCondition(instruction.Offset, r) && (IsAround(region, r) || (IsAlwaysRun(region) && IsAround(r, region))))) continue;
            bool hasException = region.Kind is ExceptionRegionKind.Catch or ExceptionRegionKind.Filter;
            Enter(region.HandlerOffset, state.With(hasException ? [ExceptionIn(region)] : []));
            if (region.Kind == ExceptionRegionKind.Filter) Enter(region.FilterOffset, state.With([ExceptionIn(region)]));
        }

        static bool IsIn(int offset, ExceptionRegion region) => offset >= region.TryOffset && offset < region.TryOffset + region.TryLength;

        // A condition that says no, or fails, leads to the blocks that are asked after it for the same exception. They have what it wrote. So have the finally and fault blocks further in: .NET asks
        // the conditions, up to the first that says yes, before it runs one of these.
        static bool IsInCondition(int offset, ExceptionRegion region) => region.Kind == ExceptionRegionKind.Filter && offset >= region.FilterOffset && offset < region.HandlerOffset;

        static bool IsAlwaysRun(ExceptionRegion region) => region.Kind is ExceptionRegionKind.Finally or ExceptionRegionKind.Fault;

        static bool IsAround(ExceptionRegion outer, ExceptionRegion inner) => outer.TryOffset <= inner.TryOffset && outer.TryOffset + outer.TryLength >= inner.TryOffset + inner.TryLength;
    }
}
