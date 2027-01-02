// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Collections.Immutable;
using System.Linq;
using System.Reflection;
using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <remarks>
/// <para>
/// An instruction that fails in a <c>try</c> goes on in the first block that catches its exception, with the variables, fields and arrays as they were before this instruction. Which types a
/// <c>catch</c> covers is read from the class tree of .NET.
/// </para>
/// <para>
/// A <c>finally</c> is copied: once for each place to which a way out of its block leads, and once for an exception, which goes on from the end of the copy.
/// </para>
/// <para>
/// A condition behind <c>catch</c> is code like any other. The exception is put aside before it, in a variable of its own, and what comes after it is written here as code: with yes the block is entered with the exception, and with
/// no the exception goes on to what is asked next, with everything that the condition has changed. An exception in the condition is dropped, and counts as no. <c>throw;</c> throws what was put aside before the block was entered.
/// </para>
/// </remarks>
internal sealed partial class MethodTranslator
{
    /// <summary>A part of the code, and where an exception from it goes on.</summary>
    /// <param name="First">Where the part begins.</param>
    /// <param name="End">Where the code after it begins.</param>
    /// <param name="Handler">Where the exception goes on.</param>
    /// <param name="Kind">What is there.</param>
    /// <param name="Type">The type that is caught, or for which there is a condition. Null where every exception goes on.</param>
    private sealed record Handled(int First, int End, int Handler, HandlerKind Kind, (CodeAssembly Assembly, TypeDefinitionHandle Type)? Type);

    private enum HandlerKind
    {
        /// <summary>A block that catches.</summary>
        Catch,

        /// <summary>A condition, which says whether the block after it catches.</summary>
        Condition,

        /// <summary>A block that every exception runs through.</summary>
        Finally,

        /// <summary>The end of a condition that fails. Nobody sees its exception.</summary>
        FailedCondition,
    }

    /// <summary>In the order of the file, in which the runtime asks them: from inside to outside.</summary>
    private readonly List<Handled> _handled = [];

    /// <summary>For each instruction of a copy, where the one is that it was made from. For one that was written here, where in the code it stands for.</summary>
    private readonly Dictionary<int, int> _copiedFrom = [];

    /// <summary>For each instruction after a condition that said no, what was asked, and where the condition ends. The exception goes on to what is asked after it.</summary>
    private readonly Dictionary<int, (Handled Asked, int End)> _saidNo = [];

    /// <summary>The instruction that is followed, and what everything was before it. Null in a method that catches nothing.</summary>
    private (CilInstruction Instruction, CodeState State)? _before;

    /// <summary>The exceptions that are caught, by the names of their types. Which of two with one type it is, nothing in a model can ask.</summary>
    private readonly Dictionary<string, ModelValue> _caught = [];

    /// <summary>A method with more copies than that is no calculation.</summary>
    private const int MostInstructions = 20_000;

    private int OriginOf(int offset)
    {
        int from = _copiedFrom.GetValueOrDefault(offset, offset);
        return _saidNo.TryGetValue(from, out (Handled Asked, int End) no) ? no.End : from;
    }

    // ---- the blocks of the code -----------------------------------------------------------

    /// <summary>
    /// Reads which parts of the code are in a <c>try</c>. A <c>finally</c> that gives an enumerator of a list back does nothing, so an exception goes on as if it were not there, and so does the
    /// way that leaves the block.
    /// </summary>
    private void ReadRegions(MethodBodyBlock body, List<CilInstruction> code)
    {
        if (body.ExceptionRegions.Length == 0) return;
        int count = code.Count, end = code[^1].Next;
        HashSet<int> starts = [.. code.Select(static i => i.Offset), end];
        var last = new List<ExceptionRegion>();
        ILookup<ExceptionRegion, int> thrownAgain = ThrownAgain(body, code);
        foreach (ExceptionRegion region in body.ExceptionRegions)
        {
            CilInstruction handler = code.Find(i => i.Offset == region.HandlerOffset);
            int tryEnd = region.TryOffset + region.TryLength, handlerEnd = region.HandlerOffset + region.HandlerLength;
            int local = region.Kind == ExceptionRegionKind.Finally ? EnumeratorIn(code.Where(i => i.Offset >= region.HandlerOffset && i.Offset < handlerEnd)) : -1;
            if (local >= 0)
            {
                _regions.Add((region.TryOffset, tryEnd, local));
                continue;
            }
            if (region.TryLength <= 0 || region.HandlerLength <= 0 || !starts.IsSupersetOf([region.TryOffset, tryEnd, region.HandlerOffset, handlerEnd])) throw Refuse("a damaged try block", handler);
            RequireOneWayIn(region.HandlerOffset, handlerEnd, [.. code.Take(count)], handler);
            RequireDepths([.. code.Take(count).Where(i => i.Offset >= region.HandlerOffset && i.Offset < handlerEnd)], region.Kind == ExceptionRegionKind.Finally ? 0 : 1, handler);
            switch (region.Kind)
            {
                case ExceptionRegionKind.Catch:
                    int entry = thrownAgain[region].Any() ? PutAside(region.HandlerOffset, region.HandlerOffset, thrownAgain[region]).Entry : region.HandlerOffset;
                    _handled.Add(new Handled(region.TryOffset, tryEnd, entry, HandlerKind.Catch, CaughtType(region.CatchType, handler)));
                    break;
                case ExceptionRegionKind.Filter:
                    if (!starts.Contains(region.FilterOffset)) throw Refuse("a damaged try block", handler);
                    AddCondition(region, tryEnd, handler);
                    break;
                case ExceptionRegionKind.Finally:
                    if (body.ExceptionRegions.Any(r => r.TryOffset >= region.HandlerOffset && r.TryOffset < handlerEnd)) throw Refuse("a try block in a finally block", handler);
                    last.Add(region);
                    _handled.Add(new Handled(region.TryOffset, tryEnd, Copy(region, static i => i with { Operation = ILOpCode.Throw, Operand = 0 }), HandlerKind.Finally, null));
                    break;
                default:
                    throw Refuse("a try block", handler);
            }
        }

        // A way out of a block goes through every finally between it and its aim, the inner one first.
        var made = new Dictionary<(ExceptionRegion, int), int>();
        for (int i = 0; i < count; i++)
        {
            CilInstruction leave = code[i];
            if (leave.Operation is not (ILOpCode.Leave or ILOpCode.Leave_s)) continue;
            int aim = PastNothing((int)leave.Operand);
            ExceptionRegion[] left = [.. last.Where(r => IsIn(leave.Offset, r) && !IsIn((int)leave.Operand, r))];
            if (left.Length == 0) continue;
            foreach (ExceptionRegion region in left.Reverse())
            {
                if (!made.TryGetValue((region, aim), out int copy))
                {
                    int then = aim;
                    made.Add((region, aim), copy = Copy(region, i => i with { Operation = ILOpCode.Leave, Operand = then }));
                }
                aim = copy;
            }
            code[i] = leave with { Operand = aim };
        }

        // Code that is written here, behind all other code. It stands for what is at an offset.
        int Write(int origin, params ReadOnlySpan<(ILOpCode Operation, long Operand)> written)
        {
            int first = code[^1].Next;
            foreach ((ILOpCode operation, long operand) in written)
            {
                int at = code[^1].Next;
                code.Add(new CilInstruction(at, at + 1, operation, operand, []));
                if (origin >= 0) _copiedFrom.Add(at, origin);
            }
            return first;
        }

        // Before a condition or a block with throw; the exception is put into a new variable. That cannot fail, so it stands for the beginning of the block, also before a condition.
        (int Entry, int Variable) PutAside(int into, int block, IEnumerable<int> again)
        {
            int variable = _localTypes.Length;
            _localTypes = [.. _localTypes, TypeOfExceptions()];
            foreach (int offset in again)
            {
                int thrown = Write(offset, (ILOpCode.Ldloc, variable), (ILOpCode.Throw, 0));
                Replace(offset, ILOpCode.Br, thrown);
            }
            return (Write(block, (ILOpCode.Dup, 0), (ILOpCode.Stloc, variable), (ILOpCode.Br, into)), variable);
        }

        void Replace(int offset, ILOpCode operation, int operand)
        {
            int at = code.FindIndex(i => i.Offset == offset);
            code[at] = code[at] with { Operation = operation, Operand = operand };
        }

        void AddCondition(ExceptionRegion region, int tryEnd, CilInstruction handler)
        {
            CilInstruction[] condition = [.. code.Take(count).Where(i => i.Offset >= region.FilterOffset && i.Offset < region.HandlerOffset)];
            RequireCondition(body, region, [.. code.Take(count)], condition, handler);
            int end = condition[^1].Offset;
            (int entry, int variable) = PutAside(region.FilterOffset, region.HandlerOffset, thrownAgain[region]);
            var asked = new Handled(region.TryOffset, tryEnd, entry, HandlerKind.Condition, AskedType(condition, handler));
            _handled.Add(asked);

            int no = Write(-1, (ILOpCode.Ldloc, variable), (ILOpCode.Throw, 0));
            _saidNo.Add(no, (asked, end));
            _saidNo.Add(no + 1, (asked, end));
            int answer = Write(end, (ILOpCode.Brfalse, no));
            Write(region.HandlerOffset, (ILOpCode.Ldloc, variable), (ILOpCode.Br, region.HandlerOffset));
            Replace(end, ILOpCode.Br, answer);
            // There is no try block in a condition, so this one is asked first.
            _handled.Insert(0, new Handled(region.FilterOffset, region.HandlerOffset, Write(region.HandlerOffset, (ILOpCode.Pop, 0), (ILOpCode.Br, no)), HandlerKind.FailedCondition, null));
        }

        // Without optimization a way out first leads to a jump to where it goes on.
        int PastNothing(int target)
        {
            for (int most = count; most > 0 && code.FindIndex(i => i.Offset == target) is >= 0 and var at && code[at].Operation is ILOpCode.Nop or ILOpCode.Br or ILOpCode.Br_s; most--)
                target = code[at].Operation == ILOpCode.Nop ? code[at].Next : (int)code[at].Operand;
            return target;
        }

        static bool IsIn(int offset, ExceptionRegion region) => offset >= region.TryOffset && offset < region.TryOffset + region.TryLength;

        // The copy stands behind all other code.
        int Copy(ExceptionRegion region, Func<CilInstruction, CilInstruction> atEnd)
        {
            int from = region.HandlerOffset, to = from + region.HandlerLength, by = code[^1].Next - from;
            foreach (CilInstruction instruction in code.Take(count).Where(i => i.Offset >= from && i.Offset < to).ToArray())
            {
                CilInstruction copy = instruction with { Offset = instruction.Offset + by, Next = instruction.Next + by, Targets = [.. instruction.Targets.Select(Moved)] };
                if (instruction.IsBranch) copy = copy with { Operand = Moved((int)instruction.Operand) };
                if (instruction.Operation == ILOpCode.Endfinally) copy = atEnd(copy);
                _copiedFrom.Add(copy.Offset, instruction.Offset);
                code.Add(copy);
            }
            if (code.Count > MostInstructions) throw Refuse("a try block with so many ways out of it");
            return from + by;

            int Moved(int target) => target >= from && target < to ? target + by : throw Refuse("a jump out of a finally block", code.Find(i => i.Offset == from));
        }
    }

    /// <summary>For each block that catches, where <c>throw;</c> stands in it, and not in a block that is in it.</summary>
    private ILookup<ExceptionRegion, int> ThrownAgain(MethodBodyBlock body, List<CilInstruction> code)
    {
        var found = new List<(ExceptionRegion Region, int Offset)>();
        foreach (CilInstruction instruction in code)
        {
            if (instruction.Operation != ILOpCode.Rethrow) continue;
            ExceptionRegion[] around = [.. body.ExceptionRegions.Where(r => instruction.Offset >= r.HandlerOffset && instruction.Offset < r.HandlerOffset + r.HandlerLength).OrderBy(static r => r.HandlerLength)];
            if (around is not [{ Kind: ExceptionRegionKind.Catch or ExceptionRegionKind.Filter } nearest, ..]) throw Refuse("the instruction rethrow outside of a catch block", instruction);
            RequireOneWayIn(nearest.HandlerOffset, nearest.HandlerOffset + nearest.HandlerLength, code, instruction);
            found.Add((nearest, instruction.Offset));
        }
        return found.ToLookup(static f => f.Region, static f => f.Offset);
    }

    /// <summary>
    /// .NET reads a block that handles an exception also when none ever comes to it, and runs nothing of the method when an instruction in it takes more from the stack than there is, or when two ways to one place bring a
    /// different number of values.
    /// </summary>
    /// <param name="block">Its instructions.</param>
    /// <param name="depth">How many values there are at its beginning: the exception, or nothing.</param>
    /// <param name="handler">The first of them.</param>
    private void RequireDepths(CilInstruction[] block, int depth, CilInstruction handler)
    {
        const string Damaged = "a damaged block for an exception";
        Dictionary<int, CilInstruction> at = block.ToDictionary(static i => i.Offset);
        var depths = new Dictionary<int, int> { [handler.Offset] = depth };
        var open = new Stack<int>([handler.Offset]);
        while (open.TryPop(out int offset))
        {
            // What a call through a pointer takes, only its signature says. No model has one.
            if (!at.TryGetValue(offset, out CilInstruction instruction) || instruction.Operation == ILOpCode.Calli) continue;
            if (instruction.Operation is ILOpCode.Ret or ILOpCode.Jmp or ILOpCode.Endfilter) throw Refuse(Damaged, handler);
            (int takes, int puts) = CilStack.Of(_assembly, instruction);
            if (takes > depths[offset]) throw Refuse(Damaged, handler);
            int after = instruction.Operation is ILOpCode.Leave or ILOpCode.Leave_s ? 0 : depths[offset] - takes + puts;
            foreach (int next in (IEnumerable<int>)[.. instruction.IsBranch ? [(int)instruction.Operand] : instruction.Targets, .. instruction.FallsThrough ? [instruction.Next] : Array.Empty<int>()])
            {
                if (depths.TryAdd(next, after)) open.Push(next);
                else if (depths[next] != after) throw Refuse(Damaged, handler);
            }
        }
    }

    /// <summary>C# has no other way into a block that handles an exception, or into its condition, than an exception. .NET takes the code for damaged when another one leads there.</summary>
    private void RequireOneWayIn(int first, int end, List<CilInstruction> code, CilInstruction handler)
    {
        foreach (CilInstruction instruction in code)
        {
            if (instruction.Offset >= first && instruction.Offset < end) continue;
            if ((instruction.IsBranch && IsWithin(instruction.Operand)) || instruction.Targets.Any(t => IsWithin(t)) || (instruction.FallsThrough && instruction.Next == first)) throw Refuse("a jump into a block for an exception", handler);
        }

        bool IsWithin(long offset) => offset >= first && offset < end;
    }

    /// <summary>
    /// A condition ends with its last instruction and says 0 or 1 there: a comparison or one of these numbers stands before each way to it. What the runtime does with another number, no rule says. C# writes nothing else.
    /// </summary>
    private void RequireCondition(MethodBodyBlock body, ExceptionRegion region, List<CilInstruction> code, CilInstruction[] condition, CilInstruction handler)
    {
        const string Damaged = "a damaged condition of a catch block";
        if (condition is not [var first, .., { Operation: ILOpCode.Endfilter } last]) throw Refuse(Damaged, handler);
        if (body.ExceptionRegions.Any(r => IsWithin(r.TryOffset) || IsWithin(r.HandlerOffset))) throw Refuse(Damaged, handler);
        RequireOneWayIn(first.Offset, handler.Offset, code, handler);
        RequireOneWayIn(handler.Offset, handler.Offset + region.HandlerLength, code, handler);
        var entered = new HashSet<int>(condition.SelectMany(static i => i.IsBranch ? [(int)i.Operand] : i.Targets));
        if (!entered.All(t => IsWithin(t))) throw Refuse(Damaged, handler);
        for (int i = 0; i < condition.Length; i++)
        {
            CilInstruction instruction = condition[i];
            if (instruction.Operation is ILOpCode.Ret or ILOpCode.Jmp or ILOpCode.Rethrow or ILOpCode.Leave or ILOpCode.Leave_s or ILOpCode.Endfinally || (instruction.Operation == ILOpCode.Endfilter && instruction.Offset != last.Offset)) throw Refuse(Damaged, handler);
            bool isLast = instruction.Offset == last.Offset;
            if (instruction.Targets.Contains(last.Offset)) throw Refuse(Damaged, handler);
            if (!isLast && !(instruction.IsBranch && instruction.Operand == last.Offset)) continue;
            // What a jump to the end brings along was put on the stack right before it.
            if (!isLast && (instruction.Operation is not (ILOpCode.Br or ILOpCode.Br_s) || entered.Contains(instruction.Offset))) throw Refuse(Damaged, handler);
            if (i == 0 || (condition[i - 1].FallsThrough && !SaysYesOrNo(condition[i - 1].Operation))) throw Refuse(Damaged, handler);
        }
        // .NET reads a condition also when no exception ever comes to it, and runs nothing of the method when there is anything but the answer at its end, or less on the stack than an instruction takes.
        var depths = new Dictionary<int, int> { [first.Offset] = 1 };
        foreach (CilInstruction instruction in condition)
        {
            if (!depths.TryGetValue(instruction.Offset, out int depth)) continue;
            (int takes, int puts) = CilStack.Of(_assembly, instruction);
            if (takes > depth || (instruction.Offset == last.Offset && depth != 1)) throw Refuse(Damaged, handler);
            foreach (int next in (IEnumerable<int>)[.. instruction.IsBranch ? [(int)instruction.Operand] : instruction.Targets, .. instruction.FallsThrough ? [instruction.Next] : Array.Empty<int>()])
                if (depths.TryGetValue(next, out int known) ? known != depth - takes + puts : next <= instruction.Offset || !depths.TryAdd(next, depth - takes + puts)) throw Refuse(Damaged, handler);
        }

        bool IsWithin(int offset) => offset >= first.Offset && offset < handler.Offset;

        static bool SaysYesOrNo(ILOpCode operation) => operation is ILOpCode.Ceq or ILOpCode.Cgt or ILOpCode.Cgt_un or ILOpCode.Clt or ILOpCode.Clt_un or ILOpCode.Ldc_i4_0 or ILOpCode.Ldc_i4_1;
    }

    /// <summary>
    /// The type before <c>when</c>. C# has it in the condition: <c>isinst</c>, and for another type 0 and out. Null when the condition does not begin that way, and is asked about every exception.
    /// </summary>
    private (CodeAssembly, TypeDefinitionHandle)? AskedType(CilInstruction[] condition, CilInstruction handler)
        => condition is [{ Operation: ILOpCode.Isinst } asks, { Operation: ILOpCode.Dup }, { Operation: ILOpCode.Brtrue or ILOpCode.Brtrue_s } passes, { Operation: ILOpCode.Pop }, { Operation: ILOpCode.Ldc_i4_0 }, { Operation: ILOpCode.Br or ILOpCode.Br_s } ends, var next, ..]
            && passes.Operand == next.Offset && ends.Operand == condition[^1].Offset ? CaughtType(CilStack.TokenOf(asks), handler) : null;

    private CilType TypeOfExceptions()
    {
        CodeAssembly core = _assembly.Library.Load("System.Private.CoreLib");
        return core.TryFindType("System.Exception", out TypeDefinitionHandle type) ? new CilType(CilTypeKind.Named, "System.Exception") { Assembly = core, Handle = type } : throw Refuse("a .NET without exceptions");
    }

    private (CodeAssembly, TypeDefinitionHandle) CaughtType(EntityHandle type, CilInstruction handler)
    {
        if (type.Kind is not (HandleKind.TypeDefinition or HandleKind.TypeReference)) throw Refuse("a catch block for a generic type", handler);
        try
        {
            (CodeAssembly assembly, TypeDefinitionHandle found) = _assembly.Resolve(type);
            // Whether an exception is of an interface, its base classes do not say. In C# there is always a class here.
            if ((assembly.Metadata.GetTypeDefinition(found).Attributes & TypeAttributes.Interface) != 0) throw Refuse("a catch block for an interface", handler);
            return (assembly, found);
        }
        catch (NotModeledException problem)
        {
            throw Refuse(problem.Construct, handler);
        }
    }

    /// <summary>The first instructions of all blocks to which an exception can lead from an instruction.</summary>
    private int[] HandlersOf(int offset) => [.. HandledAt(offset).Select(static h => h.Handler)];

    private IEnumerable<Handled> HandledAt(int offset)
    {
        int from = _copiedFrom.GetValueOrDefault(offset, offset);
        return _saidNo.TryGetValue(from, out (Handled Asked, int End) no)
            ? _handled.SkipWhile(h => h != no.Asked).Skip(1).Where(h => h.First <= no.Asked.First && h.End >= no.Asked.End)
            : _handled.Where(h => from >= h.First && from < h.End);
    }

    // ---- which block catches what ---------------------------------------------------------

    /// <summary>Where an exception of an instruction goes on, or null when it ends the method.</summary>
    /// <remarks>
    /// .NET first asks from inside to outside who catches the exception, and only then runs each <c>finally</c> up to there. So a condition runs before a <c>finally</c> that stands inside, and here it would run after it.
    /// </remarks>
    private Handled? HandlerOf(string exception, CilInstruction instruction, (CodeAssembly Assembly, TypeDefinitionHandle Type)? knownType = null)
    {
        Handled? first = null;
        foreach (Handled handled in HandledAt(instruction.Offset))
        {
            if (handled.Type is { } caught && !IsOrDerivesFrom(exception, caught, instruction, knownType)) continue;
            if (first is not null && handled.Kind == HandlerKind.Condition) throw Refuse("a condition of a catch block that is asked before a finally block runs", instruction);
            first ??= handled;
            if (handled.Kind != HandlerKind.Finally) return first;
        }
        return first;
    }

    private bool IsOrDerivesFrom(string exception, (CodeAssembly Assembly, TypeDefinitionHandle Type) wanted, CilInstruction instruction, (CodeAssembly Assembly, TypeDefinitionHandle Type)? knownType = null)
    {
        CodeAssembly from;
        TypeDefinitionHandle type;
        if (knownType is { } known)
        {
            (from, type) = known;
        }
        else if (_exceptionTypes.TryGetValue(exception, out (CodeAssembly Assembly, TypeDefinitionHandle Type) seen))
        {
            (from, type) = seen;
        }
        else
        {
            from = _assembly.Library.Load("System.Private.CoreLib");
            if (!from.TryFindType(exception, out type)) throw Refuse("an exception of a type that is not known in a try block", instruction);
        }
        while (true)
        {
            if ((from, type) == wanted) return true;
            EntityHandle below = from.Metadata.GetTypeDefinition(type).BaseType;
            if (below.IsNil) return false;
            (from, type) = from.Resolve(below);
        }
    }

    /// <summary>An exception at the instruction that is followed: the way goes on where it is caught, or ends the method.</summary>
    /// <param name="exception">The full name of its type.</param>
    /// <param name="place">Where this way goes on. The steps above it have to be written.</param>
    /// <param name="knownType">The resolved type of the exception when it may come from outside the core library.</param>
    private void Raise(string exception, StepPlace place, (CodeAssembly Assembly, TypeDefinitionHandle Type)? knownType = null)
    {
        if (knownType is { } type) NameException(exception, type);
        else if (_exceptionTypes.TryGetValue(exception, out (CodeAssembly Assembly, TypeDefinitionHandle Type) seen)) knownType = seen;
        if (_before is not var (instruction, before) || HandlerOf(exception, instruction, knownType) is not { Handler: var handler, Kind: var kind })
        {
            place.Step = new ThrowStep(exception, knownType);
            return;
        }
        CodeState state = before.Copy();
        state.ClearStack();
        state.ClearLocalEffects();
        LeaveRegions(instruction with { Operand = handler }, state);
        int block = _blocks.BlockAt(handler);
        // Most blocks do not look at the exception. Then all that are caught there are one.
        bool isUnused = kind is HandlerKind.Catch or HandlerKind.FailedCondition && _blocks.Instructions(block).FirstOrDefault(static i => i.Operation != ILOpCode.Nop).Operation == ILOpCode.Pop;
        string name = isUnused ? "System.Exception" : exception;
        if (!_caught.TryGetValue(name, out ModelValue? caught))
            _caught.Add(name, caught = MakeExceptionValue(name, isUnused ? null : knownType));
        Push(state, caught);
        // In a copy of a finally block it stays there until the end.
        if (kind == HandlerKind.Finally) state.KeptBelow = 1;
        Jump(place, block, state);
    }

    /// <summary>
    /// Which exceptions, arrays, objects, places and delegates a state has, and where it has null in place of one. Two ways with different ones are followed one after the other, since what comes then
    /// depends on which it is.
    /// </summary>
    private string WhatKeepsApart(CodeState state, int target)
    {
        int variables = state.Arguments.Length + state.Locals.Length;
        return string.Join(' ', state.Arguments.Concat(state.Locals).Concat(state.Stack).Select((v, i) => v is null ? null
            : v.Type.Kind == ModelTypeKind.Exception ? $"{i} {v.Type.Name}" : v == _null && (i >= variables || _blocks.IsLive(target, i)) ? $"{i} null"
            : IsOneOfMany(v) ? $"{i} {v.Id}" : null).OfType<string>());
    }

    /// <summary>What a variable of Lean cannot be, and what is known on each way: to which place a reference leads, or which method a delegate has.</summary>
    private static bool IsOneOfMany(ModelValue value) => value.Type == ModelType.Address || IsFunction(value);

    /// <summary>With every choice that is still open, the ways to follow can be twice as many. Where each way ends at once, or knows its answer, there is nothing to follow twice.</summary>
    private void RequireFewChoices(int target, List<StepPlace> places)
    {
        const int Most = 16;
        if (places.Count <= Most || IsPlainEnd(target, places[0].Root)) return;
        ModelValue[][] chosen = [.. places.Where(p => _blocks.BeginsLoop(target) || !KnowsItsWay(target, p)).Select(static p => ((JumpStep)p.Step).State).Select(static s => s.Arguments.Concat(s.Locals).Concat(s.Stack).OfType<ModelValue>().Where(IsOneOfMany).ToArray())];
        if (chosen.DistinctBy(static c => string.Join(' ', c.Select(static v => v.Id))).Count() > Most) throw Refuse(ChoiceOf(chosen.SelectMany(static c => c).First()));
    }

    // ---- what a model does not say --------------------------------------------------------

    /// <summary>What a called method changed before it failed is not in its model, and neither is, for the block that catches it, which exception it was.</summary>
    private void RequireNothingCaught(IEnumerable<string> thrown, CilInstruction instruction)
        => RequireNothingCaught(thrown.Select(static name => (name, ((CodeAssembly, TypeDefinitionHandle)?)null)), instruction);

    private void RequireNothingCaught(IEnumerable<(string Name, (CodeAssembly Assembly, TypeDefinitionHandle Type)? Type)> thrown, CilInstruction instruction)
    {
        if (_before is null) return;
        foreach ((string exception, (CodeAssembly Assembly, TypeDefinitionHandle Type)? type) in thrown)
            if (HandlerOf(exception, instruction, type) is not null) throw Refuse("a call that can fail in a try block", instruction);
    }

    /// <summary>The exceptions with which a model can end.</summary>
    private HashSet<(string Name, (CodeAssembly Assembly, TypeDefinitionHandle Type)? Type)> ThrownBy(MethodModel model)
    {
        var thrown = new HashSet<(string Name, (CodeAssembly Assembly, TypeDefinitionHandle Type)? Type)>();
        foreach (MethodModel called in WithCallees(model))
        {
            foreach (StepPlace place in EveryPlace(called.Root))
            {
                if (place.Step is ThrowStep end)
                {
                    if (!end.IsAskedBefore) thrown.Add((end.Exception, end.Type ?? TryGetExceptionType(called, end.Exception)));
                }
                else if (place.Step is CallStep { Function: not null })
                    foreach (string name in OfCalculations) thrown.Add((name, null));
            }
        }
        return thrown;
    }

    /// <summary>Whether calling this method may never finish, because it or a callee has a loop or calls itself.</summary>
    private bool MayNotEnd(MethodModel model)
    {
        foreach (MethodModel called in WithCallees(model))
            foreach (StepPlace place in EveryPlace(called.Root))
                if (place.Step is LoopStep || IsOfItself(place.Step, called.Method))
                    return true;
        return false;
    }

    /// <summary>Whether calling this method may throw, write to state, or fail to end.</summary>
    private bool HasEffect(MethodModel model, bool isNew = false)
        => (isNew ? model.Written.Any(static p => p != 0) || model.WrittenPlaces.Any(static p => p.Parameter != 0)
            : model.Written.Count > 0 || model.WrittenPlaces.Count > 0)
            || ThrownBy(model).Count > 0 || MayNotEnd(model);

    /// <summary>With what a calculation with <c>decimal</c>, or a rounding, can fail.</summary>
    private static readonly string[] OfCalculations = ["System.OverflowException", "System.DivideByZeroException", "System.ArgumentOutOfRangeException", "System.ArgumentException"];

    private List<MethodModel> WithCallees(MethodModel model)
    {
        var all = new List<MethodModel> { model };
        var seen = new HashSet<CilMethod> { model.Method };
        for (int i = 0; i < all.Count; i++)
            foreach (CilMethod callee in CodeModels.CalledBy(all[i].Root))
                if (seen.Add(callee)) all.Add(_models(callee));
        return all;
    }

    /// <summary>Whether everything that was made until now is short, or no longer than something that is there. See <see cref="MethodModel.MakesNoLonger"/>.</summary>
    private bool _makesNoLonger = true;

    /// <summary>
    /// The texts and objects of which a model knows nothing. A model does not tell them apart, but each of these values says how many characters the text has at most. Nobody gets one without saying that, and
    /// whoever has no reason says that it can be of any length. So a place that makes one and is not looked at is refused, and not wrong.
    /// </summary>
    private sealed class UnknownTexts(ModelValues values)
    {
        private readonly Dictionary<int, ModelValue> _ofLength = [];
        private readonly Dictionary<ModelValue, int> _most = [];

        /// <summary>One with at most so many characters.</summary>
        public ModelValue Of(long most)
        {
            int length = (int)Math.Min(most, Long);
            if (_ofLength.TryGetValue(length, out ModelValue? known)) return known;
            ModelValue value = values.Variable(ModelType.Opaque, null);
            _ofLength.Add(length, value);
            _most.Add(value, length);
            return value;
        }

        /// <summary>One that can have any length, or is no text at all.</summary>
        public ModelValue OfAnyLength() => Of(Long);

        /// <summary>How many characters it has at most. Null when a value is none of these.</summary>
        public int? MostOf(ModelValue value) => _most.TryGetValue(value, out int most) ? most : null;
    }

    private readonly UnknownTexts _unknown;

    /// <summary>
    /// What a number or a date has at most, in every culture as .NET makes it and with every format that is accepted, and also a message of .NET itself. The longest that was found is a <c>double</c> with 568 characters, over 907
    /// cultures, and a message with 704, over 8,511 of them.
    /// </summary>
    internal const int MostOfNumber = 1024;

    /// <summary>How often a message of .NET has one place for a value at most. It was 4 in those.</summary>
    internal const int MostPlacesInMessage = 16;

    private const int Long = MostInShort + 1;

    private const string AnyLength = "a new array of any length where the end of the memory is caught";
    private const string AnyText = "a new text of any length where the end of the memory is caught";

    /// <summary>
    /// The end of the memory is not in a model. Where nobody catches it, it ends the call. But a method that catches it goes on, and an array or text that is too long for .NET is enough for that. So each place that
    /// makes one says here whether there is room for it, and a caller that catches the end of the memory asks for it, too.
    /// </summary>
    /// <param name="fits">Whether it is short, or no longer than something that is there.</param>
    /// <param name="construct">What is made.</param>
    /// <param name="instruction">The instruction that makes it.</param>
    private void RequireRoom(bool fits, string construct, CilInstruction instruction)
    {
        _isAskedForRoom = true;
        if (fits) return;
        _makesNoLonger = false;
        if (CatchesEndOfMemory(instruction)) throw Refuse(construct, instruction);
    }

    /// <summary>Whether the instruction that is followed has asked for room, or has said that it needs none to speak of.</summary>
    private bool _isAskedForRoom;

    /// <summary>Says that an instruction makes nothing that .NET could have no room for by its length alone: it has a size of its own, or is no longer than something that is there.</summary>
    private void NeedsNoRoom() => _isAskedForRoom = true;

    /// <summary>
    /// The net below all that: whatever a constructor or a call gives has to be no longer than something that is there, or it was asked for. So one that somebody adds and that asks for nothing is refused, and not
    /// wrong.
    /// </summary>
    private void RequireAsked(CodeState state, CilInstruction instruction)
    {
        if (_isAskedForRoom || state.Stack.Count == 0) return;
        ModelValue made = state.Stack[^1];
        if (made.Place is { } place && (made.Type != ModelType.Address || state.Variable(place.Variable) is null)) return;
        if (made.Place is { } at) made = _values.At(state.Variable(at.Variable)!, at.Path.AsSpan());
        if (made.Type.Kind == ModelTypeKind.Array || IsCharacters(made)) RequireRoom(HasFew(made) || IsOfOneArray(made, isThere: false), AnyLength, instruction);
    }

    /// <summary>
    /// Whether these are the elements of one array, list or text that is there, or some of them in a row, so that there are no more than .NET allows. A span or a memory that the method was given, or got from somewhere, can show what is no
    /// array, and have more elements than any array: its <c>ToArray</c> ends with an <c>OutOfMemoryException</c>. So a parameter, a field or an element has to be a text, or the code has to say that it is an array or a list.
    /// </summary>
    /// <param name="value">The elements.</param>
    /// <param name="isThere">Whether a variable, a span or a memory had them before. Then those of two texts one behind the other are a text or list that .NET has made. Otherwise this may be what makes it.</param>
    private bool IsOfOneArray(ModelValue value, bool isThere) => value.Operation switch
    {
        ModelOperation.Variable or ModelOperation.Part or ModelOperation.Element => value.Type == ModelType.Characters || (TypeInCode(value) is { } type && (type.Kind == CilTypeKind.Array || CodeTypes.ElementOfList(type) is not null)),
        ModelOperation.Constant => true,
        ModelOperation.Content or ModelOperation.Units or ModelOperation.TextOf or ModelOperation.SetElement or ModelOperation.Fill or ModelOperation.Reverse => IsOfOneArray(value.Arguments[0], isThere),
        ModelOperation.Append or ModelOperation.Push => isThere,
        ModelOperation.Select => IsOfOneArray(value.Arguments[1], isThere) && IsOfOneArray(value.Arguments[2], isThere),
        ModelOperation.Copy => value.Arguments is [var from, _, { Operation: ModelOperation.NewArray } made, { IsLiteral: true, Literal: var at }, var many] && at == 0 && made.Arguments[0] == many && IsOfOneArray(from, isThere),
        _ => false,
    };

    /// <summary>The type that the code gives to a parameter, to a field of something, or to an element of an array or a list. For everything else nobody has said it.</summary>
    private CilType? TypeInCode(ModelValue value) => value.Operation switch
    {
        ModelOperation.Variable => _parameterOf.TryGetValue(value, out int number) ? _parameters[number].Type : null,
        ModelOperation.Part => value.Arguments[0].Type.Record is not null ? value.Arguments[0].Type.Parts[(int)value.Literal].Code : null,
        ModelOperation.Element => TypeInCode(value.Arguments[0]) is { } all ? all.Kind == CilTypeKind.Array ? all.Element : CodeTypes.ElementOfList(all) ?? CodeTypes.ElementShown(all) : null,
        ModelOperation.Content or ModelOperation.SetElement or ModelOperation.Reverse => TypeInCode(value.Arguments[0]),
        _ => null,
    };

    private void RequireRoom(MethodModel model, CilInstruction instruction)
        => RequireRoom(model.MakesNoLonger, "a call that makes a text or an array of any length where the end of the memory is caught", instruction);

    /// <summary>The same for a list or dictionary that got more, and now has this.</summary>
    private void RequireRoomForMore(ModelValue content, CilInstruction instruction) => RequireRoom(HasFew(content), "a list of any length that gets longer where the end of the memory is caught", instruction);

    /// <summary>The same for a text with these characters.</summary>
    private void RequireRoomForText(ModelValue units, CilInstruction instruction) => RequireRoom(HasFew(units) || IsOfOneText(units), AnyText, instruction);

    /// <summary>A new text of which a model knows nothing, and that has at most so many characters.</summary>
    private ModelValue NewUnknownText(long most, CilInstruction instruction)
    {
        RequireRoom(most <= MostInShort, AnyText, instruction);
        return _unknown.Of(most);
    }

    /// <summary>How many characters come from one part of such a text: another text, or what .NET writes for a value in an <c>object</c>. Of everything else that is not known.</summary>
    private int MostOfPart(ModelValue part)
        => part == _null ? 0 : IsCharacters(part) ? MostOf(part) : _unknown.MostOf(part)
            ?? (_boxed.TryGetValue(part, out (ModelValue Value, KnownType Type) boxed) ? MostWritten(boxed.Type) : _boxedNullables.TryGetValue(part, out KnownType? nullable) ? MostWritten(nullable) : Long);

    /// <summary>The same where the code says of which type the value is.</summary>
    private int MostOfPart(ModelValue part, CilType type) => MostWritten(type) is <= MostInShort and var most ? most : MostOfPart(part);

    /// <summary>How many characters .NET writes at most for a value of a type: a number or a date, or the names of an enum. For every other type nothing is known.</summary>
    private int MostWritten(CilType type)
    {
        type = SomeOf(type);
        if (IsNumber(type) || type.Is(PrimitiveTypeCode.Boolean) || type.Is(PrimitiveTypeCode.Char) || (Numbers.Contains(type.Text) && IsCoreNamed(type))) return MostOfNumber;
        return KnownType.TryFrom(_assembly, type) is { } known ? MostWritten(known) : Long;
    }

    private static int MostWritten(KnownType type)
    {
        if (type.IsNullable) return type.Arguments is [var inner] ? MostWritten(inner) : Long;
        if (!type.IsEnum) return type.Element is null && type.Assembly is { Name: "System.Private.CoreLib" } home && WrittenShort.Contains(home.NameOf(type.Handle)) ? MostOfNumber : Long;
        // One with flags can have all names in one text.
        MetadataReader metadata = type.Assembly!.Metadata;
        long names = type.Definition.GetFields().Sum(f => metadata.GetString(metadata.GetFieldDefinition(f).Name).Length + 2L);
        return (int)Math.Min(Long, Math.Max(MostOfNumber, names));
    }

    /// <summary>Something is added to an interpolated text. A loop begins without any such text, so one that goes on from round to round can be of any length.</summary>
    private void AddTo(CodeState state, int variable, int most, CilInstruction instruction)
    {
        most = Math.Min(Long, state.Written.GetValueOrDefault(variable, Long) + most);
        state.Written = state.Written.SetItem(variable, most);
        RequireRoom(most <= MostInShort, AnyText, instruction);
    }

    /// <summary>An interpolated text is finished, and becomes one of which nothing is known.</summary>
    private ModelValue Finish(CodeState state, int variable, CilInstruction instruction) => NewUnknownText(state.Written.GetValueOrDefault(variable, Long), instruction);

    /// <summary>Whether these are the characters of one text, or some of them in a row. No text is longer than .NET allows.</summary>
    private static bool IsOfOneText(ModelValue units)
        => units.Operation == ModelOperation.Units || (units is { Operation: ModelOperation.Copy, Arguments: [var from, _, { Operation: ModelOperation.NewArray } made, { IsLiteral: true, Literal: var at }, var many] }
            && at == 0 && made.Arguments[0] == many && IsOfOneText(from));

    private const int MostInShort = 1 << 20;

    /// <summary>With a number that is less than zero nothing is made: that was asked before.</summary>
    private static bool IsShort(ModelValue length) => length is { IsLiteral: true } && (length.Literal <= MostInShort || length.Literal >> (length.Type.Width - 1) != 0);

    /// <summary>Whether the code itself says that an array or a text is short.</summary>
    private bool HasFew(ModelValue value) => MostOf(value) <= MostInShort;

    private readonly Dictionary<ModelValue, int> _most = [];

    /// <summary>How many elements an array can have, or characters a text, and one more than a short one has where the code does not say it.</summary>
    private int MostOf(ModelValue value)
    {
        if (_most.TryGetValue(value, out int known)) return known;
        int most = value.Operation switch
        {
            ModelOperation.EmptyArray => 0,
            ModelOperation.Text => value.Name?.Length ?? 0,
            ModelOperation.Elements => value.Arguments.Count,
            ModelOperation.NewArray when IsShort(value.Arguments[0]) => (int)value.Arguments[0].Literal,
            ModelOperation.Units or ModelOperation.TextOf or ModelOperation.SetElement or ModelOperation.Fill or ModelOperation.Reverse => MostOf(value.Arguments[0]),
            ModelOperation.Push => MostOf(value.Arguments[0]) + 1,
            ModelOperation.Append => MostOf(value.Arguments[0]) + MostOf(value.Arguments[1]),
            ModelOperation.Select => Math.Max(MostOf(value.Arguments[1]), MostOf(value.Arguments[2])),
            // What is copied goes into places that are there.
            ModelOperation.Copy => MostOf(value.Arguments[2]),
            _ => int.MaxValue,
        };
        most = most is >= 0 and <= MostInShort ? most : Long;
        _most.Add(value, most);
        return most;
    }

    private bool CatchesEndOfMemory(CilInstruction instruction)
        => HandledAt(instruction.Offset).Any(h => h.Kind != HandlerKind.Finally && (h.Type is not { } caught || IsOrDerivesFrom("System.OutOfMemoryException", caught, instruction)));
}
