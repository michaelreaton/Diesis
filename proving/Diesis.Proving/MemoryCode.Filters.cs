// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Collections.Immutable;
using System.Linq;
using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <remarks>
/// .NET asks the condition of a <c>catch (...) when (...)</c> before any <c>finally</c> block runs that lies between it and the <c>throw</c>. Where such a block is in the method itself, the condition is written before it, and its answer is
/// kept. Where it can be in a method that is called, it has run when the call comes back with the exception. Then a condition that looks at more than the exception may have seen something else, and nobody knows its answer.
/// </remarks>
internal sealed partial class MemoryCode
{
    /// <summary>When the condition of a <c>catch</c> is asked that looks at more than the exception.</summary>
    private enum Asked
    {
        /// <summary>Now: nothing has run since the exception was thrown.</summary>
        AtOnce,

        /// <summary>In the middle of a call of which nobody knows what it runs, so what this code has done until then decides.</summary>
        Outside,

        /// <summary>In the middle of a call, and a <c>finally</c> in there has run since then.</summary>
        Late,

        /// <summary>Before a <c>finally</c> of the method itself, and a variable has the answer.</summary>
        Before,
    }

    /// <summary>A condition that looks at more than the exception.</summary>
    /// <param name="Unknown">Where the part begins of which nobody knows the answer, when it was asked in the middle of a call. Up to there it only looks at the exception.</param>
    /// <param name="Changes">Whether this part may change something.</param>
    /// <param name="IsFollowed">Whether this part is followed when it is asked at once.</param>
    private sealed record Condition(int Unknown, bool Changes, bool IsFollowed);

    /// <summary>Whether the method has such conditions.</summary>
    private bool _hasConditions;

    /// <summary>Puts 1 or 0 on the stack for the condition of a <c>catch</c>, and nobody knows which.</summary>
    public const long AnswerOfCondition = -15;

    /// <summary>The same where unknown code decides about the answer.</summary>
    public const long AnswerOutside = -21;

    /// <summary>The same for a condition that may also change something. It takes from the stack all that it has in its hands.</summary>
    public const long ConditionThatChanges = -22;

    /// <summary>The types of what such a condition has in its hands.</summary>
    private readonly Dictionary<int, CilType[]> _given = [];

    public CilType[] GivenAt(CilInstruction condition) => _given[condition.Offset];

    /// <summary>The operand with which <c>arglist</c> stands for a value of which nobody knows what it is.</summary>
    public const long AnyValue = 2;

    private const int MostDepthOfCondition = 4;

    /// <summary>Whether the exception of a call finds the memory as it was when it was thrown.</summary>
    private Asked AskedAfter(int offset)
    {
        if (!_hasConditions) return Asked.AtOnce;
        if (_unknown.TryGetValue(offset, out (bool IsOfAnyClass, CilType? On) unknown)) return unknown.IsOfAnyClass ? Asked.Outside : Asked.Late;
        if (_methodsAt.TryGetValue(offset, out CilMethod? called)) return new LastBlocks(_hasMeaning).AreIn(called) ? Asked.Late : Asked.AtOnce;
        return _code.Find(i => i.Offset == offset).Operation == ILOpCode.Calli ? Asked.Outside : Asked.AtOnce;
    }

    private static bool IsLast(ExceptionRegion region) => region.Kind is ExceptionRegionKind.Finally or ExceptionRegionKind.Fault;

    private static bool IsInTry(int offset, ExceptionRegion region) => IsIn(offset, region.TryOffset, region.TryLength);

    /// <summary>Whether a condition has to be asked before a <c>finally</c> block runs.</summary>
    private static bool AsksBefore(Body body, int last) => Enumerable.Range(0, body.Regions.Count).Any(r => body.Conditions[r] is not null && IsInTry(body.Regions[last].HandlerOffset, body.Regions[r]));

    /// <summary>Writes the beginning of a <c>finally</c> block that an exception comes to. The conditions behind it are asked first, each only when none before it takes the exception.</summary>
    private void WriteQuestionsBefore(Body body, int last, Copy copy)
    {
        var origin = new CodeOrigin(body.Method, body.Regions[last].HandlerOffset);
        int exception = body.Exceptions[last];
        var ends = new List<int>();
        foreach (Asked asked in (Asked[])[Asked.AtOnce, Asked.Outside, Asked.Late])
        {
            _place = null;
            copy.Takes.Add((last, asked), _next);
            Write(origin, ILOpCode.Stloc, exception);
            for (int region = 0; region < body.Regions.Count; region++)
            {
                ExceptionRegion of = body.Regions[region];
                if (IsLast(of) || !IsInTry(body.Regions[last].HandlerOffset, of)) continue;
                Write(origin, ILOpCode.Ldloc, exception);
                if (of.Kind == ExceptionRegionKind.Filter)
                {
                    Write(origin, ILOpCode.Stloc, body.Exceptions[region]);
                    WriteCondition(body, region, copy, asked);
                    _place = null;
                    Write(origin, ILOpCode.Stloc, body.Answers[region]);
                    Write(origin, ILOpCode.Ldloc, body.Answers[region]);
                }
                else
                {
                    _typesAt.Add(_next, _variables[body.Exceptions[region]].Type);
                    Write(origin, ILOpCode.Isinst, 0);
                }
                ends.Add(_code.Count);
                Write(origin, ILOpCode.Brtrue, 0);
            }
            ends.Add(_code.Count);
            Write(origin, ILOpCode.Br, 0);
        }
        copy.Takes.Add((last, Asked.Before), _next);
        Write(origin, ILOpCode.Stloc, exception);
        foreach (int jump in ends) _code[jump] = _code[jump] with { Operand = _next };
    }

    /// <summary>Writes the condition of a <c>catch</c>, with where it goes on when the answer is no. Its block has to stand behind it.</summary>
    private void WriteQuestions(Body body, int region, Copy copy)
    {
        var origin = new CodeOrigin(body.Method, body.Regions[region].FilterOffset);
        var holds = new List<int>();
        foreach (Asked asked in Enum.GetValues<Asked>())
        {
            if (asked == Asked.Before && body.Answers[region] < 0) continue;
            _place = null;
            copy.Takes.Add((region, asked), _next);
            Write(origin, ILOpCode.Stloc, body.Exceptions[region]);
            if (asked == Asked.Before) Write(origin, ILOpCode.Ldloc, body.Answers[region]);
            else WriteCondition(body, region, copy, asked);
            _place = null;
            holds.Add(_code.Count);
            Write(origin, ILOpCode.Brtrue, 0);
            // The next `catch` of the same block is asked, and then those around it.
            _place = new Place(copy, body.Regions[region].TryOffset, region + 1, asked);
            ThrowAgain(origin, body.Exceptions[region]);
        }
        foreach (int jump in holds) _code[jump] = _code[jump] with { Operand = _next };
    }

    /// <summary>Writes the code of a condition, which leaves its answer on the stack.</summary>
    private void WriteCondition(Body body, int region, Copy copy, Asked asked)
    {
        ExceptionRegion of = body.Regions[region];
        var origin = new CodeOrigin(body.Method, of.FilterOffset);
        var own = new Copy(copy, region, asked);
        var jumps = new List<(int Index, Copy Copy)>();
        Write(origin, ILOpCode.Ldloc, body.Exceptions[region]);
        WritePart(body, of.FilterOffset, of.HandlerOffset, own, null, jumps, [], []);
        _place = null;
        own.Fails = _next;
        Write(origin, ILOpCode.Pop, 0);
        Write(origin, ILOpCode.Ldc_i4_0, 0);
        foreach (int jump in own.Ends) _code[jump] = _code[jump] with { Operand = _next };
        foreach ((int index, _) in jumps)
        {
            CilInstruction instruction = _code[index];
            _code[index] = instruction with { Operand = instruction.IsBranch ? own.Of((int)instruction.Operand) : instruction.Operand, Targets = [.. instruction.Targets.Select(own.Of)] };
        }
    }

    /// <summary>Writes an answer in the place of the part of a condition that is not followed.</summary>
    /// <returns>False for any other instruction.</returns>
    private bool WriteUnknownPart(Body body, CilInstruction instruction, Copy copy)
    {
        Condition condition = body.Conditions[copy.Region]!;
        if ((copy.Asked == Asked.AtOnce && condition.IsFollowed) || instruction.Offset < condition.Unknown || instruction.Operation == ILOpCode.Endfilter) return false;
        if (instruction.Offset != condition.Unknown) return true;
        copy.At.Add(instruction.Offset, _next);
        WriteAnswer(body, instruction, body.Regions[copy.Region], copy.Asked == Asked.Outside, condition.Changes ? body.Exceptions[copy.Region] : -1);
        return true;
    }

    /// <summary>Writes a condition of which nobody knows the answer. The variables that it writes to have something that nobody knows either, as the one behind <c>is</c>.</summary>
    private void WriteAnswer(Body body, CilInstruction from, ExceptionRegion region, bool isOutside, int exception)
    {
        var origin = new CodeOrigin(body.Method, from.Offset);
        CilInstruction[] part = [.. body.Code.Where(i => i.Offset >= from.Offset && i.Offset < region.HandlerOffset)];
        // The part begins with the exception, unless that went into its variable, or away.
        if (from.Offset == region.FilterOffset || body.Code.Last(i => i.Offset < from.Offset).Operation is var before && before != ILOpCode.Pop && !IsStore(before)) Write(origin, ILOpCode.Pop, 0);
        if (exception >= 0)
        {
            var types = new List<CilType> { _variables[exception].Type };
            Write(origin, ILOpCode.Ldloc, exception);
            foreach ((int variable, bool isPlace) in part.Where(static i => (CilStack.LocalOf(i) ?? CilStack.ArgumentOf(i)) is not null && !IsStore(i.Operation)).Select(i => (Number(i), Renamed(i.Operation) == ILOpCode.Ldloca)).Distinct())
            {
                CilType type = _variables[variable].Type;
                if (isPlace && type.IsPlace) throw new NotModeledException("a reference to a reference", body.Method.Display, from.Offset);
                types.Add(isPlace ? body.Method.Assembly.Types.GetByReferenceType(type) : type);
                Write(origin, isPlace ? ILOpCode.Ldloca : ILOpCode.Ldloc, variable);
            }
            _given.Add(_next, [.. types]);
            Write(origin, ILOpCode.Ckfinite, ConditionThatChanges);
        }
        foreach (int variable in part.Where(static i => IsStore(i.Operation)).Select(Number).Distinct())
        {
            _typesAt.Add(_next, _variables[variable].Type);
            Write(origin, ILOpCode.Arglist, AnyValue);
            Write(origin, ILOpCode.Stloc, variable);
        }
        if (exception < 0) Write(origin, ILOpCode.Ckfinite, isOutside ? AnswerOutside : AnswerOfCondition);

        int Number(CilInstruction i) => CilStack.LocalOf(i) is { } local ? body.Locals + local : body.Arguments + CilStack.ArgumentOf(i)!.Value;
    }

    /// <summary>What is known of the condition of a <c>catch</c> that is asked in the middle of a call.</summary>
    /// <returns>Null when it only looks at the exception, and at variables that no <c>finally</c> has. Then it makes no difference when it is asked.</returns>
    private static Condition? ConditionOf(CilMethod method, List<CilInstruction> code, ImmutableArray<ExceptionRegion> regions, ExceptionRegion region)
    {
        CilInstruction[] condition = [.. code.Where(i => i.Offset >= region.FilterOffset && i.Offset < region.HandlerOffset)];
        if (condition is not [{ Offset: var begin }, .., { Operation: ILOpCode.Endfilter } last] || begin != region.FilterOffset || last.Next != region.HandlerOffset || condition.Count(static i => i.Operation == ILOpCode.Endfilter) != 1)
            throw new NotModeledException("a damaged try block", method.Display, region.FilterOffset);
        if (regions.Any(r => r.TryOffset >= region.FilterOffset && r.TryOffset < region.HandlerOffset) || condition.Any(i => (i.IsBranch && !IsInside(i.Operand)) || i.Targets.Any(t => !IsInside(t))))
            throw new NotModeledException("a damaged try block", method.Display, region.FilterOffset);
        bool isProgram = method.Assembly.Library.IsOfProgram(method.Assembly), goesOn = condition.All(static i => i.Targets.Length == 0 && (!i.IsBranch || i.Operand > i.Offset));
        if (goesOn && condition[..^1].All(i => IsKnown(i) && !IsInLast(i))) return null;
        if (goesOn && condition[..^1].All(IsKnown)) return new Condition(last.Offset, false, true);
        // C# begins with the question for the class, and with another one the answer is no. Then the exception goes into its variable, or away, or something is asked of it at once.
        int first = condition is [{ Operation: ILOpCode.Isinst }, { Operation: ILOpCode.Dup }, { Operation: ILOpCode.Brtrue or ILOpCode.Brtrue_s } yes, { Operation: ILOpCode.Pop }, { Operation: ILOpCode.Ldc_i4_0 }, { Operation: ILOpCode.Br or ILOpCode.Br_s } no, { } then, ..]
            && yes.Operand == then.Offset && no.Operand == last.Offset ? 6 : 0;
        if (condition[first].Operation == ILOpCode.Pop || (IsStore(condition[first].Operation) && IsKnown(condition[first]))) first++;
        CilInstruction[] rest = condition[first..^1];
        bool changes = !goesOn || !rest.Index().All(i => IsStore(i.Item.Operation) ? IsApart(i.Item) : OnlyReads(method, i.Item, 0) || (i.Index > 0 && IsNameOfClass(rest[i.Index - 1], i.Item)));
        if (changes && !isProgram) throw new NotModeledException("a catch with a condition", method.Display, region.FilterOffset);
        return new Condition(rest.Length > 0 ? rest[0].Offset : last.Offset, changes, isProgram);

        bool IsInside(long offset) => offset >= region.FilterOffset && offset <= last.Offset;

        // What a class of .NET says of itself. Any other object of the type `Type` can be of a class of the program.
        bool IsNameOfClass(CilInstruction before, CilInstruction i)
            => before.Operation is ILOpCode.Call or ILOpCode.Callvirt && i.Operation == ILOpCode.Callvirt && WithType(Named(method, before)) is "System.Object.GetType" or "System.Exception.GetType" && WithType(Named(method, i)) is "System.Reflection.MemberInfo.get_Name" or "System.Type.get_FullName";

        // None of these can throw, and none looks at the memory.
        bool IsKnown(CilInstruction i) => i.Operation is ILOpCode.Nop or ILOpCode.Isinst or ILOpCode.Dup or ILOpCode.Pop or ILOpCode.Ldnull or (>= ILOpCode.Ldc_i4_m1 and <= ILOpCode.Ldc_i8) or ILOpCode.And or ILOpCode.Or or ILOpCode.Xor
            or ILOpCode.Ceq or ILOpCode.Cgt or ILOpCode.Cgt_un or ILOpCode.Clt or ILOpCode.Clt_un || i.IsBranch || IsApart(i);

        // A variable of which no reference is made.
        bool IsApart(CilInstruction i) => (CilStack.ArgumentOf(i) ?? CilStack.LocalOf(i)) is not null && !code.Exists(j => IsSame(i, j) && j.Operation is ILOpCode.Ldarga or ILOpCode.Ldarga_s or ILOpCode.Ldloca or ILOpCode.Ldloca_s);

        // A variable that a `finally` has as well.
        bool IsInLast(CilInstruction i) => (CilStack.ArgumentOf(i) ?? CilStack.LocalOf(i)) is not null && code.Exists(j => IsSame(i, j) && regions.Any(r => IsLast(r) && IsIn(j.Offset, r.HandlerOffset, r.HandlerLength)));

        static bool IsSame(CilInstruction one, CilInstruction other) => CilStack.ArgumentOf(one) == CilStack.ArgumentOf(other) && CilStack.LocalOf(one) == CilStack.LocalOf(other);
    }

    private static string WithType(CilMethod method) => $"{method.TypeName}.{method.Name}";

    private static bool IsStore(ILOpCode operation) => operation is ILOpCode.Starg or ILOpCode.Starg_s or ILOpCode.Stloc or ILOpCode.Stloc_s or (>= ILOpCode.Stloc_0 and <= ILOpCode.Stloc_3);

    /// <summary>Methods of .NET that change nothing, as long as they are given texts and types only. In their code is more than can be looked through here.</summary>
    private static readonly HashSet<string> s_onlyRead =
    [
        "System.Object.GetType", "System.Type.GetTypeFromHandle", "System.Type.op_Equality", "System.Type.op_Inequality",
        "System.String.op_Equality", "System.String.op_Inequality", "System.String.Equals", "System.String.Contains", "System.String.IsNullOrEmpty", "System.String.get_Length",
    ];

    /// <summary>Whether an instruction changes nothing that anybody else can see. It may throw: a condition that throws says no.</summary>
    private static bool OnlyReads(CilMethod method, CilInstruction i, int depth)
    {
        if (i.Operation is ILOpCode.Call or ILOpCode.Callvirt)
        {
            CilMethod called = Named(method, i);
            if (s_onlyRead.Contains(WithType(called)) && called.Signature.ParameterTypes.All(static p => p.Is(PrimitiveTypeCode.String) || p.Is(PrimitiveTypeCode.Char) || p.Text is "System.Type" or "System.RuntimeTypeHandle")) return true;
            if (depth == MostDepthOfCondition || called.IsOpen || called.IsIntrinsic || called.IsAbstract || called.Address == 0 || (called.IsVirtual && called.IsOverridable)) return false;
            MethodBodyBlock body = BodyOf(called);
            return body.ExceptionRegions.Length == 0 && CilCode.Read(body.GetILReader(), called.Display).TrueForAll(j => !(j.IsBranch && j.Operand <= j.Offset) && OnlyReads(called, j, depth + 1));
        }
        return i.IsBranch || IsStore(i.Operation) || i.Operation is ILOpCode.Nop or ILOpCode.Ret or ILOpCode.Isinst or ILOpCode.Castclass or ILOpCode.Dup or ILOpCode.Pop or ILOpCode.Ldnull or (>= ILOpCode.Ldc_i4_m1 and <= ILOpCode.Ldc_r8)
            or (>= ILOpCode.Ldarg_0 and <= ILOpCode.Ldloc_3) or ILOpCode.Ldarg_s or ILOpCode.Ldarg or ILOpCode.Ldloc_s or ILOpCode.Ldloc or ILOpCode.Ldstr or ILOpCode.Ldtoken or ILOpCode.Volatile or ILOpCode.Ldfld or ILOpCode.Ldflda or ILOpCode.Ldlen or (>= ILOpCode.Ldelem_i1 and <= ILOpCode.Ldelem_ref) or ILOpCode.Ldelem
            or ILOpCode.Ceq or ILOpCode.Cgt or ILOpCode.Cgt_un or ILOpCode.Clt or ILOpCode.Clt_un or (>= ILOpCode.Add and <= ILOpCode.Not) or (>= ILOpCode.Conv_i1 and <= ILOpCode.Conv_u8);
    }
}
