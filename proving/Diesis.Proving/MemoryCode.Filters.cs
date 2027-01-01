// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Collections.Immutable;
using System.Linq;
using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <remarks>
/// .NET asks the condition of a <c>catch (...) when (...)</c> before the <c>finally</c> blocks run that lie between it and the <c>throw</c>. A model comes to it after them. For a condition that only looks at the exception, and at
/// variables that no such block has, that is the same. Any other one may have seen something else, so here nobody knows its answer.
/// </remarks>
internal sealed partial class MemoryCode
{
    /// <summary>Puts 1 or 0 on the stack for the condition of a <c>catch</c>, and nobody knows which.</summary>
    public const long AnswerOfCondition = -15;

    /// <summary>The operand with which <c>arglist</c> stands for a value of which nobody knows what it is.</summary>
    public const long AnyValue = 2;

    private const int MostDepthOfCondition = 4;

    /// <summary>Writes a condition of which nobody knows the answer. The variables that it writes to have something that nobody knows either, as the one behind <c>is</c>.</summary>
    private void WriteAnswer(Body body, CilInstruction from, ExceptionRegion region)
    {
        var origin = new CodeOrigin(body.Method, from.Offset);
        // The part begins with the exception, unless that went into its variable, or away.
        if (from.Offset == region.FilterOffset || body.Code.Last(i => i.Offset < from.Offset).Operation is var before && before != ILOpCode.Pop && !IsStore(before)) Write(origin, ILOpCode.Pop, 0);
        foreach (int variable in body.Code.Where(i => i.Offset >= from.Offset && i.Offset < region.HandlerOffset && IsStore(i.Operation))
            .Select(i => CilStack.LocalOf(i) is { } local ? body.Locals + local : body.Arguments + CilStack.ArgumentOf(i)!.Value).Distinct())
        {
            _typesAt.Add(_next, _variables[variable].Type);
            Write(origin, ILOpCode.Arglist, AnyValue);
            Write(origin, ILOpCode.Stloc, variable);
        }
        Write(origin, ILOpCode.Ckfinite, AnswerOfCondition);
    }

    /// <summary>Where the part of a condition begins of which nobody knows what it answers.</summary>
    /// <returns>The offset of its first instruction. It goes on up to the last one of the condition. -1 when all of it is known.</returns>
    private static int UnknownFrom(CilMethod method, List<CilInstruction> code, ImmutableArray<ExceptionRegion> regions, ExceptionRegion region)
    {
        CilInstruction[] condition = [.. code.Where(i => i.Offset >= region.FilterOffset && i.Offset < region.HandlerOffset)];
        if (condition is not [{ Offset: var begin }, .., { Operation: ILOpCode.Endfilter } last] || begin != region.FilterOffset || last.Next != region.HandlerOffset || condition.Count(static i => i.Operation == ILOpCode.Endfilter) != 1)
            throw new NotModeledException("a damaged try block", method.Display, region.FilterOffset);
        NotModeledException refusal = new("a catch with a condition", method.Display, region.FilterOffset);
        if (condition.Any(i => i.Targets.Length > 0 || (i.IsBranch && (i.Operand <= i.Offset || i.Operand > last.Offset)))) throw refusal;
        if (condition[..^1].All(IsKnown)) return -1;
        // C# begins with the question for the class, and with another one the answer is no. Then the exception goes into its variable, or away, or something is asked of it at once.
        int first = condition is [{ Operation: ILOpCode.Isinst }, { Operation: ILOpCode.Dup }, { Operation: ILOpCode.Brtrue or ILOpCode.Brtrue_s } yes, { Operation: ILOpCode.Pop }, { Operation: ILOpCode.Ldc_i4_0 }, { Operation: ILOpCode.Br or ILOpCode.Br_s } no, { } then, ..]
            && yes.Operand == then.Offset && no.Operand == last.Offset ? 6 : 0;
        if (condition[first].Operation == ILOpCode.Pop || (IsStore(condition[first].Operation) && IsKnown(condition[first]))) first++;
        CilInstruction[] rest = condition[first..^1];
        return rest.Length > 0 && rest.Index().All(i => IsStore(i.Item.Operation) ? IsApart(i.Item) : OnlyReads(method, i.Item, 0) || (i.Index > 0 && IsNameOfClass(rest[i.Index - 1], i.Item))) ? rest[0].Offset : throw refusal;

        // What a class of .NET says of itself. Any other object of the type `Type` can be of a class of the program.
        bool IsNameOfClass(CilInstruction before, CilInstruction i)
            => before.Operation is ILOpCode.Call or ILOpCode.Callvirt && i.Operation == ILOpCode.Callvirt && WithType(Named(method, before)) is "System.Object.GetType" or "System.Exception.GetType" && WithType(Named(method, i)) is "System.Reflection.MemberInfo.get_Name" or "System.Type.get_FullName";

        // None of these can throw, and none looks at the memory.
        bool IsKnown(CilInstruction i) => i.Operation is ILOpCode.Nop or ILOpCode.Isinst or ILOpCode.Dup or ILOpCode.Pop or ILOpCode.Ldnull or (>= ILOpCode.Ldc_i4_m1 and <= ILOpCode.Ldc_i8) or ILOpCode.And or ILOpCode.Or or ILOpCode.Xor
            or ILOpCode.Ceq or ILOpCode.Cgt or ILOpCode.Cgt_un or ILOpCode.Clt or ILOpCode.Clt_un || i.IsBranch || IsApart(i);

        // A variable of which no reference is made, and that no `finally` has.
        bool IsApart(CilInstruction i)
        {
            (int? argument, int? local) = (CilStack.ArgumentOf(i), CilStack.LocalOf(i));
            return (argument is not null || local is not null)
                && !code.Exists(j => CilStack.ArgumentOf(j) == argument && CilStack.LocalOf(j) == local && (j.Operation is ILOpCode.Ldarga or ILOpCode.Ldarga_s or ILOpCode.Ldloca or ILOpCode.Ldloca_s || regions.Any(r => IsLast(r, j.Offset))));
        }

        static bool IsLast(ExceptionRegion region, int offset) => region.Kind is ExceptionRegionKind.Finally or ExceptionRegionKind.Fault && offset >= region.HandlerOffset && offset < region.HandlerOffset + region.HandlerLength;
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
