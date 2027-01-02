// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <summary>Whether a call can still run a <c>finally</c> block after its exception was thrown.</summary>
/// <remarks>
/// .NET asks the conditions of all <c>catch</c> blocks around a <c>throw</c> first, and runs the <c>finally</c> blocks on the way after that. So the condition of a <c>catch</c> around a call sees the memory as the call leaves it only when
/// there is no such block in the method, nor in any that it calls. Of a call that nobody can follow this is not known.
/// </remarks>
internal sealed class LastBlocks(Func<CilMethod, bool> hasMeaning)
{
    /// <summary>A method that calls more than these is taken for one that has such a block. Most of them do.</summary>
    private const int MostMethods = 400;

    private readonly HashSet<CilMethod> _seen = [];
    private readonly Stack<CilMethod> _open = new();

    public bool AreIn(CilMethod method)
    {
        Dictionary<CilMethod, bool> known = method.Assembly.Library.LastBlocks;
        if (known.TryGetValue(method, out bool are)) return are;
        return known[method] = Look(method);
    }

    private bool Look(CilMethod method)
    {
        _open.Push(method);
        try
        {
            while (_open.TryPop(out CilMethod? next))
                if (_seen.Add(next) && (_seen.Count > MostMethods || (hasMeaning(next) ? IsGivenCode(next) : IsIn(next)))) return true;
            return false;
        }
        catch (Exception problem) when (problem is NotModeledException or BadImageFormatException)
        {
            return true;
        }
    }

    /// <summary>What has a meaning of its own may call what it is given.</summary>
    private static bool IsGivenCode(CilMethod method)
        => !MemoryCode.ParametersOf(method).All(static p => p.Type.Kind is CilTypeKind.Primitive or CilTypeKind.Array || p.Type.IsPlace || p.Type.Text.EndsWith('*') || p.Type.Text is "System.Type" or "System.RuntimeType" || CodeTypes.IsStruct(p.Type));

    private bool IsIn(CilMethod method)
    {
        if ((method.Implementation & MethodImplAttributes.Synchronized) != 0) return true;
        MethodBodyBlock body = MemoryCode.BodyOf(method);
        if (body.ExceptionRegions.Any(static r => r.Kind is ExceptionRegionKind.Finally or ExceptionRegionKind.Fault)) return true;
        bool isConstrained = false;
        foreach (CilInstruction instruction in CilCode.Read(body.GetILReader(), method.Display))
        {
            if (instruction.Operation is ILOpCode.Calli or ILOpCode.Jmp) return true;
            if (instruction.Operation is ILOpCode.Call or ILOpCode.Callvirt or ILOpCode.Newobj && ArrayMethod.At(method, instruction) is null)
            {
                CilMethod called = CilMethod.Resolve(method.Assembly, CilStack.TokenOf(instruction), method.Context);
                bool isNew = instruction.Operation == ILOpCode.Newobj;
                if (isConstrained || (!isNew && instruction.Operation == ILOpCode.Callvirt && called.IsOverridable && !hasMeaning(called))) return true;
                if (!isNew || !(CodeTypes.IsDelegate(called.Assembly, called.DeclaringType) || MemoryTranslator.IsExceptionOfNet(MemoryCode.TypeOf(called)))) _open.Push(called);
            }
            isConstrained = instruction.Operation == ILOpCode.Constrained;
        }
        return false;
    }
}
