// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System.Collections.Generic;
using System.Linq;
using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <summary>
/// A test that begins something and does not wait for it, such as <c>_ => OldTestAsync()</c>. That lambda gives nothing back, and the <c>Task</c> is thrown away. C# has a warning for that only when the method is
/// <c>async</c> and of the same project. What comes after the first <c>await</c> runs when the test has ended already: nobody sees what it calls, and nobody hears when it fails.
/// </summary>
internal static class NotWaitedFor
{
    /// <summary>What a method begins and does not wait for, as a sentence says it, or null.</summary>
    public static string? In(CilMethod method)
    {
        if (method.Address == 0) return null;
        if (method.IsAsync && method.Signature.ReturnType.Is(PrimitiveTypeCode.Void)) return "is async and gives back no Task";
        List<CilInstruction> code = CilCode.Read(method.Assembly.BodyAt(method.Address).GetILReader(), method.Display);
        // Without optimization there can be an instruction between the two that does nothing.
        CilInstruction[] all = [.. code.Where(static i => i.Operation != ILOpCode.Nop)];
        for (int i = 0; i + 1 < all.Length; i++)
        {
            if (IsLost(all[i + 1]) && all[i].Operation is ILOpCode.Call or ILOpCode.Callvirt
                && CalledWithTask(method, CilStack.TokenOf(all[i])) is { } name) return $"throws away the Task of {name}";
        }
        return null;

        // One that is put into a variable is lost too when nobody reads that.
        bool IsLost(CilInstruction to) => to.Operation == ILOpCode.Pop || (CilStack.LocalOf(to) is { } local && all.Count(i => CilStack.LocalOf(i) == local) == 1);
    }

    /// <summary>The name of a called method that gives back a Task, or null for another one.</summary>
    private static string? CalledWithTask(CilMethod from, EntityHandle called)
    {
        MetadataReader metadata = from.Assembly.Metadata;
        CilType[] ofMethod = [];
        if (called.Kind == HandleKind.MethodSpecification)
        {
            MethodSpecification generic = metadata.GetMethodSpecification((MethodSpecificationHandle)called);
            ofMethod = [.. generic.DecodeSignature(from.Assembly.Types, CilContext.None)];
            called = generic.Method;
        }
        // As in Func<Task>, the type of what comes back can be an argument of the type around the method.
        MemberReference? member = called.Kind == HandleKind.MemberReference ? metadata.GetMemberReference((MemberReferenceHandle)called) : null;
        CilType[] ofType = member is { Parent: { Kind: HandleKind.TypeSpecification } around } ? [.. CilMethod.TypeAt(from.Assembly, around, CilContext.None).Arguments] : [];
        CilType type = (member?.DecodeMethodSignature(from.Assembly.Types, new CilContext(ofType, ofMethod))
            ?? metadata.GetMethodDefinition((MethodDefinitionHandle)called).DecodeSignature(from.Assembly.Types, new CilContext(ofType, ofMethod))).ReturnType;
        return (type.Kind == CilTypeKind.Generic ? type.Element! : type).Text.Split('`', '<')[0] is "System.Threading.Tasks.Task" or "System.Threading.Tasks.ValueTask" ? from.Assembly.NameOfMethod(called) : null;
    }
}
