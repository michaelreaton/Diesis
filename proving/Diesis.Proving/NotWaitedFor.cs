// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System.Collections.Generic;
using System.Linq;
using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <summary>
/// An <c>Otherwise</c> that does not wait, such as <c>_ => OldTestAsync()</c>. Its lambda gives nothing back, and the <c>Task</c> is thrown away, for which a test framework waits. C# has a warning for that only when the method is
/// <c>async</c> and of the same project. What comes after the first <c>await</c> runs when the test has ended already: nobody sees what it calls, and nobody hears when it fails.
/// </summary>
internal static class NotWaitedFor
{
    /// <summary>What the lambda itself begins and does not wait for, as a sentence says it, or null. What it calls is not read.</summary>
    public static string? In(CilMethod method)
    {
        if (method.Address == 0) return null;
        if (IsAsyncVoid(method)) return "is async and gives back no Task";
        List<CilInstruction> code = CilCode.Read(method.Assembly.BodyAt(method.Address).GetILReader(), method.Display);
        // Without optimization there can be an instruction between the two that does nothing.
        CilInstruction[] all = [.. code.Where(static i => i.Operation != ILOpCode.Nop)];
        for (int i = 0; i < all.Length; i++)
        {
            if (all[i].Operation is not (ILOpCode.Call or ILOpCode.Callvirt) || IsOfArray(method, CilStack.TokenOf(all[i]))) continue;
            var called = CilMethod.Resolve(method.Assembly, CilStack.TokenOf(all[i]), method.Context);
            if (IsAsyncVoid(called)) return $"calls {called.Display}, which is async and gives back no Task";
            if (i + 1 < all.Length && IsLost(all[i + 1]) && CanBeAwaited(called)) return $"throws away the Task of {called.Name}";
        }
        return null;

        // One that is put into a variable is lost too when nobody reads that.
        bool IsLost(CilInstruction to) => to.Operation == ILOpCode.Pop || (CilStack.LocalOf(to) is { } local && all.All(i => CilStack.LocalOf(i) != local || CilStack.IsStore(i.Operation)));
    }

    /// <summary>Whether a call reads or writes an array with more than one dimension. .NET has that code written nowhere.</summary>
    private static bool IsOfArray(CilMethod method, EntityHandle called) => called.Kind == HandleKind.MemberReference && method.Assembly.Metadata.GetMemberReference((MemberReferenceHandle)called).Parent is { Kind: HandleKind.TypeSpecification } type
        && CilMethod.TypeAt(method.Assembly, type, method.Context).Dimensions > 0;

    private static bool IsAsyncVoid(CilMethod method) => method.IsAsync && method.Signature.ReturnType.Is(PrimitiveTypeCode.Void);

    /// <summary>Whether C# can wait for what a method gives back.</summary>
    private static bool CanBeAwaited(CilMethod called)
    {
        CilType type = called.Signature.ReturnType;
        if (type.Kind is not (CilTypeKind.Named or CilTypeKind.Generic)) return false;
        (CodeAssembly Assembly, TypeDefinitionHandle Type)? at = CilMethod.DefinitionOf(type, called.Assembly);
        for (; at is { } here; at = here.Assembly.Metadata.GetTypeDefinition(here.Type).BaseType is { IsNil: false } above ? CilMethod.DefinitionOf(CilMethod.TypeAt(here.Assembly, above, CilContext.None), here.Assembly) : null)
            if (CilMethod.OfType(here.Assembly, here.Type, "GetAwaiter").Any()) return true;
        return false;
    }
}
