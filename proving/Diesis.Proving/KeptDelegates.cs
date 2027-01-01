// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System.Collections.Generic;
using System.Linq;
using System.Reflection.Metadata;
using System.Text.RegularExpressions;

namespace Diesis.Proving;

/// <summary>
/// The hidden static fields in which the compiler keeps a delegate that captures nothing. Each use makes the delegate when it is not there yet: <c>field ?? (field = new Func(…))</c>. A field is only one of them when
/// it does not matter who came first, because every place would put the same delegate there. Its class can have been written by anybody, so the whole assembly is asked for that.
/// </summary>
internal static partial class KeptDelegates
{
    /// <summary>What one place puts into a field.</summary>
    /// <param name="On">The object of the delegate. Nil for null.</param>
    /// <param name="Method">The method that it runs.</param>
    /// <param name="Constructor">That of the type of the delegate.</param>
    /// <param name="Field">The field, as this place names it.</param>
    private readonly record struct Made(EntityHandle On, EntityHandle Method, EntityHandle Constructor, EntityHandle Field);

    /// <summary>Those of an assembly.</summary>
    public static HashSet<FieldDefinitionHandle> In(CodeAssembly assembly)
    {
        using CodeLibrary.StrictUse strict = assembly.Library.Strict();
        var made = new Dictionary<FieldDefinitionHandle, Made>();
        var others = new HashSet<FieldDefinitionHandle>();
        foreach (MethodDefinitionHandle handle in assembly.Metadata.MethodDefinitions)
        {
            int address = assembly.Metadata.GetMethodDefinition(handle).RelativeVirtualAddress;
            if (address == 0) continue;
            MethodBodyBlock body = assembly.BodyAt(address);
            List<CilInstruction> code = CilCode.Read(body.GetILReader(), "");
            HashSet<int>? targets = null;
            for (int i = 0; i < code.Count; i++)
            {
                // The compiler names a static field with the first two only. The others may do so, too, and leave the object alone.
                if (code[i].Operation is not (ILOpCode.Ldsfld or ILOpCode.Stsfld or ILOpCode.Ldfld or ILOpCode.Stfld) || OwnField(assembly, CilStack.TokenOf(code[i])) is not { } field) continue;
                targets ??= TargetsIn(body, code);
                if (code[i].Operation == ILOpCode.Ldsfld)
                {
                    if (!IsAskedAt(code, i, targets)) others.Add(field);
                }
                else if (code[i].Operation != ILOpCode.Stsfld || MadeAt(code, i, targets) is not { } here || (made.TryGetValue(field, out Made before) && before != here))
                {
                    others.Add(field);
                }
                else
                {
                    made[field] = here;
                }
            }
        }
        return [.. made.Where(f => !others.Contains(f.Key) && !CodeTypes.MayBeReferredTo(assembly, f.Key) && IsDecidedByField(assembly, f.Value)).Select(static f => f.Key)];
    }

    /// <summary>Whether a field is asked for its delegate, and is given one when it has none: nine instructions, with no other way into them.</summary>
    /// <param name="code">The code of a method.</param>
    /// <param name="i">Where the field is read.</param>
    /// <param name="targets">Where branches of this code go to.</param>
    public static bool IsAskedAt(List<CilInstruction> code, int i, HashSet<int> targets)
        => i + 8 < code.Count && code[i].Operation == ILOpCode.Ldsfld && code[i + 1].Operation == ILOpCode.Dup && code[i + 2].Operation is ILOpCode.Brtrue or ILOpCode.Brtrue_s && code[i + 3].Operation == ILOpCode.Pop
            && code[i + 8].Operation == ILOpCode.Stsfld && code[i + 8].Operand == code[i].Operand && MadeAt(code, i + 8, targets) is not null
            // Behind it both ways meet, or the second one jumps to where the first one is.
            && (code[i + 2].Operand == code[i + 8].Next || (i + 9 < code.Count && code[i + 9].Operation is ILOpCode.Br or ILOpCode.Br_s && code[i + 9].Operand == code[i + 2].Operand) || IsPassedOverAt(code, i, targets))
            && !Enumerable.Range(i + 1, 4).Any(k => targets.Contains(code[k].Offset));

    /// <summary>
    /// Whether a new delegate goes through a variable, which the way of the one that is there passes over. The compiler does so with some types that can be null. What the variable has then depends on the way, so nobody may
    /// read it but right behind such a write.
    /// </summary>
    private static bool IsPassedOverAt(List<CilInstruction> code, int i, HashSet<int> targets)
    {
        if (i + 10 >= code.Count || !IsWritten(i + 9) || code[i + 2].Operand != code[i + 10].Next || CilStack.LocalOf(code[i + 9]) is not { } variable) return false;
        // The last one of these is the variable of this place: it is read there, and has just been written.
        return CilStack.LocalOf(code[i + 10]) == variable && Enumerable.Range(0, code.Count).Where(k => CilStack.LocalOf(code[k]) == variable && !IsWritten(k))
            .All(k => k > 0 && code[k].Operation is not (ILOpCode.Ldloca or ILOpCode.Ldloca_s) && IsWritten(k - 1) && CilStack.LocalOf(code[k - 1]) == variable && !targets.Contains(code[k].Offset));

        bool IsWritten(int k) => CilStack.LocalOf(code[k]) is not null && CilStack.IsStore(code[k].Operation);
    }

    /// <summary>Where a method can go on in another way than from the instruction before: where a branch goes to, and where a block begins that handles an exception, or its condition.</summary>
    public static HashSet<int> TargetsIn(MethodBodyBlock body, List<CilInstruction> code)
        => [.. code.Where(static c => c.IsBranch).Select(static c => (int)c.Operand).Concat(code.SelectMany(static c => c.Targets)).Concat(body.ExceptionRegions.SelectMany(static r => new[] { r.HandlerOffset, r.FilterOffset }))];

    /// <summary>What an instruction writes to a field, when that is a new delegate, which is then used. Null when it is anything else.</summary>
    private static Made? MadeAt(List<CilInstruction> code, int i, HashSet<int> targets)
        => i >= 4 && code[i - 4].Operation is ILOpCode.Ldsfld or ILOpCode.Ldnull && code[i - 3].Operation == ILOpCode.Ldftn && code[i - 2].Operation == ILOpCode.Newobj && code[i - 1].Operation == ILOpCode.Dup
            && !Enumerable.Range(i - 3, 4).Any(k => targets.Contains(code[k].Offset))
            ? new Made(code[i - 4].Operation == ILOpCode.Ldnull ? default : CilStack.TokenOf(code[i - 4]), CilStack.TokenOf(code[i - 3]), CilStack.TokenOf(code[i - 2]), CilStack.TokenOf(code[i])) : null;

    /// <summary>
    /// Whether the field says which delegate it is. In generic code one instruction makes many: <c>new Func&lt;int&gt;(Size&lt;T&gt;)</c> is another delegate for each T. That is right for a field of <c>Kept&lt;T&gt;</c>, which is
    /// another one for each T, too. In a field of <c>Kept</c> there is the one of whoever came first.
    /// </summary>
    private static bool IsDecidedByField(CodeAssembly assembly, Made made)
    {
        try
        {
            CilMethod method = CilMethod.Resolve(assembly, made.Method, CilContext.None), constructor = CilMethod.Resolve(assembly, made.Constructor, CilContext.None);
            if (method.IsOpen || constructor.IsOpen) return false;
            // The object of a lambda is that of its own class, with the same type arguments.
            if (!made.On.IsNil && (CodeTypes.FieldOf(assembly, made.On) is var (owner, field) && (owner, owner.Metadata.GetFieldDefinition(field).GetDeclaringType()) != (method.Assembly, method.DeclaringType)
                || !CilContext.AreSame(CodeTypes.ArgumentsAround(assembly, made.On), method.Context.OfType))) return false;
            HashSet<string> decided = [.. CodeTypes.ArgumentsAround(assembly, made.Field).Where(static t => t.Kind == CilTypeKind.Other).Select(static t => t.Text)];
            return method.Context.OfType.Concat(method.TypeArguments).Concat(constructor.Context.OfType).All(t => TypeParameter().Matches(t.Text).All(p => decided.Contains(p.Value)));
        }
        catch (NotModeledException)
        {
            // Something of it is in another assembly, which is not there.
            return false;
        }
    }

    [GeneratedRegex("!+[0-9]+")]
    private static partial Regex TypeParameter();

    private static FieldDefinitionHandle? OwnField(CodeAssembly assembly, EntityHandle token)
        => CodeTypes.OwnFieldOf(assembly, token) is { } field && assembly.IsMadeByCompiler(assembly.Metadata.GetFieldDefinition(field).GetDeclaringType()) ? field : null;
}
