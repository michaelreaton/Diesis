// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <summary>What a static constructor puts into a <c>readonly</c> field in one place, by which every way to its end goes.</summary>
/// <param name="Constructor">The static constructor.</param>
/// <param name="Value">The instruction that gives the value.</param>
/// <param name="Before">The one before it, when no other way leads to the value.</param>
/// <param name="IsAlone">Whether nothing of the program has run until then but the constructor itself, so nobody of the program can have seen the field empty.</param>
internal sealed record OnceSet(MethodDefinitionHandle Constructor, CilInstruction Value, CilInstruction? Before, bool IsAlone);

internal sealed partial class StaticFields
{
    private readonly Dictionary<(CodeAssembly Home, FieldDefinitionHandle Field), OnceSet?> _once = [];

    /// <summary>What a field has from the end of its static constructor on, or null when the code does not say it in a way that is easy to follow, or when somebody may write the field later.</summary>
    /// <param name="home">The assembly with the field.</param>
    /// <param name="field">The field.</param>
    public OnceSet? OnceIn(CodeAssembly home, FieldDefinitionHandle field)
    {
        if (!_once.TryGetValue((home, field), out OnceSet? known)) _once.Add((home, field), known = FindOnce(home, field));
        return known;
    }

    private OnceSet? FindOnce(CodeAssembly home, FieldDefinitionHandle field)
    {
        FieldDefinition definition = home.Metadata.GetFieldDefinition(field);
        if ((definition.Attributes & (FieldAttributes.Static | FieldAttributes.InitOnly | FieldAttributes.HasFieldRVA)) != (FieldAttributes.Static | FieldAttributes.InitOnly)
            || home.HasAttribute(definition.GetCustomAttributes(), "System.ThreadStaticAttribute")) return null;
        MethodDefinitionHandle constructor = home.Metadata.GetTypeDefinition(definition.GetDeclaringType()).GetMethods()
            .FirstOrDefault(m => home.Metadata.StringComparer.Equals(home.Metadata.GetMethodDefinition(m).Name, ".cctor"));
        if (constructor.IsNil) return null;
        int address = home.Metadata.GetMethodDefinition(constructor).RelativeVirtualAddress;
        if (address == 0) return null;
        try
        {
            MethodBodyBlock body = home.BodyAt(address);
            // Behind a `catch` the constructor can end without the field.
            if (body.ExceptionRegions.Length > 0) return null;
            List<CilInstruction> code = CilCode.Read(body.GetILReader(), "");
            int[] named = [.. Enumerable.Range(0, code.Count).Where(i => code[i].Operation is ILOpCode.Stsfld or ILOpCode.Ldsflda or ILOpCode.Stfld or ILOpCode.Ldflda && CodeTypes.OwnFieldOf(home, CilStack.TokenOf(code[i])) == field)];
            if (named is not [var at] || at == 0 || code[at].Operation != ILOpCode.Stsfld) return null;
            for (int i = 0; i < at; i++)
                if (code[i].Operation is ILOpCode.Ret or ILOpCode.Jmp or ILOpCode.Switch || (code[i].IsBranch && code[i].Operand > code[at].Offset)) return null;
            if (IsTarget(code[at]) || MayBeWritten(home, field) || (home.IsPartOfDotnet && MayWrite(home, home, field))) return null;
            return new OnceSet(constructor, code[at - 1], at > 1 && !IsTarget(code[at - 1]) ? code[at - 2] : null, Enumerable.Range(0, at).All(i => RunsNobody(code, i)));

            bool IsTarget(CilInstruction one) => code.Any(i => (i.IsBranch && i.Operand == one.Offset) || i.Targets.Contains(one.Offset));
        }
        // Whoever makes a model of the constructor says what is wrong there.
        catch (Exception problem) when (problem is NotModeledException or BadImageFormatException)
        {
            return null;
        }

        bool RunsNobody(List<CilInstruction> code, int at)
        {
            CilInstruction instruction = code[at];
            switch (instruction.Operation)
            {
                case ILOpCode.Ldsfld or ILOpCode.Ldsflda or ILOpCode.Stsfld:
                {
                    // The first use of another type runs its static constructor.
                    (CodeAssembly assembly, FieldDefinitionHandle other) = CodeTypes.FieldOf(home, CilStack.TokenOf(instruction));
                    TypeDefinitionHandle type = assembly.Metadata.GetFieldDefinition(other).GetDeclaringType();
                    return assembly.IsPartOfDotnet || (assembly == home && (type == definition.GetDeclaringType() || home.Metadata.GetString(home.Metadata.GetTypeDefinition(type).Name) == "<>c"));
                }
                // A delegate that goes straight into a field. Anybody else who gets one may call it.
                case ILOpCode.Ldftn:
                    return code[at + 1].Operation == ILOpCode.Newobj && code[at + 2].Operation == ILOpCode.Stsfld;
                case ILOpCode.Newobj:
                {
                    CilMethod made = CilMethod.Resolve(home, CilStack.TokenOf(instruction), CilContext.None);
                    return made.Assembly.IsPartOfDotnet || CodeTypes.IsDelegate(made.Assembly, made.DeclaringType) || OnlyFillsItsFields(made, 0);
                }
                case ILOpCode.Call:
                {
                    CilMethod called = CilMethod.Resolve(home, CilStack.TokenOf(instruction), CilContext.None);
                    return called.Assembly.Name == "System.Private.CoreLib"
                        && NeverFailing.Contains($"{CodeTypes.WithoutNumbers(called.Assembly.NameOf(called.DeclaringType))}.{called.Name}({string.Join(", ", called.Signature.ParameterTypes.Select(static p => p.Text))})");
                }
                case ILOpCode.Callvirt or ILOpCode.Calli or ILOpCode.Ldvirtftn or ILOpCode.Constrained:
                    return false;
                default:
                    return true;
            }
        }
    }

    /// <summary>Whether a constructor does nothing but put what it is given into the fields of its object.</summary>
    private static bool OnlyFillsItsFields(CilMethod constructor, int depth)
        => depth < 10 && constructor.Address != 0 && CilCode.Read(constructor.Assembly.BodyAt(constructor.Address).GetILReader(), "").TrueForAll(i => i.Operation switch
        {
            ILOpCode.Nop or ILOpCode.Ret or ILOpCode.Dup or ILOpCode.Ldstr or ILOpCode.Stfld or (>= ILOpCode.Ldnull and <= ILOpCode.Ldc_r8) or (>= ILOpCode.Ldarg_0 and <= ILOpCode.Ldarg_3) or ILOpCode.Ldarg_s or ILOpCode.Ldarg => true,
            ILOpCode.Call => CilMethod.Resolve(constructor.Assembly, CilStack.TokenOf(i), constructor.Context) is { IsConstructor: true } above && (above.TypeName == "System.Object" || OnlyFillsItsFields(above, depth + 1)),
            _ => false,
        });
}
