// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <remarks>
/// A static constructor may also do things of which a model does not speak, as long as they cannot fail: when one of them fails, every use of the type does. Whether an instruction can fail depends on
/// what it is given, so each part is followed with what is on the stack.
/// </remarks>
internal sealed partial class StaticFields
{
    // ---- parts without a value ------------------------------------------------------------

    /// <summary>What the runtime's own code does without ever failing, whatever it is given: it makes something empty, or gives something that is there.</summary>
    private static readonly HashSet<string> NeverFailing =
    [
        "System.Object.new()", "System.Threading.Lock.new()", "System.Text.StringBuilder.new()", "System.Text.UTF8Encoding.new()", "System.Text.UTF8Encoding.new(bool)", "System.Text.UTF8Encoding.new(bool, bool)",
        "System.StringComparer.get_Ordinal()", "System.StringComparer.get_OrdinalIgnoreCase()", "System.StringComparer.get_InvariantCulture()", "System.StringComparer.get_InvariantCultureIgnoreCase()",
        "System.Globalization.CultureInfo.get_InvariantCulture()", "System.Text.Encoding.get_UTF8()", "System.Text.Encoding.get_ASCII()", "System.Text.Encoding.get_Unicode()",
    ];

    private static readonly HashSet<string> Collections =
    [
        "System.Collections.Generic.List", "System.Collections.Generic.Dictionary", "System.Collections.Generic.HashSet", "System.Collections.Generic.Queue", "System.Collections.Generic.Stack",
        "System.Collections.Concurrent.ConcurrentDictionary", "System.Collections.Concurrent.ConcurrentQueue", "System.Collections.Concurrent.ConcurrentBag",
    ];

    /// <summary>
    /// Whether a part does nothing but make things of which a model does not speak: an empty collection, one with texts, a delegate, an object to lock. It goes straight through, and none of its
    /// instructions can fail for what is on the stack then.
    /// </summary>
    /// <param name="home">The assembly with the static constructor.</param>
    /// <param name="type">Its type.</param>
    /// <param name="part">The instructions.</param>
    /// <param name="models">Gives the model of a method.</param>
    private bool NeverFails(CodeAssembly home, TypeDefinitionHandle type, CilInstruction[] part, Func<CilMethod, MethodModel> models)
    {
        // What is on the stack: a number that is known, an array of texts by its length, a text, null, a method, or an object that is there.
        var stack = new Stack<object?>();
        for (int i = 0; i < part.Length; i++)
        {
            CilInstruction instruction = part[i];
            // Only damaged code takes more than there is.
            if (CilStack.Of(home, instruction).Takes > stack.Count) return false;
            switch (instruction.Operation)
            {
                case ILOpCode.Nop:
                    break;
                case >= ILOpCode.Ldc_i4_m1 and <= ILOpCode.Ldc_i4_8:
                    stack.Push((int)instruction.Operation - (int)ILOpCode.Ldc_i4_0);
                    break;
                case ILOpCode.Ldc_i4 or ILOpCode.Ldc_i4_s:
                    stack.Push((int)instruction.Operand);
                    break;
                case ILOpCode.Ldstr:
                    stack.Push("text");
                    break;
                case ILOpCode.Ldnull:
                    stack.Push(null);
                    break;
                case ILOpCode.Dup:
                    stack.Push(stack.Peek());
                    break;
                case ILOpCode.Pop:
                    stack.Pop();
                    break;
                case ILOpCode.Stsfld:
                    if (!CanBeWritten(instruction)) return false;
                    stack.Pop();
                    break;
                case ILOpCode.Newarr when stack.Peek() is int length && length >= 0 && length <= Array.MaxLength && CilMethod.TypeAt(home, CilStack.TokenOf(instruction), CilContext.None) is { Text: "System.String" or "string" } text
                    && (text.Kind == CilTypeKind.Primitive || (text.Kind == CilTypeKind.Named && home.IsOfCoreLib(text.Handle))):
                    stack.Pop();
                    stack.Push(new ArrayOfTexts(length));
                    break;
                case ILOpCode.Stelem_ref:
                    if (stack.Pop() is not (null or string) || stack.Pop() is not int at || stack.Pop() is not ArrayOfTexts array || at < 0 || at >= array.Length) return false;
                    break;
                // The object without fields of which the lambdas are methods.
                case ILOpCode.Ldsfld when FieldOfLambdas(instruction) is { } field && field == LambdaClass.ObjectIn(home, home.Metadata.GetFieldDefinition(field).GetDeclaringType()):
                    stack.Push(new object());
                    break;
                // The field in which the compiler keeps a delegate, and the question whether it is there. If another method has put it there, both ways meet with the same one. So it is followed as if it were not, and the next instruction takes the null away.
                case ILOpCode.Ldsfld when FieldOfLambdas(instruction) is { } kept && home.KeptDelegates.Contains(kept) && i + 2 < part.Length && part[i + 1].Operation == ILOpCode.Dup && part[i + 2].Operation is ILOpCode.Brtrue or ILOpCode.Brtrue_s:
                    stack.Push(null);
                    i += 2;
                    break;
                case ILOpCode.Ldftn:
                    stack.Push(new MethodOfDelegate(CilStack.TokenOf(instruction)));
                    break;
                case ILOpCode.Ldtoken:
                {
                    EntityHandle token = CilStack.TokenOf(instruction);
                    if (token.Kind is not (HandleKind.TypeDefinition or HandleKind.TypeReference or HandleKind.TypeSpecification)) return false;
                    try
                    {
                        if (KnownType.TryFrom(home, CilMethod.TypeAt(home, token, CilContext.None)) is null) return false;
                    }
                    catch (NotModeledException)
                    {
                        return false;
                    }
                    stack.Push(new TypeToken());
                    break;
                }
                case ILOpCode.Call or ILOpCode.Callvirt or ILOpCode.Newobj:
                {
                    CilMethod called = CilMethod.Resolve(home, CilStack.TokenOf(instruction), CilContext.None);
                    // Only damaged code makes an object with something else than a constructor. And here no object is made in two steps.
                    if (called.IsConstructor != (instruction.Operation == ILOpCode.Newobj)) return false;
                    var given = new object?[called.Signature.ParameterTypes.Length + (called.IsStatic || called.IsConstructor ? 0 : 1)];
                    for (int k = given.Length - 1; k >= 0; k--) given[k] = stack.Pop();
                    if (!NeverFails(home, called, given)) return false;
                    if (called.IsConstructor || !called.Signature.ReturnType.Is(PrimitiveTypeCode.Void)) stack.Push(ComparingOf(called, given) ?? new object());
                    break;
                }
                default:
                    return false;
            }
        }
        return stack.Count == 0;

        // A field in the class that the compiler makes for lambdas.
        FieldDefinitionHandle? FieldOfLambdas(CilInstruction instruction)
        {
            (CodeAssembly owner, FieldDefinitionHandle field) = CodeTypes.FieldOf(home, CilStack.TokenOf(instruction));
            TypeDefinitionHandle declaring = owner.Metadata.GetFieldDefinition(field).GetDeclaringType();
            return owner == home && owner.Metadata.GetString(owner.Metadata.GetTypeDefinition(declaring).Name).StartsWith("<>c", StringComparison.Ordinal) && LambdaClass.CannotFail(home, declaring) ? field : null;
        }

        // Who writes a field of another type runs the static constructor of that type first.
        bool CanBeWritten(CilInstruction instruction)
        {
            if (FieldOfLambdas(instruction) is not null) return true;
            EntityHandle token = CilStack.TokenOf(instruction);
            (CodeAssembly owner, FieldDefinitionHandle field) = CodeTypes.FieldOf(home, token);
            TypeDefinitionHandle declaring = owner.Metadata.GetFieldDefinition(field).GetDeclaringType();
            // With other type arguments it is another type, too.
            if (owner == home && declaring == type) return CodeTypes.IsOfItself(home, token, type);
            if (owner.Metadata.GetTypeDefinition(declaring).GetGenericParameters().Count > 0) return false;
            try
            {
                FieldsOf(owner, declaring, models);
                return true;
            }
            catch (NotModeledException)
            {
                return false;
            }
        }
    }

    private sealed record ArrayOfTexts(int Length);

    private sealed record TypeToken;

    private sealed record MethodOfDelegate(EntityHandle Token);

    /// <summary>Whose code compares numbers and texts: that of a comparer of .NET, or perhaps that of a program, which can fail and can write to anything.</summary>
    internal sealed class Comparing
    {
        public static readonly Comparing AsDotnet = new(), AsAnybody = new();
    }

    /// <summary>For what a method of .NET gives, whose code it uses to compare. Null when it is no comparer, and has none.</summary>
    /// <param name="called">The method, for which <see cref="NeverFails(CodeAssembly, CilMethod, object?[])"/> is true.</param>
    /// <param name="given">What it is given.</param>
    internal static Comparing? ComparingOf(CilMethod called, object?[] given)
        => called.TypeName == "System.StringComparer" ? Comparing.AsDotnet : !called.IsConstructor || given is not [{ } comparer] ? null : ReferenceEquals(comparer, Comparing.AsDotnet) ? Comparing.AsDotnet : Comparing.AsAnybody;

    /// <summary>Whether a method of .NET, or the constructor of a delegate, ends without an exception for what it is given, and changes nothing but what it makes.</summary>
    /// <param name="home">The assembly with the call.</param>
    /// <param name="called">The method.</param>
    /// <param name="given">A number, a text, null, or anything else that is there.</param>
    public static bool NeverFails(CodeAssembly home, CilMethod called, object?[] given)
    {
        // .NET refuses to make a delegate that would call a method of an object on null. A static method needs no object.
        if (CodeTypes.IsDelegate(called.Assembly, called.DeclaringType)) return called.IsConstructor && given is [var target, MethodOfDelegate method] && CilMethod.ResolveForDelegate(null, home, method.Token, CilContext.None) is var runs && (target is not null || runs.IsStatic);
        string type = CodeTypes.WithoutNumbers(called.Assembly.NameOf(called.DeclaringType));
        string parameters = string.Join(", ", called.Signature.ParameterTypes.Select(static p => p.Text));
        // What a program of its own puts in the place of a name of the runtime is not the runtime's.
        if (called.Assembly.Name is not ("System.Private.CoreLib" or "System.Collections" or "System.Collections.Concurrent")) return false;
        if (type == "System.Type" && called.Name == "GetTypeFromHandle" && given is [TypeToken]) return true;
        if (NeverFailing.Contains($"{type}.{(called.IsConstructor ? "new" : called.Name)}({parameters})")) return true;
        if (type == "System.Array" && called.Name == "Empty") return true;
        if (!Collections.Contains(type)) return false;
        // With a comparer or without one: none is asked for anything yet. A capacity could be too large.
        if (called.IsConstructor) return given.Length == 0 || (given.Length == 1 && called.Signature.ParameterTypes[0].Text.StartsWith("System.Collections.Generic.IEqualityComparer", StringComparison.Ordinal));
        // A set asks its comparer.
        return type is "System.Collections.Generic.List" or "System.Collections.Generic.HashSet" && called.Name == "Add" && given is [{ } to, string or int] && !ReferenceEquals(to, Comparing.AsAnybody);
    }
}
