// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <summary>Writes the call of a method as a person writes it in C#, where a property, an operator and a constructor have a form of their own.</summary>
internal static class CallText
{
    private static readonly Dictionary<string, string> Operators = new()
    {
        ["op_UnaryNegation"] = "-", ["op_UnaryPlus"] = "+", ["op_LogicalNot"] = "!", ["op_OnesComplement"] = "~",
        ["op_Addition"] = "+", ["op_Subtraction"] = "-", ["op_Multiply"] = "*", ["op_Division"] = "/", ["op_Modulus"] = "%",
        ["op_BitwiseAnd"] = "&", ["op_BitwiseOr"] = "|", ["op_ExclusiveOr"] = "^", ["op_LeftShift"] = "<<", ["op_RightShift"] = ">>", ["op_UnsignedRightShift"] = ">>>",
        ["op_Equality"] = "==", ["op_Inequality"] = "!=", ["op_LessThan"] = "<", ["op_GreaterThan"] = ">", ["op_LessThanOrEqual"] = "<=", ["op_GreaterThanOrEqual"] = ">=",
    };

    /// <summary>The words that C# keeps for itself. A parameter with such a name has an <c>@</c> before it.</summary>
    private static readonly HashSet<string> Keywords =
    [
        .. ("abstract as base bool break byte case catch char checked class const continue decimal default delegate do double else enum event explicit extern false finally fixed float for foreach goto if implicit in int interface internal is "
            + "lock long namespace new null object operator out override params private protected public readonly ref return sbyte sealed short sizeof stackalloc static string struct switch this throw true try typeof uint ulong unchecked unsafe "
            + "ushort using virtual void volatile while").Split(' '),
    ];

    /// <summary>A name as it stands in C#.</summary>
    public static string Name(string name) => Keywords.Contains(name) ? "@" + name : name;

    /// <summary>A method with its type, for a sentence that speaks about the method itself.</summary>
    public static string NameOf(CilMethod method) => method.IsConstructor ? $"new {TypeOf(method)}" : $"{TypeOf(method)}.{(IsProperty(method) ? NameIn(method)[4..] : method.Name)}";

    /// <param name="method">What is called.</param>
    /// <param name="arguments">What it is given as C#, the object that it is called on first. For a constructor nobody asks for that one.</param>
    public static string Of(CilMethod method, IReadOnlyList<string> arguments)
    {
        string type = TypeOf(method);
        string[] given = [.. arguments.Skip(method.IsStatic ? 0 : 1)];
        string all = string.Join(", ", given);
        if (method.IsConstructor) return $"new {type}({all})";
        string name = NameIn(method), on = method.IsStatic ? type : InBrackets(arguments[0]);
        // A member that the type has only as that of an interface. It has the name of the interface before its own.
        if (!method.IsStatic && name.Length < method.Name.Length) on = $"(({method.Name[..^(name.Length + 1)]}){on})";
        if (IsProperty(method))
        {
            bool gives = name.StartsWith("get_", StringComparison.Ordinal);
            string[] at = gives ? given : given[..^1];
            string place = at.Length == 0 ? $"{on}.{Name(name[4..])}" : $"{on}[{string.Join(", ", at)}]";
            return gives ? place : $"{place} = {given[^1]}";
        }
        if (method.HasSpecialName && method.IsStatic)
        {
            const string Checked = "op_Checked";
            bool isChecked = name.StartsWith(Checked, StringComparison.Ordinal);
            string plain = isChecked ? "op_" + name[Checked.Length..] : name;
            string? text = plain is "op_Implicit" or "op_Explicit" ? $"({CodeText.TypeOf(method.Signature.ReturnType)}){InBrackets(given[0])}"
                : Operators.TryGetValue(plain, out string? sign) ? given.Length == 1 ? sign + InBrackets(given[0]) : $"{InBrackets(given[0])} {sign} {InBrackets(given[1])}" : null;
            if (text is not null) return isChecked ? $"checked({text})" : text;
        }
        return $"{on}.{Name(name)}({all})";
    }

    /// <summary>Whether its type has another method with the same name and as many parameters. C# looks at the types of what is given then.</summary>
    public static bool IsOneOfMore(CilMethod method)
    {
        MetadataReader metadata = method.Assembly.Metadata;
        return metadata.GetTypeDefinition(method.DeclaringType).GetMethods().Any(h => h != method.Handle && metadata.GetMethodDefinition(h) is var other && metadata.StringComparer.Equals(other.Name, method.Name)
            && ParametersOf(metadata.GetBlobReader(other.Signature)) == method.Signature.ParameterTypes.Length);

        static int ParametersOf(BlobReader signature)
        {
            if (signature.ReadSignatureHeader().IsGeneric) signature.ReadCompressedInteger();
            return signature.ReadCompressedInteger();
        }
    }

    /// <summary>The type of a method without its namespace, and with the types around it.</summary>
    private static string TypeOf(CilMethod method)
    {
        MetadataReader metadata = method.Assembly.Metadata;
        TypeDefinition outer = metadata.GetTypeDefinition(method.DeclaringType);
        while (!outer.GetDeclaringType().IsNil) outer = metadata.GetTypeDefinition(outer.GetDeclaringType());
        string space = metadata.GetString(outer.Namespace), name = method.Context.OfType.Count == 0 ? CodeTypes.WithoutNumbers(method.TypeName) : CodeText.TypeOf(method.TypeName, method.Context.OfType);
        return space.Length == 0 ? name : name[(space.Length + 1)..];
    }

    private static bool IsProperty(CilMethod method) => method.HasSpecialName && NameIn(method) is var name && (name.StartsWith("get_", StringComparison.Ordinal) || name.StartsWith("set_", StringComparison.Ordinal));

    /// <summary>The name of a method without that of an interface before it.</summary>
    private static string NameIn(CilMethod method) => method.Name[(method.Name.LastIndexOf('.') + 1)..];

    /// <summary>An operand, or what a method is called on.</summary>
    private static string InBrackets(string text) => IsOne(text) ? text : $"({text})";

    /// <summary>Whether a text is one thing, whatever stands beside it: a name, a call, a text in quotes or a new object. All others have a sign or a type at the beginning, or a space outside of brackets.</summary>
    private static bool IsOne(string text)
    {
        if (text.Length == 0 || text[0] is '(' or '[' or '-' or '+' or '!' or '~') return false;
        bool isNew = text.StartsWith("new ", StringComparison.Ordinal);
        var open = new Stack<char>();
        for (int i = isNew ? 4 : 0; i < text.Length; i++)
        {
            char c = text[i];
            if (c is '"' or '\'')
            {
                for (i++; i < text.Length && text[i] != c; i++)
                    if (text[i] == '\\') i++;
            }
            // A comparison has a space before its sign, and the types of a type have none.
            else if (c is '(' or '[' or '{' || (c == '<' && i > 0 && text[i - 1] != ' ')) open.Push(c);
            else if (c is ')' or ']' or '}' || (c == '>' && open.TryPeek(out char last) && last == '<')) open.TryPop(out _);
            else if (c == ' ' && open.Count == 0 && !(isNew && i + 1 < text.Length && text[i + 1] == '{')) return false;
        }
        return true;
    }
}
