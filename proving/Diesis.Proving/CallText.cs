// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <summary>How C# finds a method by the name in a call.</summary>
internal enum Choice
{
    /// <summary>Nobody here knows whether it takes this method.</summary>
    Unknown,

    /// <summary>It takes this method when all that is given has exactly the types of the parameters. Another method could be meant otherwise.</summary>
    ByTypes,

    /// <summary>It takes this method, as no other one with the name can be given as much.</summary>
    ByName,
}

/// <summary>
/// Writes the call of a method as a person writes it in C#, where a property, an operator and a constructor have a form of their own. It does so only when there is a reason why C# takes this very method for it, and has a sentence
/// about the method in all other cases.
/// </summary>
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

    /// <summary>A method with its type, for a sentence that speaks about the method itself. Where another one has its name, the types of its parameters follow.</summary>
    public static string NameOf(CilMethod method)
    {
        string name = method.IsConstructor ? $"new {TypeOf(method)}" : $"{TypeOf(method)}.{(PropertyOf(method) is null ? method.Name : NameIn(method)[4..])}";
        return ChoiceOf(method) == Choice.ByName ? name : name + ParametersOf(method);
    }

    /// <summary>A call in C#. Null when nobody here knows one that runs this method and nothing else: C# has none, or could take another method for it.</summary>
    /// <param name="method">What is called.</param>
    /// <param name="arguments">What it is given as C#, the object that it is called on first. For a constructor nobody asks for that one. With <see cref="Choice.ByTypes"/>, each has the type of its parameter.</param>
    /// <param name="changesObject">Whether the method may change the struct that it is called on. Somebody who does not know says yes.</param>
    public static string? Of(CilMethod method, IReadOnlyList<string> arguments, bool changesObject = true)
    {
        // C# leaves out the call of a method with that mark when the caller has no such name.
        if (ChoiceOf(method) == Choice.Unknown || method.Assembly.HasAttribute(method.Definition.GetCustomAttributes(), "System.Diagnostics.ConditionalAttribute")) return null;
        string[] given = [.. arguments.Skip(method.IsStatic ? 0 : 1)];
        if (method.IsConstructor) return CanBeMade(method) ? $"new {TypeOf(method)}({string.Join(", ", given)})" : null;
        if (InterfaceMethodOf(method) is { } declared)
        {
            // A struct goes into an object for this, and the method has the copy there.
            if (CodeTypes.IsStruct(method.Assembly, method.DeclaringType) && (changesObject || method.Assembly.HasAttribute(Around(method).GetCustomAttributes(), "System.Runtime.CompilerServices.IsByRefLikeAttribute"))) return null;
            return Member(declared, $"(({CodeText.TypeOf(declared.Assembly.NameOf(declared.DeclaringType), declared.Context.OfType)}){InBrackets(arguments[0])})", given);
        }
        return method.HasSpecialName && method.IsStatic && PropertyOf(method) is null ? Operator(method, given) : Member(method, method.IsStatic ? TypeOf(method) : InBrackets(arguments[0]), given);
    }

    /// <summary>A method that is called on an object or a type, or a property there.</summary>
    private static string? Member(CilMethod method, string on, string[] given)
    {
        // C# calls a method for the end of an object nowhere.
        if (method is { IsStatic: true, IsVirtual: true } or { Name: "Finalize", IsVirtual: true, Signature.ParameterTypes.Length: 0 }) return null;
        if (PropertyOf(method) is not { } property)
            return method.HasSpecialName || !IsName(method.Name) ? null : $"{on}.{Name(method.Name)}{(method.TypeArguments.Count == 0 ? "" : $"<{string.Join(", ", method.TypeArguments.Select(CodeText.TypeOf))}>")}({string.Join(", ", given)})";
        MetadataReader metadata = method.Assembly.Metadata;
        string name = metadata.GetString(property.Name);
        bool gives = property.GetAccessors().Getter == method.Handle;
        string[] at = gives ? given : given[..^1];
        // What C# writes with `init` can only be written while the object is made.
        if (!gives && method.WritesReadOnlyFields) return null;
        if (at.Length == 0 ? !IsName(name) : DefaultMemberOf(method) != name) return null;
        string place = at.Length == 0 ? $"{on}.{Name(name)}" : $"{on}[{string.Join(", ", at)}]";
        return gives ? place : $"{place} = {given[^1]}";
    }

    private static string? Operator(CilMethod method, string[] given)
    {
        const string Checked = "op_Checked";
        bool isChecked = method.Name.StartsWith(Checked, StringComparison.Ordinal);
        string plain = isChecked ? "op_" + method.Name[Checked.Length..] : method.Name;
        string? text = IsConversion(plain) ? $"({CodeText.TypeOf(method.Signature.ReturnType)}){InBrackets(given[0])}"
            : Operators.TryGetValue(plain, out string? sign) ? given.Length == 1 ? sign + InBrackets(given[0]) : $"{InBrackets(given[0])} {sign} {InBrackets(given[1])}" : null;
        if (text is null) return null;
        // When there are two, it depends on the settings of the program which one is the usual one.
        return isChecked ? $"checked({text})" : Around(method).GetMethods().Any(m => method.Assembly.Metadata.StringComparer.Equals(method.Assembly.Metadata.GetMethodDefinition(m).Name, Checked + plain["op_".Length..])) ? $"unchecked({text})" : text;
    }

    /// <summary>The same as <see cref="Of"/> in words, for every method: which one it is, what it is called on and what it is given.</summary>
    public static string InWords(CilMethod method, IReadOnlyList<string> arguments)
    {
        string[] given = [.. arguments.Skip(method.IsStatic ? 0 : 1)];
        bool isStruct = !method.IsStatic && CodeTypes.IsStruct(method.Assembly, method.DeclaringType);
        string on = method.IsStatic || method.IsConstructor ? "" : $" on {arguments[0]}{(isStruct ? " itself, and not on a copy of it," : "")}";
        return $"the {(method.IsConstructor ? "constructor" : "method")} {TypeOf(method)}{(method.IsConstructor ? "" : "." + method.Name)}{ParametersOf(method)}{on}{(given.Length == 0 ? "" : " with " + string.Join(" and ", given))}";
    }

    private static string ParametersOf(CilMethod method)
        => $"({string.Join(", ", method.Parameters.Where(static p => !p.IsThis).Select(static p => p.Way switch { ParameterWay.Ref => "ref ", ParameterWay.Out => "out ", ParameterWay.In => "in ", _ => "" } + (p.IsTested ? "object" : CodeText.TypeOf(p.Type))))})";

    // ---- which method C# takes ------------------------------------------------------------

    /// <summary>
    /// Which method C# takes for a call with the name of this one. What it knows of the types of the arguments depends on how somebody writes them: <c>0</c> is an <c>int</c> also where a method asks for a <c>long</c>. So the question is
    /// not whether there is another method with as many parameters, but whether one can be given as much: some can be left out, and <c>params</c> takes any number.
    /// </summary>
    public static Choice ChoiceOf(CilMethod method)
    {
        try
        {
            // C# asks for the types that stand for the type parameters.
            if (method.IsOpen) return Choice.Unknown;
            if (InterfaceMethodOf(method) is { } declared) return ChoiceOf(declared);
            bool isOperator = method.HasSpecialName && method.IsStatic && PropertyOf(method) is null;
            CilMethod[] others = [.. OthersIn(method.Assembly, method.DeclaringType, new CilContext(method.Context.OfType, []), method)];
            if (HasPriority(method) || others.Any(HasPriority) || !TypeNames(method).All(IsName)) return Choice.Unknown;
            if (IsReplacing(method)) return ChoiceOfReplaced(method, others);
            // Two that differ in something that C# does not look at.
            if (others.Any(o => HaveOneList(o, method) && !(IsConversion(method.Name) && !o.Signature.ReturnType.SameAs(method.Signature.ReturnType)))) return Choice.Unknown;
            if (isOperator)
            {
                // C# looks for operators in the types of both operands. A type of another assembly cannot name one that stands here.
                if (method.Signature.ParameterTypes.Append(method.Signature.ReturnType).Any(t => DefinitionHere(t, method.Assembly) is { } type && type != method.DeclaringType && CilMethod.OfType(method.Assembly, type, method.Name).Any())) return Choice.Unknown;
                // A conversion to a type competes with all others to it, whatever their names are.
                if (IsConversion(method.Name)) return Choice.ByTypes;
            }
            if (method.Signature.GenericParameterCount > 0) return others.Length == 0 ? Choice.ByName : Choice.Unknown;
            return others.Length == 0 ? Choice.ByName : Choice.ByTypes;
        }
        catch (NotModeledException)
        {
            // Something that it names is not there.
            return Choice.Unknown;
        }
    }

    /// <summary>
    /// The same for a method that stands in the place of an inherited one. C# looks for that one: it begins with the class of the object, and takes the first other method on the way up that can be given the arguments. So for
    /// <c>class B : A { public override void M(int x); public void M(long x); }</c>, a call of <c>M</c> with an <c>int</c> runs the one for a <c>long</c>.
    /// </summary>
    private static Choice ChoiceOfReplaced(CilMethod method, CilMethod[] others)
    {
        bool isOnly = true;
        (CodeAssembly assembly, TypeDefinitionHandle type) = (method.Assembly, method.DeclaringType);
        CilContext context = new(method.Context.OfType, []);
        while (true)
        {
            others = [.. others.Where(static o => !IsReplacing(o))];
            // Here stands the one that C# looks for. What else is here competes with it, and it has the exact types.
            if (others.Any(o => HaveOneList(o, method))) return isOnly && others.Length == 1 ? Choice.ByName : Choice.ByTypes;
            if (others.Any(o => !CannotTake(o, method))) return Choice.Unknown;
            isOnly &= others.Length == 0;
            EntityHandle above = assembly.Metadata.GetTypeDefinition(type).BaseType;
            if (above.IsNil) return Choice.Unknown;
            CilType next = CilMethod.TypeAt(assembly, above, context);
            (assembly, type) = CilMethod.DefinitionOf(next, assembly);
            context = new CilContext(next.Arguments, []);
            others = [.. OthersIn(assembly, type, context, method)];
            if (others.Any(HasPriority)) return Choice.Unknown;
        }
    }

    /// <summary>Whether a method stands in the place of an inherited one, as C# writes it with <c>override</c>.</summary>
    private static bool IsReplacing(CilMethod method) => method.IsVirtual && (method.Definition.Attributes & MethodAttributes.NewSlot) == 0;

    /// <summary>The other methods in a type that C# could take for a call of this one. Nobody outside can use a constructor that only the type and those below it see, as the one with which a record makes a copy.</summary>
    private static IEnumerable<CilMethod> OthersIn(CodeAssembly assembly, TypeDefinitionHandle type, CilContext context, CilMethod method)
        => CilMethod.OfType(assembly, type, method.Name).Where(m => !(m.Assembly == method.Assembly && m.Handle == method.Handle) && CanTake(m, method.Signature.ParameterTypes.Length)
            && !(method.IsConstructor && (m.Definition.Attributes & MethodAttributes.MemberAccessMask) is MethodAttributes.Private or MethodAttributes.Family or MethodAttributes.FamANDAssem))
            .Select(m => context.OfType.Count == 0 ? m : new CilMethod(assembly, m.Handle, context));

    /// <summary>Whether a call can give a method so many things.</summary>
    private static bool CanTake(CilMethod method, int given)
    {
        int all = method.Signature.ParameterTypes.Length;
        var canBeLeftOut = new bool[all];
        bool takesMore = false;
        foreach (ParameterHandle handle in method.Definition.GetParameters())
        {
            Parameter parameter = method.Assembly.Metadata.GetParameter(handle);
            if (parameter.SequenceNumber < 1 || parameter.SequenceNumber > all) continue;
            bool isList = parameter.SequenceNumber == all && parameter.GetCustomAttributes() is var marks
                && (method.Assembly.HasAttribute(marks, "System.ParamArrayAttribute") || method.Assembly.HasAttribute(marks, "System.Runtime.CompilerServices.ParamCollectionAttribute"));
            canBeLeftOut[parameter.SequenceNumber - 1] = isList || (parameter.Attributes & ParameterAttributes.Optional) != 0;
            takesMore |= isList;
        }
        return given > all ? takesMore : canBeLeftOut[given..].All(static c => c);
    }

    /// <summary>Whether C# has no way to make what the one method is given into what the other one takes: nothing becomes another type by itself when all that is known of it is that it is an <c>object</c>.</summary>
    private static bool CannotTake(CilMethod other, CilMethod method)
        => other.Signature.ParameterTypes.Length == method.Signature.ParameterTypes.Length
            && other.Signature.ParameterTypes.Zip(method.Signature.ParameterTypes).Any(static p => p.Second.Is(PrimitiveTypeCode.Object) && p.First.Kind is CilTypeKind.Primitive or CilTypeKind.Named && !p.First.Is(PrimitiveTypeCode.Object));

    private static bool HaveOneList(CilMethod a, CilMethod b) => a.Signature.ParameterTypes.Length == b.Signature.ParameterTypes.Length && a.Signature.ParameterTypes.Zip(b.Signature.ParameterTypes).All(static p => p.First.SameAs(p.Second));

    /// <summary>Whether a library has said which of its methods C# takes before others.</summary>
    private static bool HasPriority(CilMethod method)
    {
        const string Mark = "System.Runtime.CompilerServices.OverloadResolutionPriorityAttribute";
        return method.Assembly.HasAttribute(method.Definition.GetCustomAttributes(), Mark) || (PropertyOf(method) is { } property && method.Assembly.HasAttribute(property.GetCustomAttributes(), Mark));
    }

    private static bool IsConversion(string name) => name is "op_Implicit" or "op_Explicit" or "op_CheckedExplicit";

    /// <summary>The definition of a type that stands in this assembly.</summary>
    private static TypeDefinitionHandle? DefinitionHere(CilType type, CodeAssembly here)
    {
        if (type.IsPlace) type = type.Element!;
        if (type.Kind == CilTypeKind.Generic) type = type.Element!;
        return type.Kind == CilTypeKind.Named && type.Assembly!.Resolve(type.Handle) is var (assembly, handle) && assembly == here ? handle : null;
    }

    /// <summary>For a member that a type has only as that of an interface, the one of the interface. C# calls it on nothing else. Null for all others.</summary>
    /// <exception cref="NotModeledException">Nobody here knows the interface.</exception>
    private static CilMethod? InterfaceMethodOf(CilMethod method)
    {
        if (method.IsStatic || method.IsConstructor || !method.Name.Contains('.', StringComparison.Ordinal)) return null;
        MetadataReader metadata = method.Assembly.Metadata;
        foreach (MethodImplementationHandle handle in Around(method).GetMethodImplementations())
        {
            MethodImplementation pair = metadata.GetMethodImplementation(handle);
            if (pair.MethodBody == method.Handle && CilMethod.Resolve(method.Assembly, pair.MethodDeclaration, method.Context) is var declared && declared.Name == NameIn(method) && CodeTypes.IsInterface(declared.Assembly, declared.DeclaringType)) return declared;
        }
        return null;
    }

    /// <summary>Whether a <c>new</c> with a list and nothing behind it makes an object. It makes none of an abstract class, and where C# asks for members the constructor has a mark.</summary>
    private static bool CanBeMade(CilMethod constructor)
        => (Around(constructor).Attributes & TypeAttributes.Abstract) == 0 && !constructor.Assembly.HasAttribute(constructor.Definition.GetCustomAttributes(), "System.Runtime.CompilerServices.CompilerFeatureRequiredAttribute");

    /// <summary>Whether C# can have this as a name. A compiler takes others for what it makes itself.</summary>
    public static bool IsName(string name) => name.Length > 0 && (char.IsLetter(name[0]) || name[0] == '_') && name.All(static c => char.IsLetterOrDigit(c) || c == '_');

    private static string[] TypeNames(CilMethod method) => CodeTypes.WithoutNumbers(method.Assembly.NameOf(method.DeclaringType)).Split('.');

    private static TypeDefinition Around(CilMethod method) => method.Assembly.Metadata.GetTypeDefinition(method.DeclaringType);

    /// <summary>The type of a method without its namespace, and with the types around it.</summary>
    private static string TypeOf(CilMethod method)
    {
        MetadataReader metadata = method.Assembly.Metadata;
        TypeDefinition outer = Around(method);
        while (!outer.GetDeclaringType().IsNil) outer = metadata.GetTypeDefinition(outer.GetDeclaringType());
        string space = metadata.GetString(outer.Namespace), name = method.Assembly.NameOf(method.DeclaringType);
        return CodeText.TypeOf(space.Length == 0 ? name : name[(space.Length + 1)..], method.Context.OfType);
    }

    /// <summary>What a static call begins with, and a variable with this name would hide.</summary>
    public static string? BeginningOf(CilMethod method) => method.IsStatic ? TypeOf(method).Split('.', '<')[0].TrimStart('@') : null;

    /// <summary>All names that the types have which a sentence about a method can name: its own, those of its parameters and of its result, each with the types and namespaces around it. What we call something ourselves is none of them.</summary>
    public static IEnumerable<string> NamesOfTypes(CilMethod method)
    {
        return [.. TypeNames(method), .. method.Signature.ParameterTypes.Append(method.Signature.ReturnType).Concat(method.Context.OfType).Concat(method.TypeArguments).SelectMany(Of)];

        static IEnumerable<string> Of(CilType type)
            => type.IsPlace || type.Kind == CilTypeKind.Array ? Of(type.Element!)
                : type.Kind is CilTypeKind.Named or CilTypeKind.Generic ? [.. CodeTypes.WithoutNumbers((type.Kind == CilTypeKind.Generic ? type.Element! : type).Text).Split('.'), .. type.Kind == CilTypeKind.Generic ? type.Arguments.SelectMany(Of) : []] : [];
    }

    /// <summary>The property that is read or written by a method.</summary>
    private static PropertyDefinition? PropertyOf(CilMethod method)
    {
        if (!method.HasSpecialName) return null;
        foreach (PropertyDefinitionHandle handle in Around(method).GetProperties())
            if (method.Assembly.Metadata.GetPropertyDefinition(handle) is var property && property.GetAccessors() is var both && (both.Getter == method.Handle || both.Setter == method.Handle)) return property;
        return null;
    }

    /// <summary>The name of the property that C# reads with <c>[ ]</c>.</summary>
    private static string? DefaultMemberOf(CilMethod method)
    {
        MetadataReader metadata = method.Assembly.Metadata;
        foreach (CustomAttributeHandle handle in Around(method).GetCustomAttributes())
        {
            if (method.Assembly.AttributeName(handle) != "System.Reflection.DefaultMemberAttribute") continue;
            BlobReader value = metadata.GetBlobReader(metadata.GetCustomAttribute(handle).Value);
            // Each begins with a 1 in two bytes.
            return value.Length > 2 && value.ReadUInt16() == 1 ? value.ReadSerializedString() : null;
        }
        return null;
    }

    /// <summary>The name of a method without that of an interface before it.</summary>
    private static string NameIn(CilMethod method) => method.Name[(method.Name.LastIndexOf('.') + 1)..];

    /// <summary>An operand, or what a method is called on.</summary>
    private static string InBrackets(string text) => IsOne(text) ? text : $"({text})";

    /// <summary>Whether a text is one thing, whatever stands beside it: a name, a call, a text in quotes or a new object. All others have a sign or a type at the beginning, or an operator.</summary>
    private static bool IsOne(string text) => text.Length > 0 && text[0] is not ('(' or '[' or '-' or '+' or '!' or '~') && !HasOperator(text);

    /// <summary>Whether a text has an operator between two operands that is in no brackets, as <c>x == 0</c> has. A cast before it would take the first operand only. Such an operator has a space beside it, and nothing else has one outside of brackets.</summary>
    public static bool HasOperator(string text)
    {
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
            else if (c == ' ' && open.Count == 0 && !(isNew && i + 1 < text.Length && text[i + 1] == '{')) return true;
        }
        return false;
    }
}
