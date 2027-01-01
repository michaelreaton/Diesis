// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using System.Reflection.Metadata;
using System.Text;

namespace Diesis.Proving;

/// <summary>
/// A method as a person names it, with what stands for its type parameters: <c>Shop.Box&lt;T&gt;.Has</c> or <c>Shop.Box&lt;&gt;.Has</c> for every class at once, <c>Shop.Box&lt;int&gt;.Has</c> or <c>Shop.Sorter.Sort&lt;System.Guid&gt;</c>
/// for one type. Without brackets, a generic method is meant for every class.
/// </summary>
/// <param name="Plain">The name as the file has it, without the types: <c>Shop.Box`1.Has</c>.</param>
/// <param name="OfType">What stands for the type parameters of its type, those of the types around it first.</param>
/// <param name="OfMethod">What stands for those of the method itself. Null when the name does not say it.</param>
/// <param name="Parameters">The types of its parameters, in round brackets, or empty.</param>
internal sealed record MethodName(string Plain, IReadOnlyList<string> OfType, IReadOnlyList<string>? OfMethod, string Parameters)
{
    /// <summary>Reads a name. One without type arguments stays as it is.</summary>
    /// <exception cref="NotModeledException">A bracket is not closed.</exception>
    public static MethodName Read(string name)
    {
        var plain = new StringBuilder();
        var ofType = new List<string>();
        string[]? last = null;
        int at = 0;
        while (at < name.Length && name[at] != '(')
        {
            if (name[at] == '<' && at > 0 && name[at - 1] != '.')
            {
                int end = End(name, at);
                last = Parts(name[(at + 1)..end]);
                at = end + 1;
                continue;
            }
            if (last is not null)
            {
                plain.Append('`').Append(last.Length);
                ofType.AddRange(last);
                last = null;
            }
            // What the compiler names itself has such a bracket at the beginning of a part, and that is no list of types.
            int next = name[at] == '<' ? End(name, at) + 1 : at + 1;
            plain.Append(name, at, next - at);
            at = next;
        }
        return new MethodName(plain.ToString(), ofType, last, name[at..]);
    }

    /// <summary>Where the bracket that begins at a place is closed.</summary>
    private static int End(string name, int begin)
    {
        int depth = 0;
        for (int i = begin; i < name.Length; i++)
        {
            if (name[i] is '<' or '(') depth++;
            if (name[i] is '>' or ')' && --depth == 0) return i;
        }
        throw new NotModeledException("a name with a bracket that is not closed", name);
    }

    /// <summary>The parts between commas that are in no bracket.</summary>
    private static string[] Parts(string text)
    {
        var parts = new List<string>();
        int depth = 0, from = 0;
        for (int i = 0; i < text.Length; i++)
        {
            if (text[i] is '<' or '(' or '[') depth++;
            else if (text[i] is '>' or ')' or ']') depth--;
            else if (text[i] == ',' && depth == 0)
            {
                parts.Add(text[from..i].Trim());
                from = i + 1;
            }
        }
        return [.. parts, text[from..].Trim()];
    }

    /// <summary>Whether the name says a type or a method with its types.</summary>
    public bool HasTypes => OfType.Count > 0 || OfMethod is not null;

    /// <summary>The same name for a type and all of its methods: <c>Shop.Box&lt;int&gt;</c>.</summary>
    public MethodName ForWholeType() => new(Plain + (OfMethod is { } last ? $"`{last.Count}" : ""), [.. OfType, .. OfMethod ?? []], null, "");

    /// <summary>A generic method with the types that a name gives it.</summary>
    /// <param name="declared">The method as the file has it.</param>
    /// <returns>The method, or null when it has another number of type parameters than the name says.</returns>
    /// <exception cref="NotModeledException">There is no such type, .NET lets it not stand there, or no class can stand there and the name says no struct.</exception>
    public CilMethod? Choose(CilMethod declared)
    {
        (GenericParameter Parameter, bool IsOfType)[] parameters = [.. AnyClass.ParametersIn(declared)];
        int ofType = parameters.Count(static p => p.IsOfType);
        // A name with the bare number, as `Shop.Box`1.Has`, says nothing of the types.
        if ((OfType.Count > 0 && OfType.Count != ofType) || (OfMethod is { } own && own.Count != parameters.Length - ofType)) return null;
        if (parameters.Length == 0) return declared;
        string[] texts = [.. OfType.Count > 0 ? OfType : Enumerable.Repeat("", ofType), .. OfMethod ?? Enumerable.Repeat("", parameters.Length - ofType)];
        var chosen = new CilType?[parameters.Length];
        bool[] isStandIn = [.. texts.Select(static t => t == "struct")];
        for (int i = 0; i < parameters.Length; i++)
        {
            string name = declared.Assembly.Metadata.GetString(parameters[i].Parameter.Name);
            if (isStandIn[i]) continue;
            bool isAny = texts[i].Length == 0 || texts[i] == name;
            if (isAny && !AnyClass.CanBeClass(declared.Assembly, parameters[i].Parameter))
                throw new NotModeledException($"the type parameter {name}, for which only a struct can stand (name one in its place{Example(declared, parameters)}),", declared.Display);
            if (!isAny) chosen[i] = TypeNamed(declared.Assembly, texts[i]) ?? throw new NotModeledException($"the type {texts[i]}, which is not there (its name needs the namespace),", declared.Display);
        }
        if (isStandIn.Contains(true)) chosen = TypeChoices.WithStandIns(declared, chosen, isStandIn) ?? throw new NotModeledException($"<{string.Join(", ", texts)}>, which .NET does not let stand", declared.Display);
        if (!TypeChoices.Fit(declared, chosen)) throw new NotModeledException($"<{string.Join(", ", texts)}>, which .NET does not let stand", declared.Display);
        return AnyClass.Of(declared, chosen);
    }

    /// <summary>Types that fit a method, written as a name has them. Nothing when none are found, or none that a name can say.</summary>
    private static string Example(CilMethod declared, (GenericParameter Parameter, bool IsOfType)[] parameters)
    {
        string[][] all = [.. TypeChoices.ExamplesFor(declared).Select(c => c.Context.OfType.Concat(c.TypeArguments).Select((t, i) => t.Kind == CilTypeKind.AnyClass ? declared.Assembly.Metadata.GetString(parameters[i].Parameter.Name) : StandIns.IsOne(t) ? "struct" : t.Text).ToArray())
            .Where(static types => !Array.Exists(types, static t => t.Contains(AnyClass.Mark, StringComparison.Ordinal)))];
        if ((Array.Find(all, static types => Array.Exists(types, static t => t == "int")) ?? all.FirstOrDefault()) is not { } types) return "";
        string ofType = string.Join(", ", types.Where((_, i) => parameters[i].IsOfType)), ofMethod = string.Join(", ", types.Where((_, i) => !parameters[i].IsOfType));
        return ofType.Length == 0 ? $", as in <{ofMethod}>" : ofMethod.Length == 0 ? $", as in <{ofType}>.{declared.Name}" : $", as in <{ofType}>.{declared.Name}<{ofMethod}>";
    }

    /// <summary>Those of some methods that have the types and the parameters that the name says.</summary>
    /// <param name="declared">The methods as the file has them.</param>
    /// <param name="refused">Is told of each for which the types cannot stand.</param>
    public List<CilMethod> ChooseAmong(IEnumerable<CilMethod> declared, Action<NotModeledException> refused)
    {
        var found = new List<CilMethod>();
        foreach (CilMethod one in declared)
        {
            try
            {
                if (Choose(one) is { } chosen && HasParameters(chosen)) found.Add(chosen);
            }
            catch (NotModeledException problem)
            {
                refused(problem);
            }
        }
        return found;
    }

    /// <summary>A generic method for every class at once. One without type parameters, or with types in their place, stays as it is.</summary>
    /// <exception cref="NotModeledException">For one of the type parameters only a struct can stand.</exception>
    public static CilMethod ForAnyClass(CilMethod method) => method.IsOpen ? new MethodName("", [], null, "").Choose(method)! : method;

    /// <summary>Whether a method has the parameters that the name says, or the name says none.</summary>
    public bool HasParameters(CilMethod method)
    {
        return Parameters.Length == 0 || Without(Parameters) == Without($"({string.Join(',', method.Signature.ParameterTypes.Select(static p => AnyClass.Shown(p.Text)))})");

        static string Without(string text) => text.Replace(" ", "", StringComparison.Ordinal);
    }

    // ---- types ----------------------------------------------------------------------------

    /// <summary>A type as C# writes it, with its namespace. Null when there is none.</summary>
    /// <param name="assembly">Where to begin to look. After it come those that it refers to, and those that these refer to.</param>
    /// <param name="text">The type.</param>
    public static CilType? TypeNamed(CodeAssembly assembly, string text)
    {
        text = text.Trim();
        CodeAssembly core = assembly.Library.Load("System.Private.CoreLib");
        if (text.EndsWith("[]", StringComparison.Ordinal)) return TypeNamed(assembly, text[..^2]) is { } element ? assembly.Types.GetSZArrayType(element) : null;
        if (text.EndsWith('?')) return TypeNamed(assembly, text[..^1]) is { } content ? CodeTypes.IsStruct(content) ? Generic("System.Nullable`1", [content]) : content : null;
        if (text.StartsWith('(') && text.EndsWith(')') && Parts(text[1..^1]) is { Length: > 1 and < 8 } parts) return All(parts) is { } inside ? Generic($"System.ValueTuple`{parts.Length}", inside) : null;
        PrimitiveTypeCode? primitive = text switch
        {
            "bool" => PrimitiveTypeCode.Boolean, "char" => PrimitiveTypeCode.Char, "sbyte" => PrimitiveTypeCode.SByte, "byte" => PrimitiveTypeCode.Byte, "short" => PrimitiveTypeCode.Int16, "ushort" => PrimitiveTypeCode.UInt16,
            "int" => PrimitiveTypeCode.Int32, "uint" => PrimitiveTypeCode.UInt32, "long" => PrimitiveTypeCode.Int64, "ulong" => PrimitiveTypeCode.UInt64, "float" => PrimitiveTypeCode.Single, "double" => PrimitiveTypeCode.Double,
            "nint" => PrimitiveTypeCode.IntPtr, "nuint" => PrimitiveTypeCode.UIntPtr, "string" => PrimitiveTypeCode.String, "object" => PrimitiveTypeCode.Object, _ => null,
        };
        if (primitive is { } code) return core.Types.GetPrimitiveType(code);
        if (text == "decimal") text = "System.Decimal";
        // `A.B<int>.C<string>` is a type in a type, and the inner one has both type arguments.
        MethodName name = Read(text);
        string[] arguments = [.. name.OfType, .. name.OfMethod ?? []];
        string plain = name.Plain + (name.OfMethod is { } last ? $"`{last.Count}" : "");
        return arguments.Length == 0 ? Declared(plain) : All(arguments) is { } types ? Generic(plain, types) : null;

        CilType[]? All(IEnumerable<string> texts)
        {
            CilType?[] all = [.. texts.Select(t => TypeNamed(assembly, t))];
            return all.Contains(null) ? null : [.. all.Select(static t => t!)];
        }

        CilType? Generic(string plain, CilType[] types)
            => Declared(plain) is { } declared && CilMethod.DefinitionOf(declared, assembly) is var (home, handle) && home.Metadata.GetTypeDefinition(handle).GetGenericParameters().Count == types.Length
                ? assembly.Types.GetGenericInstantiation(declared, [.. types]) : null;

        CilType? Declared(string plain)
        {
            foreach (CodeAssembly one in WithReferences(assembly, core))
            {
                if (!one.TryFindType(plain, out TypeDefinitionHandle handle)) continue;
                CilType found = one.Types.GetTypeFromDefinition(one.Metadata, handle, (byte)(CodeTypes.IsStruct(one, handle) ? SignatureTypeKind.ValueType : SignatureTypeKind.Class));
                // `System.Int32` is what a signature calls `int`.
                return CodeTypes.AsInSignature(found);
            }
            return null;
        }
    }

    /// <summary>An assembly, the core of .NET, and then all that these refer to, the near ones first.</summary>
    internal static IEnumerable<CodeAssembly> WithReferences(CodeAssembly assembly, CodeAssembly core)
    {
        var seen = new HashSet<string>(StringComparer.Ordinal) { assembly.Name };
        var open = new Queue<CodeAssembly>([assembly]);
        if (seen.Add(core.Name)) open.Enqueue(core);
        while (open.TryDequeue(out CodeAssembly? next))
        {
            yield return next;
            foreach (AssemblyReferenceHandle reference in next.Metadata.AssemblyReferences)
            {
                string name = next.Metadata.GetString(next.Metadata.GetAssemblyReference(reference).Name);
                if (!seen.Add(name)) continue;
                CodeAssembly? found = null;
                try
                {
                    found = assembly.Library.Load(name);
                }
                catch (Exception problem) when (problem is NotModeledException or BadImageFormatException)
                {
                    // An assembly that is not there has no type for anybody.
                }
                if (found is not null) open.Enqueue(found);
            }
        }
    }
}
