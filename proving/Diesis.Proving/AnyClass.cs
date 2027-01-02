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
/// Type parameters for which any class can stand: a class, an interface, an array or a delegate. .NET has one code for all of them, and a method has one model for all of them, which gets the names of the types.
/// </summary>
/// <remarks>
/// Such a type is written with an exclamation mark, as <c>List&lt;!T&gt;</c>. Two types with different texts can then be one: <c>T</c> can be <c>string</c>. So whoever compares types asks here, and gets an answer only where it is the
/// same for all that can stand there.
/// </remarks>
internal static class AnyClass
{
    /// <summary>What the text of such a type begins with. No type of a file has it.</summary>
    public const char Mark = '!';

    private static CilType Named(string name) => new(CilTypeKind.AnyClass, Mark + name);

    /// <summary>The name of a type parameter, without the mark.</summary>
    public static string NameOf(CilType parameter) => parameter.Text[1..];

    /// <summary>A text with such types in it, with something else in the place of each mark.</summary>
    public static string Shown(string text, string mark = "")
    {
        if (!text.Contains(Mark, StringComparison.Ordinal)) return text;
        var shown = new StringBuilder();
        // The mark stands before a letter. What a file writes as `!0` is something else.
        for (int i = 0; i < text.Length; i++) shown.Append(text[i] == Mark && i + 1 < text.Length && char.IsAsciiLetter(text[i + 1]) ? mark : text[i].ToString());
        return shown.ToString();
    }

    /// <summary>
    /// A text that is meant for each class in the place of each parameter: <c>Box&lt;any T&gt;</c>. A method has what is asked of it, and what is asked of all that it calls. There <c>T</c> is something else, as <c>List&lt;T&gt;</c>, so a
    /// text with nothing but <c>T</c> would say less than is asked.
    /// </summary>
    public static string ForAll(string text) => Shown(text, "any ");

    /// <summary>Whether a type has such a parameter in it.</summary>
    public static bool IsIn(CilType type) => type.Text.Contains(Mark, StringComparison.Ordinal) && (type.Kind == CilTypeKind.AnyClass || type.Arguments.Any(IsIn) || (type.Element is { } element && IsIn(element)));

    public static bool IsIn(CilMethod method) => method.Context.OfType.Any(IsIn) || method.Context.OfMethod.Any(IsIn);

    /// <summary>
    /// The parameters of a method for which any class can stand, each once and in the order of the declaration. Behind them stand those of its user, when the method has a model for this use and what comes to its calls has one of these in it.
    /// </summary>
    public static IReadOnlyList<CilType> ParametersOf(CilMethod method)
    {
        List<CilType> own = IsIn(method) ? ParametersOf([.. method.Context.OfType, .. method.Context.OfMethod]) : [];
        return method.Arrivals is { IsOfUser: false } arrivals ? [.. own, .. arrivals.NamesIn(method)] : own;
    }

    /// <summary>The same of some types.</summary>
    public static List<CilType> ParametersOf(IEnumerable<CilType> types)
    {
        var found = new List<CilType>();
        foreach (CilType type in types) Add(type);
        return found;

        void Add(CilType type)
        {
            if (type.Kind == CilTypeKind.AnyClass && !found.Exists(f => f.Text == type.Text)) found.Add(type);
            if (type.Element is { } element) Add(element);
            foreach (CilType argument in type.Arguments) Add(argument);
        }
    }

    // ---- models for many types ------------------------------------------------------------

    /// <summary>The model that a call uses when there are such parameters in its types: that for all classes where it has a class, with the types that stand there.</summary>
    /// <remarks>
    /// <para>
    /// In <c>Box&lt;List&lt;T&gt;&gt;</c> a class stands for the parameter of <c>Box</c>, and it is given as such. So a method that calls itself with a longer type each time still has one model, and what is known of a model does not depend on
    /// who calls the method.
    /// </para>
    /// <para>
    /// A struct stays what it is, and only a class in it becomes a parameter. Then the types can belong together: in <c>Cache&lt;K, Item&lt;K&gt;, Policy&lt;K&gt;&gt;</c> the struct has the interface that is asked of it only for this <c>K</c>
    /// and this <c>Item</c>. So where there is such a struct, one class is one parameter wherever it stands, and a class with a parameter in it that also stands elsewhere is left as it is.
    /// </para>
    /// </remarks>
    /// <exception cref="NotModeledException">A pointer stands for a type parameter.</exception>
    public static (CilMethod Method, IReadOnlyList<CilType> Types) Shared(CilMethod called)
    {
        if (!IsIn(called)) return (called, []);
        CilType[] all = [.. called.Context.OfType, .. called.Context.OfMethod];
        bool belongTogether = all.Any(static t => IsIn(t) && !IsClass(t));
        CilType[] classes = belongTogether ? [.. all.SelectMany(ClassesIn).DistinctBy(static t => t.Text)] : [];
        var names = new Names(called);
        var types = new List<CilType>();
        var given = new Dictionary<string, CilType>();
        var context = new CilContext([.. called.Context.OfType.Select((t, i) => Open(t, names.OfType[i]))], [.. called.Context.OfMethod.Select((t, i) => Open(t, names.OfMethod[i]))]);
        return (new CilMethod(called.Assembly, called.Handle, context, called.Functions, called.Initializer, called.KnownTypes) { On = called.On }, types);

        CilType Open(CilType type, string name)
        {
            if (!IsIn(type)) return type;
            if (IsClass(type) && !IsShared(type))
            {
                if (belongTogether && given.TryGetValue(type.Text, out CilType? there)) return there;
                types.Add(type);
                return given[type.Text] = names.New(name);
            }
            if (type.Kind == CilTypeKind.Array) return called.Assembly.Types.GetSZArrayType(Open(type.Element!, name));
            if (type is not { Kind: CilTypeKind.Generic, Assembly: null, Element: { } declared }) throw new NotModeledException($"{type.Text} for a type parameter", called.Display);
            return called.Assembly.Types.GetGenericInstantiation(declared, [.. type.Arguments.Select(a => Open(a, name))]);
        }

        // Whether a class has a parameter in it that also stands in another one.
        bool IsShared(CilType type)
            => type.Kind is CilTypeKind.Generic or CilTypeKind.Array && belongTogether && classes.Any(c => c.Text != type.Text && ParametersOf([c]).Any(p => IsPartOf(p, type)));
    }

    /// <summary>The largest parts of a type that are classes with a parameter in them.</summary>
    private static IEnumerable<CilType> ClassesIn(CilType type) => !IsIn(type) ? [] : IsClass(type) ? [type] : type.Arguments.SelectMany(ClassesIn);

    /// <summary>Whether a variable of a type that has such a parameter in it holds an object.</summary>
    private static bool IsClass(CilType type) => type.Kind is CilTypeKind.AnyClass or CilTypeKind.Array || (type.Kind == CilTypeKind.Other && type.Text.EndsWith(']')) || (type.Kind == CilTypeKind.Generic && !CodeTypes.IsStruct(type));

    /// <summary>The method for some choices of its type parameters, and for all classes where there is none.</summary>
    /// <param name="declared">The method as the file has it.</param>
    /// <param name="chosen">For each type parameter, those of the type first, what stands for it, or null for every class.</param>
    /// <exception cref="NotModeledException">No class can stand for one of these.</exception>
    public static CilMethod Of(CilMethod declared, IReadOnlyList<CilType?> chosen)
    {
        (GenericParameter Parameter, bool IsOfType)[] parameters = [.. ParametersIn(declared)];
        if (chosen.Count != parameters.Length) throw new ArgumentException($"{declared.Display} has {parameters.Length} type parameters.", nameof(chosen));
        var names = new Names(declared, ParametersOf([.. chosen.OfType<CilType>()]));
        var all = new List<CilType>();
        for (int i = 0; i < parameters.Length; i++)
        {
            if (chosen[i] is null && !CanBeClass(declared.Assembly, parameters[i].Parameter)) throw new NotModeledException("a type parameter for which no class can stand", declared.Display);
            int ofType = names.OfType.Length;
            all.Add(chosen[i] ?? names.New(parameters[i].IsOfType ? names.OfType[i] : names.OfMethod[i - ofType]));
        }
        return new CilMethod(declared.Assembly, declared.Handle, new CilContext([.. all.Take(names.OfType.Length)], [.. all.Skip(names.OfType.Length)]));
    }

    /// <summary>The type parameters of a method, those of its type first.</summary>
    public static IEnumerable<(GenericParameter Parameter, bool IsOfType)> ParametersIn(CilMethod method)
    {
        MetadataReader metadata = method.Assembly.Metadata;
        return metadata.GetTypeDefinition(method.DeclaringType).GetGenericParameters().Select(h => (metadata.GetGenericParameter(h), true))
            .Concat(metadata.GetMethodDefinition(method.Handle).GetGenericParameters().Select(h => (metadata.GetGenericParameter(h), false)));
    }

    /// <summary>Whether a class can stand for a type parameter. It cannot with <c>struct</c>, <c>unmanaged</c> or an enum behind its <c>where</c>.</summary>
    public static bool CanBeClass(CodeAssembly assembly, GenericParameter parameter)
    {
        if ((parameter.Attributes & GenericParameterAttributes.NotNullableValueTypeConstraint) != 0) return false;
        foreach (GenericParameterConstraintHandle handle in parameter.GetConstraints())
        {
            EntityHandle asked = assembly.Metadata.GetGenericParameterConstraint(handle).Type;
            // `Enum` and `ValueType` are classes themselves, but nobody can put them where C# asks for something below them and a value.
            if (asked.Kind is HandleKind.TypeReference or HandleKind.TypeDefinition && assembly.IsOfCoreLib(asked) && assembly.NameOf(asked) == "System.Enum") return false;
        }
        return true;
    }

    /// <summary>A type parameter with a name that no other one has.</summary>
    /// <param name="wish">The name that the file has for it.</param>
    /// <param name="used">The names that are taken.</param>
    public static CilType New(string wish, HashSet<string> used)
    {
        // A file can have any letters there, or none.
        string name = string.Concat(wish.Where(static c => char.IsAsciiLetterOrDigit(c) || c == '_'));
        if (name.Length == 0 || !char.IsAsciiLetter(name[0])) name = "T" + name;
        string one = name;
        for (int i = 1; !used.Add(one); i++) one = $"{name}_{i}";
        return Named(one);
    }

    /// <summary>Gives names to the type parameters of a method, as the file has them.</summary>
    private sealed class Names
    {
        private readonly HashSet<string> _used = [];

        public string[] OfType { get; }

        public string[] OfMethod { get; }

        /// <param name="method">The method.</param>
        /// <param name="taken">Parameters whose names no other one may have.</param>
        public Names(CilMethod method, IEnumerable<CilType>? taken = null)
        {
            foreach (CilType one in taken ?? []) _used.Add(NameOf(one));
            MetadataReader metadata = method.Assembly.Metadata;
            OfType = [.. ParametersIn(method).Where(static p => p.IsOfType).Select(p => metadata.GetString(p.Parameter.Name))];
            OfMethod = [.. ParametersIn(method).Where(static p => !p.IsOfType).Select(p => metadata.GetString(p.Parameter.Name))];
        }

        public CilType New(string wish) => AnyClass.New(wish, _used);
    }

    // ---- two types ------------------------------------------------------------------------

    /// <summary>What has to stand for the type parameters so that two types are one.</summary>
    /// <returns>For some parameters the type that each has to be, or null when the two are never one. With none of them, they always are.</returns>
    public static IReadOnlyList<(CilType Parameter, CilType Is)>? WhenOne(CilType a, CilType b)
    {
        var needed = new List<(CilType, CilType)>();
        return Add(a, b) ? needed : null;

        bool Add(CilType x, CilType y)
        {
            (x, y) = (CodeTypes.AsInSignature(MemoryLayouts.Unmarked(x)), CodeTypes.AsInSignature(MemoryLayouts.Unmarked(y)));
            if (CodeLibrary.IsOne(x, y)) return true;
            if (!IsIn(x) && !IsIn(y)) return false;
            if (y.Kind == CilTypeKind.AnyClass && x.Kind != CilTypeKind.AnyClass) (x, y) = (y, x);
            if (x.Kind == CilTypeKind.AnyClass)
            {
                // A type is never a part of itself, and no struct stands there.
                if (IsPartOf(x, y) || CodeTypes.IsStruct(y) || (y.Kind == CilTypeKind.Other && !y.Text.EndsWith(']')) || y.Is(PrimitiveTypeCode.Void)) return false;
                needed.Add((x, y));
                return true;
            }
            if (x.Kind != y.Kind || x.Element is not { } first || y.Element is not { } second) return false;
            if (x.Kind != CilTypeKind.Generic) return x.Text[first.Text.Length..] == y.Text[second.Text.Length..] && Add(first, second);
            return CodeLibrary.IsOne(first, second) && x.Arguments.Length == y.Arguments.Length && x.Arguments.Zip(y.Arguments).All(p => Add(p.First, p.Second));
        }
    }

    /// <summary>Whether a type is another one with something put in for the type parameters that a file writes as <c>!0</c>.</summary>
    /// <param name="written">The type with these parameters.</param>
    /// <param name="type">The other one.</param>
    /// <param name="found">What stands for them, by their texts.</param>
    public static bool Matches(CilType written, CilType type, Dictionary<string, CilType> found)
    {
        if (written.Kind == CilTypeKind.Other && written.Element is null && written.Text.StartsWith(Mark)) return found.TryAdd(written.Text, type) || CodeLibrary.IsOne(found[written.Text], type);
        if (CodeLibrary.IsOne(written, type)) return true;
        if (written.Kind != type.Kind || written.Element is not { } first || type.Element is not { } second) return false;
        if (written.Kind != CilTypeKind.Generic) return written.Text[first.Text.Length..] == type.Text[second.Text.Length..] && Matches(first, second, found);
        return CodeLibrary.IsOne(first, second) && written.Arguments.Length == type.Arguments.Length && written.Arguments.Zip(type.Arguments).All(p => Matches(p.First, p.Second, found));
    }

    private static bool IsPartOf(CilType parameter, CilType type) => type.Text == parameter.Text || type.Arguments.Any(a => IsPartOf(parameter, a)) || (type.Element is { } element && IsPartOf(parameter, element));

    /// <summary>Whether two types can be one. False only when nothing that stands for the type parameters makes them one.</summary>
    public static bool MayBeOne(CilType a, CilType b) => WhenOne(a, b) is not null;

    /// <summary>The method for every class where one stands for a type parameter, and for the same structs. Null when there is no class.</summary>
    public static CilMethod? InPlaceOfClasses(CilMethod method)
    {
        CilType?[] chosen = [.. method.Context.OfType.Concat(method.TypeArguments).Select(static t => CodeTypes.IsStruct(t) ? t : null)];
        return method.IsOpen || IsIn(method) || !chosen.Contains(null) || Of(new CilMethod(method.Assembly, method.Handle), chosen) is not { } many || !Covers(many, method) ? null : many;
    }

    /// <summary>Whether a method for every class is, for the right ones, a method for some types. Both are of one declaration.</summary>
    public static bool Covers(CilMethod many, CilMethod one)
    {
        if (!IsIn(many) || IsIn(one) || many.Context.OfType.Count != one.Context.OfType.Count || many.TypeArguments.Count != one.TypeArguments.Count) return false;
        var found = new Dictionary<string, CilType>();
        return many.Context.OfType.Concat(many.TypeArguments).Zip(one.Context.OfType.Concat(one.TypeArguments))
            .All(p => WhenOne(p.First, p.Second)?.All(needed => found.TryAdd(needed.Parameter.Text, needed.Is) || CodeLibrary.IsOne(found[needed.Parameter.Text], needed.Is)) == true);
    }

    // ---- names ----------------------------------------------------------------------------

    /// <summary>The name of a type in parts, one after the other: texts, and the parameters between them, as the names have them.</summary>
    /// <remarks>No name of a type that a file defines has the mark in it. See <see cref="CodeLibrary.NameOf(CilType)"/>.</remarks>
    public static IEnumerable<(string Text, bool IsParameter)> PartsOf(string name)
    {
        for (int i = 0, end; i < name.Length; i = end)
        {
            bool isParameter = name[i] == Mark;
            for (end = i + 1; end < name.Length && (isParameter ? char.IsAsciiLetterOrDigit(name[end]) || name[end] == '_' : name[end] != Mark);) end++;
            yield return (name[i..end], isParameter);
        }
    }
}
