// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <summary>Which methods of a program a call can run that names a virtual one, by what is known of the object.</summary>
/// <param name="homes">The assemblies of the program, that of the test last. What stands in others is not asked about.</param>
internal sealed partial class MethodsOfObjects(IReadOnlyList<CodeAssembly> homes)
{
    private readonly Dictionary<(string Type, CilMethod Called), Answer> _below = [];
    private readonly Dictionary<CodeAssembly, ILookup<string, TypeDefinitionHandle>> _fillers = [];

    /// <param name="Named">What the type has for the method that is called, as far as the program says it: the method itself, or one in its place. Null when that stands in another library.</param>
    /// <param name="Below">What the types below have in its place.</param>
    /// <param name="OwnTypes">Those of these types that stand in the last assembly.</param>
    public sealed record Answer(IReadOnlyList<CilMethod> Named, IReadOnlyList<CilMethod> Below, IReadOnlyList<TypeDefinitionHandle> OwnTypes)
    {
        public IEnumerable<CilMethod> All => Named.Concat(Below);

        /// <summary>Whether an object of the type is of this class and of no other.</summary>
        public bool IsCertain { get; init; }

        /// <summary>Whether every object of the type has a method of the program in the place.</summary>
        public bool IsWhole { get; init; }
    }

    private readonly Dictionary<(CilMethod, bool), (TestWalk? Walk, NotModeledException? Problem)> _walks = [];

    /// <summary>What a method does with objects.</summary>
    /// <param name="method">A method that has code.</param>
    /// <param name="isGiven">Whether the code of the test calls it, and has looked at what it hands over.</param>
    /// <exception cref="NotModeledException">Its code cannot be followed.</exception>
    public TestWalk WalkOf(CilMethod method, bool isGiven)
    {
        if (!_walks.TryGetValue((method, isGiven), out (TestWalk? Walk, NotModeledException? Problem) known))
        {
            try
            {
                known.Walk = new TestWalk(this, method, isGiven).Run();
            }
            catch (NotModeledException problem)
            {
                known.Problem = problem;
            }
            catch (BadImageFormatException problem)
            {
                known.Problem = new NotModeledException($"a damaged method: {problem.Message}", method.Display);
            }
            _walks.Add((method, isGiven), known);
        }
        return known.Walk ?? throw new NotModeledException(known.Problem!.Construct, known.Problem.Method, known.Problem.Offset);
    }

    /// <summary>What runs on an object whose class is known.</summary>
    public IReadOnlyList<CilMethod> On(CilType exactly, CilMethod called)
        => DefinitionOf(exactly) is var (assembly, type) && IsHome(assembly) ? On(assembly, type, IsKnown(assembly, type, exactly.Arguments) ? exactly.Arguments : null, called) : [];

    /// <summary>What can run on an object of which only a type is known that it has, or not even that.</summary>
    public Answer Below(CilType? type, CilMethod called)
    {
        if (type is not null && (type.Kind == CilTypeKind.Array || type.Dimensions > 0 || type.Is(PrimitiveTypeCode.String) || HoldsNothing(type))) return new Answer([], [], []);
        (string, CilMethod) key = (type?.Key ?? "", called);
        if (!_below.TryGetValue(key, out Answer? known)) _below.Add(key, known = FindBelow(type, called));
        return known;
    }

    /// <summary>Whether types stand for all type parameters, and not type parameters of other code.</summary>
    private static bool IsKnown(CodeAssembly assembly, TypeDefinitionHandle type, IReadOnlyList<CilType>? arguments)
        => arguments is not null && arguments.Count == assembly.Metadata.GetTypeDefinition(type).GetGenericParameters().Count && !arguments.Any(static a => a.Text.Contains('!'));

    private Answer FindBelow(CilType? type, CilMethod called)
    {
        (CodeAssembly Assembly, TypeDefinitionHandle Type) declared = (called.Assembly, called.DeclaringType);
        (CodeAssembly Assembly, TypeDefinitionHandle Type, IReadOnlyList<CilType>? Arguments) at = (called.Assembly, called.DeclaringType, called.Context.OfType);
        HashSet<(CodeAssembly, TypeDefinitionHandle)>? also = null;
        // The type of the object says more than that of the method. When it says something else, an object has both.
        if (type is not null && DefinitionOf(type) is var (assembly, found))
        {
            if (IsAtOrBelow(assembly, found, declared)) at = (assembly, found, type.Arguments);
            else if (IsHome(assembly)) also = [.. homes.SelectMany(h => h.AnywhereBelow[(assembly, found)].Select(t => (h, t)))];
        }
        if (!IsKnown(at.Assembly, at.Type, at.Arguments)) at.Arguments = null;
        bool isInterface = CodeTypes.IsInterface(at.Assembly, at.Type);
        CilMethod[] named = !IsHome(at.Assembly) || isInterface ? IsHome(called.Assembly) ? [called] : [] : On(at.Assembly, at.Type, at.Arguments, called);
        var below = new List<CilMethod>();
        var own = new List<TypeDefinitionHandle>();
        bool isLast = !isInterface && IsHome(at.Assembly) && (at.Assembly.Metadata.GetTypeDefinition(at.Type).Attributes & TypeAttributes.Abstract) == 0;
        bool isWhole = isInterface || named.Length > 0;
        foreach (CodeAssembly home in homes)
        {
            foreach (TypeDefinitionHandle one in home.AnywhereBelow[(at.Assembly, at.Type)].Any() ? MayFill(home, called, at, isInterface) : [])
            {
                if (also?.Contains((home, one)) == false || CodeTypes.IsInterface(home, one) || IsPartOfAnother(home, one) || !IsBelow(home, one, at, out IReadOnlyList<CilType>? arguments)) continue;
                CilMethod[] runs = On(home, one, arguments, called);
                below.AddRange(runs);
                isWhole &= runs.Length > 0;
                if (home == Own) own.Add(one);
                isLast = false;
            }
        }
        return new Answer(named, [.. below.Where(static m => m.Address != 0).Distinct()], own) { IsCertain = isLast, IsWhole = isWhole };
    }

    /// <summary>The types below another one that can have something of their own for a method.</summary>
    private IEnumerable<TypeDefinitionHandle> MayFill(CodeAssembly home, CilMethod called, (CodeAssembly Assembly, TypeDefinitionHandle Type, IReadOnlyList<CilType>? Arguments) at, bool isInterface)
    {
        IEnumerable<TypeDefinitionHandle> below = home.AnywhereBelow[(at.Assembly, at.Type)];
        // A type can have a method of an interface from a base class that knows nothing of the interface.
        if (isInterface || CodeTypes.IsInterface(called.Assembly, called.DeclaringType)) return below;
        HashSet<TypeDefinitionHandle> all = [.. below];
        return FillersIn(home)[LastPart(called.Name)].Where(all.Contains);
    }

    /// <summary>Whether the compiler has made a type for an iterator, a lambda or a list in brackets. The method around it ran where the object was made, and what is in the type is a part of that.</summary>
    public static bool IsPartOfAnother(CodeAssembly home, TypeDefinitionHandle type) => home.IsMadeByCompiler(type) && home.HasHiddenName(type);

    /// <summary>By the last part of a name: the types that have a virtual method with it, or one for the place of such a method.</summary>
    private ILookup<string, TypeDefinitionHandle> FillersIn(CodeAssembly home)
    {
        if (!_fillers.TryGetValue(home, out ILookup<string, TypeDefinitionHandle>? fillers))
            _fillers.Add(home, fillers = home.Metadata.TypeDefinitions.Where(t => !IsPartOfAnother(home, t)).SelectMany(t => NamesIn(home, t).Distinct().Select(n => (Name: n, Type: t))).ToLookup(static f => f.Name, static f => f.Type));
        return fillers;
    }

    private static IEnumerable<string> NamesIn(CodeAssembly home, TypeDefinitionHandle type)
        => home.Metadata.GetTypeDefinition(type).GetMethods().Select(home.Metadata.GetMethodDefinition).Where(static m => (m.Attributes & MethodAttributes.Virtual) != 0).Select(m => LastPart(home.Metadata.GetString(m.Name)))
            .Concat(FillersOf(home, type).Select(static f => LastPart(f.Name)));

    private static bool IsAtOrBelow(CodeAssembly assembly, TypeDefinitionHandle type, (CodeAssembly Assembly, TypeDefinitionHandle Type) above)
        => (assembly, type) == above || TypesAbove.Of(assembly, type, null).Any(a => (a.Assembly, a.Type) == above) || (CodeTypes.IsInterface(assembly, type) && above.Assembly.NameOf(above.Type) == "System.Object");

    /// <summary>Whether an object of a type can be one of another type that is above it, and what stands for its type parameters then. Null when nobody can tell.</summary>
    private static bool IsBelow(CodeAssembly assembly, TypeDefinitionHandle type, (CodeAssembly Assembly, TypeDefinitionHandle Type, IReadOnlyList<CilType>? Arguments) above, out IReadOnlyList<CilType>? arguments)
    {
        int count = assembly.Metadata.GetTypeDefinition(type).GetGenericParameters().Count;
        arguments = count == 0 ? [] : null;
        if (above.Arguments is not { Count: > 0 } wanted) return true;
        IReadOnlyList<CilType>?[] all = [.. TypesAbove.Of(assembly, type, null).Where(a => a.Assembly == above.Assembly && a.Type == above.Type).Select(static a => a.Arguments)
            .Where(given => given is null || !AreApart(above.Assembly, above.Type, given, wanted))];
        if (count > 0 && !IsVariant(above.Assembly, above.Type) && all is [{ } only])
        {
            List<string?> parameters = [.. only.Select(static t => t.Kind == CilTypeKind.Other ? t.Text : null)];
            int[] places = [.. Enumerable.Range(0, count).Select(p => parameters.IndexOf($"!{p}"))];
            if (!places.Contains(-1)) arguments = [.. places.Select(p => wanted[p])];
        }
        return all.Length > 0;
    }

    /// <summary>Whether it is certain that an object of a generic type for some type arguments is none of the same type for others.</summary>
    private static bool AreApart(CodeAssembly assembly, TypeDefinitionHandle type, IReadOnlyList<CilType> given, IReadOnlyList<CilType> wanted)
    {
        GenericParameter[] parameters = [.. assembly.Metadata.GetTypeDefinition(type).GetGenericParameters().Select(assembly.Metadata.GetGenericParameter)];
        if (given.Count != wanted.Count || given.Count != parameters.Length) return false;
        // An object for some types can be one for others, as with `IEnumerable<out T>`. Which these are is not asked.
        return parameters.Where((p, i) => (p.Attributes & GenericParameterAttributes.VarianceMask) == 0 && !given[i].Text.Contains('!') && !wanted[i].Text.Contains('!') && !given[i].SameAs(wanted[i])).Any();
    }

    /// <summary>Whether an object for some type arguments is also one for others, as with <c>IEnumerable&lt;out T&gt;</c>.</summary>
    private static bool IsVariant(CodeAssembly assembly, TypeDefinitionHandle type)
        => assembly.Metadata.GetTypeDefinition(type).GetGenericParameters().Any(p => (assembly.Metadata.GetGenericParameter(p).Attributes & GenericParameterAttributes.VarianceMask) != 0);

    /// <summary>What a type of the program has for a method that it has from above, also when the type itself has no objects.</summary>
    private CilMethod[] On(CodeAssembly assembly, TypeDefinitionHandle type, IReadOnlyList<CilType>? arguments, CilMethod called)
    {
        try
        {
            if (arguments is not null && Exactly(assembly, type, arguments, called) is { } found) return [.. found.Where(m => IsHome(m.Assembly))];
        }
        catch (NotModeledException)
        {
            // Nobody can tell which one it is, so each that it could be counts.
        }
        string name = LastPart(called.Name);
        int parameters = called.Signature.ParameterTypes.Length;
        CilMethod[] all = [.. TypesAbove.Of(assembly, type, arguments).Prepend((assembly, type, arguments)).Where(t => IsHome(t.Item1)).SelectMany(t => VirtualIn(t.Item1, t.Item2, t.Item3, n => n == name, called.TypeArguments))
            .Where(m => m.Address != 0 && IsHome(m.Assembly) && m.Signature.ParameterTypes.Length == parameters).Distinct()];
        return all.Length > 0 || !IsHome(called.Assembly) ? all : [called];
    }

    /// <summary>The methods that take the place, one for each choice of type arguments with which the type has the one that is called. Null when that is not certain.</summary>
    private static List<CilMethod>? Exactly(CodeAssembly assembly, TypeDefinitionHandle type, IReadOnlyList<CilType> arguments, CilMethod called)
    {
        var all = new List<CilMethod>();
        bool hasType = false, isInterface = CodeTypes.IsInterface(called.Assembly, called.DeclaringType);
        foreach ((CodeAssembly home, TypeDefinitionHandle above, IReadOnlyList<CilType>? given) in TypesAbove.Of(assembly, type, arguments).Prepend((assembly, type, arguments)))
        {
            if (home != called.Assembly || above != called.DeclaringType) continue;
            if (given is null) return null;
            hasType = true;
            if (AreApart(home, above, given, called.Context.OfType)) continue;
            var asked = new CilMethod(home, called.Handle, new CilContext(given, []));
            CilMethod? found = isInterface ? CilMethod.InsteadOf(assembly, type, arguments, asked) : VirtualMethods.On(assembly, type, arguments, asked);
            // Then an interface can have code for it, its own or for one above it.
            if (found is null) return null;
            all.Add(called.TypeArguments.Count == 0 ? found : new CilMethod(found.Assembly, found.Handle, found.Context with { OfMethod = called.TypeArguments }));
        }
        return hasType ? all : null;
    }

    /// <summary>The virtual methods of a type of the program, and those that it names for a place of another type, by the last part of the name that they have there.</summary>
    private static IEnumerable<CilMethod> VirtualIn(CodeAssembly assembly, TypeDefinitionHandle type, IReadOnlyList<CilType>? arguments, Func<string, bool> isAsked, IReadOnlyList<CilType>? ofMethod = null)
    {
        var context = new CilContext(arguments ?? [], ofMethod ?? []);
        MetadataReader metadata = assembly.Metadata;
        foreach (MethodDefinitionHandle handle in metadata.GetTypeDefinition(type).GetMethods())
            if (metadata.GetMethodDefinition(handle) is var method && (method.Attributes & MethodAttributes.Virtual) != 0 && isAsked(LastPart(metadata.GetString(method.Name)))) yield return new CilMethod(assembly, handle, context);
        foreach ((EntityHandle body, string filled) in FillersOf(assembly, type))
            if (isAsked(LastPart(filled))) yield return body.Kind == HandleKind.MethodDefinition ? new CilMethod(assembly, (MethodDefinitionHandle)body, context) : CilMethod.Resolve(assembly, body, context);
    }

    /// <summary>
    /// The methods that a type names for a place of an interface or of a base class, each with the name that the place has there. A static one is not virtual, and nothing else tells what it is there for.
    /// It can be one of a base class, and it can have another name than the place.
    /// </summary>
    public static IEnumerable<(EntityHandle Body, string Name)> FillersOf(CodeAssembly assembly, TypeDefinitionHandle type)
        => assembly.Metadata.GetTypeDefinition(type).GetMethodImplementations().Select(assembly.Metadata.GetMethodImplementation).Select(i => (i.MethodBody, assembly.NameOfMethod(i.MethodDeclaration)));

    /// <summary>A method that fills a place of one interface only has the name of that interface before its own.</summary>
    public static string LastPart(string name) => name.LastIndexOf('.') is > 0 and int dot ? name[(dot + 1)..] : name;
}
