// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <summary>Which methods of a program a call can run that names a virtual one, by what is known of the object.</summary>
/// <param name="homes">The assemblies of the program: what stands in others is not asked about.</param>
internal sealed class MethodsOfObjects(IReadOnlyList<CodeAssembly> homes)
{
    private readonly Dictionary<(string Type, CilMethod Called), Answer> _below = [];
    private readonly Dictionary<CodeAssembly, ILookup<string, TypeDefinitionHandle>> _fillers = [];

    /// <param name="Named">What the type has for the method that is called, as far as the program says it: the method itself, or one in its place. Null when that stands in another library.</param>
    /// <param name="Below">What the types below have in its place.</param>
    /// <param name="OwnTypes">Those of these types that stand in the last assembly.</param>
    public sealed record Answer(IReadOnlyList<CilMethod> Named, IReadOnlyList<CilMethod> Below, IReadOnlyList<TypeDefinitionHandle> OwnTypes);

    private bool IsHome(CodeAssembly assembly) => homes.Contains(assembly);

    /// <summary>What runs on an object whose class is known.</summary>
    public IReadOnlyList<CilMethod> On(CilType exactly, CilMethod called)
    {
        // An array and a text have only methods of .NET.
        if (exactly.Kind is CilTypeKind.Array or CilTypeKind.Primitive || exactly.Dimensions > 0) return [];
        if (!TryFind(exactly, out CodeAssembly? assembly, out TypeDefinitionHandle type)) return OfAny(called);
        // What a class of .NET has for its methods stands in .NET.
        return IsHome(assembly) ? On(assembly, type, IsKnown(assembly, type, exactly.Arguments) ? exactly.Arguments : null, called) : [];
    }

    /// <summary>What can run on an object of which only a type is known that it has, or not even that.</summary>
    public Answer Below(CilType? type, CilMethod called)
    {
        if (type is not null && (type.Kind == CilTypeKind.Array || type.Dimensions > 0)) return new Answer([], [], []);
        (string, CilMethod) key = (KeyOf(type), called);
        if (!_below.TryGetValue(key, out Answer? known)) _below.Add(key, known = FindBelow(type, called));
        return known;
    }

    private static string KeyOf(CilType? type)
    {
        try
        {
            return type?.Key ?? "";
        }
        catch (NotModeledException)
        {
            return "";
        }
    }

    /// <summary>Whether types stand for all type parameters, and not type parameters of other code.</summary>
    private static bool IsKnown(CodeAssembly assembly, TypeDefinitionHandle type, IReadOnlyList<CilType>? arguments)
        => arguments is not null && arguments.Count == assembly.Metadata.GetTypeDefinition(type).GetGenericParameters().Count && !arguments.Any(static a => a.Text.Contains('!'));

    private static bool TryFind(CilType type, [System.Diagnostics.CodeAnalysis.NotNullWhen(true)] out CodeAssembly? assembly, out TypeDefinitionHandle found)
    {
        (assembly, found) = (null, default);
        try
        {
            // The core library stands beside each other one.
            if ((type.Element ?? type).Assembly is { } from) (assembly, found) = CilMethod.DefinitionOf(type, from);
        }
        catch (NotModeledException)
        {
            return false;
        }
        return assembly is not null;
    }

    private Answer FindBelow(CilType? type, CilMethod called)
    {
        (CodeAssembly Assembly, TypeDefinitionHandle Type, IReadOnlyList<CilType>? Arguments) at = (called.Assembly, called.DeclaringType, called.Context.OfType);
        // A number or a text, which has no class below it.
        if (type is { Kind: CilTypeKind.Primitive } && !type.Is(PrimitiveTypeCode.Object)) return new Answer([], [], []);
        // The type of the object says more than that of the method. When it says something else, the method is what .NET has to find.
        if (type is not null && TryFind(type, out CodeAssembly? assembly, out TypeDefinitionHandle found) && IsAtOrBelow(assembly, found, (called.Assembly, called.DeclaringType))) at = (assembly, found, type.Arguments);
        if (!IsKnown(at.Assembly, at.Type, at.Arguments)) at.Arguments = null;
        bool isInterface = CodeTypes.IsInterface(at.Assembly, at.Type);
        IReadOnlyList<CilMethod> named = !IsHome(at.Assembly) ? IsHome(called.Assembly) ? [called] : [] : isInterface ? IsHome(called.Assembly) ? [called] : [] : On(at.Assembly, at.Type, at.Arguments, called);
        var below = new List<CilMethod>();
        var own = new List<TypeDefinitionHandle>();
        foreach (CodeAssembly home in homes)
        {
            foreach (TypeDefinitionHandle one in MayFill(home, called, at, isInterface))
            {
                // The method around such a type ran where the object was made, and what is in the type is a part of it.
                if (CodeTypes.IsInterface(home, one) || (home.IsMadeByCompiler(one) && home.HasHiddenName(one))) continue;
                if (!IsBelow(home, one, at, out IReadOnlyList<CilType>? arguments)) continue;
                below.AddRange(On(home, one, arguments, called));
                if (home == homes[^1]) own.Add(one);
            }
        }
        return new Answer(named, [.. below.Where(static m => m.Address != 0).Distinct()], own);
    }

    /// <summary>The types below another one that can have something of their own for a method.</summary>
    private IEnumerable<TypeDefinitionHandle> MayFill(CodeAssembly home, CilMethod called, (CodeAssembly Assembly, TypeDefinitionHandle Type, IReadOnlyList<CilType>? Arguments) at, bool isInterface)
    {
        IEnumerable<TypeDefinitionHandle> below = home.AnywhereBelow[(at.Assembly, at.Type)];
        // A type can have a method of an interface from a base class that knows nothing of the interface.
        if (isInterface || CodeTypes.IsInterface(called.Assembly, called.DeclaringType)) return below;
        if (!_fillers.TryGetValue(home, out ILookup<string, TypeDefinitionHandle>? fillers)) _fillers.Add(home, fillers = home.Metadata.TypeDefinitions.SelectMany(t => NamesIn(home, t).Distinct().Select(n => (Name: n, Type: t))).ToLookup(static f => f.Name, static f => f.Type));
        HashSet<TypeDefinitionHandle> all = [.. below];
        return fillers[LastPart(called.Name)].Where(all.Contains);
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
        if (above.Arguments is not { Count: > 0 } wanted || IsVariant(above.Assembly, above.Type)) return true;
        IReadOnlyList<CilType>?[] all = [.. TypesAbove.Of(assembly, type, null).Where(a => a.Assembly == above.Assembly && a.Type == above.Type).Select(static a => a.Arguments)
            .Where(given => given is null || given.Count != wanted.Count || !given.Where((t, i) => Differs(t, wanted[i])).Any())];
        if (count > 0 && all is [{ } only])
        {
            int[] places = [.. Enumerable.Range(0, count).Select(p => only.Select(static t => t.Text).ToList().IndexOf($"!{p}"))];
            if (!places.Contains(-1)) arguments = [.. places.Select(p => wanted[p])];
        }
        return all.Length > 0;
    }

    private static bool Differs(CilType given, CilType wanted)
    {
        try
        {
            return !given.Text.Contains('!') && !wanted.Text.Contains('!') && !given.SameAs(wanted);
        }
        catch (NotModeledException)
        {
            return false;
        }
    }

    /// <summary>Whether an object for some type arguments is also one for others, as with <c>IEnumerable&lt;out T&gt;</c>.</summary>
    private static bool IsVariant(CodeAssembly assembly, TypeDefinitionHandle type)
        => assembly.Metadata.GetTypeDefinition(type).GetGenericParameters().Any(p => (assembly.Metadata.GetGenericParameter(p).Attributes & GenericParameterAttributes.VarianceMask) != 0);

    /// <summary>What a type of the program has for a method that it has from above, also when the type itself has no objects.</summary>
    private IReadOnlyList<CilMethod> On(CodeAssembly assembly, TypeDefinitionHandle type, IReadOnlyList<CilType>? arguments, CilMethod called)
    {
        try
        {
            if (arguments is not null && Exactly(assembly, type, arguments, called) is { } found) return [.. found.Where(m => IsHome(m.Assembly))];
        }
        catch (NotModeledException)
        {
            // Nobody can tell which one it is, so each that it could be counts.
        }
        return OfAny(called, [(assembly, type, arguments), .. TypesAbove.Of(assembly, type, arguments)]);
    }

    /// <summary>The methods that take the place, one for each choice of type arguments with which the type has the one that is called. Null when that is not certain.</summary>
    private static List<CilMethod>? Exactly(CodeAssembly assembly, TypeDefinitionHandle type, IReadOnlyList<CilType> arguments, CilMethod called)
    {
        var all = new List<CilMethod>();
        bool hasType = false, isInterface = CodeTypes.IsInterface(called.Assembly, called.DeclaringType), isVariant = IsVariant(called.Assembly, called.DeclaringType);
        foreach ((CodeAssembly home, TypeDefinitionHandle above, IReadOnlyList<CilType>? given) in TypesAbove.Of(assembly, type, arguments).Prepend((assembly, type, arguments)))
        {
            if (home != called.Assembly || above != called.DeclaringType) continue;
            if (given is null) return null;
            hasType = true;
            IReadOnlyList<CilType> wanted = called.Context.OfType;
            if (!isVariant && given.Count == wanted.Count && given.Where((t, i) => Differs(t, wanted[i])).Any()) continue;
            var asked = new CilMethod(home, called.Handle, new CilContext(given, []));
            CilMethod? found = isInterface ? CilMethod.InsteadOf(assembly, type, arguments, asked) : VirtualMethods.On(assembly, type, arguments, asked);
            // Then an interface can have code for it, its own or for one above it.
            if (found is null) return null;
            all.Add(called.TypeArguments.Count == 0 ? found : new CilMethod(found.Assembly, found.Handle, found.Context with { OfMethod = called.TypeArguments }));
        }
        return hasType ? all : null;
    }

    /// <summary>Whether an object of a type can have a method, as far as the types above it say.</summary>
    public static bool MayBeOf(CilType type, CilMethod called) => TryFind(type, out CodeAssembly? assembly, out TypeDefinitionHandle found) && IsAtOrBelow(assembly, found, (called.Assembly, called.DeclaringType));

    /// <summary>All methods that the program has with a name and a number of parameters, and that an object could run for another one.</summary>
    public IEnumerable<CilMethod> Named(string name, int parameters) => OfAny(name, parameters, [], homes.SelectMany(static h => h.Metadata.TypeDefinitions.Select(t => (h, t, (IReadOnlyList<CilType>?)null))));

    /// <summary>All methods that some types have with the name of another one and as many parameters. When there is none, it is that one itself.</summary>
    private IReadOnlyList<CilMethod> OfAny(CilMethod called, IEnumerable<(CodeAssembly Assembly, TypeDefinitionHandle Type, IReadOnlyList<CilType>? Arguments)>? types = null)
    {
        CilMethod[] found = [.. types is null ? Named(called.Name, called.Signature.ParameterTypes.Length) : OfAny(called.Name, called.Signature.ParameterTypes.Length, called.TypeArguments, types)];
        return found.Length > 0 || !IsHome(called.Assembly) ? found : [called];
    }

    private IEnumerable<CilMethod> OfAny(string named, int parameters, IReadOnlyList<CilType> ofMethod, IEnumerable<(CodeAssembly Assembly, TypeDefinitionHandle Type, IReadOnlyList<CilType>? Arguments)> types)
    {
        var all = new HashSet<CilMethod>();
        string name = LastPart(named);
        foreach ((CodeAssembly assembly, TypeDefinitionHandle type, IReadOnlyList<CilType>? arguments) in types)
        {
            if (!IsHome(assembly)) continue;
            var context = new CilContext(arguments ?? [], ofMethod);
            MetadataReader metadata = assembly.Metadata;
            foreach (MethodDefinitionHandle handle in metadata.GetTypeDefinition(type).GetMethods())
                if (metadata.GetMethodDefinition(handle) is var method && (method.Attributes & MethodAttributes.Virtual) != 0 && LastPart(metadata.GetString(method.Name)) == name) all.Add(new CilMethod(assembly, handle, context));
            foreach ((EntityHandle body, string filled) in FillersOf(assembly, type))
                if (LastPart(filled) == name) all.Add(body.Kind == HandleKind.MethodDefinition ? new CilMethod(assembly, (MethodDefinitionHandle)body, context) : CilMethod.Resolve(assembly, body, context));
        }
        return all.Where(m => IsHome(m.Assembly) && m.Address != 0 && m.Signature.ParameterTypes.Length == parameters);
    }

    /// <summary>
    /// The methods that a type names for a place of an interface or of a base class, each with the name that the place has there. A static one is not virtual, and nothing else tells what it is there for.
    /// It can be one of a base class, and it can have another name than the place.
    /// </summary>
    public static IEnumerable<(EntityHandle Body, string Name)> FillersOf(CodeAssembly assembly, TypeDefinitionHandle type)
        => assembly.Metadata.GetTypeDefinition(type).GetMethodImplementations().Select(assembly.Metadata.GetMethodImplementation).Select(i => (i.MethodBody, assembly.NameOfMethod(i.MethodDeclaration)));

    /// <summary>A method that fills a place of one interface only has the name of that interface before its own.</summary>
    private static string LastPart(string name) => name.LastIndexOf('.') is > 0 and int dot ? name[(dot + 1)..] : name;
}
