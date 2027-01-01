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

    /// <summary>The same, wherever the methods stand, when it is certain. Otherwise null.</summary>
    public static IReadOnlyList<CilMethod>? Certain(CilType exactly, CilMethod called)
        => exactly.Kind is CilTypeKind.Named or CilTypeKind.Generic && TryFind(exactly, out CodeAssembly? assembly, out TypeDefinitionHandle type) && IsKnown(assembly, type, exactly.Arguments) ? Exactly(assembly, type, exactly.Arguments, called) : null;

    /// <summary>
    /// What another library can run of an object that a method of it is given, when it has the same name: <c>Convert.ToString(object)</c> calls <c>ToString</c>, and the <c>Equals</c> of a pair that of its parts. A static one can
    /// have the object as one more parameter. What only the program declares is not known there.
    /// </summary>
    /// <param name="type">What is known of the object.</param>
    /// <param name="isExactly">Whether the type is its class.</param>
    /// <param name="name">The name of the method that is called.</param>
    /// <param name="parameters">How many parameters it has.</param>
    public IReadOnlyList<CilMethod> ByOthers(CilType? type, bool isExactly, string name, int parameters)
    {
        name = LastPart(name);
        if (!MayRunByOthers(name, parameters)) return [];
        (string, bool, string, int) key = (KeyOf(type), isExactly, name, parameters);
        if (!_byOthers.TryGetValue(key, out IReadOnlyList<CilMethod>? known)) _byOthers.Add(key, known = [.. FindByOthers(type, isExactly, name, parameters).Distinct()]);
        return known;
    }

    /// <summary>Whether there can be any, whatever the object is.</summary>
    public bool MayRunByOthers(string name, int parameters) => FromOutside.Contains((LastPart(name), parameters)) || FromOutside.Contains((LastPart(name), parameters - 1));

    private readonly Dictionary<(string Type, bool IsExactly, string Name, int Parameters), IReadOnlyList<CilMethod>> _byOthers = [];

    /// <summary>The virtual methods that types of the program have from other libraries, and how many parameters each has.</summary>
    private HashSet<(string Name, int Parameters)> FromOutside => field ??= [.. homes.SelectMany(static h => h.Metadata.TypeDefinitions.SelectMany(t => TypesAbove.Of(h, t, null)).Select(static a => (a.Assembly, a.Type)))
        .Distinct().Where(a => !IsHome(a.Assembly)).SelectMany(static a => a.Assembly.Metadata.GetTypeDefinition(a.Type).GetMethods().Select(a.Assembly.Metadata.GetMethodDefinition)
            .Where(static m => (m.Attributes & MethodAttributes.Virtual) != 0).Select(m => (a.Assembly.Metadata.GetString(m.Name), ParametersOf(a.Assembly.Metadata.GetBlobReader(m.Signature)))))];

    private static int ParametersOf(BlobReader signature)
    {
        if (signature.ReadSignatureHeader().IsGeneric) signature.ReadCompressedInteger();
        return signature.ReadCompressedInteger();
    }

    private IEnumerable<CilMethod> FindByOthers(CilType? type, bool isExactly, string name, int parameters)
    {
        // No object of the program is a number or a text.
        if (type is { Kind: CilTypeKind.Primitive } && !type.Is(PrimitiveTypeCode.Object)) return [];
        if (type is not { Kind: CilTypeKind.Named or CilTypeKind.Generic } || !TryFind(type, out CodeAssembly? assembly, out TypeDefinitionHandle found)) return Named(name, parameters).Concat(Named(name, parameters - 1));
        // What a class has from above, and what those below it have.
        HashSet<(CodeAssembly, TypeDefinitionHandle)> all = [(assembly, found), .. TypesAbove.Of(assembly, found, null).Select(static a => (a.Assembly, a.Type))];
        if (!isExactly) all.UnionWith(homes.SelectMany(h => h.AnywhereBelow[(assembly, found)].Select(t => (h, t))));
        (CodeAssembly, TypeDefinitionHandle, IReadOnlyList<CilType>?)[] types = [.. all.Where(t => IsHome(t.Item1) && FillersIn(t.Item1)[name].Contains(t.Item2)).Select(t => (t.Item1, t.Item2, t == (assembly, found) && IsKnown(assembly, found, type.Arguments) ? type.Arguments : (IReadOnlyList<CilType>?)null))];
        return OfAny(name, parameters, [], types).Concat(OfAny(name, parameters - 1, [], types));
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
                if (CodeTypes.IsInterface(home, one) || IsPartOfAnother(home, one)) continue;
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
        HashSet<TypeDefinitionHandle> all = [.. below];
        return FillersIn(home)[LastPart(called.Name)].Where(all.Contains);
    }

    /// <summary>Whether the compiler has made a type for an iterator, a lambda or a list in brackets. The method around it ran where the object was made, and what is in the type is a part of that.</summary>
    private static bool IsPartOfAnother(CodeAssembly home, TypeDefinitionHandle type) => home.IsMadeByCompiler(type) && home.HasHiddenName(type);

    /// <summary>By the last part of a name: the types that have a virtual method with it, or one for the place of such a method.</summary>
    private ILookup<string, TypeDefinitionHandle> FillersIn(CodeAssembly home)
    {
        if (!_fillers.TryGetValue(home, out ILookup<string, TypeDefinitionHandle>? fillers)) _fillers.Add(home, fillers = home.Metadata.TypeDefinitions.Where(t => !IsPartOfAnother(home, t)).SelectMany(t => NamesIn(home, t).Distinct().Select(n => (Name: n, Type: t))).ToLookup(static f => f.Name, static f => f.Type));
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

    /// <summary>All methods that the program has with a name, and that an object could run for another one.</summary>
    /// <param name="name">The name.</param>
    /// <param name="parameters">How many parameters they have. Null when nobody can tell.</param>
    public IEnumerable<CilMethod> Named(string name, int? parameters = null) => OfAny(name, parameters, [], homes.SelectMany(h => FillersIn(h)[LastPart(name)].Select(t => (h, t, (IReadOnlyList<CilType>?)null))));

    /// <summary>All methods that some types have with the name of another one and as many parameters. When there is none, it is that one itself.</summary>
    private IReadOnlyList<CilMethod> OfAny(CilMethod called, IEnumerable<(CodeAssembly Assembly, TypeDefinitionHandle Type, IReadOnlyList<CilType>? Arguments)>? types = null)
    {
        CilMethod[] found = [.. types is null ? Named(called.Name, called.Signature.ParameterTypes.Length) : OfAny(called.Name, called.Signature.ParameterTypes.Length, called.TypeArguments, types)];
        return found.Length > 0 || !IsHome(called.Assembly) ? found : [called];
    }

    private IEnumerable<CilMethod> OfAny(string named, int? parameters, IReadOnlyList<CilType> ofMethod, IEnumerable<(CodeAssembly Assembly, TypeDefinitionHandle Type, IReadOnlyList<CilType>? Arguments)> types)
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
        return all.Where(m => IsHome(m.Assembly) && m.Address != 0 && m.Signature.ParameterTypes.Length == (parameters ?? m.Signature.ParameterTypes.Length));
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
