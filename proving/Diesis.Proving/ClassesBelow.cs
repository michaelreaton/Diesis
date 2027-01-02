// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using System.Reflection.Metadata;
using System.Threading;

namespace Diesis.Proving;

/// <summary>The classes and structs of an assembly of which there can be objects, and which of them stand behind a type.</summary>
internal sealed class ClassesBelow
{
    private readonly record struct Way(CilType Class, CilType Above, GenericParameterAttributes[] Variance);

    private readonly CodeAssembly _assembly;

    /// <summary>Those without type parameters.</summary>
    private readonly List<CilType> _plain = [];

    /// <summary>These, and the generic ones as the code of the assembly uses them.</summary>
    private CilType[] All => field ??= [.. _plain.Concat(Used()).OrderBy(static t => t.Text, StringComparer.Ordinal)];

    /// <summary>For each declaration the classes that are derived from it or have it as an interface, and with which types.</summary>
    private ILookup<(CodeAssembly, TypeDefinitionHandle), Way> Ways => field ??= WaysOf(All);

    /// <summary>The same for those without type parameters alone. This does not ask what the code of the assembly uses.</summary>
    private ILookup<(CodeAssembly, TypeDefinitionHandle), Way> WaysOfPlain => field ??= WaysOf(_plain);

    /// <summary>The same for the generic classes, as the file has them, with <c>!0</c> for the first type parameter.</summary>
    private ILookup<(CodeAssembly, TypeDefinitionHandle), Way> WaysOfGeneric => field ??= WaysOf(_generic);

    private readonly List<CilType> _generic = [];

    private readonly Dictionary<CilType, CilType[]> _below = new(CodeLibrary.ByHome);

    private readonly Dictionary<CilType, CilType[]?> _closed = new(CodeLibrary.ByHome);

    /// <summary>Whether it is known of each class what is above it.</summary>
    private bool _isWhole = true;

    public ClassesBelow(CodeAssembly assembly)
    {
        _assembly = assembly;
        _added = new(FindAdded, LazyThreadSafetyMode.None);
        foreach (TypeDefinitionHandle handle in assembly.Metadata.TypeDefinitions)
        {
            TypeDefinition definition = assembly.Metadata.GetTypeDefinition(handle);
            if ((definition.Attributes & (TypeAttributes.Interface | TypeAttributes.Abstract)) != 0 || definition.BaseType.IsNil || IsOnlyOnStack(assembly, definition)) continue;
            CilType declared = CodeTypes.AsInSignature(assembly.Types.GetTypeFromDefinition(assembly.Metadata, handle, 0));
            int count = definition.GetGenericParameters().Count;
            if (count == 0) _plain.Add(declared);
            else _generic.Add(assembly.Types.GetGenericInstantiation(declared, [.. Enumerable.Range(0, count).Select(i => assembly.Types.GetGenericTypeParameter(CilContext.None, i))]));
        }
    }

    private IEnumerable<CilType> Used()
    {
        foreach (CilType one in _assembly.Uses.Made)
        {
            (CodeAssembly home, TypeDefinitionHandle handle) = CilMethod.DefinitionOf(one, _assembly);
            if (!IsOnlyOnStack(home, home.Metadata.GetTypeDefinition(handle))) yield return one;
        }
    }

    private ILookup<(CodeAssembly, TypeDefinitionHandle), Way> WaysOf(IEnumerable<CilType> of)
    {
        return of.SelectMany(WaysOfOne).ToLookup(static a => a.Home, static a => a.Way);

        ((CodeAssembly, TypeDefinitionHandle) Home, Way Way)[] WaysOfOne(CilType one)
        {
            try
            {
                return [.. Above(one).Select(a => (a.Home, new Way(one, a.Type, a.Variance)))];
            }
            catch (NotModeledException)
            {
                // Nobody knows what is above it. So nothing is said of the class, and nobody loses anything: a call asks for those that are known, and says of any other class that it is not known.
                _isWhole = false;
                return [];
            }
        }
    }

    private IReadOnlyList<TypeAbove> Above(CilType type)
    {
        IReadOnlyList<TypeAbove> above = MemoryTranslator.AllAbove(type, _assembly);
        // What a type of an assembly that is not there is derived from, nobody knows.
        if (above.Any(static a => a.Home.Assembly.IsMissing)) _isWhole = false;
        return above;
    }

    /// <summary>A <c>ref struct</c> is never an object.</summary>
    private static bool IsOnlyOnStack(CodeAssembly assembly, TypeDefinition definition) => assembly.HasAttribute(definition.GetCustomAttributes(), "System.Runtime.CompilerServices.IsByRefLikeAttribute");

    /// <summary>Those that can stand behind a type, the generic ones as the code of the assembly uses them. Behind a type for any class these are also the ones that fit it for some class.</summary>
    public IReadOnlyList<CilType> Behind(CilType type)
    {
        if (!_below.TryGetValue(type, out CilType[]? known)) _below.Add(type, known = [.. Find(type)]);
        return known;
    }

    private IEnumerable<CilType> Find(CilType type)
    {
        if (type.Kind == CilTypeKind.AnyClass || type.Is(PrimitiveTypeCode.Object)) return All;
        if (type.Kind is not (CilTypeKind.Named or CilTypeKind.Generic)) return All.Where(one => CodeLibrary.IsOne(one, type));
        (CodeAssembly, TypeDefinitionHandle) home = CilMethod.DefinitionOf(type, _assembly);
        bool isOpen = AnyClass.IsIn(type);
        IEnumerable<CilType> found = Ways[home].Where(w => CodeLibrary.AreOne(w.Above.Arguments, type.Arguments) || (isOpen && MemoryTranslator.CanStandFor(w.Above, w.Variance, type))).Select(static w => w.Class).Distinct(CodeLibrary.ByHome);
        return isOpen ? found.Concat(WaysOfGeneric[home].Select(w => For(w, type)).OfType<CilType>()) : found;
    }

    /// <summary>All classes that an object behind a type can have. Null where nobody can tell: another assembly can have one of its own, or there is one for each type that somebody chooses.</summary>
    public static IReadOnlyList<CilType>? AllBehind(CilType type)
    {
        if (type.Kind is not (CilTypeKind.Named or CilTypeKind.Generic) || CodeTypes.IsStruct(type)) return null;
        ClassesBelow classes = CilMethod.DefinitionOf(type, type.Assembly ?? type.Element!.Assembly!).Assembly.Classes;
        if (!classes._closed.TryGetValue(type, out CilType[]? known)) classes._closed.Add(type, known = classes.FindAll(type));
        return known;
    }

    /// <summary>
    /// The types behind which there can be objects of a class from elsewhere. Another assembly can derive from a class that it sees, and then it also has one behind each interface of that and behind what that is derived from, whoever sees those.
    /// And an object can take on an interface while the program runs.
    /// </summary>
    private HashSet<(CodeAssembly, TypeDefinitionHandle)> OpenOnes
    {
        get
        {
            if (field is not null) return field;
            var found = new HashSet<(CodeAssembly, TypeDefinitionHandle)>();
            foreach (TypeDefinitionHandle handle in _assembly.Metadata.TypeDefinitions)
            {
                TypeDefinition definition = _assembly.Metadata.GetTypeDefinition(handle);
                bool isInterface = (definition.Attributes & TypeAttributes.Interface) != 0;
                if ((definition.Attributes & TypeAttributes.Sealed) != 0 || (!isInterface && definition.BaseType.IsNil)) continue;
                int count = definition.GetGenericParameters().Count;
                CilType type = CodeTypes.AsInSignature(_assembly.Types.GetTypeFromDefinition(_assembly.Metadata, handle, 0));
                if (count > 0) type = _assembly.Types.GetGenericInstantiation(type, [.. Enumerable.Range(0, count).Select(i => _assembly.Types.GetGenericTypeParameter(CilContext.None, i))]);
                bool isTakenOn = isInterface && ((definition.Attributes & TypeAttributes.Import) != 0 || _assembly.HasAttribute(definition.GetCustomAttributes(), "System.Runtime.InteropServices.DynamicInterfaceCastableImplementationAttribute"));
                if (!isTakenOn && !CodeTypes.IsForOthers(type, isNetOne: false)) continue;
                try
                {
                    found.UnionWith(Above(type).Select(static a => a.Home));
                }
                catch (NotModeledException)
                {
                    _isWhole = false;
                }
            }
            return field = found;
        }
    }

    /// <summary>Whether the assembly names a type of .NET that makes classes while the program runs.</summary>
    private bool NamesA(params ReadOnlySpan<string> makers)
    {
        foreach (TypeReferenceHandle one in _assembly.Metadata.TypeReferences)
            if (makers.Contains(_assembly.Metadata.GetString(_assembly.Metadata.GetTypeReference(one).Name))) return true;
        return false;
    }

    private CilType[]? FindAll(CilType type)
    {
        if (_assembly.IsMissing || CodeTypes.IsForOthers(type, isNetOne: false)) return null;
        (CodeAssembly, TypeDefinitionHandle Type) home = CilMethod.DefinitionOf(type, _assembly);
        return OpenOnes.Contains(home) ? null : FindIn(type);
    }

    /// <summary>
    /// All classes that the code of a program has behind a type that it declares itself. An object of any other class is one that somebody else has written, as .NET does not know the type. Null where there is one for each type that somebody
    /// chooses, or where nobody can tell.
    /// </summary>
    public static IReadOnlyList<CilType>? InProgramBehind(CilType type)
    {
        if (type.Kind is not (CilTypeKind.Named or CilTypeKind.Generic) || CodeTypes.IsStruct(type)) return null;
        CodeAssembly home = CilMethod.DefinitionOf(type, type.Assembly ?? type.Element!.Assembly!).Assembly;
        if (home.IsPartOfDotnet || home.IsMissing) return null;
        if (home.Classes._inProgram.TryGetValue(type, out CilType[]? known)) return known;
        var found = new HashSet<CilType>(CodeLibrary.ByHome);
        bool isKnown = true;
        foreach (CodeAssembly one in home.Library.Program.Append(home).Distinct())
        {
            if (one.IsMissing || one.Classes.FindIn(type) is not { } its) isKnown = false;
            else found.UnionWith(its);
        }
        home.Classes._inProgram.Add(type, known = isKnown ? [.. found.OrderBy(static t => t.Text, StringComparer.Ordinal)] : null);
        return known;
    }

    private readonly Dictionary<CilType, CilType[]?> _inProgram = new(CodeLibrary.ByHome);

    /// <summary>All classes of this assembly that can stand behind a type. Null when nobody can tell.</summary>
    private CilType[]? FindIn(CilType type)
    {
        (CodeAssembly Assembly, TypeDefinitionHandle Type) home = CilMethod.DefinitionOf(type, _assembly);
        if (NamesA("TypeBuilder", "DispatchProxy")) return null;
        // A type with `in` or `out` can stand for another one of its declaration.
        if (home.Assembly.Metadata.GetTypeDefinition(home.Type).GetGenericParameters().Any(p => (home.Assembly.Metadata.GetGenericParameter(p).Attributes & GenericParameterAttributes.VarianceMask) != 0)) return null;
        var found = new HashSet<CilType>(WaysOfPlain[home].Where(w => w.Above.Arguments.Zip(type.Arguments).All(static p => AnyClass.MayBeOne(p.First, p.Second))).Select(static w => w.Class), CodeLibrary.ByHome);
        foreach (Way way in WaysOfGeneric[home])
        {
            if (For(way, type) is { } one) found.Add(one);
            else if (way.Above.Arguments.Zip(type.Arguments).All(static p => MayMatch(p.First, p.Second))) return null;
        }
        return !_isWhole ? null : [.. found.OrderBy(static t => t.Text, StringComparer.Ordinal)];
    }

    /// <summary>
    /// All classes behind a type that only its own assembly can have, also those of which there is one for each type that somebody chooses. Of these it is not known for which types, and each such type parameter stands for itself. Null when nobody can
    /// tell.
    /// </summary>
    public static IReadOnlyList<CilType>? OpenBehind(CilType type)
    {
        if (type.Kind is not (CilTypeKind.Named or CilTypeKind.Generic) || CodeTypes.IsStruct(type)) return null;
        ClassesBelow classes = CilMethod.DefinitionOf(type, type.Assembly ?? type.Element!.Assembly!).Assembly.Classes;
        if (!classes._open.TryGetValue(type, out CilType[]? known)) classes._open.Add(type, known = classes.FindOpen(type));
        return known;
    }

    private readonly Dictionary<CilType, CilType[]?> _open = new(CodeLibrary.ByHome);

    private CilType[]? FindOpen(CilType type)
    {
        (CodeAssembly Assembly, TypeDefinitionHandle Type) home = CilMethod.DefinitionOf(type, _assembly);
        if (_assembly.IsMissing || CodeTypes.IsForOthers(type, isNetOne: false) || OpenOnes.Contains(home) || NamesA("TypeBuilder", "DispatchProxy")) return null;
        if (home.Assembly.Metadata.GetTypeDefinition(home.Type).GetGenericParameters().Any(p => (home.Assembly.Metadata.GetGenericParameter(p).Attributes & GenericParameterAttributes.VarianceMask) != 0)) return null;
        var found = new HashSet<CilType>(WaysOfPlain[home].Where(w => w.Above.Arguments.Zip(type.Arguments).All(static p => AnyClass.MayBeOne(p.First, p.Second))).Select(static w => w.Class), CodeLibrary.ByHome);
        foreach (Way way in WaysOfGeneric[home])
        {
            var types = new Dictionary<string, CilType>();
            if (way.Above.Arguments.Zip(type.Arguments).All(p => AnyClass.Matches(p.First, p.Second, types))) found.Add(_assembly.Types.GetGenericInstantiation(way.Class.Element!, [.. way.Class.Arguments.Select(o => types.GetValueOrDefault(o.Text, o))]));
            else if (way.Above.Arguments.Zip(type.Arguments).All(static p => MayMatch(p.First, p.Second))) found.Add(way.Class);
        }
        return !_isWhole ? null : [.. found.OrderBy(static t => t.Text, StringComparer.Ordinal)];
    }

    /// <summary>For a class and an interface, whether a class of this assembly has the interface that the class above it does not have, or not with the same types. Then the method of the one above can run for it.</summary>
    public bool AddsBelow((CodeAssembly, TypeDefinitionHandle) above, (CodeAssembly, TypeDefinitionHandle) added) => Added is not { } all || all.Contains((above, added));

    private HashSet<((CodeAssembly, TypeDefinitionHandle), (CodeAssembly, TypeDefinitionHandle))>? Added => _added.Value;

    private readonly Lazy<HashSet<((CodeAssembly, TypeDefinitionHandle), (CodeAssembly, TypeDefinitionHandle))>?> _added;

    /// <summary>Null when it is not known of each class what is above it.</summary>
    private HashSet<((CodeAssembly, TypeDefinitionHandle), (CodeAssembly, TypeDefinitionHandle))>? FindAdded()
    {
        var found = new HashSet<((CodeAssembly, TypeDefinitionHandle), (CodeAssembly, TypeDefinitionHandle))>();
        foreach (CilType one in _plain.Concat(_generic).Where(static t => !CodeTypes.IsStruct(t)))
        {
            try
            {
                IReadOnlyList<TypeAbove> all = MemoryTranslator.AllAbove(one, _assembly);
                if (all.Any(static a => a.Home.Assembly.IsMissing)) return null;
                TypeAbove[] interfaces = [.. all.Where(static a => CodeTypes.IsInterface(a.Home.Assembly, a.Home.Type))];
                foreach (TypeAbove above in all.Where(a => !CodeTypes.IsInterface(a.Home.Assembly, a.Home.Type) && !CodeLibrary.IsOne(a.Type, one)))
                {
                    var known = new HashSet<CilType>(MemoryTranslator.AllAbove(above.Type, _assembly).Select(static a => a.Type), CodeLibrary.ByHome);
                    foreach (TypeAbove added in interfaces) if (!known.Contains(added.Type)) found.Add((above.Home, added.Home));
                }
            }
            catch (NotModeledException)
            {
                return null;
            }
        }
        return found;
    }

    /// <summary>Whether a type can be another one when anything stands for its type parameters, which a file writes as <c>!0</c>.</summary>
    private static bool MayMatch(CilType written, CilType type)
    {
        if ((written.Kind == CilTypeKind.Other && written.Element is null && written.Text.StartsWith(AnyClass.Mark)) || type.Kind == CilTypeKind.AnyClass) return true;
        if (written.Kind != type.Kind) return false;
        if (written.Kind == CilTypeKind.Generic) return CodeLibrary.IsOne(written.Element!, type.Element!) && written.Arguments.Zip(type.Arguments).All(static p => MayMatch(p.First, p.Second));
        return written.Element is { } first ? type.Element is { } second && MayMatch(first, second) : CodeLibrary.IsOne(written, type);
    }

    /// <summary>A generic class with the types for which it is below another type, or null when that type does not say all of them.</summary>
    private CilType? For(Way way, CilType type)
    {
        var found = new Dictionary<string, CilType>();
        if (!way.Above.Arguments.Zip(type.Arguments).All(p => AnyClass.Matches(p.First, p.Second, found)) || !way.Class.Arguments.All(o => found.ContainsKey(o.Text))) return null;
        return _assembly.Types.GetGenericInstantiation(way.Class.Element!, [.. way.Class.Arguments.Select(o => found[o.Text])]);
    }
}
