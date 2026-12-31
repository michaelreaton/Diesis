// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <summary>The classes and structs of an assembly of which there can be objects, and which of them stand behind a type.</summary>
internal sealed class ClassesBelow
{
    private readonly record struct Way(CilType Class, CilType Above, GenericParameterAttributes[] Variance);

    private readonly CodeAssembly _assembly;
    private readonly CilType[] _all;

    /// <summary>For each declaration the classes that are derived from it or have it as an interface, and with which types.</summary>
    private readonly ILookup<(CodeAssembly, TypeDefinitionHandle), Way> _ways;

    /// <summary>The same for the generic classes, as the file has them, with <c>!0</c> for the first type parameter.</summary>
    private readonly ILookup<(CodeAssembly, TypeDefinitionHandle), Way> _waysOfGeneric;

    private readonly Dictionary<CilType, CilType[]> _below = new(CodeLibrary.ByHome);

    public ClassesBelow(CodeAssembly assembly)
    {
        _assembly = assembly;
        var all = new List<CilType>();
        var generic = new List<CilType>();
        foreach (TypeDefinitionHandle handle in assembly.Metadata.TypeDefinitions)
        {
            TypeDefinition definition = assembly.Metadata.GetTypeDefinition(handle);
            if ((definition.Attributes & (TypeAttributes.Interface | TypeAttributes.Abstract)) != 0 || definition.BaseType.IsNil || IsOnlyOnStack(assembly, definition)) continue;
            CilType declared = CodeTypes.AsInSignature(assembly.Types.GetTypeFromDefinition(assembly.Metadata, handle, (byte)(CodeTypes.IsStruct(assembly, handle) ? SignatureTypeKind.ValueType : SignatureTypeKind.Class)));
            int count = definition.GetGenericParameters().Count;
            if (count == 0) all.Add(declared);
            else generic.Add(assembly.Types.GetGenericInstantiation(declared, [.. Enumerable.Range(0, count).Select(i => assembly.Types.GetGenericTypeParameter(CilContext.None, i))]));
        }
        // The generic ones as the code of the assembly uses them.
        foreach (CilType one in assembly.Uses.Made)
        {
            (CodeAssembly home, TypeDefinitionHandle handle) = CilMethod.DefinitionOf(one, assembly);
            if (!IsOnlyOnStack(home, home.Metadata.GetTypeDefinition(handle))) all.Add(one);
        }
        _all = [.. all.OrderBy(static t => t.Text, StringComparer.Ordinal)];
        _ways = WaysOf(_all);
        _waysOfGeneric = WaysOf(generic);

        ILookup<(CodeAssembly, TypeDefinitionHandle), Way> WaysOf(IEnumerable<CilType> classes) => classes.SelectMany(WaysOfOne).ToLookup(static a => a.Home, static a => a.Way);

        ((CodeAssembly, TypeDefinitionHandle) Home, Way Way)[] WaysOfOne(CilType one)
        {
            try
            {
                return [.. MemoryTranslator.AllAbove(one, assembly).Select(a => (a.Home, new Way(one, a.Type, a.Variance)))];
            }
            catch (NotModeledException)
            {
                // Something above it is in an assembly that is not there. So nothing is said of the class, and nobody loses anything: a call asks for those that are known, and says of any other class that it is not known.
                return [];
            }
        }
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
        if (type.Kind == CilTypeKind.AnyClass || type.Is(PrimitiveTypeCode.Object)) return _all;
        if (type.Kind is not (CilTypeKind.Named or CilTypeKind.Generic)) return _all.Where(one => CodeLibrary.IsOne(one, type));
        (CodeAssembly, TypeDefinitionHandle) home = CilMethod.DefinitionOf(type, _assembly);
        bool isOpen = AnyClass.IsIn(type);
        IEnumerable<CilType> found = _ways[home].Where(w => CodeLibrary.AreOne(w.Above.Arguments, type.Arguments) || (isOpen && MemoryTranslator.CanStandFor(w.Above, w.Variance, type))).Select(static w => w.Class).Distinct(CodeLibrary.ByHome);
        return isOpen ? found.Concat(_waysOfGeneric[home].Select(w => For(w, type)).OfType<CilType>()) : found;
    }

    /// <summary>A generic class with the types for which it is below another type, or null when that type does not say all of them.</summary>
    private CilType? For(Way way, CilType type)
    {
        var found = new Dictionary<string, CilType>();
        if (!way.Above.Arguments.Zip(type.Arguments).All(p => AnyClass.Matches(p.First, p.Second, found)) || !way.Class.Arguments.All(o => found.ContainsKey(o.Text))) return null;
        return _assembly.Types.GetGenericInstantiation(way.Class.Element!, [.. way.Class.Arguments.Select(o => found[o.Text])]);
    }
}
