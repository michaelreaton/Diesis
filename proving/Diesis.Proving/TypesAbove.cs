// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System.Collections.Generic;
using System.Linq;
using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <summary>What stands above a type: its base class, its interfaces, and what stands above those.</summary>
internal static class TypesAbove
{
    /// <summary>No type that .NET loads has more one above the other.</summary>
    private const int Highest = 100;

    /// <summary>Each type above another one, in whatever library it is, once for each choice of its type arguments. These are null when nobody can tell.</summary>
    /// <param name="assembly">Where the type is defined.</param>
    /// <param name="type">Which one it is there.</param>
    /// <param name="arguments">What stands for its type parameters. Without it they stay as they are.</param>
    public static IEnumerable<(CodeAssembly Assembly, TypeDefinitionHandle Type, IReadOnlyList<CilType>? Arguments)> Of(CodeAssembly assembly, TypeDefinitionHandle type, IReadOnlyList<CilType>? arguments)
    {
        var seen = new HashSet<(CodeAssembly, TypeDefinitionHandle, string?)>();
        var open = new Stack<(CodeAssembly Assembly, TypeDefinitionHandle Type, IReadOnlyList<CilType>? Arguments, int Height)>([(assembly, type, arguments ?? [], 0)]);
        while (open.TryPop(out (CodeAssembly Assembly, TypeDefinitionHandle Type, IReadOnlyList<CilType>? Arguments, int Height) at))
        {
            if (at.Height == Highest) continue;
            foreach ((EntityHandle name, IReadOnlyList<CilType>? given) in DirectlyAbove(at.Assembly, at.Type, new CilContext(at.Arguments ?? [], [])))
            {
                CodeAssembly home;
                TypeDefinitionHandle found;
                try
                {
                    (home, found) = at.Assembly.Locate(name);
                }
                catch (NotModeledException)
                {
                    // The library is not there, and .NET loads no type without what is above it.
                    continue;
                }
                IReadOnlyList<CilType>? known = at.Arguments is null ? null : given;
                if (!seen.Add((home, found, known is null ? null : CilContext.TextOf(known)))) continue;
                yield return (home, found, known);
                open.Push((home, found, known, at.Height + 1));
            }
        }
    }

    /// <summary>The base class and the interfaces of a type, each without its type arguments and beside them. These are null when nobody can tell.</summary>
    private static IEnumerable<(EntityHandle Type, IReadOnlyList<CilType>? Arguments)> DirectlyAbove(CodeAssembly assembly, TypeDefinitionHandle type, CilContext context)
    {
        TypeDefinition definition = assembly.Metadata.GetTypeDefinition(type);
        foreach (EntityHandle above in definition.GetInterfaceImplementations().Select(i => assembly.Metadata.GetInterfaceImplementation(i).Interface).Prepend(definition.BaseType))
        {
            if (above.IsNil) continue;
            IReadOnlyList<CilType>? arguments;
            try
            {
                arguments = CilMethod.TypeAt(assembly, above, context).Arguments;
            }
            catch (NotModeledException)
            {
                arguments = null;
            }
            yield return (ReplacedTest.GenericOf(assembly, above), arguments);
        }
    }

    /// <summary>Whether it is certain that an object of one type is also one of the other. Of two types with type arguments only the same are taken for that.</summary>
    public static bool IsAtOrBelow(CilType type, CilType other)
    {
        try
        {
            if (type.SameAs(other)) return true;
            if (type.Kind is not (CilTypeKind.Named or CilTypeKind.Generic) || other.Kind is not (CilTypeKind.Named or CilTypeKind.Generic)) return false;
            (CodeAssembly assembly, TypeDefinitionHandle found) = CilMethod.DefinitionOf(type, type.Element?.Assembly ?? type.Assembly!);
            (CodeAssembly Assembly, TypeDefinitionHandle Type) above = CilMethod.DefinitionOf(other, other.Element?.Assembly ?? other.Assembly!);
            return Of(assembly, found, type.Arguments).Any(a => a.Assembly == above.Assembly && a.Type == above.Type && a.Arguments is not null && CilContext.AreSame(a.Arguments, other.Arguments));
        }
        catch (NotModeledException)
        {
            return false;
        }
    }
}
