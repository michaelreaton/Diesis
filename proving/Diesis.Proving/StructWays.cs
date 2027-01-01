// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System.Collections.Generic;
using System.Linq;
using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <summary>A struct and an interface that it has. Both can have open types in them, and the same ones.</summary>
internal sealed record StructWay(CilType Struct, CilType Above);

/// <summary>The structs of an assembly by the interfaces that they have. Of the core of .NET these are only the usual ones.</summary>
internal sealed class StructWays
{
    private readonly ILookup<(CodeAssembly, TypeDefinitionHandle), StructWay> _ways;

    public StructWays(CodeAssembly assembly)
        => _ways = TypeChoices.StructsIn(assembly).SelectMany(one => WaysOf(one, assembly)).ToLookup(static w => w.Home, static w => w.Way);

    /// <summary>The structs that have an interface, whatever stands for its type parameters.</summary>
    /// <param name="above">The interface.</param>
    /// <param name="from">Any assembly of the program.</param>
    public IEnumerable<StructWay> To(CilType above, CodeAssembly from) => _ways[CilMethod.DefinitionOf(above, from)];

    private static ((CodeAssembly, TypeDefinitionHandle) Home, StructWay Way)[] WaysOf(CilType one, CodeAssembly assembly)
    {
        try
        {
            // In the order of the declaration.
            return [.. MemoryTranslator.AllAbove(one, assembly).Select(a => (a.Home, new StructWay(one, a.Type))).Reverse()];
        }
        catch (NotModeledException)
        {
            // Something above it is in an assembly that is not there. Then it is not looked for.
            return [];
        }
    }
}
