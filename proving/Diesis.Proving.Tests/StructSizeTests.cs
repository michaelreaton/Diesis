// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using System.Runtime.CompilerServices;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>.NET orders the fields of most structs itself, and no document says how. So the sizes that a model takes for them are compared with those that the running .NET gives.</summary>
public sealed class StructSizeTests
{
    [Fact]
    public void The_structs_of_dotnet_are_as_long_as_a_model_takes_them()
    {
        Assembly real = typeof(object).Assembly;
        using CodeLibrary library = CodeLibrary.Beside(real.Location, Path.GetDirectoryName(real.Location));
        CodeAssembly core = library.Open(real.Location);
        (CilType, Type)[] some =
        [
            (core.Types.GetPrimitiveType(PrimitiveTypeCode.Int32), typeof(int)), (core.Types.GetPrimitiveType(PrimitiveTypeCode.Byte), typeof(byte)), (core.Types.GetPrimitiveType(PrimitiveTypeCode.Int16), typeof(short)),
            (core.Types.GetPrimitiveType(PrimitiveTypeCode.String), typeof(string)), (StructOf("System.DateTime"), typeof(DateTime)), (StructOf("System.Guid"), typeof(Guid)), (StructOf("System.Int128"), typeof(Int128)),
        ];
        var random = new Random(3);
        var wrong = new List<string>();
        int same = 0;
        foreach (TypeDefinitionHandle handle in core.Metadata.TypeDefinitions)
        {
            if (!CodeTypes.IsStruct(core, handle)) continue;
            CilType declared = core.Types.GetTypeFromDefinition(core.Metadata, handle, (byte)SignatureTypeKind.ValueType);
            Type type = real.ManifestModule.ResolveType(MetadataTokens.GetToken(handle));
            int count = type.GetGenericArguments().Length;
            for (int i = 0; i < (count == 0 ? 1 : 12); i++)
            {
                (CilType Ours, Type Real)[] chosen = [.. Enumerable.Range(0, count).Select(_ => some[random.Next(some.Length)])];
                if (SizeOf(type, [.. chosen.Select(static c => c.Real)]) is not { } size) continue;
                CilType ours = count == 0 ? declared : core.Types.GetGenericInstantiation(declared, [.. chosen.Select(static c => c.Ours)]);
                try
                {
                    if (StructSizes.Of(library.MemoryLayouts.Of(ours)) is not { } said) continue;
                    if (said == size) same++;
                    else wrong.Add($"{ours.Text}: {said}, and not {size}");
                }
                catch (NotModeledException)
                {
                    // Of a few nobody says how long they are, as of a vector that is as long as the processor has it.
                }
            }
        }
        Assert.True(wrong.Count == 0, string.Join(Environment.NewLine, wrong));
        Assert.InRange(same, 1000, int.MaxValue);

        CilType StructOf(string name) => core.TryFindType(name, out TypeDefinitionHandle handle) ? core.Types.GetTypeFromDefinition(core.Metadata, handle, (byte)SignatureTypeKind.ValueType) : throw new InvalidOperationException(name);
    }

    /// <returns>Null for a type that .NET makes no value of, and for one that cannot be a type argument.</returns>
    private static int? SizeOf(Type type, Type[] arguments)
    {
        try
        {
            Type closed = arguments.Length == 0 ? type : type.MakeGenericType(arguments);
            return closed.IsByRefLike || closed == typeof(void) ? null : RuntimeHelpers.SizeOf(closed.TypeHandle);
        }
        catch (Exception problem) when (problem is ArgumentException or TypeLoadException)
        {
            return null;
        }
    }
}
