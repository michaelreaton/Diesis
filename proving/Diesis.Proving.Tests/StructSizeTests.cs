// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Reflection.Emit;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using System.Runtime.CompilerServices;
using System.Runtime.Intrinsics;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>.NET orders the fields of most structs itself, and no document says how. So the sizes that a model takes for them are compared with those that the running .NET gives.</summary>
public sealed class StructSizeTests
{
    [Fact]
    public void The_structs_of_dotnet_are_as_long_as_a_model_takes_them()
    {
        using CodeLibrary library = Library();
        var wrong = new List<string>();
        int same = 0;
        foreach ((CilType ours, Type real) in Structs(library))
        {
            if (LayoutOf(library, ours) is not { } layout || StructSizes.Of(layout) is not { } said) continue;
            int size = RuntimeHelpers.SizeOf(real.TypeHandle);
            if (said == size) same++;
            else wrong.Add($"{ours.Text}: {said}, and not {size}");
        }
        Assert.True(wrong.Count == 0, string.Join(Environment.NewLine, wrong));
        Assert.InRange(same, 1000, int.MaxValue);
    }

    [Fact]
    public void The_fields_of_structs_without_references_stand_where_a_model_takes_them()
    {
        using CodeLibrary library = Library();
        var wrong = new List<string>();
        int same = 0, chosenByNet = 0;
        foreach ((CilType ours, Type real) in Structs(library))
        {
            if (LayoutOf(library, ours) is not { IsBytes: true, Times: null } layout) continue;
            Dictionary<int, FieldInfo> fields = real.GetFields(BindingFlags.Instance | BindingFlags.Public | BindingFlags.NonPublic).ToDictionary(static f => f.MetadataToken);
            foreach (((_, FieldDefinitionHandle handle), MemoryField field) in layout.Fields)
            {
                int place = PlaceOf(real, fields[MetadataTokens.GetToken(handle)]);
                if (place == field.Offset) same++;
                else wrong.Add($"{field.Name} of {ours.Text}: {field.Offset}, and not {place}");
                if (real.IsAutoLayout && layout.Fields.Count > 1) chosenByNet++;
            }
        }
        Assert.True(wrong.Count == 0, string.Join(Environment.NewLine, wrong));
        Assert.InRange(same, 1000, int.MaxValue);
        Assert.InRange(chosenByNet, 100, int.MaxValue);
    }

    private static CodeLibrary Library() => CodeLibrary.Beside(typeof(object).Assembly.Location, Path.GetDirectoryName(typeof(object).Assembly.Location));

    /// <returns>Null for the few of which nobody says how long they are, as for a vector that is as long as the processor has it.</returns>
    private static MemoryLayout? LayoutOf(CodeLibrary library, CilType type)
    {
        try
        {
            return library.MemoryLayouts.Of(type);
        }
        catch (NotModeledException)
        {
            return null;
        }
    }

    /// <summary>The structs of the library that every program has, the generic ones with several types.</summary>
    private static IEnumerable<(CilType Ours, Type Real)> Structs(CodeLibrary library)
    {
        Assembly real = typeof(object).Assembly;
        CodeAssembly core = library.Open(real.Location);
        (CilType, Type)[] some =
        [
            (core.Types.GetPrimitiveType(PrimitiveTypeCode.Int32), typeof(int)), (core.Types.GetPrimitiveType(PrimitiveTypeCode.Byte), typeof(byte)), (core.Types.GetPrimitiveType(PrimitiveTypeCode.Int16), typeof(short)),
            (core.Types.GetPrimitiveType(PrimitiveTypeCode.String), typeof(string)), (StructOf("System.DateTime"), typeof(DateTime)), (StructOf("System.Guid"), typeof(Guid)), (StructOf("System.Int128"), typeof(Int128)),
            // Each of these stands at a multiple of its own length.
            (VectorOf(64), typeof(Vector64<byte>)), (VectorOf(128), typeof(Vector128<byte>)), (VectorOf(256), typeof(Vector256<byte>)), (VectorOf(512), typeof(Vector512<byte>)),
        ];
        var random = new Random(3);
        foreach (TypeDefinitionHandle handle in core.Metadata.TypeDefinitions)
        {
            if (!CodeTypes.IsStruct(core, handle)) continue;
            CilType declared = core.Types.GetTypeFromDefinition(core.Metadata, handle, (byte)SignatureTypeKind.ValueType);
            Type type = real.ManifestModule.ResolveType(MetadataTokens.GetToken(handle));
            int count = type.GetGenericArguments().Length;
            for (int i = 0; i < (count == 0 ? 1 : 40); i++)
            {
                (CilType Ours, Type Real)[] chosen = [.. Enumerable.Range(0, count).Select(_ => some[random.Next(some.Length)])];
                if (Closed(type, [.. chosen.Select(static c => c.Real)]) is { } closed) yield return (count == 0 ? declared : core.Types.GetGenericInstantiation(declared, [.. chosen.Select(static c => c.Ours)]), closed);
            }
        }

        CilType VectorOf(int bits) => core.Types.GetGenericInstantiation(StructOf($"System.Runtime.Intrinsics.Vector{bits}`1"), [core.Types.GetPrimitiveType(PrimitiveTypeCode.Byte)]);

        CilType StructOf(string name) => core.TryFindType(name, out TypeDefinitionHandle handle) ? core.Types.GetTypeFromDefinition(core.Metadata, handle, (byte)SignatureTypeKind.ValueType) : throw new InvalidOperationException(name);
    }

    /// <summary>How many bytes a field stands behind the beginning of its struct.</summary>
    private static int PlaceOf(Type type, FieldInfo field)
    {
        var method = new DynamicMethod("Place", typeof(int), [], typeof(StructSizeTests).Module, skipVisibility: true);
        ILGenerator code = method.GetILGenerator();
        LocalBuilder one = code.DeclareLocal(type);
        code.Emit(OpCodes.Ldloca, one);
        code.Emit(OpCodes.Ldflda, field);
        code.Emit(OpCodes.Conv_U);
        code.Emit(OpCodes.Ldloca, one);
        code.Emit(OpCodes.Conv_U);
        code.Emit(OpCodes.Sub);
        code.Emit(OpCodes.Conv_I4);
        code.Emit(OpCodes.Ret);
        return method.CreateDelegate<Func<int>>()();
    }

    /// <returns>Null for a type that .NET makes no value of, and for one that cannot be a type argument.</returns>
    private static Type? Closed(Type type, Type[] arguments)
    {
        try
        {
            Type closed = arguments.Length == 0 ? type : type.MakeGenericType(arguments);
            if (closed.IsByRefLike || closed == typeof(void)) return null;
            _ = RuntimeHelpers.SizeOf(closed.TypeHandle);
            return closed;
        }
        catch (Exception problem) when (problem is ArgumentException or TypeLoadException)
        {
            return null;
        }
    }
}
