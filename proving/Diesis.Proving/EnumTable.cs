// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <summary>The names of an enum with their values, in the order in which .NET keeps them.</summary>
/// <param name="number">The type of the numbers.</param>
/// <param name="areFlags">Whether the enum has the attribute <c>[Flags]</c>.</param>
/// <param name="all">The values with their names.</param>
internal sealed class EnumTable(CilType number, bool areFlags, IReadOnlyList<(ulong Value, string Name)> all)
{
    /// <summary>Above this number of names no model has them.</summary>
    public const int MostNames = 2000;

    /// <summary>From one name more than this on, .NET looks for a value in the middle first.</summary>
    private const int MostOneByOne = 32;

    public CilType Number { get; } = number;

    public bool AreFlags { get; } = areFlags;

    public IReadOnlyList<(ulong Value, string Name)> All { get; } = all;

    /// <summary>Reads the names of an enum.</summary>
    /// <returns>Null for a type that is no enum, for one below which is no whole number, and for names that a model cannot write.</returns>
    public static EnumTable? Of(CilType type)
    {
        CilType number = CodeTypes.Underlying(type);
        if (number == type || number.Kind != CilTypeKind.Primitive || number.Primitive is not (PrimitiveTypeCode.SByte or PrimitiveTypeCode.Byte or PrimitiveTypeCode.Int16 or PrimitiveTypeCode.UInt16
            or PrimitiveTypeCode.Int32 or PrimitiveTypeCode.UInt32 or PrimitiveTypeCode.Int64 or PrimitiveTypeCode.UInt64)) return null;
        CilType declared = type.Kind == CilTypeKind.Generic ? type.Element! : type;
        (CodeAssembly assembly, TypeDefinitionHandle handle) = declared.Assembly!.Resolve(declared.Handle);
        MetadataReader metadata = assembly.Metadata;
        TypeDefinition definition = metadata.GetTypeDefinition(handle);
        List<(ulong Value, string Name)> all = [];
        foreach (FieldDefinitionHandle one in definition.GetFields())
        {
            FieldDefinition field = metadata.GetFieldDefinition(one);
            if ((field.Attributes & FieldAttributes.Static) == 0) continue;
            string name = metadata.GetString(field.Name);
            if (field.GetDefaultValue().IsNil || name.Length == 0 || all.Count == MostNames || name.Any(static c => c == ',' || char.IsControl(c) || char.IsSurrogate(c))) return null;
            BlobReader value = metadata.GetBlobReader(metadata.GetConstant(field.GetDefaultValue()).Value);
            all.Add((value.Length switch { 1 => value.ReadByte(), 2 => value.ReadUInt16(), 4 => value.ReadUInt32(), 8 => value.ReadUInt64(), _ => throw new BadImageFormatException(name) }, name));
        }
        ulong[] values = [.. all.Select(static a => a.Value)];
        if (Enumerable.Range(1, Math.Max(values.Length - 1, 0)).Any(i => values[i - 1] > values[i]))
        {
            // Names with one value have no order among each other, and .NET leaves them as this method does.
            string[] names = [.. all.Select(static a => a.Name)];
            Array.Sort(values, names);
            all = [.. values.Zip(names)];
        }
        return new EnumTable(number, assembly.HasAttribute(definition.GetCustomAttributes(), "System.FlagsAttribute"), all);
    }

    /// <summary>One name for each value: the one that <c>ToString()</c> gives.</summary>
    /// <param name="asFlags">Whether a number is taken apart when it has no name of its own.</param>
    public IReadOnlyList<(ulong Value, string Name)> Said(bool asFlags)
        => [.. All.Select(static a => a.Value).Distinct().Select(v => (v, All[asFlags ? v == 0 ? 0 : LastOf(v) : FoundFor(v)].Name))];

    private int LastOf(ulong value)
    {
        int last = All.Count - 1;
        while (All[last].Value != value) last--;
        return last;
    }

    /// <summary>The place at which .NET finds a value that is there.</summary>
    private int FoundFor(ulong value)
    {
        (int low, int high) = (0, All.Count - 1);
        if (All.Count <= MostOneByOne)
        {
            while (All[low].Value != value) low++;
            return low;
        }
        while (true)
        {
            int middle = (int)((uint)(low + high) >> 1);
            if (All[middle].Value == value) return middle;
            if (All[middle].Value < value) low = middle + 1;
            else high = middle - 1;
        }
    }
}
