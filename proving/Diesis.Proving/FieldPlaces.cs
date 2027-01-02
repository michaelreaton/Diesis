// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <summary>
/// Where the fields of a type lie that says so itself (<c>LayoutKind.Explicit</c>). A model gives each field a value of its own. That is right only when no field lies over another.
/// Room between the fields, and behind them, is no part of a value: only pointers and memory read as another type reach it, and those are refused.
/// </summary>
internal static class FieldPlaces
{
    /// <summary>More than any type has that is written by hand. The runtime has a limit, too.</summary>
    private const int Most = 1 << 16;

    /// <summary>Half of what the runtime allows, for fields without an object.</summary>
    private const int MostWithoutObjects = 1 << 26;

    /// <summary>Whether each field of a type with offsets has a place for itself. A field of which the size is not known here makes the answer no.</summary>
    public static bool AreApart(CodeAssembly assembly, TypeDefinitionHandle type)
    {
        using CodeLibrary.StrictUse strict = assembly.Library.Strict();
        TypeDefinition definition = assembly.Metadata.GetTypeDefinition(type);
        return MayHaveOffsets(assembly, definition) && Explicit(assembly, definition, mayRefer: true, Deep) is not null;
    }

    /// <summary>The runtime loads no generic type with offsets. And the fields of a base class would lie before these.</summary>
    private static bool MayHaveOffsets(CodeAssembly assembly, TypeDefinition type)
        => type.GetGenericParameters().Count == 0 && !type.BaseType.IsNil && assembly.IsOfCoreLib(type.BaseType) && assembly.NameOf(type.BaseType) is "System.ValueType" or "System.Object";

    /// <summary>
    /// Whether the runtime loads a type with offsets. Two numbers may share a byte there, but an object and a number may not. A field of which the size is not known here makes the answer no. Of a struct with both in it only the
    /// runtime knows where they are. But they are at the same places in all structs of one form, so that these may lie over each other.
    /// </summary>
    public static bool AreLoaded(CodeAssembly assembly, TypeDefinitionHandle type)
    {
        using CodeLibrary.StrictUse strict = assembly.Library.Strict();
        TypeDefinition definition = assembly.Metadata.GetTypeDefinition(type);
        if (!MayHaveOffsets(assembly, definition)) return false;
        var places = new List<(int Start, int End, bool IsObject)>();
        (int Start, string Form, CilType Type)? both = null;
        foreach (FieldDefinition field in InstanceFields(assembly, definition))
        {
            CilType content = LoadedTypes.Unmarked(field.DecodeSignature(assembly.Types, CilContext.None));
            int start = field.GetOffset();
            if (assembly.Library.LoadedTypes.HoldsNoObject(content))
            {
                // Such a field may lie anywhere, only not over an object.
                if (start < 0 || start > MostWithoutObjects || assembly.Library.LoadedTypes.BytesIn(content) is not (<= MostWithoutObjects and var size)) return false;
                places.Add((start, start + (int)size, false));
            }
            else
            {
                if (start < 0 || start > Most || start % 8 != 0) return false;
                if (IsOneReference(content)) places.Add((start, start + 8, true));
                else if (assembly.Library.LoadedTypes.FormOf(content) is not { } form || (both is var (there, other, before) && (there != start || (other != form && !HaveOneShape(content, before))))) return false;
                else both ??= (start, form, content);
            }
        }
        // How much room such a struct needs is not known here.
        if (both is var (first, _, _) && places.Any(p => p.End > first)) return false;
        return !places.Any(o => o.IsObject && places.Any(p => !p.IsObject && p.Start < o.End && o.Start < p.End));
    }

    /// <summary>Whether two types are one generic struct, of which each part is the same with the type arguments of both. .NET orders the fields of a struct by what they are, so the order is the same, too.</summary>
    private static bool HaveOneShape(CilType a, CilType b)
        => a.Kind == CilTypeKind.Generic && b.Kind == CilTypeKind.Generic && a.Element!.SameAs(b.Element!) && a.Element.Assembly is { } from && MemoryLayouts.AreOneShape(from.Library.MemoryLayouts.Of(a), from.Library.MemoryLayouts.Of(b));

    /// <summary>So many structs may lie in each other. A damaged file could have one that contains itself.</summary>
    private const int Deep = 16;

    /// <summary>The size of a type with offsets, and what its place has to be a multiple of. Null when something is not known, or when two fields share a byte.</summary>
    private static (int Bytes, int Multiple)? Explicit(CodeAssembly assembly, TypeDefinition type, bool mayRefer, int deep)
    {
        var places = new List<(int Start, int End)>();
        int end = 0, most = 1;
        foreach (FieldDefinition field in InstanceFields(assembly, type))
        {
            if (SizeOf(field.DecodeSignature(assembly.Types, CilContext.None), mayRefer, deep - 1) is not var (bytes, multiple)) return null;
            int start = field.GetOffset();
            // A reference that is not at a multiple of its size, and a type of this size: the runtime loads neither.
            if (start < 0 || start > Most || start % multiple != 0) return null;
            places.Add((start, start + bytes));
            end = Math.Max(end, start + bytes);
            most = Math.Max(most, multiple);
        }
        // One that only has a size holds what its methods write there as other types. Nothing can be said of that.
        if (places.Count == 0) return null;
        places.Sort();
        for (int i = 1; i < places.Count; i++)
            if (places[i].Start < places[i - 1].End) return null;
        int size = Up(Math.Max(end, type.GetLayout().Size), most);
        return size <= Most ? (size, most) : null;
    }

    /// <summary>The size of a field, or more than that: a type that needs less room is still apart from the others.</summary>
    private static (int Bytes, int Multiple)? SizeOf(CilType declared, bool mayRefer, int deep)
    {
        CilType type = CodeTypes.Underlying(declared);
        if (IsOneReference(type)) return mayRefer ? (8, 8) : null;
        if (type.Kind == CilTypeKind.Primitive)
        {
            int bytes = type.Primitive switch
            {
                PrimitiveTypeCode.Boolean or PrimitiveTypeCode.SByte or PrimitiveTypeCode.Byte => 1,
                PrimitiveTypeCode.Int16 or PrimitiveTypeCode.UInt16 or PrimitiveTypeCode.Char => 2,
                PrimitiveTypeCode.Int32 or PrimitiveTypeCode.UInt32 or PrimitiveTypeCode.Single => 4,
                PrimitiveTypeCode.Int64 or PrimitiveTypeCode.UInt64 or PrimitiveTypeCode.Double or PrimitiveTypeCode.IntPtr or PrimitiveTypeCode.UIntPtr => 8,
                _ => 0,
            };
            return bytes > 0 ? (bytes, bytes) : null;
        }
        if (type.Kind != CilTypeKind.Named || deep <= 0) return null;
        (CodeAssembly assembly, TypeDefinitionHandle handle) = type.Assembly!.Resolve(type.Handle);
        TypeDefinition definition = assembly.Metadata.GetTypeDefinition(handle);
        if (!CodeTypes.IsStruct(assembly, handle)) return null;
        // The runtime gives some of its own types another place than their fields say, and one with elements in a row has more room than its field.
        if (assembly.NameOf(handle) is "System.Int128" or "System.UInt128" || assembly.HasAttributeOfDotnet(definition.GetCustomAttributes(), "System.Runtime.CompilerServices.InlineArrayAttribute")) return null;
        switch (definition.Attributes & TypeAttributes.LayoutMask)
        {
            case TypeAttributes.ExplicitLayout:
                return definition.GetGenericParameters().Count > 0 ? null : Explicit(assembly, definition, mayRefer: false, deep);
            case TypeAttributes.SequentialLayout:
                int end = 0, most = 1;
                foreach (FieldDefinition field in InstanceFields(assembly, definition))
                {
                    if (SizeOf(field.DecodeSignature(assembly.Types, CilContext.None), mayRefer: false, deep - 1) is not var (bytes, multiple)) return null;
                    end = Up(end, multiple) + bytes;
                    most = Math.Max(most, multiple);
                    if (end > Most) return null;
                }
                TypeLayout layout = definition.GetLayout();
                // A type that asks to be packed can begin anywhere, and one without fields has one byte.
                return end == 0 || layout is { IsDefault: false, PackingSize: > 0 } || layout.Size > Most ? null : (Up(Math.Max(end, layout.Size), most), most);
            default:
                return null;
        }
    }

    /// <summary>Not <see cref="CilType.IsReference"/>: that counts a <c>Span</c> and a <c>Memory</c> too, and they are a reference with one or two numbers behind it.</summary>
    private static bool IsOneReference(CilType type)
        => type.Kind == CilTypeKind.Array || (type.Kind == CilTypeKind.Named && !type.IsValueType) || (type.Kind == CilTypeKind.Generic && !type.Element!.IsValueType)
            || type.Is(PrimitiveTypeCode.String) || type.Is(PrimitiveTypeCode.Object);

    private static IEnumerable<FieldDefinition> InstanceFields(CodeAssembly assembly, TypeDefinition type)
    {
        foreach (FieldDefinitionHandle handle in type.GetFields())
        {
            FieldDefinition field = assembly.Metadata.GetFieldDefinition(handle);
            if ((field.Attributes & FieldAttributes.Static) == 0) yield return field;
        }
    }

    private static int Up(int size, int multiple) => (size + multiple - 1) / multiple * multiple;
}
