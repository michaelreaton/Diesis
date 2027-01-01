// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Buffers;
using System.Linq;
using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <summary>What .NET says of a type as a text: <c>Name</c>, <c>FullName</c>, <c>Namespace</c> and <c>ToString()</c>.</summary>
internal static class ReflectedNames
{
    /// <summary>.NET writes a backslash in front of each of these in a name.</summary>
    private static readonly SearchValues<char> s_escaped = SearchValues.Create("\\,+&*[]");

    /// <summary>The text for a type that the code names.</summary>
    /// <param name="type">The type.</param>
    /// <param name="question">The name of the property, or <c>ToString</c>.</param>
    /// <param name="text">The text. Null when .NET gives null.</param>
    /// <returns>False when it is not known here. In the full name of a generic type stands the version of each library that its arguments are from.</returns>
    public static bool TryGet(CilType type, string question, out string? text)
    {
        text = question switch
        {
            "Name" => NameOf(type),
            "ToString" => TextOf(type),
            "FullName" => IsOrHasGeneric(type) ? null : TextOf(type),
            "Namespace" => SpaceOf(type),
            _ => null,
        };
        if (text is null) return false;
        if (question == "Namespace" && text.Length == 0) text = null;
        return true;
    }

    private static bool IsOrHasGeneric(CilType type) => type.Kind == CilTypeKind.Generic || (type.Element is { } element && IsOrHasGeneric(element));

    private static (MetadataReader Metadata, TypeDefinition Type)? DefinitionOf(CilType type)
    {
        if (type is not { Kind: CilTypeKind.Named, Assembly: { } from } || MissingLibrary.IsNobody(type) || MissingLibrary.Has(type)) return null;
        (CodeAssembly assembly, TypeDefinitionHandle handle) = from.Resolve(type.Handle);
        return (assembly.Metadata, assembly.Metadata.GetTypeDefinition(handle));
    }

    private static string? NameOf(CilType type) => type.Kind switch
    {
        CilTypeKind.Primitive => NameOfPrimitive(type.Primitive),
        CilTypeKind.Array => NameOf(type.Element!) is { } element ? element + "[]" : null,
        CilTypeKind.Generic => NameOf(type.Element!),
        _ => DefinitionOf(type) is var (metadata, definition) ? metadata.GetString(definition.Name) : null,
    };

    private static string? SpaceOf(CilType type)
    {
        if (type.Kind == CilTypeKind.Primitive) return NameOfPrimitive(type.Primitive) is null ? null : "System";
        if (type.Kind is CilTypeKind.Array or CilTypeKind.Generic) return SpaceOf(type.Element!);
        if (DefinitionOf(type) is not var (metadata, definition)) return null;
        while (!definition.GetDeclaringType().IsNil) definition = metadata.GetTypeDefinition(definition.GetDeclaringType());
        return metadata.GetString(definition.Namespace);
    }

    /// <summary>The name with the namespace, the types around it and the arguments.</summary>
    private static string? TextOf(CilType type)
    {
        switch (type.Kind)
        {
            case CilTypeKind.Primitive: return NameOfPrimitive(type.Primitive) is { } name ? "System." + name : null;
            case CilTypeKind.Array: return TextOf(type.Element!) is { } element ? element + "[]" : null;
            case CilTypeKind.Generic:
                string?[] arguments = [.. type.Arguments.Select(TextOf)];
                return arguments.Contains(null) || Declared(type.Element!, arguments.Length) is not { } declared ? null : $"{declared}[{string.Join(',', arguments)}]";
            default: return Declared(type, 0);
        }
    }

    /// <summary>The same for a type without its arguments. Null when it has not so many: then it is the declaration that is meant.</summary>
    private static string? Declared(CilType type, int arguments)
    {
        if (DefinitionOf(type) is not var (metadata, definition) || definition.GetGenericParameters().Count != arguments) return null;
        string all = "";
        for (; ; definition = metadata.GetTypeDefinition(definition.GetDeclaringType()))
        {
            string name = metadata.GetString(definition.Name);
            if (name.AsSpan().ContainsAny(s_escaped)) return null;
            all = name + all;
            if (definition.GetDeclaringType().IsNil) break;
            all = "+" + all;
        }
        string space = metadata.GetString(definition.Namespace);
        return space.AsSpan().ContainsAny(s_escaped) ? null : space.Length == 0 ? all : $"{space}.{all}";
    }

    private static string? NameOfPrimitive(PrimitiveTypeCode type) => Enum.IsDefined(type) && type != PrimitiveTypeCode.TypedReference ? type.ToString() : null;
}
