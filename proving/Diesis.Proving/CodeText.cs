// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Globalization;
using System.Linq;
using System.Numerics;
using System.Reflection.Metadata;
using System.Text;

namespace Diesis.Proving;

/// <summary>Writes a value as a person writes it in C#.</summary>
internal static class CodeText
{
    /// <param name="value">The value, as <see cref="ModelRunner"/> has it.</param>
    /// <param name="type">Its type in the code. Null for several results of one call.</param>
    public static string Of(object? value, CilType? type)
    {
        switch (value)
        {
            case null: return "nothing";
            // An object of another type than the method tests for.
            case ModelRunner.Perhaps { Content: ModelRunner.Perhaps { Content: null } }: return "new object()";
            case ModelRunner.Perhaps perhaps: return perhaps.Content is { } content ? Of(content, type) : "null";
            case bool yes: return yes ? "true" : "false";
            case double real:
                return double.IsNaN(real) ? "double.NaN" : double.IsPositiveInfinity(real) ? "double.PositiveInfinity" : double.IsNegativeInfinity(real) ? "double.NegativeInfinity"
                    : real.ToString("R", CultureInfo.InvariantCulture) is var digits && digits.All(static c => char.IsAsciiDigit(c) || c == '-') ? digits + ".0" : digits;
            case float real:
                return float.IsNaN(real) ? "float.NaN" : float.IsPositiveInfinity(real) ? "float.PositiveInfinity" : float.IsNegativeInfinity(real) ? "float.NegativeInfinity" : real.ToString("R", CultureInfo.InvariantCulture) + "f";
            case decimal real: return real.ToString(CultureInfo.InvariantCulture) + "m";
            case BigInteger whole: return whole >= long.MinValue && whole <= long.MaxValue ? whole.ToString(CultureInfo.InvariantCulture) : Parsed("System.Numerics.BigInteger", whole.ToString(CultureInfo.InvariantCulture));
            case UInt128 number: return Number(number, type);
            case string text: return Of(text);
            case object[] parts when type?.Kind == CilTypeKind.Array || IsList(type):
                CilType? element = ElementOf(type!);
                return $"[{string.Join(", ", Elements([.. parts.Select(p => Of(p, element))]))}]";
            case object[] parts when type is not null && CodeTypes.Of(type).Record is { } record:
                return $"{(record.IsInterface ? "" : "new ")}{type.Text} {{ {string.Join(", ", record.Fields.Zip(parts, static (f, p) => $"{f.Name} = {Of(p, f.Code)}"))} }}";
            case object[] parts: return $"({string.Join(", ", parts.Select(static p => Of(p, null)))})";
            default: return value.ToString()!;
        }
    }

    /// <summary>Writes what a method is given for an <c>object</c> that it tests for a type. A number there has to say its type itself: <c>7</c> is an <c>int</c> and no <c>uint</c>.</summary>
    public static string OfObject(object? value, CilType type)
    {
        string text = Of(value, type);
        while (value is ModelRunner.Perhaps { Content: { } content }) value = content;
        bool saysItsType = type is { Kind: CilTypeKind.Primitive, Primitive: PrimitiveTypeCode.Int32 or PrimitiveTypeCode.Double or PrimitiveTypeCode.Char } || text.StartsWith('(') || text.StartsWith($"{type.Text}.", StringComparison.Ordinal);
        return value is not (UInt128 or BigInteger or double) || saysItsType ? text : text.StartsWith('-') ? $"({type.Text})({text})" : $"({type.Text}){text}";
    }

    /// <summary>A text as it stands in C#. What a person cannot see on a screen is written by its number, and so is half of a letter.</summary>
    public static string Of(string text)
    {
        var written = new StringBuilder("\"");
        for (int i = 0; i < text.Length; i++)
        {
            char c = text[i];
            if (c is '"' or '\\') written.Append('\\').Append(c);
            else if (c is >= ' ' and <= '~') written.Append(c);
            else if (char.IsLetterOrDigit(c)) written.Append(c);
            else if (i + 1 < text.Length && char.IsSurrogatePair(c, text[i + 1])) written.Append(c).Append(text[++i]);
            else written.Append(CultureInfo.InvariantCulture, $"\\u{(int)c:x4}");
        }
        return written.Append('"').ToString();
    }

    /// <summary>The type of the elements of an array or a list, or null for another type.</summary>
    public static CilType? ElementOf(CilType type) => type.Kind == CilTypeKind.Generic ? type.Arguments is [var only] ? only : null : type.Element;

    /// <summary>The elements, with many equal ones in a row as one piece.</summary>
    private static IEnumerable<string> Elements(string[] elements)
    {
        for (int i = 0, next; i < elements.Length; i = next)
        {
            for (next = i + 1; next < elements.Length && elements[next] == elements[i];) next++;
            if (next - i > 5) yield return $".. Enumerable.Repeat({elements[i]}, {next - i})";
            else foreach (string one in elements[i..next]) yield return one;
        }
    }

    private static bool IsList(CilType? type) => type is not null && CodeTypes.ElementOfList(type) is not null;

    private static string Number(UInt128 number, CilType? type)
    {
        CilType? plain = type is null ? null : CodeTypes.Underlying(type);
        string text = plain is not { Kind: CilTypeKind.Primitive } ? Long(number, type?.Text)
            : plain.Primitive switch
            {
                PrimitiveTypeCode.SByte => ((sbyte)(byte)number).ToString(CultureInfo.InvariantCulture),
                PrimitiveTypeCode.Int16 => ((short)(ushort)number).ToString(CultureInfo.InvariantCulture),
                PrimitiveTypeCode.Int32 => ((int)(uint)number) switch { int.MinValue => "int.MinValue", int.MaxValue => "int.MaxValue", var n => n.ToString(CultureInfo.InvariantCulture) },
                PrimitiveTypeCode.Int64 => ((long)(ulong)number) switch { long.MinValue => "long.MinValue", long.MaxValue => "long.MaxValue", var n => n.ToString(CultureInfo.InvariantCulture) },
                PrimitiveTypeCode.Char => $"(char){number.ToString(CultureInfo.InvariantCulture)}",
                _ => number.ToString(CultureInfo.InvariantCulture),
            };
        return plain is not null && type!.Kind != CilTypeKind.Primitive && plain.Kind == CilTypeKind.Primitive ? text.StartsWith('-') ? $"({type.Text})({text})" : $"({type.Text}){text}" : text;
    }

    /// <summary>A number of 128 bits. C# has no way to write one that is too large for a <c>long</c> and a <c>ulong</c>.</summary>
    private static string Long(UInt128 number, string? type)
    {
        string text = type == "System.Int128" ? ((Int128)number).ToString(CultureInfo.InvariantCulture) : number.ToString(CultureInfo.InvariantCulture);
        bool isWritten = number <= ulong.MaxValue || (type == "System.Int128" && (Int128)number < 0 && (Int128)number >= long.MinValue);
        return isWritten || type is null ? text : Parsed(type, text);
    }

    private static string Parsed(string type, string digits) => $"{type}.Parse(\"{digits}\")";
}
