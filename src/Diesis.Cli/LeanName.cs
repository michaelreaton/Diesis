// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Globalization;
using System.Numerics;
using System.Text;

namespace Diesis.Cli;

/// <summary>
/// Names written as text on the command line and in reports, read and printed so that the text
/// identifies exactly one name.
/// </summary>
/// <remarks>
/// Components are separated by dots. A component made only of decimal digits is numeric. A
/// component written between « and » is a string component taken as written, which is how a
/// component that contains a dot, is empty, or is made only of digits is written.
/// <see cref="NameTable.Format"/> does not escape, so <c>a.b</c> and «a.b» print alike there;
/// they do not here.
/// </remarks>
public static class LeanName
{
    /// <summary>Reads a name. False when the text is not a well-formed name.</summary>
    public static bool TryParse(NameTable names, string text, out NameId name)
    {
        ArgumentNullException.ThrowIfNull(names);
        name = NameId.Anonymous;
        if (string.IsNullOrEmpty(text)) return false;

        var components = new List<(string? Str, BigInteger Num)>();
        int i = 0;
        while (true)
        {
            if (i < text.Length && text[i] == '«')
            {
                int close = text.IndexOf('»', i + 1);
                if (close < 0) return false;
                components.Add((text[(i + 1)..close], 0));
                i = close + 1;
            }
            else
            {
                int dot = text.IndexOf('.', i);
                int end = dot < 0 ? text.Length : dot;
                string part = text[i..end];
                if (part.Length == 0 || part.Contains('«', StringComparison.Ordinal) || part.Contains('»', StringComparison.Ordinal))
                    return false;
                if (IsDigits(part))
                {
                    components.Add((null, BigInteger.Parse(part, NumberStyles.None, CultureInfo.InvariantCulture)));
                }
                else
                {
                    components.Add((part, 0));
                }
                i = end;
            }

            if (i == text.Length) break;
            if (text[i] != '.') return false;
            i++;
            if (i == text.Length) return false;
        }

        foreach ((string? str, BigInteger num) in components)
            name = str is null ? names.Num(name, num) : names.Str(name, str);
        return true;
    }

    /// <summary>Prints a name so that <see cref="TryParse"/> reads it back as the same name.</summary>
    public static string Format(NameTable names, NameId name)
    {
        ArgumentNullException.ThrowIfNull(names);
        if (name.IsAnonymous) return "[anonymous]";
        var parts = new Stack<string>();
        NameId n = name;
        while (names.TryDecompose(n, out NameId prefix, out string? str, out long num))
        {
            parts.Push(str is not null ? Escape(str) : names.TryGetLargeNumber(n, out string digits) ? digits : num.ToString(CultureInfo.InvariantCulture));
            n = prefix;
        }
        var sb = new StringBuilder();
        foreach (string part in parts)
        {
            if (sb.Length > 0) sb.Append('.');
            sb.Append(part);
        }
        return sb.ToString();
    }

    private static string Escape(string component)
        => component.Length == 0 || IsDigits(component) || component.Contains('.', StringComparison.Ordinal)
           || component.Contains('«', StringComparison.Ordinal) || component.Contains('»', StringComparison.Ordinal)
            ? "«" + component + "»"
            : component;

    private static bool IsDigits(string s)
    {
        if (s.Length == 0) return false;
        foreach (char c in s)
            if (c is < '0' or > '9') return false;
        return true;
    }
}
