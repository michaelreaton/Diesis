// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;

namespace Diesis.Proving;

/// <summary>What the library says of the names of an enum, for the run of a model.</summary>
internal static class EnumNames
{
    /// <summary>The names of a text with commas between them, and the values to them.</summary>
    public static (ulong Value, string Name)[] Rows(string names, object values) => [.. ((object[])values).Zip(names.Split(','), static (v, n) => ((ulong)(UInt128)v, n))];

    /// <summary>The name of a number, or those of its parts. Null when there is none.</summary>
    public static string? Of((ulong Value, string Name)[] rows, bool areFlags, ulong number)
    {
        foreach ((ulong value, string name) in rows) if (value == number) return name;
        if (!areFlags) return null;
        if (number == 0) return "0";
        var found = new List<string>();
        for (int i = rows.Length - 1; i >= 0 && number != 0; i--)
        {
            if (rows[i].Value == 0 || (number & rows[i].Value) != rows[i].Value) continue;
            number &= ~rows[i].Value;
            found.Insert(0, rows[i].Name);
        }
        return number == 0 ? string.Join(", ", found) : null;
    }

    /// <summary>Reads a number of an enum, from its names or from digits.</summary>
    public static (WholeNumbers.Status Status, ulong Number) ReadEnum((ulong Value, string Name)[] rows, bool isAnyCase, int bits, bool isSigned, string text)
    {
        string from = text.TrimStart();
        if (from.Length == 0) return (WholeNumbers.Status.IsNone, 0);
        if (char.IsAsciiDigit(from[0]) || from[0] is '-' or '+')
        {
            (WholeNumbers.Status status, ulong number, int _) = WholeNumbers.Read(isNewer: true, bits, isSigned, 6, new WholeNumbers.Signs(ArePlain: true, HasHyphen: false, "+", "-"), from);
            if (status != WholeNumbers.Status.IsNone) return (status, number);
        }
        return Read(rows, isAnyCase, from) is { } named ? (WholeNumbers.Status.IsRead, named) : (WholeNumbers.Status.IsNone, 0);
    }

    /// <summary>The number that a text with names is. Null when one of them is not there.</summary>
    private static ulong? Read((ulong Value, string Name)[] rows, bool isAnyCase, string text)
    {
        string[] parts = text.Split(',');
        if (parts.Length > 1 && parts[^1].Length == 0) return null;
        ulong number = 0;
        foreach (string part in parts)
        {
            int at = Array.FindIndex(rows, r => r.Name.Equals(part.Trim(), isAnyCase ? StringComparison.OrdinalIgnoreCase : StringComparison.Ordinal));
            if (at < 0) return null;
            number |= rows[at].Value;
        }
        return number;
    }
}
