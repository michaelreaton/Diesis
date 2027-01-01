// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Buffers;
using System.Collections.Generic;
using System.Globalization;
using System.IO;
using System.Linq;
using System.Numerics;

namespace Diesis.Largo;

/// <summary>Trees that were written down, each one once. <c>n5</c> is a number, <c>t2 7 8</c> a tree with the tag 2 and the trees of lines 7 and 8, counted from 0, <c>p 9</c> says that line 9 has the pins and <c>d 9</c> that it is a declaration.</summary>
public static class TreeFile
{
    private static readonly SearchValues<char> s_digitsAndBlanks = SearchValues.Create("0123456789 ");

    public static (int? Pins, List<int> Declarations) Read(Trees trees, string path)
    {
        List<int> values = [];
        List<int> declarations = [];
        int? pins = null;
        bool isEmpty = true;
        foreach (string line in File.ReadLines(path))
        {
            isEmpty = false;
            // This comes first, because .NET has wider rules for a number: even the narrowest ones allow NULs behind it.
            if (line.Length == 0 || line.AsSpan(1).ContainsAnyExcept(s_digitsAndBlanks)) throw Damaged();
            char kind = line[0];
            string[] rest = line[1..].Split(' ', StringSplitOptions.RemoveEmptyEntries);
            if (kind == 'n' && rest.Length == 1) values.Add(trees.Number(BigInteger.Parse(rest[0], CultureInfo.InvariantCulture)));
            else if (kind == 't' && rest.Length > 0) values.Add(trees.Tree(Number(rest[0], int.MaxValue), [.. rest[1..].Select(Value)]));
            else if (kind == 'p' && rest.Length == 1) pins = Value(rest[0]);
            else if (kind == 'd' && rest.Length == 1) declarations.Add(Value(rest[0]));
            else throw Damaged();

            int Value(string digits) => values[Number(digits, values.Count)];

            int Number(string digits, int end) => int.TryParse(digits, CultureInfo.InvariantCulture, out int number) && number < end ? number : throw Damaged();

            DeclinedException Damaged() => new($"This is no line of a file with trees: {(line.Length > 100 ? line[..100] : line)}");
        }
        // As in ExportFile: it may have been cut off.
        if (isEmpty) throw new DeclinedException("The file is empty.");
        return (pins, declarations);
    }
}
