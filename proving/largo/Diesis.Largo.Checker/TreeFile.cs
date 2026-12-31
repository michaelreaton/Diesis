// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Globalization;
using System.IO;
using System.Linq;
using System.Numerics;

namespace Diesis.Largo;

/// <summary>Trees that were written down, each one once. <c>n5</c> is a number, <c>t2 7 8</c> a tree with the tag 2 and the trees of lines 7 and 8, counted from 0, <c>p 9</c> says that line 9 has the pins and <c>d 9</c> that it is a declaration.</summary>
public static class TreeFile
{
    public static (int? Pins, List<int> Declarations) Read(Trees trees, string path)
    {
        List<int> values = [];
        List<int> declarations = [];
        int? pins = null;
        foreach (string line in File.ReadLines(path))
        {
            char kind = line.Length > 0 ? line[0] : ' ';
            string[] rest = kind == ' ' ? [] : line[1..].Split(' ', StringSplitOptions.RemoveEmptyEntries);
            if (kind == 'n' && rest.Length == 1 && BigInteger.TryParse(rest[0], NumberStyles.None, CultureInfo.InvariantCulture, out BigInteger number)) values.Add(trees.Number(number));
            else if (kind == 't' && rest.Length > 0) values.Add(trees.Tree(Number(rest[0], int.MaxValue), [.. rest[1..].Select(Value)]));
            else if (kind == 'p' && rest.Length == 1) pins = Value(rest[0]);
            else if (kind == 'd' && rest.Length == 1) declarations.Add(Value(rest[0]));
            else throw Damaged();

            int Value(string digits) => values[Number(digits, values.Count)];

            int Number(string digits, int end) => int.TryParse(digits, NumberStyles.None, CultureInfo.InvariantCulture, out int number) && number < end ? number : throw Damaged();

            DeclinedException Damaged() => new($"This is no line of a file with trees: {(line.Length > 100 ? line[..100] : line)}");
        }
        return (pins, declarations);
    }
}
