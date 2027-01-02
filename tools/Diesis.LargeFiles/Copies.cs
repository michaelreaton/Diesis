// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;

namespace Diesis.LargeFiles;

/// <summary>
/// Makes a large export out of a small one: many copies, each below a name of its own. No constant in it has a name that a
/// kernel or a test knows, so every test can be put in as it is, also one that declares its own <c>Nat</c> or <c>Eq</c>.
/// </summary>
/// <remarks>
/// What needs such a name is left out, with all that rests on it: the literals, the quotients, the axioms, of which some checkers
/// take only the three usual ones, and the markers such as <c>outParam</c>, which a kernel takes off the types in a recursor. What no
/// constant is in is written once, as an exporter would.
/// </remarks>
internal static class Copies
{
    private static readonly string[] Markers = ["optParam", "autoParam", "outParam", "semiOutParam"];

    private sealed record Line(byte[] Text, LineKind Kind, List<(Number Kind, long To)> Points);

    public static void Write(byte[] small, int copies, string path) => Whole.Write(path, file => Write(small, copies, file));

    private static void Write(byte[] small, int copies, FileStream file)
    {
        var tables = new Tables();
        var lines = new List<Line>();
        List<long> declared = [];
        int header = small.AsSpan().IndexOf((byte)'\n') + 1;
        for (int from = header; from < small.Length;)
        {
            int length = small.AsSpan(from).IndexOf((byte)'\n');
            if (length < 0) length = small.Length - from;
            byte[] text = small.AsSpan(from, length).ToArray();
            (LineKind kind, _) = tables.Add(text, declared);
            List<(Number, long)> points = [];
            var collector = new Collector(points);
            Record.Visit(text, ref collector);
            lines.Add(new(text, kind, points));
            from += length + 1;
        }

        // Which declarations stay, and which terms have a constant in them.
        List<Line> terms = [.. lines.Where(line => line.Kind == LineKind.Term)], names = [.. lines.Where(line => line.Kind == LineKind.Name)];
        bool[] gone = new bool[terms.Count], own = new bool[terms.Count], needed = new bool[terms.Count], ofConstant = new bool[names.Count + 1];
        HashSet<ulong> markers = [.. Markers.Select(Tables.Root)];
        var goneNames = new HashSet<long>(Enumerable.Range(1, names.Count).Select(static i => (long)i).Where(i => markers.Contains(tables.Name(i))));
        var kept = new HashSet<Line>();
        // The terms of a record stand before it and are used after it, so what is left out is found in several turns.
        for (int before = -1; before != goneNames.Count;)
        {
            before = goneNames.Count;
            kept.Clear();
            int at = 0;
            foreach (Line line in lines)
            {
                bool without = line.Points.Any(p => (p.Kind == Number.Term && gone[p.To]) || (p.Kind is Number.Constant && goneNames.Contains(p.To)));
                if (line.Kind == LineKind.Term)
                {
                    gone[at] = without || line.Text.AsSpan().IndexOf("\"natVal\""u8) >= 0 || line.Text.AsSpan().IndexOf("\"strVal\""u8) >= 0;
                    own[at] = line.Points.Any(p => p.Kind == Number.Constant || (p.Kind == Number.Term && own[p.To]));
                    at++;
                }
                else if (line.Kind == LineKind.Declaration)
                {
                    IEnumerable<long> declares = line.Points.Where(static p => p.Kind == Number.Declared).Select(static p => p.To);
                    if (without || line.Text.AsSpan().StartsWith("{\"quot\""u8) || line.Text.AsSpan().StartsWith("{\"axiom\""u8) || declares.Any(goneNames.Contains)) goneNames.UnionWith(declares);
                    else kept.Add(line);
                }
            }
        }
        foreach (Line line in kept) Need(line);
        for (int i = terms.Count - 1; i >= 0; i--)
            if (needed[i]) Need(terms[i]);
        for (int i = names.Count; i > 0; i--)
            if (ofConstant[i]) ofConstant[names[i - 1].Points.First(p => p.Kind == Number.Parent).To] = true;

        void Need(Line line)
        {
            foreach ((Number kind, long to) in line.Points)
            {
                if (kind == Number.Term) needed[to] = true;
                else if (kind is Number.Constant or Number.Declared) ofConstant[to] = true;
            }
        }

        file.Write(small, 0, header);
        foreach (Line line in lines)
            if (line.Kind is LineKind.Name or LineKind.Level) WriteLine(file, line.Text);
        long nextName = names.Count + 1, nextTerm = 0;
        long[] termAt = new long[terms.Count], nameAt = new long[names.Count + 1];
        var written = new Bytes();
        for (int i = 0; i < terms.Count; i++)
            if (needed[i] && !own[i]) Put(terms[i], nextTerm, i);
        for (int copy = 1; copy <= copies; copy++)
        {
            nameAt[0] = nextName++;
            WriteLine(file, System.Text.Encoding.ASCII.GetBytes($$$"""{"in":{{{nameAt[0]}}},"str":{"pre":0,"str":"copy{{{copy}}}"}}"""));
            for (int i = 1; i <= names.Count; i++)
                if (ofConstant[i])
                {
                    nameAt[i] = nextName++;
                    Put(names[i - 1], nameAt[i], -1);
                }
            int term = 0;
            foreach (Line line in lines)
            {
                if (line.Kind == LineKind.Term)
                {
                    if (needed[term] && own[term]) Put(line, nextTerm, term);
                    term++;
                }
                else if (kept.Contains(line))
                {
                    Put(line, 0, -1);
                }
            }
        }

        void Put(Line line, long number, int term)
        {
            written.Clear();
            var writer = new Writer(written, number, nameAt, termAt);
            Record.Visit(line.Text, ref writer);
            WriteLine(file, written.Written);
            if (term < 0) return;
            termAt[term] = number;
            nextTerm++;
        }
    }

    private static void WriteLine(FileStream file, ReadOnlySpan<byte> text)
    {
        file.Write(text);
        file.WriteByte((byte)'\n');
    }

    private readonly ref struct Collector(List<(Number, long)> found) : IRecordVisitor
    {
        private readonly List<(Number, long)> _found = found;

        public void Text(ReadOnlySpan<byte> text)
        {
        }

        public void Number(Number kind, ReadOnlySpan<byte> digits) => _found.Add((kind, kind == LargeFiles.Number.Plain ? 0 : Bytes.ToNumber(digits)));
    }

    private readonly ref struct Writer(Bytes to, long number, long[] names, long[] terms) : IRecordVisitor
    {
        private readonly Bytes _to = to;
        private readonly long _number = number;
        private readonly long[] _names = names, _terms = terms;

        public void Text(ReadOnlySpan<byte> text) => _to.Add(text);

        public void Number(Number kind, ReadOnlySpan<byte> digits)
        {
            switch (kind)
            {
                case LargeFiles.Number.OwnName or LargeFiles.Number.OwnTerm: _to.Add(_number); break;
                case LargeFiles.Number.Parent or LargeFiles.Number.Declared or LargeFiles.Number.Constant: _to.Add(_names[Bytes.ToNumber(digits)]); break;
                case LargeFiles.Number.Term: _to.Add(_terms[Bytes.ToNumber(digits)]); break;
                default: _to.Add(digits); break;
            }
        }
    }
}
