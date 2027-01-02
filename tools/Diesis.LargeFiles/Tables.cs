// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Buffers.Binary;
using System.Collections.Generic;
using System.Text;

namespace Diesis.LargeFiles;

/// <summary>What a line defines.</summary>
internal enum LineKind { Other, Name, Level, Term, Declaration }

/// <summary>
/// A number for each name, level, term and declaration that depends on its content alone and not on where it stands. Two names that are
/// the same in two exports have the same number, and so has everything else that is the same and is written in the same way. Two that differ nearly never have.
/// </summary>
internal sealed class Tables
{
    private readonly List<ulong> _names = [0x6e616d65], _levels = [0x6c65766c], _terms = [];

    public Counts Counts => new(_names.Count, _levels.Count, _terms.Count);

    public ulong Name(long number) => Of(_names, number);

    /// <summary>The number of a name that has no other in front of it.</summary>
    public static ulong Root(string name)
    {
        var tables = new Tables();
        tables.Add(Encoding.UTF8.GetBytes($$$"""{"in":1,"str":{"pre":0,"str":"{{{name}}}"}}"""), []);
        return tables.Name(1);
    }

    /// <summary>Takes up a line.</summary>
    /// <param name="line">The line, without its end.</param>
    /// <param name="declared">Gets the names that it declares.</param>
    public (LineKind Kind, ulong Content) Add(ReadOnlySpan<byte> line, List<long> declared)
    {
        declared.Clear();
        var reader = new Reader(this, declared);
        Record.Visit(line, ref reader);
        switch (reader.Kind)
        {
            case LineKind.Name: _names.Add(NameLine.Of(line) is { } name ? Of(name) : reader.Content); break;
            case LineKind.Level: _levels.Add(reader.Content); break;
            case LineKind.Term: _terms.Add(reader.Content); break;
        }
        return (reader.Kind == LineKind.Other && declared.Count > 0 ? LineKind.Declaration : reader.Kind, reader.Content);
    }

    // By what the name is, and not by how its line is written. A line that cannot be read is a name of its own.
    private ulong Of(NameLine name)
    {
        ulong sum = Mix(name.IsText ? 1UL : 2UL, Of(_names, name.Parent));
        foreach (char c in name.Last) sum = Mix(sum, c);
        return sum;
    }

    private static ulong Of(List<ulong> table, long number)
        => (ulong)number < (ulong)table.Count ? table[(int)number] : Mix(0xdead, (ulong)number);

    private static ulong Mix(ulong sum, ulong next)
    {
        ulong mixed = (sum ^ next) * 0x9E3779B97F4A7C15;
        return mixed ^ (mixed >> 29);
    }

    private ref struct Reader(Tables tables, List<long> declared) : IRecordVisitor
    {
        private readonly Tables _tables = tables;
        private readonly List<long> _declared = declared;

        public LineKind Kind;
        public ulong Content = 1;

        public void Text(ReadOnlySpan<byte> text)
        {
            for (; text.Length >= 8; text = text[8..]) Content = Mix(Content, BinaryPrimitives.ReadUInt64LittleEndian(text));
            foreach (byte b in text) Content = Mix(Content, b);
        }

        public void Number(Number kind, ReadOnlySpan<byte> digits)
        {
            switch (kind)
            {
                case LargeFiles.Number.OwnName: Kind = LineKind.Name; return;
                case LargeFiles.Number.OwnLevel: Kind = LineKind.Level; return;
                case LargeFiles.Number.OwnTerm: Kind = LineKind.Term; return;
            }
            if (kind is LargeFiles.Number.Plain or LargeFiles.Number.Unknown || digits.Length >= 18)
            {
                Text(digits);
                return;
            }
            long number = Bytes.ToNumber(digits);
            if (kind == LargeFiles.Number.Declared) _declared.Add(number);
            Content = Mix(Content, Of(kind switch
            {
                LargeFiles.Number.Level => _tables._levels,
                LargeFiles.Number.Term => _tables._terms,
                _ => _tables._names,
            }, number));
        }
    }
}
