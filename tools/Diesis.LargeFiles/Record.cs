// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Globalization;
using System.IO;
using System.Numerics;

namespace Diesis.LargeFiles;

/// <summary>What a number in a line of an export is.</summary>
internal enum Number
{
    /// <summary>A count, or the index of a variable: the same wherever the line stands.</summary>
    Plain,
    /// <summary>The number that this line gives to its own name, level or term.</summary>
    OwnName, OwnLevel, OwnTerm,
    /// <summary>The name in front of a name.</summary>
    Parent,
    /// <summary>The name of a universe parameter or of a bound variable. It means nothing outside of its declaration.</summary>
    LocalName,
    /// <summary>The name of a constant that this declaration declares.</summary>
    Declared,
    /// <summary>The name of a constant that is used.</summary>
    Constant,
    Level, Term,
    /// <summary>A number under a key that the format does not have.</summary>
    Unknown,
}

/// <summary>Goes through a line: text, a number, text, a number and so on.</summary>
internal interface IRecordVisitor
{
    void Text(ReadOnlySpan<byte> text);

    void Number(Number kind, ReadOnlySpan<byte> digits);
}

/// <summary>
/// Finds the numbers in a line of an export, and says what each of them is. It knows the keys of the format and nothing
/// else of it: a line that is no export, and no JSON either, goes through it as it is. It shares no code with the readers of Diesis.
/// </summary>
internal static class Record
{
    private enum Key { Other, Meta, Plain, In, Il, Ie, Pre, Local, Binder, Name, Constant, Level, Term, Const }

    private static Key KeyOf(ReadOnlySpan<byte> key) => key switch
    {
        _ when key.SequenceEqual("in"u8) => Key.In,
        _ when key.SequenceEqual("il"u8) => Key.Il,
        _ when key.SequenceEqual("ie"u8) => Key.Ie,
        _ when key.SequenceEqual("fn"u8) || key.SequenceEqual("arg"u8) || key.SequenceEqual("type"u8) || key.SequenceEqual("body"u8)
            || key.SequenceEqual("value"u8) || key.SequenceEqual("struct"u8) || key.SequenceEqual("expr"u8) || key.SequenceEqual("rhs"u8) => Key.Term,
        _ when key.SequenceEqual("name"u8) => Key.Name,
        _ when key.SequenceEqual("const"u8) => Key.Const,
        _ when key.SequenceEqual("lam"u8) || key.SequenceEqual("forallE"u8) || key.SequenceEqual("letE"u8) => Key.Binder,
        _ when key.SequenceEqual("us"u8) || key.SequenceEqual("succ"u8) || key.SequenceEqual("max"u8) || key.SequenceEqual("imax"u8)
            || key.SequenceEqual("sort"u8) => Key.Level,
        _ when key.SequenceEqual("pre"u8) => Key.Pre,
        _ when key.SequenceEqual("param"u8) || key.SequenceEqual("levelParams"u8) => Key.Local,
        _ when key.SequenceEqual("typeName"u8) || key.SequenceEqual("all"u8) || key.SequenceEqual("induct"u8) || key.SequenceEqual("ctor"u8)
            || key.SequenceEqual("ctors"u8) => Key.Constant,
        _ when key.SequenceEqual("i"u8) || key.SequenceEqual("bvar"u8) || key.SequenceEqual("idx"u8) || key.SequenceEqual("regular"u8)
            || key.SequenceEqual("cidx"u8) || key.SequenceEqual("nfields"u8) || key.SequenceEqual("numFields"u8) || key.SequenceEqual("numParams"u8)
            || key.SequenceEqual("numIndices"u8) || key.SequenceEqual("numMinors"u8) || key.SequenceEqual("numMotives"u8)
            || key.SequenceEqual("numNested"u8) => Key.Plain,
        _ when key.SequenceEqual("meta"u8) => Key.Meta,
        _ => Key.Other,
    };

    public static void Visit<TVisitor>(ReadOnlySpan<byte> line, ref TVisitor visitor)
        where TVisitor : struct, IRecordVisitor, allows ref struct
    {
        Span<Key> above = stackalloc Key[16];
        int depth = 0, written = 0, at = 0;
        Key key = Key.Other;
        while (at < line.Length)
        {
            byte c = line[at];
            if (c == (byte)'"')
            {
                int from = ++at;
                while (at < line.Length && line[at] != (byte)'"') at += line[at] == (byte)'\\' ? 2 : 1;
                if (at >= line.Length) break;
                int to = at++;
                int next = at;
                while (next < line.Length && line[next] is (byte)' ' or (byte)'\t' or (byte)'\r') next++;
                if (next < line.Length && line[next] == (byte)':') key = KeyOf(line[from..to]);
            }
            else if (c == (byte)'{')
            {
                if (depth < above.Length) above[depth] = key;
                depth++;
                at++;
            }
            else if (c == (byte)'}')
            {
                if (depth > 0 && --depth < above.Length) key = above[depth];
                at++;
            }
            else if (char.IsAsciiDigit((char)c))
            {
                int from = at;
                while (at < line.Length && char.IsAsciiDigit((char)line[at])) at++;
                // Not a whole number from zero, so none that points anywhere.
                bool whole = (from == 0 || line[from - 1] is not ((byte)'-' or (byte)'+' or (byte)'.'))
                    && (at == line.Length || line[at] is not ((byte)'.' or (byte)'e' or (byte)'E'));
                if (!whole) continue;
                Key parent = depth is > 0 and <= 16 ? above[depth - 1] : Key.Other;
                Number kind = key switch
                {
                    Key.Plain => Number.Plain,
                    Key.In => Number.OwnName,
                    Key.Il => Number.OwnLevel,
                    Key.Ie => Number.OwnTerm,
                    Key.Pre => Number.Parent,
                    Key.Local => Number.LocalName,
                    Key.Name => parent switch { Key.Binder => Number.LocalName, Key.Const => Number.Constant, _ => Number.Declared },
                    Key.Constant => Number.Constant,
                    Key.Level => Number.Level,
                    Key.Term => Number.Term,
                    _ => Number.Unknown,
                };
                visitor.Text(line[written..from]);
                visitor.Number(kind, line[from..at]);
                written = at;
            }
            else
            {
                at++;
            }
        }
        visitor.Text(line[written..]);
    }
}

/// <summary>Bytes that are written one piece after the other.</summary>
internal sealed class Bytes
{
    private byte[] _held = new byte[1 << 12];

    public int Length { get; private set; }

    public ReadOnlySpan<byte> Written => _held.AsSpan(0, Length);

    public void Clear() => Length = 0;

    public void Add(ReadOnlySpan<byte> text)
    {
        if (_held.Length - Length < text.Length) Array.Resize(ref _held, Math.Max(_held.Length * 2, Length + text.Length));
        text.CopyTo(_held.AsSpan(Length));
        Length += text.Length;
    }

    public void Add(long number)
    {
        if (_held.Length - Length < 20) Array.Resize(ref _held, _held.Length * 2);
        number.TryFormat(_held.AsSpan(Length), out int digits, default, CultureInfo.InvariantCulture);
        Length += digits;
    }

    /// <summary>Adds a number that may have more digits than a computer's word.</summary>
    public void AddMoved(ReadOnlySpan<byte> digits, long by)
    {
        if (by == 0) Add(digits);
        else if (digits.Length < 18) Add(ToNumber(digits) + by);
        else Add(System.Text.Encoding.ASCII.GetBytes((BigInteger.Parse(digits, NumberStyles.None, CultureInfo.InvariantCulture) + by).ToString(CultureInfo.InvariantCulture)));
    }

    public static long ToNumber(ReadOnlySpan<byte> digits)
    {
        long value = 0;
        foreach (byte digit in digits) value = checked(value * 10 + (digit - '0'));
        return value;
    }
}

/// <summary>How many names, levels and terms there are up to some place. The names and the levels have one from the start.</summary>
internal readonly record struct Counts(long Names, long Levels, long Terms)
{
    public static Counts Start { get; } = new(1, 1, 0);
}

/// <summary>Writes a line with all that it points at moved, where that comes from a place on.</summary>
internal readonly ref struct Mover(Bytes to, Counts from, Counts by) : IRecordVisitor
{
    private readonly Bytes _to = to;
    private readonly Counts _from = from, _by = by;

    public void Text(ReadOnlySpan<byte> text) => _to.Add(text);

    public void Number(Number kind, ReadOnlySpan<byte> digits)
    {
        (long first, long distance) = kind switch
        {
            LargeFiles.Number.OwnName or LargeFiles.Number.Parent or LargeFiles.Number.LocalName or LargeFiles.Number.Declared or LargeFiles.Number.Constant
                => (_from.Names, _by.Names),
            LargeFiles.Number.OwnLevel or LargeFiles.Number.Level => (_from.Levels, _by.Levels),
            LargeFiles.Number.OwnTerm or LargeFiles.Number.Term => (_from.Terms, _by.Terms),
            LargeFiles.Number.Plain => (0, 0),
            _ => throw new InvalidDataException("A line has a number under a key that is not known."),
        };
        if (digits.Length < 18 && Bytes.ToNumber(digits) < first) distance = 0;
        _to.AddMoved(digits, distance);
    }
}
