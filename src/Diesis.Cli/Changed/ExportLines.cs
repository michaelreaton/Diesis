// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Buffers.Binary;
using System.Text;
using System.Text.Json;
using System.Text.Unicode;

namespace Diesis.Cli.Changed;

/// <summary>
/// Reads lines of an export into tables of numbers. It reads the exact layout in which
/// <c>lean4export</c> writes a line and nothing else.
/// </summary>
/// <remarks>
/// <para>
/// This is no second reader of exports. Whatever the kernel checks is read by
/// <see cref="Diesis.Load.ExportReader"/>. These tables say which declarations of a file are the
/// ones a record holds, and which lines the others rest on. A line in any other layout, valid or
/// not, is not covered (<see cref="NotCoveredException"/>), so a line that is covered is one that
/// the reader takes, and with this meaning.
/// </para>
/// <para>
/// A part of a file is read without what stands before it. Every index must then be the one after
/// the last of its kind; the first of each kind, and the greatest index named before it, are kept
/// for <see cref="ExportTables"/> to compare with the parts before.
/// </para>
/// </remarks>
internal sealed class ExportLines
{
    /// <summary>The indices of one table in the part that is read.</summary>
    internal struct Indices
    {
        public bool Known;
        public uint First, Next;

        /// <summary>One more than the greatest index named before the first line that defines one.</summary>
        public uint NeededBefore;

        public void Define(uint index)
        {
            if (!Known)
            {
                Known = true;
                First = index;
            }
            else if (index != Next)
            {
                throw new NotCoveredException("the indices of the export are not consecutive");
            }
            if (index == uint.MaxValue) throw new NotCoveredException("the export has more lines than the tables have places");
            Next = index + 1;
        }

        public void Use(uint index)
        {
            if (Known)
            {
                if (index >= Next) throw new NotCoveredException("a line of the export uses an index that is not defined before it");
            }
            else if (index >= NeededBefore)
            {
                if (index == uint.MaxValue) throw new NotCoveredException("an index is out of range");
                NeededBefore = index + 1;
            }
        }
    }

    public Indices Names, Levels, Terms;

    // One entry for each line, in the order of the lines.
    public Grown<uint> NamePrefix = new(256);

    /// <summary>Where the component ends in <see cref="Text"/>; the top bit marks a number.</summary>
    public Grown<ulong> NameEnd = new(256);
    public Grown<byte> Text = new(4096);
    public Grown<byte> LevelKind = new(16);
    public Grown<uint> LevelA = new(16), LevelB = new(16);
    public Grown<byte> TermKind = new(4096);
    public Grown<uint> TermA = new(4096), TermB = new(4096);
    public Grown<uint> Further = new(1024);
    public Grown<Place> Declarations = new(64);
    public Grown<uint> Skeleton = new(64);
    public Grown<uint> Numbers = new(256);
    public readonly Skeletons Skeletons = new();

    /// <summary>The bytes read after the last line of a declaration.</summary>
    public long BytesAfterDeclaration { get; private set; }

    public const ulong NumericComponent = 1UL << 63;

    private char[] _skeleton = new char[256];
    private NumberClass[] _classes = new NumberClass[32];

    /// <summary>Reads whole lines that begin at <paramref name="at"/> in the file.</summary>
    public void Read(ReadOnlySpan<byte> lines, long at)
    {
        int p = 0;
        while (p < lines.Length)
        {
            var s = new Line(lines, p);
            bool declaration = ReadLine(ref s);
            p = s.P;
            if (declaration)
            {
                Declarations.Add(new Place(at + p, (uint)NamePrefix.Count, (uint)LevelKind.Count, (uint)TermKind.Count,
                    (uint)Further.Count, (ulong)Text.Count, (ulong)Numbers.Count));
                BytesAfterDeclaration = 0;
            }
            else
            {
                BytesAfterDeclaration += p - s.Start;
            }
        }
    }

    /// <summary>A place in a line that is read from left to right.</summary>
    internal ref struct Line(ReadOnlySpan<byte> text, int start)
    {
        private readonly ReadOnlySpan<byte> _s = text;
        public readonly int Start = start;
        public int P = start;

        public readonly ReadOnlySpan<byte> Rest => _s[P..];

        public bool Take(ReadOnlySpan<byte> expected)
        {
            if (!_s[P..].StartsWith(expected)) return false;
            P += expected.Length;
            return true;
        }

        public void Expect(ReadOnlySpan<byte> expected)
        {
            if (!Take(expected)) throw Unknown();
        }

        /// <summary>A number from 0 to 4,294,967,295 as JSON writes a whole number.</summary>
        public uint Number()
        {
            // Nine digits always fit. A tenth is rare and left to the other method.
            ReadOnlySpan<byte> s = _s;
            int p = P, stop = Math.Min(s.Length, p + 9);
            uint value = 0, digit;
            while (p < stop && (digit = s[p] - (uint)'0') <= 9)
            {
                value = value * 10 + digit;
                p++;
            }
            if (p == stop) return (uint)Number(uint.MaxValue);
            if (p == P || (s[P] == '0' && p - P > 1)) throw Unknown();
            P = p;
            return value;
        }

        public ulong Number(ulong most)
        {
            ulong value = 0;
            int from = P;
            uint digit;
            while (P < _s.Length && (digit = _s[P] - (uint)'0') <= 9)
            {
                if (value > (most - digit) / 10) throw Unknown();
                value = value * 10 + digit;
                P++;
            }
            if (P == from || (_s[from] == '0' && P - from > 1)) throw Unknown();
            return value;
        }

        /// <summary>The bytes of a JSON string after its opening quote, as text.</summary>
        public ReadOnlySpan<byte> String()
        {
            int from = P;
            bool ascii = true;
            while (P < _s.Length)
            {
                byte b = _s[P];
                if (b == '"')
                {
                    ReadOnlySpan<byte> text = _s[from..P++];
                    if (!ascii && !Utf8.IsValid(text)) throw Unknown();
                    return text;
                }
                if (b == '\\') return Escaped(from);
                if (b < 0x20) throw Unknown();
                if (b >= 0x80) ascii = false;
                P++;
            }
            throw Unknown();
        }

        private ReadOnlySpan<byte> Escaped(int from)
        {
            while (P < _s.Length && _s[P] != '"' && _s[P] != '\n') P += _s[P] == '\\' ? 2 : 1;
            if (P >= _s.Length || _s[P] != '"') throw Unknown();
            P++;
            try
            {
                var reader = new Utf8JsonReader(_s[(from - 1)..P]);
                if (!reader.Read() || reader.TokenType != JsonTokenType.String) throw Unknown();
                // Strictly, so that half of a pair of surrogates is refused and not replaced.
                return Strict.GetBytes(reader.GetString()!);
            }
            catch (Exception ex) when (ex is JsonException or InvalidOperationException or ArgumentException)
            {
                throw Unknown();
            }
        }

        private static readonly UTF8Encoding Strict = new(encoderShouldEmitUTF8Identifier: false, throwOnInvalidBytes: true);

        public readonly NotCoveredException Unknown()
        {
            ReadOnlySpan<byte> line = _s[Start..];
            int end = line.IndexOf((byte)'\n');
            if (end >= 0) line = line[..end];
            return new NotCoveredException("a line of the export is not in the layout the exporter writes: "
                + Encoding.UTF8.GetString(line[..Math.Min(line.Length, 120)]));
        }
    }

    // True when the line was one of a declaration.
    private bool ReadLine(ref Line s)
    {
        if (s.Take("{\"app\":{\"arg\":"u8))
        {
            uint arg = Term(ref s);
            s.Expect(",\"fn\":"u8);
            uint fn = Term(ref s);
            EndTerm(ref s, Changed.TermKind.App, fn, arg);
        }
        else if (s.Take("{\"ie\":"u8))
        {
            ReadIndexed(ref s);
        }
        else if (s.Take("{\"forallE\":{"u8))
        {
            byte info = Binder(ref s, out uint type, out uint body);
            EndTerm(ref s, Changed.TermKind.Forall, type, body, info);
        }
        else if (s.Take("{\"const\":{\"name\":"u8))
        {
            uint name = Name(ref s);
            s.Expect(",\"us\":["u8);
            uint at = StartFurther();
            Further.Add(0);
            uint count = 0;
            if (!s.Take("]"u8))
            {
                do
                {
                    Further.Add(Level(ref s));
                    count++;
                }
                while (s.Take(","u8));
                s.Expect("]"u8);
            }
            Further.Items[at] = count;
            EndTerm(ref s, Changed.TermKind.Const, name, at);
        }
        else if (s.Take("{\"in\":"u8))
        {
            ReadName(ref s);
        }
        else if (s.Take("{\"il\":"u8))
        {
            ReadLevel(ref s);
        }
        else if (s.Take("{\"bvar\":"u8))
        {
            uint index = s.Number();
            s.Expect(",\"ie\":"u8);
            Terms.Define(s.Number());
            s.Expect("}\n"u8);
            Put(Changed.TermKind.BVar, index, 0);
        }
        else
        {
            ReadDeclaration(ref s);
            return true;
        }
        return false;
    }

    private void ReadIndexed(ref Line s)
    {
        uint index = s.Number();
        if (s.Take(",\"lam\":{"u8))
        {
            byte info = Binder(ref s, out uint type, out uint body);
            s.Expect("}\n"u8);
            Put(Changed.TermKind.Lam, type, body, info);
        }
        else if (s.Take(",\"letE\":{\"body\":"u8))
        {
            uint body = Term(ref s);
            s.Expect(",\"name\":"u8);
            Name(ref s);
            // The kernel does not read this mark.
            if (!s.Take(",\"nondep\":false,\"type\":"u8)) s.Expect(",\"nondep\":true,\"type\":"u8);
            uint type = Term(ref s);
            s.Expect(",\"value\":"u8);
            uint value = Term(ref s);
            s.Expect("}}\n"u8);
            uint at = StartFurther();
            Further.Add(value);
            Further.Add(body);
            Put(Changed.TermKind.Let, type, at);
        }
        else if (s.Take(",\"proj\":{\"idx\":"u8))
        {
            uint field = s.Number();
            s.Expect(",\"struct\":"u8);
            uint structure = Term(ref s);
            s.Expect(",\"typeName\":"u8);
            uint name = Name(ref s);
            s.Expect("}}\n"u8);
            uint at = StartFurther();
            Further.Add(field);
            Further.Add(structure);
            Put(Changed.TermKind.Proj, name, at);
        }
        else if (s.Take(",\"sort\":"u8))
        {
            uint level = Level(ref s);
            s.Expect("}\n"u8);
            Put(Changed.TermKind.Sort, level, 0);
        }
        else if (s.Take(",\"natVal\":\""u8))
        {
            ReadOnlySpan<byte> digits = s.String();
            if (digits.Length == 0 || digits.ContainsAnyExceptInRange((byte)'0', (byte)'9') || (digits[0] == '0' && digits.Length > 1))
                throw s.Unknown();
            s.Expect("}\n"u8);
            Put(Changed.TermKind.NatLit, 0, PutBytes(digits));
        }
        else if (s.Take(",\"strVal\":\""u8))
        {
            ReadOnlySpan<byte> text = s.String();
            s.Expect("}\n"u8);
            Put(Changed.TermKind.StrLit, 0, PutBytes(text));
        }
        else
        {
            throw s.Unknown();
        }
        Terms.Define(index);
    }

    private static readonly byte[][] Brackets =
        ["\"default\""u8.ToArray(), "\"implicit\""u8.ToArray(), "\"strictImplicit\""u8.ToArray(), "\"instImplicit\""u8.ToArray()];

    private byte Binder(ref Line s, out uint type, out uint body)
    {
        s.Expect("\"binderInfo\":"u8);
        byte info = 0;
        while (!s.Take(Brackets[info]))
            if (++info == Brackets.Length) throw s.Unknown();
        s.Expect(",\"body\":"u8);
        body = Term(ref s);
        s.Expect(",\"name\":"u8);
        Name(ref s);
        s.Expect(",\"type\":"u8);
        type = Term(ref s);
        s.Expect("}"u8);
        return info;
    }

    private void EndTerm(ref Line s, TermKind kind, uint a, uint b, byte info = 0)
    {
        // The inner bracket of a binder is closed where it is read.
        s.Expect(kind == Changed.TermKind.Forall ? ",\"ie\":"u8 : "},\"ie\":"u8);
        Terms.Define(s.Number());
        s.Expect("}\n"u8);
        Put(kind, a, b, info);
    }

    private void Put(TermKind kind, uint a, uint b, byte info = 0)
    {
        TermKind.Add((byte)((byte)kind | (info << TermKinds.InfoShift)));
        TermA.Add(a);
        TermB.Add(b);
    }

    private uint StartFurther() => (uint)Further.Count;

    private uint PutBytes(ReadOnlySpan<byte> bytes)
    {
        uint at = StartFurther();
        Further.Add((uint)bytes.Length);
        for (int i = 0; i < bytes.Length; i += 4)
        {
            uint word = 0;
            for (int j = 0; j < 4 && i + j < bytes.Length; j++) word |= (uint)bytes[i + j] << (8 * j);
            Further.Add(word);
        }
        return at;
    }

    private uint Term(ref Line s) => Use(ref s, ref Terms);

    private uint Name(ref Line s) => Use(ref s, ref Names);

    private uint Level(ref Line s) => Use(ref s, ref Levels);

    private static uint Use(ref Line s, ref Indices table)
    {
        uint index = s.Number();
        table.Use(index);
        return index;
    }

    private void ReadName(ref Line s)
    {
        uint index = s.Number();
        ulong mark = 0;
        uint prefix;
        if (s.Take(",\"str\":{\"pre\":"u8))
        {
            prefix = Name(ref s);
            s.Expect(",\"str\":\""u8);
            Text.Add(s.String());
        }
        else
        {
            s.Expect(",\"num\":{\"i\":"u8);
            ulong number = s.Number(long.MaxValue);
            s.Expect(",\"pre\":"u8);
            prefix = Name(ref s);
            Span<byte> bytes = stackalloc byte[8];
            BinaryPrimitives.WriteUInt64LittleEndian(bytes, number);
            Text.Add(bytes);
            mark = NumericComponent;
        }
        s.Expect("}}\n"u8);
        Names.Define(index);
        NamePrefix.Add(prefix);
        NameEnd.Add((ulong)(uint)Text.Count | mark);
    }

    private void ReadLevel(ref Line s)
    {
        uint index = s.Number();
        Diesis.LevelKind kind;
        uint a, b = 0;
        if (s.Take(",\"succ\":"u8))
        {
            kind = Diesis.LevelKind.Succ;
            a = Level(ref s);
        }
        else if (s.Take(",\"param\":"u8))
        {
            kind = Diesis.LevelKind.Param;
            a = Name(ref s);
        }
        else
        {
            kind = Diesis.LevelKind.Max;
            if (!s.Take(",\"max\":["u8))
            {
                s.Expect(",\"imax\":["u8);
                kind = Diesis.LevelKind.IMax;
            }
            a = Level(ref s);
            s.Expect(","u8);
            b = Level(ref s);
            s.Expect("]"u8);
        }
        s.Expect("}\n"u8);
        Levels.Define(index);
        LevelKind.Add((byte)kind);
        LevelA.Add(a);
        LevelB.Add(b);
    }

    // ---- declarations --------------------------------------------------------------------------

    // The line with every number taken out, and the numbers. Two lines with the same rest and the
    // same numbers are the same line, so nothing here has to know what a declaration needs: a line
    // equal to one that the reader took is one that it takes.
    private void ReadDeclaration(ref Line s)
    {
        if (!(s.Rest.StartsWith("{\"thm\":{"u8) || s.Rest.StartsWith("{\"def\":{"u8) || s.Rest.StartsWith("{\"opaque\":{"u8)
              || s.Rest.StartsWith("{\"axiom\":{"u8) || s.Rest.StartsWith("{\"quot\":{"u8) || s.Rest.StartsWith("{\"inductive\":{"u8)))
            throw s.Unknown();

        int length = 0, numbers = 0;
        ReadOnlySpan<byte> key = default;
        while (true)
        {
            ReadOnlySpan<byte> rest = s.Rest;
            if (rest.IsEmpty) throw s.Unknown();
            byte b = rest[0];
            if (b == '\n')
            {
                s.P++;
                break;
            }
            if (b - (uint)'0' <= 9)
            {
                NumberClass kind = ClassAfter(key) ?? throw s.Unknown();
                uint number = kind switch
                {
                    NumberClass.Term => Term(ref s),
                    NumberClass.Name or NumberClass.Introduced => Name(ref s),
                    _ => s.Number(),
                };
                Numbers.Add(number);
                if (numbers == _classes.Length) Array.Resize(ref _classes, 2 * numbers);
                _classes[numbers++] = kind;
                Append('#', ref length);
                continue;
            }
            if (b == '"')
            {
                int end = rest[1..].IndexOf((byte)'"');
                if (end < 0) throw s.Unknown();
                ReadOnlySpan<byte> text = rest.Slice(1, end);
                foreach (byte c in text)
                    if (c is not ((>= (byte)'a' and <= (byte)'z') or (>= (byte)'A' and <= (byte)'Z'))) throw s.Unknown();
                if (rest.Length > end + 2 && rest[end + 2] == ':') key = text;
                foreach (byte c in rest[..(end + 2)]) Append((char)c, ref length);
                s.P += end + 2;
                continue;
            }
            if (b is not ((byte)'{' or (byte)'}' or (byte)'[' or (byte)']' or (byte)',' or (byte)':' or (>= (byte)'a' and <= (byte)'z')))
                throw s.Unknown();
            Append((char)b, ref length);
            s.P++;
        }
        Skeleton.Add((uint)Skeletons.Of(_skeleton.AsSpan(0, length), _classes.AsSpan(0, numbers)));
    }

    private void Append(char c, ref int length)
    {
        if (length == _skeleton.Length) Array.Resize(ref _skeleton, 2 * length);
        _skeleton[length++] = c;
    }

    private static NumberClass? ClassAfter(ReadOnlySpan<byte> key)
    {
        if (key.SequenceEqual("name"u8)) return NumberClass.Introduced;
        if (key.SequenceEqual("type"u8) || key.SequenceEqual("value"u8) || key.SequenceEqual("rhs"u8)) return NumberClass.Term;
        if (key.SequenceEqual("all"u8) || key.SequenceEqual("ctors"u8) || key.SequenceEqual("ctor"u8)
            || key.SequenceEqual("induct"u8) || key.SequenceEqual("levelParams"u8))
            return NumberClass.Name;
        if (key.SequenceEqual("regular"u8) || key.SequenceEqual("cidx"u8) || key.SequenceEqual("nfields"u8)
            || key.SequenceEqual("numFields"u8) || key.SequenceEqual("numParams"u8) || key.SequenceEqual("numIndices"u8)
            || key.SequenceEqual("numMinors"u8) || key.SequenceEqual("numMotives"u8) || key.SequenceEqual("numNested"u8))
            return NumberClass.Plain;
        return null;
    }
}
