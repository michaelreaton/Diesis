// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Text;
using Diesis.Load;
using Xunit;
using static Diesis.Tests.TermArrays;

namespace Diesis.Tests;

/// <summary>
/// Constants and lets that are read in place give what the general reader gives: the same terms,
/// supports, names of lets and first constants, or the same error at the same line.
/// </summary>
/// <remarks>
/// Each fails under one way of the reading in place differing: a level list taken from another
/// text of the same slot, or from an entry nobody made; a constant accepted with a byte changed;
/// a number of any width read wrongly; an index carried wrongly after a constant; a mask that is
/// left from what was in the storage before.
/// </remarks>
public sealed class Round36Slot275ReaderTests
{
    private const int Names = 1200, Levels = 1100;

    private static (ExportFile? File, long Lines, string? Error) Run(byte[] bytes, bool plain, int chunk)
    {
        var reader = new ExportReader(new ExportReaderOptions
        {
            ReadPlainRecords = plain, DecodeAhead = false, InternLoadedNodes = false, ReadChunkBytes = chunk,
        });
        try { return (reader.Read(new MemoryStream(bytes)), reader.Lines, null); }
        catch (ExportFormatException e) { return (null, reader.Lines, $"{e.Code} at {e.Line}: {e.Message}"); }
    }

    // Whether the lines are read. Either way both readings say the same.
    private static ExportFile? Same(IEnumerable<string> lines, int chunk = 1 << 20)
    {
        byte[] bytes = Encoding.Latin1.GetBytes(string.Join('\n', lines) + "\n");
        var general = Run(bytes, false, chunk);
        var direct = Run(bytes, true, chunk);
        Assert.Equal(general.Error, direct.Error);
        Assert.Equal(general.Lines, direct.Lines);
        if (general.File is not { } one) return null;
        ExprArena a = one.Exprs, b = direct.File!.Exprs;
        Assert.Equal(a.Count, b.Count);
        for (uint i = 0; i < (uint)a.Count; i++)
        {
            var id = Nth(i);
            Node x = a[id], y = b[id];
            if (!x.Equals(y)) Assert.Fail($"{i}: {x.Tag} {x.A} {x.B} {x.C} {x.Flags} and {y.Tag} {y.A} {y.B} {y.C} {y.Flags}");
            Assert.Equal(a.SupportMask(id), b.SupportMask(id));
            if (x.Tag == ExprKind.LetE) Assert.Equal(a.BinderName(id), b.BinderName(id));
            if (x.Tag == ExprKind.Const)
                Assert.Equal(a.ConstLevels(id).ToArray(), b.ConstLevels(id).ToArray());
        }
        for (int name = 0; name < one.Names.Count; name++)
            Assert.Equal(a.MentionFloor(new NameId(name)), b.MentionFloor(new NameId(name)));
        return direct.File;
    }

    private static List<string> Start()
    {
        var lines = new List<string> { ReaderTests.Header };
        for (int i = 1; i <= Names; i++) lines.Add($"{{\"in\":{i},\"str\":{{\"pre\":0,\"str\":\"n{i}\"}}}}");
        for (int i = 1; i <= Levels; i++) lines.Add(i % 3 == 0 ? $"{{\"il\":{i},\"param\":{i}}}" : $"{{\"il\":{i},\"succ\":{i - 1}}}");
        lines.Add("{\"ie\":0,\"sort\":1}");
        for (int i = 0; i < 40; i++) lines.Add($"{{\"bvar\":{i},\"ie\":{i + 1}}}");
        return lines;
    }

    private static string Const(int id, string name, string levels) => $"{{\"const\":{{\"name\":{name},\"us\":[{levels}]}},\"ie\":{id}}}";
    private static string App(int id, int fn, int arg) => $"{{\"app\":{{\"arg\":{arg},\"fn\":{fn}}},\"ie\":{id}}}";
    private static string Lam(int id, int body, int type) => $"{{\"ie\":{id},\"lam\":{{\"binderInfo\":\"default\",\"body\":{body},\"name\":3,\"type\":{type}}}}}";
    private static string Let(int id, int body, int name, int type, int value, string dep = "false")
        => $"{{\"ie\":{id},\"letE\":{{\"body\":{body},\"name\":{name},\"nondep\":{dep},\"type\":{type},\"value\":{value}}}}}";

    // Enough that the line before is not among the last bytes, which are read in another way.
    private static void Finish(List<string> lines, int id)
    {
        for (int i = 0; i < 8; i++, id++) lines.Add(App(id, id - 1, 1));
    }

    [Theory]
    [InlineData(1, 1 << 20)]
    [InlineData(2, 1 << 20)]
    [InlineData(3, 4096)]
    [InlineData(4, 700)]
    public void Constants_among_other_terms_are_read_alike(int seed, int chunk)
    {
        var random = new Random(seed);
        List<string> lines = Start();
        // Of every length up to and past what is kept, more lists than one slot each.
        string[] lists = [.. Enumerable.Range(0, 400).Select(_ => string.Join(',', Enumerable.Range(0, random.Next(7)).Select(_ => random.Next(Levels + 1))))];
        int id = 41;
        for (; id < 12_000; id++)
        {
            int near = id - 1 - random.Next(Math.Min(id - 1, 30)), leaf = random.Next(41);
            lines.Add(random.Next(8) switch
            {
                < 4 => Const(id, random.Next(Names + 1).ToString(), lists[random.Next(random.Next(2) == 0 ? 12 : lists.Length)]),
                4 => Lam(id, near, leaf),
                5 => Let(id, near, random.Next(3) == 0 ? 0 : random.Next(Names), leaf, near, random.Next(4) == 0 ? "true" : "false"),
                _ => App(id, near, leaf),
            });
        }
        Finish(lines, id);
        Assert.NotNull(Same(lines, chunk));
    }

    [Fact]
    public void Level_lists_of_one_slot_are_told_apart()
    {
        if (!ProcessorParts.ReaderByBlocks) return;
        // What the slot is worked out from, by the same hash.
        static uint Slot(string text)
        {
            Span<byte> key = stackalloc byte[16];
            key.Clear();
            Encoding.ASCII.GetBytes(text + "]", key);
            return (uint)System.Runtime.Intrinsics.X86.Sse42.X64.Crc32(
                System.Runtime.Intrinsics.X86.Sse42.X64.Crc32(0, BitConverter.ToUInt64(key)), BitConverter.ToUInt64(key[8..])) & 2047;
        }
        var random = new Random(275);
        var texts = Enumerable.Range(0, 60_000).Select(_ => string.Join(',', Enumerable.Range(0, 1 + random.Next(3)).Select(_ => random.Next(Levels + 1)))).Distinct();
        List<string>[] shared = [.. texts.GroupBy(Slot).Select(g => g.ToList()).Where(g => g.Count >= 4).Take(200)];
        Assert.True(shared.Length >= 100);
        List<string> lines = Start();
        int id = 41;
        foreach (List<string> group in shared)
            foreach (string text in group.Take(4).Concat(group.Take(4)).Concat(group.Take(2).SelectMany(t => new[] { t, t })))
                lines.Add(Const(id++, "5", text));
        Finish(lines, id);
        ExportFile file = Same(lines)!;
        Assert.NotNull(file);
    }

    // Whether a line is read is what the general reader does with it: it asks for no `nondep`.
    public static TheoryData<string, bool> Changed => new()
    {
        { "{\"const\":{\"name\":7,\"us\":[1,2]},\"ie\":@}", true },
        { "{\"const\":{\"name\":1200,\"us\":[]},\"ie\":@}", true },
        { "{\"const\":{\"name\":1201,\"us\":[1,2]},\"ie\":@}", false },
        { "{\"const\":{\"name\":07,\"us\":[1,2]},\"ie\":@}", false },
        { "{\"const\":{\"name\":,\"us\":[1,2]},\"ie\":@}", false },
        { "{\"const\":{\"name\":-7,\"us\":[1,2]},\"ie\":@}", false },
        { "{\"const\":{\"name\":7a,\"us\":[1,2]},\"ie\":@}", false },
        { "{\"const\":{\"name\":p,\"us\":[1,2]},\"ie\":@}", false },
        { "{\"const\":{\"name\":4294967303,\"us\":[1,2]},\"ie\":@}", false },
        { "{\"const\":{\"name\":99999999,\"us\":[1,2]},\"ie\":@}", false },
        { "{\"const\":{\"name\":7.0,\"us\":[1,2]},\"ie\":@}", false },
        { "{\"const\":{\"name\":7,\"us\":[1,2},\"ie\":@}", false },
        { "{\"const\":{\"name\":7,\"us\":[1,,2]},\"ie\":@}", false },
        { "{\"const\":{\"name\":7,\"us\":[1,02]},\"ie\":@}", false },
        { "{\"const\":{\"name\":7,\"us\":[1101]},\"ie\":@}", false },
        { "{\"const\":{\"name\":7,\"us\":[\0]},\"ie\":@}", false },
        { "{\"const\":{\"name\":7,\"us\":[\0\0\0]},\"ie\":@}", false },
        { "{\"const\":{\"name\":7,\"us\":[1,2]\0},\"ie\":@}", false },
        { "{\"const\":{\"name\":7,\"us\":[1,2]]},\"ie\":@}", false },
        { "{\"const\":{\"name\":7,\"us\":[1,2]},\"ie\":@,\"x\":1}", false },
        { "{\"const\":{\"name\":7,\"us\":[1,2]},\"iE\":@}", false },
        { "{\"const\":{\"name\":7,\"uS\":[1,2]},\"ie\":@}", false },
        { "{\"const\":{\"namE\":7,\"us\":[1,2]},\"ie\":@}", false },
        { "{\"conSt\":{\"name\":7,\"us\":[1,2]},\"ie\":@}", false },
        { "{\"const\":{\"name\":7,\"us\":[1,2]},\"ie\":1@}", false },
        { "{\"const\":{\"name\":7,\"us\":[1, 2]},\"ie\":@}", true },
        { "{\"const\": {\"name\":7,\"us\":[1,2]},\"ie\":@}", true },
        { "{\"const\":{\"us\":[1,2],\"name\":7},\"ie\":@}", true },
        { "{\"ie\":@,\"letE\":{\"body\":3,\"name\":7,\"nondep\":false,\"type\":4,\"value\":5}}", true },
        { "{\"ie\":@,\"letE\":{\"body\":3,\"name\":7,\"nondep\":true,\"type\":4,\"value\":5}}", true },
        { "{\"ie\":@,\"letE\":{\"body\":03,\"name\":7,\"nondep\":false,\"type\":4,\"value\":5}}", false },
        { "{\"ie\":@,\"letE\":{\"body\":@,\"name\":7,\"nondep\":false,\"type\":4,\"value\":5}}", false },
        { "{\"ie\":@,\"letE\":{\"body\":3,\"name\":7,\"nondep\":false,\"type\":@,\"value\":5}}", false },
        { "{\"ie\":@,\"letE\":{\"body\":3,\"name\":7,\"nondep\":false,\"type\":4,\"value\":@}}", false },
        { "{\"ie\":@,\"letE\":{\"body\":3,\"name\":1201,\"nondep\":false,\"type\":4,\"value\":5}}", false },
        { "{\"ie\":@,\"letE\":{\"body\":3,\"name\":7,\"nondep\":falsE,\"type\":4,\"value\":5}}", false },
        { "{\"ie\":@,\"letE\":{\"body\":3,\"name\":7,\"nondep\":false,\"type\":4,\"value\":123456789}}", false },
        { "{\"ie\":@,\"letE\":{\"body\":3,\"name\":7,\"nondep\":false,\"type\":,\"value\":5}}", false },
        { "{\"ie\":@,\"letE\":{\"body\":3,\"name\":7,\"nondep\":false,\"type\":4,\"value\":5}", false },
        { "{\"ie\":@,\"letE\":{\"body\":3,\"name\":7,\"type\":4,\"value\":5}}", true },
    };

    [Theory]
    [MemberData(nameof(Changed))]
    public void A_changed_line_is_refused_alike(string line, bool read)
    {
        // Before it the same list with and without the text being known, at each place in ten.
        foreach (bool known in new[] { true, false })
        {
            for (int at = 41; at < 53; at++)
            {
                List<string> lines = Start();
                int id = 41;
                for (; id < at; id++) lines.Add(known ? Const(id, "7", id % 2 == 0 ? "1,2" : "") : App(id, 1, id - 1));
                lines.Add(line.Replace("@", id.ToString()));
                Finish(lines, id + 1);
                Assert.Equal(read, Same(lines) is not null);
            }
        }
    }

    // Any byte of a constant or let changed to any other.
    [Fact]
    public void Every_byte_of_a_line_counts()
    {
        List<string> start = Start();
        for (int i = 41; i < 47; i++) start.Add(Const(i, "7", "1,2"));
        string[] lines = [Const(47, "123", "1,2"), Let(47, 12, 7, 41, 3)];
        byte[] others = Encoding.Latin1.GetBytes("\0 09:;,]}\"pqa\x7f\x80\xb0\xff");
        foreach (string line in lines)
            for (int at = 0; at < line.Length; at++)
                foreach (byte other in others.Append((byte)(line[at] ^ 1)).Append((byte)(line[at] ^ 0x10)).Append((byte)(line[at] ^ 0x80)))
                {
                    List<string> all = [.. start, line[..at] + (char)other + line[(at + 1)..]];
                    Finish(all, 48);
                    Same(all);
                }
    }

    // ---- names -----------------------------------------------------------

    private static string Str(int index, int prefix, string text) => $"{{\"in\":{index},\"str\":{{\"pre\":{prefix},\"str\":\"{text}\"}}}}";
    private static string Num(int index, int prefix, string number) => $"{{\"in\":{index},\"num\":{{\"i\":{number},\"pre\":{prefix}}}}}";

    // Whether the lines are read, and every name, its place and its identity are the same.
    private static NameTable? SameNames(List<string> lines, int chunk = 1 << 20)
    {
        byte[] bytes = Encoding.Latin1.GetBytes(string.Join('\n', lines) + "\n");
        var general = Run(bytes, false, chunk);
        var direct = Run(bytes, true, chunk);
        Assert.Equal(general.Error, direct.Error);
        Assert.Equal(general.Lines, direct.Lines);
        if (general.File is not { } one) return null;
        NameTable a = one.Names, b = direct.File!.Names;
        Assert.Equal(a.Count, b.Count);
        for (int i = 0; i < a.Count; i++)
            if (a.Format(new NameId(i)) != b.Format(new NameId(i))) Assert.Fail($"{i}: {a.Format(new NameId(i))} and {b.Format(new NameId(i))}");
        // A constant for each index says which name it stands for.
        for (uint i = 0; i < (uint)one.Exprs.Count; i++) Assert.Equal(one.Exprs[Nth(i)], direct.File.Exprs[Nth(i)]);
        // The table goes on as if every name had been entered by its own method.
        for (int i = 1; i < b.Count; i += 7) Assert.Equal(new NameId(i), Again(b, i));
        return b;
    }

    // Enters a name once more by its component.
    private static NameId Again(NameTable names, int i)
    {
        Assert.True(names.TryDecompose(new NameId(i), out NameId prefix, out string? text, out long number));
        return text is null ? names.Num(prefix, number) : names.Str(prefix, text);
    }

    // Constants that name each index, and lines enough after them.
    private static void Name(List<string> lines, int names)
    {
        lines.Add("{\"ie\":0,\"sort\":0}");
        int id = 1;
        for (int i = 0; i <= names; i++) lines.Add(Const(id++, i.ToString(), ""));
        Finish(lines, id);
    }

    [Theory]
    [InlineData(1, 12_000, 1 << 20)]
    [InlineData(2, 12_000, 700)]
    [InlineData(3, 40_000, 1 << 20)]
    public void Names_are_entered_alike(int seed, int names, int chunk)
    {
        var random = new Random(seed);
        var lines = new List<string> { ReaderTests.Header };
        for (int i = 1; i <= names; i++)
        {
            int prefix = random.Next(3) == 0 ? random.Next(i) : i - 1;
            if (random.Next(400) == 0) lines.Add($"{{\"il\":{1 + lines.Count(l => l.StartsWith("{\"il\""))},\"succ\":0}}");
            if (random.Next(5) < 2)
            {
                // From one digit to eighteen, and the same again under the same prefix.
                long number = (long)(random.NextDouble() * Math.Pow(10, random.Next(1, 19)));
                lines.Add(Num(i, prefix, number.ToString()));
            }
            else
            {
                lines.Add(Str(i, prefix, new string((char)('a' + random.Next(26)), random.Next(1, random.Next(10) == 0 ? 70 : 12))));
            }
        }
        Name(lines, names);
        Assert.NotNull(SameNames(lines, chunk));
    }

    // A name twice, and one whose hash another has, stand for what they should.
    [Fact]
    public void A_name_given_twice_is_one_name()
    {
        var lines = new List<string> { ReaderTests.Header };
        int i = 1;
        for (; i <= 60; i++) lines.Add(i % 2 == 0 ? Num(i, 0, (i % 12 * 100_000_000L + 7).ToString()) : Str(i, 0, "n" + i % 10));
        Name(lines, i - 1);
        NameTable names = SameNames(lines)!;
        Assert.Equal(1 + 6 + 5, names.Count);
    }

    // Two texts under one prefix that the hash of the table does not tell apart.
    [Fact]
    public void Names_with_one_hash_stay_apart()
    {
        var seen = new Dictionary<uint, long>();
        var pairs = new List<(long, long)>();
        var random = new Random(275);
        for (int k = 0; k < 2_000_000 && pairs.Count < 8; k++)
        {
            // Of nine or ten digits, which are read in place.
            long number = random.NextInt64(100_000_000, 10_000_000_000);
            // The anonymous prefix leaves no seed.
            uint hash = System.Numerics.BitOperations.Crc32C(0u, (ulong)number);
            if (!seen.TryAdd(hash, number) && seen[hash] != number) pairs.Add((seen[hash], number));
        }
        Assert.NotEmpty(pairs);
        var lines = new List<string> { ReaderTests.Header };
        int i = 1;
        foreach (var (one, two) in pairs)
        {
            lines.Add(Num(i++, 0, one.ToString()));
            lines.Add(Num(i++, 0, two.ToString()));
        }
        Name(lines, i - 1);
        Assert.Equal(i, SameNames(lines)!.Count);
    }

    [Fact]
    public void Every_byte_of_a_name_counts()
    {
        string[] changed = [Str(12, 3, "abcdefgh"), Num(12, 11, "7"), Num(12, 3, "123456789"), Num(12, 11, "1234567890")];
        byte[] others = Encoding.Latin1.GetBytes("\0 09:;,]}\"\\pqa\x7f\x80\xb0\xff");
        foreach (string line in changed)
            for (int at = 0; at < line.Length; at++)
                foreach (byte other in others.Append((byte)(line[at] ^ 1)).Append((byte)(line[at] ^ 0x10)).Append((byte)(line[at] ^ 0x80)))
                {
                    var lines = new List<string> { ReaderTests.Header };
                    for (int i = 1; i < 12; i++) lines.Add(Str(i, i - 1, "n" + i));
                    lines.Add(line[..at] + (char)other + line[(at + 1)..]);
                    for (int i = 13; i < 24; i++) lines.Add(Str(i, i - 1, "n" + i));
                    Name(lines, 23);
                    SameNames(lines);
                }
    }

    [Theory]
    [InlineData("0", true)]
    [InlineData("00", false)]
    [InlineData("0123456789", false)]
    [InlineData("012345678", false)]
    [InlineData("99999999", true)]
    [InlineData("100000000", true)]
    [InlineData("999999999", true)]
    [InlineData("1000000000", true)]
    [InlineData("9999999999", true)]
    [InlineData("10000000000", true)]
    [InlineData("12a4567890", false)]
    [InlineData("-123456789", false)]
    [InlineData("", false)]
    public void Numbers_of_a_name_are_read_alike(string number, bool read)
    {
        for (int at = 1; at < 14; at++)
        {
            var lines = new List<string> { ReaderTests.Header };
            for (int i = 1; i < at; i++) lines.Add(Str(i, i - 1, "n" + i));
            lines.Add(Num(at, at - 1, number));
            for (int i = at + 1; i < at + 12; i++) lines.Add(Str(i, i - 1, "m" + i));
            Name(lines, at + 11);
            Assert.Equal(read, SameNames(lines) is not null);
        }
    }

    // Own indices that carry over one, two, three and four digits among terms of every kind.
    [Fact]
    public void Indices_carry_alike()
    {
        List<string> lines = Start();
        int id = 41;
        for (; id < 21_050; id++)
            lines.Add((id % 7) switch { 0 => Const(id, "9", "4"), 1 => Lam(id, id - 1, 3), 2 => Let(id, id - 1, 3, 4, id - 2), _ => App(id, id - 1, 5) });
        Finish(lines, id);
        Assert.NotNull(Same(lines));
        foreach (int wrong in new[] { 100, 1_000, 2_000, 9_999, 10_000, 11_000, 20_000 })
        {
            List<string> other = [.. lines];
            int at = other.Count - (id + 8) + wrong;
            Assert.Contains($"\"ie\":{wrong}", other[at]);
            other[at] = other[at].Replace($"\"ie\":{wrong}", $"\"ie\":{wrong + 1}");
            Assert.Null(Same(other));
        }
    }
}
