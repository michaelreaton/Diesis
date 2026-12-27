// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

#if DIESIS_V5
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
/// Round 38: terms found by the names of their parts beside a plain account of the
/// same names, the place of the latest constant that is named, from what the arena noted, and
/// lets and strings that are read in place beside the general reader.
/// </summary>
public sealed class Round38Slot291Tests
{
    private const ulong Far = PlainNodes.Far;

    private static ulong[] Supports(ReadOnlySpan<Node> terms)
    {
        var of = new ulong[terms.Length];
        for (int id = 0; id < terms.Length; id++)
        {
            Node n = terms[id];
            uint body = n.Tag switch { ExprKind.Lam or ExprKind.ForallE => n.B, ExprKind.LetE => n.C, _ => 0 };
            ulong under = terms[(int)body].LooseBVars <= 1 ? 0 : ((of[body] & ~Far) >> 1) | (of[body] & Far);
            of[id] = n.Tag switch
            {
                ExprKind.BVar => n.A < 63 ? 1UL << (int)n.A : Far,
                ExprKind.App => of[n.A] | of[n.B],
                ExprKind.Lam or ExprKind.ForallE => of[n.A] | under,
                ExprKind.LetE => of[n.A] | of[n.B] | under,
                ExprKind.Proj => of[n.C],
                _ => 0,
            };
        }
        return of;
    }

    // Each part by its name and the ranks of its variables among those of the whole, in a
    // dictionary: no hash of ours, no slots and no limit.
    // With names for the far terms, a binder that hides such a body has its own name. So has a closed term.
    private static uint[] Plain(ReadOnlySpan<Node> terms)
    {
        ulong[] supports = Supports(terms);
        var numbers = new uint[terms.Length];
        var first = new Dictionary<(ExprKind, BinderInfo, uint, uint, string, string), int>();
        for (int id = 0; id < terms.Length; id++)
        {
            Node n = terms[id];
            ulong own = supports[id];
            string Ranks(uint part, bool body)
            {
                var text = new StringBuilder().Append(numbers[part] & ShapeNumbers.Name).Append(':');
                int rank = 0;
                if (body && (supports[part] & 1) != 0) text.Append("own,");
                for (int v = 0; v < 63; v++)
                {
                    if ((own >> v & 1) == 0) continue;
                    int inside = body ? v + 1 : v;
                    if (inside < 63 && (supports[part] >> inside & 1) != 0) text.Append(rank).Append(',');
                    rank++;
                }
                return text.ToString();
            }
            uint name = (uint)id;
            if (n.Tag == ExprKind.BVar && n.A < 63) name = ShapeNumbers.BareVar;
            else if (n.Tag is ExprKind.Lam or ExprKind.ForallE && supports[n.B] >= Far) { }
            else if ((own & Far) == 0 && own != 0 && n.Tag is ExprKind.App or ExprKind.Lam or ExprKind.ForallE or ExprKind.Proj)
            {
                var key = n.Tag switch
                {
                    ExprKind.App => (n.Tag, BinderInfo.Default, 0u, 0u, Ranks(n.A, false), Ranks(n.B, false)),
                    ExprKind.Proj => (n.Tag, n.Binder, n.A, n.B, Ranks(n.C, false), ""),
                    _ => (n.Tag, n.Binder, 0u, 0u, Ranks(n.A, false), Ranks(n.B, true)),
                };
                if (!first.TryAdd(key, id))
                {
                    name = (uint)first[key];
                    numbers[name] |= ShapeNumbers.Repeated;
                }
            }
            numbers[id] = name;
        }
        return numbers;
    }

    private static uint Add(List<Node> terms, ExprKind kind, uint a, uint b = 0, uint c = 0, BinderInfo binder = BinderInfo.Default)
        => PlainNodes.Add(terms, kind, a, b, c, binder);

    // Many terms share their parts, by name, which have parents of every kind, closed ones and ones
    // with a variable past the 63rd among them.
    private static Node[] Random(int seed, int count, int width, int near)
    {
        var random = new Random(seed);
        var terms = new List<Node>();
        Add(terms, ExprKind.Const, 1);
        Add(terms, ExprKind.Const, 2);
        Add(terms, ExprKind.Sort, 1);
        for (uint i = 0; i < width; i++) Add(terms, ExprKind.BVar, i);
        uint few = (uint)terms.Count;
        while (terms.Count < count)
        {
            uint Any() => (uint)(random.Next(2) == 0 ? terms.Count - 1 - random.Next(Math.Min(terms.Count, near)) : random.Next((int)few));
            BinderInfo binder = random.Next(4) == 0 ? BinderInfo.Implicit : BinderInfo.Default;
            uint name = (uint)random.Next(2);
            _ = random.Next(12) switch
            {
                0 or 1 => Add(terms, ExprKind.Lam, Any(), Any(), name, binder),
                2 or 3 => Add(terms, ExprKind.ForallE, Any(), Any(), name, binder),
                4 => Add(terms, ExprKind.Proj, name, (uint)random.Next(2), Any()),
                5 => Add(terms, ExprKind.LetE, Any(), Any(), Any()),
                6 => Add(terms, ExprKind.Const, (uint)random.Next(5)),
                _ => Add(terms, ExprKind.App, Any(), Any()),
            };
        }
        return [.. terms];
    }

    // The names given. What is said about the terms past the 63rd variable is compared with an
    // account of its own, and then left out.
    private static uint[] Named(Node[] terms, int slots = 0)
    {
        if (slots == 0) slots = ShapeNumbers.SlotsFor(terms.Length);
        uint[] numbers = Number(terms, slots, out ShapeNumbers.WideNames wide);
        return new WideWords(terms).Near(numbers, wide);
    }

    private static void Same(uint[] expected, uint[] found, ReadOnlySpan<Node> terms)
    {
        Assert.Equal(expected.Length, found.Length);
        for (int id = 0; id < expected.Length; id++)
            Assert.True(expected[id] == found[id], $"{id}, {terms[id].Tag}: {expected[id]:x} is expected and {found[id]:x} found");
    }

    [Theory]
    [InlineData(1, 2, 3)]
    [InlineData(2, 6, 20)]
    [InlineData(3, 14, 60)]
    [InlineData(4, 30, 8)]
    [InlineData(5, 31, 60)]
    [InlineData(6, 33, 5)]
    [InlineData(7, 40, 200)]
    [InlineData(8, 62, 8)]
    [InlineData(9, 63, 60)]
    [InlineData(10, 65, 5)]
    [InlineData(11, 80, 200)]
    public void The_places_name_what_a_dictionary_does(int seed, int width, int near)
    {
        if (!ProcessorParts.NamesOfTerms) return;
        Node[] terms = Random(seed, 12_000, width, near);
        uint[] expected = Plain(terms);
        Assert.True(Enumerable.Range(0, terms.Length).Count(id => (expected[id] & ShapeNumbers.Name) != (uint)id) > 500);
        // With as many slots as terms or more.
        Same(expected, Named(terms), terms);
        Same(expected, Named(terms, 1 << 17), terms);
    }

    // The same parts, and every kind of term over them: whichever comes first has the first place,
    // and no other may be taken for it.
    [Fact]
    public void Parents_of_one_part_are_told_apart_in_every_order()
    {
        if (!ProcessorParts.NamesOfTerms) return;
        var random = new Random(291);
        for (int n = 0; n < 400; n++)
        {
            var terms = new List<Node>();
            Add(terms, ExprKind.Const, 1);
            for (uint i = 0; i < 72; i++) Add(terms, ExprKind.BVar, i);
            uint one = Add(terms, ExprKind.App, 0, 1), two = Add(terms, ExprKind.App, 0, 2), wide = Add(terms, ExprKind.App, 0, 70);
            uint closed = Add(terms, ExprKind.Lam, 0, 0);
            uint[] parts = [0, 1, 2, 3, 38, 68, 70, one, two, wide, closed];
            for (int i = 0; i < 60; i++)
            {
                uint a = parts[random.Next(parts.Length)], b = random.Next(2) == 0 ? one : closed;
                if (random.Next(2) == 0) (a, b) = (b, a);
                ExprKind kind = random.Next(3) switch { 0 => ExprKind.App, 1 => ExprKind.Lam, _ => ExprKind.ForallE };
                Add(terms, kind, a, b, kind == ExprKind.App ? 0 : (uint)random.Next(2), kind != ExprKind.App && random.Next(3) == 0 ? BinderInfo.Implicit : BinderInfo.Default);
            }
            Node[] file = [.. terms];
            Same(Plain(file), Named(file), file);
        }
    }

    // The search for one projection goes on from place to place, past eight parents of other terms, and
    // then meets another projection of the same term that differs in its field or its structure only.
    [Fact]
    public void Projections_that_share_a_place_are_told_apart()
    {
        // From one place to the next, and how many fields further that is for the next part.
        const uint Step = 0x2545F49, Next = (Step - 1) / 8;
        var random = new Random(8);
        for (int n = 0; n < 60; n++)
        {
            var terms = new List<Node>();
            for (uint i = 0; i < 8; i++) Add(terms, ExprKind.Const, i);
            uint variable = Add(terms, ExprKind.BVar, (uint)random.Next(3));
            // The parts are named by ids that follow one another.
            uint part = (uint)terms.Count, field = 1 + (uint)random.Next(1000);
            for (uint i = 0; i < 8; i++) Add(terms, ExprKind.App, i, variable);
            Add(terms, ExprKind.Proj, 2, field - 1, part);
            for (uint i = 1; i < 8; i++) Add(terms, ExprKind.Proj, 1, field + i * Next, part + i);
            uint other = n % 2 == 0 ? Add(terms, ExprKind.Proj, 1, field + Step, part) : Add(terms, ExprKind.Proj, 1 + Step, field, part);
            uint last = Add(terms, ExprKind.Proj, 1, field, part);
            Assert.NotEqual(other, last);
            Add(terms, ExprKind.Proj, 1, field, part);
            Node[] file = [.. terms];
            Same(Plain(file), Named(file), file);
            Same(Plain(file), Named(file, 1 << 10), file);
        }
    }

    // A function and a projection whose fields hold the same three numbers, at the same place.
    [Fact]
    public void A_binder_is_not_a_projection_with_the_same_numbers()
    {
        int met = 0;
        for (int log = 8; log <= 12; log++)
        {
            uint slots = 1u << log;
            foreach (ExprKind kind in new[] { ExprKind.Lam, ExprKind.ForallE })
            {
                var random = new Random(log);
                var terms = new List<Node>();
                uint constant = Add(terms, ExprKind.Const, 1), own = Add(terms, ExprKind.BVar, 0);
                uint two = Add(terms, ExprKind.App, own, Add(terms, ExprKind.BVar, 1));
                uint three = Add(terms, ExprKind.App, two, Add(terms, ExprKind.BVar, 2));
                // Some have two variables and some have three, which under a binder are two.
                var wide = new HashSet<uint> { three };
                while (terms.Count < slots / 4)
                {
                    if (random.Next(2) == 0) two = Add(terms, ExprKind.App, two, constant);
                    else wide.Add(three = Add(terms, ExprKind.App, three, constant));
                }
                uint few = (uint)terms.Count;
                foreach (uint body in wide)
                {
                    // A variable's name is all ones, so the first place is the body less eight here, and
                    // the part and eight times type and body there.
                    uint part = (body - 8 - 8 * (own + body)) & (slots - 1);
                    if (part <= own || part >= few || wide.Contains(part) || terms[(int)part].Tag != ExprKind.App) continue;
                    met++;
                    Add(terms, kind, own, body, part);
                    Add(terms, ExprKind.Proj, own, body, part);
                }
                Node[] file = [.. terms];
                Assert.True(file.Length <= slots / 2);
                Same(Plain(file), Named(file, (int)slots / 2), file);
            }
        }
        Assert.True(met > 100, $"{met}");
    }

    [Theory]
    [InlineData(0)]
    [InlineData(1)]
    [InlineData(2)]
    public void Few_terms_or_none_are_numbered(int count)
    {
        Node[] terms = [.. new[] { PlainNodes.Leaf(ExprKind.Const, 1), PlainNodes.Leaf(ExprKind.App, 0) }.Take(count)];
        Same(Plain(terms), Named(terms), terms);
        if (count > 0) Same(Plain(terms), Named(terms, 1), terms);
    }

    // ---- lets and strings that are read in place ----

    // Says that it is long, so that the storage for terms and their words is made ahead as for a
    // large file, and holds what it holds.
    private sealed class Longer(byte[] bytes) : MemoryStream(bytes)
    {
        public override long Length => Math.Max(base.Length, 40_000_000);
    }

    private static (ExportFile? File, long Lines, long Direct, string? Error) Run(byte[] bytes, bool plain, bool longer, int chunk)
    {
        var reader = new ExportReader(new ExportReaderOptions
        {
            ReadPlainRecords = plain, DecodeAhead = false, InternLoadedNodes = false, ReadChunkBytes = chunk,
        });
        try { return (reader.Read(longer ? new Longer(bytes) : new MemoryStream(bytes)), reader.Lines, reader.DirectRecords, null); }
        catch (ExportFormatException e) { return (null, reader.Lines, reader.DirectRecords, $"{e.Code} at {e.Line}: {e.Message}"); }
    }

    // Whether the file is read, by the general reader of whole records and by the others, which all say the same.
    private static ExportFile? Same(IEnumerable<string> lines, int chunk = 1 << 20, bool words = true)
    {
        byte[] bytes = Encoding.Latin1.GetBytes(string.Join('\n', lines) + "\n");
        var general = Run(bytes, false, false, chunk);
        foreach (bool longer in words ? new[] { true, false } : [false])
        {
            var direct = Run(bytes, true, longer, chunk);
            Assert.Equal(general.Error, direct.Error);
            Assert.Equal(general.Lines, direct.Lines);
            if (general.File is not { } one) continue;
            ExprArena a = one.Exprs, b = direct.File!.Exprs;
            Assert.Equal(a.Count, b.Count);
            for (uint i = 0; i < (uint)a.Count; i++)
            {
                var id = Nth(i);
                Node x = a[id], y = b[id];
                if (!x.Equals(y)) Assert.Fail($"{i}: {x.Tag} {x.A} {x.B} {x.C} {x.Flags} and {y.Tag} {y.A} {y.B} {y.C} {y.Flags}");
                if (a.SupportMask(id) != b.SupportMask(id)) Assert.Fail($"{i}: {a.SupportMask(id):x} and {b.SupportMask(id):x}");
                if (x.Tag == ExprKind.LetE) Assert.Equal(a.BinderName(id), b.BinderName(id));
                if (x.Tag == ExprKind.Lit) Assert.Equal(a.Literal(id), b.Literal(id));
            }
        }
        return general.File;
    }

    private const int Names = 40;

    private static List<string> Start()
    {
        var lines = new List<string> { ProfileFixtures.Header };
        for (int i = 1; i <= Names; i++) lines.Add($"{{\"in\":{i},\"str\":{{\"pre\":0,\"str\":\"n{i}\"}}}}");
        lines.Add("{\"const\":{\"name\":1,\"us\":[]},\"ie\":0}");
        for (int i = 0; i < 40; i++) lines.Add($"{{\"bvar\":{i},\"ie\":{i + 1}}}");
        return lines;
    }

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
    [InlineData(1, 2, 1 << 20)]
    [InlineData(2, 5, 1 << 20)]
    [InlineData(3, 40, 1 << 20)]
    [InlineData(4, 5, 700)]
    [InlineData(5, 40, 4096)]
    public void Lets_among_other_terms_are_read_alike(int seed, int others, int chunk)
    {
        var random = new Random(seed);
        List<string> lines = Start();
        int id = 41;
        for (; id < 12_500; id++)
        {
            int near = id - 1 - random.Next(Math.Min(id - 1, 30)), leaf = random.Next(41);
            lines.Add(random.Next(others) switch
            {
                0 => Let(id, random.Next(3) == 0 ? leaf : near, random.Next(Names + 1), leaf, id - 1 - random.Next(12), random.Next(8) == 0 ? "true" : "false"),
                1 => Lam(id, near, leaf),
                _ => App(id, near, leaf),
            });
        }
        Finish(lines, id);
        ExportFile file = Same(lines, chunk)!;
        Assert.True(Enumerable.Range(0, file.Exprs.Count).Count(i => file.Exprs[Nth(i)].Tag == ExprKind.LetE) > 200);
    }

    // A variable past the 63rd that is bound deep inside a body is none of the let's.
    [Fact]
    public void A_let_over_a_far_variable_that_is_bound_has_no_variable()
    {
        List<string> lines = Start();
        int id = 41;
        lines.Add($$$"""{"bvar":70,"ie":{{{id++}}}}""");
        for (int i = 0; i < 70; i++, id++) lines.Add(Lam(id, id - 1, 0));
        int let = id;
        lines.Add(Let(id, id - 1, 7, 0, 0));
        Finish(lines, ++id);
        ExprArena a = Same(lines)!.Exprs;
        Assert.Equal(1u, a[Nth((uint)let - 1)].LooseBVars);
        Assert.Equal(Far, a[Nth((uint)let - 1)].Reads & Far);
        Assert.Equal(0UL, a[Nth(let)].Reads);
        Assert.Equal(0u, a.SupportMask(Nth(let)));
    }

    // At each place in ten, where the index gets another digit too.
    [Theory]
    [InlineData("{\"ie\":@,\"letE\":{\"body\":3,\"name\":7,\"nondep\":false,\"type\":4,\"value\":5}}", true)]
    [InlineData("{\"ie\":@,\"letE\":{\"body\":3,\"name\":7,\"nondep\":true,\"type\":4,\"value\":5}}", true)]
    [InlineData("{\"ie\":@,\"letE\":{\"body\":3,\"name\":0,\"nondep\":false,\"type\":4,\"value\":5}}", true)]
    [InlineData("{\"ie\":@,\"letE\":{\"body\":3,\"name\":40,\"nondep\":false,\"type\":4,\"value\":5}}", true)]
    [InlineData("{\"ie\":@,\"letE\":{\"body\":3,\"name\":41,\"nondep\":false,\"type\":4,\"value\":5}}", false)]
    [InlineData("{\"ie\":@,\"letE\":{\"body\":03,\"name\":7,\"nondep\":false,\"type\":4,\"value\":5}}", false)]
    [InlineData("{\"ie\":@,\"letE\":{\"body\":@,\"name\":7,\"nondep\":false,\"type\":4,\"value\":5}}", false)]
    [InlineData("{\"ie\":@,\"letE\":{\"body\":3,\"name\":7,\"nondep\":false,\"type\":@,\"value\":5}}", false)]
    [InlineData("{\"ie\":@,\"letE\":{\"body\":3,\"name\":7,\"nondep\":false,\"type\":4,\"value\":@}}", false)]
    [InlineData("{\"ie\":@,\"letE\":{\"body\":99999999,\"name\":7,\"nondep\":false,\"type\":4,\"value\":5}}", false)]
    [InlineData("{\"ie\":@,\"letE\":{\"body\":3,\"name\":7,\"nondep\":false,\"type\":4,\"value\":123456789}}", false)]
    [InlineData("{\"ie\":@,\"letE\":{\"body\":3,\"name\":7,\"nondep\":false,\"type\":4294967300,\"value\":5}}", false)]
    [InlineData("{\"ie\":@,\"letE\":{\"body\":3,\"name\":7,\"nondep\":false,\"type\":,\"value\":5}}", false)]
    [InlineData("{\"ie\":@,\"letE\":{\"body\":3,\"name\":7,\"nondep\":false,\"type\":4,\"value\":5}", false)]
    [InlineData("{\"ie\":@,\"letE\":{\"body\":3,\"name\":7,\"nondep\":false,\"type\":4,\"value\":5}}}", false)]
    [InlineData("{\"ie\":@,\"letE\":{\"body\":3,\"name\":7,\"nondep\":false,\"type\":4,\"value\":5}} ", true)]
    [InlineData("{\"ie\":@,\"letE\":{\"body\":3,\"name\":7,\"nondep\":false,\"type\":4,\"value\":5},\"x\":1}", false)]
    [InlineData("{\"ie\":@0,\"letE\":{\"body\":3,\"name\":7,\"nondep\":false,\"type\":4,\"value\":5}}", false)]
    [InlineData("{\"ie\":0@,\"letE\":{\"body\":3,\"name\":7,\"nondep\":false,\"type\":4,\"value\":5}}", false)]
    [InlineData("{\"ie\":7,\"letE\":{\"body\":3,\"name\":7,\"nondep\":false,\"type\":4,\"value\":5}}", false)]
    public void A_changed_let_is_refused_alike(string line, bool read)
    {
        for (int at = 95; at < 106; at++)
        {
            List<string> lines = Start();
            int id = 41;
            for (; id < at; id++) lines.Add(App(id, 1, id - 1));
            lines.Add(line.Replace("@", id.ToString(), StringComparison.Ordinal));
            Finish(lines, id + 1);
            Assert.Equal(read, Same(lines) is not null);
        }
    }

    private static readonly byte[] Others = Encoding.Latin1.GetBytes("\0\t 09:,]}\"\\nu\x7f\x80\xb0\xc3\xff");

    private static void EveryByte(string line, bool words)
    {
        List<string> start = Start();
        for (int i = 41; i < 47; i++) start.Add(App(i, 1, i - 1));
        for (int at = 0; at < line.Length; at++)
        {
            byte[] near = [(byte)(line[at] ^ 1), (byte)(line[at] ^ 0x10), (byte)(line[at] ^ 0x80), (byte)'0', (byte)' '];
            foreach (byte other in near.Concat(Others))
            {
                List<string> all = [.. start, line[..at] + (char)other + line[(at + 1)..]];
                Finish(all, 48);
                // Storage for a large file takes a while, so there it is only the first few.
                Same(all, words: words && near.Contains(other));
            }
        }
    }

    [Fact]
    public void Every_byte_of_a_let_counts() => EveryByte(Let(47, 12, 7, 41, 3), words: true);

    [Fact]
    public void Every_byte_of_a_string_with_escapes_counts()
        => EveryByte("{\"ie\":47,\"strVal\":\"a\\n\xce\xb3\\u00e9\\\\\"}", words: false);

    // The text of a string by the reader of whole records and by the one for the usual layout, or the same refusal.
    [Theory]
    [InlineData("plain", true)]
    [InlineData("", true)]
    [InlineData("\\n", true)]
    [InlineData("a\\\"b", true)]
    [InlineData("\\\\", true)]
    [InlineData("\\/\\b\\f\\r\\t", true)]
    [InlineData("\\u0000", true)]
    [InlineData("\\u2200 \xce\xb3 \\n", true)]
    [InlineData("\xf0\x9f\x98\x80\\n", true)]
    [InlineData("\\ud83d\\ude00", true)]
    [InlineData("\\n\x7f", true)]
    [InlineData("\\ud83d", false)]
    [InlineData("\\ude00\\ud83d", false)]
    [InlineData("\\n\xff", false)]
    [InlineData("\xff", false)]
    [InlineData("\xce", false)]
    [InlineData("\\n\xce", false)]
    [InlineData("\xed\xa0\x80\\n", false)]
    [InlineData("\xc0\x80", false)]
    [InlineData("\\n\t", false)]
    [InlineData("\t", false)]
    [InlineData("\\n\0", false)]
    [InlineData("\\x41", false)]
    [InlineData("\\u12", false)]
    [InlineData("\\u12g4", false)]
    [InlineData("\\", false)]
    [InlineData("\\n\"x", false)]
    [InlineData("\\n\",\"x\":\"1", false)]
    [InlineData("\\n\",\"x\":\"\\n", false)]
    [InlineData("\\n\",\"ie\":47,\"strVal\":\"\\n", null)]
    [InlineData("\\n\" ", false)]
    [InlineData("\\n\"}{\"", false)]
    [InlineData("\\n\"/**/,\"", false)]
    public void A_string_is_read_alike(string text, bool? read)
    {
        // Longer than what is looked at in one go, too, before and after.
        foreach (string filler in new[] { "", new string('p', 15), new string('p', 33), new string('p', 700) })
        {
            foreach (string all in new[] { filler + text, text + filler })
            {
                List<string> lines = Start();
                lines.Add("{\"ie\":41,\"strVal\":\"" + all + "\"}");
                lines.Add("{\"ie\":42,\"strVal\":\"" + all + "\\n\"}");
                Finish(lines, 43);
                ExportFile? file = Same(lines, words: false);
                if (read is { } expected && (filler.Length == 0 || !expected || text != "\\")) Assert.Equal(expected, file is not null);
            }
        }
    }

    // What stands around the string and is not in the usual layout.
    [Theory]
    [InlineData("{\"ie\":41,\"strVal\":\"\\n\"}")]
    [InlineData("{\"ie\":41,\"strVal\":\"\\n\"} ")]
    [InlineData("{\"ie\":41,\"strVal\":\"\\n\" }")]
    [InlineData("{\"ie\":41,\"strVal\":\"\\n\"}}")]
    [InlineData("{\"ie\":41,\"strVal\":\"\\n\"")]
    [InlineData("{\"ie\":41,\"strVal\":\"\\n}")]
    [InlineData("{\"ie\":41,\"strVal\":\"\\n\",}")]
    [InlineData("{\"ie\":41,\"strVal\":\"\\n\",\"x\":1}")]
    [InlineData("{\"ie\":41,\"strVal\":\"\\n\",\"natVal\":\"1\"}")]
    [InlineData("{\"ie\":41,\"strVal\": \"\\n\"}")]
    [InlineData("{\"ie\":42,\"strVal\":\"\\n\"}")]
    [InlineData("{\"ie\":40,\"strVal\":\"\\n\"}")]
    [InlineData("{\"ie\":40,\"strVal\":\"\\ud800\"}")]
    [InlineData("{\"ie\":-1,\"strVal\":\"\\n\"}")]
    [InlineData("{\"strVal\":\"\\n\",\"ie\":41}")]
    public void A_record_around_a_string_is_read_alike(string line)
    {
        List<string> lines = Start();
        lines.Add(line);
        Finish(lines, 42);
        Same(lines, words: false);
    }

    [Fact]
    public void A_string_with_escapes_is_read_in_place()
    {
        List<string> lines = Start();
        long before = Run(Encoding.Latin1.GetBytes(string.Join('\n', lines) + "\n"), true, false, 1 << 20).Direct;
        lines.Add("{\"ie\":41,\"strVal\":\"a\\n\\u2200\"}");
        var after = Run(Encoding.Latin1.GetBytes(string.Join('\n', lines) + "\n"), true, false, 1 << 20);
        Assert.Equal(LiteralValue.OfString("a\n\u2200"), after.File!.Exprs.Literal(Nth(41)));
        Assert.Equal(before + 1, after.Direct);
    }

    // ---- the latest constant that is named ----

    private sealed class Kernel
    {
        public NameTable Names { get; } = new();
        public LevelArena Levels { get; } = new();
        public ExprArena Arena { get; }
        public Env Env { get; } = new();
        public TypeChecker Tc { get; }

        public Kernel()
        {
            Arena = new ExprArena(Levels);
            Tc = new TypeChecker(Env, Arena) { UseValueChecker = true, RunTerms = 1 << 20, ForkRunTerms = 1 << 20 };
        }
    }

    // Declarations over terms in any order, some of them made after the load. The answer is that of
    // looking through all terms up to the last one of each declaration, one declaration after another.
    [Fact]
    public void The_noted_terms_answer_as_all_terms_do()
    {
        var random = new Random(38);
        var answers = new int[2];
        int afterLoad = 0, undeclared = 0, projections = 0;
        for (int n = 0; n < 6_000; n++)
        {
            var k = new Kernel();
            int count = random.Next(1, 9);
            NameId[] names = [.. Enumerable.Range(0, count + 1).Select(i => k.Names.FromParts("c" + i))];
            ExprId type = default;
            var chosen = new List<ExprId>();
            void Terms(int from, int to)
            {
                for (int i = from; i < to; i++)
                {
                    // Mostly what is declared by then, now and then what comes later or never.
                    int near = Math.Min(count, i / 3);
                    NameId name = names[random.Next(60) == 0 ? random.Next(names.Length) : random.Next(Math.Max(near, 1))];
                    var part = Nth((uint)random.Next(k.Arena.Count));
                    chosen.Add(random.Next(5) switch
                    {
                        0 or 1 => k.Arena.Const(name, []),
                        2 => k.Arena.Proj(name, (uint)random.Next(3), part),
                        3 => k.Arena.BVar((uint)random.Next(5)),
                        _ => k.Arena.App(part, Nth((uint)random.Next(k.Arena.Count))),
                    });
                }
            }
            k.Arena.BeginBulkLoad();
            type = k.Arena.Sort(k.Levels.Literal(1));
            for (int i = 0; i < 3; i++) chosen.Add(type);
            int loaded = 3 * count - random.Next(3);
            Terms(3, loaded);
            k.Arena.EndBulkLoad();
            int covered = k.Arena.Count;
            Assert.Equal((uint)k.Arena.End, k.Arena.NamingTerms(out _, out ReadOnlySpan<uint> noted));
            Assert.Equal(Enumerable.Range(0, covered).Where(i => k.Arena[Nth(i)].Tag == ExprKind.Proj).Select(i => Nth(i).Value), noted.ToArray());
            projections += noted.Length;
            if (random.Next(3) == 0) Terms(loaded, 3 * count);
            var last = new uint[count];
            for (int i = 0; i < count; i++)
            {
                ExprId t = random.Next(4) == 0 ? type : chosen[Math.Min(random.Next(3 * i, 3 * i + 3), chosen.Count - 1)];
                ExprId? v = random.Next(3) == 0 ? chosen[Math.Min(3 * i, chosen.Count - 1)] : null;
                k.Tc.Register(v is null ? ConstantKind.Axiom : ConstantKind.Definition, names[i], [], t, v);
                last[i] = (uint)Math.Max(ExprArena.IndexOf(t), ExprArena.IndexOf(v.GetValueOrDefault()));
            }
            bool expected = true, missing = false;
            uint reached = 0;
            for (int i = 0; i < count && expected; i++)
            {
                reached = Math.Max(reached, last[i]);
                for (uint id = 0; id <= reached; id++)
                {
                    Node term = k.Arena[Nth(id)];
                    if (term.Tag is not (ExprKind.Const or ExprKind.Proj)) continue;
                    int place = Array.IndexOf(names, new NameId((int)term.A));
                    if (place == count) missing = true;
                    if (place >= i) expected = false;
                }
            }
            if (reached >= covered) afterLoad++;
            if (missing) undeclared++;
            Assert.Equal(expected, k.Tc.NamesOnlyEarlierConstants());
            answers[expected ? 1 : 0]++;
        }
        Assert.All(answers, a => Assert.True(a > 150, string.Join(", ", answers)));
        Assert.True(afterLoad > 100 && undeclared > 50 && projections > 1000, $"{afterLoad}, {undeclared}, {projections}");
    }

    // A constant that was admitted in full has a place, but is not among the registered ones. It may
    // not be named by a declaration before it either.
    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void An_admitted_constant_is_named_only_after_it(bool before)
    {
        var k = new Kernel();
        NameId one = k.Names.FromParts("one"), admitted = k.Names.FromParts("admitted");
        k.Arena.BeginBulkLoad();
        ExprId sort = k.Arena.Sort(k.Levels.Literal(1)), named = k.Arena.Const(admitted, []);
        k.Arena.EndBulkLoad();
        if (before) k.Tc.AddDeclaration(ConstantKind.Axiom, admitted, [], sort, null);
        k.Tc.Register(ConstantKind.Axiom, one, [], named, null);
        if (!before) k.Tc.AddDeclaration(ConstantKind.Axiom, admitted, [], sort, null);
        Assert.NotEqual(0u, k.Arena.NamingTerms(out _, out _));
        Assert.Equal(before, k.Tc.NamesOnlyEarlierConstants());
    }

    // As the exporter writes a file, with spaces that send every line the general way, and both by a
    // reader that decodes ahead.
    [Theory]
    [InlineData(false, false)]
    [InlineData(true, false)]
    [InlineData(false, true)]
    [InlineData(true, true)]
    public void A_reader_notes_every_projection(bool spaced, bool ahead)
    {
        var text = new StringBuilder(ProfileFixtures.Header).Append('\n');
        text.Append("{\"in\":1,\"str\":{\"pre\":0,\"str\":\"g\"}}\n{\"const\":{\"name\":1,\"us\":[]},\"ie\":0}\n");
        var expected = new List<uint>();
        for (int id = 1; id < 3_000; id++)
        {
            if (id % 7 == 0) expected.Add(Nth(id).Value);
            text.Append(id % 7 == 0
                ? $$$"""{"ie":{{{id}}},"proj":{"idx":{{{id % 3}}},"struct":{{{id - 1}}},"typeName":1}}"""
                : $$$"""{"app":{"arg":0,"fn":{{{id - 1}}}},"ie":{{{id}}}}""").Append('\n');
        }
        string all = spaced ? text.ToString().Replace("\":", "\": ", StringComparison.Ordinal) : text.ToString();
        ExprArena a = new ExportReader(new ExportReaderOptions { InternLoadedNodes = false, DecodeAhead = ahead })
            .Read(new MemoryStream(Encoding.UTF8.GetBytes(all))).Exprs;
        Assert.Equal((uint)a.End, a.NamingTerms(out ReadOnlySpan<uint> constants, out ReadOnlySpan<uint> projections));
        Assert.Equal(expected, projections.ToArray());
        Assert.Equal(1, constants.ToArray().Count(c => c != 0));
    }

    [Fact]
    public void Nothing_is_noted_once_a_loaded_term_is_taken_back()
    {
        var names = new NameTable();
        var a = new ExprArena(new LevelArena());
        NameId f = names.FromParts("f");
        Assert.Equal(0u, a.NamingTerms(out _, out _));
        a.BeginBulkLoad();
        a.BVar(0);
        a.Proj(f, 0, Nth(0));
        Assert.Equal(0u, a.NamingTerms(out _, out _));
        a.EndBulkLoad();
        ExprArena.ArenaMark loaded = a.Mark();
        a.App(Nth(1), Nth(0));
        a.RollbackTo(loaded);
        Assert.Equal(Nth(2).Value, a.NamingTerms(out _, out ReadOnlySpan<uint> projections));
        Assert.Equal([Nth(1).Value], projections.ToArray());
        a.RollbackTo(loaded with { Nodes = 1 });
        a.Proj(f, 1, Nth(0));
        Assert.Equal(0u, a.NamingTerms(out _, out projections));
        Assert.Equal(0, projections.Length);
    }
}
#endif
