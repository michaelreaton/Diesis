// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Globalization;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Text;
using Diesis.Load;
using Xunit;
using static Diesis.Tests.TermArrays;

namespace Diesis.Tests;

/// <summary>
/// Round 33: every loaded term of a large file is named once, after the load, by an earlier copy
/// of itself. Two terms may share a name only if they are equal up to an order-preserving renaming
/// of loose variables, so the names are set beside a slow reference with slots forced to collide.
/// </summary>
public sealed class Round33Slot249Tests
{
    private const BindingFlags Hidden = BindingFlags.Instance | BindingFlags.Static | BindingFlags.NonPublic;

    // An export with enough lines behind the terms that whole blocks of it are kept as loaded.
    private sealed class Export
    {
        private readonly List<string> _lines = [ProfileFixtures.Header, """{"il":1,"succ":0}"""];
        private readonly Dictionary<string, int> _ids = [];
        private readonly Dictionary<string, int> _names = [];
        internal int Terms => _ids.Count;

        internal int Name(string text)
        {
            if (_names.TryGetValue(text, out int id)) return id;
            _names[text] = id = _names.Count + 1;
            _lines.Add($$$"""{"in":{{{id}}},"str":{"pre":0,"str":"{{{text}}}"}}""");
            return id;
        }

        private int Line(string body)
        {
            if (_ids.TryGetValue(body, out int id)) return id;
            _ids[body] = id = _ids.Count;
            _lines.Add(body.Replace("@", id.ToString(CultureInfo.InvariantCulture), StringComparison.Ordinal));
            return id;
        }

        internal int Sort(int level) => Line($$$"""{"ie":@,"sort":{{{level}}}}""");
        internal int Const(string name) => Line($$$"""{"const":{"name":{{{Name(name)}}},"us":[]},"ie":@}""");
        internal int Var(int index) => Line($$$"""{"bvar":{{{index}}},"ie":@}""");
        internal int Binder(string kind, string x, int type, int body, string info = "default") => kind == "lam"
            ? Line($$$"""{"ie":@,"lam":{"binderInfo":"{{{info}}}","body":{{{body}}},"name":{{{Name(x)}}},"type":{{{type}}}}}""")
            : Line($$$"""{"forallE":{"binderInfo":"{{{info}}}","body":{{{body}}},"name":{{{Name(x)}}},"type":{{{type}}}},"ie":@}""");
        internal int Lam(int type, int body) => Binder("lam", "x", type, body);
        internal int Pi(int type, int body) => Binder("forallE", "x", type, body);
        internal int Proj(string s, int field, int e)
            => Line($$$"""{"ie":@,"proj":{"idx":{{{field}}},"struct":{{{e}}},"typeName":{{{Name(s)}}}}}""");
        internal int Let(int type, int value, int body)
            => Line($$$"""{"ie":@,"letE":{"body":{{{body}}},"name":{{{Name("x")}}},"nondep":false,"type":{{{type}}},"value":{{{value}}}}}""");

        internal int App(int fn, params int[] args)
        {
            foreach (int arg in args) fn = Line($$$"""{"app":{"arg":{{{arg}}},"fn":{{{fn}}}},"ie":@}""");
            return fn;
        }

        internal ExportFile Load(int blocks = 2)
        {
            var text = new StringBuilder();
            foreach (string line in _lines) text.Append(line).Append('\n');
            int at = _ids.Count;
            for (int i = 0; i < blocks << 18; i++) text.Append("{\"bvar\":0,\"ie\":").Append(at++).Append("}\n");
            return new ExportReader(new ExportReaderOptions { InternLoadedNodes = false, DecodeAhead = false })
                .Read(new MemoryStream(Encoding.UTF8.GetBytes(text.ToString())));
        }
    }

    // The loose variables of a term, and its text with each written as its rank among them.
    private static SortedSet<int> Loose(ExprArena a, uint id)
    {
        var found = new SortedSet<int>();
        Walk(a, id, 0, (v, depth) => { if (v >= depth) found.Add(v - depth); return ""; });
        return found;
    }

    private static string Copy(ExprArena a, uint id)
    {
        List<int> loose = [.. Loose(a, id)];
        return Walk(a, id, 0, (v, depth) => v < depth ? $"b{v}" : $"r{loose.IndexOf(v - depth)}");
    }

    private static string Walk(ExprArena a, uint id, int depth, Func<int, int, string> variable)
    {
        Node n = a.PlacedTerm(Nth(id));
        string At(uint part, int more = 0) => Walk(a, part, depth + more, variable);
        return n.Tag switch
        {
            ExprKind.BVar => variable((int)n.A, depth),
            ExprKind.App => $"({At(n.A)} {At(n.B)})",
            ExprKind.Lam or ExprKind.ForallE => $"[{n.Tag} {n.Binder} {At(n.A)} {At(n.B, 1)}]",
            ExprKind.Proj => $"<{n.A} {n.B} {At(n.C)}>",
            ExprKind.LetE => $"{{{id} {At(n.A)} {At(n.B)} {At(n.C, 1)}}}",
            _ => $"{n.Tag}{n.A}/{n.B}",
        };
    }

    // Few heads and few variables, so that copies and near copies are common.
    private static Export Random(int seed, int count, int width)
    {
        var random = new Random(seed);
        var t = new Export();
        int[] closed = [t.Const("g"), t.Const("h"), t.Sort(1)];
        var open = new List<int>();
        for (int i = 0; i < 8; i++) open.Add(t.Var(i * width / 8));
        int leaves = open.Count;
        int Any() => random.Next(4) switch
        {
            0 => closed[random.Next(3)],
            1 => open[random.Next(leaves)],
            _ => open[random.Next(open.Count)],
        };
        while (t.Terms < count)
        {
            int next = random.Next(9) switch
            {
                0 => t.Binder("lam", random.Next(4) == 0 ? "y" : "x", Any(), Any(), random.Next(4) == 0 ? "implicit" : "default"),
                1 => t.Binder("forallE", "x", Any(), Any()),
                2 => t.Proj(random.Next(4) == 0 ? "T" : "S", random.Next(2), Any()),
                3 when random.Next(3) == 0 => t.Let(Any(), Any(), Any()),
                _ => t.App(closed[random.Next(2)], [.. Enumerable.Range(0, random.Next(1, 5)).Select(_ => Any())]),
            };
            open.Add(next);
            if (open.Count > leaves + 40) open.RemoveAt(leaves + random.Next(20));
        }
        return t;
    }

    // One slot, or two, make every search meet the entry of another term. A full table of 128
    // slots makes it stop short of the last one.
    [Theory]
    [InlineData(1, 6, 1)]
    [InlineData(2, 6, 2)]
    [InlineData(3, 12, 16)]
    [InlineData(4, 12, 0)]
    [InlineData(5, 31, 0)]
    [InlineData(6, 40, 64)]
    [InlineData(7, 50, 0)]
    [InlineData(8, 12, 128)]
    [InlineData(9, 63, 0)]
    [InlineData(10, 72, 0)]
    [InlineData(11, 82, 0)]
    [InlineData(12, 72, 64)]
    public void A_name_is_a_copy_and_a_support_is_exact(int seed, int width, int slots)
    {
        if (!ProcessorParts.NamesOfTerms) return;
        Export t = Random(seed, width > 63 ? 6_000 : 3_000, width);
        ExprArena a = t.Load(1).Exprs;
        uint[] numbers = Number(a.PlacedTerms(), slots != 0 ? slots : ShapeNumbers.SlotsFor(a.LoadedCount), out ShapeNumbers.WideNames wide);
        Assert.Equal(a.LoadedCount, numbers.Length);
        var named = new HashSet<uint>();
        int copies = 0, known = 0, far = 0, farCopies = 0;
        for (uint id = 0; id < (uint)t.Terms; id++)
        {
            uint number = numbers[id];
            SortedSet<int> loose = Loose(a, id);
            if ((number & ShapeNumbers.Named) != 0)
            {
                far++;
                Assert.True(width > 63, $"{id} reads no far variable");
                ShapeNumbers.WideName entry = wide.Entries[number & (ShapeNumbers.Named - 1)];
                var words = new ulong[2];
                foreach (int v in loose) words[v >> 6] |= 1UL << (v & 63);
                if (entry.Support == ulong.MaxValue) Assert.Equal(words, wide.Far.AsSpan((int)entry.Far, 2).ToArray());
                else Assert.Equal(words, new[] { entry.Support, 0UL });
                if (a[Nth(id)].Tag == ExprKind.BVar) { Assert.Equal(ShapeNumbers.BareVar, entry.Name); continue; }
                Assert.True(entry.Name <= id);
                if (entry.Name == id) continue;
                farCopies++;
                named.Add(entry.Name);
                Assert.NotEqual(0u, number & ShapeNumbers.Repeated);
                Assert.Equal(Copy(a, id), Copy(a, entry.Name));
                continue;
            }
            known++;
            Assert.Equal(loose.Aggregate(0UL, (bits, v) => bits | 1UL << v), a[Nth(id)].Reads);
            if (a[Nth(id)].Tag == ExprKind.BVar)
            {
                Assert.Equal(ShapeNumbers.BareVar, number);
                continue;
            }
            uint rep = number & ShapeNumbers.Name;
            Assert.True(rep <= id);
            if (rep == id) continue;
            copies++;
            named.Add(rep);
            Assert.NotEmpty(loose);
            Assert.Equal(Copy(a, id), Copy(a, rep));
        }
        for (uint id = 0; id < (uint)t.Terms; id++)
            if (a[Nth(id)].Tag != ExprKind.BVar)
                Assert.Equal(named.Contains(id) || ((numbers[id] & ShapeNumbers.Named) != 0 && wide.Entries[numbers[id] & (ShapeNumbers.Named - 1)].Name != id), (numbers[id] & ShapeNumbers.Repeated) != 0);
        Assert.True(known > 300, $"{known} known");
        if (width > 63) Assert.True(far > 100, $"{far} far");
        if (width > 63 && slots == 0) Assert.True(farCopies > 100, $"{farCopies} far copies");
        if (slots == 0 && width <= 63) Assert.True(copies > 100, $"{copies} copies");
    }

    // Applications of the same two representatives, whose variables overlap in different places,
    // among them some that a hash of 32 bits does not tell apart. The comparison of the terms does.
    [Fact]
    public void Two_applications_of_the_same_parts_stay_apart()
    {
        if (!ProcessorParts.NamesOfTerms) return;
        const int Each = 14, All = 20;
        var t = new Export();
        int g = t.Const("g"), h = t.Const("h");
        int Over(int head, uint set) => t.App(head, [.. Enumerable.Range(0, All).Where(i => (set >> i & 1) != 0).Select(t.Var)]);
        int first = Over(g, (1u << Each) - 1), second = Over(h, (1u << Each) - 1);
        var random = new Random(249);
        // Leaves out some variables that are not in the set given.
        uint Without(ref uint left)
        {
            uint before = left;
            while (System.Numerics.BitOperations.PopCount(before ^ left) < All - Each) left &= ~(1u << random.Next(All));
            return ((1u << All) - 1) & ~(before ^ left);
        }
        var seen = new Dictionary<uint, (uint F, uint A)>();
        var pairs = new List<((uint F, uint A) One, (uint F, uint A) Two)>();
        for (int i = 0; i < 1_500_000 && pairs.Count < 20; i++)
        {
            uint left = (1u << All) - 1;
            (uint F, uint A) sets = (Without(ref left), Without(ref left));
            uint hash = (uint)System.Runtime.Intrinsics.X86.Sse42.X64.Crc32(
                System.Runtime.Intrinsics.X86.Sse42.X64.Crc32(0, ((ulong)sets.F << 32) | (uint)first), ((ulong)sets.A << 32) | (uint)second);
            if (!seen.TryAdd(hash, sets) && seen[hash] != sets) pairs.Add((seen[hash], sets));
        }
        Assert.True(pairs.Count >= 5, $"{pairs.Count} pairs");
        var made = pairs.Select(p => (t.App(Over(g, p.One.F), Over(h, p.One.A)), t.App(Over(g, p.Two.F), Over(h, p.Two.A)))).ToList();
        uint[] numbers = WideWords.Number(t.Load(1).Exprs.PlacedTerms());
        foreach (var (one, two) in made)
        {
            Assert.Equal((uint)one, numbers[one]);
            Assert.Equal((uint)two, numbers[two]);
        }
    }

    // With room for all, the first of every class is found by each later member.
    [Fact]
    public void No_class_is_split_while_slots_are_free()
    {
        if (!ProcessorParts.NamesOfTerms) return;
        var t = new Export();
        int g = t.Const("g");
        var ids = new List<(int First, int Second)>();
        for (int a = 0; a < 6; a++)
            for (int b = 0; b < 6; b++)
                ids.Add((t.App(g, t.Var(a), t.Var(b)), t.App(g, t.Var(a + 3), t.Var(b + 3))));
        uint[] numbers = WideWords.Number(t.Load(1).Exprs.PlacedTerms());
        foreach (var (first, second) in ids) Assert.Equal(numbers[first] & ShapeNumbers.Name, numbers[second] & ShapeNumbers.Name);
        Assert.Equal(3, ids.Select(p => numbers[p.First] & ShapeNumbers.Name).Distinct().Count());
    }

    // Variable 62 is the last with a bit. One past it sends a term to the other table, also
    // below a binder that brings it back into reach, and every parent.
    [Fact]
    public void The_last_bit_stands_for_all_later_variables()
    {
        if (!ProcessorParts.NamesOfTerms) return;
        var t = new Export();
        int g = t.Const("g"), b = t.Const("B");
        int last = t.App(g, t.Var(62)), far = t.App(g, t.Var(63));
        int under = t.Lam(b, far), above = t.App(g, under, t.Var(0)), let = t.Let(b, far, t.Var(0)), field = t.Proj("S", 0, far);
        int closed = t.Lam(b, t.App(g, t.Var(0))), inner = t.Lam(b, last);
        uint[] numbers = WideWords.Number(t.Load(1).Exprs.PlacedTerms());
        // The body of the closed one is a copy of this.
        Assert.Equal(ShapeNumbers.Repeated | (uint)last, numbers[last]);
        Assert.Equal((uint)inner, numbers[inner]);
        Assert.Equal((uint)closed, numbers[closed]);
        foreach (int id in new[] { t.Var(63), far, under, above, let, field }) Assert.True((numbers[id] & ShapeNumbers.Named) != 0, $"{id}");
    }

    private static ushort[] Kept(ExprArena a) => a.LoadedShapes;

    [Fact]
    public void Only_a_large_file_is_numbered_and_a_fork_shares_the_words()
    {
        if (!ProcessorParts.NamesOfTerms) return;
        Assert.Empty(Kept(Random(1, 100, 6).Load(1).Exprs));
        ExprArena a = Random(1, 100, 6).Load().Exprs;
        Assert.Equal(a.LoadedNodes.Length, Kept(a).Length);
        Assert.True(a.RetainedBytes.LevelSideTableBytes >= 6L * a.LoadedCount);
        a.Mark();
        a.Freeze();
        Assert.Same(Kept(a), Kept(a.Fork(a.Levels.Fork())));
    }

    // Compacting changes nothing that is kept. Only the reader asks for the words.
    [Fact]
    public void Only_numbering_adds_its_words_to_what_is_kept()
    {
        if (!ProcessorParts.NamesOfTerms) return;
        const int Terms = 1 << 19;
        var a = new ExprArena(new LevelArena());
        a.BeginBulkLoad();
        for (int i = 0; i < Terms; i++) a.BVar((uint)i % 11);
        Assert.False(a.NumberLoadedTerms());
        a.EndBulkLoad();
        Assert.False(a.NumberLoadedTerms());
        ArenaRetention before = a.RetainedBytes;
        Assert.True(a.CompactLoadedBlocks());
        Assert.Equal(before, a.RetainedBytes);
        Assert.Empty(Kept(a));
        Assert.True(a.NumberLoadedTerms());
        ushort[] words = Kept(a);
        Assert.Equal(Terms * TermNodes.Step, words.Length);
        ArenaRetention after = before with { LevelSideTableBytes = before.LevelSideTableBytes + 6L * Terms };
        Assert.Equal(after, a.RetainedBytes);
        Assert.False(a.NumberLoadedTerms());
        Assert.Same(words, Kept(a));
        Assert.Equal(after, a.RetainedBytes);
        a.Mark();
        a.Freeze();
        Assert.Throws<InvalidOperationException>(() => a.NumberLoadedTerms());
    }

    // A file whose storage is made before the first term is read, too short or too long for it.
    private static byte[] Large(int seed, int terms, int padding, string last = "")
    {
        var random = new Random(seed);
        var text = new StringBuilder(terms * 48);
        text.Append(ProfileFixtures.Header).Append('\n').Append("{\"il\":1,\"succ\":0}\n");
        text.Append("{\"in\":1,\"str\":{\"pre\":0,\"str\":\"g\"}}\n{\"in\":2,\"str\":{\"pre\":0,\"str\":\"x\"}}\n");
        string filler = new('p', 1 << 16);
        for (int i = 0; i < padding; i++)
            text.Append("{\"in\":").Append(i + 3).Append(",\"str\":{\"pre\":0,\"str\":\"").Append(filler).Append(i).Append("\"}}\n");
        text.Append("{\"const\":{\"name\":1,\"us\":[]},\"ie\":0}\n");
        for (int id = 1; id < terms; id++)
        {
            if (id <= 66) text.Append("{\"bvar\":").Append(id - 1);
            else
            {
                int one = random.Next(3) == 0 ? random.Next(67) : id - 1 - random.Next(Math.Min(id, 200));
                int two = random.Next(2) == 0 ? random.Next(9) : random.Next(id);
                if (random.Next(6) == 0)
                    text.Append("{\"ie\":").Append(id).Append(",\"lam\":{\"binderInfo\":\"default\",\"body\":").Append(one)
                        .Append(",\"name\":2,\"type\":0}}\n");
                else text.Append("{\"app\":{\"arg\":").Append(two).Append(",\"fn\":").Append(one).Append('}');
                if (text[^1] == '\n') continue;
            }
            text.Append(",\"ie\":").Append(id).Append("}\n");
        }
        return Encoding.UTF8.GetBytes(text.Append(last).ToString());
    }

    private static ExportFile ReadLarge(byte[] text, bool ahead)
        => new ExportReader(new ExportReaderOptions { InternLoadedNodes = false, NumberAhead = ahead }).Read(new MemoryStream(text));

    [Theory]
    [InlineData(1, 900_000, 0)]
    [InlineData(2, 600_000, 900)]
    [InlineData(4, 1_100_000, 160)]
    public void A_second_thread_gives_the_same_words(int seed, int terms, int padding)
    {
        if (!ProcessorParts.NamesOfTerms) return;
        byte[] text = Large(seed, terms, padding);
        ExprArena alone = ReadLarge(text, false).Exprs;
        uint[] expected = PlacedNames(Kept(alone));
        Assert.Equal(alone.LoadedCount, expected.Length);
        Assert.Contains(expected, word => (word & ShapeNumbers.Named) != 0);
        Assert.True(expected.Where((word, id) => (word & ShapeNumbers.Name) != (uint)id).Count() > 1000);
        for (int i = 0; i < 3; i++)
        {
            ExprArena a = ReadLarge(text, true).Exprs;
            Assert.True(a.LoadedNodes.AsSpan().SequenceEqual(alone.LoadedNodes));
            uint[] words = PlacedNames(Kept(a));
            Assert.True(words.AsSpan(0, expected.Length).SequenceEqual(expected));
            Assert.All(words.Skip(expected.Length), word => Assert.Equal(ShapeNumbers.Named, word));
            Assert.InRange(words.Length, expected.Length, expected.Length / 8 * 9);
            Assert.Equal((long)Buffer.ByteLength(Kept(a)) - Buffer.ByteLength(Kept(alone)), a.RetainedBytes.LevelSideTableBytes - alone.RetainedBytes.LevelSideTableBytes);
        }
    }

    [Theory]
    [InlineData("{\"app\":{\"arg\":0,\"fn\":700001},\"ie\":700000}\n")]
    [InlineData("{\"bvar\":0,\"ie\":5}\n")]
    [InlineData("{\"app\":{\"arg\":0,")]
    public void A_second_thread_changes_no_diagnostic(string last)
    {
        byte[] text = Large(3, 700_000, 0, last);
        var alone = Assert.Throws<ExportFormatException>(() => ReadLarge(text, false));
        var both = Assert.Throws<ExportFormatException>(() => ReadLarge(text, true));
        Assert.Equal(alone.Message, both.Message);
        Assert.Equal(alone.Code, both.Code);
    }

    private static object? Field(object of, string name) => of.GetType().GetField(name, Hidden)!.GetValue(of);

    // Rolling back while loading lets terms be written twice, which a second reader must not see.
    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void The_second_thread_ends_before_its_storage_changes(bool rollback)
    {
        if (!ProcessorParts.NamesOfTerms) return;
        const int Terms = 3 << 18;
        var a = new ExprArena(new LevelArena(), blockShift: 18);
        a.BeginBulkLoad(Terms);
        a.NumberWhileLoading();
        object follower = Field(a, "_follower")!;
        var thread = (System.Threading.Thread)Field(follower, "_thread")!;
        Assert.True(thread.IsAlive);
        void Fill(uint count)
        {
            for (uint i = (uint)a.Count; i < count; i++)
            {
                if (i < 32) a.BVar(i);
                else a.AppendAppBulk(Nth(i % 31), Nth(i - 1 - i % 17));
            }
        }
        Fill(Terms - 5);
        if (rollback)
        {
            a.RollbackTo(new ExprArena.ArenaMark(1000, 0, 1, 0));
            Assert.False(thread.IsAlive);
            Assert.Null(Field(a, "_follower"));
            for (int i = 0; i < 1000; i++) a.App(Nth(3), Nth((uint)i % 7));
            Fill(Terms - 5);
        }
        else
        {
            // Every whole block has been reported to it.
            int whole = TermNodes.From(a.End >> (18 + TermNodes.BlockShift) << (18 + TermNodes.BlockShift));
            Assert.True(whole >= 2 << 18);
            Assert.Equal(whole, (int)Field(follower, "_complete")!);
            // It takes 2^15 terms at a time and leaves the rest for the end.
            int portions = whole / (TermNodes.Step << 15) * (TermNodes.Step << 15);
            System.Threading.SpinWait.SpinUntil(() => (int)Field(follower, "_numbered")! == portions, 60_000);
            Assert.Equal(portions, (int)Field(follower, "_numbered")!);
        }
        a.EndBulkLoad();
        Assert.False(thread.IsAlive);
        Assert.True(a.CompactLoadedBlocks());
        Assert.True(a.NumberLoadedTerms());
        Assert.Null(Field(a, "_follower"));
        Assert.True(PlacedNames(Kept(a)).AsSpan(0, a.LoadedCount).SequenceEqual(PlacedNames(ShapeNumbers.Number(a.LoadedNodes, ShapeNumbers.SlotsFor(Terms), out _))));
    }

    // A term taken back may be followed by another with its id. A term made after
    // the loaded array never had a word, so taking that back changes nothing.
    [Fact]
    public void Words_go_with_the_first_loaded_term_taken_back()
    {
        ExprArena a = Random(1, 100, 6).Load().Exprs;
        ushort[] words = Kept(a);
        ExprArena.ArenaMark all = a.Mark();
        a.App(Nth(0), Nth(1));
        a.RollbackTo(all);
        Assert.Same(words, Kept(a));
        a.RollbackTo(all with { Nodes = a.LoadedCount });
        Assert.Same(words, Kept(a));
        a.RollbackTo(all with { Nodes = a.LoadedCount - 1 });
        Assert.Empty(Kept(a));
    }

    private static ValueChecker Checker(ExportFile file)
    {
        var checker = new ValueChecker(new TypeChecker(new Env(), file.Exprs) { UseValueChecker = true }, new Env(), file.Exprs, new LevelArena());
        typeof(ValueChecker).GetMethod("SyncShapeLoaded", Hidden)!.Invoke(checker, []);
        return checker;
    }

    private static ushort[] Used(ValueChecker checker)
        => (ushort[])typeof(ValueChecker).GetField("_shapeNumbers", Hidden)!.GetValue(checker)!;

    // The words speak of one array. A checker given another must read that one's, or none.
    [Fact]
    public void A_checker_reads_the_words_of_its_own_array()
    {
        ExportFile first = Random(1, 100, 6).Load(), second = Random(2, 100, 6).Load(), small = Random(3, 100, 6).Load(1);
        ValueChecker checker = Checker(first);
        Assert.Same(Kept(first.Exprs), Used(checker));
        foreach (ExportFile next in new[] { second, small, first })
        {
            checker.RebindForNextRound(new TypeChecker(new Env(), next.Exprs) { UseValueChecker = true }, next.Exprs, new LevelArena());
            Assert.Empty(Used(checker));
            typeof(ValueChecker).GetMethod("SyncShapeLoaded", Hidden)!.Invoke(checker, []);
            Assert.Same(Kept(next.Exprs), Used(checker));
        }
    }

    // c t s (r t) has a type exactly if t and s are equal. Each pair is a term and a renamed,
    // exchanged or merged form of it, so a wrongly shared name makes a wrong proof pass.
    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void Only_equal_terms_are_accepted_as_equal(bool numbered)
    {
        var t = new Export();
        int type = t.Sort(1), b = t.Const("B"), g = t.Const("g"), h = t.Const("h"), e = t.Const("E"), r = t.Const("r"), c = t.Const("c");
        int Pis(int n, int body) { for (; n > 0; n--) body = t.Pi(b, body); return body; }
        int Lams(int n, int body) { for (; n > 0; n--) body = t.Lam(b, body); return body; }
        (string Name, int Type)[] axioms =
        [
            ("B", type), ("g", Pis(5, b)), ("h", t.Pi(Pis(1, b), b)), ("E", Pis(2, type)),
            ("r", t.Pi(b, t.App(e, t.Var(0), t.Var(0)))), ("c", Pis(2, t.Pi(t.App(e, t.Var(1), t.Var(0)), b))),
        ];
        int Term(int x, int y, int z, int lift) => t.App(h, t.Lam(b,
            t.App(g, t.Var(x + lift + 1), t.Var(y + lift + 1), t.Var(0), t.Var(z + lift + 1), t.Var(x + lift + 1))));
        int Same(int l, int m) => t.App(c, l, m, t.App(r, l));
        var cases = new List<(int Type, int Value, bool Good, string What)>();
        foreach (int binders in new[] { 4, 30, 31, 32, 33, 62, 63, 64, 65 })
            for (int code = 0; code < 27; code++)
            {
                int top = binders - 1;
                int[] at = [top, 1, 0];
                int x = at[code / 9], y = at[code / 3 % 3], z = at[code % 3];
                // The first copy lies one binder deeper than the pair, so it names both.
                int warm = t.App(h, t.Lam(b, Term(top, 1, 0, 1)));
                int body = t.App(g, warm, Same(Term(top, 1, 0, 0), Term(x, y, z, 0)), t.Var(0), t.Var(0), t.Var(0));
                cases.Add((Pis(binders, b), Lams(binders, body), (x, y, z) == (top, 1, 0), $"{binders}: {x} {y} {z}"));
            }
        ExportFile file = t.Load(numbered ? 2 : 1);
        Assert.Equal(numbered && ShapeNumbers.IsSupported, Kept(file.Exprs).Length != 0);
        var tc = new TypeChecker(new Env(), file.Exprs) { UseValueChecker = true };
        foreach (var (name, axiom) in axioms)
            tc.AddDeclaration(ConstantKind.Axiom, file.Names.FromParts(name), [], Nth(axiom), null);
        for (int round = 0; round < 2; round++)
            for (int i = 0; i < cases.Count; i++)
            {
                var (goal, value, good, what) = cases[i];
                Exception? thrown = Record.Exception(() => tc.AddDeclaration(ConstantKind.Definition,
                    file.Names.FromParts($"d{round}_{i}"), [], Nth(goal), Nth(value)));
                Assert.True(good ? thrown is null : thrown is TypeCheckException, $"{what}, good={good}: {thrown}");
            }
    }
}
