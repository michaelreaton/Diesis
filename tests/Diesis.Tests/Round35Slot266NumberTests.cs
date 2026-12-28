// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

#if DIESIS_V5
using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Numerics;
using System.Text;
using Diesis.Load;
using Xunit;
using static Diesis.Tests.TermArrays;

namespace Diesis.Tests;

/// <summary>
/// The numbers of the loaded terms beside a plain account of the same rules, term by term,
/// where places are few, terms share their parts and searches end at their limit. And the
/// variables that the reader writes into the terms, wherever a term comes from.
/// </summary>
public sealed class Round35Slot266NumberTests
{
    private static ulong Extract(ulong value, ulong mask)
    {
        ulong result = 0;
        for (int from = 0, to = 0; from < 64; from++)
            if ((mask >> from & 1) != 0) result |= (value >> from & 1) << to++;
        return result;
    }

    private const ulong Far = PlainNodes.Far;

    // A body with no variable but its own adds nothing, whatever lies deep inside it.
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

    // The rules of ShapeNumbers for the terms that read near variables only, one after another. Applications
    // have two places for each slot, and the other kinds one for two slots. A projection looks at 64
    // of them. The others of a block may together look at 64 times as many as it has terms, not
    // counting the first place of each. The words of the far terms are taken as they were found: the
    // name of such a body says where its binder is looked for.
    private static uint[] Plain(ReadOnlySpan<Node> terms, int slots, uint[] found, out int longest, out int otherRanks)
    {
        const uint Stride = 0x2545F49;
        const int Block = 1 << 15;
        var numbers = new uint[terms.Length];
        uint[] ofApps = new uint[Math.Max(2 * slots, 2)], ofOthers = new uint[Math.Max(slots / 2, 2)];
        int left = 0;
        longest = otherRanks = 0;
        ulong[] supports = Supports(terms);
        for (int id = 0; id < terms.Length; id++)
        {
            if (id % Block == 0) left = 64 * Block;
            Node n = terms[id];
            ulong support = supports[id];
            numbers[id] = (uint)id;
            if ((support & Far) != 0) continue;
            if (n.Tag == ExprKind.BVar) numbers[id] = ShapeNumbers.BareVar;
            // The place comes from the numbers that the names stand for.
            uint Word(uint part) => (supports[part] >= Far ? found[part] : numbers[part]) & ShapeNumbers.Name;
            uint Name(uint part) => supports[part] >= Far || Word(part) == ShapeNumbers.BareVar ? Word(part) : Word(part) * TermNodes.Step;
            uint first;
            // A closed term keeps its own name, also where a file has it twice.
            if (support == 0) continue;
            if (n.Tag == ExprKind.App) first = Name(n.A) + Name(n.B) * 8;
            else if (n.Tag is ExprKind.Lam or ExprKind.ForallE) first = Name(n.B) + Name(n.A) * 8;
            else if (n.Tag == ExprKind.Proj) first = Name(n.C) + (n.A + n.B) * 8;
            else continue;
            uint[] places = n.Tag == ExprKind.App ? ofApps : ofOthers;
            uint last = (uint)places.Length - 1;
            // The parts by their names, and by the ranks of their variables.
            (uint, uint, uint, uint) Parts(Node n) => n.Tag switch
            {
                ExprKind.App => ((uint)n.Tag, 0, Word(n.A), Word(n.B)),
                ExprKind.Proj => ((uint)n.Tag, n.A, Word(n.C), n.B),
                _ => ((uint)n.Tag, (uint)n.Binder, Word(n.A), Word(n.B)),
            };
            static (ulong, ulong) Ranks(Node n, ulong own, ulong[] supports) => n.Tag switch
            {
                ExprKind.App => (Extract(supports[n.A], own), Extract(supports[n.B], own)),
                ExprKind.Proj => (Extract(supports[n.C], own), 0),
                _ => (Extract(supports[n.A], own), Extract(supports[n.B], own * 2 + 1)),
            };
            uint at = first & last;
            for (int step = 0; ; step++, at = (at + Stride) & last)
            {
                if (step != 0 && (n.Tag == ExprKind.Proj ? step >= 64 : --left < 0)) break;
                uint term = places[at];
                if (term == 0)
                {
                    places[at] = (uint)id;
                    break;
                }
                longest = Math.Max(longest, step + 1);
                Node known = terms[(int)term];
                // Only these kinds take places, so each has parts.
                if (Parts(known) != Parts(n)) continue;
                // A binder that hides a far body has its own name: that of the body may claim nothing.
                if (n.Tag is ExprKind.Lam or ExprKind.ForallE && supports[n.B] >= Far) break;
                if (Ranks(known, supports[term], supports) != Ranks(n, support, supports))
                {
                    otherRanks++;
                    continue;
                }
                numbers[term] |= ShapeNumbers.Repeated;
                numbers[id] = term;
                break;
            }
        }
        return numbers;
    }

    private static void Same(ReadOnlySpan<Node> terms, int slots, out uint[] expected, out int longest, out int otherRanks)
    {
        uint[] numbers = Number(terms, slots, out ShapeNumbers.WideNames wide);
        expected = Plain(terms, slots, numbers, out longest, out otherRanks);
        numbers = new WideWords(terms).Near(numbers, wide);
        Assert.Equal(expected.Length, numbers.Length);
        for (int id = 0; id < numbers.Length; id++)
            Assert.True(expected[id] == numbers[id], $"{id}, {terms[id].Tag}: {expected[id]:x} is expected and {numbers[id]:x} found");
    }

    private static uint Add(List<Node> terms, ExprKind kind, uint a, uint b = 0, uint c = 0, BinderInfo binder = BinderInfo.Default)
        => PlainNodes.Add(terms, kind, a, b, c, binder);

    // Terms of every kind, near one another, so that copies and near copies are common.
    private static Node[] Random(int seed, int count, int width)
    {
        var random = new Random(seed);
        var terms = new List<Node>();
        Add(terms, ExprKind.Const, 1);
        Add(terms, ExprKind.Const, 2);
        Add(terms, ExprKind.Sort, 1);
        Add(terms, ExprKind.FVar, 0);
        for (uint i = 0; i < width; i++) Add(terms, ExprKind.BVar, i);
        uint few = (uint)terms.Count;
        while (terms.Count < count)
        {
            uint Any() => (uint)(random.Next(3) == 0 ? terms.Count - 1 - random.Next(Math.Min(terms.Count, 60)) : random.Next((int)few));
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

    [Theory]
    [InlineData(1, 6)]
    [InlineData(2, 14)]
    [InlineData(3, 31)]
    [InlineData(4, 40)]
    [InlineData(5, 63)]
    [InlineData(6, 72)]
    public void The_words_are_those_of_the_plain_rules(int seed, int width)
    {
        if (!ProcessorParts.NamesOfTerms) return;
        Node[] terms = Random(seed, 6_000, width);
        foreach (int slots in new[] { 1, 2, 64, 1024, 4096, 8192 })
        {
            Same(terms, slots, out uint[] numbers, out int longest, out _);
            if (slots <= 1024) Assert.True(longest >= Math.Min(64, 2 * slots), $"{longest} places in a row");
            foreach (ExprKind kind in new[] { ExprKind.App, ExprKind.Lam, ExprKind.ForallE, ExprKind.Proj })
                Assert.True(slots < 64 || Enumerable.Range(0, numbers.Length).Any(id => terms[id].Tag == kind && (numbers[id] & ShapeNumbers.Name) != (uint)id));
        }
    }

    // Copies whose variables differ share a name, and terms of the same two parts whose variables overlap
    // in another way do not, whether the search meets the other one first or on its way. All of them are
    // looked for in one place.
    [Theory]
    [InlineData(ExprKind.App)]
    [InlineData(ExprKind.Lam)]
    [InlineData(ExprKind.ForallE)]
    public void The_same_parts_are_not_one_term(ExprKind kind)
    {
        if (!ProcessorParts.NamesOfTerms) return;
        const int All = 20, Each = 14;
        var random = new Random(266);
        var terms = new List<Node>();
        Add(terms, ExprKind.Const, 1);
        Add(terms, ExprKind.Const, 2);
        for (uint i = 0; i < 63; i++) Add(terms, ExprKind.BVar, i);
        uint Over(uint head, ulong set)
        {
            for (uint i = 0; i < 63; i++)
            {
                if ((set >> (int)i & 1) == 0) continue;
                head = Add(terms, ExprKind.App, head, i + 2);
            }
            return head;
        }
        // All but some variables, none of which was left out before.
        uint Without(ref uint left)
        {
            uint before = left;
            while (BitOperations.PopCount(before ^ left) < All - Each) left &= ~(1u << random.Next(All));
            return ((1u << All) - 1) & ~(before ^ left);
        }
        // The body of a binder has the bound variable besides, so its set is one further.
        int under = kind == ExprKind.App ? 0 : 1;
        var pairs = new HashSet<(uint F, uint A)>();
        while (pairs.Count < 40)
        {
            uint free = (1u << All) - 1;
            pairs.Add((Without(ref free), Without(ref free)));
        }
        uint Whole((uint F, uint A) sets, int lift)
        {
            uint f = Over(0, (ulong)sets.F << lift), a = Over(1, (ulong)sets.A << lift + under);
            return Add(terms, kind, f, a);
        }
        var made = pairs.Select(p => (Whole(p, 0), Whole(p, 3), Whole(p, 41))).ToList();
        Node[] file = [.. terms];
        foreach (int slots in new[] { 1 << 16, 1 << 10 })
        {
            Same(file, slots, out uint[] numbers, out _, out int otherRanks);
            Assert.True(otherRanks >= pairs.Count, $"{otherRanks}");
            if (slots == 1 << 10) continue;
            foreach (var (one, near, far) in made)
            {
                uint Name(uint id) => numbers[id] & ShapeNumbers.Name;
                Assert.Equal(one, Name(one));
                Assert.Equal(one, Name(near));
                Assert.Equal(one, Name(far));
            }
        }
    }

    private const int Block = 1 << 18;

    // A file in which many bodies hide variables past the 63rd under binders of their own,
    // with every kind of term and binder, and with names, constants and declarations between them.
    private static byte[] Text(int seed, int terms, bool stated)
    {
        var random = new Random(seed);
        var text = new StringBuilder(terms * 50);
        text.Append(ProfileFixtures.Header).Append("\n{\"il\":1,\"succ\":0}\n");
        text.Append("{\"in\":1,\"str\":{\"pre\":0,\"str\":\"g\"}}\n{\"in\":2,\"str\":{\"pre\":0,\"str\":\"x\"}}\n");
        const int Leaves = 80;
        int names = 2, chain = 0, last = 0;
        string[] binders = ["default", "default", "default", "implicit", "instImplicit", "strictImplicit"];
        for (int id = 0; id < terms; id++)
        {
            int near = id < 2 ? 0 : id - 1 - random.Next(Math.Min(id, 40));
            int leaf = random.Next(Math.Min(Math.Max(id, 1), Leaves));
            string info = binders[random.Next(binders.Length)];
            string line;
            if (id == 0) line = """{"const":{"name":1,"us":[]},"ie":0}""";
            else if (id < Leaves) line = $$$"""{"bvar":{{{id - 1}}},"ie":{{{id}}}}""";
            else if (chain > 0)
            {
                // The type is closed, so that in the end only what is deep inside is loose.
                chain--;
                line = chain % 3 == 0
                    ? $$$"""{"forallE":{"binderInfo":"{{{info}}}","body":{{{last}}},"name":2,"type":0},"ie":{{{id}}}}"""
                    : $$$"""{"ie":{{{id}}},"lam":{"binderInfo":"{{{info}}}","body":{{{last}}},"name":2,"type":0}}""";
            }
            else line = random.Next(40) switch
            {
                0 => $$$"""{"const":{"name":1,"us":[]},"ie":{{{id}}}}""",
                1 => $$$"""{"bvar":{{{random.Next(82)}}},"ie":{{{id}}}}""",
                2 or 3 => $$$"""{"ie":{{{id}}},"letE":{"body":{{{near}}},"name":2,"nondep":false,"type":{{{leaf}}},"value":0}}""",
                4 or 5 => $$$"""{"ie":{{{id}}},"proj":{"idx":0,"struct":{{{near}}},"typeName":1}}""",
                < 12 => $$$"""{"ie":{{{id}}},"lam":{"binderInfo":"{{{info}}}","body":{{{near}}},"name":2,"type":{{{leaf}}}}}""",
                < 18 => $$$"""{"forallE":{"binderInfo":"{{{info}}}","body":{{{near}}},"name":2,"type":{{{leaf}}}},"ie":{{{id}}}}""",
                _ => $$$"""{"app":{"arg":{{{leaf}}},"fn":{{{near}}}},"ie":{{{id}}}}""",
            };
            if (chain == 0 && id > Leaves && random.Next(150) == 0) chain = 76 + random.Next(6);
            last = id;
            text.Append(line).Append('\n');
            if (random.Next(400) == 0) text.Append("{\"in\":").Append(++names).Append(",\"str\":{\"pre\":0,\"str\":\"n").Append(names).Append("\"}}\n");
        }
        // Without the last terms near the end the storage is made for a guess.
        if (!stated)
            for (int i = 0; i < 4000; i++)
                text.Append("{\"in\":").Append(++names).Append(",\"str\":{\"pre\":0,\"str\":\"tail").Append(names).Append("\"}}\n");
        return Encoding.UTF8.GetBytes(text.ToString());
    }

    private static ExprArena Read(byte[] text, bool ahead, bool plain = true)
        => new ExportReader(new ExportReaderOptions { InternLoadedNodes = false, NumberAhead = ahead, ReadPlainRecords = plain, DecodeAhead = false })
            .Read(new MemoryStream(text)).Exprs;

    private static void SameSupports(ulong[] expected, ExprArena a)
    {
        for (int id = 0; id < expected.Length; id++)
        {
            ref readonly Node term = ref a[Nth(id)];
            uint mask = ((uint)expected[id] & 0x7FFF_FFFFu) | (expected[id] >> 31 != 0 ? ExprArena.SupportWideBit : 0);
            // The text is long in the making, for so many.
            if (expected[id] != term.Reads) Assert.Fail($"{id}, {term.Tag}: {expected[id]:x} is expected and {term.Reads:x} found");
            if (mask != a.SupportMask(Nth(id))) Assert.Fail($"{id}, {term.Tag}: {mask:x} is expected and {a.SupportMask(Nth(id)):x} found");
        }
    }

    [Theory]
    [InlineData(1, 2 * Block + 40_000, true)]
    [InlineData(2, 2 * Block + 40_000, false)]
    [InlineData(3, 3 * Block, true)]
    [InlineData(4, 3 * Block - 1, true)]
    public void The_words_have_the_supports_of_all_terms(int seed, int terms, bool stated)
    {
        if (!ProcessorParts.NamesOfTerms) return;
        byte[] text = Text(seed, terms, stated);
        ExprArena general = Read(text, ahead: false, plain: false);
        Node[] nodes = [.. Enumerable.Range(0, terms).Select(id => general.PlacedTerm(Nth(id)))];
        ulong[] supports = Supports(nodes);
        // Closed, or with its own variable only, over one that is past the 63rd.
        Assert.True(Enumerable.Range(0, terms).Count(id => nodes[id].Tag == ExprKind.Lam && nodes[id].LooseBVars == 0) > 100);
        Assert.True(supports.Count(s => s >= Far) > 1000);
        SameSupports(supports, general);
        WideWords? reference = null;
        foreach (bool ahead in new[] { false, true, true })
        {
            ExprArena a = Read(text, ahead);
            Assert.Equal(terms, a.Count);
            for (int id = 0; id < terms; id++)
                if (!nodes[id].Equals(a.PlacedTerm(Nth(id)))) Assert.Fail($"{id} is another term");
            SameSupports(supports, a);
            ReadOnlySpan<Node> loaded = a.PlacedTerms();
            Assert.True(loaded.Length >= 2 * Block);
            uint[] numbers = a.PlacedShapes(), plain = Plain(loaded, ShapeNumbers.SlotsFor(terms), numbers, out _, out _);
            reference ??= new WideWords(loaded);
            uint[] near = reference.Near(numbers, a.PlacedWideShapes());
            Assert.True(reference.Copies > 1000, $"{reference.Copies} copies");
            for (int id = 0; id < plain.Length; id++)
                if (plain[id] != near[id]) Assert.Fail($"{id}, {loaded[id].Tag}: {plain[id]:x} is expected and {near[id]:x} found");
            for (int id = plain.Length; id < numbers.Length; id++) Assert.Equal(ShapeNumbers.Named, numbers[id]);
        }
    }

    // The variables must be right at every step, whatever has been done with the numbers by then.
    [Theory]
    [InlineData(3, false, 0, false)]
    [InlineData(3, true, 0, false)]
    [InlineData(3, false, 5000, false)]
    [InlineData(3, true, 5000, true)]
    [InlineData(6, true, Block + 77, false)]
    [InlineData(6, false, Block + 9, true)]
    public void Supports_are_known_before_and_without_the_names(int blocks, bool ahead, int back, bool longer)
    {
        if (!ProcessorParts.NamesOfTerms) return;
        int terms = blocks * Block;
        var a = new ExprArena(new LevelArena(), blockShift: 18);
        a.BeginBulkLoad(terms);
        if (ahead) a.NumberWhileLoading();
        var expected = new List<Node>();
        void Fill(int count, int seed)
        {
            var random = new Random(seed);
            while (a.Count < count)
            {
                uint id = (uint)a.Count;
                var near = Nth(id < 80 ? 0 : id - 1 - (uint)random.Next(40));
                var leaf = Nth((uint)random.Next((int)Math.Min(Math.Max(id, 1), 75)));
                if (id < 75) a.BVar(id);
                else if (random.Next(5) == 0) a.AppendBinderBulk(ExprKind.Lam, BinderInfo.Default, new NameId(1), leaf, near);
                else a.AppendAppBulk(near, leaf);
                expected.Add(a.PlacedTerm(Nth(id)));
            }
        }
        void Check() => SameSupports(Supports([.. expected]), a);
        Fill(terms - 5000, 1);
        Check();
        if (back != 0)
        {
            int keep = terms - 5000 - back;
            a.RollbackTo(new ExprArena.ArenaMark(keep, 0, 1, 0));
            expected.RemoveRange(keep, expected.Count - keep);
            Check();
        }
        Fill(longer ? terms + 3000 : terms - 100, 2);
        Check();
        a.EndBulkLoad();
        Check();
        Assert.True(a.CompactLoadedBlocks());
        Check();
        Assert.Empty(a.LoadedShapes);
        ExprArena.ArenaMark all = a.Mark();
        a.Freeze();
        ExprArena fork = a.Fork(a.Levels.Fork());
        SameSupports(Supports([.. expected]), fork);
        a.Thaw();
        Assert.True(a.NumberLoadedTerms());
        Check();
        a.RollbackTo(all with { Nodes = Block + 11 });
        expected.RemoveRange(Block + 11, expected.Count - Block - 11);
        Check();
    }

    // Terms with many far variables, onto those that are there, whose parts are the first ones or
    // not before the id given.
    private static void Enter(ExprArena a, List<Node> entered, int count, int parts, int seed)
    {
        var random = new Random(seed);
        while (a.Count < count)
        {
            uint id = (uint)a.Count;
            var near = Nth(id < 80 ? 0 : id < parts + 41 ? (uint)random.Next(75) : id - 1 - (uint)random.Next(40));
            var leaf = Nth((uint)random.Next((int)Math.Min(Math.Max(id, 1), 75)));
            if (id < 75) a.BVar(id);
            else if (random.Next(5) == 0) a.AppendBinderBulk(ExprKind.Lam, BinderInfo.Default, new NameId(1), leaf, near);
            else a.AppendAppBulk(near, leaf);
            entered.Add(a.PlacedTerm(Nth(id)));
        }
    }

    // The count of a load can be put back without a rollback, and other terms entered there.
    [Theory]
    [InlineData(false, 3000)]
    [InlineData(true, 3000)]
    [InlineData(false, Block + 3000)]
    [InlineData(true, Block + 3000)]
    public void Masks_are_forgotten_where_the_count_goes_down(bool ahead, int back)
    {
        if (!ProcessorParts.NamesOfTerms) return;
        const int Terms = 2 * Block + 5000;
        var a = new ExprArena(new LevelArena(), blockShift: 18);
        a.BeginBulkLoad(3 * Block);
        if (ahead) a.NumberWhileLoading();
        var entered = new List<Node>();
        Enter(a, entered, Terms, 0, seed: 1);
        SameSupports(Supports([.. entered]), a);
        a.CommitBulk(Terms - back);
        entered.RemoveRange(Terms - back, back);
        SameSupports(Supports([.. entered]), a);
        Enter(a, entered, Terms, 0, seed: 2);
        ulong[] supports = Supports([.. entered]);
        SameSupports(supports, a);
        a.EndBulkLoad();
        Assert.True(a.CompactLoadedBlocks());
        SameSupports(supports, a);
        // Too few terms are left in whole blocks for names below two of them.
        Assert.True(a.NumberLoadedTerms());
        SameSupports(supports, a);
        uint[] plain = Plain(a.PlacedTerms(), ShapeNumbers.SlotsFor(3 * Block), a.PlacedShapes(), out _, out _);
        Assert.True(plain.AsSpan().SequenceEqual(new WideWords(a.PlacedTerms()).Near(a.PlacedShapes(), a.PlacedWideShapes())));
    }

    // The storage is not cleared, so what lies where no term was entered can be anything.
    [Fact]
    public void What_was_not_entered_is_not_taken_for_a_term()
    {
        const int First = 2000, From = Block + 9;
        var a = new ExprArena(new LevelArena(), blockShift: 18);
        a.BeginBulkLoad(3 * Block);
        var entered = new List<Node>();
        Enter(a, entered, First, 0, seed: 1);
        TermUnit[] storage = a.GetBulkCursor().Contiguous!;
        var random = new Random(3);
        for (uint id = First; id < From; id++)
        {
            uint Part() => random.Next(3) switch { 0 => Nth(id).Value, 1 => (uint)random.NextInt64(Nth(id).Value, 1L << 32), _ => uint.MaxValue };
            uint early = Nth(random.Next((int)id)).Value;
            TermNodes.At(storage, Nth(id).Value) = (id % 5) switch
            {
                0 => new Node(ExprKind.App, BinderInfo.Default, default, 40, ~0UL, Part(), early, 0),
                1 => new Node(ExprKind.Lam, BinderInfo.Default, default, 40, ~0UL, early, Part(), 0),
                2 => new Node(ExprKind.ForallE, BinderInfo.Default, default, 0, 0, Part(), Part(), 0),
                3 => new Node(ExprKind.LetE, BinderInfo.Default, default, 40, ~0UL, early, early, Part()),
                _ => new Node(ExprKind.Proj, BinderInfo.Default, default, 40, ~0UL, 0, 0, Part()),
            };
            entered.Add(PlainNodes.Leaf(ExprKind.Const, 1));
        }
        a.CommitBulk(From);
        Enter(a, entered, From + 5000, From, seed: 2);
        ulong[] supports = Supports([.. entered]);
        for (int id = 0; id < a.Count; id++)
            if (id is < First or >= From) Assert.Equal(supports[id], a[Nth(id)].Reads);
    }
}
#endif
