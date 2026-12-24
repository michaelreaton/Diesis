// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

#if DIESIS_V5
using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Numerics;
using System.Runtime.Intrinsics.X86;
using System.Text;
using Diesis.Load;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// Round 35: the words of the loaded terms beside a plain account of the same rules, term by term,
/// where slots are few, hashes agree in all their bits and searches end at their limit. And the
/// supports that the reader writes into the words, wherever a term comes from.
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

    private static uint Hash(params ulong[] parts)
        => (uint)parts.Aggregate(0UL, (hash, part) => Sse42.X64.Crc32(hash, part));

    // What a term consists of, by the words of its parts and the support given.
    private static ulong[] Describe(Node n, ulong[] words, uint support)
    {
        ulong own = ((ulong)support << 32) | ShapeNumbers.Name, kind = ((ulong)n.Tag | ((ulong)n.Binder << 8)) << 32;
        return n.Tag switch
        {
            ExprKind.App => [Extract(words[n.A], own), Extract(words[n.B], own)],
            ExprKind.Proj => [Extract(words[n.C], own), n.A | ((ulong)n.B << 32), kind],
            _ => [Extract(words[n.A], own), Extract(words[n.B], ((ulong)support << 33) | ShapeNumbers.Support | ShapeNumbers.Name), kind | n.C],
        };
    }

    private const uint Far = 1u << 31;

    // A body with no variable but its own adds nothing, whatever lies deep inside it.
    private static uint[] Supports(ReadOnlySpan<Node> terms)
    {
        var of = new uint[terms.Length];
        for (int id = 0; id < terms.Length; id++)
        {
            Node n = terms[id];
            uint body = n.Tag switch { ExprKind.Lam or ExprKind.ForallE => n.B, ExprKind.LetE => n.C, _ => 0 };
            uint under = terms[(int)body].LooseBVars <= 1 ? 0 : ((of[body] & ~Far) >> 1) | (of[body] & Far);
            of[id] = n.Tag switch
            {
                ExprKind.BVar => n.A < 31 ? 1u << (int)n.A : Far,
                ExprKind.App => of[n.A] | of[n.B],
                ExprKind.Lam or ExprKind.ForallE => of[n.A] | under,
                ExprKind.LetE => of[n.A] | of[n.B] | under,
                ExprKind.Proj => of[n.C],
                _ => 0,
            };
        }
        return of;
    }

    // The rules of ShapeNumbers, one after another. The slots go on 64 past the last.
    private static ulong[] Plain(ReadOnlySpan<Node> terms, int slots, out int longest, out int sameHash)
    {
        var words = new ulong[terms.Length];
        var table = new (uint Term, uint Hash)[slots + 64];
        longest = sameHash = 0;
        uint[] supports = Supports(terms);
        for (int id = 0; id < terms.Length; id++)
        {
            Node n = terms[id];
            uint support = supports[id];
            uint name = (uint)id;
            if (n.Tag == ExprKind.BVar && n.A < 31) name = ShapeNumbers.Name;
            bool found = n.Tag == ExprKind.App || (support != 0 && n.Tag is ExprKind.Lam or ExprKind.ForallE or ExprKind.Proj);
            if (found && support != 0 | n.Tag == ExprKind.App && (support & Far) == 0)
            {
                ulong[] parts = Describe(n, words, support);
                uint hash = Hash(parts);
                // The table takes a slot by its place in bytes, eight to a slot.
                int first = (int)((hash >> 3) & (uint)(slots - 1));
                for (int step = 0; step < 64; step++)
                {
                    longest = Math.Max(longest, step + 1);
                    ref (uint Term, uint Hash) slot = ref table[first + step];
                    if (slot.Term == 0)
                    {
                        slot = ((uint)id, hash);
                        break;
                    }
                    if (slot.Hash != hash) continue;
                    if (terms[(int)slot.Term].Tag == n.Tag
                        && Describe(terms[(int)slot.Term], words, supports[slot.Term]).AsSpan().SequenceEqual(parts))
                    {
                        name = slot.Term;
                        words[name] |= ShapeNumbers.Repeated;
                        break;
                    }
                    sameHash++;
                }
            }
            words[id] = ((ulong)support << 32) | name;
        }
        return words;
    }

    private static void Same(ReadOnlySpan<Node> terms, int slots, out ulong[] words, out int longest, out int sameHash)
    {
        words = Plain(terms, slots, out longest, out sameHash);
        ulong[] numbers = ShapeNumbers.Number(terms, slots);
        Assert.Equal(words.Length, numbers.Length);
        for (int id = 0; id < words.Length; id++)
            Assert.True(words[id] == numbers[id], $"{id}, {terms[id].Tag}: {words[id]:x} is expected and {numbers[id]:x} found");
    }

    private static uint Add(List<Node> terms, ExprKind kind, uint a, uint b = 0, uint c = 0, BinderInfo binder = BinderInfo.Default)
    {
        uint Of(uint part) => terms[(int)part].LooseBVars;
        uint Under(uint part) => Math.Max(Of(part), 1) - 1;
        uint loose = kind switch
        {
            ExprKind.BVar => a + 1,
            ExprKind.App => Math.Max(Of(a), Of(b)),
            ExprKind.Lam or ExprKind.ForallE => Math.Max(Of(a), Under(b)),
            ExprKind.LetE => Math.Max(Math.Max(Of(a), Of(b)), Under(c)),
            ExprKind.Proj => Of(c),
            _ => 0,
        };
        terms.Add(new Node(kind, binder, default, loose, a, b, c));
        return (uint)terms.Count - 1;
    }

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
    public void The_words_are_those_of_the_plain_rules(int seed, int width)
    {
        Node[] terms = Random(seed, 6_000, width);
        foreach (int slots in new[] { 1, 2, 64, 1024, 4096, 8192 })
        {
            Same(terms, slots, out ulong[] words, out int longest, out _);
            if (slots <= 1024) Assert.Equal(64, longest);
            foreach (ExprKind kind in new[] { ExprKind.App, ExprKind.Lam, ExprKind.ForallE, ExprKind.Proj })
                Assert.Contains(Enumerable.Range(0, words.Length),
                    id => terms[id].Tag == kind && (words[id] >> 63) == 0 && ((uint)words[id] & ShapeNumbers.Name) != (uint)id);
        }
    }

    // Copies whose supports differ share a name, and terms of one hash but other parts do not,
    // whether the search meets the other one first or on its way.
    [Theory]
    [InlineData(ExprKind.App)]
    [InlineData(ExprKind.Lam)]
    [InlineData(ExprKind.ForallE)]
    public void One_hash_is_not_one_term(ExprKind kind)
    {
        const int All = 20, Each = 14;
        var random = new Random(266);
        var terms = new List<Node>();
        Add(terms, ExprKind.Const, 1);
        Add(terms, ExprKind.Const, 2);
        for (uint i = 0; i < 31; i++) Add(terms, ExprKind.BVar, i);
        uint Over(uint head, uint set)
        {
            for (uint i = 0; i < 31; i++)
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
        uint left = Over(0, (1u << Each) - 1), right = Over(1, (1u << Each) - 1);
        // The body of a binder has the bound variable besides, so its set is one further.
        int under = kind == ExprKind.App ? 0 : 1;
        ulong[] Parts(uint f, uint a)
        {
            ulong one = ((ulong)f << 32) | left, two = ((ulong)a << (32 + under)) | right;
            return kind == ExprKind.App ? [one, two] : [one, two, (ulong)kind << 32];
        }
        var seen = new Dictionary<uint, (uint F, uint A)>();
        var pairs = new List<((uint F, uint A) One, (uint F, uint A) Two)>();
        for (int i = 0; i < 2_000_000 && pairs.Count < 12; i++)
        {
            uint free = (1u << All) - 1;
            (uint F, uint A) sets = (Without(ref free), Without(ref free));
            uint hash = Hash(Parts(sets.F, sets.A));
            if (!seen.TryAdd(hash, sets) && seen[hash] != sets) pairs.Add((seen[hash], sets));
        }
        Assert.True(pairs.Count >= 5, $"{pairs.Count} pairs");
        uint Whole((uint F, uint A) sets, int lift)
        {
            uint f = Over(0, sets.F << lift), a = Over(1, sets.A << lift + under);
            return Add(terms, kind, f, a);
        }
        var made = pairs.Select(p => (Whole(p.One, 0), Whole(p.Two, 0), Whole(p.One, 3), Whole(p.Two, 3))).ToList();
        Node[] file = [.. terms];
        foreach (int slots in new[] { 1 << 16, 1 << 10 })
        {
            Same(file, slots, out ulong[] words, out _, out int sameHash);
            if (slots == 1 << 10) continue;
            Assert.True(sameHash >= pairs.Count, $"{sameHash}");
            foreach (var (one, two, oneCopy, twoCopy) in made)
            {
                uint Name(uint id) => (uint)words[id] & ShapeNumbers.Name;
                Assert.Equal(one, Name(one));
                Assert.Equal(two, Name(two));
                Assert.Equal(one, Name(oneCopy));
                Assert.Equal(two, Name(twoCopy));
            }
        }
    }

    private const int Block = 1 << 18;

    // A file in which many bodies hide variables past the thirtieth under binders of their own,
    // with every kind of term and binder, and with names, constants and declarations between them.
    private static byte[] Text(int seed, int terms, bool stated)
    {
        var random = new Random(seed);
        var text = new StringBuilder(terms * 50);
        text.Append(ProfileFixtures.Header).Append("\n{\"il\":1,\"succ\":0}\n");
        text.Append("{\"in\":1,\"str\":{\"pre\":0,\"str\":\"g\"}}\n{\"in\":2,\"str\":{\"pre\":0,\"str\":\"x\"}}\n");
        const int Leaves = 48;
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
                1 => $$$"""{"bvar":{{{random.Next(50)}}},"ie":{{{id}}}}""",
                2 or 3 => $$$"""{"ie":{{{id}}},"letE":{"body":{{{near}}},"name":2,"nondep":false,"type":{{{leaf}}},"value":0}}""",
                4 or 5 => $$$"""{"ie":{{{id}}},"proj":{"idx":0,"struct":{{{near}}},"typeName":1}}""",
                < 12 => $$$"""{"ie":{{{id}}},"lam":{"binderInfo":"{{{info}}}","body":{{{near}}},"name":2,"type":{{{leaf}}}}}""",
                < 18 => $$$"""{"forallE":{"binderInfo":"{{{info}}}","body":{{{near}}},"name":2,"type":{{{leaf}}}},"ie":{{{id}}}}""",
                _ => $$$"""{"app":{"arg":{{{leaf}}},"fn":{{{near}}}},"ie":{{{id}}}}""",
            };
            if (chain == 0 && id > Leaves && random.Next(150) == 0) chain = 44 + random.Next(6);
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

    private static void SameSupports(uint[] expected, ExprArena a)
    {
        for (int id = 0; id < expected.Length; id++)
        {
            uint found = a.SupportMask(new ExprId((uint)id));
            // The text is long in the making, for so many.
            if (expected[id] != found) Assert.Fail($"{id}, {a[new ExprId((uint)id)].Tag}: {expected[id]:x} is expected and {found:x} found");
        }
    }

    [Theory]
    [InlineData(1, 2 * Block + 40_000, true)]
    [InlineData(2, 2 * Block + 40_000, false)]
    [InlineData(3, 3 * Block, true)]
    [InlineData(4, 3 * Block - 1, true)]
    public void The_words_have_the_supports_of_all_terms(int seed, int terms, bool stated)
    {
        byte[] text = Text(seed, terms, stated);
        ExprArena general = Read(text, ahead: false, plain: false);
        Node[] nodes = [.. Enumerable.Range(0, terms).Select(id => general[new ExprId((uint)id)])];
        uint[] supports = Supports(nodes);
        // Closed, or with its own variable only, over one that is past the thirtieth.
        Assert.True(Enumerable.Range(0, terms).Count(id => nodes[id].Tag == ExprKind.Lam && nodes[id].LooseBVars == 0) > 100);
        Assert.True(supports.Count(s => s >= Far) > 1000);
        SameSupports(supports, general);
        foreach (bool ahead in new[] { false, true, true })
        {
            ExprArena a = Read(text, ahead);
            Assert.Equal(terms, a.Count);
            for (int id = 0; id < terms; id++)
                if (!nodes[id].Equals(a[new ExprId((uint)id)])) Assert.Fail($"{id} is another term");
            SameSupports(supports, a);
            ReadOnlySpan<Node> loaded = a.LoadedNodes;
            Assert.True(loaded.Length >= 2 * Block);
            ulong[] words = a.LoadedShapes, plain = Plain(loaded, ShapeNumbers.SlotsFor(terms), out _, out _);
            for (int id = 0; id < plain.Length; id++)
                if (plain[id] != words[id]) Assert.Fail($"{id}, {loaded[id].Tag}: {plain[id]:x} is expected and {words[id]:x} found");
            for (int id = plain.Length; id < words.Length; id++) Assert.Equal(ShapeNumbers.Unknown, words[id]);
        }
    }

    // The masks must be right at every step, whatever has been done with the words by then.
    [Theory]
    [InlineData(3, false, 0, false)]
    [InlineData(3, true, 0, false)]
    [InlineData(3, false, 5000, false)]
    [InlineData(3, true, 5000, true)]
    [InlineData(6, true, Block + 77, false)]
    [InlineData(6, false, Block + 9, true)]
    public void Supports_are_known_before_and_without_the_names(int blocks, bool ahead, int back, bool longer)
    {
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
                var near = new ExprId(id < 50 ? 0 : id - 1 - (uint)random.Next(40));
                var leaf = new ExprId((uint)random.Next((int)Math.Min(Math.Max(id, 1), 45)));
                if (id < 45) a.BVar(id);
                else if (random.Next(5) == 0) a.AppendBinderBulk(ExprKind.Lam, BinderInfo.Default, new NameId(1), leaf, near);
                else a.AppendAppBulk(near, leaf);
                expected.Add(a[new ExprId(id)]);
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
            var near = new ExprId(id < 50 ? 0 : id < parts + 41 ? (uint)random.Next(45) : id - 1 - (uint)random.Next(40));
            var leaf = new ExprId((uint)random.Next((int)Math.Min(Math.Max(id, 1), 45)));
            if (id < 45) a.BVar(id);
            else if (random.Next(5) == 0) a.AppendBinderBulk(ExprKind.Lam, BinderInfo.Default, new NameId(1), leaf, near);
            else a.AppendAppBulk(near, leaf);
            entered.Add(a[new ExprId(id)]);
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
        const int Terms = 2 * Block + 5000;
        var a = new ExprArena(new LevelArena(), blockShift: 18);
        a.BeginBulkLoad(3 * Block);
        if (ahead) a.NumberWhileLoading();
        var entered = new List<Node>();
        Enter(a, entered, Terms, 0, seed: 1);
        Assert.Equal(3 * Block, a.BulkMaskWords(Terms).Length);
        SameSupports(Supports([.. entered]), a);
        a.CommitBulk(Terms - back);
        entered.RemoveRange(Terms - back, back);
        SameSupports(Supports([.. entered]), a);
        Enter(a, entered, Terms, 0, seed: 2);
        ulong[] words = a.BulkMaskWords(Terms);
        uint[] supports = Supports([.. entered]);
        for (int id = 0; id < Terms; id++)
            if (supports[id] != (uint)(words[id] >> 32)) Assert.Fail($"{id}: {supports[id]:x} is expected and {words[id] >> 32:x} found");
        SameSupports(supports, a);
        a.EndBulkLoad();
        Assert.True(a.CompactLoadedBlocks());
        SameSupports(supports, a);
        // Too few terms are left in whole blocks for names below two of them.
        Assert.True(a.NumberLoadedTerms());
        SameSupports(supports, a);
        ulong[] plain = Plain(a.LoadedNodes, ShapeNumbers.SlotsFor(3 * Block), out _, out _);
        Assert.True(plain.AsSpan().SequenceEqual(a.LoadedShapes.AsSpan(0, plain.Length)));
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
        Node[] storage = a.GetBulkCursor().Contiguous!;
        var random = new Random(3);
        for (uint id = First; id < From; id++)
        {
            uint Part() => random.Next(3) switch { 0 => id, 1 => (uint)random.NextInt64(id, 1L << 32), _ => uint.MaxValue };
            uint early = (uint)random.Next((int)id);
            storage[id] = (id % 5) switch
            {
                0 => new Node(ExprKind.App, BinderInfo.Default, default, 40, Part(), early, 0),
                1 => new Node(ExprKind.Lam, BinderInfo.Default, default, 40, early, Part(), 0),
                2 => new Node(ExprKind.ForallE, BinderInfo.Default, default, 0, Part(), Part(), 0),
                3 => new Node(ExprKind.LetE, BinderInfo.Default, default, 40, early, early, Part()),
                _ => new Node(ExprKind.Proj, BinderInfo.Default, default, 40, 0, 0, Part()),
            };
            entered.Add(new Node(ExprKind.Const, BinderInfo.Default, default, 0, 1, 0, 0));
        }
        a.CommitBulk(From);
        Enter(a, entered, From + 5000, From, seed: 2);
        uint[] supports = Supports([.. entered]);
        ulong[] words = a.BulkMaskWords(a.Count);
        for (int id = 0; id < a.Count; id++)
        {
            uint expected = id is >= First and < From ? Far : supports[id];
            if (expected != (uint)(words[id] >> 32)) Assert.Fail($"{id}: {expected:x} is expected and {words[id] >> 32:x} found");
            if (id is < First or >= From) Assert.Equal(expected, a.SupportMask(new ExprId((uint)id)));
        }
    }
}
#endif
