// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Globalization;
using System.IO;
using System.Reflection;
using System.Text;
using Diesis.Load;
using Xunit;
using static Diesis.Tests.TermArrays;

namespace Diesis.Tests;

/// <summary>
/// Round 31: the table of shapes loses no class while its pool lasts, and the memo holds every
/// kind of part. Two terms may share a representative only if they are copies, so these tests set
/// the answer beside a slow reference and force the hashes to agree.
/// </summary>
public sealed class Round31ShapeTableTests
{
    private const BindingFlags Hidden = BindingFlags.Instance | BindingFlags.Static | BindingFlags.NonPublic;

    private static FieldInfo Field(string name)
        => typeof(ValueChecker).GetField(name, Hidden) ?? throw new MissingFieldException(name);

    private static object? Call(ValueChecker checker, string name, params object[] args)
        => (typeof(ValueChecker).GetMethod(name, Hidden) ?? throw new MissingMethodException(name)).Invoke(checker, args);

    // Terms of an export, each beside its structure for the reference.
    private sealed class Terms
    {
        internal sealed record Term(int Id, char Kind, int Index, Term[] Parts, int Loose);

        private readonly List<string> _lines = [ProfileFixtures.Header, """{"il":1,"succ":0}"""];
        private readonly Dictionary<string, Term> _terms = [];
        private int _names, _exprs;

        internal int Name(string text)
        {
            _lines.Add($$$"""{"in":{{{++_names}}},"str":{"pre":0,"str":"{{{text}}}"}}""");
            return _names;
        }

        private Term Make(string body, char kind, int index, int loose, params Term[] parts)
        {
            if (_terms.TryGetValue(body, out Term? known)) return known;
            var made = new Term(_exprs++, kind, index, parts, loose);
            _lines.Add(body.Replace("@", made.Id.ToString(CultureInfo.InvariantCulture), StringComparison.Ordinal));
            _terms.Add(body, made);
            return made;
        }

        internal Term Const(int name) => Make($$$"""{"const":{"name":{{{name}}},"us":[]},"ie":@}""", 'c', name, 0);
        internal Term Var(int i) => Make($$$"""{"bvar":{{{i}}},"ie":@}""", 'v', i, i + 1);
        internal Term App(Term f, Term a)
            => Make($$$"""{"app":{"arg":{{{a.Id}}},"fn":{{{f.Id}}}},"ie":@}""", 'a', 0, Math.Max(f.Loose, a.Loose), f, a);
        internal Term Proj(int name, int field, Term e)
            => Make($$$"""{"ie":@,"proj":{"idx":{{{field}}},"struct":{{{e.Id}}},"typeName":{{{name}}}}}""", 'p', field, e.Loose, e);
        internal Term Lam(int x, Term d, Term b)
            => Make($$$"""{"ie":@,"lam":{"binderInfo":"default","body":{{{b.Id}}},"name":{{{x}}},"type":{{{d.Id}}}}}""", 'l', x, Math.Max(d.Loose, b.Loose - 1), d, b);
        internal Term Pi(int x, Term d, Term b)
            => Make($$$"""{"forallE":{"binderInfo":"default","body":{{{b.Id}}},"name":{{{x}}},"type":{{{d.Id}}}},"ie":@}""", 'f', x, Math.Max(d.Loose, b.Loose - 1), d, b);

        internal ExportFile Load()
        {
            var text = new StringBuilder();
            foreach (string line in _lines) text.Append(line).Append('\n');
            for (int i = 0; i < 1 << 18; i++) text.Append("{\"bvar\":0,\"ie\":").Append(_exprs++).Append("}\n");
            return new ExportReader(new ExportReaderOptions { InternLoadedNodes = false, DecodeAhead = false })
                .Read(new MemoryStream(Encoding.UTF8.GetBytes(text.ToString())));
        }

        // The term with each loose variable written as its rank among all of
        // them. Two terms are copies exactly if these texts agree.
        internal static string Reference(Term t)
        {
            var loose = new SortedSet<int>();
            Collect(t, 0, loose);
            var rank = new Dictionary<int, int>();
            foreach (int v in loose) rank.Add(v, rank.Count);
            var text = new StringBuilder();
            Write(t, 0, rank, text);
            return text.ToString();
        }

        private static void Collect(Term t, int depth, SortedSet<int> into)
        {
            if (t.Loose <= depth) return;
            if (t.Kind == 'v') into.Add(t.Index - depth);
            for (int i = 0; i < t.Parts.Length; i++) Collect(t.Parts[i], depth + (t.Kind is 'l' or 'f' ? i : 0), into);
        }

        private static void Write(Term t, int depth, Dictionary<int, int> rank, StringBuilder text)
        {
            text.Append(t.Kind);
            if (t.Kind == 'v') text.Append(t.Index < depth ? 'b' : 'r').Append(t.Index < depth ? t.Index : rank[t.Index - depth]);
            // The name of a binder is no part of what it means.
            else if (t.Kind is not ('l' or 'f')) text.Append(t.Index);
            text.Append('(');
            for (int i = 0; i < t.Parts.Length; i++) Write(t.Parts[i], depth + (t.Kind is 'l' or 'f' ? i : 0), rank, text);
            text.Append(')');
        }
    }

    // Few heads and few variables, so that near copies and copies are common.
    private static List<Terms.Term> Generate(Terms t, int seed, int count, int width)
    {
        var random = new Random(seed);
        int x = t.Name("x"), y = t.Name("y"), s = t.Name("S");
        Terms.Term[] closed = [t.Const(t.Name("g")), t.Const(t.Name("h")), t.Const(t.Name("B"))];
        var open = new List<Terms.Term>();
        for (int i = 0; i < 6; i++) open.Add(t.Var(i * width / 6));
        int leaves = open.Count;
        Terms.Term Any() => random.Next(4) switch
        {
            0 => closed[random.Next(3)],
            1 => open[random.Next(leaves)],
            _ => open[random.Next(open.Count)],
        };
        var made = new List<Terms.Term>();
        while (made.Count < count)
        {
            Terms.Term next;
            switch (random.Next(8))
            {
                case 0: next = t.Lam(random.Next(4) == 0 ? y : x, Any(), Any()); break;
                case 1: next = t.Pi(x, Any(), Any()); break;
                case 2: next = t.Proj(s, random.Next(2), Any()); break;
                default:
                    next = closed[random.Next(2)];
                    for (int n = random.Next(1, 5); n > 0; n--) next = t.App(next, Any());
                    break;
            }
            if (next.Loose == 0) continue;
            open.Add(next);
            made.Add(next);
            // Old terms give way, which keeps them from growing without end.
            if (open.Count > leaves + 60) open.RemoveAt(leaves + random.Next(30));
        }
        return made;
    }

    private static ValueChecker Checker(ExportFile file)
    {
        var tc = new TypeChecker(new Env(), file.Exprs) { UseValueChecker = true };
        ValueChecker checker = new(tc, new Env(), file.Exprs, new LevelArena());
        Call(checker, "SyncShapeLoaded");
        return checker;
    }

    private static uint Describe(ValueChecker checker, ExportFile file, int expr)
        => Place(((ExprId)Call(checker, "ShapeOfFirst", Nth(expr), file.Exprs[Nth(expr)])!).Value);

    [Theory]
    [InlineData(1, 6)]
    [InlineData(2, 12)]
    [InlineData(3, 40)]
    [InlineData(4, 60)]
    [InlineData(5, 90)]
    public void A_representative_is_a_copy_of_its_term(int seed, int width)
    {
        var t = new Terms();
        List<Terms.Term> terms = Generate(t, seed, 4_000, width);
        ExportFile file = t.Load();
        ValueChecker checker = Checker(file);
        var texts = new Dictionary<int, string>();
        foreach (Terms.Term term in terms) texts[term.Id] = Terms.Reference(term);
        int copies = 0, others = 0;
        var first = new Dictionary<string, uint>();
        foreach (Terms.Term term in terms)
        {
            uint rep = Describe(checker, file, term.Id);
            if (rep != (uint)term.Id) copies++;
            if (!texts.TryGetValue((int)rep, out string? text))
                Assert.Fail($"{rep} was not among the terms");
            Assert.Equal(texts[term.Id], text);
            if (!first.TryAdd(texts[term.Id], rep) && first[texts[term.Id]] != rep) others++;
        }
        // The answers are only worth something if copies are found.
        Assert.True(copies > 20, $"{copies} copies");
        if (width <= 40) Assert.True(others * 10 <= copies, $"{others} missed, {copies} found");
    }

    // Give each entry of the table the words of its own row but the hash of
    // the next request, at the place where the search for it begins. Only the
    // comparison of the words is left to tell the two apart.
    [Theory]
    [InlineData(6, 6)]
    [InlineData(7, 40)]
    [InlineData(8, 70)]
    public void An_equal_hash_alone_joins_nothing(int seed, int width)
    {
        var t = new Terms();
        List<Terms.Term> terms = Generate(t, seed, 160, width);
        ExportFile file = t.Load();
        ValueChecker checker = Checker(file);
        var texts = new List<string>();
        foreach (Terms.Term term in terms) texts.Add(Terms.Reference(term));
        foreach (Terms.Term term in terms) Describe(checker, file, term.Id);
        var table = (Array)Field("_shapeTable").GetValue(checker)!;
        var memo = (Array)Field("_shapeMemo").GetValue(checker)!;
        FieldInfo hash = table.GetType().GetElementType()!.GetField("Hash", Hidden)!;
        FieldInfo epoch = table.GetType().GetElementType()!.GetField("Epoch", Hidden)!;
        FieldInfo rep = table.GetType().GetElementType()!.GetField("Rep", Hidden)!;
        FieldInfo owner = memo.GetType().GetElementType()!.GetField("Expr", Hidden)!;
        uint now = (uint)Field("_shapeEpoch").GetValue(checker)!;
        var entries = new List<(int At, object Entry)>();
        for (int i = 0; i < table.Length; i++)
        {
            object entry = table.GetValue(i)!;
            if ((uint)epoch.GetValue(entry)! == now) entries.Add((i, entry));
        }
        Assert.True(entries.Count > 60, $"{entries.Count} entries");

        int joined = 0, apart = 0;
        foreach (var (at, own) in entries)
        {
            int i = terms.FindIndex(o => o.Id == (int)Place((uint)rep.GetValue(own)!));
            if (i < 0) continue;
            foreach (var (_, other) in entries)
            {
                int j = terms.FindIndex(o => o.Id == (int)Place((uint)rep.GetValue(other)!));
                if (j < 0) continue;
                object forged = other;
                hash.SetValue(forged, hash.GetValue(own));
                table.SetValue(forged, at);
                int place = (int)Nth(terms[i].Id).Value & (memo.Length - 1);
                object slot = memo.GetValue(place)!;
                owner.SetValue(slot, uint.MaxValue);
                memo.SetValue(slot, place);
                uint found = Describe(checker, file, terms[i].Id);
                Assert.True(found == (uint)terms[i].Id || Terms.Reference(terms.Find(o => o.Id == (int)found)!) == texts[i],
                    $"{texts[i]} and {texts[j]}");
                if (found == (uint)terms[j].Id) joined++; else apart++;
                table.SetValue(own, at);
            }
        }
        Assert.True(joined > 0 && apart > 3_000, $"{joined} joined, {apart} apart");
    }

    // The first term of a file has the number that an empty slot shows. Here it
    // is a variable, and a second node for the same variable gives both terms
    // the same other parts. Only the relation of term zero tells them apart.
    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void A_variable_that_is_the_first_term_keeps_its_place(bool cleared)
    {
        string[] lines =
        [
            ProfileFixtures.Header,
            """{"in":1,"str":{"pre":0,"str":"g"}}""",
            """{"bvar":3,"ie":0}""",
            """{"const":{"name":1,"us":[]},"ie":1}""",
            """{"bvar":1,"ie":2}""",
            """{"bvar":3,"ie":3}""",
            """{"bvar":5,"ie":4}""",
            // g #3 #1 #3 and g #3 #3 #5, each with term zero as the first argument.
            """{"app":{"arg":0,"fn":1},"ie":5}""",
            """{"app":{"arg":2,"fn":5},"ie":6}""",
            """{"app":{"arg":3,"fn":6},"ie":7}""",
            """{"app":{"arg":3,"fn":5},"ie":8}""",
            """{"app":{"arg":4,"fn":8},"ie":9}""",
        ];
        var text = new StringBuilder();
        foreach (string line in lines) text.Append(line).Append('\n');
        for (int i = 0; i < 1 << 18; i++) text.Append("{\"bvar\":0,\"ie\":").Append(10 + i).Append("}\n");
        byte[] bytes = Encoding.UTF8.GetBytes(text.ToString());
        ExportFile Read() => new ExportReader(new ExportReaderOptions { InternLoadedNodes = false, DecodeAhead = false })
            .Read(new MemoryStream(bytes));
        ExportFile file = Read();
        ValueChecker checker = Checker(file);
        if (cleared)
        {
            // The same tables, emptied for another array.
            Describe(checker, file, 7);
            file = Read();
            checker.RebindForNextRound(new TypeChecker(new Env(), file.Exprs) { UseValueChecker = true }, file.Exprs, new LevelArena());
            Call(checker, "SyncShapeLoaded");
        }
        Assert.Equal(ExprKind.BVar, file.Exprs[Nth(0)].Tag);
        Assert.Equal(7u, Describe(checker, file, 7));
        Assert.Equal(9u, Describe(checker, file, 9));
    }

    private delegate bool RowComparison(ref ulong known, ref ulong row, nint length);

    // One changed word anywhere within the length keeps two rows apart, and
    // what lies behind it never does.
    [Fact]
    public void Rows_are_compared_over_their_whole_length()
    {
        var same = typeof(ValueChecker).GetMethod("SameRow", Hidden)!.CreateDelegate<RowComparison>();
        int room = (int)Field("ShapeRow").GetRawConstantValue()!;
        int longest = (int)Field("ShapeSpan").GetRawConstantValue()! + 2;
        Assert.True(longest <= room);
        var random = new Random(11);
        for (int length = 3; length <= longest; length++)
        {
            var known = new ulong[room];
            for (int i = 0; i < room; i++) known[i] = (ulong)random.NextInt64();
            Assert.True(same(ref known[0], ref ((ulong[])known.Clone())[0], length));
            for (int at = 0; at < room; at++)
                for (int bit = 0; bit < 64; bit += 21)
                {
                    var row = (ulong[])known.Clone();
                    row[at] ^= 1UL << bit;
                    Assert.Equal(at >= length, same(ref known[0], ref row[0], length));
                }
            // Every word behind the length may differ at once.
            var tail = (ulong[])known.Clone();
            for (int i = length; i < room; i++) tail[i] = ~tail[i];
            Assert.True(same(ref known[0], ref tail[0], length));
        }
    }

    // Applications of every length, each beside one that differs in a single
    // argument and one that only renames, also past the longest row.
    [Fact]
    public void Long_applications_keep_all_their_arguments()
    {
        var t = new Terms();
        Terms.Term g = t.Const(t.Name("g")), h = t.Const(t.Name("h"));
        var terms = new List<Terms.Term>();
        for (int length = 1; length <= 20; length++)
            for (int at = -1; at < length; at++)
                for (int shift = 0; shift < 2; shift++)
                {
                    Terms.Term f = g;
                    for (int k = 0; k < length; k++) f = t.App(f, k == at ? h : t.Var(k % 3 + shift));
                    if (f.Loose != 0) terms.Add(f);
                }
        ExportFile file = t.Load();
        ValueChecker checker = Checker(file);
        var first = new Dictionary<string, uint>();
        var texts = new Dictionary<uint, string>();
        foreach (Terms.Term term in terms) texts.TryAdd((uint)term.Id, Terms.Reference(term));
        int copies = 0;
        for (int round = 0; round < 2; round++)
        {
            foreach (Terms.Term term in terms)
            {
                uint rep = Describe(checker, file, term.Id);
                Assert.Equal(texts[(uint)term.Id], texts[rep]);
                if (!first.TryAdd(texts[(uint)term.Id], rep)) Assert.Equal(first[texts[(uint)term.Id]], rep);
                if (rep != (uint)term.Id) copies++;
            }
            Array.Clear((Array)Field("_shapeMemo").GetValue(checker)!);
        }
        Assert.True(copies > 200, $"{copies} copies");
    }

    // While the pool lasts, every copy finds the first member of its class,
    // also when its memo entry was lost in between.
    [Fact]
    public void No_class_is_split_while_the_pool_lasts()
    {
        var t = new Terms();
        List<Terms.Term> terms = Generate(t, 12, 20_000, 12);
        ExportFile file = t.Load();
        ValueChecker checker = Checker(file);
        uint epoch = (uint)Field("_shapeEpoch").GetValue(checker)!;
        var first = new Dictionary<string, uint>();
        for (int round = 0; round < 2; round++)
        {
            foreach (Terms.Term term in terms)
            {
                string text = Terms.Reference(term);
                uint rep = Describe(checker, file, term.Id);
                if (!first.TryAdd(text, rep)) Assert.Equal(first[text], rep);
            }
            Array.Clear((Array)Field("_shapeMemo").GetValue(checker)!);
        }
        Assert.Equal(epoch, (uint)Field("_shapeEpoch").GetValue(checker)!);
        Assert.True(first.Count < terms.Count - 1_000);
    }

    // The answer for a term must not outlive the array it was read from.
    [Fact]
    public void Another_loaded_array_starts_with_empty_tables()
    {
        var t = new Terms();
        List<Terms.Term> terms = Generate(t, 9, 500, 12);
        ExportFile file = t.Load();
        ValueChecker checker = Checker(file);
        foreach (Terms.Term term in terms) Describe(checker, file, term.Id);
        Assert.Equal((uint)terms[0].Id, Describe(checker, file, terms[0].Id));

        var u = new Terms();
        List<Terms.Term> others = Generate(u, 10, 500, 12);
        ExportFile next = u.Load();
        var tc = new TypeChecker(new Env(), next.Exprs) { UseValueChecker = true };
        checker.RebindForNextRound(tc, next.Exprs, new LevelArena());
        Call(checker, "SyncShapeLoaded");
        Assert.Same(next.Exprs.LoadedNodes, Field("_shapeLoaded").GetValue(checker));
        Assert.Equal(0, (int)Field("_shapeWordCount").GetValue(checker)!);
        ExportFile fresh = next;
        ValueChecker reference = Checker(fresh);
        foreach (Terms.Term term in others)
            Assert.Equal(Describe(reference, fresh, term.Id), Describe(checker, fresh, term.Id));
    }

    // The last answers for copied functions, with every request in one slot.
    // A request that agrees in all but one part must not take the answer of
    // the last, and neither must one of the next session, which gives the same
    // numbers to other values and environments.
    [Theory]
    [InlineData(1)]
    [InlineData(2)]
    [InlineData(4096)]
    public void A_copied_function_keeps_its_own_values(int slots)
    {
        const int Depth = 12;
        var random = new Random(slots);
        var t = new Terms();
        int x = t.Name("x");
        Terms.Term g = t.Const(t.Name("g")), b = t.Const(t.Name("B"));
        var functions = new List<(int Id, int[] At)>();
        for (int i = 0; i < 40; i++)
        {
            int[] at = [random.Next(4), 4 + random.Next(4), 8 + random.Next(4)];
            Terms.Term body = t.App(t.App(t.App(t.App(g, t.Var(at[0] + 1)), t.Var(at[1] + 1)), t.Var(at[2] + 1)), t.Var(0));
            functions.Add((t.Lam(x, b, body).Id, at));
        }

        ExportFile file = t.Load();
        ValueChecker checker = Checker(file);
        ValueStore store = checker;
        FieldInfo table = typeof(ValueStore).GetField("_copiedLambdaSlots", Hidden)!;
        table.SetValue(store, Array.CreateInstance(table.FieldType.GetElementType()!, slots));
        int copies = 0;
        for (int session = 0; session < 3; session++)
        {
            var known = new Dictionary<(uint, uint, uint), uint>();
            // Two environments of the same length, in another order each time,
            // so that equal numbers mean other values from one session to the next.
            for (int round = 0; round < 200; round++)
            {
                var values = new uint[Depth];
                uint env = ValueStore.EmptyEnv;
                for (int k = Depth - 1; k >= 0; k--)
                {
                    values[k] = store.MkMVar((uint)(random.Next(3) + 10 * session));
                    env = store.EnvPush(env, values[k]);
                }
                for (int repeat = 0; repeat < 2; repeat++)
                    foreach (var (id, at) in functions)
                    {
                        var fn = Nth(id);
                        uint value = store.MkLam(fn, (uint)Call(checker, "TrimEnv", env, fn)!, ValueStore.EmptySub, false);
                        ValNode node = store.Nodes[value];
                        Assert.Equal(ValKind.Lam, node.Kind);
                        uint named = Place(node.A);
                        if (named != (uint)id) copies++;
                        int[] own = functions.Find(f => f.Id == (int)named).At;
                        for (int k = 0; k < 3; k++)
                        {
                            Assert.True(store.TryEnvLookup(node.B, (uint)own[k], out uint held));
                            Assert.Equal(values[at[k]], held);
                        }
                        // All functions here are copies of each other.
                        var key = (values[at[0]], values[at[1]], values[at[2]]);
                        if (!known.TryAdd(key, value)) Assert.Equal(known[key], value);
                    }
            }
            store.ResetSession();
        }
        Assert.True(copies > 20_000, $"{copies} copies");
    }

    // The function that stands for its copies may read past the 31st variable, with few captures or
    // with many. One whose body reads past the 64th, its own among them, keeps its own.
    [Theory]
    [InlineData(1, 62)]
    [InlineData(3, 40)]
    [InlineData(3, 32)]
    [InlineData(3, 30)]
    [InlineData(20, 40)]
    [InlineData(30, 33)]
    public void A_function_that_reads_past_the_short_masks_stands_for_its_copies(int count, int firstFrom)
    {
        const int Depth = 70;
        var random = new Random(count * 100 + firstFrom);
        var t = new Terms();
        int x = t.Name("x");
        Terms.Term g = t.Const(t.Name("g")), b = t.Const(t.Name("B"));
        var functions = new List<(int Id, int[] At)>();
        void Add(int from, int to)
        {
            var chosen = new SortedSet<int> { to };
            while (chosen.Count < count) chosen.Add(from + random.Next(to - from + 1));
            int[] at = [.. chosen];
            Terms.Term body = g;
            foreach (int v in at) body = t.App(body, t.Var(v + 1));
            int id = t.Lam(x, b, t.App(body, t.Var(0))).Id;
            if (!functions.Exists(f => f.Id == id)) functions.Add((id, at));
        }
        Add(firstFrom, 62);
        for (int i = 0; i < 40; i++)
        {
            int to = count + random.Next(Depth - count);
            Add(Math.Max(0, to - count - random.Next(8)), to);
        }

        ExportFile file = t.Load();
        ValueChecker checker = Checker(file);
        ValueStore store = checker;
        int shared = 0;
        var known = new Dictionary<string, uint>();
        for (int round = 0; round < 60; round++)
        {
            var values = new uint[Depth];
            for (int k = 0; k < Depth; k++) values[k] = store.MkMVar((uint)random.Next(2));
            // Some variables are pushed one by one and the others lie in a frame.
            int pushes = random.Next(Depth + 1);
            uint env = pushes == Depth ? ValueStore.EmptyEnv : store.EnvFrame(values.AsSpan(pushes));
            for (int k = pushes; k-- > 0;) env = store.EnvPush(env, values[k]);
            foreach (var (id, at) in functions)
            {
                var fn = Nth(id);
                uint value = store.MkLam(fn, (uint)Call(checker, "TrimEnv", env, fn)!, ValueStore.EmptySub, false);
                ValNode node = store.Nodes[value];
                Assert.Equal(ValKind.Lam, node.Kind);
                uint named = Place(node.A);
                int[] own = functions.Find(f => f.Id == (int)named).At;
                for (int k = 0; k < count; k++)
                {
                    Assert.True(store.TryEnvLookup(node.B, (uint)own[k], out uint held));
                    Assert.Equal(values[at[k]], held);
                }
                if (at[^1] > 62) { Assert.Equal((uint)id, named); continue; }
                Assert.Equal((uint)functions[0].Id, named);
                if (named != (uint)id) shared++;
                string key = string.Join(' ', Array.ConvertAll(at, v => values[v]));
                if (!known.TryAdd(key, value)) Assert.Equal(known[key], value);
            }
        }
        Assert.True(shared > 100, $"{shared} shared");
    }

    // The same frame under another level substitution is another function.
    [Fact]
    public void A_copied_function_keeps_its_substitution()
    {
        var t = new Terms();
        int x = t.Name("x");
        Terms.Term g = t.Const(t.Name("g")), b = t.Const(t.Name("B"));
        int first = t.Lam(x, b, t.App(t.App(g, t.Var(1)), t.Var(0))).Id;
        int copy = t.Lam(x, b, t.App(t.App(g, t.Var(2)), t.Var(0))).Id;
        ExportFile file = t.Load();
        ValueChecker checker = Checker(file);
        ValueStore store = checker;
        FieldInfo table = typeof(ValueStore).GetField("_copiedLambdaSlots", Hidden)!;
        table.SetValue(store, Array.CreateInstance(table.FieldType.GetElementType()!, 1));
        uint a = store.MkMVar(1), c = store.MkMVar(2);
        uint one = store.EnvFrame([a]), two = store.EnvFrame([ValueStore.DummyVal, a]), other = store.EnvFrame([ValueStore.DummyVal, c]);
        uint plain = store.MkLam(Nth(first), one, 0, false);
        Assert.Equal(plain, store.MkLam(Nth(copy), two, 0, false));
        uint under = store.MkLam(Nth(copy), two, 1, false);
        Assert.NotEqual(plain, under);
        Assert.Equal(1u, store.Nodes[under].C);
        Assert.Equal(plain, store.MkLam(Nth(copy), two, 0, false));
        Assert.NotEqual(plain, store.MkLam(Nth(copy), other, 0, false));
        Assert.Equal(under, store.MkLam(Nth(copy), two, 1, false));
        Assert.Equal(under, store.MkLam(Nth(first), one, 1, false));
    }

    // Values are compared eight at a time. All keys lie in one bucket here, so
    // every search walks past all others. Keys that differ in one place, at
    // every place and length around a block, still stay apart. The words behind
    // a key are those of the next one, and must not count.
    [Fact]
    public void Captured_values_that_differ_in_one_place_stay_apart()
    {
        FieldInfo index = typeof(ValueStore).GetField("_graphIndex", Hidden)!;
        foreach (int length in (int[])[1, 2, 3, 7, 8, 9, 10, 15, 16, 17, 23, 24, 25, 31, 32, 33, 48, 63, 64])
        {
            var store = new ValueStore();
            TableMaskTests.Replace(store, "_graphIndex", 1);
            var ids = new HashSet<int>();
            ulong support = length == 64 ? ulong.MaxValue : (1UL << length) - 1;
            var values = new uint[length];
            for (int round = 0; round < 2; round++)
                for (int at = -1; at < length; at++)
                {
                    for (int k = 0; k < length; k++) values[k] = (uint)(100 + k);
                    if (at >= 0) values[at] = 7;
                    uint env = store.EnvFrame(values);
                    // One term for each length, as a shape has.
                    int found = store.FindOrAddCaptured(1_000, env, support, create: false);
                    int id = store.FindOrAddCaptured(1_000, env, support, create: true);
                    Assert.Equal(round == 0 ? 0 : id, found);
                    Assert.Equal(round == 0, ids.Add(id));
                }
            Assert.Equal(length + 1, ids.Count);
            Assert.Single((int[])index.GetValue(store)!);
        }
    }
}
