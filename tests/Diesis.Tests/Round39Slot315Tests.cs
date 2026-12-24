// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

#if DIESIS_V5
using System;
using System.Collections.Generic;
using System.Globalization;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Text;
using Diesis.Load;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// Round 39, slot 315. Tables that a long session outgrew have more places on a large file. They
/// are only hints, so every answer must be the same with any number of places, one place each
/// included. The filter of checked terms may say yes for a term that was not checked, but must
/// never say no for one that was, whatever its width and whenever it is widened.
/// </summary>
public sealed class Round39Slot315Tests
{
    private const BindingFlags Hidden = BindingFlags.Instance | BindingFlags.NonPublic;

    // S = { f : T -> T, x : T }, U = { s : S, r : S }.
    private sealed class World
    {
        internal NameTable Names { get; } = new();
        internal ExprArena A { get; } = new(new LevelArena());
        internal Env Env { get; } = new();
        internal TypeChecker Tc { get; }
        internal ExprId T { get; }
        internal ExprId S { get; }
        internal ExprId U { get; }
        internal ExprId TT { get; }

        internal World(bool large = false)
        {
            if (large)
            {
                // More than 2^20 terms in whole blocks: applications of a function to a chain.
                A.BeginBulkLoad();
                ExprId e = C("a");
                while (A.Count < 1_400_000) e = A.App(C("g"), e);
                A.EndBulkLoad();
                Assert.True(A.CompactLoadedBlocks());
            }
            Tc = new TypeChecker(Env, A) { MotiveUniverse = N("motive"), UseValueChecker = true };
            ExprId type = A.Sort(A.Levels.Literal(1));
            Axiom("T", type);
            T = C("T");
            TT = Pi(T, T);
            Structure("S", type, Pi(TT, Pi(T, C("S"))));
            S = C("S");
            Structure("U", type, Pi(S, Pi(S, C("U"))));
            U = C("U");
            foreach (string t in new[] { "a", "b", "c", "d" }) Axiom(t, T);
            foreach (string t in new[] { "g", "h", "k" }) Axiom(t, TT);
            Axiom("p", S);
            Axiom("q", S);
            Axiom("u", U);
            Axiom("v", U);
        }

        internal NameId N(string s) => Names.FromParts(s);
        internal ExprId C(string s) => A.Const(N(s), ReadOnlySpan<LevelId>.Empty);
        internal ExprId V(uint i) => A.BVar(i);
        internal ExprId Pi(ExprId d, ExprId b) => A.Forall(N("x"), d, b);
        internal ExprId Lam(ExprId d, ExprId b) => A.Lam(N("x"), d, b);
        internal ExprId Proj(string s, uint i, ExprId e) => A.Proj(N(s), i, e);
        internal ExprId App(ExprId f, params ExprId[] args) => args.Aggregate(f, (g, x) => A.App(g, x));
        internal ExprId Call(string f, params string[] args) => App(C(f), args.Select(C).ToArray());
        internal ExprId MkS(string f, string x) => Call("mkS", f, x);
        internal ExprId MkU(ExprId s, ExprId r) => App(C("mkU"), s, r);
        internal void Axiom(string name, ExprId type)
            => Tc.AddDeclaration(ConstantKind.Axiom, N(name), [], type, null);
        internal ExprId Define(string name, ExprId type, ExprId value)
        {
            Tc.AddDeclaration(ConstantKind.Definition, N(name), [], type, value);
            return C(name);
        }
        private void Structure(string name, ExprId type, ExprId constructor)
            => Tc.AddInductive(new InductiveDecl(N(name), [], type, 0, 0,
                [new ConstructorDecl(N("mk" + name), constructor)]), N("rec" + name));

        internal void Equal(ExprId l, ExprId r)
        {
            Assert.True(Tc.IsDefEq(l, r));
            Assert.True(Tc.IsDefEq(r, l));
        }
        internal void Differ(ExprId l, ExprId r)
        {
            Assert.False(Tc.IsDefEq(l, r));
            Assert.False(Tc.IsDefEq(r, l));
        }
    }

    // Everything shares one place.
    private static void Crowd(World w)
    {
        ValueChecker checker = Checker(w);
        foreach (string name in new[] { "_cases", "_defProjs", "_fieldReads", "_chainEnds", "_revLambdas" })
        {
            FieldInfo field = typeof(ValueChecker).GetField(name, Hidden)!;
            field.SetValue(checker, Array.CreateInstance(field.FieldType.GetElementType()!, 1));
        }
    }

    [Theory]
    [InlineData(false, false)]
    [InlineData(true, false)]
    [InlineData(false, true)]
    [InlineData(true, true)]
    public void Decoded_matches_records_and_fields_that_share_a_place_stay_apart(bool crowded, bool large)
    {
        var w = new World(large);
        ExprId b = w.C("B"), type = w.A.Sort(w.A.Levels.Literal(1));
        w.Tc.AddInductive(new InductiveDecl(w.N("B"), [], type, 0, 0,
            [new ConstructorDecl(w.N("no"), b), new ConstructorDecl(w.N("yes"), b)]), w.N("recB"));
        w.Axiom("open", b);
        ExprId rec = w.A.Const(w.N("recB"), [w.A.Levels.Literal(1)]);
        ExprId Match(string name, string no, string yes) => w.Define(name, w.Pi(b, w.T),
            w.Lam(b, w.App(rec, w.Lam(b, w.T), w.C(no), w.C(yes), w.V(0))));
        ExprId one = Match("one", "a", "b"), two = Match("two", "c", "a"), three = Match("three", "a", "c");
        ExprId Record(string name, string f, bool turned) => w.Define(name, w.Pi(w.T, w.Pi(w.T, w.S)),
            w.Lam(w.T, w.Lam(w.T, w.App(w.C("mkS"), w.C(f), w.V(turned ? 0u : 1u)))));
        ExprId left = Record("left", "g", false), right = Record("right", "h", true);
        ExprId X(ExprId record, string x, string y) => w.Proj("S", 1, w.App(record, w.C(x), w.C(y)));
        ExprId F(ExprId record, string x, string y) => w.App(w.Proj("S", 0, w.App(record, w.C(x), w.C(y))), w.C("d"));
        w.Equal(w.C("a"), w.C("a"));
        if (crowded) Crowd(w);
        ValueChecker checker = Checker(w);
        object? Ask(string method, params object[] args) => typeof(ValueChecker).GetMethod(method, Hidden)!.Invoke(checker, args);
        object? Owner(object entry) => entry.GetType().GetField("Owner", Hidden)!.GetValue(entry);
        for (int round = 0; round < 4; round++)
        {
            foreach (string name in new[] { "one", "two", "three", "one" })
            {
                ConstantInfo info = w.Env.Get(w.N(name));
                Assert.Same(info, Owner(Ask("CasesForInfo", info, false)!));
            }
            foreach (string name in new[] { "left", "right", "one", "left" })
            {
                ConstantInfo info = w.Env.Get(w.N(name));
                Assert.Same(info, Owner(Ask("DefProjFor", info)!));
            }
            foreach (var (match, no, yes) in new[] { (one, "a", "b"), (two, "c", "a"), (three, "a", "c") })
            {
                w.Equal(w.App(match, w.C("no")), w.C(no));
                w.Equal(w.App(match, w.C("yes")), w.C(yes));
                w.Differ(w.App(match, w.C("no")), w.C(yes));
                w.Differ(w.App(match, w.C("yes")), w.C(no));
                w.Differ(w.App(match, w.C("open")), w.C(no));
            }
            w.Differ(w.App(one, w.C("open")), w.App(two, w.C("open")));
            w.Differ(w.App(one, w.C("open")), w.App(three, w.C("open")));
            foreach (var (x, y) in new[] { ("a", "b"), ("b", "a"), ("c", "d") })
            {
                w.Equal(X(left, x, y), w.C(x));
                w.Equal(X(right, x, y), w.C(y));
                w.Differ(X(left, x, y), X(right, x, y));
                w.Differ(X(left, x, y), X(left, y, x));
                w.Equal(F(left, x, y), w.Call("g", "d"));
                w.Equal(F(right, x, y), w.Call("h", "d"));
                w.Differ(F(left, x, y), F(right, x, y));
            }
        }
    }

    [Fact]
    public void A_checker_of_a_small_file_keeps_small_tables()
    {
        ValueChecker checker = Checker(new World());
        int Places(string name) => ((Array)typeof(ValueChecker).GetField(name, Hidden)!.GetValue(checker)!).Length;
        Assert.Equal((4096, 2048, 4096), (Places("_cases"), Places("_defProjs"), Places("_fieldReads")));
        Assert.Equal((2048, 8192), (Places("_chainEnds"), Places("_revLambdas")));
    }

    [Fact]
    public void A_checker_of_a_large_file_takes_large_tables()
    {
        ValueChecker checker = Checker(new World(large: true));
        int Places(string name) => ((Array)typeof(ValueChecker).GetField(name, Hidden)!.GetValue(checker)!).Length;
        Assert.Equal((65536, 32768, 65536), (Places("_cases"), Places("_defProjs"), Places("_fieldReads")));
        Assert.Equal((8192, 32768), (Places("_chainEnds"), Places("_revLambdas")));
    }

    private static ValueChecker Checker(World w)
    {
        w.Equal(w.C("a"), w.C("a"));
        return w.Tc.ValueCheckerForTesting!;
    }

    // Room enough for a long session: more than a store takes by itself.
    private static ValueStore LongStore()
        => new(initialCapacity: 65_536, sessionValues: 1 << 17, valueRoom: 1 << 18);

    private static ulong[] Bits(ValueStore store)
        => (ulong[])typeof(ValueStore).GetField("_checkedOpenBits", Hidden)!.GetValue(store)!;

    [Theory]
    [InlineData(1, 1 << 13)]
    [InlineData((1 << 19) + 1, 1 << 14)]
    [InlineData(3_000_000, 1 << 16)]
    [InlineData(1 << 26, 1 << 20)]
    [InlineData(int.MaxValue, 1 << 20)]
    public void The_filter_of_a_long_session_has_a_bit_for_every_term_up_to_its_bound(int terms, int words)
    {
        ValueStore store = LongStore();
        store.WidenCheckedOpen(terms);
        Assert.Equal(words, Bits(store).Length);
        // Never narrower again, and a second request changes nothing.
        ulong[] bits = Bits(store);
        store.WidenCheckedOpen(1);
        store.WidenCheckedOpen(terms);
        Assert.Same(bits, Bits(store));
    }

    [Fact]
    public void A_store_of_short_sessions_keeps_the_filter_of_before()
    {
        foreach (ValueStore store in (ValueStore[])[new(), new(initialCapacity: 65_536), new(initialCapacity: 65_536, sessionValues: 1 << 17), new(cacheShift: 1)])
        {
            store.WidenCheckedOpen(int.MaxValue);
            Assert.Equal(1 << 15, Bits(store).Length);
        }
    }

    // Marks made before the filter grows, in every part of the narrow one and one narrow filter
    // or one wide filter apart.
    [Theory]
    [InlineData(1)]
    [InlineData(2)]
    public void No_mark_is_lost_when_the_filter_grows(int seed)
    {
        var random = new Random(seed);
        ValueStore store = LongStore();
        uint[] marked = new uint[20_000];
        for (int i = 0; i < marked.Length; i++)
            marked[i] = random.Next(3) switch
            {
                0 => (uint)random.Next(1 << 19),
                1 => 77u + ((uint)random.Next(1 << 12) << 19),
                _ => (uint)random.Next(),
            };
        int half = marked.Length / 2, step = 0;
        foreach (uint expr in marked[..half]) store.MarkCheckedOpen(new ExprId(expr));
        foreach (int terms in (int[])[600_000, 5_000_000, int.MaxValue])
        {
            store.WidenCheckedOpen(terms);
            foreach (uint expr in marked[..half]) Assert.True(store.MayHaveCheckedOpen(new ExprId(expr)));
            foreach (uint expr in marked[(half + step)..(half + step + 3_000)]) store.MarkCheckedOpen(new ExprId(expr));
            step += 3_000;
            foreach (uint expr in marked[..(half + step)]) Assert.True(store.MayHaveCheckedOpen(new ExprId(expr)));
        }
    }

    // One mark in the last word: a test for "nothing marked yet" that stops early would lose it.
    [Fact]
    public void A_single_mark_at_the_end_survives_growth()
    {
        ValueStore store = LongStore();
        uint last = (uint)Bits(store).Length * 64 - 1;
        store.MarkCheckedOpen(new ExprId(last));
        store.WidenCheckedOpen(int.MaxValue);
        Assert.True(store.MayHaveCheckedOpen(new ExprId(last)));
        Assert.False(store.MayHaveCheckedOpen(new ExprId(last - 1)));
    }

    [Fact]
    public void A_new_session_starts_with_an_empty_filter_of_the_same_width()
    {
        ValueStore store = LongStore();
        store.WidenCheckedOpen(int.MaxValue);
        uint size = (uint)Bits(store).Length * 64;
        for (uint i = 0; i < size; i += 65_521) store.MarkCheckedOpen(new ExprId(i));
        store.ResetSession();
        Assert.Equal(size, (uint)Bits(store).Length * 64);
        Assert.True(Bits(store).All(static word => word == 0));
    }

    [Fact]
    public void Terms_within_the_wide_filter_are_told_apart()
    {
        ValueStore store = LongStore();
        store.WidenCheckedOpen(int.MaxValue);
        uint size = (uint)Bits(store).Length * 64;
        for (uint i = 0; i < size; i += 10_007) store.MarkCheckedOpen(new ExprId(i));
        for (uint i = 0; i < size; i += 13)
            Assert.Equal(i % 10_007 == 0, store.MayHaveCheckedOpen(new ExprId(i)));
    }

    private delegate uint Function(ExprId expr, ReadOnlySpan<uint> registers, uint sub, bool namesVariable);

    // Functions of one binder that capture the listed variables in this order, over a and over b.
    [Theory]
    [InlineData(0)]
    [InlineData(1)]
    [InlineData(32_768)]
    public void A_remembered_function_is_the_one_made_anew(int places)
    {
        int[][] captured = [[0], [1], [0, 1], [1, 0], [2, 4], [4, 2], [0, 1, 2], [2, 1, 0], [0, 2, 3, 5], [5, 3, 2, 0], [3, 3], [0, 1, 2, 3, 4]];
        var lines = new List<string> { ProfileFixtures.Header, """{"il":1,"succ":0}""" };
        int next = 0;
        int Add(string body) { lines.Add(body.Replace("@", next.ToString(CultureInfo.InvariantCulture), StringComparison.Ordinal)); return next++; }
        int App(int f, int x) => Add($$$"""{"app":{"arg":{{{x}}},"fn":{{{f}}}},"ie":@}""");
        foreach (var (name, i) in new[] { ("g", 1), ("a", 2), ("b", 3), ("x", 4) })
            lines.Add($$$"""{"in":{{{i}}},"str":{"pre":0,"str":"{{{name}}}"}}""");
        int g = Add("""{"const":{"name":1,"us":[]},"ie":@}""");
        int[] leaves = [Add("""{"const":{"name":2,"us":[]},"ie":@}"""), Add("""{"const":{"name":3,"us":[]},"ie":@}""")];
        int[] variables = [.. Enumerable.Range(0, 7).Select(v => Add($$$"""{"bvar":{{{v}}},"ie":@}"""))];
        var functions = new List<int>();
        foreach (int leaf in leaves)
            foreach (int[] list in captured)
            {
                int body = App(App(g, leaf), variables[0]);
                foreach (int v in list) body = App(App(g, body), variables[v + 1]);
                functions.Add(Add($$$"""{"ie":@,"lam":{"binderInfo":"default","body":{{{body}}},"name":4,"type":{{{leaf}}}}}"""));
            }
        var text = new StringBuilder();
        foreach (string line in lines) text.Append(line).Append('\n');
        // Only a file of some size keeps its terms in the loaded array.
        for (int i = 0; i < 1 << 18; i++) text.Append("{\"bvar\":0,\"ie\":").Append(next++).Append("}\n");
        ExportFile file = new ExportReader(new ExportReaderOptions { InternLoadedNodes = false, DecodeAhead = false })
            .Read(new MemoryStream(Encoding.UTF8.GetBytes(text.ToString())));
        ulong[] numbers = ShapeNumbers.Number(file.Exprs.LoadedNodes);
        typeof(ExprArena).GetField("_shapeNumbers", Hidden)!.SetValue(file.Exprs, numbers);
        var store = new ValueStore();
        var checker = new ValueChecker(new TypeChecker(new Env(), file.Exprs), new Env(), file.Exprs, file.Levels, store);
        TDelegate Method<TDelegate>(string name) where TDelegate : Delegate
            => typeof(ValueChecker).GetMethod(name, Hidden)!.CreateDelegate<TDelegate>(checker);
        FieldInfo Field(string name) => typeof(ValueChecker).GetField(name, Hidden)!;
        Method<Action>("SyncShapeLoaded")();
        Field("_shapeNumbers").SetValue(checker, numbers);
        Type entry = Field("_revLambdas").FieldType.GetElementType()!;
        if (places != 0) Field("_revLambdas").SetValue(checker, Array.CreateInstance(entry, places));
        var ask = Method<Function>("EvalRevLambda");
        var make = Method<Function>("EvalRevLambdaSlow");
        var random = new Random(315);
        Field("_generation").SetValue(checker, 1u);
        for (int session = 0; session < 3; session++)
        {
            // The numbers of the store move by one, so an old entry would name another value.
            for (int i = 0; i < session; i++) store.MkConstMono(new NameId(2000 + i));
            uint[] atoms = [.. Enumerable.Range(0, 4).Select(i => store.MkConstMono(new NameId(1000 + i)))];
            uint[] registers = [.. Enumerable.Repeat(atoms[0], 8)];
            uint[] subs = [ValueStore.EmptySub, store.InternSub([new NameId(4)], store.InternLevelList([file.Levels.Literal(1)]))];
            int again = 0;
            uint last = 0;
            for (int step = 0; step < 20_000; step++)
            {
                // Often only one part of the key changes.
                if (random.Next(2) == 0) registers[random.Next(registers.Length)] = atoms[random.Next(atoms.Length)];
                var expr = new ExprId((uint)functions[random.Next(functions.Count)]);
                uint sub = subs[random.Next(2)];
                uint value = ask(expr, registers, sub, false);
                Assert.Equal(make(expr, registers, sub, false), value);
                Assert.Equal(value, ask(expr, registers, sub, false));
                if (value == last) again++;
                last = value;
            }
            Assert.NotEqual(0, again);
            var table = (Array)Field("_revLambdas").GetValue(checker)!;
            Assert.Contains(table.Cast<object>(), e => (uint)entry.GetField("Lambda", Hidden)!.GetValue(e)! != 0);
            // The third session has the generation of the first one again.
            if (session == 1) Field("_generation").SetValue(checker, uint.MaxValue);
            Method<Action>("ResetSessionStore")();
            Assert.Equal(session == 1 ? 1u : 2u, Field("_generation").GetValue(checker));
        }
    }
}
#endif
