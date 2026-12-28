// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

#if DIESIS_V5
using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using System.Threading;
using Xunit;
using static Diesis.Tests.TermArrays;

namespace Diesis.Tests;

/// <summary>
/// Checkers of one file share the compiled plans and patterns of its loaded terms. Code taken from
/// the store has to be what this checker would have compiled for this very term, whoever left it
/// there, at the same time or before, and never that of another file or of a term taken back.
/// </summary>
public sealed class Round34SharedCodeTests
{
    private const BindingFlags Hidden = BindingFlags.Instance | BindingFlags.Static | BindingFlags.NonPublic | BindingFlags.Public;

    private static object Get(object of, string name)
        => (of.GetType().GetField(name, Hidden) ?? throw new MissingFieldException(name)).GetValue(of)!;

    // Random terms of every form a plan can hold or refuse, in an array of whole blocks.
    private sealed class World
    {
        private static readonly NameTable Names = new();

        internal ExprArena A { get; }
        internal List<ExprId> Roots { get; } = [];

        internal World(int seed, int terms, bool load = true, bool wide = false)
        {
            var levels = new LevelArena();
            A = new ExprArena(levels, blockShift: 8);
            Fill(seed, terms, load, wide);
        }

        internal void Fill(int seed, int terms, bool load, bool wide = false)
        {
            LevelArena levels = A.Levels;
            LevelId u = levels.Param(N("u"));
            var random = new Random(seed);
            if (load) A.BeginBulkLoad();
            var pool = new List<ExprId>();
            void Put(ExprId e) => pool.Add(e);
            for (uint i = 0; i < 12; i++) Put(A.BVar(i));
            for (int i = 0; i < 12; i++) Put(A.Const(N("c" + i), i % 3 == 0 ? [u] : i % 3 == 1 ? [levels.Succ(u), u] : []));
            Put(A.Sort(LevelArena.Zero));
            Put(A.Sort(levels.Succ(u)));
            Put(A.NatLit(7));
            ExprId Any() => pool[random.Next(3) == 0 ? random.Next(pool.Count) : Math.Max(0, pool.Count - 1 - random.Next(60))];
            ExprId Head() => pool[random.Next(4) == 0 ? random.Next(12) : 12 + random.Next(12)];
            while (A.Count < terms)
            {
                ExprId e;
                int form = random.Next(20);
                if (form < 14 || wide)
                {
                    e = Head();
                    int arity = wide ? 6 + random.Next(26) : random.Next(5) == 0 ? 6 + random.Next(30) : 1 + random.Next(5);
                    for (int i = 0; i < arity; i++) e = A.App(e, Any());
                }
                else if (form < 16) e = A.Forall(N("x"), Any(), Any());
                else if (form < 17) e = A.Lam(N("x"), Any(), Any());
                else if (form < 18) e = A.Let(N("x"), Any(), Any(), Any());
                else if (form < 19) e = A.Proj(N("S"), (uint)random.Next(3), Any());
                else
                {
                    // Deeper than a plan can be.
                    e = Any();
                    for (int i = 0; i < 40; i++) e = A.App(Head(), e);
                }
                Put(e);
                Roots.Add(e);
            }
            if (!load) return;
            A.EndBulkLoad();
            A.CompactLoadedBlocks();
            Assert.NotEmpty(A.LoadedNodes);
        }

        private static NameId N(string s) { lock (Names) return Names.FromParts(s); }

        private bool _frozen;

        internal ExprArena Fork()
        {
            if (!_frozen)
            {
                A.Mark();
                A.Freeze();
                _frozen = true;
            }
            return A.Fork(A.Levels.Fork());
        }

        // A checker of a fork, unless an arena is given.
        internal ValueChecker Checker(ExprArena? arena = null)
        {
            arena ??= Fork();
            return new ValueChecker(new TypeChecker(new Env(), arena) { UseValueChecker = true }, new Env(), arena, arena.Levels);
        }
    }

    private static readonly MethodInfo PlanCompiler = typeof(ValueChecker).GetMethod("CompileExprPlan", Hidden)!;
    private static readonly MethodInfo PatternCompiler = typeof(ValueChecker).GetMethod("TryCompilePatTree", Hidden)!;

    private readonly record struct Code(int Plan, int Pattern);

    private static Code Compile(ValueChecker checker, ExprId root)
        => new((int)PlanCompiler.Invoke(checker, [root])!, (int)PatternCompiler.Invoke(checker, [root])!);

    private static string Text(ValueChecker checker, Code code) => PlanText(checker, code.Plan) + "\n---\n" + PatternText(checker, code.Pattern);

    // The tree below a node, without the places its nodes happen to have.
    private static string PatternText(ValueChecker checker, int at)
    {
        if (at < 0) return "no pattern";
        object node = ((Array)Get(checker, "_telePats")).GetValue(at)!;
        string kind = Get(node, "Kind").ToString()!;
        byte aux = (byte)Get(node, "Aux");
        uint a = (uint)Get(node, "A"), b = (uint)Get(node, "B"), c = (uint)Get(node, "C");
        string Children(uint first, int count)
            => "(" + string.Join(" ", Enumerable.Range((int)first, count).Select(i => PatternText(checker, i))) + ")";
        string own = $"{kind} {aux} {Get(node, "Extra")}";
        return kind switch
        {
            "AppConst" or "AppBVar" => $"{own} {a} {c} {Children(b, aux & 0x3F)}",
            "Arrow" => $"{own} {c} {Children(a, 1)} {Children(b, 1)}",
            "Proj" => $"{own} {a} {b} {Children(c, 1)}",
            _ => $"{own} {a} {b} {c}",
        };
    }

    // Everything a run of the plan reads, with the arguments of wide operations in place.
    private static string PlanText(ValueChecker checker, int id)
    {
        if (id < 0) return "refused";
        object plan = ((Array)Get(checker, "_telePlans")).GetValue(id)!;
        var ops = (Array)Get(checker, "_teleOps");
        var arguments = (byte[])Get(checker, "_teleArgOps");
        int start = (int)Get(plan, "OpStart"), count = (byte)Get(plan, "OpCount");
        var text = new List<string> { $"{Get(plan, "MinRegs")} {Get(plan, "ResultSlot")} {count}" };
        for (int i = 0; i < count; i++)
        {
            object op = ops.GetValue(start + i)!;
            // The kind, and after it what the plan says about the levels of the head.
            object told = Get(op, "Kind");
            byte all = Convert.ToByte(told, null), without = Convert.ToByte(Enum.Parse(told.GetType(), "Without"), null);
            string kind = Enum.ToObject(told.GetType(), (byte)(all & without)).ToString()!;
            byte arity = (byte)Get(op, "ArityOrFlags");
            uint b = (uint)Get(op, "B");
            string last = kind is "AppConstN" or "AppValN"
                ? string.Join(",", arguments.AsSpan((int)b, arity & 0x3F).ToArray())
                : b.ToString(System.Globalization.CultureInfo.InvariantCulture);
            text.Add($"{kind}+{all & ~without} {Get(op, "Target")} {arity} {Get(op, "Arg0")} {Get(op, "A")} {last}");
        }
        return string.Join("\n", text);
    }

    private static object? Store(ValueChecker checker)
        => typeof(ValueChecker).GetField("_sharedCode", Hidden)!.GetValue(checker);

    private static object Part(object store, string name) => store.GetType().GetProperty(name, Hidden)!.GetValue(store)!;

    private static ulong[] Index(object store, string part = "Plans") => (ulong[])Get(Part(store, part), "_index");

    private static (int Plans, int Patterns) Entries(object store)
        => (Index(store).Count(e => e != 0), Index(store, "Patterns").Count(e => e != 0));

    // What the compiler gives where nothing is shared: the same terms in an arena without forks.
    private static Dictionary<ExprId, string> Expected(World world, int seed, int terms, bool wide = false)
    {
        var alone = new World(seed, terms, load: true, wide);
        Assert.Equal(world.Roots, alone.Roots);
        ValueChecker checker = alone.Checker(alone.A);
        var expected = new Dictionary<ExprId, string>();
        foreach (ExprId root in alone.Roots) expected[root] = Text(checker, Compile(checker, root));
        Assert.Null(Store(checker));
        return expected;
    }

    [Fact]
    public void Code_from_the_store_is_the_code_of_the_term()
    {
        const int Terms = 5000;
        var all = new List<string>();
        for (int seed = 1; seed <= 6; seed++)
        {
            var world = new World(seed, Terms);
            Dictionary<ExprId, string> expected = Expected(world, seed, Terms);
            all.AddRange(expected.Values);
            ValueChecker first = world.Checker(), second = world.Checker();
            foreach (ExprId root in world.Roots) Assert.Equal(expected[root], Text(first, Compile(first, root)));
            // Code of its own first, so that nothing lies where it lay in the other checker.
            foreach (ExprId root in world.Roots.Where(r => r.Value >= (uint)world.A.LoadedNodes.Length)) Compile(second, root);
            (int Plans, int Patterns) entries = Entries(Store(first)!);
            Assert.True(entries.Plans > 100 && entries.Patterns > 100);
            foreach (ExprId root in Enumerable.Reverse(world.Roots)) Assert.Equal(expected[root], Text(second, Compile(second, root)));
            Assert.Same(Store(first), Store(second));
            // The index was too small for some. Those are compiled again, and nothing gave way.
            Assert.Equal(entries, Entries(Store(second)!));
        }
        // Every form whose parts are named by position, and both refusals.
        Assert.Contains(all, t => t.StartsWith("refused", StringComparison.Ordinal));
        Assert.Contains(all, t => t.EndsWith("no pattern", StringComparison.Ordinal));
        foreach (string kind in (string[])["AppConstN", "AppValN", "AppConst ", "AppBVar", "Arrow", "Proj", "ExprFallback"])
            Assert.Contains(all, t => t.Contains(kind, StringComparison.Ordinal));
    }

    [Fact]
    public void Checkers_that_fill_the_store_together_agree()
    {
        const int Terms = 6000, Workers = 8;
        for (int seed = 10; seed < 13; seed++)
        {
            var world = new World(seed, Terms);
            Dictionary<ExprId, string> expected = Expected(world, seed, Terms);
            ValueChecker[] checkers = [.. Enumerable.Range(0, Workers).Select(_ => world.Checker())];
            var failures = new List<string>();
            using var start = new Barrier(Workers);
            var threads = Enumerable.Range(0, Workers).Select(w => new Thread(() =>
            {
                try
                {
                    ValueChecker checker = checkers[w];
                    ExprId[] roots = [.. world.Roots];
                    // Pairs of workers go through the terms in the same order.
                    new Random(w / 2).Shuffle(roots);
                    start.SignalAndWait();
                    foreach (ExprId root in roots)
                        if (Text(checker, Compile(checker, root)) is var got && got != expected[root])
                            lock (failures) failures.Add($"{root}: {got}");
                }
                catch (Exception e) { lock (failures) failures.Add(e.ToString()); }
            }, 16 << 20)).ToList();
            threads.ForEach(t => t.Start());
            threads.ForEach(t => t.Join());
            Assert.Empty(failures);
        }
    }

    [Fact]
    public void Another_file_with_the_same_ids_has_a_store_of_its_own()
    {
        const int Terms = 2000;
        World one = new(20, Terms), two = new(21, Terms);
        Dictionary<ExprId, string> expected = Expected(two, 21, Terms);
        ValueChecker first = one.Checker(), second = two.Checker();
        foreach (ExprId root in one.Roots) Compile(first, root);
        int differ = 0;
        foreach (ExprId root in two.Roots)
        {
            string text = Text(second, Compile(second, root));
            Assert.Equal(expected[root], text);
            if (text != Text(first, Compile(first, root))) differ++;
        }
        Assert.True(differ > 100);
        Assert.NotSame(Store(first), Store(second));

        // A checker goes from one arena to the next between rounds. The store follows the terms.
        ExprArena next = two.Fork();
        first.RebindForNextRound(new TypeChecker(new Env(), next) { UseValueChecker = true }, next, next.Levels);
        foreach (ExprId root in two.Roots) Assert.Equal(expected[root], Text(first, Compile(first, root)));
        Assert.Same(Store(first), Store(second));
    }

    // A term taken back leaves its id to another one. The checker of that arena must not find
    // the old plan, and must not leave a new one for the forks that still have the old term.
    [Fact]
    public void A_term_taken_back_is_neither_found_nor_replaced()
    {
        const int Terms = 2000;
        var before = new ExprArena(new LevelArena(), blockShift: 8).Mark();
        var world = new World(30, Terms);
        ExprArena a = world.A;
        Dictionary<ExprId, string> expected = Expected(world, 30, Terms);
        ExprArena fork = world.Fork();
        a.Thaw();
        ValueChecker main = world.Checker(a), other = world.Checker(fork);
        List<ExprId> old = [.. world.Roots];
        foreach (ExprId root in old.Take(old.Count / 2))
        {
            Compile(main, root);
            Compile(other, root);
        }
        object store = Store(other)!;
        (int, int) entries = Entries(store);

        a.RollbackTo(before);
        Assert.Equal(0, a.Count);
        Assert.Empty(a.LoadedNodes);
        world.Roots.Clear();
        world.Fill(31, Terms, load: false);
        var alone = new World(31, Terms, load: false);
        ValueChecker plain = alone.Checker(alone.A);
        int reused = 0;
        foreach (ExprId root in world.Roots)
        {
            string text = Text(main, Compile(main, root));
            Assert.Equal(Text(plain, Compile(plain, root)), text);
            if (expected.TryGetValue(root, out string? was) && was != text) reused++;
        }
        Assert.True(reused > 20);
        Assert.Null(Store(main));
        Assert.Equal(entries, Entries(store));
        foreach (ExprId root in old)
            if (root.Value < (uint)fork.LoadedNodes.Length)
                Assert.Equal(expected[root], Text(other, Compile(other, root)));
        Assert.Same(store, Store(other));
    }

    // Every chunk it may have is there, and more cells were asked for than they hold.
    private static void AssertFull(object code)
    {
        var chunks = (Array)Get(code, "_chunks");
        Assert.All(chunks.Cast<Array?>(), Assert.NotNull);
        Assert.True((long)Get(code, "_given") > (long)chunks.Length * (int)Get(code, "ChunkSize"));
    }

    // Wide plans until the store takes no more. What does not fit is compiled as before.
    [Fact]
    public void A_full_store_keeps_what_it_has()
    {
        const int Terms = 60_000;
        var world = new World(40, Terms, wide: true);
        ValueChecker first = world.Checker(), second = world.Checker();
        var expected = new Dictionary<ExprId, string>();
        foreach (ExprId root in world.Roots) expected[root] = Text(first, Compile(first, root));
        object store = Store(first)!, plans = Part(store, "Plans");
        AssertFull(plans);
        ulong[] index = [.. Index(store)];
        Assert.True(index.Count(e => e != 0) < world.Roots.Count);
        foreach (ExprId root in world.Roots) Assert.Equal(expected[root], Text(second, Compile(second, root)));
        Assert.Equal(index, Index(store));
        AssertFull(plans);
    }

    // Every term of these asks for the same place of the index first.
    [Fact]
    public void Terms_that_share_a_place_are_told_apart()
    {
        const int Terms = 60_000;
        var world = new World(50, Terms);
        ValueChecker first = world.Checker(), second = world.Checker();
        // The same terms with a store of their own, to choose by.
        ValueChecker apart = new World(50, Terms).Checker();
        Compile(first, world.Roots[0]);
        object store = Store(first)!;
        int shift = (int)Get(Part(store, "Plans"), "_shift");
        uint Place(ExprId e) => (e.Value * 0x9E3779B1u) >> shift;
        ExprId[] crowd = world.Roots.Where(r => r.Value < (uint)world.A.LoadedNodes.Length)
            .Distinct().GroupBy(Place).Where(g => g.Count() > 6).MaxBy(g => g.Select(e => Text(apart, Compile(apart, e))).Distinct().Count())!.ToArray();
        Assert.True(crowd.Length > 6);
        var texts = crowd.Select(e => Text(first, Compile(first, e))).ToArray();
        Assert.True(texts.Distinct().Count() > 3);
        for (int i = 0; i < crowd.Length; i++) Assert.Equal(texts[i], Text(second, Compile(second, crowd[i])));
        foreach (string part in (string[])["Plans", "Patterns"])
            Assert.InRange(Index(store, part).Count(e => e != 0 && Place(new ExprId((uint)e)) == Place(crowd[0])), 1, 4);
    }
}
#endif
