// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Numerics;
using System.Reflection;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// Questions a comparison asks before it does any work, in the short form they have in the checker.
/// Each is put beside the long form it stands for, on every case where the two could differ.
/// </summary>
public sealed class EarlyExitTests
{
    private const BindingFlags Hidden = BindingFlags.Instance | BindingFlags.NonPublic;

    private sealed class World
    {
        private readonly NameTable _names = new();
        public LevelArena Levels { get; } = new();
        public ExprArena A { get; }
        public TypeChecker Tc { get; }
        public ExprId T { get; }

        public World()
        {
            A = new ExprArena(Levels, blockShift: 8);
            Tc = new TypeChecker(new Env(), A) { MotiveUniverse = N("w"), UseValueChecker = true };
            T = Axiom("T", A.Sort(Levels.Literal(1)));
            Axiom("a", T);
            Axiom("b", T);
        }

        public ValueChecker Checker
        {
            get
            {
                Assert.False(Tc.IsDefEq(C("a"), C("b")));
                ValueChecker checker = Tc.ValueCheckerForTesting!;
                checker.SetVisibilityForTesting(int.MaxValue);
                return checker;
            }
        }

        public NameId N(string s) => _names.FromParts(s);
        public ExprId C(string s) => A.Const(N(s), []);
        public ExprId V(int i) => A.BVar((uint)i);
        public ConstantInfo Info(string s) => Tc.Environment.Find(N(s))!;
        public ExprId Pi(ExprId d, ExprId b) => A.Forall(N("x"), d, b);
        public ExprId Lam(ExprId d, ExprId b) => A.Lam(N("x"), d, b);

        public ExprId Fun(ExprId result, int from)
        {
            for (int i = 0; i < from; i++) result = Pi(T, result);
            return result;
        }

        public ExprId Under(int binders, ExprId body)
        {
            for (int i = 0; i < binders; i++) body = Lam(T, body);
            return body;
        }

        public ExprId App(ExprId f, params ExprId[] args)
        {
            foreach (ExprId x in args) f = A.App(f, x);
            return f;
        }

        public ExprId Axiom(string name, ExprId type)
        {
            Tc.AddDeclaration(ConstantKind.Axiom, N(name), [], type, null);
            return C(name);
        }

        public void Define(string name, ExprId type, ExprId value)
            => Tc.AddDeclaration(ConstantKind.Definition, N(name), [], type, value);
    }

    private static object? Run(ValueChecker checker, string method, Type[] types, params object?[] arguments)
    {
        try { return typeof(ValueChecker).GetMethod(method, Hidden, types)!.Invoke(checker, arguments); }
        catch (TargetInvocationException e) when (e.InnerException is not null) { throw e.InnerException; }
    }

    private static CheckerMember Field(string name) => new(name);

    // ---- the constant below the binders ----------------------------------

    // More binders than a call binds at once, and more than one byte counts.
    private static readonly int[] Binders = [0, 1, 2, 31, 32, 33, 40, 255, 256, 257];

    private static bool WrittenWith(ExprArena a, ExprId body, int arguments, NameId other)
    {
        int binders = 0;
        for (; binders < arguments && a[body].Tag == ExprKind.Lam; binders++)
        {
            if (binders == 32) return false;
            body = a.BindingBody(body);
        }
        if (a[body].Tag != ExprKind.App) return false;
        ExprId head = a.AppHead(body);
        return a[head].Tag == ExprKind.Const && a.ConstName(head) == other;
    }

    [Fact]
    public void A_call_is_written_with_the_constant_that_its_body_applies()
    {
        var w = new World();
        w.Axiom("g", w.Fun(w.T, 2));
        w.Axiom("k", w.Fun(w.T, 1));
        w.Axiom("G", w.Fun(w.T, 300));
        var bodies = new Dictionary<string, ExprId>
        {
            ["g"] = w.App(w.C("g"), w.C("a"), w.C("b")), ["k"] = w.App(w.C("k"), w.C("a")), ["bare"] = w.C("a"),
            ["inner"] = w.App(w.Lam(w.T, w.App(w.C("g"), w.V(0), w.V(0))), w.C("a")),
        };
        foreach (int n in Binders)
            foreach ((string name, ExprId body) in bodies)
                w.Define($"{name}{n}", w.Fun(w.T, n), w.Under(n, body));
        // A body that is a call of one argument less is a function itself.
        w.Define("part", w.Fun(w.T, 2), w.Under(1, w.App(w.C("g"), w.V(0))));
        ValueChecker checker = w.Checker;
        ValueStore store = checker.StoreForTesting;
        uint a = store.MkConstMono(w.N("a"));
        int yes = 0, no = 0;
        IEnumerable<string> all = bodies.Keys.SelectMany(name => Binders.Select(n => $"{name}{n}")).Append("part");
        foreach (string name in all.ToArray())
            foreach (int arguments in new[] { 1, 2, 3, 30, 31, 32, 33, 34, 40, 41, 255, 256, 257, 258 })
            {
                uint call = store.MkApp(store.MkConstMono(w.N(name)), Enumerable.Repeat(a, arguments).ToArray());
                foreach (string other in new[] { "g", "k", "a", "G" })
                    for (int turn = 0; turn < 2; turn++)
                    {
                        bool expected = WrittenWith(w.A, w.Info(name).Value!.Value, arguments, w.N(other));
                        object? answer = Run(checker, "WrittenWith", [typeof(uint), typeof(ConstantInfo), typeof(ConstantInfo)], call, w.Info(name), w.Info(other));
                        Assert.True(expected.Equals(answer), $"{name} of {arguments} arguments, {other}: {answer}");
                        if (expected) yes++; else no++;
                    }
            }
        Assert.True(yes > 100 && no > 100, $"{yes}, {no}");
        // A constant alone is no call, and an axiom is written with nothing.
        Assert.Equal(false, Run(checker, "WrittenWith", [typeof(uint), typeof(ConstantInfo), typeof(ConstantInfo)], store.MkConstMono(w.N("g0")), w.Info("g0"), w.Info("g")));
        Assert.Equal(false, Run(checker, "WrittenWith", [typeof(uint), typeof(ConstantInfo), typeof(ConstantInfo)], a, w.Info("a"), w.Info("g")));
    }

    // A bound variable and a constant can have the same number.
    [Fact]
    public void A_body_that_applies_a_variable_is_written_with_no_constant()
    {
        var w = new World();
        ExprId function = w.Fun(w.T, 1);
        const int binders = 30;
        string[] others = ["T", "a", "b"];
        Assert.All(others, name => Assert.InRange(w.N(name).Value, 0, binders - 1));
        foreach (string name in others)
        {
            ExprId type = w.T, value = w.App(w.V(w.N(name).Value), w.C("a"));
            for (int i = 0; i < binders; i++) (type, value) = (w.Pi(function, type), w.Lam(function, value));
            w.Define("by" + name, type, value);
        }
        ValueChecker checker = w.Checker;
        ValueStore store = checker.StoreForTesting;
        uint[] arguments = Enumerable.Repeat(store.MkConstMono(w.N("a")), binders).ToArray();
        foreach (string name in others)
            Assert.Equal(false, Run(checker, "WrittenWith", [typeof(uint), typeof(ConstantInfo), typeof(ConstantInfo)],
                store.MkApp(store.MkConstMono(w.N("by" + name)), arguments), w.Info("by" + name), w.Info(name)));
    }

    // One unfolding of a definition that is a recursor call gives that call. Another recursor, a
    // body that is no call of one, and a call with arguments missing are all refused.
    [Fact]
    public void One_step_leads_to_the_recursor_or_to_nothing()
    {
        var w = new World();
        ExprId type = w.A.Sort(w.Levels.Literal(1));
        foreach (string name in new[] { "I", "J" })
            w.Tc.AddInductive(new InductiveDecl(w.N(name), [], type, 0, 0, [new ConstructorDecl(w.N("mk" + name), w.C(name))]), w.N("rec" + name));
        LevelId one = w.Levels.Literal(1);
        ExprId Recursor(string name, ExprId major) => w.App(w.A.Const(w.N("rec" + name), [one]), w.Lam(w.C(name), w.T), w.C("a"), major);
        w.Axiom("i", w.C("I"));
        w.Axiom("j", w.C("J"));
        foreach (int extra in new[] { 0, 1, 40, 256 })
            foreach (string name in new[] { "I", "J" })
                w.Define($"by{name}{extra}", w.Fun(w.Pi(w.C(name), w.T), extra), w.Under(extra, w.Lam(w.C(name), Recursor(name, w.V(0)))));
        w.Axiom("k", w.Fun(w.T, 1));
        w.Define("plain", w.Pi(w.C("I"), w.T), w.Lam(w.C("I"), w.App(w.C("k"), w.C("a"))));
        ValueChecker checker = w.Checker;
        ValueStore store = checker.StoreForTesting;
        uint Value(ExprId e) => (uint)Run(checker, "Eval", [typeof(ExprId), typeof(uint), typeof(uint)], e, ValueStore.EmptyEnv, ValueStore.EmptySub)!;
        var goal = new Dictionary<string, uint> { ["I"] = Value(Recursor("I", w.C("i"))), ["J"] = Value(Recursor("J", w.C("j"))) };
        Type u = typeof(uint), info = typeof(ConstantInfo);
        int yes = 0;
        foreach (int extra in new[] { 0, 1, 40, 256 })
            foreach (string name in new[] { "I", "J" })
                foreach (string other in new[] { "I", "J" })
                    foreach (int missing in new[] { 0, 1 })
                    {
                        uint major = store.MkConstMono(w.N(name == "I" ? "i" : "j")), a = store.MkConstMono(w.N("a"));
                        uint[] arguments = [.. Enumerable.Repeat(a, extra), major];
                        if (arguments.Length == missing) continue;
                        uint call = store.MkApp(store.MkConstMono(w.N($"by{name}{extra}")), arguments.AsSpan(missing));
                        bool expected = missing == 0 && name == other;
                        Assert.Equal(expected, Run(checker, "UnfoldsToRecursor", [u, u, info, info], call, goal[other], w.Info($"by{name}{extra}"), w.Info("rec" + other)));
                        Assert.Equal(expected, Run(checker, "UnfoldsToRecursor", [u, u, info, info], goal[other], call, w.Info("rec" + other), w.Info($"by{name}{extra}")));
                        if (expected) yes++;
                    }
        Assert.Equal(8, yes);
        uint simple = store.MkApp1(store.MkConstMono(w.N("plain")), store.MkConstMono(w.N("i")));
        Assert.Equal(false, Run(checker, "UnfoldsToRecursor", [u, u, info, info], simple, goal["I"], w.Info("plain"), w.Info("recI")));
    }

    // A chain starts at a projection and at a call that has all the arguments of a definition that projects.
    [Fact]
    public void A_chain_starts_where_a_field_is_read()
    {
        var w = new World();
        ExprId type = w.A.Sort(w.Levels.Literal(1));
        w.Tc.AddInductive(new InductiveDecl(w.N("S"), [], type, 0, 0, [new ConstructorDecl(w.N("mkS"), w.Pi(w.T, w.Pi(w.T, w.C("S"))))]), w.N("recS"));
        w.Axiom("s", w.C("S"));
        for (int n = 0; n < 4; n++)
        {
            w.Define($"read{n}", w.Fun(w.Pi(w.C("S"), w.T), n), w.Under(n, w.Lam(w.C("S"), w.A.Proj(w.N("S"), 1, w.V(0)))));
            w.Define($"other{n}", w.Fun(w.Pi(w.C("S"), w.T), n), w.Under(n, w.Lam(w.C("S"), w.C("a"))));
        }
        ValueChecker checker = w.Checker;
        ValueStore store = checker.StoreForTesting;
        uint a = store.MkConstMono(w.N("a"));
        Type[] types = [typeof(uint), typeof(ConstantInfo).MakeByRefType()];
        for (int n = 0; n < 4; n++)
            for (int arguments = 1; arguments < 7; arguments++)
                foreach (string kind in new[] { "read", "other" })
                {
                    uint call = store.MkApp(store.MkConstMono(w.N($"{kind}{n}")), Enumerable.Repeat(a, arguments).ToArray());
                    Assert.Equal(kind == "read" && arguments > n, Run(checker, "StartsChain", types, call, null));
                }
        Assert.Equal(false, Run(checker, "StartsChain", types, a, null));
        Assert.Equal(false, Run(checker, "StartsChain", types, store.MkApp1(store.MkConstMono(w.N("T")), a), null));
        uint field = (uint)Run(checker, "Eval", [typeof(ExprId), typeof(uint), typeof(uint)], w.A.Proj(w.N("S"), 0, w.C("s")), ValueStore.EmptyEnv, ValueStore.EmptySub)!;
        Assert.Equal(true, Run(checker, "StartsChain", types, field, null));
        Assert.Equal(true, Run(checker, "StartsChain", types, store.MkApp1(field, a), null));
    }

    // ---- the limits of a trial -------------------------------------------

    [Fact]
    public void A_trial_brings_the_limits_to_where_counting_them_afresh_does()
    {
        ValueChecker checker = new World().Checker;
        string[] names = ["_deadline", "_boundLimit", "_burnLimit"];
        var random = new Random(333);
        PropertyInfo fuel = typeof(ValueChecker).GetProperty("_fuel", Hidden)!, deadline = typeof(ValueChecker).GetProperty("_earlyDeadline", Hidden)!;
        object[] State() => names.Select(n => Field(n).GetValue(checker)!).ToArray();
        long[] ends = [0, 1, 32, 4096, 1L << 40, long.MaxValue - 1, long.MaxValue];
        object noLimit = Field("_maxTraverseSteps").GetValue(checker)!;
        var seen = new HashSet<long>();
        for (int n = 0; n < 3000; n++)
        {
            long Pick() => random.Next(2) == 0 ? ends[random.Next(ends.Length)] : random.NextInt64(1, 100_000);
            long burned = random.NextInt64(0, 10_000);
            Field("_fuelBurned").SetValue(checker, burned);
            Field("_nextPoll").SetValue(checker, Pick());
            Field("_maxTraverseSteps").SetValue(checker, random.Next(4) == 0 ? Pick() : noLimit);
            deadline.SetValue(checker, long.MaxValue);
            fuel.SetValue(checker, Pick());
            object[] before = State();
            long end = Math.Min(burned + Pick() % 5000, long.MaxValue - 1);
            deadline.SetValue(checker, end);
            object[] expected = State();
            deadline.SetValue(checker, long.MaxValue);
            Assert.Equal(before, State());
            Run(checker, "BeginTrial", [typeof(long)], end);
            Assert.Equal(expected, State());
            seen.Add((long)expected[2]);
            deadline.SetValue(checker, long.MaxValue);
            Assert.Equal(before, State());
        }
        Assert.True(seen.Count > 500);
    }

    // ---- literals ---------------------------------------------------------

    [Fact]
    public void A_literal_has_the_value_of_its_number_or_text()
    {
        var w = new World();
        BigInteger[] numbers = [0, 1, 2, 62, 63, 64, 65, 1000, uint.MaxValue, 1UL << 32, ulong.MaxValue, (BigInteger)ulong.MaxValue + 1, BigInteger.Pow(2, 200)];
        string[] texts = ["", "0", "1", "63", "abc"];
        ExprId[] terms = [.. numbers.Select(w.A.NatLit), .. texts.Select(w.A.StrLit)];
        ValueChecker checker = w.Checker;
        ValueStore store = checker.StoreForTesting;
        var values = new Dictionary<uint, ExprId>();
        // In both orders: the first time a number has no value yet.
        foreach (ExprId term in terms.Concat(terms.Reverse()))
        {
            uint value = (uint)Run(checker, "EvalLiteral", [typeof(ExprId)], term)!;
            Assert.Equal(store.MkLiteral(w.A.Literal(term)), value);
            Assert.True(values.TryAdd(value, term) || values[value] == term);
        }
        Assert.Equal(terms.Length, values.Count);
        Assert.Throws<InvalidOperationException>(() => Run(checker, "EvalLiteral", [typeof(ExprId)], w.C("a")));
    }

    [Fact]
    public void A_fork_reads_its_own_literals_and_those_before_it()
    {
        var levels = new LevelArena();
        var parent = new ExprArena(levels, blockShift: 8);
        ExprId[] old = [parent.NatLit(5), parent.StrLit("five"), parent.NatLit(BigInteger.Pow(10, 40))];
        parent.Freeze();
        ExprArena fork = parent.Fork(levels.Fork());
        ExprId[] own = [fork.NatLit(6), fork.StrLit("six"), fork.NatLit(BigInteger.Pow(10, 41))];
        foreach (ExprId term in old.Concat(own))
        {
            LiteralValue whole = fork.Literal(term);
            ref readonly LiteralValue there = ref fork.LiteralInPlace(term);
            Assert.Equal((whole.Kind, whole.IsBig, whole.Small, whole.Big, whole.Str), (there.Kind, there.IsBig, there.Small, there.Big, there.Str));
        }
        Assert.Equal([5UL, 6UL], new[] { fork.LiteralInPlace(old[0]).Small, fork.LiteralInPlace(own[0]).Small });
    }

    // ---- the mark for a constant that is not there -------------------------

#if DIESIS_PLACES
    // The mark after a comparison is what it was before or what the comparison read, and only
    // what the comparison itself read keeps its answer from being remembered.
    [Theory]
    [InlineData(false, false)]
    [InlineData(false, true)]
    [InlineData(true, false)]
    [InlineData(true, true)]
    public void A_comparison_leaves_the_mark_and_the_memo_right(bool outer, bool inner)
    {
        foreach (bool equal in new[] { true, false })
        {
            var w = new World();
            w.Define("id", w.Fun(w.T, 1), w.Lam(w.T, w.V(0)));
            w.Axiom("f", w.Fun(w.T, 1));
            w.Axiom("later", w.Fun(w.T, 1));
            ValueChecker checker = w.Checker;
            ValueStore store = checker.StoreForTesting;
            uint Call(string f, uint x) => store.MkApp1(store.MkConstMono(w.N(f)), x);
            uint a = store.MkConstMono(w.N("a")), b = store.MkConstMono(w.N("b")), head = store.MkConstMono(w.N(inner ? "later" : "f"));
            uint left = store.MkApp1(head, Call("id", a)), right = store.MkApp1(head, equal ? a : b);
            checker.SetVisibilityForTesting(w.Info("later").Order);
            Field("_absentRead").SetValue(checker, outer);
            Assert.Equal(equal, Run(checker, "IsDefEq", [typeof(uint), typeof(uint)], left, right));
            Assert.Equal(outer | inner, Field("_absentRead").GetValue(checker));
            ValueStore.Conversion kept = store.LookupConversion(ValueStore.ConversionKey(left, right));
            Assert.Equal(inner ? ValueStore.Conversion.Unknown : equal ? ValueStore.Conversion.Equal : ValueStore.Conversion.Failed, kept);
            // The arguments read nothing absent, so their answer is kept in any case.
            Assert.Equal(equal, store.LookupConversion(ValueStore.ConversionKey(Call("id", a), equal ? a : b)) == ValueStore.Conversion.Equal || Call("id", a) == a);
        }
    }
#endif

    // ---- arguments that failed before ---------------------------------------

    // A failed pair is remembered itself, except in eager mode and after reading something absent.
    // Only there its arguments are asked about, and a yes compares nothing.
    [Theory]
    [InlineData(false, false)]
    [InlineData(false, true)]
    [InlineData(true, false)]
    [InlineData(true, true)]
    public void Arguments_that_failed_are_asked_about_where_the_pair_is_not_remembered(bool eager, bool absent)
    {
        var w = new World();
        w.Define("d", w.Fun(w.T, 1), w.Lam(w.T, w.V(0)));
        ValueChecker checker = w.Checker;
        ValueStore store = checker.StoreForTesting;
        uint head = store.MkConstMono(w.N("d")), t = store.MkApp1(head, store.MkConstMono(w.N("a"))), s = store.MkApp1(head, store.MkConstMono(w.N("b")));
        Field("_eagerReduce").SetValue(checker, eager);
        Field("_absentMet").SetValue(checker, absent);
        Type u = typeof(uint);
        long Checks() => (long)typeof(ValueChecker).GetProperties(Hidden | BindingFlags.Public).Single(p => p.Name == "SameHeadArgumentChecks").GetValue(checker)!;
        for (int turn = 0; turn < 3; turn++)
        {
            long before = Checks();
            Assert.Equal(false, Run(checker, "ArgumentsEqualWithinSteps", [u, u, typeof(ConstantInfo), typeof(int)], t, s, w.Info("d"), 0));
            Assert.Equal(turn == 0 || !(eager || absent) ? 1 : 0, Checks() - before);
        }
    }

    // Calls inside calls that differ at the bottom. Every level tries the arguments and then
    // unfolds, so without the question the work would double from one level to the next.
    [Fact]
    public void Nested_calls_that_differ_do_not_double_the_work_in_eager_mode()
    {
        long Steps(int depth)
        {
            var w = new World();
            w.Axiom("g", w.Fun(w.T, 2));
            w.Define("d", w.Fun(w.T, 1), w.Lam(w.T, w.App(w.C("g"), w.V(0), w.V(0))));
            ValueChecker checker = w.Checker;
            ValueStore store = checker.StoreForTesting;
            uint head = store.MkConstMono(w.N("d")), t = store.MkConstMono(w.N("a")), s = store.MkConstMono(w.N("b"));
            for (int i = 0; i < depth; i++) (t, s) = (store.MkApp1(head, t), store.MkApp1(head, s));
            Field("_eagerReduce").SetValue(checker, true);
            long before = (long)Field("_fuelBurned").GetValue(checker)!;
            Assert.Equal(false, Run(checker, "IsDefEq", [typeof(uint), typeof(uint)], t, s));
            return (long)Field("_fuelBurned").GetValue(checker)! - before;
        }
        long ten = Steps(10), fourteen = Steps(14);
        Assert.True(fourteen < 4 * ten, $"{ten}, {fourteen}");
    }

    // ---- families that clash -----------------------------------------------

    private static readonly string[] Heads = ["I", "J", "p", "q"];

    [Fact]
    public void Families_clash_where_the_whole_search_finds_them()
    {
        var w = new World();
        ExprId type = w.A.Sort(w.Levels.Literal(1));
        foreach (string name in new[] { "I", "J" })
            w.Tc.AddInductive(new InductiveDecl(w.N(name), [], w.Pi(w.T, type), 1, 0, [new ConstructorDecl(w.N("mk" + name), w.Pi(w.T, w.App(w.C(name), w.V(0))))]), w.N("rec" + name));
        foreach (string name in new[] { "p", "q" }) w.Axiom(name, w.Pi(w.T, type));
        ValueChecker checker = w.Checker;
        ValueStore store = checker.StoreForTesting;
        uint a = store.MkConstMono(w.N("a")), b = store.MkConstMono(w.N("b")), g = store.MkConstMono(w.N("p"));
        uint[] choice = [a, b, .. Heads.SelectMany(n => new[] { a, b }.Select(x => store.MkApp1(store.MkConstMono(w.N(n)), x)))];
        var random = new Random(333);
        Type u = typeof(uint), i = typeof(int);
        int yes = 0, no = 0;
        for (int n = 0; n < 8000; n++)
        {
            int count = random.Next(1, 6), start = random.Next(count);
            uint[] x = Enumerable.Range(0, count).Select(_ => choice[random.Next(choice.Length)]).ToArray();
            uint[] y = x.Select(v => random.Next(2) == 0 ? v : choice[random.Next(choice.Length)]).ToArray();
            uint t = store.MkApp(g, x), s = store.MkApp(g, y);
            bool Clash(int at)
            {
                string l = Head(x[at]), r = Head(y[at]);
                return l != r && (l is "I" or "J") && (r is "I" or "J");
            }
            string Head(uint v) { int k = Array.IndexOf(choice, v); return k < 2 ? "" : Heads[(k - 2) / 2]; }
            bool expected = Enumerable.Range(start, count - start).Any(at => at < count - 1 && Clash(at));
            int from = (int)Run(checker, "FirstOtherConstants", [u, u, i], t, s, start)!;
            bool found = from >= 0 && (bool)Run(checker, "FamiliesClash", [u, u, i], t, s, from)!;
            Assert.Equal(expected, found);
            Assert.Equal(expected, Run(checker, "FamiliesClash", [u, u, i], t, s, start));
            if (expected) yes++; else no++;
        }
        Assert.True(yes > 200 && no > 200, $"{yes}, {no}");
    }

    // Outside a trial and inside one: the arguments are different, none of them is compared,
    // and the failure is recorded. Without a clash the arguments decide.
    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void Arguments_of_families_that_clash_are_different_without_a_comparison(bool insideTrial)
    {
        var w = new World();
        ExprId type = w.A.Sort(w.Levels.Literal(1));
        foreach (string name in new[] { "I", "J" })
            w.Tc.AddInductive(new InductiveDecl(w.N(name), [], w.Pi(w.T, type), 1, 0, [new ConstructorDecl(w.N("mk" + name), w.Pi(w.T, w.App(w.C(name), w.V(0))))]), w.N("rec" + name));
        w.Define("id", w.Fun(w.T, 1), w.Lam(w.T, w.V(0)));
        w.Define("d", w.Pi(type, w.Fun(w.T, 1)), w.Lam(type, w.Lam(w.T, w.V(0))));
        ValueChecker checker = w.Checker;
        ValueStore store = checker.StoreForTesting;
        uint a = store.MkConstMono(w.N("a")), later = store.MkApp1(store.MkConstMono(w.N("id")), a);
        uint Call(string family, uint last) => store.MkApp(store.MkConstMono(w.N("d")), [store.MkApp1(store.MkConstMono(w.N(family)), a), last]);
        if (insideTrial) typeof(ValueChecker).GetProperty("_earlyDeadline", Hidden)!.SetValue(checker, 1L << 40);
        Type u = typeof(uint);
        PropertyInfo checks = typeof(ValueChecker).GetProperties(Hidden | BindingFlags.Public).Single(p => p.Name == "SameHeadArgumentChecks");
        object? Equal(uint t, uint s) => Run(checker, "ArgumentsEqualWithinSteps", [u, u, typeof(ConstantInfo), typeof(int)], t, s, w.Info("d"), 0);
        uint left = Call("I", a), right = Call("J", later);
        object steps = Field("_fuelBurned").GetValue(checker)!;
        long before = (long)checks.GetValue(checker)!;
        Assert.False(store.HasArgFail(left, right));
        Assert.Equal(false, Equal(left, right));
        Assert.Equal(steps, Field("_fuelBurned").GetValue(checker));
        Assert.Equal(1, (long)checks.GetValue(checker)! - before);
        Assert.True(store.HasArgFail(left, right));
        Assert.Equal(true, Equal(left, Call("I", later)));
    }
}
