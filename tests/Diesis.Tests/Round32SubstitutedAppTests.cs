// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Linq;
using System.Reflection;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// Values of applications that read universe parameters are kept in a fixed table of exact keys.
/// An answer has to belong to the same term, environment, substitution and store, whichever terms
/// share a place, and shared terms must stay cheap when every place is taken.
/// </summary>
public sealed class Round32SubstitutedAppTests
{
    private const int Atoms = 48;
    private const BindingFlags Hidden = BindingFlags.Instance | BindingFlags.NonPublic;

    private sealed class World
    {
        private int _serial;
        internal NameTable Names { get; } = new();
        internal ExprArena Arena { get; }
        internal TypeChecker Tc { get; }
        internal ExprId T { get; }
        internal ExprId Type { get; }

        internal World(bool useValueChecker)
        {
            var levels = new LevelArena();
            Arena = new ExprArena(levels);
            Tc = new TypeChecker(new Env(), Arena) { UseValueChecker = useValueChecker };
            Type = Arena.Sort(levels.Literal(1));
            Axiom("T", Type);
            T = C("T");
            for (int i = 0; i < Atoms; i++) Axiom("a" + i, T);
            for (int n = 1; n <= 9; n++) Axiom("g" + n, Arrow(n, T));
            Axiom("P", Pi(T, Type));
            Axiom("Q", Pi(Arrow(1, T), Type));
            Axiom("S", Pi(Type, Type));
        }

        internal ExprId V(int index) => Arena.BVar((uint)index);
        internal ExprId C(string name, params ReadOnlySpan<LevelId> levels) => Arena.Const(Names.FromParts(name), levels);
        internal ExprId Atom(int i) => C("a" + i);
        internal ExprId Pi(ExprId domain, ExprId body) => Arena.Forall(Names.FromParts("x"), domain, body);
        internal ExprId Lam(ExprId body) => Arena.Lam(Names.FromParts("x"), T, body);
        internal ExprId Arrow(int arity, ExprId type)
        {
            for (int i = 0; i < arity; i++) type = Pi(T, type);
            return type;
        }
        internal ExprId P(ExprId x) => Arena.App(C("P"), x);
        internal ExprId G(params ReadOnlySpan<ExprId> args) => Apps(C("g" + args.Length), args);
        internal ExprId Apps(ExprId f, params ReadOnlySpan<ExprId> args)
        {
            foreach (ExprId arg in args) f = Arena.App(f, arg);
            return f;
        }
        internal void Axiom(string name, ExprId type, params NameId[] levels)
            => Tc.AddDeclaration(ConstantKind.Axiom, Names.FromParts(name), levels, type, null);
        internal void Define(ExprId type, ExprId value, params NameId[] levels)
            => Tc.AddDeclaration(ConstantKind.Definition, Names.FromParts("d" + _serial++), levels, type, value);
        internal void Reject(ExprId type, ExprId value, params NameId[] levels)
            => Assert.Throws<TypeCheckException>(() => Define(type, value, levels));
        internal string Fresh(string prefix) => prefix + _serial++;
    }

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void Changed_universes_reach_constants_sorts_and_closures(bool useValueChecker)
    {
        var w = new World(useValueChecker);
        LevelArena levels = w.Arena.Levels;
        NameId u = w.Names.FromParts("u"), v = w.Names.FromParts("v");
        LevelId pu = levels.Param(u), pv = levels.Param(v), one = levels.Literal(1), two = levels.Literal(2);
        // N.{u} : T and K.{u} : Sort (u+1) -> T
        w.Axiom("N", w.T, u);
        w.Axiom("K", w.Pi(w.Arena.Sort(levels.Succ(pu)), w.T), u);
        ExprId K(LevelId l, LevelId sort) => w.Arena.App(w.C("K", l), w.Arena.Sort(sort));
        // The last two levels are read below a binder, in a closure and in a dependent type. There
        // x is not read, so the type is written the same way below the telescope.
        ExprId Type(ExprId x, LevelId a, LevelId b, LevelId c, LevelId d) => w.Apps(w.C("S"), w.Pi(
            w.P(w.G(w.G(x, w.C("N", a)), K(b, b))),
            w.Pi(w.Apps(w.C("Q"), w.Lam(w.G(w.V(0), w.C("N", c)))), w.Pi(w.T, w.P(w.G(w.V(0), w.C("N", d)))))));
        w.Axiom("f", w.Pi(w.T, Type(w.V(0), pu, pv, pu, pv)), u, v);
        LevelId[] choices = [one, two, pu, levels.Succ(pv), pv];
        ExprId[] atoms = [w.Atom(0), w.Atom(1)];
        for (int round = 0; round < 2; round++)
            foreach (LevelId a in choices)
                foreach (LevelId b in choices)
                    foreach (ExprId x in atoms)
                    {
                        ExprId call = w.Arena.App(w.C("f", a, b), x);
                        LevelId other = levels.Succ(levels.Succ(levels.Succ(a)));
                        w.Define(Type(x, a, b, a, b), call, u, v);
                        w.Reject(Type(x, other, b, a, b), call, u, v);
                        w.Reject(Type(x, a, other, a, b), call, u, v);
                        w.Reject(Type(x, a, b, other, b), call, u, v);
                        w.Reject(Type(x, a, b, a, other), call, u, v);
                    }
    }

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void Two_substitutions_of_one_term_stay_apart_within_a_declaration(bool useValueChecker)
    {
        var w = new World(useValueChecker);
        LevelArena levels = w.Arena.Levels;
        NameId u = w.Names.FromParts("u");
        LevelId pu = levels.Param(u), one = levels.Literal(1), two = levels.Literal(2);
        w.Axiom("N", w.Arrow(1, w.T), u);
        // f.{u} : (x : T) -> P (g2 (N.{u} x) (g1 (N.{u+1} x)))
        ExprId N(LevelId l, ExprId x) => w.Apps(w.C("N", l), x);
        ExprId Type(LevelId a, LevelId b, ExprId x) => w.P(w.G(N(a, x), w.G(N(levels.Succ(b), x))));
        w.Axiom("f", w.Pi(w.T, Type(pu, pu, w.V(0))), u);
        // pair : (x y : T) -> P x -> P y -> T
        w.Axiom("pair", w.Pi(w.T, w.Pi(w.T, w.Pi(w.P(w.V(1)), w.Pi(w.P(w.V(1)), w.T)))));
        ExprId Arg(LevelId a, LevelId b, ExprId x) => w.Arena.AppArg(Type(a, b, x));
        LevelId[] choices = [LevelArena.Zero, one, two, pu, levels.Succ(pu)];
        for (int round = 0; round < 2; round++)
            foreach (LevelId a in choices)
                foreach (LevelId b in choices)
                {
                    ExprId x = w.Atom(round), fa = w.Apps(w.C("f", a), x), fb = w.Apps(w.C("f", b), x);
                    w.Define(w.T, w.Apps(w.C("pair"), Arg(a, a, x), Arg(b, b, x), fa, fb), u);
                    if (a.Equals(b)) continue;
                    w.Reject(w.T, w.Apps(w.C("pair"), Arg(a, a, x), Arg(a, a, x), fa, fb), u);
                    w.Reject(w.T, w.Apps(w.C("pair"), Arg(b, b, x), Arg(b, b, x), fa, fb), u);
                    w.Reject(w.T, w.Apps(w.C("pair"), Arg(a, b, x), Arg(b, b, x), fa, fb), u);
                    w.Reject(w.T, w.Apps(w.C("pair"), Arg(a, a, x), Arg(b, a, x), fa, fb), u);
                }
    }

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void Domains_read_again_and_again_accept_and_reject_the_same_arguments(bool useValueChecker)
    {
        var w = new World(useValueChecker);
        // One path, two paths, an arrow below an application, a function and a shared part.
        Func<ExprId, ExprId, ExprId>[] shapes =
        [
            (x, y) => w.P(w.G(w.G(x), y)),
            (x, y) => w.P(w.G(w.G(x), w.G(y))),
            (x, y) => w.Apps(w.C("S"), w.Pi(w.P(w.G(x)), w.P(w.G(y)))),
            (x, y) => w.Apps(w.C("Q"), w.Lam(w.G(w.V(0), w.G(x), w.G(y)))),
            (x, y) => w.P(w.G(w.G(x, y), w.G(x, y))),
        ];
        for (int s = 0; s < shapes.Length; s++)
        {
            // Below the unread domain and the function binder the parameters keep their distance.
            ExprId pattern = s == 2
                ? w.Apps(w.C("S"), w.Pi(w.P(w.G(w.V(1))), w.P(w.G(w.V(1)))))
                : s == 3 ? w.Apps(w.C("Q"), w.Lam(w.G(w.V(0), w.G(w.V(2)), w.G(w.V(1))))) : shapes[s](w.V(1), w.V(0));
            w.Axiom("h" + s, w.Pi(w.T, w.Pi(w.T, w.Pi(pattern, w.T))));
            for (int i = 0; i < 6; i++)
                for (int j = 0; j < 6; j++) w.Axiom($"p{s}_{i}_{j}", shapes[s](w.Atom(i), w.Atom(j)));
            for (int round = 0; round < 2; round++)
                for (int i = 0; i < 6; i++)
                    for (int j = 0; j < 6; j++)
                    {
                        ExprId Call(int a, int b) => w.Apps(w.C("h" + s), w.Atom(i), w.Atom(j), w.C($"p{s}_{a}_{b}"));
                        w.Define(w.T, Call(i, j));
                        w.Reject(w.T, Call((i + 1) % 6, j));
                        w.Reject(w.T, Call(i, (j + 1) % 6));
                        w.Define(w.T, Call(i, j));
                    }
        }
    }

#if DIESIS_V5
    private static object? Read(object owner, string name) => owner.GetType().GetField(name, Hidden)!.GetValue(owner);
    private static void Write(object owner, string name, object value) => owner.GetType().GetField(name, Hidden)!.SetValue(owner, value);
    private static object? Run(ValueChecker checker, string name, params object[] args)
        => typeof(ValueChecker).GetMethod(name, Hidden)!.Invoke(checker, args);

    private sealed class Bench
    {
        internal World W { get; } = new(useValueChecker: true);
        internal ValueChecker Checker { get; }
        internal ValueStore Store => (ValueStore)Read(Checker, "_store")!;
        internal Array Table { get; }
        internal ExprId[] Terms { get; }
        internal NameId[] Parameters { get; }

        internal Bench()
        {
            LevelArena levels = W.Arena.Levels;
            Parameters = [W.Names.FromParts("u"), W.Names.FromParts("v")];
            W.Axiom("N", W.Arrow(2, W.T), Parameters);
            LevelId u = levels.Param(Parameters[0]), v = levels.Param(Parameters[1]);
            // N.{u,v} #0 a, N.{v,u} #1 a, g2 (N.{u,v} #0 a) #1 and so on, for every atom a.
            Terms = Enumerable.Range(0, Atoms).SelectMany(i =>
            {
                ExprId near = W.Apps(W.C("N", u, v), W.V(0), W.Atom(i)), far = W.Apps(W.C("N", v, u), W.V(1), W.Atom(i));
                return new[] { near, far, W.G(near, W.V(1)), W.G(W.V(0), far) };
            }).ToArray();
            W.Define(W.T, W.Atom(0));
            Checker = W.Tc.ValueCheckerForTesting!;
            Table = (Array)Read(Checker, "_substitutedApps")!;
        }

        internal uint Sub(int first, int second)
        {
            LevelArena levels = W.Arena.Levels;
            uint list = Store.InternLevelList([levels.Literal(first), levels.Literal(second)]);
            return Store.InternSub(Parameters, list);
        }
        internal uint Env(int first, int second)
            => Store.EnvPush(Store.EnvPush(ValueStore.EmptyEnv, Eval(W.Atom(second), 0, 0)), Eval(W.Atom(first), 0, 0));
        internal uint Eval(ExprId term, uint env, uint sub) => (uint)Run(Checker, "Eval", term, env, sub)!;

        // The value by the definition of evaluation: substitute in the syntax and evaluate that.
        internal uint Expected(ExprId term, (int, int) env, (int, int) sub)
        {
            LevelArena levels = W.Arena.Levels;
            ExprId Go(ExprId e)
            {
                if (W.Arena.Kind(e) == ExprKind.App) return W.Arena.App(Go(W.Arena.AppFn(e)), Go(W.Arena.AppArg(e)));
                if (W.Arena.Kind(e) == ExprKind.BVar) return W.Atom(e.Equals(W.V(0)) ? env.Item1 : env.Item2);
                ReadOnlySpan<LevelId> written = W.Arena.ConstLevels(e);
                if (written.Length == 0) return e;
                bool swapped = levels.ParamName(written[0]) != Parameters[0];
                LevelId a = levels.Literal(sub.Item1), b = levels.Literal(sub.Item2);
                return swapped ? W.C("N", b, a) : W.C("N", a, b);
            }
            return Eval(Go(term), ValueStore.EmptyEnv, ValueStore.EmptySub);
        }

        internal static int Place(ExprId term, uint env, uint sub)
            => (int)typeof(ValueChecker).GetMethod("SubstitutedAppPlace", BindingFlags.Static | BindingFlags.NonPublic)!
                .Invoke(null, [(uint)term.Value, env, sub])!;
        internal uint Entry(int place, string field)
        {
            object slot = Table.GetValue(place)!;
            return Convert.ToUInt32((long)Convert.ToInt64(slot.GetType().GetField(field, Hidden)!.GetValue(slot)) & uint.MaxValue);
        }
        internal bool Holds(ExprId term, uint env, uint sub)
        {
            int place = Place(term, env, sub);
            return Entry(place, "Expr") == (uint)term.Value && Entry(place, "Env") == env && Entry(place, "Sub") == sub
                && Entry(place, "Generation") == (uint)Read(Checker, "_generation")!;
        }

        // Every place taken by an entry of the running declaration that nothing asks for.
        internal void Fill()
        {
            object slot = Activator.CreateInstance(Table.GetType().GetElementType()!)!;
            void Set(string field, object value) => slot.GetType().GetField(field, Hidden)!.SetValue(slot, value);
            Set("Expr", uint.MaxValue);
            Set("Generation", Read(Checker, "_generation")!);
            Set("Order", Read(Checker, "_lastOrder")!);
            for (int i = 0; i < Table.Length; i++) Table.SetValue(slot, i);
        }
        internal int Closures => (int)Read(Store, "_graphCount")!;
    }

    private static readonly (int, int)[] Pairs = [(1, 2), (2, 1), (1, 1), (3, 1)];

    [Fact]
    public void Every_term_environment_and_substitution_has_a_value_of_its_own()
    {
        var b = new Bench();
        for (int round = 0; round < 3; round++)
            foreach (ExprId term in b.Terms)
                foreach (var env in Pairs)
                    foreach (var sub in Pairs)
                        Assert.Equal(b.Expected(term, env, sub), b.Eval(term, b.Env(env.Item1, env.Item2), b.Sub(sub.Item1, sub.Item2)));
        Assert.True(b.Holds(b.Terms[^1], b.Env(3, 1), b.Sub(3, 1)));
    }

    // Two keys with one place, which differ in the term, in the environment and in the substitution.
    private static ((ExprId Term, (int, int) Env, (int, int) Sub) First, (ExprId Term, (int, int) Env, (int, int) Sub) Second) Collision(Bench b)
    {
        var seen = new System.Collections.Generic.Dictionary<int, (ExprId Term, (int, int) Env, (int, int) Sub)>();
        for (int x = 0; x < 40; x++)
            for (int l = 1; l < 9; l++)
                foreach (ExprId term in b.Terms)
                {
                    var key = (term, (x, x + 1), (l, l + 1));
                    int place = Bench.Place(term, b.Env(x, x + 1), b.Sub(l, l + 1));
                    if (!seen.TryAdd(place, key) && seen[place] is var other
                        && !other.Term.Equals(term) && other.Env != key.Item2 && other.Sub != key.Item3)
                        return (other, key);
                }
        throw new InvalidOperationException("No two keys share a place.");
    }

    [Fact]
    public void Terms_that_share_a_place_keep_their_own_values()
    {
        var b = new Bench();
        var (first, second) = Collision(b);
        uint e1 = b.Env(first.Env.Item1, first.Env.Item2), s1 = b.Sub(first.Sub.Item1, first.Sub.Item2);
        uint e2 = b.Env(second.Env.Item1, second.Env.Item2), s2 = b.Sub(second.Sub.Item1, second.Sub.Item2);
        uint v1 = b.Expected(first.Term, first.Env, first.Sub), v2 = b.Expected(second.Term, second.Env, second.Sub);
        Assert.NotEqual(v1, v2);

        // Within one declaration the first stays and the second becomes a closure, found again as one.
        Assert.Equal(v1, b.Eval(first.Term, e1, s1));
        int before = b.Closures;
        Assert.Equal(v2, b.Eval(second.Term, e2, s2));
        Assert.True(b.Closures > before);
        Assert.True(b.Holds(first.Term, e1, s1));
        int after = b.Closures;
        Assert.Equal(v2, b.Eval(second.Term, e2, s2));
        Assert.Equal(v1, b.Eval(first.Term, e1, s1));
        Assert.Equal(after, b.Closures);

        // After the next accepted declaration the place is free, and an old entry still answers.
        Write(b.Checker, "_lastOrder", (int)Read(b.Checker, "_lastOrder")! + 1);
        Assert.Equal(v1, b.Eval(first.Term, e1, s1));
        Assert.Equal(v2, b.Eval(second.Term, e2, s2));
        Assert.True(b.Holds(second.Term, e2, s2));
        Assert.Equal(v1, b.Eval(first.Term, e1, s1));
        Assert.True(b.Holds(second.Term, e2, s2));
    }

    [Fact]
    public void An_application_does_not_replace_the_entry_of_its_own_argument()
    {
        var b = new Bench();
        uint env = b.Env(1, 2), sub = b.Sub(1, 2);
        (ExprId Argument, ExprId Whole) pair = (
            from argument in b.Terms
            from i in Enumerable.Range(0, Atoms * Atoms)
            let whole = b.W.G(argument, b.W.Atom(i % Atoms), b.W.Atom(i / Atoms))
            where Bench.Place(whole, env, sub) == Bench.Place(argument, env, sub)
            select (argument, whole)).First();
        uint value = b.Expected(pair.Whole, (1, 2), (1, 2));
        Assert.Equal(value, b.Eval(pair.Whole, env, sub));
        Assert.True(b.Holds(pair.Argument, env, sub));
        int closures = b.Closures;
        Assert.Equal(value, b.Eval(pair.Whole, env, sub));
        Assert.Equal(b.Expected(pair.Argument, (1, 2), (1, 2)), b.Eval(pair.Argument, env, sub));
        Assert.True(b.Holds(pair.Argument, env, sub));
        Assert.Equal(closures, b.Closures);
    }

    private delegate bool Matcher(uint actual, ExprId pattern, ReadOnlySpan<uint> registers, uint sub);
    private delegate uint Evaluator(ExprId term, in Node node, ReadOnlySpan<uint> registers, uint sub, uint epoch, int slot);

    [Fact]
    public void A_pattern_that_was_evaluated_before_matches_no_other_value()
    {
        var b = new Bench();
        World w = b.W;
        T Bind<T>(string name) where T : Delegate => typeof(ValueChecker).GetMethod(name, Hidden)!.CreateDelegate<T>(b.Checker);
        var matches = Bind<Matcher>("MatchesValRev");
        var evaluate = Bind<Evaluator>("EvalRevMiss");
        uint epoch = (uint)Read(b.Checker, "_revEpoch")!, sub = b.Sub(1, 2);
        // One part to follow, two of them, and one that reads universes.
        foreach (ExprId pattern in new[] { w.G(w.G(w.V(0)), w.V(1)), w.G(w.G(w.V(0)), w.G(w.V(1))), w.G(b.Terms[0], w.V(1)) })
        {
            uint Value(int i, int j) => b.Expected(pattern, (i, j), (1, 2));
            uint[] Registers(int i, int j) => [b.Eval(w.Atom(j), 0, 0), b.Eval(w.Atom(i), 0, 0)];
            bool followed = matches(Value(0, 1), pattern, Registers(0, 1), sub);
            for (int i = 0; i < 6; i++)
            {
                // A match may be missed, but only the pattern's own value is one.
                for (int j = 0; j < 6; j++)
                    Assert.False(matches(Value(i, j), pattern, Registers(j, i + 6), sub));
                Assert.Equal(Value(i, i + 1), evaluate(pattern, in w.Arena[pattern], Registers(i, i + 1), sub, ++epoch, 0));
            }
            Assert.Equal(followed, pattern.Equals(w.G(w.G(w.V(0)), w.V(1))) || pattern.Equals(w.G(b.Terms[0], w.V(1))));
            Assert.False(matches(Value(0, 1), pattern, Registers(0, 1), sub));
        }
    }

    [Theory]
    [InlineData("Expr")]
    [InlineData("Env")]
    [InlineData("Sub")]
    [InlineData("Generation")]
    public void An_entry_that_differs_in_one_part_gives_no_answer(string differs)
    {
        for (int age = 0; age < 2; age++)
        {
            var b = new Bench();
            uint env = b.Env(1, 2), sub = b.Sub(1, 2), generation = (uint)Read(b.Checker, "_generation")!;
            uint value = b.Expected(b.Terms[0], (1, 2), (1, 2));
            int place = Bench.Place(b.Terms[0], env, sub);
            object slot = b.Table.GetValue(place)!;
            void Set(string field, object word) => slot.GetType().GetField(field, Hidden)!.SetValue(slot, word);
            Set("Expr", (uint)b.Terms[0].Value);
            Set("Env", env);
            Set("Sub", sub);
            Set("Generation", generation);
            Set("Order", (int)Read(b.Checker, "_lastOrder")! - age);
            Set("Value", value + 1);
            b.Table.SetValue(slot, place);
            Assert.Equal(value + 1, b.Eval(b.Terms[0], env, sub));
            Set(differs, b.Entry(place, differs) + 1);
            b.Table.SetValue(slot, place);
            Assert.Equal(value, b.Eval(b.Terms[0], env, sub));
            Assert.Equal(value, b.Eval(b.Terms[0], env, sub));
        }
    }

    [Fact]
    public void A_store_that_starts_over_gets_no_value_of_the_old_one()
    {
        var b = new Bench();
        for (int round = 0; round < 6; round++)
        {
            // The same numbers go to other values, environments and substitutions each time.
            for (int i = 0; i < round; i++) { b.Eval(b.W.G(b.W.Atom(30 + i)), 0, 0); b.Sub(20 + i, 7); }
            foreach (ExprId term in b.Terms)
                foreach (var pair in round % 2 == 0 ? Pairs : Pairs.Reverse())
                    Assert.Equal(b.Expected(term, pair, pair), b.Eval(term, b.Env(pair.Item1, pair.Item2), b.Sub(pair.Item1, pair.Item2)));
            Run(b.Checker, "ResetSessionStore");
        }
    }

    [Fact]
    public void A_generation_that_wraps_empties_the_table()
    {
        var b = new Bench();
        uint env = b.Env(1, 2), sub = b.Sub(1, 2);
        b.Eval(b.Terms[0], env, sub);
        int place = Bench.Place(b.Terms[0], env, sub);
        // An entry of the first generation, then the last one before the counter starts again at one.
        object slot = b.Table.GetValue(place)!;
        slot.GetType().GetField("Generation", Hidden)!.SetValue(slot, 1u);
        b.Table.SetValue(slot, place);
        Write(b.Checker, "_generation", uint.MaxValue);
        Run(b.Checker, "ResetSessionStore");
        Assert.Equal(1u, Read(b.Checker, "_generation"));
        Assert.All(Enumerable.Range(0, b.Table.Length), i => Assert.Equal(0u, b.Entry(i, "Generation")));
    }

    [Fact]
    public void A_scratch_store_neither_reads_nor_writes_the_table()
    {
        var b = new Bench();
        uint env = b.Env(1, 2), sub = b.Sub(1, 2);
        int place = Bench.Place(b.Terms[0], env, sub);
        uint value = b.Expected(b.Terms[0], (1, 2), (1, 2));
        b.Fill();
        object poisoned = b.Table.GetValue(place)!;
        foreach ((string field, uint word) in new[] { ("Expr", (uint)b.Terms[0].Value), ("Env", env), ("Sub", sub), ("Value", 1u) })
            poisoned.GetType().GetField(field, Hidden)!.SetValue(poisoned, word);
        b.Table.SetValue(poisoned, place);
        Assert.Equal(1u, b.Eval(b.Terms[0], env, sub));
        Write(b.Checker, "_scratchDepth", 1);
        try { Assert.Equal(value, b.Eval(b.Terms[0], env, sub)); }
        finally { Write(b.Checker, "_scratchDepth", 0); }
        Assert.Equal(1u, b.Entry(place, "Value"));
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void A_term_shared_at_every_level_is_evaluated_once_per_level(bool full)
    {
        var b = new Bench();
        ExprId term = b.Terms[0];
        // Two to the power of 200 paths, so only a memo that forgets nothing finishes.
        for (int i = 0; i < 200; i++) term = b.W.G(term, term);
        uint env = b.Env(1, 2), sub = b.Sub(1, 2);
        if (full) b.Fill();
        uint value = b.Eval(term, env, sub);
        uint plain = b.Expected(b.Terms[0], (1, 2), (1, 2));
        ExprId shared = b.W.G(b.W.V(0), b.W.V(0));
        for (int i = 0; i < 200; i++) plain = b.Eval(shared, b.Store.EnvPush(ValueStore.EmptyEnv, plain), 0);
        Assert.Equal(plain, value);
    }
#endif
}
