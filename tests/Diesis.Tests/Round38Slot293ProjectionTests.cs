// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Linq;
using System.Reflection;
using System.Threading;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// What a definition projects is found once and kept with the definition. Every use must read the
/// right argument and the right field, with too few, exactly enough and too many arguments. A
/// definition withdrawn and followed by one whose term has the same number must leave nothing.
/// </summary>
public sealed class Round38Slot293ProjectionTests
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

        internal World()
        {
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

    // One to four records of which one is read, and the field read.
    [Theory]
    [InlineData(1, 0, 0u)]
    [InlineData(1, 0, 1u)]
    [InlineData(2, 0, 0u)]
    [InlineData(2, 1, 0u)]
    [InlineData(3, 1, 1u)]
    [InlineData(4, 0, 1u)]
    [InlineData(4, 2, 0u)]
    [InlineData(4, 3, 1u)]
    public void The_right_argument_and_field_are_read(int count, int read, uint field)
    {
        var w = new World();
        string[] f = ["g", "h", "k", "g"], x = ["a", "b", "c", "d"];
        ExprId type = field == 0 ? w.TT : w.T, value = w.Proj("S", field, w.V((uint)(count - 1 - read)));
        for (int i = 0; i < count; i++) (type, value) = (w.Pi(w.S, type), w.Lam(w.S, value));
        ExprId def = w.Define("def", type, value);
        ExprId[] records = [.. Enumerable.Range(0, count).Select(i => w.MkS(f[i], x[i]))];
        for (int round = 0; round < 3; round++)
        {
            ExprId call = w.App(def, records);
            for (int i = 0; i < 4; i++)
            {
                ExprId other = w.C(field == 0 ? f[i] : x[i]);
                if (other == w.C(field == 0 ? f[read] : x[read])) w.Equal(call, other); else w.Differ(call, other);
            }
            // The same with the function applied once more.
            if (field == 0)
            {
                w.Equal(w.App(call, w.C("a")), w.Call(f[read], "a"));
                w.Differ(w.App(call, w.C("a")), w.Call(f[read], "b"));
                w.Differ(w.App(call, w.C("a")), w.Call(f[(read + 1) % 3], "a"));
            }
            // A record that is no constructor's stays as it is, and only the one read counts.
            for (int i = 0; i < count; i++)
            {
                ExprId[] open = [.. records], also = [.. records];
                (open[i], also[i]) = (w.C("p"), w.C("q"));
                if (i == read)
                {
                    w.Equal(w.App(def, open), w.Proj("S", field, w.C("p")));
                    w.Differ(w.App(def, open), w.App(def, also));
                }
                else w.Equal(w.App(def, open), w.App(def, also));
            }
        }
    }

    [Fact]
    public void With_too_few_arguments_nothing_is_read()
    {
        var w = new World();
        ExprId first = w.Define("first", w.Pi(w.S, w.Pi(w.S, w.T)), w.Lam(w.S, w.Lam(w.S, w.Proj("S", 1, w.V(1)))));
        ExprId second = w.Define("second", w.Pi(w.S, w.Pi(w.S, w.T)), w.Lam(w.S, w.Lam(w.S, w.Proj("S", 1, w.V(0)))));
        for (int round = 0; round < 2; round++)
        {
            w.Differ(first, second);
            w.Differ(w.App(first, w.C("p")), w.App(first, w.C("q")));
            w.Equal(w.App(second, w.C("p")), w.App(second, w.C("q")));
            w.Equal(w.App(first, w.MkS("g", "a")), w.Lam(w.S, w.C("a")));
            w.Differ(w.App(first, w.MkS("g", "a")), w.Lam(w.S, w.C("b")));
            w.Equal(w.App(second, w.MkS("g", "a")), w.Lam(w.S, w.Proj("S", 1, w.V(0))));
            w.Differ(w.App(second, w.MkS("g", "a")), w.Lam(w.S, w.C("a")));
            w.Equal(w.App(first, w.MkS("g", "a"), w.C("q")), w.C("a"));
            w.Equal(w.App(second, w.C("q"), w.MkS("g", "a")), w.C("a"));
        }
    }

    [Fact]
    public void Values_that_do_more_than_project_are_unfolded_in_full()
    {
        var w = new World();
        ExprId wrapped = w.Define("wrapped", w.Pi(w.S, w.T), w.Lam(w.S, w.App(w.C("k"), w.Proj("S", 1, w.V(0)))));
        ExprId fixedOne = w.Define("fixedOne", w.Pi(w.S, w.T), w.Lam(w.S, w.Proj("S", 1, w.C("p"))));
        ExprId nested = w.Define("nested", w.Pi(w.U, w.T), w.Lam(w.U, w.Proj("S", 1, w.Proj("U", 0, w.V(0)))));
        ExprId bare = w.Define("bare", w.T, w.Proj("S", 1, w.MkS("g", "b")));
        ExprId r = w.MkS("g", "a");
        for (int round = 0; round < 2; round++)
        {
            w.Equal(w.App(wrapped, r), w.Call("k", "a"));
            w.Differ(w.App(wrapped, r), w.C("a"));
            w.Equal(w.App(fixedOne, r), w.Proj("S", 1, w.C("p")));
            w.Differ(w.App(fixedOne, r), w.C("a"));
            w.Equal(w.App(nested, w.MkU(r, w.C("p"))), w.C("a"));
            w.Differ(w.App(nested, w.MkU(w.C("p"), r)), w.C("a"));
            w.Equal(bare, w.C("b"));
            w.Differ(bare, w.C("a"));
        }
    }

    [Fact]
    public void Chains_through_two_records_end_at_the_right_field()
    {
        var w = new World();
        ExprId left = w.Define("left", w.Pi(w.U, w.S), w.Lam(w.U, w.Proj("U", 0, w.V(0))));
        ExprId right = w.Define("right", w.Pi(w.U, w.S), w.Lam(w.U, w.Proj("U", 1, w.V(0))));
        ExprId fun = w.Define("fun", w.Pi(w.S, w.TT), w.Lam(w.S, w.Proj("S", 0, w.V(0))));
        ExprId both = w.MkU(w.MkS("g", "a"), w.MkS("h", "b")), x = w.C("c");
        for (int round = 0; round < 3; round++)
        {
            w.Equal(w.App(fun, w.App(left, both), x), w.Call("g", "c"));
            w.Equal(w.App(fun, w.App(right, both), x), w.Call("h", "c"));
            w.Differ(w.App(fun, w.App(left, both), x), w.App(fun, w.App(right, both), x));
            w.Differ(w.App(fun, w.App(left, w.C("u")), x), w.App(fun, w.App(right, w.C("u")), x));
            w.Differ(w.App(fun, w.App(left, w.C("u")), x), w.App(fun, w.App(left, w.C("v")), x));
            w.Equal(w.App(fun, w.App(left, w.C("u")), x), w.App(w.Proj("S", 0, w.Proj("U", 0, w.C("u"))), x));
        }
    }

    // The chain comes to a definition that has one argument and takes two.
    [Fact]
    public void A_chain_stops_at_a_projection_with_too_few_arguments()
    {
        var w = new World();
        ExprId two = w.Define("two", w.Pi(w.S, w.TT), w.Lam(w.S, w.Lam(w.T, w.Proj("S", 1, w.V(1)))));
        ExprId fun = w.Define("fun", w.Pi(w.S, w.TT), w.Lam(w.S, w.Proj("S", 0, w.V(0))));
        ExprId Held(string s) => w.App(fun, w.App(w.C("mkS"), w.App(two, w.C(s)), w.C("a")));
        for (int round = 0; round < 3; round++)
        {
            w.Equal(Held("p"), w.App(two, w.C("p")));
            w.Differ(Held("p"), w.App(two, w.C("q")));
            w.Differ(Held("p"), Held("q"));
            w.Differ(Held("p"), w.C("g"));
            w.Equal(Held("p"), w.Lam(w.T, w.Proj("S", 1, w.C("p"))));
            w.Differ(Held("p"), w.Lam(w.T, w.Proj("S", 1, w.C("q"))));
            w.Equal(w.App(Held("p"), w.C("b")), w.Proj("S", 1, w.C("p")));
            w.Differ(w.App(Held("p"), w.C("b")), w.C("b"));
        }
    }

    // The two definitions have the same name and the number of their terms is the same.
    [Fact]
    public void A_withdrawn_definition_leaves_nothing_to_its_successor()
    {
        var w = new World();
        ExprId r = w.MkS("g", "a"), s = w.MkS("h", "b"), type = w.Pi(w.S, w.Pi(w.S, w.T));
        w.Lam(w.S, w.V(0));
        ExprArena.ArenaMark mark = w.A.Mark();
        ExprId? number = null;
        for (int round = 0; round < 6; round++)
        {
            bool first = round % 2 == 0, projects = round != 3;
            ExprId body = projects ? w.Proj("S", 1, w.V(first ? 1u : 0u)) : w.App(w.C("k"), w.C("c"));
            ExprId value = w.Lam(w.S, w.Lam(w.S, body));
            if (projects) Assert.Equal(number ??= value, value);
            ExprId def = w.Define("def", type, value);
            string want = first ? "a" : "b", not = first ? "b" : "a";
            for (int i = 0; i < 2; i++)
            {
                if (projects) w.Equal(w.App(def, r, s), w.C(want));
                else w.Equal(w.App(def, r, s), w.Call("k", "c"));
                w.Differ(w.App(def, r, s), w.C(not));
            }
            Assert.Throws<TypeCheckException>(() => w.Define("bad", w.TT, w.App(def, r)));
            w.Env.Withdraw(w.N("def"));
            w.A.RollbackTo(mark);
        }
    }

#if DIESIS_V5
    private static ProjectionCode Find(World w, ConstantInfo info)
        => (ProjectionCode)typeof(ValueChecker).GetMethod("FindProjection", Hidden)!.Invoke(Checker(w), [info])!;
    private static ValueChecker Checker(World w)
    {
        w.Equal(w.C("a"), w.C("a"));
        return w.Tc.ValueCheckerForTesting!;
    }
    private static ConstantInfo Info(World w, string name, ExprId value)
        => new(ConstantKind.Definition, w.N(name), [], w.T, value, ReducibilityKind.Regular, 1);

    [Fact]
    public void Terms_made_since_the_last_mark_are_read_but_not_kept()
    {
        var w = new World();
        ExprId old = w.Lam(w.S, w.Proj("S", 1, w.V(0)));
        w.A.Mark();
        ExprId young = w.Lam(w.S, w.Proj("S", 0, w.V(0)));
        ConstantInfo kept = Info(w, "kept", old), passing = Info(w, "passing", young);
        for (int i = 0; i < 2; i++)
        {
            ProjectionCode code = Find(w, kept), other = Find(w, passing);
            Assert.Equal((1, 0, 1u, w.N("S")), (code.Arity, code.Source, code.Field, code.Structure));
            Assert.Equal((1, 0, 0u, w.N("S")), (other.Arity, other.Source, other.Field, other.Structure));
            Assert.Same(code, kept.Projection);
            Assert.Null(passing.Projection);
        }
    }

    [Fact]
    public void Threads_that_ask_at_once_all_read_whole_and_equal_answers()
    {
        var w = new World();
        const int count = 400, threads = 8;
        var infos = new ConstantInfo[count];
        for (int i = 0; i < count; i++)
        {
            int arity = i % 5 + 1, source = i % arity;
            ExprId value = i % 7 == 6 ? w.C("a") : w.Proj("S", (uint)(i % 2), w.V((uint)(arity - 1 - source)));
            for (int j = 0; j < arity; j++) value = w.Lam(w.S, value);
            infos[i] = Info(w, "i" + i, value);
        }
        w.A.Mark();
        ValueChecker checker = Checker(w);
        var find = typeof(ValueChecker).GetMethod("ProjectionOf", Hidden)!.CreateDelegate<Func<ConstantInfo, ProjectionCode>>(checker);
        using var start = new Barrier(threads);
        int wrong = 0;
        Thread[] all = [.. Enumerable.Range(0, threads).Select(t => new Thread(() =>
        {
            start.SignalAndWait();
            for (int round = 0; round < 20; round++)
                for (int i = 0; i < count; i++)
                {
                    ProjectionCode code = find(infos[i]);
                    int arity = i % 5 + 1;
                    bool right = i % 7 == 6
                        ? code.Arity == 0
                        : (code.Arity, code.Source, code.Field, code.Structure) == (arity, i % arity, (uint)(i % 2), w.N("S"));
                    if (!right) Interlocked.Increment(ref wrong);
                }
        }))];
        foreach (Thread t in all) t.Start();
        foreach (Thread t in all) t.Join();
        Assert.Equal(0, wrong);
    }
#endif
}
