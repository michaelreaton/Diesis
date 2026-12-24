// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

#if DIESIS_V5
using System;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// A checked run of leading arguments, and the type of a whole application, are reused under
/// other binders. A variable is compared by its value, a closed argument by its expression,
/// and any other argument only in the environment of the first check. Each case below checks a
/// good application first and then one that differs from it in a single respect.
/// </summary>
public sealed class Round30ArgumentPrefixTests
{
    private sealed class World
    {
        private int _declarations;
        public NameTable Names { get; } = new();
        public LevelArena Levels { get; } = new();
        public ExprArena Arena { get; }
        public TypeChecker Tc { get; }
        public ExprId Type { get; }

        public World()
        {
            Arena = new ExprArena(Levels);
            Tc = new TypeChecker(new Env(), Arena) { UseValueChecker = true };
            Tc.MotiveUniverse = Names.FromParts("motive_u");
            Type = Arena.Sort(Levels.Literal(1));
            Axiom("A", Type);
            Axiom("B", Type);
            Axiom("a0", C("A"));
            Axiom("b0", C("B"));
            Axiom("ab", Pi(C("A"), C("B")));
            Axiom("aa", Pi(C("A"), C("A")));
            Axiom("P", Pi(C("A"), Type));
            Axiom("Q", Pi(C("A"), Type));
        }

        public ExprId V(uint index) => Arena.BVar(index);
        public ExprId C(string name) => Arena.Const(Names.FromParts(name), ReadOnlySpan<LevelId>.Empty);
        public ExprId Pi(ExprId domain, ExprId body) => Arena.Forall(Names.FromParts("x"), domain, body);
        public ExprId Lam(ExprId domain, ExprId body) => Arena.Lam(Names.FromParts("x"), domain, body);
        public ExprId Apps(ExprId f, params ReadOnlySpan<ExprId> args)
        {
            foreach (ExprId arg in args) f = Arena.App(f, arg);
            return f;
        }

        public void Axiom(string name, ExprId type)
            => Tc.AddDeclaration(ConstantKind.Axiom, Names.FromParts(name), [], type, null);

        public void Define(ExprId type, ExprId value)
            => Tc.AddDeclaration(ConstantKind.Definition, Names.FromParts("case" + _declarations++), [], type, value);
    }

    // One argument of g in (a : A) (b : B), read below `shift` more binders.
    private static ExprId Argument(World w, string kind, uint shift) => kind switch
    {
        "a" => w.V(1 + shift),
        "b" => w.V(shift),
        "closed A" => w.C("a0"),
        "closed B" => w.C("b0"),
        "open A" => w.Apps(w.C("aa"), w.V(1 + shift)),
        "open B" => w.Apps(w.C("ab"), w.V(1 + shift)),
        _ => throw new ArgumentOutOfRangeException(nameof(kind)),
    };

    // two (g ...) (fun _ : B => g ...), where the second g sits below another binder.
    private static void Both(World w, ExprId first, ExprId second)
        => w.Define(w.Pi(w.C("A"), w.Pi(w.C("B"), w.C("A"))),
            w.Lam(w.C("A"), w.Lam(w.C("B"), w.Apps(w.C("two"), first, w.Lam(w.C("B"), second)))));

    private static World WithFunction(int parameters)
    {
        var w = new World();
        ExprId type = w.C("A");
        for (int i = 0; i < parameters; i++) type = w.Pi(w.C("A"), type);
        w.Axiom("g", type);
        w.Axiom("two", w.Pi(w.C("A"), w.Pi(w.Pi(w.C("B"), w.C("A")), w.C("A"))));
        return w;
    }

    [Theory]
    [InlineData(2)]
    [InlineData(3)]
    [InlineData(4)]
    [InlineData(5)]
    [InlineData(16)]
    [InlineData(17)]
    [InlineData(31)]
    [InlineData(32)]
    [InlineData(33)]
    public void A_wrong_argument_below_another_binder_is_rejected_at_each_position(int parameters)
    {
        string[] good = ["a", "closed A", "open A"];
        string[] bad = ["b", "closed B", "open B"];
        for (int k = 0; k < parameters; k++)
        {
            World w = WithFunction(parameters);
            ExprId Call(uint shift, string? wrong)
            {
                var args = new ExprId[parameters];
                for (int i = 0; i < parameters; i++)
                    args[i] = Argument(w, wrong != null && i == k ? wrong : good[i % 3], shift);
                return w.Apps(w.C("g"), args);
            }
            Both(w, Call(0, null), Call(1, null));
            foreach (string wrong in bad)
            {
                Assert.Throws<TypeCheckException>(() => Both(w, Call(0, null), Call(1, wrong)));
                // The rejected run must not have been remembered.
                Assert.Throws<TypeCheckException>(() => Both(w, Call(0, wrong), Call(1, null)));
                Assert.Throws<TypeCheckException>(() => Both(w, Call(0, wrong), Call(1, wrong)));
            }
            Both(w, Call(0, null), Call(1, null));
        }
    }

    [Fact]
    public void The_same_index_below_another_binder_names_another_variable()
    {
        World w = WithFunction(4);
        // V(1) is the A outside and the B of the outer lambda inside.
        ExprId call = w.Apps(w.C("g"), w.V(1), w.V(1), w.V(1), w.V(1));
        ExprId shifted = w.Apps(w.C("g"), w.V(2), w.V(2), w.V(2), w.V(2));
        Both(w, call, shifted);
        Assert.Throws<TypeCheckException>(() => Both(w, call, call));
        ExprId later = w.Apps(w.C("g"), w.C("a0"), w.C("a0"), w.C("a0"), w.V(1));
        Assert.Throws<TypeCheckException>(() => Both(w, later, later));
        ExprId nested = w.Apps(w.C("g"), w.C("a0"), w.C("a0"), w.Apps(w.C("aa"), w.V(1)), w.C("a0"));
        Assert.Throws<TypeCheckException>(() => Both(w, nested, nested));
    }

    // dep : (x y z : A) -> (P x) -> R x y z, with R fixed by `result`.
    private static World WithDependent()
    {
        var w = new World();
        w.Axiom("R", w.Pi(w.C("A"), w.Pi(w.C("A"), w.Pi(w.C("A"), w.Type))));
        ExprId Dep(string domain, uint x, uint y, uint z)
            => w.Pi(w.C("A"), w.Pi(w.C("A"), w.Pi(w.C("A"), w.Pi(w.Apps(w.C(domain), w.V(2)),
                w.Apps(w.C("R"), w.V(x), w.V(y), w.V(z))))));
        w.Axiom("dep", Dep("P", 3, 2, 1));
        w.Axiom("sameDomains", Dep("P", 1, 2, 3));
        w.Axiom("otherDomain", Dep("Q", 3, 2, 1));
        // take : (x y z : A) -> R x y z -> (B -> R x y z) -> A
        w.Axiom("take", w.Pi(w.C("A"), w.Pi(w.C("A"), w.Pi(w.C("A"),
            w.Pi(w.Apps(w.C("R"), w.V(2), w.V(1), w.V(0)),
                w.Pi(w.Pi(w.C("B"), w.Apps(w.C("R"), w.V(4), w.V(3), w.V(2))), w.C("A")))))));
        return w;
    }

    // Under (x y z : A) (p : P x), take x y z (dep x y z p) (fun _ : B => name i j k l).
    private static void Dependent(World w, string name, uint i, uint j, uint k, uint l)
    {
        ExprId a = w.C("A"), px = w.Apps(w.C("P"), w.V(2));
        ExprId first = w.Apps(w.C("dep"), w.V(3), w.V(2), w.V(1), w.V(0));
        ExprId second = w.Apps(w.C(name), w.V(i), w.V(j), w.V(k), w.V(l));
        ExprId body = w.Apps(w.C("take"), w.V(3), w.V(2), w.V(1), first, w.Lam(w.C("B"), second));
        w.Define(w.Pi(a, w.Pi(a, w.Pi(a, w.Pi(px, a)))), w.Lam(a, w.Lam(a, w.Lam(a, w.Lam(px, body)))));
    }

    [Fact]
    public void A_whole_application_keeps_the_type_of_its_own_values()
    {
        World w = WithDependent();
        Dependent(w, "dep", 4, 3, 2, 1);
        // y and z occur only in the type of the result.
        Assert.Throws<TypeCheckException>(() => Dependent(w, "dep", 4, 2, 3, 1));
        Assert.Throws<TypeCheckException>(() => Dependent(w, "dep", 4, 3, 3, 1));
        // p : P x does not fit P y.
        Assert.Throws<TypeCheckException>(() => Dependent(w, "dep", 3, 3, 2, 1));
        // The domains and arguments agree, the result does not.
        Assert.Throws<TypeCheckException>(() => Dependent(w, "sameDomains", 4, 3, 2, 1));
        // R z y x is what it returns, so it fits with x and z exchanged only if p : P z.
        Assert.Throws<TypeCheckException>(() => Dependent(w, "sameDomains", 2, 3, 4, 1));
        Assert.Throws<TypeCheckException>(() => Dependent(w, "otherDomain", 4, 3, 2, 1));
        Dependent(w, "dep", 4, 3, 2, 1);
    }

    [Fact]
    public void A_shorter_application_does_not_take_the_type_of_a_longer_one()
    {
        World w = WithFunction(5);
        ExprId a = w.C("A");
        w.Axiom("partial", w.Pi(a, w.Pi(w.Pi(w.C("B"), w.Pi(a, a)), a)));
        ExprId Call(int count, uint x)
        {
            ExprId f = w.C("g");
            for (int i = 0; i < count; i++) f = w.Arena.App(f, w.V(x));
            return f;
        }
        void Check(int first, int second) => w.Define(w.Pi(a, a), w.Lam(a,
            w.Apps(w.C("partial"), Call(first, 0), w.Lam(w.C("B"), Call(second, 1)))));
        Check(5, 4);
        Assert.Throws<TypeCheckException>(() => Check(5, 5));
        Assert.Throws<TypeCheckException>(() => Check(5, 3));
        Assert.Throws<TypeCheckException>(() => Check(4, 4));
        Check(5, 4);
    }

    [Fact]
    public void Universe_parameters_out_of_scope_are_rejected_after_a_closed_run()
    {
        var w = new World();
        NameId u = w.Names.FromParts("u"), v = w.Names.FromParts("v");
        LevelId lu = w.Levels.Param(u), lv = w.Levels.Param(v);
        ExprId SortOf(LevelId l) => w.Arena.Sort(w.Levels.Succ(l));
        // T.{u} : Type u, t.{u} : T.{u}, poly.{u} : (α : Type u) -> α -> α -> α -> α
        w.Tc.AddDeclaration(ConstantKind.Axiom, w.Names.FromParts("T"), [u], SortOf(lu), null);
        ExprId T(LevelId l) => w.Arena.Const(w.Names.FromParts("T"), [l]);
        w.Tc.AddDeclaration(ConstantKind.Axiom, w.Names.FromParts("poly"), [u],
            w.Pi(SortOf(lu), w.Pi(w.V(0), w.Pi(w.V(1), w.Pi(w.V(2), w.V(3))))), null);
        void Define(string name, NameId[] scope, LevelId head, LevelId type)
        {
            ExprId call = w.Apps(w.Arena.Const(w.Names.FromParts("poly"), [head]), T(type), w.V(0), w.V(0), w.V(0));
            w.Tc.AddDeclaration(ConstantKind.Definition, w.Names.FromParts(name), scope,
                w.Pi(T(type), T(type)), w.Lam(T(type), call));
        }
        Define("good", [u], lu, lu);
        Assert.Throws<TypeCheckException>(() => Define("scope", [], lu, lu));
        Assert.Throws<TypeCheckException>(() => Define("other", [v], lu, lu));
        // The same argument words under another substitution of the head.
        Assert.Throws<TypeCheckException>(() => Define("head", [u, v], lv, lu));
        Define("both", [u, v], lu, lu);
        Define("renamed", [v], lv, lv);
    }

    [Theory]
    [InlineData("a", "open B")]
    [InlineData("closed A", "b")]
    [InlineData("open A", "closed B")]
    public void Every_slot_collision_is_told_apart(string shared, string wrong)
    {
        // The first argument and the substitution alone choose the slot, so every pair below meets
        // in one slot, except where the first argument is open and belongs to its environment.
        World w = WithFunction(6);
        ExprId Call(uint shift, int at, string other)
        {
            var args = new ExprId[6];
            for (int i = 0; i < 6; i++) args[i] = Argument(w, i == at ? other : shared, shift);
            return w.Apps(w.C("g"), args);
        }
        for (int k = 1; k < 6; k++)
        {
            Assert.Throws<TypeCheckException>(() => Both(w, Call(0, -1, ""), Call(1, k, wrong)));
            foreach (string fine in new[] { "a", "closed A", "open A" })
                Both(w, Call(0, -1, ""), Call(1, k, fine));
        }
    }

    [Fact]
    public void Unrelated_first_arguments_that_share_a_slot_are_told_apart()
    {
        // More distinct closed first arguments than there are slots, so runs replace each other
        // and most slots hold a run of an unrelated argument when the next one asks.
        World w = WithFunction(3);
        ExprId a = w.C("A");
        ExprId Call(ExprId first, ExprId last) => w.Apps(w.C("g"), first, w.V(0), last);
        // Every first argument is one step deeper than an earlier one, never deep itself.
        var firsts = new ExprId[20_000];
        firsts[0] = w.C("a0");
        w.Axiom("join", w.Pi(a, w.Pi(a, a)));
        for (int i = 1; i < firsts.Length; i++)
            firsts[i] = w.Apps(w.C("join"), firsts[(i - 1) / 2], firsts[(i - 1) % 128 / 2]);
        ExprId body = w.V(0);
        for (int i = 0; i < firsts.Length; i++)
        {
            body = w.Apps(w.C("join"), Call(firsts[i], w.V(0)), i % 100 == 0 ? w.V(0) : body);
            if (i % 100 != 99) continue;
            w.Define(w.Pi(a, a), w.Lam(a, body));
            foreach (int other in new[] { i, i / 2 })
                Assert.Throws<TypeCheckException>(() =>
                    w.Define(w.Pi(a, a), w.Lam(a, Call(firsts[other], w.C("b0")))));
        }
    }
}
#endif
