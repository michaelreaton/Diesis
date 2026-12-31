// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using Xunit;

namespace Diesis.Tests;

/// <summary>
/// Conversion of binder bodies and codomains under different captured
/// environments, universe substitutions and bound variables. The kernel evaluates
/// these bodies instead of matching their syntax first, so each acceptance
/// has a rejection beside it that differs in one captured value, one level,
/// one bound variable or one head.
/// </summary>
public sealed class ConversionBinderBodyTests
{
    private sealed class Fixture
    {
        public NameTable Names { get; } = new();
        public LevelArena Levels { get; } = new();
        public ExprArena A { get; }
        public Env Env { get; } = new();
        public TypeChecker Tc { get; }
        public ExprId T { get; }

        public Fixture()
        {
            A = new ExprArena(Levels);
            Tc = new TypeChecker(Env, A) { MotiveUniverse = Names.FromParts("u_motive"), UseValueChecker = true };
            Axiom("T", Type0);
            T = C("T");
            foreach (string n in new[] { "a", "b", "c" }) Axiom(n, T);
            Axiom("f", Arrow(T, T));
            Axiom("g", Arrow(T, Arrow(T, T)));
            Axiom("h", Arrow(Arrow(T, T), T));
            Axiom("R", Arrow(T, Arrow(T, Prop)));
        }

        public ExprId Prop => A.Sort(LevelArena.Zero);
        public ExprId Type0 => A.Sort(Levels.Literal(1));
        public NameId N(string s) => Names.FromParts(s);
        public ExprId C(string s, params LevelId[] ls) => A.Const(N(s), ls);
        public ExprId V(uint i) => A.BVar(i);
        public ExprId Arrow(ExprId a, ExprId b) => A.Forall(N("_"), a, b);
        public ExprId Lam(ExprId body) => A.Lam(N("x"), T, body);
        public ExprId All(ExprId body) => A.Forall(N("x"), T, body);
        public ExprId Apps(ExprId fn, params ExprId[] args)
        {
            foreach (ExprId arg in args) fn = A.App(fn, arg);
            return fn;
        }

        public void Axiom(string name, ExprId type, params NameId[] ups)
            => Tc.AddDeclaration(ConstantKind.Axiom, N(name), ups, type, null);

        /// <summary>A body with <paramref name="count"/> nested applications.</summary>
        public ExprId Wide(ExprId leaf, ExprId last, int count)
        {
            ExprId body = last;
            for (int i = 0; i < count; i++) body = Apps(C("g"), leaf, body);
            return body;
        }

        public void Same(ExprId left, ExprId right)
        {
            Assert.True(Tc.IsDefEq(left, right));
            Assert.True(Tc.IsDefEq(right, left));
        }

        public void Different(ExprId left, ExprId right)
        {
            Assert.False(Tc.IsDefEq(left, right));
            Assert.False(Tc.IsDefEq(right, left));
        }
    }

    [Theory]
    [InlineData(1)]
    [InlineData(40)]
    [InlineData(400)]
    public void Bodies_of_any_size_read_their_captured_values(int size)
    {
        var f = new Fixture();
        // (fun y => fun x => W y x) a   against   (fun y z => fun x => W z x) b a
        ExprId left = f.Apps(f.Lam(f.Lam(f.Wide(f.V(1), f.V(0), size))), f.C("a"));
        ExprId right = f.Apps(f.Lam(f.Lam(f.Lam(f.Wide(f.V(1), f.V(0), size)))), f.C("b"), f.C("a"));
        ExprId other = f.Apps(f.Lam(f.Lam(f.Lam(f.Wide(f.V(2), f.V(0), size)))), f.C("b"), f.C("a"));
        f.Same(left, right);
        f.Different(left, other);
    }

    [Fact]
    public void Nested_binders_keep_bound_and_captured_variables_apart()
    {
        var f = new Fixture();
        // fun x => h (fun z => g y (g x z)), with y captured at different positions.
        ExprId Inner(uint captured, uint outer, uint inner)
            => f.Lam(f.Apps(f.C("h"), f.Lam(f.Apps(f.C("g"), f.V(captured), f.Apps(f.C("g"), f.V(outer), f.V(inner))))));
        ExprId left = f.Apps(f.Lam(Inner(2, 1, 0)), f.C("a"));
        ExprId Right(ExprId body) => f.Apps(f.Lam(f.Lam(body)), f.C("b"), f.C("a"));
        f.Same(left, Right(Inner(2, 1, 0)));
        f.Different(left, Right(Inner(3, 1, 0)));
        f.Different(left, Right(Inner(2, 0, 1)));
        f.Different(left, Right(Inner(2, 1, 1)));
        f.Different(left, Right(Inner(2, 2, 0)));
    }

    [Fact]
    public void A_captured_value_matches_only_the_term_it_holds()
    {
        var f = new Fixture();
        // (fun v => fun x => h (fun _ => v)) (g a (f b))
        ExprId value = f.Apps(f.C("g"), f.C("a"), f.Apps(f.C("f"), f.C("b")));
        ExprId named = f.Apps(f.Lam(f.Lam(f.Apps(f.C("g"), f.V(1), f.V(0)))), value);
        ExprId Spelled(ExprId first) => f.Lam(f.Apps(f.C("g"), first, f.V(0)));
        f.Same(named, Spelled(value));
        f.Different(named, Spelled(f.Apps(f.C("g"), f.C("a"), f.Apps(f.C("f"), f.C("c")))));
        f.Different(named, Spelled(f.Apps(f.C("g"), f.Apps(f.C("f"), f.C("b")), f.C("a"))));
        f.Different(named, Spelled(f.Apps(f.C("g"), f.C("a"), f.V(0))));
        f.Different(named, Spelled(f.Apps(f.C("f"), f.C("a"))));
        f.Different(named, Spelled(f.V(0)));

        // A partial application held by the variable and applied further.
        ExprId held = f.Apps(f.A.Lam(f.N("k"), f.Arrow(f.T, f.T), f.Lam(f.Apps(f.V(1), f.V(0)))),
            f.Apps(f.C("g"), f.C("a")));
        f.Same(held, f.Lam(f.Apps(f.C("g"), f.C("a"), f.V(0))));
        f.Different(held, f.Lam(f.Apps(f.C("g"), f.C("b"), f.V(0))));
    }

    [Fact]
    public void Codomains_match_under_their_own_environments()
    {
        var f = new Fixture();
        ExprId left = f.Apps(f.Lam(f.All(f.Apps(f.C("R"), f.V(1), f.V(0)))), f.C("a"));
        ExprId Right(uint captured, uint bound)
            => f.Apps(f.Lam(f.Lam(f.All(f.Apps(f.C("R"), f.V(captured), f.V(bound))))), f.C("b"), f.C("a"));
        f.Same(left, Right(1, 0));
        f.Different(left, Right(2, 0));
        f.Different(left, Right(1, 1));
        f.Different(left, Right(0, 1));
    }

    [Fact]
    public void Universe_substitutions_are_compared_at_every_constant_and_sort()
    {
        var f = new Fixture();
        NameId u = f.N("u"), v = f.N("v");
        LevelId lu = f.Levels.Param(u), lv = f.Levels.Param(v);
        LevelId zero = LevelArena.Zero, one = f.Levels.Literal(1);
        f.Axiom("k", f.Arrow(f.T, f.T), u);
        f.Axiom("P", f.Arrow(f.A.Sort(lu), f.T), u);

        void Define(string name, ExprId type, ExprId body)
            => f.Tc.AddDeclaration(ConstantKind.Definition, f.N(name), [u, v], type, body);

        ExprId unary = f.Arrow(f.T, f.T);
        Define("wrapU", unary, f.Lam(f.Apps(f.C("f"), f.Apps(f.C("k", lu), f.V(0)))));
        Define("wrapV", unary, f.Lam(f.Apps(f.C("f"), f.Apps(f.C("k", lv), f.V(0)))));
        f.Same(f.C("wrapU", zero, one), f.C("wrapV", one, zero));
        f.Same(f.C("wrapU", one, zero), f.C("wrapU", one, one));
        f.Different(f.C("wrapU", zero, one), f.C("wrapV", zero, one));
        f.Different(f.C("wrapU", zero, one), f.C("wrapU", one, one));

        Define("sortU", unary, f.Lam(f.Apps(f.C("P", f.Levels.Succ(lu)), f.A.Sort(lu))));
        Define("sortV", unary, f.Lam(f.Apps(f.C("P", f.Levels.Succ(lv)), f.A.Sort(lv))));
        f.Same(f.C("sortU", zero, one), f.C("sortV", one, zero));
        f.Different(f.C("sortU", zero, one), f.C("sortV", zero, one));

        // max u v and max v u are one level. imax u 0 is not u.
        Define("maxUV", unary, f.Lam(f.Apps(f.C("k", f.Levels.Max(lu, lv)), f.V(0))));
        Define("maxVU", unary, f.Lam(f.Apps(f.C("k", f.Levels.Max(lv, lu)), f.V(0))));
        f.Same(f.C("maxUV", zero, one), f.C("maxVU", zero, one));
        f.Different(f.C("maxUV", zero, one), f.C("maxVU", zero, zero));
    }

    [Fact]
    public void A_mismatch_still_reaches_the_ordinary_rules()
    {
        var f = new Fixture();
        f.Axiom("Q", f.Prop);
        f.Axiom("p", f.C("Q"));
        f.Axiom("q", f.C("Q"));
        f.Axiom("use", f.Arrow(f.C("Q"), f.Arrow(f.T, f.T)));
        // Distinct proofs stay convertible.
        f.Same(f.Lam(f.Apps(f.C("use"), f.C("p"), f.V(0))), f.Lam(f.Apps(f.C("use"), f.C("q"), f.V(0))));

        // A definition that ignores an argument equates bodies that spell
        // different terms.
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("first"), [],
            f.Arrow(f.T, f.Arrow(f.T, f.T)), f.Lam(f.Lam(f.V(1))));
        f.Same(f.Lam(f.Apps(f.C("first"), f.V(0), f.C("a"))), f.Lam(f.Apps(f.C("first"), f.V(0), f.C("b"))));
        f.Different(f.Lam(f.Apps(f.C("first"), f.C("a"), f.V(0))), f.Lam(f.Apps(f.C("first"), f.C("b"), f.V(0))));
    }
}
