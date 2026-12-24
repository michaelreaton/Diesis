// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// The type found for an argument is compared with the binder it is passed to.
/// Each accepted term here has a near miss that must be rejected, also after
/// the accepted one has left its value and type in the store.
/// </summary>
public sealed class ArgumentTypeTests
{
    private sealed class Fixture
    {
        private int _next;

        public NameTable Names { get; } = new();
        public LevelArena Levels { get; } = new();
        public ExprArena Arena { get; }
        public TypeChecker Tc { get; }

        public Fixture(bool useValueChecker = true)
        {
            Arena = new ExprArena(Levels);
            Tc = new TypeChecker(new Env(), Arena)
            {
                MotiveUniverse = Names.FromParts("u_motive"),
                UseValueChecker = useValueChecker,
            };
            Axiom("T", Type0);
            Axiom("a0", T);
            Axiom("g", Arrow(T, T));
            Axiom("h", Arrow(T, T));
            Axiom("P", Arrow(T, Arrow(T, Prop)));
            Axiom("Q", Arrow(T, Arrow(T, Prop)));
            Axiom("All", Arrow(Arrow(T, Prop), Prop));
        }

        public ExprId Prop => Arena.Sort(LevelArena.Zero);
        public ExprId Type0 => Arena.Sort(Levels.Literal(1));
        public ExprId T => C("T");
        public NameId N(string s) => Names.FromParts(s);
        public ExprId V(uint index) => Arena.BVar(index);
        public ExprId C(string s, params LevelId[] levels) => Arena.Const(N(s), levels);
        public ExprId Pi(ExprId a, ExprId b) => Arena.Forall(N("x"), a, b);
        public ExprId Arrow(ExprId a, ExprId b) => Pi(a, b); // Closed codomains only
        public ExprId Lam(ExprId a, ExprId b) => Arena.Lam(N("x"), a, b);
        public ExprId Let(ExprId type, ExprId value, ExprId body) => Arena.Let(N("z"), type, value, body);
        public ExprId Ap(ExprId fn, params ExprId[] args)
        {
            foreach (ExprId arg in args) fn = Arena.App(fn, arg);
            return fn;
        }
        public ExprId Ap(string fn, params ExprId[] args) => Ap(C(fn), args);

        public ExprId Pis(int count, ExprId body)
        {
            for (int i = 0; i < count; i++) body = Pi(T, body);
            return body;
        }
        public ExprId Lams(int count, ExprId body)
        {
            for (int i = 0; i < count; i++) body = Lam(T, body);
            return body;
        }

        public void Axiom(string name, ExprId type, params NameId[] levels)
            => Tc.AddDeclaration(ConstantKind.Axiom, N(name), levels, type, null);

        public bool Checks(ExprId type, ExprId value, params NameId[] levels)
        {
            try
            {
                Tc.AddDeclaration(ConstantKind.Definition, N("d" + _next++), levels, type, value);
                return true;
            }
            catch (TypeCheckException)
            {
                return false;
            }
        }

        /// <summary>Checks <c>fun x y => body : ∀ x y, Q x y</c>, where x is 1 and y is 0.</summary>
        public bool Closes(ExprId body) => Checks(Pis(2, Ap("Q", V(1), V(0))), Lams(2, body));

        /// <summary>
        /// Adds <c>mk : ∀ x y, produced</c> and <c>use : ∀ x y, wanted → Q x y</c>.
        /// </summary>
        public void Pair(ExprId produced, ExprId wanted, string suffix = "")
        {
            Axiom("mk" + suffix, Pis(2, produced));
            Axiom("use" + suffix, Pis(2, Pi(wanted, Ap("Q", V(2), V(1)))));
        }

        public bool Uses(ExprId x, ExprId y, string suffix = "")
            => Closes(Ap("use" + suffix, V(1), V(0), Ap("mk" + suffix, x, y)));

    }

    [Fact]
    public void Registers_must_agree_in_order()
    {
        var f = new Fixture();
        ExprId p = f.Ap("P", f.V(1), f.V(0));
        f.Pair(p, p);
        Assert.True(f.Uses(f.V(1), f.V(0)));
        Assert.False(f.Uses(f.V(0), f.V(1)));
        Assert.False(f.Uses(f.V(1), f.V(1)));
        Assert.False(f.Uses(f.V(0), f.V(0)));
        Assert.True(f.Uses(f.V(1), f.V(0)));
    }

    [Fact]
    public void Swapped_domain_is_matched_by_position()
    {
        var f = new Fixture();
        f.Pair(f.Ap("P", f.V(1), f.V(0)), f.Ap("P", f.V(0), f.V(1)));
        Assert.False(f.Uses(f.V(1), f.V(0)));
        Assert.True(f.Uses(f.V(0), f.V(1)));
    }

    [Fact]
    public void Identical_let_syntax_still_compares_registers()
    {
        var f = new Fixture();
        // let z : T := x; P z y
        ExprId p = f.Let(f.T, f.V(1), f.Ap("P", f.V(0), f.V(1)));
        f.Pair(p, p);
        Assert.True(f.Uses(f.V(1), f.V(0)));
        Assert.False(f.Uses(f.V(0), f.V(1)));
        // The same term one level down, below a binder of the type.
        ExprId all = f.Ap("All", f.Lam(f.T, f.Let(f.T, f.V(2), f.Ap("P", f.V(0), f.V(2)))));
        f.Pair(all, all, "All");
        Assert.True(f.Uses(f.V(1), f.V(0), "All"));
        Assert.False(f.Uses(f.V(0), f.V(1), "All"));
    }

    [Fact]
    public void Identical_let_syntax_still_compares_levels()
    {
        var f = new Fixture();
        NameId u = f.N("u"), v = f.N("v"), w = f.N("w");
        LevelId lu = f.Levels.Param(u), lv = f.Levels.Param(v), lw = f.Levels.Param(w);
        f.Axiom("S", f.Arrow(f.T, f.Prop), u);
        ExprId s = f.Let(f.T, f.C("a0"), f.Ap(f.C("S", lu), f.V(0)));
        f.Axiom("mk", f.Pis(2, s), u);
        f.Axiom("use", f.Pis(2, f.Pi(s, f.Ap("Q", f.V(2), f.V(1)))), u);
        ExprId type = f.Pis(2, f.Ap("Q", f.V(1), f.V(0)));
        ExprId Body(LevelId use, LevelId mk) => f.Lams(2,
            f.Ap(f.C("use", use), f.V(1), f.V(0), f.Ap(f.C("mk", mk), f.V(1), f.V(0))));
        Assert.True(f.Checks(type, Body(lv, lv), v, w));
        Assert.False(f.Checks(type, Body(lv, lw), v, w));
        Assert.False(f.Checks(type, Body(f.Levels.Literal(1), f.Levels.Literal(2))));
    }

    [Fact]
    public void Universe_arguments_and_sorts_are_compared()
    {
        var f = new Fixture();
        NameId u = f.N("u"), v = f.N("v"), w = f.N("w");
        LevelId lu = f.Levels.Param(u), lv = f.Levels.Param(v), lw = f.Levels.Param(w);
        f.Axiom("S", f.Arrow(f.T, f.Prop), u);
        f.Axiom("K", f.Arrow(f.Arena.Sort(f.Levels.Succ(lu)), f.Prop), u);
        ExprId type = f.Pis(2, f.Ap("Q", f.V(1), f.V(0)));
        ExprId[] shapes = [f.Ap(f.C("S", lu), f.V(1)), f.Ap(f.C("K", f.Levels.Succ(lu)), f.Arena.Sort(f.Levels.Succ(lu)))];
        for (int i = 0; i < shapes.Length; i++)
        {
            string mkName = "mk" + i, useName = "use" + i;
            f.Axiom(mkName, f.Pis(2, shapes[i]), u);
            f.Axiom(useName, f.Pis(2, f.Pi(shapes[i], f.Ap("Q", f.V(2), f.V(1)))), u);
            ExprId Body(LevelId use, LevelId mk) => f.Lams(2,
                f.Ap(f.C(useName, use), f.V(1), f.V(0), f.Ap(f.C(mkName, mk), f.V(1), f.V(0))));
            Assert.True(f.Checks(type, Body(lv, lv), v, w));
            Assert.False(f.Checks(type, Body(lv, lw), v, w));
            Assert.True(f.Checks(type, Body(LevelArena.Zero, LevelArena.Zero)));
            Assert.False(f.Checks(type, Body(LevelArena.Zero, f.Levels.Literal(1))));
        }
    }

    [Fact]
    public void A_register_is_matched_against_a_compound_term_on_either_side()
    {
        var f = new Fixture();
        ExprId p = f.Ap("P", f.V(1), f.V(0));
        ExprId compound = f.Ap("P", f.Ap("g", f.V(1)), f.V(0));
        f.Pair(compound, p, "Callee");
        f.Pair(p, compound, "Caller");
        ExprId x = f.V(1), y = f.V(0);
        ExprId mk = f.Ap("mkCallee", x, y);
        Assert.False(f.Closes(f.Ap("useCallee", x, y, mk)));
        // Q's first argument is g x here, so state the type to match.
        ExprId Type(ExprId first) => f.Pis(2, f.Ap("Q", first, y));
        Assert.True(f.Checks(Type(f.Ap("g", x)), f.Lams(2, f.Ap("useCallee", f.Ap("g", x), y, mk))));
        Assert.False(f.Checks(Type(f.Ap("h", x)), f.Lams(2, f.Ap("useCallee", f.Ap("h", x), y, mk))));
        Assert.False(f.Checks(Type(f.Ap("g", y)), f.Lams(2, f.Ap("useCallee", f.Ap("g", y), y, mk))));
        Assert.True(f.Uses(f.Ap("g", x), y, "Caller"));
        Assert.False(f.Uses(f.Ap("h", x), y, "Caller"));
        Assert.False(f.Uses(f.Ap("g", y), y, "Caller"));
        Assert.False(f.Uses(x, y, "Caller"));
    }

    [Fact]
    public void Bound_variables_are_not_registers()
    {
        var f = new Fixture();
        ExprId boundFirst = f.Ap("All", f.Lam(f.T, f.Ap("P", f.V(0), f.V(2))));
        ExprId boundSecond = f.Ap("All", f.Lam(f.T, f.Ap("P", f.V(2), f.V(0))));
        f.Pair(boundFirst, boundFirst);
        f.Pair(boundFirst, boundSecond, "Mixed");
        Assert.True(f.Uses(f.V(1), f.V(0)));
        Assert.False(f.Uses(f.V(0), f.V(1)));
        Assert.False(f.Uses(f.V(1), f.V(0), "Mixed"));
        Assert.False(f.Uses(f.V(0), f.V(1), "Mixed"));
        Assert.False(f.Uses(f.V(1), f.V(1), "Mixed"));
    }

    [Fact]
    public void Lambda_bodies_are_compared_with_the_codomain()
    {
        var f = new Fixture();
        f.Axiom("mk", f.Pis(2, f.Ap("P", f.V(1), f.V(0))));
        // One wants T → P x y and the other ∀ t, P t y.
        f.Axiom("constant", f.Pis(2, f.Pi(f.Pi(f.T, f.Ap("P", f.V(2), f.V(1))), f.Ap("Q", f.V(2), f.V(1)))));
        f.Axiom("family", f.Pis(2, f.Pi(f.Pi(f.T, f.Ap("P", f.V(0), f.V(1))), f.Ap("Q", f.V(2), f.V(1)))));
        bool Try(string use, ExprId first, ExprId second)
            => f.Closes(f.Ap(use, f.V(1), f.V(0), f.Lam(f.T, f.Ap("mk", first, second))));
        // Under the lambda, t is 0, y is 1 and x is 2.
        Assert.True(Try("constant", f.V(2), f.V(1)));
        Assert.False(Try("constant", f.V(1), f.V(2)));
        Assert.False(Try("constant", f.V(0), f.V(1)));
        Assert.True(Try("family", f.V(0), f.V(1)));
        Assert.False(Try("family", f.V(2), f.V(1)));
        Assert.False(Try("family", f.V(0), f.V(2)));
        Assert.False(Try("family", f.V(1), f.V(0)));
    }

    [Fact]
    public void Several_binders_are_compared_with_the_codomain()
    {
        var f = new Fixture();
        f.Axiom("mk", f.Pis(2, f.Ap("P", f.V(1), f.V(0))));
        f.Axiom("use", f.Pis(2, f.Pi(f.Pis(2, f.Ap("P", f.V(1), f.V(2))), f.Ap("Q", f.V(2), f.V(1)))));
        // Under both lambdas t is 0, s is 1, y is 2 and x is 3. It wants P s y.
        bool Try(uint first, uint second)
            => f.Closes(f.Ap("use", f.V(1), f.V(0), f.Lams(2, f.Ap("mk", f.V(first), f.V(second)))));
        for (uint first = 0; first < 4; first++)
        {
            for (uint second = 0; second < 4; second++)
                Assert.Equal(first == 1 && second == 2, Try(first, second));
        }
    }

    [Fact]
    public void Declared_result_type_is_compared()
    {
        var f = new Fixture();
        f.Axiom("mk", f.Pis(2, f.Ap("P", f.V(1), f.V(0))));
        ExprId body = f.Lams(2, f.Ap("mk", f.V(1), f.V(0)));
        Assert.True(f.Checks(f.Pis(2, f.Ap("P", f.V(1), f.V(0))), body));
        Assert.False(f.Checks(f.Pis(2, f.Ap("P", f.V(0), f.V(1))), body));
        Assert.False(f.Checks(f.Pis(2, f.Ap("Q", f.V(1), f.V(0))), body));
    }

    [Fact]
    public void Unfolded_types_are_converted()
    {
        var f = new Fixture();
        ExprId p = f.Ap("P", f.V(1), f.V(0));
        Assert.True(f.Checks(f.Pis(2, f.Prop), f.Lams(2, f.Ap("P", f.V(0), f.V(1)))));
        // d0 x y unfolds to P y x.
        f.Pair(p, f.Ap("d0", f.V(1), f.V(0)));
        Assert.True(f.Uses(f.V(0), f.V(1)));
        Assert.False(f.Uses(f.V(1), f.V(0)));
    }

    [Fact]
    public void A_known_value_does_not_vouch_for_an_ill_typed_term()
    {
        var f = new Fixture();
        f.Axiom("other", f.Type0);
        f.Axiom("o", f.C("other"));
        ExprId p = f.Ap("P", f.V(1), f.V(0));
        f.Pair(p, p);
        ExprId x = f.V(1), y = f.V(0);
        f.Axiom("both", f.Pis(2, f.Pi(f.Ap("Q", f.V(1), f.V(0)), f.Pi(f.Ap("Q", f.V(2), f.V(1)), f.Prop))));
        ExprId type = f.Pis(2, f.Prop);
        // (fun _ : T => x) a has the value x, whether or not a is a T.
        ExprId Again(ExprId a) => f.Ap("use", x, y, f.Ap("mk", f.Ap(f.Lam(f.T, f.V(2)), a), y));
        ExprId good = f.Ap("use", x, y, f.Ap("mk", x, y));
        for (int round = 0; round < 3; round++)
        {
            Assert.True(f.Checks(type, f.Lams(2, f.Ap("both", x, y, good, Again(f.C("a0"))))));
            Assert.False(f.Checks(type, f.Lams(2, f.Ap("both", x, y, good, Again(f.C("o"))))));
            Assert.False(f.Checks(type, f.Lams(2, f.Ap("both", x, y, Again(f.C("o")), good))));
        }
    }

    [Fact]
    public void One_value_has_one_type_through_every_expression()
    {
        var f = new Fixture();
        // tag z : P z z, and wrap z (h : P z z) : Q z z.
        f.Axiom("tag", f.Pi(f.T, f.Ap("P", f.V(0), f.V(0))));
        f.Axiom("wrap", f.Pi(f.T, f.Pi(f.Ap("P", f.V(0), f.V(0)), f.Ap("Q", f.V(1), f.V(1)))));
        ExprId gx = f.Ap("g", f.V(1));
        // Under let z := g x, tag z has the value of tag (g x).
        ExprId Wrapped(ExprId at, ExprId tagged) => f.Ap("wrap", at, f.Ap("tag", tagged));
        ExprId direct = Wrapped(gx, gx);
        ExprId Named(uint tagged) => f.Let(f.T, gx, f.Ap("wrap", f.V(0), f.Ap("tag", f.V(tagged))));
        ExprId want = f.Ap("Q", gx, gx);
        Assert.True(f.Checks(f.Pis(2, want), f.Lams(2, direct)));
        Assert.True(f.Checks(f.Pis(2, want), f.Lams(2, Named(0))));
        // The other variables in scope are y and x, not g x.
        Assert.False(f.Checks(f.Pis(2, want), f.Lams(2, Named(1))));
        Assert.False(f.Checks(f.Pis(2, want), f.Lams(2, Named(2))));
    }

    [Fact]
    public void Partial_and_dependent_applications_keep_their_own_types()
    {
        var f = new Fixture();
        // rel x y : Prop is also used one argument short, as a predicate.
        f.Axiom("pred", f.Pi(f.Arrow(f.T, f.Prop), f.Prop));
        f.Axiom("full", f.Pi(f.Prop, f.Prop));
        ExprId x = f.V(1), y = f.V(0), type = f.Pis(2, f.Prop);
        ExprId partial = f.Ap("P", f.Ap("g", x)), whole = f.Ap("P", f.Ap("g", x), y);
        for (int round = 0; round < 2; round++)
        {
            Assert.True(f.Checks(type, f.Lams(2, f.Ap("pred", partial))));
            Assert.True(f.Checks(type, f.Lams(2, f.Ap("full", whole))));
            Assert.False(f.Checks(type, f.Lams(2, f.Ap("pred", whole))));
            Assert.False(f.Checks(type, f.Lams(2, f.Ap("full", partial))));
            Assert.False(f.Checks(type, f.Lams(2, f.Ap("full", f.Ap(whole, y)))));
        }
    }

    [Theory]
    [InlineData(1)]
    [InlineData(5)]
    [InlineData(8)] // Longer spines are hashed in a loop
    [InlineData(9)]
    [InlineData(40)]
    public void Every_register_of_a_long_telescope_is_compared(int count)
    {
        var f = new Fixture();
        f.Axiom("R", f.Pis(count, f.Prop));
        ExprId Row(string head, Func<int, ExprId> arg)
        {
            var args = new ExprId[count];
            for (int i = 0; i < count; i++) args[i] = arg(i);
            return f.Ap(head, args);
        }
        ExprId relation = Row("R", i => f.V((uint)(count - 1 - i)));
        f.Axiom("mk", f.Pis(count, relation));
        f.Axiom("use", f.Pis(count, f.Pi(relation, f.Prop)));
        ExprId Arg(int i) => f.V((uint)(i & 1));
        ExprId used = Row("use", Arg);
        bool Try(int wrong) => f.Checks(f.Pis(2, f.Prop),
            f.Lams(2, f.Ap(used, Row("mk", i => i == wrong ? f.V((uint)(~i & 1)) : Arg(i)))));
        Assert.True(Try(-1));
        for (int wrong = 0; wrong < count; wrong++) Assert.False(Try(wrong));
        Assert.True(Try(-1));
    }

    [Theory]
    [InlineData(5)]
    [InlineData(60)]
    [InlineData(400)]
    public void Large_types_are_compared(int depth)
    {
        var f = new Fixture();
        ExprId deep = f.V(1);
        for (int i = 0; i < depth; i++) deep = f.Ap("g", deep);
        ExprId p = f.Ap("P", deep, f.V(0));
        f.Pair(p, p);
        Assert.True(f.Uses(f.V(1), f.V(0)));
        Assert.False(f.Uses(f.V(0), f.V(0)));
        Assert.False(f.Uses(f.V(1), f.V(1)));
    }

    [Fact]
    public void Projections_compare_field_and_structure()
    {
        var f = new Fixture();
        ExprId pair = f.C("Two");
        f.Tc.AddInductive(new InductiveDecl(f.N("Two"), [], f.Type0, 0, 0,
            [new ConstructorDecl(f.N("Two.mk"), f.Pis(2, pair))]), f.N("Two.rec"));
        ExprId First(uint v) => f.Arena.Proj(f.N("Two"), 0, f.V(v));
        ExprId Second(uint v) => f.Arena.Proj(f.N("Two"), 1, f.V(v));
        f.Axiom("mk", f.Pi(pair, f.Ap("P", First(0), Second(0))));
        f.Axiom("same", f.Pi(pair, f.Pi(f.Ap("P", First(0), Second(0)), f.Prop)));
        f.Axiom("swap", f.Pi(pair, f.Pi(f.Ap("P", Second(0), First(0)), f.Prop)));
        bool Try(string use, uint left, uint right) => f.Checks(f.Pi(pair, f.Pi(pair, f.Prop)),
            f.Lam(pair, f.Lam(pair, f.Ap(use, f.V(left), f.Ap("mk", f.V(right))))));
        Assert.True(Try("same", 1, 1));
        Assert.False(Try("same", 1, 0));
        Assert.False(Try("swap", 1, 1));
        Assert.False(Try("swap", 1, 0));
    }

    [Fact]
    public void One_checked_term_is_compared_again_with_another_domain()
    {
        var f = new Fixture();
        ExprId p = f.Ap("P", f.V(1), f.V(0));
        f.Pair(p, p);
        f.Axiom("both", f.Pis(2, f.Pi(f.Ap("Q", f.V(1), f.V(0)), f.Pi(f.Ap("Q", f.V(1), f.V(2)), f.Prop))));
        ExprId x = f.V(1), y = f.V(0), mk = f.Ap("mk", x, y);
        ExprId good = f.Ap("use", x, y, mk);
        ExprId type = f.Pis(2, f.Prop);
        // The second use of mk x y wants P y x.
        Assert.False(f.Checks(type, f.Lams(2, f.Ap("both", x, y, good, f.Ap("use", y, x, mk)))));
        Assert.True(f.Checks(type, f.Lams(2, f.Ap("both", x, y, good, f.Ap("use", y, x, f.Ap("mk", y, x))))));
    }

    [Fact]
    public void Rolled_back_syntax_never_answers_for_new_syntax()
    {
        var f = new Fixture();
        f.Axiom("mk", f.Pis(2, f.Ap("P", f.V(1), f.V(0))));
        for (int round = 0; round < 200; round++)
        {
            // Fresh names give the lambda's own domains fresh ids each time.
            f.Axiom("c" + round, f.T);
            ExprId c = f.C("c" + round);
            bool good = round % 3 != 0;
            ExprId wanted = f.Ap("P", f.Ap("g", f.V(1)), c);
            ExprId use = f.Lam(wanted, f.V(0));
            ExprId value = f.Ap("mk", f.Ap("g", f.V(good ? 1u : 0u)), c);
            Assert.Equal(good, f.Checks(f.Pis(2, wanted), f.Lams(2, f.Ap(use, value))));
        }
    }

    /// <summary>
    /// Questions from outside a declaration start with a small store. This
    /// one makes many times more values than it starts with.
    /// </summary>
    [Fact]
    public void Outside_questions_outgrow_their_first_store()
    {
        var f = new Fixture();
        const int Rows = 64, Depth = 120;
        f.Axiom("wide", f.Pis(Rows, f.Prop));
        // Row i applies g and h to a0 in the order of the bits of i.
        ExprId Row(int i, bool folded)
        {
            ExprId at = f.C("a0");
            for (int d = 0; d < Depth; d++)
            {
                string head = (i >> (d % 7) & 1) == 0 ? "g" : "h";
                at = folded ? f.Ap(f.Lam(f.T, f.Ap(head, f.V(0))), at) : f.Ap(head, at);
            }
            return at;
        }
        ExprId Wide(bool folded, int wrong = -1)
        {
            var args = new ExprId[Rows];
            for (int i = 0; i < Rows; i++) args[i] = Row(i == wrong ? i ^ 1 : i, folded);
            return f.Ap("wide", args);
        }
        for (int round = 0; round < 3; round++)
        {
            Assert.True(f.Tc.IsDefEq(Wide(true), Wide(false)));
            Assert.False(f.Tc.IsDefEq(Wide(true), Wide(false, wrong: 0)));
            Assert.False(f.Tc.IsDefEq(Wide(true), Wide(false, wrong: Rows - 1)));
            // A declaration in between uses the other checker.
            Assert.True(f.Checks(f.Prop, Wide(true)));
            Assert.False(f.Checks(f.T, Wide(false)));
        }
    }

    [Theory]
    [InlineData(1)]
    [InlineData(2)]
    [InlineData(3)]
    [InlineData(4)]
    public void Random_types_get_the_verdict_of_the_classic_kernel(int seed)
    {
        var random = new Random(seed);
        Fixture value = new(), classic = new(useValueChecker: false);
        int accepted = 0, rejected = 0;
        for (int i = 0; i < 150; i++)
        {
            int types = random.Next();
            bool same = random.Next(3) != 0;
            // Mostly the arguments that can match, sometimes any others.
            int[] args = random.Next(2) == 0 ? [1, 0] : [random.Next(6), random.Next(6)];
            bool lambda = random.Next(3) == 0;
            bool Run(Fixture f)
            {
                ExprId produced = Formula(f, new Random(types), 2, 3);
                uint shift = lambda ? 1u : 0u;
                ExprId wanted = Formula(f, new Random(same ? types : types ^ 1), 2, 3, shift);
                f.Axiom("mk" + i, f.Pis(2, produced));
                f.Axiom("use" + i, f.Pis(2, f.Pi(lambda ? f.Pi(f.T, wanted) : wanted, f.Ap("Q", f.V(2), f.V(1)))));
                ExprId Argument(int kind) => kind switch
                {
                    0 or 1 => f.V((uint)kind + shift),
                    2 or 3 => f.Ap("g", f.V((uint)kind - 2 + shift)),
                    4 => f.C("a0"),
                    _ => f.Ap("h", f.C("a0")),
                };
                ExprId made = f.Ap("mk" + i, Argument(args[0]), Argument(args[1]));
                return f.Closes(f.Ap("use" + i, f.V(1), f.V(0), lambda ? f.Lam(f.T, made) : made));
            }
            bool expected = Run(classic);
            Assert.Equal(expected, Run(value));
            if (expected) accepted++; else rejected++;
        }
        Assert.True(accepted > 10 && rejected > 10);
    }

    // The last two variables are x and y. A lift skips a binder below them.
    private static ExprId Formula(Fixture f, Random random, int variables, int depth, uint lift = 0)
    {
        ExprId Atom() => Term(f, random, variables, 2, lift);
        ExprId Inner() => Formula(f, random, variables + 1, depth - 1, lift);
        return random.Next(depth > 0 ? 6 : 2) switch
        {
            0 => f.Ap("P", Atom(), Atom()),
            1 => f.Ap("Q", Atom(), Atom()),
            2 => f.Ap("All", f.Lam(f.T, Inner())),
            3 => f.Pi(f.T, Inner()),
            _ => f.Let(f.T, Term(f, random, variables, 1, lift), Inner()),
        };
    }

    private static ExprId Term(Fixture f, Random random, int variables, int depth, uint lift)
    {
        switch (random.Next(depth > 0 ? 5 : 3))
        {
            case 0:
                return f.C("a0");
            case 1 or 2:
                int index = random.Next(variables);
                return f.V((uint)index + (index >= variables - 2 ? lift : 0));
            case 3:
                return f.Ap("g", Term(f, random, variables, depth - 1, lift));
            default:
                return f.Ap("h", Term(f, random, variables, depth - 1, lift));
        }
    }
}
