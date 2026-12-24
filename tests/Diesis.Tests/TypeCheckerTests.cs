// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using Xunit;

namespace Diesis.Tests;

public abstract class TypeCheckerTestsBase(ValueKernelClassGuard guard) : DualKernelTestBase(guard)
{

    private Fixture NewFixture() => new(UseValueChecker);

    private sealed class Fixture
    {
        public NameTable Names { get; } = new();
        public LevelArena Levels { get; } = new();
        public ExprArena Arena { get; }
        public Env Env { get; } = new();
        public TypeChecker Tc { get; }

        public Fixture(bool useValueChecker)
        {
            Arena = new ExprArena(Levels);
            Tc = new TypeChecker(Env, Arena) { UseValueChecker = useValueChecker };
        }

        public NameId N(string s) => Names.FromParts(s);
        public ExprId Prop => Arena.Sort(LevelArena.Zero);
        public ExprId Type0 => Arena.Sort(Levels.Literal(1));
        public ExprId Type1 => Arena.Sort(Levels.Literal(2));
        public ExprId C(string s) => Arena.Const(N(s), ReadOnlySpan<LevelId>.Empty);

        public ConstantInfo Axiom(string name, ExprId type)
            => Tc.AddDeclaration(ConstantKind.Axiom, N(name), [], type, null);

        public ConstantInfo Def(string name, ExprId type, ExprId value)
            => Tc.AddDeclaration(ConstantKind.Definition, N(name), [], type, value);

        public ConstantInfo Thm(string name, ExprId type, ExprId value)
            => Tc.AddDeclaration(ConstantKind.Theorem, N(name), [], type, value);
    }

    // ---- inference -------------------------------------------------------

    [Fact]
    public void Default_traversal_ceiling_is_none()
    {
        var f = NewFixture();
        Assert.Equal(TypeChecker.NoLimit, f.Tc.MaxTraverseStepsPerDeclaration);
    }

    [Fact]
    public void Default_step_ceiling_is_none()
    {
        var f = NewFixture();
        Assert.Equal(TypeChecker.NoLimit, f.Tc.FuelPerDeclaration);
    }

    [Fact]
    public void A_universe_inhabits_the_next_universe()
    {
        var f = NewFixture();
        Assert.True(f.Tc.IsDefEq(f.Tc.Infer(f.Prop), f.Type0));
        Assert.True(f.Tc.IsDefEq(f.Tc.Infer(f.Type0), f.Type1));
    }

    [Fact]
    public void Type_is_not_its_own_type()
    {
        // The single most important thing a kernel must refuse. Type : Type is inconsistent
        // by Girard's paradox.
        var f = NewFixture();
        Assert.False(f.Tc.IsDefEq(f.Tc.Infer(f.Type0), f.Type0));

        Assert.Throws<TypeCheckException>(() =>
            f.Tc.AddDeclaration(ConstantKind.Definition, f.N("bad"), [], f.Type0, f.Type0));
    }

    [Fact]
    public void The_polymorphic_identity_gets_the_expected_type()
    {
        var f = NewFixture();
        ExprArena a = f.Arena;

        // fun (a : Type 0) (x : a) => x
        ExprId value = a.Lam(f.N("a"), f.Type0, a.Lam(f.N("x"), a.BVar(0), a.BVar(0)));

        // forall (a : Type 0) (x : a), a
        ExprId expected = a.Forall(f.N("a"), f.Type0, a.Forall(f.N("x"), a.BVar(0), a.BVar(1)));

        Assert.True(f.Tc.IsDefEq(f.Tc.Infer(value), expected));

        // And that type itself lives in Type 1: imax(2, 1) = 2.
        Assert.True(f.Tc.IsDefEq(f.Tc.Infer(expected), f.Type1));
    }

    [Fact]
    public void Forall_into_Prop_stays_in_Prop()
    {
        // Impredicativity: the domain can be arbitrarily large and the result is still a
        // proposition. This is what imax exists for.
        var f = NewFixture();
        ExprArena a = f.Arena;

        f.Axiom("p", f.Prop);   // p : Prop, so p is a proposition

        // forall (a : Type 1), p  is itself a proposition, however large the domain.
        ExprId quantified = a.Forall(f.N("a"), f.Type1, f.C("p"));
        Assert.True(f.Tc.IsDefEq(f.Tc.Infer(quantified), f.Prop));

        // Contrast: quantifying into Prop rather than into a proposition does *not* stay in
        // Prop. `Prop` is a type, not a proposition, so this lands in Sort 3.
        ExprId intoTheSortProp = a.Forall(f.N("a"), f.Type1, f.Prop);
        Assert.False(f.Tc.IsDefEq(f.Tc.Infer(intoTheSortProp), f.Prop));
        Assert.True(f.Tc.IsDefEq(f.Tc.Infer(intoTheSortProp), a.Sort(f.Levels.Literal(3))));
    }

    [Fact]
    public void Application_checks_its_argument()
    {
        var f = NewFixture();
        ExprArena a = f.Arena;

        f.Axiom("A", f.Prop);
        f.Axiom("B", f.Prop);
        f.Axiom("h", a.Forall(f.N("_"), f.C("A"), f.C("B")));   // h : A -> B
        f.Axiom("ha", f.C("A"));
        f.Axiom("hb", f.C("B"));

        // h ha : B
        Assert.True(f.Tc.IsDefEq(f.Tc.Infer(a.App(f.C("h"), f.C("ha"))), f.C("B")));

        // h hb is ill-typed.
        Assert.Throws<TypeCheckException>(() => f.Tc.Infer(a.App(f.C("h"), f.C("hb"))));
    }

    [Fact]
    public void Application_checks_a_visible_dependent_telescope_as_a_batch()
    {
        var f = NewFixture();
        ExprArena a = f.Arena;

        // choose : (A : Type) -> A -> A
        ExprId chooseType = a.Forall(
            f.N("A"),
            f.Type0,
            a.Forall(f.N("x"), a.BVar(0), a.BVar(1)));
        f.Axiom("choose", chooseType);
        f.Axiom("T", f.Type0);
        f.Axiom("U", f.Type0);
        f.Axiom("t", f.C("T"));
        f.Axiom("u", f.C("U"));

        ExprId valid = a.App(a.App(f.C("choose"), f.C("T")), f.C("t"));
        long instantiate1Before = Subst.Instantiate1Calls;
        Assert.True(f.Tc.IsDefEq(f.Tc.Infer(valid), f.C("T")));
        Assert.Equal(instantiate1Before, Subst.Instantiate1Calls);

        ExprId invalid = a.App(a.App(f.C("choose"), f.C("T")), f.C("u"));
        Assert.Throws<TypeCheckException>(() => f.Tc.Infer(invalid));
    }

    [Fact]
    public void Application_resumes_after_reducing_between_telescope_segments()
    {
        var f = NewFixture();
        ExprArena a = f.Arena;

        // staged : (A : Type) -> (let B := A; B -> B)
        ExprId stagedType = a.Forall(
            f.N("A"),
            f.Type0,
            a.Let(
                f.N("B"),
                f.Type0,
                a.BVar(0),
                a.Forall(f.N("x"), a.BVar(0), a.BVar(1))));
        f.Axiom("staged", stagedType);
        f.Axiom("T", f.Type0);
        f.Axiom("t", f.C("T"));

        ExprId application = a.App(a.App(f.C("staged"), f.C("T")), f.C("t"));
        Assert.True(f.Tc.IsDefEq(f.Tc.Infer(application), f.C("T")));
    }

    [Fact]
    public void Applying_a_non_function_is_rejected()
    {
        var f = NewFixture();
        f.Axiom("A", f.Prop);
        f.Axiom("ha", f.C("A"));
        Assert.Throws<TypeCheckException>(() => f.Tc.Infer(f.Arena.App(f.C("ha"), f.C("ha"))));
    }

    [Fact]
    public void A_loose_bound_variable_is_rejected()
    {
        var f = NewFixture();
        Assert.Throws<TypeCheckException>(() => f.Tc.Infer(f.Arena.BVar(0)));
    }

    [Fact]
    public void An_unknown_constant_is_rejected()
    {
        var f = NewFixture();
        Assert.Throws<TypeCheckException>(() => f.Tc.Infer(f.C("nope")));
    }

    // ---- reduction -------------------------------------------------------

    [Fact]
    public void Whnf_performs_beta_reduction()
    {
        var f = NewFixture();
        ExprArena a = f.Arena;
        f.Axiom("A", f.Prop);
        f.Axiom("ha", f.C("A"));

        ExprId id = a.Lam(f.N("x"), f.C("A"), a.BVar(0));
        Assert.Equal(f.C("ha"), f.Tc.Whnf(a.App(id, f.C("ha"))));
    }

    [Fact]
    public void Whnf_performs_zeta_reduction()
    {
        var f = NewFixture();
        ExprArena a = f.Arena;
        f.Axiom("A", f.Prop);
        f.Axiom("ha", f.C("A"));

        ExprId let = a.Let(f.N("v"), f.C("A"), f.C("ha"), a.BVar(0));
        Assert.Equal(f.C("ha"), f.Tc.Whnf(let));
    }

    [Fact]
    public void Whnf_preserves_a_free_variable_after_zeta_reduction()
    {
        var f = NewFixture();
        ExprId x = f.Arena.FVar(7);
        ExprId let = f.Arena.Let(f.N("v"), f.Type0, f.Prop, x);

        Assert.Equal(x, f.Tc.Whnf(let));
    }

    [Fact]
    public void Whnf_keeps_free_variable_ids_distinct_across_the_high_bit()
    {
        var f = NewFixture();
        ExprId x = f.Arena.FVar(7);
        ExprId y = f.Arena.FVar(0x8000_0007u);
        ExprId term = f.Arena.App(x, y);

        Assert.Equal(term, f.Tc.Whnf(term));
        Assert.Equal(x, f.Tc.Whnf(x));
        Assert.Equal(y, f.Tc.Whnf(y));
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void A_cached_closed_boolean_must_match_the_requested_constructor(bool actual)
    {
        var f = NewFixture();
        f.Tc.MotiveUniverse = f.N("u");
        var b = TestBuiltins.Reserve(f.Names, f.Arena, f.Tc).AddNat().AddBool();
        ExprId yes = f.Arena.Const(b.Names.BoolTrue, []);
        ExprId no = f.Arena.Const(b.Names.BoolFalse, []);
        f.Def("computed", b.Bool, actual ? yes : no);
        f.Axiom("P", b.Arrow(b.Bool, f.Prop));
        ExprId P(ExprId arg) => f.Arena.App(f.C("P"), arg);

        // Checking the lambda domain reduces computed to its constructor.
        // The body still has type P computed. Its cached normal form must
        // not justify an implication to P of the opposite constructor.
        ExprId proof = f.Arena.Lam(f.N("x"), P(f.C("computed")), f.Arena.BVar(0));
        ExprId domain = P(actual ? yes : no);
        ExprId opposite = P(actual ? no : yes);
        Assert.Throws<TypeCheckException>(() => f.Thm("bad", b.Arrow(domain, opposite), proof));
        f.Thm("good", b.Arrow(domain, domain), proof);
    }

    [Fact]
    public void Unfolding_a_constant_body_uses_the_current_universe_substitution()
    {
        var f = NewFixture();
        NameId u = f.N("u");
        NameId tag = f.N("tag");
        NameId alias = f.N("alias");
        f.Tc.AddDeclaration(ConstantKind.Axiom, tag, [u], f.Type0, null);
        f.Tc.AddDeclaration(ConstantKind.Definition, alias, [u], f.Type0,
            f.Arena.Const(tag, [f.Levels.Param(u)]));

        ExprId low = f.Arena.Const(alias, [LevelArena.Zero]);
        ExprId high = f.Arena.Const(alias, [f.Levels.Literal(1)]);
        Assert.Equal(f.Arena.Const(tag, [LevelArena.Zero]), f.Tc.Whnf(low));
        Assert.Equal(f.Arena.Const(tag, [f.Levels.Literal(1)]), f.Tc.Whnf(high));
        Assert.False(f.Tc.IsDefEq(low, high));
    }

    [Fact]
    public void Whnf_performs_delta_reduction_but_not_through_opaque_constants()
    {
        var f = NewFixture();
        f.Axiom("A", f.Prop);
        f.Axiom("ha", f.C("A"));

        f.Def("d", f.C("A"), f.C("ha"));
        Assert.Equal(f.C("ha"), f.Tc.Whnf(f.C("d")));

        f.Tc.AddDeclaration(ConstantKind.Opaque, f.N("o"), [], f.C("A"), f.C("ha"),
            ReducibilityKind.Opaque);
        Assert.Equal(f.C("o"), f.Tc.Whnf(f.C("o")));
    }

    [Fact]
    public void A_definition_with_an_opaque_hint_still_unfolds()
    {
        // The hint only orders unfolding between two definitions. What makes a constant
        // impossible to unfold is being declared opaque, not carrying the hint.
        var f = NewFixture();
        f.Axiom("A", f.Prop);
        f.Axiom("ha", f.C("A"));

        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("h"), [], f.C("A"), f.C("ha"),
            ReducibilityKind.Opaque);
        Assert.Equal(f.C("ha"), f.Tc.Whnf(f.C("h")));
        Assert.True(f.Tc.IsDefEq(f.C("h"), f.C("ha")));
    }

    [Fact]
    public void A_theorem_must_state_a_proposition()
    {
        var f = NewFixture();
        f.Axiom("T", f.Type0);
        f.Axiom("t", f.C("T"));

        Assert.Throws<TypeCheckException>(() => f.Thm("thm", f.C("T"), f.C("t")));
    }

    [Fact]
    public void A_declaration_may_only_mention_universe_parameters_it_declares()
    {
        var f = NewFixture();
        ExprId sortU = f.Arena.Sort(f.Levels.Param(f.N("u")));

        Assert.Throws<TypeCheckException>(() => f.Axiom("A", sortU));
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("B"), [f.N("u")], sortU, null);
    }

    // ---- definitional equality -------------------------------------------

    [Fact]
    public void Beta_and_delta_equal_terms_are_definitionally_equal()
    {
        var f = NewFixture();
        ExprArena a = f.Arena;
        f.Axiom("A", f.Prop);
        f.Axiom("ha", f.C("A"));
        f.Def("d", f.C("A"), f.C("ha"));

        ExprId id = a.Lam(f.N("x"), f.C("A"), a.BVar(0));
        Assert.True(f.Tc.IsDefEq(a.App(id, f.C("ha")), f.C("ha")));
        Assert.True(f.Tc.IsDefEq(f.C("d"), f.C("ha")));
        Assert.True(f.Tc.IsDefEq(a.App(id, f.C("d")), f.C("ha")));
    }

    [Fact]
    public void Distinct_axioms_are_not_definitionally_equal()
    {
        var f = NewFixture();
        f.Axiom("A", f.Prop);
        f.Axiom("B", f.Prop);
        Assert.False(f.Tc.IsDefEq(f.C("A"), f.C("B")));
    }

    [Fact]
    public void Eta_makes_a_function_equal_to_its_expansion()
    {
        var f = NewFixture();
        ExprArena a = f.Arena;
        f.Axiom("A", f.Prop);
        f.Axiom("g", a.Forall(f.N("_"), f.C("A"), f.C("A")));

        // fun x => g x  is  g
        ExprId expanded = a.Lam(f.N("x"), f.C("A"), a.App(f.C("g"), a.BVar(0)));
        Assert.True(f.Tc.IsDefEq(expanded, f.C("g")));
        Assert.True(f.Tc.IsDefEq(f.C("g"), expanded));
    }

    [Fact]
    public void Any_two_proofs_of_the_same_proposition_are_equal()
    {
        // Definitional proof irrelevance. Note the contrast with the Type case below: this
        // is exactly why large elimination from Prop has to be restricted.
        var f = NewFixture();
        f.Axiom("P", f.Prop);
        f.Axiom("p1", f.C("P"));
        f.Axiom("p2", f.C("P"));

        Assert.True(f.Tc.IsDefEq(f.C("p1"), f.C("p2")));
    }

    [Fact]
    public void Distinct_inhabitants_of_a_type_are_not_equal()
    {
        var f = NewFixture();
        f.Axiom("T", f.Type0);
        f.Axiom("t1", f.C("T"));
        f.Axiom("t2", f.C("T"));

        Assert.False(f.Tc.IsDefEq(f.C("t1"), f.C("t2")));
    }

    [Fact]
    public void Universe_polymorphic_constants_instantiate_their_levels()
    {
        var f = NewFixture();
        ExprArena a = f.Arena;
        NameId u = f.N("u");
        LevelId lu = f.Levels.Param(u);

        // idType : forall (a : Sort u), a -> a
        ExprId idType = a.Forall(f.N("a"), a.Sort(lu), a.Forall(f.N("x"), a.BVar(0), a.BVar(1)));
        ExprId idValue = a.Lam(f.N("a"), a.Sort(lu), a.Lam(f.N("x"), a.BVar(0), a.BVar(0)));

        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("pid"), [u], idType, idValue);

        // Instantiated at level 1, its type is `forall (a : Type 0), a -> a`.
        ExprId at1 = a.Const(f.N("pid"), [f.Levels.Literal(1)]);
        ExprId expected = a.Forall(f.N("a"), f.Type0, a.Forall(f.N("x"), a.BVar(0), a.BVar(1)));
        Assert.True(f.Tc.IsDefEq(f.Tc.Infer(at1), expected));

        // Wrong universe arity is refused.
        Assert.Throws<TypeCheckException>(() =>
            f.Tc.Infer(a.Const(f.N("pid"), ReadOnlySpan<LevelId>.Empty)));
    }

    // ---- admission -------------------------------------------------------

    [Fact]
    public void A_theorem_whose_value_has_the_wrong_type_is_rejected()
    {
        var f = NewFixture();
        f.Axiom("A", f.Prop);
        f.Axiom("B", f.Prop);
        f.Axiom("hb", f.C("B"));

        Assert.Throws<TypeCheckException>(() => f.Thm("bogus", f.C("A"), f.C("hb")));
        Assert.False(f.Env.Contains(f.N("bogus")));
    }

    [Fact]
    public void A_definition_without_a_value_is_rejected()
    {
        var f = NewFixture();
        f.Axiom("A", f.Prop);
        Assert.Throws<TypeCheckException>(() =>
            f.Tc.AddDeclaration(ConstantKind.Definition, f.N("d"), [], f.C("A"), null));
    }

    [Fact]
    public void Redeclaring_a_constant_is_rejected()
    {
        var f = NewFixture();
        f.Axiom("A", f.Prop);
        Assert.Throws<TypeCheckException>(() => f.Axiom("A", f.Prop));
    }

    [Fact]
    public void Duplicate_universe_parameters_are_rejected()
    {
        var f = NewFixture();
        NameId u = f.N("u");
        Assert.Throws<TypeCheckException>(() =>
            f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("x"), [u, u], f.Prop, null));
    }

    // ---- axiom closure ---------------------------------------------------

    [Fact]
    public void The_axiom_closure_of_a_theorem_is_reported()
    {
        // A checker that cannot answer "what does this proof actually assume" has no business
        // being trusted. The urgent case is not Classical.choice, it is sorryAx.
        var f = NewFixture();
        ExprArena a = f.Arena;

        f.Axiom("A", f.Prop);
        f.Axiom("B", f.Prop);
        f.Axiom("imp", a.Forall(f.N("_"), f.C("A"), f.C("B")));
        f.Axiom("ha", f.C("A"));

        f.Thm("proof", f.C("B"), a.App(f.C("imp"), f.C("ha")));

        NameId[] axioms = f.Env.AxiomClosure(a, f.N("proof"));
        var got = new HashSet<string>();
        foreach (NameId n in axioms) got.Add(f.Names.Format(n));

        Assert.Equal(new HashSet<string> { "A", "B", "imp", "ha" }, got);
    }

    [Fact]
    public void A_theorem_proved_from_definitions_alone_has_an_empty_axiom_closure()
    {
        var f = NewFixture();
        ExprArena a = f.Arena;

        // id : Type 0 -> Type 0, proved without assumptions.
        ExprId arrow = a.Forall(f.N("_"), f.Type0, f.Type0);
        f.Def("idT", arrow, a.Lam(f.N("x"), f.Type0, a.BVar(0)));

        Assert.Empty(f.Env.AxiomClosure(a, f.N("idT")));
    }

    [Fact]
    public void The_axiom_closure_reaches_through_definitions()
    {
        var f = NewFixture();
        ExprArena a = f.Arena;

        f.Axiom("A", f.Prop);
        f.Axiom("ha", f.C("A"));
        f.Def("layer1", f.C("A"), f.C("ha"));
        f.Def("layer2", f.C("A"), f.C("layer1"));
        f.Thm("top", f.C("A"), f.C("layer2"));

        var got = new HashSet<string>();
        foreach (NameId n in f.Env.AxiomClosure(a, f.N("top"))) got.Add(f.Names.Format(n));

        Assert.Contains("ha", got);
        Assert.Contains("A", got);
        Assert.DoesNotContain("layer1", got);   // definitions are not assumptions
        Assert.DoesNotContain("layer2", got);
    }

    [Fact]
    public void Definition_heights_increase_with_dependency_depth()
    {
        // Lazy delta unfolds the taller constant first, so the heights have to be right.
        var f = NewFixture();
        f.Axiom("A", f.Prop);
        f.Axiom("ha", f.C("A"));

        ConstantInfo l1 = f.Def("l1", f.C("A"), f.C("ha"));
        ConstantInfo l2 = f.Def("l2", f.C("A"), f.C("l1"));
        ConstantInfo l3 = f.Def("l3", f.C("A"), f.C("l2"));

        Assert.True(l2.Height > l1.Height);
        Assert.True(l3.Height > l2.Height);
    }

    [Fact]
    public void Binder_telescopes_compare_every_domain_under_the_outer_variables()
    {
        // ∀ (a : A) (b : P a) (c : Q a b), R a b c against versions that differ in one place.
        // Equality takes the telescope at once, so each domain must be compared under the
        // variables of the binders outside it, and a domain equal only by unfolding must
        // still be unfolded.
        var f = NewFixture();
        ExprArena a = f.Arena;
        f.Axiom("A", f.Type0);
        ExprId pType = a.Forall(f.N("x"), f.C("A"), f.Type0);
        f.Axiom("P", pType);
        f.Axiom("P2", pType);
        f.Def("PDef", pType, a.Lam(f.N("x"), f.C("A"), a.App(f.C("P"), a.BVar(0))));
        ExprId qType = a.Forall(f.N("x"), f.C("A"), a.Forall(f.N("y"), a.App(f.C("P"), a.BVar(0)), f.Type0));
        f.Axiom("Q", qType);
        f.Axiom("Q2", qType);
        f.Axiom("R", a.Forall(f.N("x"), f.C("A"), a.Forall(f.N("y"), a.App(f.C("P"), a.BVar(0)),
            a.Forall(f.N("z"), a.App(a.App(f.C("Q"), a.BVar(1)), a.BVar(0)), f.Type0))));

        ExprId Tele(string p, string q, Func<ExprId, ExprId, ExprId, ExprId> body, bool lam = false)
        {
            ExprId inner = body(a.BVar(2), a.BVar(1), a.BVar(0));
            ExprId c = lam ? a.Lam(f.N("c"), a.App(a.App(f.C(q), a.BVar(1)), a.BVar(0)), inner)
                : a.Forall(f.N("c"), a.App(a.App(f.C(q), a.BVar(1)), a.BVar(0)), inner);
            ExprId b = lam ? a.Lam(f.N("b"), a.App(f.C(p), a.BVar(0)), c) : a.Forall(f.N("b"), a.App(f.C(p), a.BVar(0)), c);
            return lam ? a.Lam(f.N("a"), f.C("A"), b) : a.Forall(f.N("a"), f.C("A"), b);
        }

        ExprId R(ExprId x, ExprId y, ExprId z) => a.App(a.App(a.App(f.C("R"), x), y), z);
        ExprId baseline = Tele("P", "Q", R);

        Assert.True(f.Tc.IsDefEq(baseline, Tele("PDef", "Q", R)));
        Assert.False(f.Tc.IsDefEq(baseline, Tele("P2", "Q", R)));
        Assert.False(f.Tc.IsDefEq(baseline, Tele("P", "Q2", R)));
        Assert.False(f.Tc.IsDefEq(baseline, Tele("P", "Q", (x, y, z) => R(x, y, a.BVar(1)))));
        Assert.True(f.Tc.IsDefEq(Tele("P", "Q", R, lam: true), Tele("PDef", "Q", R, lam: true)));
        Assert.False(f.Tc.IsDefEq(Tele("P", "Q", R, lam: true), baseline));
    }

    [Fact]
    public void Only_a_regular_definition_is_given_a_height()
    {
        // Lazy delta reads a height only when both constants are regular definitions; anything
        // else counts as opaque there. So nothing else has one computed, and a definition above
        // a theorem is as tall as Lean's get_max_height makes it, which counts definitions only.
        var f = NewFixture();
        f.Axiom("A", f.Prop);
        f.Axiom("ha", f.C("A"));
        ConstantInfo l1 = f.Def("l1", f.C("A"), f.C("ha"));
        ConstantInfo l2 = f.Def("l2", f.C("A"), f.C("l1"));

        ConstantInfo t = f.Thm("t", f.C("A"), f.C("l2"));
        ConstantInfo above = f.Def("above", f.C("A"), f.C("t"));

        Assert.Equal(0u, t.Height);
        Assert.True(l2.Height > l1.Height);
        Assert.Equal(1u, above.Height);
    }

    // ---- end to end ------------------------------------------------------

    [Fact]
    public void A_small_development_checks_end_to_end()
    {
        // Modus ponens, built and verified from nothing but the kernel.
        var f = NewFixture();
        ExprArena a = f.Arena;

        f.Axiom("P", f.Prop);
        f.Axiom("Q", f.Prop);
        f.Axiom("R", f.Prop);
        f.Axiom("pq", a.Forall(f.N("_"), f.C("P"), f.C("Q")));
        f.Axiom("qr", a.Forall(f.N("_"), f.C("Q"), f.C("R")));

        // compose : P -> R  :=  fun p => qr (pq p)
        ExprId composeType = a.Forall(f.N("p"), f.C("P"), f.C("R"));
        ExprId composeValue = a.Lam(f.N("p"), f.C("P"),
            a.App(f.C("qr"), a.App(f.C("pq"), a.BVar(0))));

        ConstantInfo compose = f.Def("compose", composeType, composeValue);
        Assert.Equal(ConstantKind.Definition, compose.Kind);

        // And it can be applied.
        f.Axiom("hp", f.C("P"));
        f.Thm("r", f.C("R"), a.App(f.C("compose"), f.C("hp")));

        Assert.True(f.Env.Contains(f.N("r")));
        Assert.Equal(6, f.Env.AxiomClosure(a, f.N("r")).Length);   // P Q R pq qr hp
    }
}

public sealed class TypeCheckerTests(ValueKernelClassGuard guard) : TypeCheckerTestsBase(guard)
{
    protected override bool UseValueChecker => true;
}

public sealed class TypeCheckerTests_TermKernel(ValueKernelClassGuard guard) : TypeCheckerTestsBase(guard)
{
    protected override bool UseValueChecker => false;
}
