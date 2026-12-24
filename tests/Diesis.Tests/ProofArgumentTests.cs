// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// While a declaration is checked, two applications of one constant are compared without
/// comparing the arguments that are proofs by the constant's own type.
/// </summary>
/// <remarks>
/// Leaving a pair uncompared is sound only for a pair of proofs of what the arguments before
/// them make one proposition, and only where both applications are known to be well typed.
/// Each test below fails under one way of getting that wrong: marking an argument that is
/// data, marking the neighbour of the argument that is a proof, taking a family of types for
/// a family of propositions, reading the type of the wrong bound variable, reading a mark
/// past the sixty-four that are kept, leaving proofs uncompared outside a declaration's
/// check, keeping the marks of a constant that was withdrawn, or a fork that does not
/// compare as its parent does.
/// </remarks>
public abstract class ProofArgumentTestsBase(ValueKernelClassGuard guard) : DualKernelTestBase(guard)
{

    private Fixture NewFixture() => new(UseValueChecker);

    private sealed class Fixture
    {
        private int _next;

        public NameTable Names { get; } = new();
        public LevelArena Levels { get; } = new();
        public ExprArena Arena { get; }
        public Env Env { get; } = new();
        public TypeChecker Tc { get; }

        public ExprId Prop { get; }
        public ExprId Type0 { get; }
        public ExprId D { get; }
        public ExprId A { get; }
        public ExprId B { get; }
        public ExprId P { get; }
        public ExprId Pa { get; }
        public ExprId Qa { get; }
        public ExprId Pb { get; }
        public ExprId DToProp { get; }

        public Fixture(bool useValueChecker)
        {
            Arena = new ExprArena(Levels);
            Tc = new TypeChecker(Env, Arena) { MotiveUniverse = Names.FromParts("u"), UseValueChecker = useValueChecker };
            Prop = Arena.Sort(LevelArena.Zero);
            Type0 = Arena.Sort(Levels.Literal(1));

            D = Ax("D", Type0);
            A = Ax("a", D);
            B = Ax("b", D);
            DToProp = Pi(D, Prop);

            // P x is a proposition for every x; pa and qa are two proofs of P a.
            P = Ax("P", DToProp);
            Pa = Ax("pa", App(P, A));
            Qa = Ax("qa", App(P, A));
            Pb = Ax("pb", App(P, B));

            // What the declarations below state things about.
            Ax("Q", DToProp);
        }

        public NameId N(string s) => Names.FromParts(s);
        public ExprId C(string s) => Arena.Const(N(s), ReadOnlySpan<LevelId>.Empty);
        public ExprId V(uint index) => Arena.BVar(index);
        public ExprId Pi(ExprId domain, ExprId body) => Arena.Forall(N("x"), domain, body);
        public ExprId Lam(ExprId domain, ExprId body) => Arena.Lam(N("x"), domain, body);
        public ExprId App(ExprId f, params ExprId[] arguments)
        {
            foreach (ExprId argument in arguments) f = Arena.App(f, argument);
            return f;
        }

        public ExprId Ax(string name, ExprId type)
        {
            Tc.AddDeclaration(ConstantKind.Axiom, N(name), [], type, null);
            return C(name);
        }

        /// <summary>
        /// Whether a theorem stating <c>Q right</c> is accepted with a proof of <c>Q left</c>:
        /// the check of a declaration that succeeds exactly when the two terms are found equal.
        /// </summary>
        public bool AcceptedAsEqual(ExprId left, ExprId right)
        {
            int n = _next++;
            ExprId proof = Ax($"given{n}", App(C("Q"), left));
            try
            {
                Tc.AddDeclaration(ConstantKind.Theorem, N($"stated{n}"), [], App(C("Q"), right), proof);
                return true;
            }
            catch (TypeCheckException)
            {
                return false;
            }
        }

        /// <summary><c>(x : D) → P x → D → D</c>: data, a proof about it, data.</summary>
        public ExprId DataProofData => Pi(D, Pi(App(P, V(0)), Pi(D, D)));
    }

    // ---- which arguments are marked ---------------------------------------

    [Fact]
    public void An_argument_whose_type_is_a_proposition_by_a_constants_type_is_marked()
    {
        var f = NewFixture();
        Assert.Equal(0b010UL, f.Tc.ProofArgumentMask(f.DataProofData));

        // R x y is a proposition; R x is a predicate, and is marked nowhere.
        ExprId r = f.Ax("R", f.Pi(f.D, f.Pi(f.D, f.Prop)));
        Assert.Equal(0b10UL, f.Tc.ProofArgumentMask(f.Pi(f.D, f.Pi(f.App(r, f.V(0), f.V(0)), f.D))));
        Assert.Equal(0UL, f.Tc.ProofArgumentMask(f.Pi(f.D, f.Pi(f.App(r, f.V(0)), f.D))));

        // A function into propositions is a proposition: (∀ y : D, R x y).
        Assert.Equal(
            0b10UL,
            f.Tc.ProofArgumentMask(f.Pi(f.D, f.Pi(f.Pi(f.D, f.App(r, f.V(1), f.V(0))), f.D))));
    }

    [Fact]
    public void A_type_that_is_not_visibly_a_proposition_is_not_marked()
    {
        var f = NewFixture();

        // Data, and Prop itself, which is a type and no proposition.
        Assert.Equal(0UL, f.Tc.ProofArgumentMask(f.Pi(f.D, f.Pi(f.Prop, f.Pi(f.Type0, f.D)))));

        // T x is a type in a universe above Prop.
        ExprId t = f.Ax("T", f.Pi(f.D, f.Type0));
        Assert.Equal(0UL, f.Tc.ProofArgumentMask(f.Pi(f.D, f.Pi(f.App(t, f.V(0)), f.D))));

        // W x y is a proposition, but only once Pred is unfolded: not as W's type is written.
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("Pred"), [], f.Type0, f.DToProp);
        ExprId w = f.Ax("W", f.Pi(f.D, f.C("Pred")));
        Assert.Equal(0UL, f.Tc.ProofArgumentMask(f.Pi(f.D, f.Pi(f.App(w, f.V(0), f.V(0)), f.D))));

        // A constant that is not declared.
        Assert.Equal(0UL, f.Tc.ProofArgumentMask(f.Pi(f.App(f.C("nowhere"), f.A), f.D)));
    }

    [Fact]
    public void A_bound_predicate_is_read_from_the_binder_that_binds_it()
    {
        var f = NewFixture();
        ExprId toType = f.Pi(f.D, f.Type0);

        // (p : D → Prop) (x : D) (h : p x) → D
        Assert.Equal(
            0b100UL,
            f.Tc.ProofArgumentMask(f.Pi(f.DToProp, f.Pi(f.D, f.Pi(f.App(f.V(1), f.V(0)), f.D)))));

        // (t : D → Type) (p : D → Prop) (x : D) (y : t x) (h : p x) → D: the binders either
        // side of the right one would mark y, or leave h unmarked.
        ExprId five = f.Pi(toType, f.Pi(f.DToProp, f.Pi(f.D,
            f.Pi(f.App(f.V(2), f.V(0)), f.Pi(f.App(f.V(2), f.V(1)), f.D)))));
        Assert.Equal(0b10000UL, f.Tc.ProofArgumentMask(five));

        // (p : D → Prop) (t : D → Type) (x : D) (y : t x) (h : p x) → D
        ExprId swapped = f.Pi(f.DToProp, f.Pi(toType, f.Pi(f.D,
            f.Pi(f.App(f.V(1), f.V(0)), f.Pi(f.App(f.V(3), f.V(1)), f.D)))));
        Assert.Equal(0b10000UL, f.Tc.ProofArgumentMask(swapped));

        // (r : Prop) (h : D → r) → D: bound outside the domain, used under its own binder.
        Assert.Equal(0b10UL, f.Tc.ProofArgumentMask(f.Pi(f.Prop, f.Pi(f.Pi(f.D, f.V(1)), f.D))));

        // (s : Type) (h : D → s) → D
        Assert.Equal(0UL, f.Tc.ProofArgumentMask(f.Pi(f.Type0, f.Pi(f.Pi(f.D, f.V(1)), f.D))));

        // (h : ∀ (r : Prop), D → r) → D: bound inside the domain.
        Assert.Equal(1UL, f.Tc.ProofArgumentMask(f.Pi(f.Pi(f.Prop, f.Pi(f.D, f.V(1))), f.D)));

        // (h : ∀ (s : Type), D → s) → D
        Assert.Equal(0UL, f.Tc.ProofArgumentMask(f.Pi(f.Pi(f.Type0, f.Pi(f.D, f.V(1))), f.D)));

        // (t : D → Type) (h : ∀ (r : Prop), D → t x) is not a proposition: the head is bound
        // by the telescope, two binders out, not by the domain.
        Assert.Equal(
            0UL,
            f.Tc.ProofArgumentMask(f.Pi(toType, f.Pi(f.Pi(f.Prop, f.Pi(f.D, f.App(f.V(2), f.V(0)))), f.D))));

        // A predicate applied to too few or too many arguments is marked nowhere. (Neither
        // can occur in a type that was checked; the marks do not rely on that.)
        Assert.Equal(0UL, f.Tc.ProofArgumentMask(f.Pi(f.DToProp, f.Pi(f.V(0), f.D))));
        Assert.Equal(0UL, f.Tc.ProofArgumentMask(f.Pi(f.Prop, f.Pi(f.App(f.V(0), f.A), f.D))));

        // A variable bound by nothing in the type.
        Assert.Equal(0UL, f.Tc.ProofArgumentMask(f.Pi(f.V(3), f.D)));
    }

    /// <summary>
    /// <c>name.{u v} : (α : Sort u) → (β : Sort v) → D → Sort result</c>, unfolding to
    /// <c>α</c> when a value is asked for.
    /// </summary>
    private static Func<LevelId, LevelId, ExprId> Wrapper(
        Fixture f, string name, Func<LevelId, LevelId, LevelId> result, bool unfolds = false)
    {
        NameId u = f.N("u"), v = f.N("v");
        LevelId pu = f.Levels.Param(u), pv = f.Levels.Param(v);
        ExprId su = f.Arena.Sort(pu), sv = f.Arena.Sort(pv);
        f.Tc.AddDeclaration(
            unfolds ? ConstantKind.Definition : ConstantKind.Axiom, f.N(name), [u, v],
            f.Pi(su, f.Pi(sv, f.Pi(f.D, f.Arena.Sort(result(pu, pv))))),
            unfolds ? f.Lam(su, f.Lam(sv, f.Lam(f.D, f.V(2)))) : null);
        return (x, y) => f.Arena.Const(f.N(name), new[] { x, y });
    }

    [Fact]
    public void A_wrapper_is_marked_only_at_levels_that_make_it_a_proposition()
    {
        var f = NewFixture();
        LevelId zero = LevelArena.Zero, one = f.Levels.Literal(1), w = f.Levels.Param(f.N("w"));
        ExprId pa = f.App(f.P, f.A);

        // (h : wrap P-or-D _ a) → D. Only the first level decides the result.
        var wrap = Wrapper(f, "wrap", (u, _) => u);
        ulong Mask(ExprId head, ExprId x, ExprId y) => f.Tc.ProofArgumentMask(f.Pi(f.App(head, x, y, f.A), f.D));
        Assert.Equal(1UL, Mask(wrap(zero, zero), pa, pa));
        Assert.Equal(1UL, Mask(wrap(zero, one), pa, f.D));
        Assert.Equal(0UL, Mask(wrap(one, zero), f.D, pa));
        Assert.Equal(0UL, Mask(wrap(one, one), f.D, f.D));
        // A level that might be zero is not zero.
        Assert.Equal(0UL, Mask(wrap(w, zero), f.D, pa));

        // An impredicative maximum follows its second level.
        var follows = Wrapper(f, "follows", (u, v) => f.Levels.IMax(u, v));
        Assert.Equal(1UL, Mask(follows(one, zero), f.D, pa));
        Assert.Equal(0UL, Mask(follows(zero, one), pa, f.D));

        // An ordinary maximum and a successor are left to conversion.
        var larger = Wrapper(f, "larger", (u, v) => f.Levels.Max(u, v));
        Assert.Equal(0UL, Mask(larger(zero, one), pa, f.D));
        var above = Wrapper(f, "above", (u, _) => f.Levels.Succ(u));
        Assert.Equal(0UL, Mask(above(zero, zero), pa, pa));

        // Under its own binders, partially applied, and with the wrong number of levels.
        Assert.Equal(1UL, f.Tc.ProofArgumentMask(
            f.Pi(f.Pi(f.D, f.App(wrap(zero, zero), pa, pa, f.V(0))), f.D)));
        Assert.Equal(0UL, f.Tc.ProofArgumentMask(f.Pi(f.App(wrap(zero, zero), pa, pa), f.D)));
        ExprId short1 = f.Arena.Const(f.N("wrap"), new[] { zero });
        Assert.Equal(0UL, Mask(short1, pa, pa));
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void Wrapped_proofs_are_left_out_and_wrapped_data_is_compared(bool definition)
    {
        var f = NewFixture();
        LevelId zero = LevelArena.Zero, one = f.Levels.Literal(1);
        var wrap = Wrapper(f, "wrap", (u, _) => u, unfolds: true);

        // (x : D) → wrap.{0} (P x) → D → D and (x : D) → wrap.{1} D → D → D, as axioms or
        // as definitions that hand their arguments on.
        ExprId Make(string name, ExprId middle)
        {
            ExprId type = f.Pi(f.D, f.Pi(middle, f.Pi(f.D, f.D)));
            ExprId mk = f.Ax(name, type);
            if (!definition) return mk;
            f.Tc.AddDeclaration(ConstantKind.Definition, f.N(name + "d"), [], type,
                f.Lam(f.D, f.Lam(middle, f.Lam(f.D, f.App(mk, f.V(2), f.V(1), f.V(0))))));
            return f.C(name + "d");
        }

        ExprId proof = Make("mkp", f.App(wrap(zero, one), f.App(f.P, f.V(0)), f.D, f.V(0)));
        ExprId data = Make("mkv", f.App(wrap(one, one), f.D, f.D, f.V(0)));

        Assert.True(f.AcceptedAsEqual(f.App(proof, f.A, f.Pa, f.B), f.App(proof, f.A, f.Qa, f.B)));
        Assert.Equal(1, f.Tc.ProofArgumentsNotCompared);

        // What the proof is about, and what follows it, still decide.
        Assert.False(f.AcceptedAsEqual(f.App(proof, f.A, f.Pa, f.B), f.App(proof, f.B, f.Pb, f.B)));
        Assert.False(f.AcceptedAsEqual(f.App(proof, f.A, f.Pa, f.B), f.App(proof, f.A, f.Qa, f.A)));

        long before = f.Tc.ProofArgumentsNotCompared;
        Assert.False(f.AcceptedAsEqual(f.App(data, f.A, f.A, f.B), f.App(data, f.A, f.B, f.B)));
        Assert.Equal(before, f.Tc.ProofArgumentsNotCompared);
    }

    // ---- what is and is not compared --------------------------------------

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void Two_applications_that_differ_in_a_proof_are_equal_without_comparing_it(bool definition)
    {
        var f = NewFixture();
        ExprId mk = Constant(f, definition);

        long before = f.Tc.ProofArgumentsNotCompared;
        Assert.True(f.AcceptedAsEqual(f.App(mk, f.A, f.Pa, f.B), f.App(mk, f.A, f.Qa, f.B)));
        Assert.Equal(before + 1, f.Tc.ProofArgumentsNotCompared);
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void The_arguments_either_side_of_a_proof_are_still_compared(bool definition)
    {
        var f = NewFixture();
        ExprId mk = Constant(f, definition);

        Assert.False(f.AcceptedAsEqual(f.App(mk, f.A, f.Pa, f.B), f.App(mk, f.A, f.Qa, f.A)));
        Assert.False(f.AcceptedAsEqual(f.App(mk, f.A, f.Pa, f.B), f.App(mk, f.B, f.Pb, f.B)));
        Assert.False(f.AcceptedAsEqual(f.App(mk, f.A, f.Pa, f.B), f.App(mk, f.B, f.Pb, f.A)));
    }

    /// <summary>
    /// <c>mk : (x : D) → P x → D → D</c>, as an axiom, or as a definition that hands its
    /// arguments to that axiom: two applications of a definition are compared where lazy
    /// unfolding compares them, by another path than two applications of anything else.
    /// </summary>
    private static ExprId Constant(Fixture f, bool definition)
    {
        ExprId mk = f.Ax("mk", f.DataProofData);
        if (!definition) return mk;

        f.Tc.AddDeclaration(
            ConstantKind.Definition, f.N("mkd"), [], f.DataProofData,
            f.Lam(f.D, f.Lam(f.App(f.P, f.V(0)), f.Lam(f.D, f.App(mk, f.V(2), f.V(1), f.V(0))))));
        return f.C("mkd");
    }

    [Fact]
    public void Arguments_in_a_family_of_types_are_compared()
    {
        var f = NewFixture();
        ExprId t = f.Ax("T", f.Pi(f.D, f.Type0));
        ExprId u = f.Ax("u", f.App(t, f.A));
        ExprId v = f.Ax("v", f.App(t, f.A));
        ExprId mk = f.Ax("mkT", f.Pi(f.D, f.Pi(f.App(t, f.V(0)), f.D)));

        Assert.False(f.AcceptedAsEqual(f.App(mk, f.A, u), f.App(mk, f.A, v)));
        Assert.Equal(0, f.Tc.ProofArgumentsNotCompared);
    }

    [Fact]
    public void A_proof_of_a_bound_predicate_is_not_compared_and_what_it_is_about_is()
    {
        var f = NewFixture();

        // mkb : (p : D → Prop) (x : D) (h : p x) → D
        ExprId mk = f.Ax("mkb", f.Pi(f.DToProp, f.Pi(f.D, f.Pi(f.App(f.V(1), f.V(0)), f.D))));

        Assert.True(f.AcceptedAsEqual(f.App(mk, f.P, f.A, f.Pa), f.App(mk, f.P, f.A, f.Qa)));
        Assert.Equal(1, f.Tc.ProofArgumentsNotCompared);
        Assert.False(f.AcceptedAsEqual(f.App(mk, f.P, f.A, f.Pa), f.App(mk, f.P, f.B, f.Pb)));
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void An_argument_past_the_sixty_fourth_is_compared(bool definition)
    {
        var f = NewFixture();

        // wide : (h : S) (x₁ … x₆₄ : D) → D. Position 0 is a proof and position 64 is data.
        ExprId s = f.Ax("S", f.Prop);
        ExprId s1 = f.Ax("s1", s);
        ExprId s2 = f.Ax("s2", s);
        ExprId type = f.D;
        for (int i = 0; i < 64; i++) type = f.Pi(f.D, type);
        type = f.Pi(s, type);
        ExprId wide = f.Ax("wide", type);
        Assert.Equal(1UL, f.Tc.ProofArgumentMask(type));

        if (definition)
        {
            // The same as a definition that hands its 65 arguments on, compared where two
            // applications of one definition are.
            ExprId value = wide;
            for (uint i = 0; i < 65; i++) value = f.App(value, f.V(64 - i));
            for (int i = 0; i < 64; i++) value = f.Lam(f.D, value);
            value = f.Lam(s, value);
            f.Tc.AddDeclaration(ConstantKind.Definition, f.N("wided"), [], type, value);
            wide = f.C("wided");
        }

        ExprId Applied(ExprId proof, ExprId last)
        {
            ExprId e = f.App(wide, proof);
            for (int i = 0; i < 63; i++) e = f.App(e, f.A);
            return f.App(e, last);
        }

        Assert.True(f.AcceptedAsEqual(Applied(s1, f.A), Applied(s2, f.A)));
        Assert.Equal(1, f.Tc.ProofArgumentsNotCompared);
        Assert.False(f.AcceptedAsEqual(Applied(s1, f.A), Applied(s1, f.B)));
        Assert.False(f.AcceptedAsEqual(Applied(s1, f.A), Applied(s2, f.B)));
    }

    [Fact]
    public void Switched_off_every_argument_is_compared_and_the_answers_are_the_same()
    {
        var f = NewFixture();
        f.Tc.MaskProofArguments = false;
        ExprId mk = f.Ax("mk", f.DataProofData);

        // Proof irrelevance finds the two proofs equal.
        Assert.True(f.AcceptedAsEqual(f.App(mk, f.A, f.Pa, f.B), f.App(mk, f.A, f.Qa, f.B)));
        Assert.False(f.AcceptedAsEqual(f.App(mk, f.A, f.Pa, f.B), f.App(mk, f.A, f.Qa, f.A)));
        Assert.Equal(0, f.Tc.ProofArgumentsNotCompared);
    }

    // ---- where proofs are left uncompared ---------------------------------

    [Fact]
    public void Outside_the_check_of_a_declaration_every_argument_is_compared()
    {
        var f = NewFixture();
        ExprId mk = f.Ax("mk", f.DataProofData);

        // Not well typed: data where the proof belongs. Nothing has checked these terms, so
        // nothing says the second arguments are proofs of anything.
        ExprId left = f.App(mk, f.A, f.A, f.B);
        ExprId right = f.App(mk, f.A, f.B, f.B);
        Assert.False(f.Tc.IsDefEq(left, right));

        // The same after a declaration was accepted with a proof left uncompared, and after
        // one was rejected: the check of a declaration leaves nothing switched on behind it.
        Assert.True(f.AcceptedAsEqual(f.App(mk, f.A, f.Pa, f.B), f.App(mk, f.A, f.Qa, f.B)));
        Assert.Equal(1, f.Tc.ProofArgumentsNotCompared);
        Assert.False(f.Tc.IsDefEq(left, right));

        Assert.False(f.AcceptedAsEqual(f.App(mk, f.A, f.Pa, f.B), f.App(mk, f.A, f.Qa, f.A)));
        Assert.False(f.Tc.IsDefEq(left, right));
    }

    [Fact]
    public void The_marks_of_a_withdrawn_constant_are_not_kept()
    {
        var f = NewFixture();
        NameId rec = f.Names.Str(f.N("I"), "rec");
        NameId ctor = f.Names.Str(f.N("I"), "mk");
        ExprId i = f.C("I");
        ExprId mk = f.Arena.Const(ctor, ReadOnlySpan<LevelId>.Empty);

        // A predicate on I, declared once I is, states the two terms equal as Q does for D.
        bool AcceptedAsEqual(string tag, ExprId left, ExprId right)
        {
            ExprId q = f.Ax("QI" + tag, f.Pi(i, f.Prop));
            ExprId proof = f.Ax("given" + tag, f.App(q, left));
            try
            {
                f.Tc.AddDeclaration(
                    ConstantKind.Theorem, f.N("stated" + tag), [], f.App(q, right), proof);
                return true;
            }
            catch (TypeCheckException)
            {
                return false;
            }
        }

        using (f.Tc.OpenAdmission())
        {
            // I.mk : (x : D) → P x → I, whose second argument is a proof.
            f.Tc.AddInductive(
                new InductiveDecl(f.N("I"), [], f.Type0, 0, 0,
                    [new ConstructorDecl(ctor, f.Pi(f.D, f.Pi(f.App(f.P, f.V(0)), i)))]),
                rec);
            Assert.True(AcceptedAsEqual("1", f.App(mk, f.A, f.Pa), f.App(mk, f.A, f.Qa)));
            Assert.Equal(1, f.Tc.ProofArgumentsNotCompared);
        }

        // Withdrawn, and declared again as I.mk : (x : D) → D → I, whose second argument is
        // data.
        f.Tc.AddInductive(
            new InductiveDecl(f.N("I"), [], f.Type0, 0, 0,
                [new ConstructorDecl(ctor, f.Pi(f.D, f.Pi(f.D, i)))]),
            rec);
        Assert.False(AcceptedAsEqual("2", f.App(mk, f.A, f.A), f.App(mk, f.A, f.B)));
        Assert.Equal(1, f.Tc.ProofArgumentsNotCompared);
    }

    [Theory]
    [InlineData(true, 1)]
    [InlineData(false, 0)]
    public void A_fork_compares_as_the_checker_it_was_forked_from(bool masked, long notCompared)
    {
        var f = NewFixture();
        f.Tc.MaskProofArguments = masked;
        ExprId mk = f.Ax("mk", f.DataProofData);
        ExprId given = f.Ax("given", f.App(f.C("Q"), f.App(mk, f.A, f.Pa, f.B)));
        ConstantInfo stated = f.Tc.Register(
            ConstantKind.Theorem, f.N("stated"), [], f.App(f.C("Q"), f.App(mk, f.A, f.Qa, f.B)), given);

        f.Tc.ScheduleRest();
        f.Arena.Freeze();
        f.Env.Freeze();
        TypeChecker fork = f.Tc.Fork(f.Arena.Fork(f.Levels.Fork()), null);
        fork.CheckRegistered(stated);

        Assert.Equal(masked, fork.MaskProofArguments);
        Assert.Equal(notCompared, fork.ProofArgumentsNotCompared);
    }
}

public sealed class ProofArgumentTests(ValueKernelClassGuard guard) : ProofArgumentTestsBase(guard)
{
    protected override bool UseValueChecker => true;
}

public sealed class ProofArgumentTests_TermKernel(ValueKernelClassGuard guard) : ProofArgumentTestsBase(guard)
{
    protected override bool UseValueChecker => false;
}
