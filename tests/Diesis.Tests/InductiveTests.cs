// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using Diesis;
using Xunit;

namespace Diesis.Tests;

public abstract class InductiveTestsBase(ValueKernelClassGuard guard) : DualKernelTestBase(guard)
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
            Tc.MotiveUniverse = Names.FromParts("u");
        }

        public NameId N(string s) => Names.FromParts(s);
        public NameId Sub(string parent, string child) => Names.Str(N(parent), child);
        public ExprId Prop => Arena.Sort(LevelArena.Zero);
        public ExprId Type0 => Arena.Sort(Levels.Literal(1));
        public ExprId C(string s) => Arena.Const(N(s), ReadOnlySpan<LevelId>.Empty);
        public ExprId C(NameId n) => Arena.Const(n, ReadOnlySpan<LevelId>.Empty);
        public ExprId Arrow(ExprId from, ExprId to) => Arena.Forall(N("_"), from, to);

        /// <summary>Declares Nat with zero and succ, and returns its recursor metadata.</summary>
        public RecursorMeta AddNat()
        {
            ExprId nat = C("Nat");
            var decl = new InductiveDecl(N("Nat"), [], Type0, 0, 0,
            [
                new ConstructorDecl(Sub("Nat", "zero"), nat),
                new ConstructorDecl(Sub("Nat", "succ"), Arrow(nat, nat)),
            ]);
            return Tc.AddInductive(decl, Sub("Nat", "rec"));
        }
    }

    // ---- declaration -----------------------------------------------------

    [Fact]
    public void Nat_is_admitted_with_its_constructors_and_recursor()
    {
        var f = NewFixture();
        RecursorMeta rec = f.AddNat();

        Assert.True(f.Env.Contains(f.N("Nat")));
        Assert.True(f.Env.Contains(f.Sub("Nat", "zero")));
        Assert.True(f.Env.Contains(f.Sub("Nat", "succ")));
        Assert.True(f.Env.Contains(f.Sub("Nat", "rec")));

        Assert.Equal(ConstantKind.Inductive, f.Env.Get(f.N("Nat")).Kind);
        Assert.Equal(ConstantKind.Constructor, f.Env.Get(f.Sub("Nat", "zero")).Kind);
        Assert.Equal(ConstantKind.Recursor, f.Env.Get(f.Sub("Nat", "rec")).Kind);

        Assert.Equal(0u, rec.NumParams);
        Assert.Equal(0u, rec.NumIndices);
        Assert.Equal(1u, rec.NumMotives);
        Assert.Equal(2u, rec.NumMinors);

        // succ recurses, zero does not.
        Assert.Empty(rec.RecursiveFields[0]);
        Assert.Equal([0], rec.RecursiveFields[1]);

        // Params + motive + minors + indices + major.
        Assert.Equal(4, rec.Arity);
    }

    [Fact]
    public void Nats_recursor_has_the_expected_shape()
    {
        var f = NewFixture();
        f.AddNat();
        ExprArena a = f.Arena;

        ConstantInfo rec = f.Env.Get(f.Sub("Nat", "rec"));

        // Nat is not a proposition, so the motive eliminates into a fresh universe.
        Assert.Single(rec.LevelParams);
        Assert.Equal("u", f.Names.Format(rec.LevelParams[0]));

        // Checked semantically rather than against a hand-written de Bruijn term. Asserting
        // the exact syntax means transcribing indices by hand, which is brittle and tests the
        // transcription as much as the generator. The authoritative syntactic check is the
        // comparison against Lean's own exported recursors, which covers every inductive in
        // the library rather than one written out here.
        ExprId nat = f.C("Nat");
        ExprId zero = f.C(f.Sub("Nat", "zero"));

        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("M"), [], a.Forall(f.N("n"), nat, f.Type0), null);
        ExprId m = f.C("M");
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("mz"), [], a.App(m, zero), null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("ms"), [],
            a.Forall(f.N("n"), nat,
                a.Forall(f.N("ih"), a.App(m, a.BVar(0)),
                    a.App(m, a.App(f.C(f.Sub("Nat", "succ")), a.BVar(1))))), null);

        // Fully applied at zero, the recursor's type is the motive at zero.
        ExprId recConst = a.Const(f.Sub("Nat", "rec"), [f.Levels.Literal(1)]);
        ExprId applied = a.App(a.App(a.App(a.App(recConst, m), f.C("mz")), f.C("ms")), zero);
        Assert.True(f.Tc.IsDefEq(f.Tc.Infer(applied), a.App(m, zero)));

        // And a motive of the wrong shape is refused.
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("bad"), [], f.Type0, null);
        Assert.Throws<TypeCheckException>(() => f.Tc.Infer(a.App(recConst, f.C("bad"))));
    }

    // ---- iota ------------------------------------------------------------

    [Fact]
    public void Iota_reduces_the_base_case()
    {
        var f = NewFixture();
        f.AddNat();
        ExprArena a = f.Arena;

        ExprId nat = f.C("Nat");
        ExprId zero = f.C(f.Sub("Nat", "zero"));

        // M : Nat -> Type 0, mz : M zero, ms : forall n, M n -> M (succ n)
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("M"), [], a.Forall(f.N("n"), nat, f.Type0), null);
        ExprId m = f.C("M");
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("mz"), [], a.App(m, zero), null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("ms"), [],
            a.Forall(f.N("n"), nat,
                a.Forall(f.N("ih"), a.App(m, a.BVar(0)),
                    a.App(m, a.App(f.C(f.Sub("Nat", "succ")), a.BVar(1))))), null);

        ExprId rec = a.Const(f.Sub("Nat", "rec"), [f.Levels.Literal(1)]);
        ExprId applied = a.App(a.App(a.App(a.App(rec, m), f.C("mz")), f.C("ms")), zero);

        Assert.Equal(f.C("mz"), f.Tc.Whnf(applied));
    }

    [Fact]
    public void Iota_reduces_the_recursive_case_and_supplies_the_induction_hypothesis()
    {
        var f = NewFixture();
        f.AddNat();
        ExprArena a = f.Arena;

        ExprId nat = f.C("Nat");
        ExprId zero = f.C(f.Sub("Nat", "zero"));
        ExprId succ = f.C(f.Sub("Nat", "succ"));

        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("M"), [], a.Forall(f.N("n"), nat, f.Type0), null);
        ExprId m = f.C("M");
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("mz"), [], a.App(m, zero), null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("ms"), [],
            a.Forall(f.N("n"), nat,
                a.Forall(f.N("ih"), a.App(m, a.BVar(0)),
                    a.App(m, a.App(succ, a.BVar(1))))), null);

        ExprId rec = a.Const(f.Sub("Nat", "rec"), [f.Levels.Literal(1)]);
        ExprId prefix = a.App(a.App(a.App(rec, m), f.C("mz")), f.C("ms"));

        // rec .. (succ zero)  reduces to  ms zero (rec .. zero), and the inner call then
        // reduces to mz.
        ExprId one = a.App(succ, zero);
        ExprId reduced = f.Tc.Whnf(a.App(prefix, one));

        ExprId expected = a.App(a.App(f.C("ms"), zero), a.App(prefix, zero));
        Assert.True(f.Tc.IsDefEq(reduced, expected));

        // Two applications deep, the whole thing computes.
        ExprId two = a.App(succ, one);
        ExprId twice = f.Tc.Whnf(a.App(prefix, two));
        Assert.True(f.Tc.IsDefEq(twice, a.App(a.App(f.C("ms"), one), a.App(prefix, one))));
    }

    /// <summary>
    /// A projection at the head of an application spine must reduce.
    /// </summary>
    /// <remarks>
    /// This is the shape every class method has. Unfolding <c>LE.le Nat inst a b</c> yields
    /// <c>inst.1 a b</c> — a projection applied to arguments, not a projection standing
    /// alone. Reducing only whole-term projections leaves that stuck, and every instance
    /// method in the library stays opaque to definitional equality.
    /// </remarks>
    [Fact]
    public void A_projection_at_the_head_of_a_spine_reduces()
    {
        var f = NewFixture();
        ExprArena a = f.Arena;

        // structure Op where run : Nat -> Nat
        f.AddNat();
        ExprId nat = f.C("Nat");
        ExprId natToNat = f.Arrow(nat, nat);
        ExprId op = f.C("Op");

        f.Tc.AddInductive(
            new InductiveDecl(f.N("Op"), [], f.Type0, 0, 0,
                [new ConstructorDecl(f.Sub("Op", "mk"), f.Arrow(natToNat, op))]),
            f.Sub("Op", "rec"));

        // succOp : Op := Op.mk Nat.succ
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("succOp"), [], op,
            a.App(f.C(f.Sub("Op", "mk")), f.C(f.Sub("Nat", "succ"))));

        // run : Op -> Nat -> Nat := fun o => o.0
        ExprId runType = f.Arrow(op, natToNat);
        ExprId runValue = a.Lam(f.N("o"), op, a.Proj(f.N("Op"), 0, a.BVar(0)));
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("run"), [], runType, runValue);

        // run succOp Nat.zero  reduces through the projection to  Nat.succ Nat.zero
        ExprId zero = f.C(f.Sub("Nat", "zero"));
        ExprId applied = a.App(a.App(f.C("run"), f.C("succOp")), zero);
        ExprId expected = a.App(f.C(f.Sub("Nat", "succ")), zero);

        Assert.Equal(expected, f.Tc.Whnf(applied));

        // And the equality is visible to IsDefEq, which normalizes without delta and so
        // exercises a different path than Whnf does.
        Assert.True(f.Tc.IsDefEq(applied, expected));
    }

    /// <summary>
    /// Two stuck projections of the same field are equal when their targets are.
    /// </summary>
    /// <remarks>
    /// A projection whose target never becomes a constructor application is a normal form,
    /// not a failure — real terms reach this constantly, because the well-founded recursion
    /// encoding projects out of a tower built by recursion on a variable. Two such terms then
    /// meet with projections at the head, and comparing them structurally is the only thing
    /// left to do. Treating that as inequality made every proof that computes with a
    /// recursive function fail; fixing it took the declarations verified from Lean core from
    /// 2,987 to 3,215.
    /// </remarks>
    [Fact]
    public void Two_stuck_projections_are_equal_when_their_targets_are()
    {
        var f = NewFixture();
        ExprArena a = f.Arena;

        f.AddNat();
        ExprId nat = f.C("Nat");
        ExprId op = f.C("Op");

        f.Tc.AddInductive(
            new InductiveDecl(f.N("Op"), [], f.Type0, 0, 0,
                [new ConstructorDecl(f.Sub("Op", "mk"), f.Arrow(nat, op))]),
            f.Sub("Op", "rec"));

        // An opaque inhabitant: nothing can reduce it to a constructor application.
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("o"), [], op, null);

        // A definition that unfolds to it, so the two targets are equal but not identical.
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("o2"), [], op, f.C("o"));

        ExprId direct = a.Proj(f.N("Op"), 0, f.C("o"));
        ExprId viaDef = a.Proj(f.N("Op"), 0, f.C("o2"));

        // Both are stuck: neither target is a constructor application.
        Assert.Equal(direct, f.Tc.Whnf(direct));
        Assert.Equal(viaDef, f.Tc.Whnf(viaDef));

        Assert.True(f.Tc.IsDefEq(direct, viaDef));
        Assert.True(f.Tc.IsDefEq(viaDef, direct));

        // A different field of the same target is still not equal.
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("p"), [], op, null);
        Assert.False(f.Tc.IsDefEq(direct, a.Proj(f.N("Op"), 0, f.C("p"))));
    }

    // ---- the unsoundness corpus ------------------------------------------

    [Fact]
    public void A_non_strictly_positive_inductive_is_rejected()
    {
        // inductive Bad | mk : (Bad -> Bad) -> Bad
        //
        // Admitting this gives a fixed point of the identity and from there a proof of False.
        // The check that stops it is the single most important one in the kernel.
        var f = NewFixture();
        ExprId bad = f.C("Bad");

        var decl = new InductiveDecl(f.N("Bad"), [], f.Type0, 0, 0,
        [
            new ConstructorDecl(f.Sub("Bad", "mk"), f.Arrow(f.Arrow(bad, bad), bad)),
        ]);

        var ex = Assert.Throws<InductiveException>(() => f.Tc.AddInductive(decl, f.Sub("Bad", "rec")));
        Assert.Equal(InductiveErrorCode.NotStrictlyPositive, ex.Code);
    }

    [Fact]
    public void A_constructor_that_does_not_conclude_in_the_inductive_is_rejected()
    {
        var f = NewFixture();
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("Other"), [], f.Type0, null);

        var decl = new InductiveDecl(f.N("I"), [], f.Type0, 0, 0,
        [
            new ConstructorDecl(f.Sub("I", "mk"), f.C("Other")),
        ]);

        var ex = Assert.Throws<InductiveException>(() => f.Tc.AddInductive(decl, f.Sub("I", "rec")));
        Assert.Equal(InductiveErrorCode.BadConclusion, ex.Code);
    }

    [Fact]
    public void An_inductive_that_does_not_end_in_a_universe_is_rejected()
    {
        var f = NewFixture();
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("A"), [], f.Type0, null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("x"), [], f.C("A"), null);

        var decl = new InductiveDecl(f.N("I"), [], f.C("A"), 0, 0, []);
        var ex = Assert.Throws<InductiveException>(() => f.Tc.AddInductive(decl, f.Sub("I", "rec")));
        Assert.Equal(InductiveErrorCode.NotASort, ex.Code);
    }

    [Fact]
    public void Constructor_domains_see_only_the_preceding_parameters_and_fields()
    {
        var f = NewFixture();
        ExprArena a = f.Arena;
        // I (A B : Type) (x : A) (y : B) with fields (u : A) (v : B).
        ExprId Parameters(ExprId body) =>
            f.Arrow(f.Type0, f.Arrow(f.Type0, f.Arrow(a.BVar(1), f.Arrow(a.BVar(1), body))));
        ExprId result = f.C("I");
        for (uint i = 6; i > 2; i--) result = a.App(result, a.BVar(i - 1));
        ExprId ctor = Parameters(f.Arrow(a.BVar(3), f.Arrow(a.BVar(3), result)));
        var decl = new InductiveDecl(f.N("I"), [], Parameters(f.Type0), 4, 0,
            [new ConstructorDecl(f.Sub("I", "mk"), ctor)]);
        f.Tc.AddInductive(decl, f.Sub("I", "rec"));
        Assert.Equal(ctor, f.Tc.Infer(f.C(f.Sub("I", "mk"))));
    }

    [Fact]
    public void A_long_constructor_preserves_its_outermost_field_type()
    {
        var f = NewFixture();
        ExprId fields = f.C("I");
        for (int i = 67; i >= 0; i--) fields = f.Arrow(f.Arena.BVar((uint)i), fields);
        ExprId ctor = f.Arrow(f.Type0, fields);
        var decl = new InductiveDecl(f.N("I"), [], f.Arena.Sort(f.Levels.Literal(2)), 0, 0,
            [new ConstructorDecl(f.Sub("I", "mk"), ctor)]);
        f.Tc.AddInductive(decl, f.Sub("I", "rec"));
        Assert.Equal(ctor, f.Tc.Infer(f.C(f.Sub("I", "mk"))));
    }

    [Fact]
    public void A_declared_telescope_longer_than_the_type_is_rejected()
    {
        var f = NewFixture();
        var decl = new InductiveDecl(f.N("I"), [], f.Type0, numParams: 2, numIndices: 0, []);
        var ex = Assert.Throws<InductiveException>(() => f.Tc.AddInductive(decl, f.Sub("I", "rec")));
        Assert.Equal(InductiveErrorCode.BadTelescope, ex.Code);
    }

    [Fact]
    public void A_constructor_field_above_the_declared_universe_is_rejected()
    {
        // A Type 0 inductive cannot store a Type 1.
        var f = NewFixture();
        ExprId i = f.C("I");
        var decl = new InductiveDecl(f.N("I"), [], f.Type0, 0, 0,
        [
            new ConstructorDecl(f.Sub("I", "mk"), f.Arrow(f.Arena.Sort(f.Levels.Literal(2)), i)),
        ]);

        var ex = Assert.Throws<InductiveException>(() => f.Tc.AddInductive(decl, f.Sub("I", "rec")));
        Assert.Equal(InductiveErrorCode.UniverseTooLarge, ex.Code);
    }

    // ---- elimination restriction -----------------------------------------

    [Fact]
    public void An_empty_proposition_eliminates_into_any_universe()
    {
        // False has no constructors, so nothing can be extracted from a proof of it and
        // large elimination is safe. False.rec is what makes ex falso work at all types.
        var f = NewFixture();
        var decl = new InductiveDecl(f.N("False"), [], f.Prop, 0, 0, []);
        f.Tc.AddInductive(decl, f.Sub("False", "rec"));

        Assert.Single(f.Env.Get(f.Sub("False", "rec")).LevelParams);
    }

    [Fact]
    public void A_single_constructor_proposition_with_proof_fields_eliminates_largely()
    {
        // And, in effect: one constructor, both fields proofs.
        var f = NewFixture();
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("p"), [], f.Prop, null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("q"), [], f.Prop, null);

        ExprId conj = f.C("Conj");
        var decl = new InductiveDecl(f.N("Conj"), [], f.Prop, 0, 0,
        [
            new ConstructorDecl(f.Sub("Conj", "mk"), f.Arrow(f.C("p"), f.Arrow(f.C("q"), conj))),
        ]);
        f.Tc.AddInductive(decl, f.Sub("Conj", "rec"));

        Assert.Single(f.Env.Get(f.Sub("Conj", "rec")).LevelParams);
    }

    [Fact]
    public void A_two_constructor_proposition_eliminates_only_into_Prop()
    {
        // Or must not eliminate largely: doing so would let you read off which disjunct held,
        // and proof irrelevance says the two proofs are the same.
        var f = NewFixture();
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("p"), [], f.Prop, null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("q"), [], f.Prop, null);

        ExprId disj = f.C("Disj");
        var decl = new InductiveDecl(f.N("Disj"), [], f.Prop, 0, 0,
        [
            new ConstructorDecl(f.Sub("Disj", "inl"), f.Arrow(f.C("p"), disj)),
            new ConstructorDecl(f.Sub("Disj", "inr"), f.Arrow(f.C("q"), disj)),
        ]);
        f.Tc.AddInductive(decl, f.Sub("Disj", "rec"));

        Assert.Empty(f.Env.Get(f.Sub("Disj", "rec")).LevelParams);
    }

    [Fact]
    public void A_proposition_holding_data_eliminates_only_into_Prop()
    {
        // Exists, in effect: one constructor, but a field that is data rather than a proof
        // and does not appear in the indices. Large elimination here would extract the
        // witness from a proof.
        var f = NewFixture();
        var decl0 = new InductiveDecl(f.N("Nat"), [], f.Type0, 0, 0,
            [new ConstructorDecl(f.Sub("Nat", "zero"), f.C("Nat"))]);
        f.Tc.AddInductive(decl0, f.Sub("Nat", "rec"));

        ExprId ex = f.C("Ex");
        var decl = new InductiveDecl(f.N("Ex"), [], f.Prop, 0, 0,
        [
            new ConstructorDecl(f.Sub("Ex", "mk"), f.Arrow(f.C("Nat"), ex)),
        ]);
        f.Tc.AddInductive(decl, f.Sub("Ex", "rec"));

        Assert.Empty(f.Env.Get(f.Sub("Ex", "rec")).LevelParams);
    }

    [Fact]
    public void A_field_buried_inside_an_index_does_not_earn_large_elimination()
    {
        // The field must BE an index, not merely occur inside one. A kernel cannot know
        // whether the function wrapping it is injective: for `mk (n : Nat) : Foo (n % 2)`,
        // `mk 0` and `mk 2` both prove `Foo 0` and are definitionally equal by proof
        // irrelevance, so extracting the field would prove `0 = 2`. The syntactic rule is
        // the sound one, and it is also what Lean's kernel checks.
        //
        // `Int.NonNeg` is the case in Lean core: `mk (n : Nat) : NonNeg (Int.ofNat n)`.
        var f = NewFixture();
        f.AddNat();

        ExprId nat = f.C("Nat");
        ExprId concl = f.Arena.App(f.C("Foo"),
            f.Arena.App(f.C(f.Sub("Nat", "succ")), f.Arena.BVar(0)));

        var decl = new InductiveDecl(f.N("Foo"), [], f.Arrow(nat, f.Prop), 0, 1,
        [
            new ConstructorDecl(f.Sub("Foo", "mk"), f.Arena.Forall(f.N("n"), nat, concl)),
        ]);
        f.Tc.AddInductive(decl, f.Sub("Foo", "rec"));

        Assert.Empty(f.Env.Get(f.Sub("Foo", "rec")).LevelParams);
    }

    [Fact]
    public void A_family_that_is_a_proposition_at_some_universe_eliminates_only_into_Prop()
    {
        // inductive Two.{v} : Sort v | a | b
        //
        // At `v := 0` this is a proposition with two proofs, which proof irrelevance makes
        // equal. A recursor into every universe would tell them apart, so the family gets one
        // only when it can never be a proposition.
        var f = NewFixture();
        NameId v = f.N("v");
        ExprId two = f.Arena.Const(f.N("Two"), [f.Levels.Param(v)]);

        var decl = new InductiveDecl(f.N("Two"), [v], f.Arena.Sort(f.Levels.Param(v)), 0, 0,
        [
            new ConstructorDecl(f.Sub("Two", "a"), two),
            new ConstructorDecl(f.Sub("Two", "b"), two),
        ]);
        f.Tc.AddInductive(decl, f.Sub("Two", "rec"));

        Assert.Equal([v], f.Env.Get(f.Sub("Two", "rec")).LevelParams);
    }

    [Fact]
    public void A_family_that_is_never_a_proposition_eliminates_into_every_universe()
    {
        // inductive Two.{v} : Sort (v + 1) | a | b
        var f = NewFixture();
        NameId v = f.N("v");
        ExprId two = f.Arena.Const(f.N("Two"), [f.Levels.Param(v)]);

        var decl = new InductiveDecl(f.N("Two"), [v],
            f.Arena.Sort(f.Levels.Succ(f.Levels.Param(v))), 0, 0,
        [
            new ConstructorDecl(f.Sub("Two", "a"), two),
            new ConstructorDecl(f.Sub("Two", "b"), two),
        ]);
        f.Tc.AddInductive(decl, f.Sub("Two", "rec"));

        Assert.Equal(2, f.Env.Get(f.Sub("Two", "rec")).LevelParams.Length);
    }

    // ---- the shape of a declaration --------------------------------------

    [Fact]
    public void A_universe_behind_a_definition_is_a_universe()
    {
        // def T := Type;  inductive I : T
        //
        // Lean's `check_inductive_types` puts the type in weak head normal form before it
        // looks for a binder and again before `ensure_sort` (inductive.cpp, lines 253, 271 and
        // 276), so a universe behind a definition is a universe. This test asserted the
        // opposite until Mathlib's `Presieve.ofArrows`, whose indices are behind definitions,
        // showed the rule to be stricter than Lean's.
        var f = NewFixture();
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("T"), [],
            f.Arena.Sort(f.Levels.Literal(2)), f.Type0);

        var decl = new InductiveDecl(f.N("I"), [], f.C("T"), 0, 0, []);
        f.Tc.AddInductive(decl, f.Sub("I", "rec"));
        Assert.NotNull(f.Tc.FindRecursor(f.Sub("I", "rec")));
    }

    [Fact]
    public void A_constructor_type_that_only_reduces_to_the_inductive_is_rejected()
    {
        // inductive I : Type | mk : (fun x => x) I
        var f = NewFixture();
        ExprId identity = f.Arena.Lam(f.N("x"), f.Type0, f.Arena.BVar(0));

        var decl = new InductiveDecl(f.N("I"), [], f.Type0, 0, 0,
        [
            new ConstructorDecl(f.Sub("I", "mk"), f.Arena.App(identity, f.C("I"))),
        ]);

        var ex = Assert.Throws<InductiveException>(() => f.Tc.AddInductive(decl, f.Sub("I", "rec")));
        Assert.Equal(InductiveErrorCode.BadConclusion, ex.Code);
    }

    [Fact]
    public void A_constructor_whose_index_mentions_the_inductive_is_rejected()
    {
        // inductive I : Type -> Type | mk : I (I Nat)
        var f = NewFixture();
        f.AddNat();
        ExprId inner = f.Arena.App(f.C("I"), f.C("Nat"));

        var decl = new InductiveDecl(f.N("I"), [], f.Arrow(f.Type0, f.Type0), 0, 1,
        [
            new ConstructorDecl(f.Sub("I", "mk"), f.Arena.App(f.C("I"), inner)),
        ]);

        var ex = Assert.Throws<InductiveException>(() => f.Tc.AddInductive(decl, f.Sub("I", "rec")));
        Assert.Equal(InductiveErrorCode.BadConclusion, ex.Code);
    }

    [Fact]
    public void A_constructor_that_changes_a_parameter_is_rejected()
    {
        // inductive I (α : Type) : Type | mk : I Nat      -- for every α
        var f = NewFixture();
        f.AddNat();

        var decl = new InductiveDecl(f.N("I"), [], f.Arrow(f.Type0, f.Type0), 1, 0,
        [
            new ConstructorDecl(f.Sub("I", "mk"),
                f.Arena.Forall(f.N("α"), f.Type0, f.Arena.App(f.C("I"), f.C("Nat")))),
        ]);

        // Lean rejects this before it reads the conclusion: `check_uniform_ind_occs` requires
        // every occurrence of `I`, as written, to be applied to the parameter itself
        // (inductive.cpp, lines 118 to 152, called from `add_inductive` at line 1236 before
        // `check_constructors`).
        var ex = Assert.Throws<InductiveException>(() => f.Tc.AddInductive(decl, f.Sub("I", "rec")));
        Assert.Equal(InductiveErrorCode.NonUniformOccurrence, ex.Code);
    }

    [Fact]
    public void An_inductive_may_only_mention_universe_parameters_it_declares()
    {
        var f = NewFixture();
        ExprId sortV = f.Arena.Sort(f.Levels.Succ(f.Levels.Param(f.N("v"))));

        Assert.Throws<TypeCheckException>(() =>
            f.Tc.AddInductive(new InductiveDecl(f.N("I"), [], sortV, 0, 0, []), f.Sub("I", "rec")));
        Assert.Throws<TypeCheckException>(() =>
            f.Tc.AddInductive(
                new InductiveDecl(f.N("J"), [f.N("v"), f.N("v")], sortV, 0, 0, []), f.Sub("J", "rec")));
    }

    [Fact]
    public void A_family_cannot_take_a_name_that_is_already_declared()
    {
        // The recursor is the kernel's to generate. If something already holds its name, the
        // family is rejected whole: admitting the type next to a foreign `I.rec` would leave
        // an eliminator in the environment that this family's check never saw.
        var f = NewFixture();
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.Sub("I", "rec"), [], f.Type0, null);

        var decl = new InductiveDecl(f.N("I"), [], f.Type0, 0, 0, []);
        Assert.Throws<InductiveException>(() => f.Tc.AddInductive(decl, f.Sub("I", "rec")));
        Assert.False(f.Env.Contains(f.N("I")));
    }

    [Fact]
    public void Projection_instantiates_parameters_and_earlier_fields_in_binder_order()
    {
        // Pack (α : Type) (F : α → α → Type) has fields x y : α and g : α → F x y.
        var f = NewFixture();
        f.AddNat();
        ExprArena a = f.Arena;
        NameId pack = f.N("Pack");
        ExprId WithParameters(ExprId body) =>
            f.Arrow(f.Type0, f.Arrow(f.Arrow(a.BVar(0), f.Arrow(a.BVar(1), f.Type0)), body));
        ExprId g = f.Arrow(a.BVar(3), a.App(a.App(a.BVar(3), a.BVar(2)), a.BVar(1)));
        ExprId result = a.App(a.App(f.C(pack), a.BVar(4)), a.BVar(3));
        ExprId ctor = WithParameters(f.Arrow(a.BVar(1), f.Arrow(a.BVar(2), f.Arrow(g, result))));
        f.Tc.AddInductive(new InductiveDecl(pack, [], WithParameters(f.Type0), 2, 0,
            [new ConstructorDecl(f.Sub("Pack", "mk"), ctor)]), f.Sub("Pack", "rec"));

        ExprId nat = f.C("Nat");
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("F"), [], f.Arrow(nat, f.Arrow(nat, f.Type0)), null);
        ExprId type = a.App(a.App(f.C(pack), nat), f.C("F"));
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("p"), [], type, null);
        ExprId p = f.C("p");
        ExprId x = a.Proj(pack, 0, p), y = a.Proj(pack, 1, p), field = a.Proj(pack, 2, p);
        ExprId expected = f.Arrow(nat, a.App(a.App(f.C("F"), x), y));
        var reference = new Ref.RefChecker(f.Env, a, f.Tc);
        reference.ResetFuel();
        Assert.Equal(expected, reference.Infer(field));
        Assert.Equal(expected, f.Tc.Infer(field));
        Assert.Throws<TypeCheckException>(() => f.Tc.Infer(a.Proj(pack, 3, p)));
        ExprId swapped = f.Arrow(nat, a.App(a.App(f.C("F"), y), x));
        Assert.Throws<TypeCheckException>(() =>
            f.Tc.AddDeclaration(ConstantKind.Definition, f.N("bad"), [], swapped, field));
    }

    [Fact]
    public void Projection_substitutes_constructor_universes_only_in_the_field_domain()
    {
        // Cell.{v} (α : Sort v) has one field α → Sort v. In Cell.{1} T.{v},
        // the v of T belongs to the caller and must survive.
        var f = NewFixture();
        ExprArena a = f.Arena;
        NameId v = f.N("v"), cell = f.N("Cell");
        LevelId level = f.Levels.Param(v);
        ExprId sort = a.Sort(level);
        ExprId ctor = f.Arrow(sort, f.Arrow(f.Arrow(a.BVar(0), sort),
            a.App(a.Const(cell, [level]), a.BVar(1))));
        f.Tc.AddInductive(new InductiveDecl(cell, [v], f.Arrow(sort, a.Sort(f.Levels.Succ(level))), 1, 0,
            [new ConstructorDecl(f.Sub("Cell", "mk"), ctor)]), f.Sub("Cell", "rec"));
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("T"), [v], f.Type0, null);
        ExprId t = a.Const(f.N("T"), [level]);
        ExprId type = a.App(a.Const(cell, [f.Levels.Literal(1)]), t);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("p"), [v], type, null);
        ExprId field = a.Proj(cell, 0, a.Const(f.N("p"), [level]));
        Assert.Equal(f.Arrow(t, f.Type0), f.Tc.Infer(field));
    }

    // ---- projections out of propositions ---------------------------------

    [Fact]
    public void A_proof_field_depending_on_an_earlier_data_field_cannot_be_projected_from_Prop()
    {
        // Ex : Prop has fields n : Nat and h : P n. Even h would expose n in its type.
        var f = NewFixture();
        f.AddNat();
        ExprArena a = f.Arena;
        ExprId nat = f.C("Nat");
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("P"), [], f.Arrow(nat, f.Prop), null);
        ExprId ctor = f.Arrow(nat, f.Arrow(a.App(f.C("P"), a.BVar(0)), f.C("Ex")));
        f.Tc.AddInductive(new InductiveDecl(f.N("Ex"), [], f.Prop, 0, 0,
            [new ConstructorDecl(f.Sub("Ex", "mk"), ctor)]), f.Sub("Ex", "rec"));
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("p"), [], f.C("Ex"), null);
        TypeCheckException error = Assert.Throws<TypeCheckException>(() =>
            f.Tc.Infer(a.Proj(f.N("Ex"), 1, f.C("p"))));
        Assert.Contains("depends on field 0", error.Message, StringComparison.Ordinal);
    }

    [Fact]
    public void Data_cannot_be_projected_out_of_a_proof()
    {
        // inductive PBox (α : Type) : Prop | mk : α -> PBox α
        //
        // Any two proofs of `PBox Nat` are definitionally equal. If `p.1 : Nat` were allowed,
        // `(mk 0).1` and `(mk 1).1` would be equal too, and they reduce to 0 and 1.
        var f = NewFixture();
        f.AddNat();
        ExprArena a = f.Arena;

        var decl = new InductiveDecl(f.N("PBox"), [], f.Arrow(f.Type0, f.Prop), 1, 0,
        [
            new ConstructorDecl(f.Sub("PBox", "mk"),
                a.Forall(f.N("α"), f.Type0,
                    a.Forall(f.N("x"), a.BVar(0), a.App(f.C("PBox"), a.BVar(1))))),
        ]);
        f.Tc.AddInductive(decl, f.Sub("PBox", "rec"));
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("p"), [], a.App(f.C("PBox"), f.C("Nat")), null);

        Assert.Throws<TypeCheckException>(() => f.Tc.Infer(a.Proj(f.N("PBox"), 0, f.C("p"))));
    }

    [Fact]
    public void A_recursor_does_not_take_an_opaque_proof_apart()
    {
        // inductive Ex : Prop | mk : Nat -> Ex,  h : Ex,  f : Nat -> q
        //
        // `Ex` has one constructor and no indices, so it is shaped like a structure, and a
        // recursor applied to a value of a structure may rebuild the value from its
        // projections in order to compute. Doing that to `h` would produce `f h.1`, with a
        // witness projected out of a proof. The term stays as it is.
        var f = NewFixture();
        f.AddNat();
        ExprArena a = f.Arena;
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("q"), [], f.Prop, null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("f"), [], f.Arrow(f.C("Nat"), f.C("q")), null);

        f.Tc.AddInductive(new InductiveDecl(f.N("Ex"), [], f.Prop, 0, 0,
        [
            new ConstructorDecl(f.Sub("Ex", "mk"), f.Arrow(f.C("Nat"), f.C("Ex"))),
        ]), f.Sub("Ex", "rec"));
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("h"), [], f.C("Ex"), null);

        ExprId motive = a.Lam(f.N("_"), f.C("Ex"), f.C("q"));
        ExprId term = a.App(a.App(a.App(f.C(f.Sub("Ex", "rec")), motive), f.C("f")), f.C("h"));

        Assert.Equal(f.C("q"), f.Tc.Whnf(f.Tc.Infer(term)));
        Assert.Equal(term, f.Tc.Whnf(term));

        // On a constructor it computes as always.
        ExprId onCtor = a.App(a.App(a.App(f.C(f.Sub("Ex", "rec")), motive), f.C("f")),
            a.App(f.C(f.Sub("Ex", "mk")), f.C(f.Sub("Nat", "zero"))));
        Assert.Equal(a.App(f.C("f"), f.C(f.Sub("Nat", "zero"))), f.Tc.Whnf(onCtor));
    }

    [Fact]
    public void A_proof_can_be_projected_out_of_a_proof()
    {
        // inductive Both : Prop | mk : p -> q -> Both
        var f = NewFixture();
        ExprArena a = f.Arena;
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("p"), [], f.Prop, null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("q"), [], f.Prop, null);

        var decl = new InductiveDecl(f.N("Both"), [], f.Prop, 0, 0,
        [
            new ConstructorDecl(f.Sub("Both", "mk"),
                f.Arrow(f.C("p"), f.Arrow(f.C("q"), f.C("Both")))),
        ]);
        f.Tc.AddInductive(decl, f.Sub("Both", "rec"));
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("h"), [], f.C("Both"), null);

        Assert.Equal(f.C("q"), f.Tc.Infer(a.Proj(f.N("Both"), 1, f.C("h"))));
    }

    [Fact]
    public void Whether_a_structure_is_a_proposition_is_asked_at_its_universe_arguments()
    {
        // A structure whose universe is a parameter is a proposition at zero and only there.
        // The question has to be put to the type the projected value actually has, `S.{0} ..`
        // or `S.{1} ..`, and not to the declaration, where the answer is not yet settled.
        var f = NewFixture();
        f.AddNat();
        ExprArena a = f.Arena;
        NameId v = f.N("v");
        LevelId lv = f.Levels.Param(v);

        // inductive Hold.{v} (α : Sort v) : Sort v | mk : α -> Hold α
        ExprId holdV = a.Const(f.N("Hold"), [lv]);
        var decl = new InductiveDecl(f.N("Hold"), [v],
            a.Forall(f.N("α"), a.Sort(lv), a.Sort(lv)), 1, 0,
        [
            new ConstructorDecl(f.Sub("Hold", "mk"),
                a.Forall(f.N("α"), a.Sort(lv),
                    a.Forall(f.N("x"), a.BVar(0), a.App(holdV, a.BVar(1))))),
        ]);
        f.Tc.AddInductive(decl, f.Sub("Hold", "rec"));

        // At v := 1 it holds data and the data can be projected.
        ExprId holdNat = a.App(a.Const(f.N("Hold"), [f.Levels.Literal(1)]), f.C("Nat"));
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("d"), [], holdNat, null);
        Assert.Equal(f.C("Nat"), f.Tc.Infer(a.Proj(f.N("Hold"), 0, f.C("d"))));

        // At v := 0 it is a proposition holding a proof, and the proof can be projected.
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("p"), [], f.Prop, null);
        ExprId holdP = a.App(a.Const(f.N("Hold"), [LevelArena.Zero]), f.C("p"));
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("h"), [], holdP, null);
        Assert.Equal(f.C("p"), f.Tc.Infer(a.Proj(f.N("Hold"), 0, f.C("h"))));
    }

    // ---- quotients -------------------------------------------------------

    private static QuotNames QuotNamesOf(Fixture f) => new(
        f.N("Quot"), f.Sub("Quot", "mk"), f.Sub("Quot", "lift"), f.Sub("Quot", "ind"),
        f.N("Eq"), f.Sub("Eq", "refl"));

    /// <summary>{α : Sort u} → (α → α → Prop) → Sort u</summary>
    private static ExprId QuotType(Fixture f, NameId u)
    {
        ExprArena a = f.Arena;
        ExprId sortU = a.Sort(f.Levels.Param(u));
        ExprId relation = f.Arrow(a.BVar(0), f.Arrow(a.BVar(1), f.Prop));
        return a.Forall(f.N("α"), sortU, f.Arrow(relation, LeanProfile.Renovated ? a.Sort(f.Levels.Max(f.Levels.Literal(1), f.Levels.Param(u))) : sortU));
    }

    [Fact]
    public void Quot_is_admitted_at_its_own_type()
    {
        var f = NewFixture();
        NameId u = f.N("u");
        f.Tc.AddQuot(QuotNamesOf(f), QuotConstant.Type, f.N("Quot"), [u], QuotType(f, u));
        Assert.Equal(ConstantKind.Quot, f.Env.Get(f.N("Quot")).Kind);
    }

    [Fact]
    public void Quot_is_not_admitted_at_any_other_type()
    {
        // The quotient rule is written for one `Quot`. A file may state whatever type it
        // likes for a constant of that name, and stating it must not be enough.
        var f = NewFixture();
        NameId u = f.N("u");
        ExprId sortU = f.Arena.Sort(f.Levels.Param(u));

        Assert.Throws<TypeCheckException>(() =>
            f.Tc.AddQuot(QuotNamesOf(f), QuotConstant.Type, f.N("Quot"), [u],
                f.Arena.Forall(f.N("α"), sortU, sortU)));
        Assert.False(f.Env.Contains(f.N("Quot")));
    }

    [Fact]
    public void A_quotient_constant_must_carry_its_fixed_name_and_come_in_order()
    {
        var f = NewFixture();
        NameId u = f.N("u");

        Assert.Throws<TypeCheckException>(() =>
            f.Tc.AddQuot(QuotNamesOf(f), QuotConstant.Type, f.N("NotQuot"), [u], QuotType(f, u)));

        // `Quot.mk` is stated in terms of `Quot`, which must be the quotient type itself and
        // not an axiom that was given its name.
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("Quot"), [u], QuotType(f, u), null);
        ExprArena a = f.Arena;
        ExprId quot = a.Const(f.N("Quot"), [f.Levels.Param(u)]);
        ExprId relation = f.Arrow(a.BVar(0), f.Arrow(a.BVar(1), f.Prop));
        ExprId mkType = a.Forall(f.N("α"), a.Sort(f.Levels.Param(u)),
            a.Forall(f.N("r"), relation,
                f.Arrow(a.BVar(1), a.App(a.App(quot, a.BVar(2)), a.BVar(1)))));

        Assert.Throws<TypeCheckException>(() =>
            f.Tc.AddQuot(QuotNamesOf(f), QuotConstant.Mk, f.Sub("Quot", "mk"), [u], mkType));
    }
}

public sealed class InductiveTests(ValueKernelClassGuard guard) : InductiveTestsBase(guard)
{
    protected override bool UseValueChecker => true;
}

public sealed class InductiveTests_TermKernel(ValueKernelClassGuard guard) : InductiveTestsBase(guard)
{
    protected override bool UseValueChecker => false;
}
