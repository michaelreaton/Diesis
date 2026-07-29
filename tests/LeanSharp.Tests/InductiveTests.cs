using System;
using System.Collections.Generic;
using LeanSharp;
using Xunit;

namespace LeanSharp.Tests;

public sealed class InductiveTests
{
    private sealed class Fixture
    {
        public NameTable Names { get; } = new();
        public LevelArena Levels { get; } = new();
        public ExprArena Arena { get; }
        public Env Env { get; } = new();
        public TypeChecker Tc { get; }

        public Fixture()
        {
            Arena = new ExprArena(Levels);
            Tc = new TypeChecker(Env, Arena);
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
        var f = new Fixture();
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
        var f = new Fixture();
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
        var f = new Fixture();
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
        var f = new Fixture();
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
        var f = new Fixture();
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
        var f = new Fixture();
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
        var f = new Fixture();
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
        var f = new Fixture();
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
        var f = new Fixture();
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("A"), [], f.Type0, null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("x"), [], f.C("A"), null);

        var decl = new InductiveDecl(f.N("I"), [], f.C("A"), 0, 0, []);
        var ex = Assert.Throws<InductiveException>(() => f.Tc.AddInductive(decl, f.Sub("I", "rec")));
        Assert.Equal(InductiveErrorCode.NotASort, ex.Code);
    }

    [Fact]
    public void A_declared_telescope_longer_than_the_type_is_rejected()
    {
        var f = new Fixture();
        var decl = new InductiveDecl(f.N("I"), [], f.Type0, numParams: 2, numIndices: 0, []);
        var ex = Assert.Throws<InductiveException>(() => f.Tc.AddInductive(decl, f.Sub("I", "rec")));
        Assert.Equal(InductiveErrorCode.BadTelescope, ex.Code);
    }

    [Fact]
    public void A_constructor_field_above_the_declared_universe_is_rejected()
    {
        // A Type 0 inductive cannot store a Type 1.
        var f = new Fixture();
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
        var f = new Fixture();
        var decl = new InductiveDecl(f.N("False"), [], f.Prop, 0, 0, []);
        f.Tc.AddInductive(decl, f.Sub("False", "rec"));

        Assert.Single(f.Env.Get(f.Sub("False", "rec")).LevelParams);
    }

    [Fact]
    public void A_single_constructor_proposition_with_proof_fields_eliminates_largely()
    {
        // And, in effect: one constructor, both fields proofs.
        var f = new Fixture();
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
        var f = new Fixture();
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
        var f = new Fixture();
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
        var f = new Fixture();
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
}
