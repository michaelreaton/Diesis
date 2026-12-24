// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// K-like reduction on <c>Eq</c>, isolated.
/// </summary>
/// <remarks>
/// Reproduced from the first remaining failure against real Lean core. Tracing
/// <c>eq_of_heq</c> reduced the whole question to whether <c>cast h x</c> computes to
/// <c>x</c> when <c>h : α = α</c>, which needs the eliminator to reduce on a proof that is
/// not literally written as <c>Eq.refl</c>. Building Eq from scratch here makes that one
/// question testable in milliseconds instead of by re-checking three thousand declarations.
/// </remarks>
public abstract class EqKReductionTestsBase(ValueKernelClassGuard guard) : DualKernelTestBase(guard)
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
        public NameId Sub(string p, string c) => Names.Str(N(p), c);
        public ExprId Prop => Arena.Sort(LevelArena.Zero);
        public ExprId Type0 => Arena.Sort(Levels.Literal(1));
        public ExprId C(NameId n) => Arena.Const(n, ReadOnlySpan<LevelId>.Empty);
        public ExprId C(string s) => C(N(s));
    }

    /// <summary>Declares <c>Eq</c> with its single constructor and returns its recursor.</summary>
    private static RecursorMeta AddEq(Fixture f)
    {
        ExprArena a = f.Arena;
        NameId u = f.N("u");
        LevelId lu = f.Levels.Param(u);

        // Eq : {a : Sort u} -> a -> a -> Prop     (2 parameters, 1 index)
        ExprId eqType = a.Forall(f.N("A"), a.Sort(lu),
            a.Forall(f.N("a"), a.BVar(0),
                a.Forall(f.N("b"), a.BVar(1), f.Prop)));

        // Eq.refl : {A : Sort u} -> (a : A) -> Eq A a a
        ExprId eqConst = a.Const(f.N("Eq"), [lu]);
        ExprId reflType = a.Forall(f.N("A"), a.Sort(lu),
            a.Forall(f.N("a"), a.BVar(0),
                a.App(a.App(a.App(eqConst, a.BVar(1)), a.BVar(0)), a.BVar(0))));

        f.Tc.MotiveUniverse = f.N("v");

        return f.Tc.AddInductive(
            new InductiveDecl(f.N("Eq"), [u], eqType, numParams: 2, numIndices: 1,
                [new ConstructorDecl(f.Sub("Eq", "refl"), reflType)]),
            f.Sub("Eq", "rec"));
    }

    [Fact]
    public void Eq_is_a_subsingleton_and_its_recursor_is_K_like()
    {
        var f = NewFixture();
        RecursorMeta rec = AddEq(f);

        Assert.True(rec.IsK, "Eq has one field-free constructor in Prop, so its recursor is K-like");

        // Motive universe plus Eq's own: large elimination is what makes Eq.rec usable at all.
        Assert.Equal(2, f.Env.Get(f.Sub("Eq", "rec")).LevelParams.Length);
        Assert.Equal(6, rec.Arity);   // A, a, motive, refl, b, h
    }

    [Fact]
    public void The_eliminator_reduces_on_a_literal_refl()
    {
        var f = NewFixture();
        AddEq(f);
        ExprArena a = f.Arena;

        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("A"), [], f.Type0, null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("x"), [], f.C("A"), null);

        LevelId one = f.Levels.Literal(1);
        ExprId eqA = a.Const(f.N("Eq"), [one]);

        // motive : forall (b : A), Eq A x b -> Type 0
        ExprId motiveType = a.Forall(f.N("b"), f.C("A"),
            a.Forall(f.N("h"), a.App(a.App(a.App(eqA, f.C("A")), f.C("x")), a.BVar(0)), f.Type0));
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("M"), [], motiveType, null);

        ExprId refl = a.App(a.App(a.Const(f.Sub("Eq", "refl"), [one]), f.C("A")), f.C("x"));

        // m : M x (Eq.refl A x)
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("m"), [],
            a.App(a.App(f.C("M"), f.C("x")), refl), null);

        ExprId rec = a.Const(f.Sub("Eq", "rec"), [one, one]);
        ExprId applied = a.App(a.App(a.App(a.App(a.App(a.App(
            rec, f.C("A")), f.C("x")), f.C("M")), f.C("m")), f.C("x")), refl);

        Assert.Equal(f.C("m"), f.Tc.Whnf(applied));
    }

    /// <summary>
    /// The case that matters, and the one the export exposed.
    /// </summary>
    /// <remarks>
    /// The proof is an opaque axiom rather than a literal <c>Eq.refl</c>. Because Eq is a
    /// subsingleton, every inhabitant of <c>x = x</c> is definitionally reflexivity, so the
    /// eliminator must still compute. Without this, anything that casts along an equation —
    /// which is most of a real library — stops dead.
    /// </remarks>
    [Fact]
    public void The_eliminator_reduces_on_an_opaque_proof()
    {
        var f = NewFixture();
        AddEq(f);
        ExprArena a = f.Arena;

        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("A"), [], f.Type0, null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("x"), [], f.C("A"), null);

        LevelId one = f.Levels.Literal(1);
        ExprId eqA = a.Const(f.N("Eq"), [one]);
        ExprId xEqX = a.App(a.App(a.App(eqA, f.C("A")), f.C("x")), f.C("x"));

        // h : x = x, but opaque: nothing says it is Eq.refl.
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("h"), [], xEqX, null);

        ExprId motiveType = a.Forall(f.N("b"), f.C("A"),
            a.Forall(f.N("hh"), a.App(a.App(a.App(eqA, f.C("A")), f.C("x")), a.BVar(0)), f.Type0));
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("M"), [], motiveType, null);

        ExprId refl = a.App(a.App(a.Const(f.Sub("Eq", "refl"), [one]), f.C("A")), f.C("x"));
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("m"), [],
            a.App(a.App(f.C("M"), f.C("x")), refl), null);

        ExprId rec = a.Const(f.Sub("Eq", "rec"), [one, one]);
        ExprId applied = a.App(a.App(a.App(a.App(a.App(a.App(
            rec, f.C("A")), f.C("x")), f.C("M")), f.C("m")), f.C("x")), f.C("h"));

        Assert.Equal(f.C("m"), f.Tc.Whnf(applied));
    }

    /// <summary>
    /// The full reproduction of the failure against real Lean core.
    /// </summary>
    /// <remarks>
    /// Tracing <c>eq_of_heq</c> reduced to whether <c>cast h x</c> computes to <c>x</c> when
    /// <c>h : A = A</c>. That needs delta to unfold <c>cast</c>, then K to fire on the
    /// <c>Eq.rec</c> underneath it — two rules composing, which neither of the tests above
    /// exercises on its own.
    /// </remarks>
    [Fact]
    public void Cast_along_a_reflexive_equation_is_the_identity()
    {
        var f = NewFixture();
        AddEq(f);
        ExprArena a = f.Arena;

        LevelId one = f.Levels.Literal(1);   // Sort 1 = Type 0
        LevelId two = f.Levels.Literal(2);   // equations between Type 0s live at Sort 2

        ExprId type0 = f.Type0;
        ExprId eqOfTypes = a.Const(f.N("Eq"), [two]);

        // cast : {A B : Type 0} -> Eq (Type 0) A B -> A -> B
        //      := fun A B h x => Eq.rec (Type 0) A (fun X _ => X) x B h
        ExprId eqAB = a.App(a.App(a.App(eqOfTypes, type0), a.BVar(1)), a.BVar(0));
        ExprId castType =
            a.Forall(f.N("A"), type0,
            a.Forall(f.N("B"), type0,
            a.Forall(f.N("h"), eqAB,
            a.Forall(f.N("x"), a.BVar(2), a.BVar(2)))));

        // motive := fun (X : Type 0) (_ : Eq (Type 0) A X) => X
        ExprId motive =
            a.Lam(f.N("X"), type0,
            a.Lam(f.N("_"), a.App(a.App(a.App(eqOfTypes, type0), a.BVar(4)), a.BVar(0)),
                a.BVar(1)));

        ExprId eqRec = a.Const(f.Sub("Eq", "rec"), [one, two]);
        ExprId body = a.App(a.App(a.App(a.App(a.App(a.App(
            eqRec, type0), a.BVar(3)), motive), a.BVar(0)), a.BVar(2)), a.BVar(1));

        ExprId castValue =
            a.Lam(f.N("A"), type0,
            a.Lam(f.N("B"), type0,
            a.Lam(f.N("h"), eqAB,
            a.Lam(f.N("x"), a.BVar(2), body))));

        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("cast"), [], castType, castValue);

        // A : Type 0, x : A, h : A = A but opaque.
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("A"), [], type0, null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("x"), [], f.C("A"), null);
        ExprId aEqA = a.App(a.App(a.App(eqOfTypes, type0), f.C("A")), f.C("A"));
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("h"), [], aEqA, null);

        ExprId casted = a.App(a.App(a.App(a.App(f.C("cast"), f.C("A")), f.C("A")), f.C("h")), f.C("x"));

        Assert.Equal(f.C("x"), f.Tc.Whnf(casted));
        Assert.True(f.Tc.IsDefEq(casted, f.C("x")));
    }

    [Fact]
    public void The_eliminator_does_not_reduce_when_the_endpoints_differ()
    {
        // K is only sound when the type forces the two sides equal. A proof of `x = y` for
        // genuinely distinct x and y must not be treated as reflexivity, or the eliminator
        // would compute a value at the wrong index.
        var f = NewFixture();
        AddEq(f);
        ExprArena a = f.Arena;

        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("A"), [], f.Type0, null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("x"), [], f.C("A"), null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("y"), [], f.C("A"), null);

        LevelId one = f.Levels.Literal(1);
        ExprId eqA = a.Const(f.N("Eq"), [one]);
        ExprId xEqY = a.App(a.App(a.App(eqA, f.C("A")), f.C("x")), f.C("y"));
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("hxy"), [], xEqY, null);

        ExprId motiveType = a.Forall(f.N("b"), f.C("A"),
            a.Forall(f.N("hh"), a.App(a.App(a.App(eqA, f.C("A")), f.C("x")), a.BVar(0)), f.Type0));
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("M"), [], motiveType, null);

        ExprId refl = a.App(a.App(a.Const(f.Sub("Eq", "refl"), [one]), f.C("A")), f.C("x"));
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("m"), [],
            a.App(a.App(f.C("M"), f.C("x")), refl), null);

        ExprId rec = a.Const(f.Sub("Eq", "rec"), [one, one]);
        ExprId applied = a.App(a.App(a.App(a.App(a.App(a.App(
            rec, f.C("A")), f.C("x")), f.C("M")), f.C("m")), f.C("y")), f.C("hxy"));

        // Stuck, and it must stay stuck.
        Assert.NotEqual(f.C("m"), f.Tc.Whnf(applied));
    }

    /// <summary>
    /// K is applied to the major premise as it is written, before it is normalised.
    /// </summary>
    /// <remarks>
    /// The proof here is <c>Nat.rec (motive := fun _ => x = x) h (fun _ ih => ih) n</c>, which
    /// reduces to <c>h</c> only after <c>n</c> recursor steps. Its type is <c>x = x</c> without
    /// any of them, so K needs none: as in Lean's <c>inductive_reduce_rec</c>, the type decides
    /// it and the proof is never reduced.
    /// </remarks>
    [Fact]
    public void K_is_applied_before_the_major_premise_is_normalised()
    {
        var f = NewFixture();
        AddEq(f);
        ExprArena a = f.Arena;

        f.Tc.MotiveUniverse = f.N("w");
        TestBuiltins.Reserve(f.Names, a, f.Tc).AddNat();

        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("A"), [], f.Type0, null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("x"), [], f.C("A"), null);

        LevelId one = f.Levels.Literal(1);
        ExprId eqA = a.Const(f.N("Eq"), [one]);
        ExprId xEqX = a.App(a.App(a.App(eqA, f.C("A")), f.C("x")), f.C("x"));
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("h"), [], xEqX, null);

        ExprId motiveType = a.Forall(f.N("b"), f.C("A"),
            a.Forall(f.N("hh"), a.App(a.App(a.App(eqA, f.C("A")), f.C("x")), a.BVar(0)), f.Type0));
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("M"), [], motiveType, null);
        ExprId refl = a.App(a.App(a.Const(f.Sub("Eq", "refl"), [one]), f.C("A")), f.C("x"));
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("m"), [],
            a.App(a.App(f.C("M"), f.C("x")), refl), null);

        // slow := Nat.rec (motive := fun _ => x = x) h (fun _ ih => ih) 10^7
        ExprId natRec = a.Const(f.Sub("Nat", "rec"), [LevelArena.Zero]);
        ExprId slow = a.App(a.App(a.App(a.App(natRec,
            a.Lam(f.N("_"), f.C("Nat"), xEqX)),
            f.C("h")),
            a.Lam(f.N("_"), f.C("Nat"), a.Lam(f.N("ih"), xEqX, a.BVar(0)))),
            a.NatLit(10_000_000UL));

        ExprId rec = a.Const(f.Sub("Eq", "rec"), [one, one]);
        ExprId applied = a.App(a.App(a.App(a.App(a.App(a.App(
            rec, f.C("A")), f.C("x")), f.C("M")), f.C("m")), f.C("x")), slow);

        f.Tc.ResetFuel(200_000);
        Assert.Equal(f.C("m"), f.Tc.Whnf(applied));
    }
}

public sealed class EqKReductionTests(ValueKernelClassGuard guard) : EqKReductionTestsBase(guard)
{
    protected override bool UseValueChecker => true;
}

public sealed class EqKReductionTests_TermKernel(ValueKernelClassGuard guard) : EqKReductionTestsBase(guard)
{
    protected override bool UseValueChecker => false;
}
