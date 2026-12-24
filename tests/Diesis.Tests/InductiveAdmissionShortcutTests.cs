// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// Admitting a family opens its telescopes and reads its fields up to weak head normal form. A pi
/// or a sort is already in that form and is not reduced again, and a constructor parameter written
/// exactly as the type's own is not instantiated and compared. Neither may change what is admitted:
/// a form that needs reducing is still reduced, and a parameter written differently is still
/// compared with the type's.
/// </summary>
public sealed class InductiveAdmissionShortcutTests
{
    private sealed class World
    {
        public NameTable Names { get; } = new();
        public LevelArena Levels { get; } = new();
        public ExprArena Arena { get; }
        public Env Env { get; } = new();
        public TypeChecker Tc { get; }

        public World(bool useValueChecker)
        {
            Arena = new ExprArena(Levels);
            Tc = new TypeChecker(Env, Arena) { UseValueChecker = useValueChecker };
            Tc.MotiveUniverse = Names.FromParts("u");
        }

        public NameId N(string s) => Names.FromParts(s);
        public ExprId C(string s) => Arena.Const(N(s), ReadOnlySpan<LevelId>.Empty);
        public ExprId V(uint i) => Arena.BVar(i);
        public ExprId Type0 => Arena.Sort(Levels.Literal(1));
        public ExprId Type1 => Arena.Sort(Levels.Literal(2));
        public ExprId Pi(string x, ExprId domain, ExprId body) => Arena.Forall(N(x), domain, body);
        public ExprId Arrow(ExprId domain, ExprId body) => Arena.Forall(N("_"), domain, body);
        public ExprId Lam(string x, ExprId domain, ExprId body) => Arena.Lam(N(x), domain, body);
        public ExprId Apps(ExprId f, params ExprId[] args)
        {
            foreach (ExprId a in args) f = Arena.App(f, a);
            return f;
        }

        public void AddNat()
        {
            ExprId nat = C("Nat");
            Tc.AddInductive(new InductiveDecl(N("Nat"), [], Type0, 0, 0,
            [
                new ConstructorDecl(N("Nat.zero"), nat),
                new ConstructorDecl(N("Nat.succ"), Arrow(nat, nat)),
            ]), N("Nat.rec"));
        }

        public void Define(string name, ExprId type, ExprId value)
            => Tc.AddDeclaration(ConstantKind.Definition, N(name), [], type, value);

        public ExprId TypeOf(string name) => Env.Find(N(name))!.Type;

        public int LeadingBinders(ExprId type)
        {
            int count = 0;
            for (ExprId e = type; Arena.Kind(e) == ExprKind.ForallE; e = Arena.BindingBody(e)) count++;
            return count;
        }

        /// <summary>The domain of the binder <paramref name="index"/> places down a pi telescope.</summary>
        public ExprId DomainAt(ExprId type, int index)
        {
            for (int i = 0; i < index; i++) type = Arena.BindingBody(type);
            return Arena.BindingDomain(type);
        }
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void An_index_hidden_behind_a_definition_is_still_found(bool useValueChecker)
    {
        // def Tf : Type 1 := Nat → Type, and inductive Fam : Tf | mk : Fam Nat.zero
        var w = new World(useValueChecker);
        w.AddNat();
        w.Define("Tf", w.Type1, w.Arrow(w.C("Nat"), w.Type0));

        RecursorMeta rec = w.Tc.AddInductive(new InductiveDecl(w.N("Fam"), [], w.C("Tf"), 0, 1,
        [
            new ConstructorDecl(w.N("Fam.mk"), w.Apps(w.C("Fam"), w.C("Nat.zero"))),
        ]), w.N("Fam.rec"));

        Assert.Equal(1u, rec.NumIndices);
        Assert.Equal(1u, rec.NumMinors);

        // ∀ {motive : ∀ (a : Nat), Fam a → Sort u} (mk : motive Nat.zero Fam.mk) {a : Nat} (t : Fam a), motive a t
        Assert.Equal(4, w.LeadingBinders(w.TypeOf("Fam.rec")));
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void An_index_count_that_the_definition_does_not_reach_is_refused(bool useValueChecker)
    {
        // Claiming two indices of a type that unfolds to one.
        var w = new World(useValueChecker);
        w.AddNat();
        w.Define("Tf", w.Type1, w.Arrow(w.C("Nat"), w.Type0));

        var ex = Assert.Throws<InductiveException>(() => w.Tc.AddInductive(
            new InductiveDecl(w.N("Fam"), [], w.C("Tf"), 0, 2,
            [
                new ConstructorDecl(w.N("Fam.mk"), w.Apps(w.C("Fam"), w.C("Nat.zero"))),
            ]), w.N("Fam.rec")));
        Assert.Equal(InductiveErrorCode.BadTelescope, ex.Code);
        Assert.False(w.Env.Contains(w.N("Fam")));
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void A_positive_occurrence_behind_a_definition_is_recursive(bool useValueChecker)
    {
        // def Fn : Type → Type := fun X => Nat → X, and inductive Tree | mk : Fn Tree → Tree
        var w = new World(useValueChecker);
        w.AddNat();
        w.Define("Fn", w.Arrow(w.Type0, w.Type0), w.Lam("X", w.Type0, w.Arrow(w.C("Nat"), w.V(1))));

        RecursorMeta rec = w.Tc.AddInductive(new InductiveDecl(w.N("Tree"), [], w.Type0, 0, 0,
        [
            new ConstructorDecl(w.N("Tree.mk"), w.Arrow(w.Apps(w.C("Fn"), w.C("Tree")), w.C("Tree"))),
        ]), w.N("Tree.rec"));

        Assert.Equal(1u, rec.NumMinors);

        // ∀ {motive : Tree → Sort u} (mk : ∀ (a : Fn Tree) (ih : ∀ (n : Nat), motive (a n)), motive (Tree.mk a)) ...
        // The field is recursive, so its minor premise carries an induction hypothesis.
        ExprId minor = w.DomainAt(w.TypeOf("Tree.rec"), 1);
        Assert.Equal(2, w.LeadingBinders(minor));
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void A_negative_occurrence_behind_a_definition_is_refused(bool useValueChecker)
    {
        // def Neg : Type → Type := fun X => X → Nat, and inductive Bad | mk : Neg Bad → Bad
        var w = new World(useValueChecker);
        w.AddNat();
        w.Define("Neg", w.Arrow(w.Type0, w.Type0), w.Lam("X", w.Type0, w.Arrow(w.V(0), w.C("Nat"))));

        var ex = Assert.Throws<InductiveException>(() => w.Tc.AddInductive(
            new InductiveDecl(w.N("Bad"), [], w.Type0, 0, 0,
            [
                new ConstructorDecl(w.N("Bad.mk"), w.Arrow(w.Apps(w.C("Neg"), w.C("Bad")), w.C("Bad"))),
            ]), w.N("Bad.rec")));
        Assert.Equal(InductiveErrorCode.NotStrictlyPositive, ex.Code);
        Assert.False(w.Env.Contains(w.N("Bad")));
        Assert.False(w.Env.Contains(w.N("Bad.mk")));
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void A_pi_field_is_read_as_written(bool useValueChecker)
    {
        var w = new World(useValueChecker);
        w.AddNat();

        // inductive Wide | mk : (Nat → Nat → Wide) → Wide
        RecursorMeta rec = w.Tc.AddInductive(new InductiveDecl(w.N("Wide"), [], w.Type0, 0, 0,
        [
            new ConstructorDecl(w.N("Wide.mk"),
                w.Arrow(w.Arrow(w.C("Nat"), w.Arrow(w.C("Nat"), w.C("Wide"))), w.C("Wide"))),
        ]), w.N("Wide.rec"));
        Assert.Equal(1u, rec.NumMinors);
        Assert.Equal(2, w.LeadingBinders(w.DomainAt(w.TypeOf("Wide.rec"), 1)));

        // inductive Narrow | mk : ((Narrow → Nat) → Nat) → Narrow: a second arrow to the left
        // of the occurrence is a negative one, and a pi domain is not skipped.
        var bad = Assert.Throws<InductiveException>(() => w.Tc.AddInductive(
            new InductiveDecl(w.N("Narrow"), [], w.Type0, 0, 0,
            [
                new ConstructorDecl(w.N("Narrow.mk"),
                    w.Arrow(w.Arrow(w.Arrow(w.C("Narrow"), w.C("Nat")), w.C("Nat")), w.C("Narrow"))),
            ]), w.N("Narrow.rec")));
        Assert.Equal(InductiveErrorCode.NotStrictlyPositive, bad.Code);
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void Constructor_parameters_written_as_the_types_are_not_compared_again(bool useValueChecker)
    {
        // structure F (α : Type) (β : Type) (f : α → β) where x : α; y : β
        var w = new World(useValueChecker);
        ExprId family = w.Pi("α", w.Type0, w.Pi("β", w.Type0, w.Pi("f", w.Arrow(w.V(1), w.V(1)), w.Type0)));
        ExprId mk = w.Pi("α", w.Type0, w.Pi("β", w.Type0, w.Pi("f", w.Arrow(w.V(1), w.V(1)),
            w.Pi("x", w.V(2), w.Pi("y", w.V(2), w.Apps(w.C("F"), w.V(4), w.V(3), w.V(2)))))));

        RecursorMeta rec = w.Tc.AddInductive(
            new InductiveDecl(w.N("F"), [], family, 3, 0, [new ConstructorDecl(w.N("F.mk"), mk)]), w.N("F.rec"));
        Assert.Equal(3u, rec.NumParams);
        Assert.Equal(1u, rec.NumMinors);

        // The recursor takes the type's own parameter domains.
        ExprId recType = w.TypeOf("F.rec");
        Assert.Equal(w.Type0, w.DomainAt(recType, 0));
        Assert.Equal(w.Type0, w.DomainAt(recType, 1));
        Assert.Equal(w.Arrow(w.V(1), w.V(1)), w.DomainAt(recType, 2));
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void A_parameter_written_differently_but_equal_is_still_accepted(bool useValueChecker)
    {
        // inductive Box (α : Type) | mk : ∀ (α : (fun X : Type 1 => X) Type) (x : α), Box α
        var w = new World(useValueChecker);
        ExprId redex = w.Apps(w.Lam("X", w.Type1, w.V(0)), w.Type0);
        ExprId mk = w.Pi("α", redex, w.Pi("x", w.V(0), w.Apps(w.C("Box"), w.V(1))));

        RecursorMeta rec = w.Tc.AddInductive(new InductiveDecl(w.N("Box"), [], w.Arrow(w.Type0, w.Type0), 1, 0,
            [new ConstructorDecl(w.N("Box.mk"), mk)]), w.N("Box.rec"));
        Assert.Equal(1u, rec.NumMinors);

        // What is generated speaks of the type's parameter, not of the constructor's spelling.
        Assert.Equal(w.Type0, w.DomainAt(w.TypeOf("Box.rec"), 0));
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void A_later_constructor_is_compared_after_an_earlier_one_matched(bool useValueChecker)
    {
        // The first constructor spells its parameter as the type does, the second does not.
        var w = new World(useValueChecker);
        ExprId redex = w.Apps(w.Lam("X", w.Type1, w.V(0)), w.Type0);
        ExprId plain = w.Pi("α", w.Type0, w.Apps(w.C("Two"), w.V(0)));
        ExprId spelled = w.Pi("α", redex, w.Pi("x", w.V(0), w.Apps(w.C("Two"), w.V(1))));

        RecursorMeta rec = w.Tc.AddInductive(new InductiveDecl(w.N("Two"), [], w.Arrow(w.Type0, w.Type0), 1, 0,
        [
            new ConstructorDecl(w.N("Two.plain"), plain),
            new ConstructorDecl(w.N("Two.spelled"), spelled),
        ]), w.N("Two.rec"));
        Assert.Equal(2u, rec.NumMinors);
    }
}
