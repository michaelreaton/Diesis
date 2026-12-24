// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using Xunit;

namespace Diesis.Tests;

public sealed class InductiveBVarGenerationTests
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
        public ExprId C(string s, params LevelId[] levels) => Arena.Const(N(s), levels);
        public ExprId V(uint i) => Arena.BVar(i);
        public ExprId Prop => Arena.Sort(LevelArena.Zero);
        public ExprId Type0 => Arena.Sort(Levels.Literal(1));
        public ExprId Pi(string x, ExprId domain, ExprId body, BinderInfo info = BinderInfo.Default)
            => Arena.Forall(N(x), domain, body, info);
        public ExprId Lam(string x, ExprId domain, ExprId body, BinderInfo info = BinderInfo.Default)
            => Arena.Lam(N(x), domain, body, info);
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
                new ConstructorDecl(N("Nat.succ"), Pi("n", nat, nat)),
            ]), N("Nat.rec"));
        }

        public ExprId RecursorType(string name) => Env.Find(N(name))!.Type;
    }

#if DIESIS_V5
    [Theory]
    [InlineData(2147483647u, 0u)]
    [InlineData(0u, 2147483647u)]
    [InlineData(uint.MaxValue, 0u)]
    [InlineData(0u, uint.MaxValue)]
    public void Declared_counts_cannot_size_arrays_before_checking_the_telescope(uint parameters, uint indices)
    {
        var w = new World(true);
        NameId name = w.N("TooMany");
        var decl = new InductiveDecl(name, [], w.Type0, parameters, indices, []);
        InductiveException error = Assert.Throws<InductiveException>(() => w.Tc.AddInductive(decl, w.N("rec")));
        Assert.Equal(InductiveErrorCode.BadTelescope, error.Code);
        Assert.Null(w.Env.Find(name));
    }
#endif

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void Indexed_higher_order_recursive_inductive_matches_expected_recursor_and_rules(bool useValueChecker)
    {
        // inductive HTree (α : Type) : Nat → Type
        // | leaf (a : α) : HTree α Nat.zero
        // | branch (n : Nat) (f : Nat → HTree α n) : HTree α (Nat.succ n)
        var w = new World(useValueChecker);
        w.AddNat();
        ExprArena a = w.Arena;
        ExprId nat = w.C("Nat");
        ExprId zero = w.C("Nat.zero");
        ExprId succ = w.C("Nat.succ");
        ExprId htree = w.C("HTree");

        ExprId family = w.Pi("α", w.Type0, w.Pi("i", nat, w.Type0));
        ExprId leaf = w.Pi("α", w.Type0, w.Pi("a", w.V(0), w.Apps(htree, w.V(1), zero)));
        ExprId branch = w.Pi("α", w.Type0,
            w.Pi("n", nat,
            w.Pi("f", w.Pi("k", nat, w.Apps(htree, w.V(2), w.V(1))),
                w.Apps(htree, w.V(2), w.Apps(succ, w.V(1))))));

        RecursorMeta rec = w.Tc.AddInductive(new InductiveDecl(w.N("HTree"), [], family, 1, 1,
        [
            new ConstructorDecl(w.N("HTree.leaf"), leaf),
            new ConstructorDecl(w.N("HTree.branch"), branch),
        ]), w.N("HTree.rec"));

        // Verify rule 0 and rule 1 match themselves and binder-info-varied copies, and reject corruptions.
        Assert.Equal(2, rec.RuleRightHandSides.Length);
        Assert.True(w.Tc.RuleMatches(rec, 0, rec.RuleRightHandSides[0]));
        Assert.True(w.Tc.RuleMatches(rec, 1, rec.RuleRightHandSides[1]));

        // Flip outer parameter BinderInfo on rule 0 and rule 1.
        ExprId r0 = rec.RuleRightHandSides[0];
        ExprId r1 = rec.RuleRightHandSides[1];
        ExprId r0Flipped = a.Lam(a.BinderName(r0), a.BindingDomain(r0), a.BindingBody(r0), BinderInfo.Implicit);
        ExprId r1Flipped = a.Lam(a.BinderName(r1), a.BindingDomain(r1), a.BindingBody(r1), BinderInfo.Implicit);
        Assert.True(w.Tc.RuleMatches(rec, 0, r0Flipped));
        Assert.True(w.Tc.RuleMatches(rec, 1, r1Flipped));

        // Corrupt a shared prefix domain on rule 1 after rule 0 warmed the prefix cache.
        ExprId r1BadDomain = a.Lam(a.BinderName(r1), nat, a.BindingBody(r1), a.Binder(r1));
        Assert.False(w.Tc.RuleMatches(rec, 1, r1BadDomain));

        // Corrupt rule 1's body while keeping the exact shared prefix domains from rule 0.
        ExprId r1WithR0Body = a.Lam(a.BinderName(r1), a.BindingDomain(r1),
            a.Lam(a.BinderName(a.BindingBody(r1)), a.BindingDomain(a.BindingBody(r1)),
                a.Lam(a.BinderName(a.BindingBody(a.BindingBody(r1))), a.BindingDomain(a.BindingBody(a.BindingBody(r1))),
                    a.Lam(a.BinderName(a.BindingBody(a.BindingBody(a.BindingBody(r1)))),
                        a.BindingDomain(a.BindingBody(a.BindingBody(a.BindingBody(r1)))),
                        w.Lam("n", nat, w.Lam("f", w.Pi("k", nat, w.Apps(htree, w.V(5), w.V(1))), zero))))));
        Assert.False(w.Tc.RuleMatches(rec, 1, r1WithR0Body));

        // Verify iota reduction actually computes on a branch node using the generated recursor.
        ExprId recConst = w.C("HTree.rec", w.Levels.Literal(1));
        ExprId motive = w.Lam("i", nat, w.Lam("t", w.Apps(htree, nat, w.V(0)), nat));
        ExprId minorLeaf = w.Lam("x", nat, w.V(0));
        ExprId minorBranch = w.Lam("n", nat,
            w.Lam("f", w.Pi("k", nat, w.Apps(htree, nat, w.V(1))),
            w.Lam("ih", w.Pi("k", nat, nat), w.Apps(w.V(0), zero))));
        ExprId leafTerm = w.Apps(w.C("HTree.leaf"), nat, w.Apps(succ, zero));
        ExprId branchTerm = w.Apps(w.C("HTree.branch"), nat, zero, w.Lam("k", nat, leafTerm));
        ExprId call = w.Apps(recConst, nat, motive, minorLeaf, minorBranch, w.Apps(succ, zero), branchTerm);
        Assert.True(w.Tc.IsDefEq(call, w.Apps(succ, zero)));
    }

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void Empty_inductive_keeps_motive_explicit_and_has_no_rules(bool useValueChecker)
    {
        var w = new World(useValueChecker);
        ExprArena a = w.Arena;
        RecursorMeta rec = w.Tc.AddInductive(
            new InductiveDecl(w.N("Empty"), [], w.Type0, 0, 0, []),
            w.N("Empty.rec"));

        Assert.Empty(rec.RuleRightHandSides);
        ExprId recType = w.RecursorType("Empty.rec");
        Assert.Equal(ExprKind.ForallE, a.Kind(recType));
        Assert.Equal(BinderInfo.Default, a.Binder(recType));
    }

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void Hidden_indices_behind_reducible_definition_admit_and_build_valid_recursor(bool useValueChecker)
    {
        var w = new World(useValueChecker);
        w.AddNat();
        ExprId nat = w.C("Nat");
        ExprId zero = w.C("Nat.zero");

        // def Pred (α : Type) : Type := Nat → Prop
        ExprId predType = w.Pi("α", w.Type0, w.Type0);
        ExprId predVal = w.Lam("α", w.Type0, w.Pi("n", nat, w.Prop));
        w.Tc.AddDeclaration(ConstantKind.Definition, w.N("Pred"), [], predType, predVal);

        // inductive Hidden (α : Type) : Pred α | mk : Hidden α Nat.zero
        ExprId famType = w.Pi("α", w.Type0, w.Apps(w.C("Pred"), w.V(0)));
        ExprId mkType = w.Pi("α", w.Type0, w.Apps(w.C("Hidden"), w.V(0), zero));
        RecursorMeta rec = w.Tc.AddInductive(
            new InductiveDecl(w.N("Hidden"), [], famType, 1, 1, [new ConstructorDecl(w.N("Hidden.mk"), mkType)]),
            w.N("Hidden.rec"));

        Assert.True(rec.IsK);
        Assert.Single(rec.RuleRightHandSides);
        Assert.True(w.Tc.RuleMatches(rec, 0, rec.RuleRightHandSides[0]));
    }

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void Nontrivial_parameter_conversion_still_enforces_universe_bound_on_fields(bool useValueChecker)
    {
        var w = new World(useValueChecker);
        ExprId type1 = w.Arena.Sort(w.Levels.Literal(2));

        // def AliasType : Type 1 := Type
        w.Tc.AddDeclaration(ConstantKind.Definition, w.N("AliasType"), [], type1, w.Type0);

        // inductive Bad (α : Type) : Type | mk (α : AliasType) (β : Type) : Bad α
        // β : Type lives in Type 1, which exceeds Bad's universe Type 0.
        ExprId famType = w.Pi("α", w.Type0, w.Type0);
        ExprId mkType = w.Pi("α", w.C("AliasType"), w.Pi("β", w.Type0, w.Apps(w.C("Bad"), w.V(1))));
        InductiveException ex = Assert.Throws<InductiveException>(() =>
            w.Tc.AddInductive(
                new InductiveDecl(w.N("Bad"), [], famType, 1, 0, [new ConstructorDecl(w.N("Bad.mk"), mkType)]),
                w.N("Bad.rec")));
        Assert.Equal(InductiveErrorCode.UniverseTooLarge, ex.Code);
    }

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void Subsingleton_elimination_distinguishes_pinned_index_from_computed_index(bool useValueChecker)
    {
        var w = new World(useValueChecker);
        w.AddNat();
        ExprId nat = w.C("Nat");
        ExprId succ = w.C("Nat.succ");

        // inductive Pinned : Nat → Prop | mk (n : Nat) : Pinned n
        RecursorMeta pinned = w.Tc.AddInductive(
            new InductiveDecl(w.N("Pinned"), [], w.Pi("i", nat, w.Prop), 0, 1,
                [new ConstructorDecl(w.N("Pinned.mk"), w.Pi("n", nat, w.Apps(w.C("Pinned"), w.V(0))))]),
            w.N("Pinned.rec"));
        Assert.Single(w.Env.Find(pinned.Name)!.LevelParams);

        // inductive Computed : Nat → Prop | mk (n : Nat) : Computed (Nat.succ n)
        RecursorMeta computed = w.Tc.AddInductive(
            new InductiveDecl(w.N("Computed"), [], w.Pi("i", nat, w.Prop), 0, 1,
                [new ConstructorDecl(w.N("Computed.mk"), w.Pi("n", nat, w.Apps(w.C("Computed"), w.Apps(succ, w.V(0)))))]),
            w.N("Computed.rec"));
        Assert.Empty(w.Env.Find(computed.Name)!.LevelParams);
    }

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void Nested_occurrence_in_parameter_routes_to_auxiliary_while_occurrence_in_index_is_rejected(bool useValueChecker)
    {
        var w = new World(useValueChecker);
        w.AddNat();
        ExprId nat = w.C("Nat");

        // inductive Box (α : Type) : Type | mk (x : α) : Box α
        w.Tc.AddInductive(
            new InductiveDecl(w.N("Box"), [], w.Pi("α", w.Type0, w.Type0), 1, 0,
                [new ConstructorDecl(w.N("Box.mk"), w.Pi("α", w.Type0, w.Pi("x", w.V(0), w.Apps(w.C("Box"), w.V(1)))))]),
            w.N("Box.rec"));

        // Nested in Box's parameter: inductive Tree : Type | node (b : Box Tree) : Tree
        RecursorMeta[] treeRecs = w.Tc.AddInductiveFamily(
            [new InductiveDecl(w.N("Tree"), [], w.Type0, 0, 0,
                [new ConstructorDecl(w.N("Tree.node"), w.Pi("b", w.Apps(w.C("Box"), w.C("Tree")), w.C("Tree")))])],
            [w.N("Tree.rec")],
            k => w.N($"Tree.rec_{k}"));
        Assert.Equal(2, treeRecs.Length);

        // inductive IdxBox (α : Type) : Type → Prop | mk (a : α) (β : Type) : IdxBox α β
        ExprId idxFam = w.Pi("α", w.Type0, w.Pi("β", w.Type0, w.Prop));
        ExprId idxMk = w.Pi("α", w.Type0, w.Pi("a", w.V(0), w.Pi("β", w.Type0,
            w.Apps(w.C("IdxBox"), w.V(2), w.V(0)))));
        w.Tc.AddInductive(
            new InductiveDecl(w.N("IdxBox"), [], idxFam, 1, 1, [new ConstructorDecl(w.N("IdxBox.mk"), idxMk)]),
            w.N("IdxBox.rec"));

        // BadIdx occurs in IdxBox's INDEX (not parameter): must be rejected as NotStrictlyPositive,
        // NOT treated as a nested occurrence.
        InductiveException ex = Assert.Throws<InductiveException>(() =>
            w.Tc.AddInductiveFamily(
                [new InductiveDecl(w.N("BadIdx"), [], w.Type0, 0, 0,
                    [new ConstructorDecl(w.N("BadIdx.mk"),
                        w.Pi("x", w.Apps(w.C("IdxBox"), nat, w.C("BadIdx")), w.C("BadIdx")))])],
                [w.N("BadIdx.rec")],
                k => w.N($"BadIdx.rec_{k}")));
        Assert.Equal(InductiveErrorCode.NotStrictlyPositive, ex.Code);
    }

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void Direct_IsDefEq_accepts_binder_info_differences_and_rejects_body_differences(bool useValueChecker)
    {
        var w = new World(useValueChecker);
        w.AddNat();
        ExprId nat = w.C("Nat");
        ExprId zero = w.C("Nat.zero");
        ExprId succ = w.C("Nat.succ");

        ExprId piDefault = w.Pi("x", nat, w.Pi("y", nat, nat, BinderInfo.Default), BinderInfo.Default);
        ExprId piImplicit = w.Pi("x", nat, w.Pi("y", nat, nat, BinderInfo.InstImplicit), BinderInfo.Implicit);
        Assert.True(w.Tc.IsDefEq(piDefault, piImplicit));

        ExprId lamZero = w.Lam("x", nat, zero, BinderInfo.Default);
        ExprId lamSucc = w.Lam("x", nat, w.Apps(succ, zero), BinderInfo.Implicit);
        Assert.False(w.Tc.IsDefEq(lamZero, lamSucc));
    }

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void Duplicate_constructor_or_recursor_names_are_rejected_for_single_inductive(bool useValueChecker)
    {
        var w = new World(useValueChecker);
        InductiveException ex = Assert.Throws<InductiveException>(() =>
            w.Tc.AddInductive(
                new InductiveDecl(w.N("Dup"), [], w.Type0, 0, 0,
                [
                    new ConstructorDecl(w.N("Dup.mk"), w.C("Dup")),
                    new ConstructorDecl(w.N("Dup.mk"), w.C("Dup")),
                ]),
                w.N("Dup.rec")));
        Assert.Equal(InductiveErrorCode.BadTelescope, ex.Code);
    }

#if DIESIS_V5
    [Fact]
    public void LiftAt_shifts_only_indices_at_or_above_cutoff_and_preserves_identity_below()
    {
        var names = new NameTable();
        var levels = new LevelArena();
        var a = new ExprArena(levels);
        ExprId c = a.Const(names.FromParts("F"), ReadOnlySpan<LevelId>.Empty);

        // Term: F #0 #1 (loose = 2)
        ExprId t = a.App(a.App(c, a.BVar(0)), a.BVar(1));
        // cutoff = 2 >= loose => exact identity returned
        Assert.Equal(t, Subst.LiftAt(a, t, cutoff: 2, amount: 3));
        // cutoff = 1, amount = 3 => F #0 #4
        ExprId lifted = Subst.LiftAt(a, t, cutoff: 1, amount: 3);
        ExprId expected = a.App(a.App(c, a.BVar(0)), a.BVar(4));
        Assert.Equal(expected, lifted);

        // Under one binder: ∀ (_ : #0), F #0 #1 #2 with cutoff = 1, amount = 2
        // Outside binder: #0 < 1 stays #0. Inside binder (depth=1): #0,#1 < 2 stay, #2 >= 2 -> #4.
        ExprId nested = a.Forall(names.FromParts("x"), a.BVar(0),
            a.App(a.App(a.App(c, a.BVar(0)), a.BVar(1)), a.BVar(2)));
        ExprId liftedNested = Subst.LiftAt(a, nested, cutoff: 1, amount: 2);
        ExprId expectedNested = a.Forall(names.FromParts("x"), a.BVar(0),
            a.App(a.App(a.App(c, a.BVar(0)), a.BVar(1)), a.BVar(4)));
        Assert.Equal(expectedNested, liftedNested);
    }
#endif
}
