// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using Diesis.Ref;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// Families that occur inside another inductive, as <c>Tree</c> does in
/// <c>node : List Tree → Tree</c>.
/// </summary>
/// <remarks>
/// The kernel treats each such occurrence as one more member of the family, checks the
/// enlarged family as it would a mutual one, and derives every recursor itself. Nothing here
/// is taken from an export.
/// </remarks>
public abstract class NestedInductiveTestsBase(ValueKernelClassGuard guard) : DualKernelTestBase(guard)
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
        public ExprId Type0 => Arena.Sort(Levels.Literal(1));
        public ExprId C(string s) => Arena.Const(N(s), ReadOnlySpan<LevelId>.Empty);
        public ExprId C(NameId n) => Arena.Const(n, ReadOnlySpan<LevelId>.Empty);
        public ExprId Arrow(ExprId from, ExprId to) => Arena.Forall(N("_"), from, to);
        public ExprId App(ExprId f, params ExprId[] args)
        {
            foreach (ExprId arg in args) f = Arena.App(f, arg);
            return f;
        }

        public NameId AuxiliaryRecursor(string family, int k) => Sub(family, "rec_" + k);

        public void AddNat()
        {
            ExprId nat = C("Nat");
            Tc.AddInductive(new InductiveDecl(N("Nat"), [], Type0, 0, 0,
            [
                new ConstructorDecl(Sub("Nat", "zero"), nat),
                new ConstructorDecl(Sub("Nat", "succ"), Arrow(nat, nat)),
            ]), Sub("Nat", "rec"));
        }

        /// <summary>inductive List (α : Type) : Type | nil : List α | cons : α → List α → List α</summary>
        public void AddList()
        {
            ExprArena a = Arena;
            ExprId listOf(uint alpha) => a.App(C("List"), a.BVar(alpha));
            Tc.AddInductive(new InductiveDecl(N("List"), [], Arrow(Type0, Type0), 1, 0,
            [
                new ConstructorDecl(Sub("List", "nil"), a.Forall(N("α"), Type0, listOf(0))),
                new ConstructorDecl(Sub("List", "cons"),
                    a.Forall(N("α"), Type0,
                        a.Forall(N("head"), a.BVar(0),
                            a.Forall(N("tail"), listOf(1), listOf(2))))),
            ]), Sub("List", "rec"));
        }

        /// <summary>inductive Tree : Type | node : List Tree → Tree</summary>
        public RecursorMeta[] AddTree()
            => Tc.AddInductiveFamily(
                [
                    new InductiveDecl(N("Tree"), [], Type0, 0, 0,
                    [
                        new ConstructorDecl(Sub("Tree", "node"), Arrow(App(C("List"), C("Tree")), C("Tree"))),
                    ]),
                ],
                [Sub("Tree", "rec")],
                k => AuxiliaryRecursor("Tree", k));
    }

    [Fact]
    public void A_nested_occurrence_becomes_a_member_of_the_family_with_its_own_recursor()
    {
        var f = NewFixture();
        f.AddList();
        RecursorMeta[] recursors = f.AddTree();

        Assert.Equal(2, recursors.Length);
        Assert.Equal(f.Sub("Tree", "rec"), recursors[0].Name);
        Assert.Equal(f.N("Tree"), recursors[0].InductiveName);

        // The second recursor eliminates `List Tree`, so its major premise is a List.
        Assert.Equal(f.Sub("Tree", "rec_1"), recursors[1].Name);
        Assert.Equal(f.N("List"), recursors[1].InductiveName);

        // Both take a motive for each member and a minor premise for node, nil and cons.
        foreach (RecursorMeta recursor in recursors)
        {
            Assert.Equal(2u, recursor.NumMotives);
            Assert.Equal(3u, recursor.NumMinors);
        }

        Assert.Equal(1u, f.Tc.FindInductive(f.N("Tree"))!.NumNested);
        Assert.Equal([f.N("Tree")], f.Tc.FindInductive(f.N("Tree"))!.All);

        // Nothing auxiliary is left behind under a name of its own: the environment gained
        // the type, its constructor and the two recursors.
        Assert.True(f.Env.Contains(f.Sub("Tree", "rec_1")));
        Assert.Equal(ConstantKind.Recursor, f.Env.Get(f.Sub("Tree", "rec_1")).Kind);
    }

    [Fact]
    public void Recursion_through_a_nested_occurrence_computes()
    {
        // depth-like count over `node [node []]`:
        //   node xs ih        => succ ih
        //   nil               => zero
        //   cons t ts iht ihs => succ ihs
        // so the answer is succ (succ zero).
        var f = NewFixture();
        f.AddNat();
        f.AddList();
        f.AddTree();
        ExprArena a = f.Arena;

        ExprId nat = f.C("Nat");
        ExprId tree = f.C("Tree");
        ExprId listTree = f.App(f.C("List"), tree);
        ExprId succ = f.C(f.Sub("Nat", "succ"));
        ExprId zero = f.C(f.Sub("Nat", "zero"));
        LevelId one = f.Levels.Literal(1);

        ExprId motiveTree = a.Lam(f.N("t"), tree, nat);
        ExprId motiveList = a.Lam(f.N("ts"), listTree, nat);
        ExprId onNode = a.Lam(f.N("xs"), listTree, a.Lam(f.N("ih"), nat, a.App(succ, a.BVar(0))));
        ExprId onCons = a.Lam(f.N("t"), tree,
            a.Lam(f.N("ts"), listTree,
                a.Lam(f.N("iht"), nat,
                    a.Lam(f.N("ihs"), nat, a.App(succ, a.BVar(0))))));

        ExprId nil = f.App(f.C(f.Sub("List", "nil")), tree);
        ExprId leaf = f.App(f.C(f.Sub("Tree", "node")), nil);
        ExprId value = f.App(f.C(f.Sub("Tree", "node")),
            f.App(f.C(f.Sub("List", "cons")), tree, leaf, nil));

        ExprId rec = a.Const(f.Sub("Tree", "rec"), [one]);
        ExprId applied = f.App(rec, motiveTree, motiveList, onNode, zero, onCons, value);

        Assert.Equal(nat, f.Tc.Whnf(f.Tc.Infer(applied)));
        Assert.True(f.Tc.IsDefEq(applied, a.App(succ, a.App(succ, zero))));
        Assert.False(f.Tc.IsDefEq(applied, a.App(succ, zero)));
    }

    /// <summary>
    /// Iota on each of the two recursors calls the other where a field crosses between the
    /// members, and the reference checker, which builds the reduct separately, agrees.
    /// </summary>
    [Fact]
    public void Nested_iota_crosses_between_the_recursors_in_both_checkers()
    {
        var f = NewFixture();
        f.AddList();
        f.AddTree();
        ExprArena a = f.Arena;
        foreach (string name in new[] { "MTree", "MList", "onNode", "onNil", "onCons" })
            f.Tc.AddDeclaration(ConstantKind.Axiom, f.N(name), [], f.Type0, null);

        ExprId tree = f.C("Tree");
        ExprId nil = f.App(f.C(f.Sub("List", "nil")), tree);
        ExprId leaf = f.App(f.C(f.Sub("Tree", "node")), nil);
        ExprId list = f.App(f.C(f.Sub("List", "cons")), tree, leaf, nil);
        ExprId value = f.App(f.C(f.Sub("Tree", "node")), list);

        LevelId one = f.Levels.Literal(1);
        ExprId treeRec = a.Const(f.Sub("Tree", "rec"), [one]);
        ExprId listRec = a.Const(f.AuxiliaryRecursor("Tree", 1), [one]);
        ExprId[] prefix = [f.C("MTree"), f.C("MList"), f.C("onNode"), f.C("onNil"), f.C("onCons")];

        ExprId onTree = f.App(treeRec, [.. prefix, value]);
        ExprId onList = f.App(listRec, [.. prefix, list]);
        ExprId expectedOnTree = f.App(f.C("onNode"), list, f.App(listRec, [.. prefix, list]));
        ExprId expectedOnList = f.App(f.C("onCons"), leaf, nil,
            f.App(treeRec, [.. prefix, leaf]), f.App(listRec, [.. prefix, nil]));

        Assert.Equal(expectedOnTree, f.Tc.Whnf(onTree));
        Assert.Equal(expectedOnList, f.Tc.Whnf(onList));

        var reference = new RefChecker(f.Env, f.Arena, f.Tc);
        reference.ResetFuel();
        Assert.Equal(expectedOnTree, reference.Whnf(onTree));
        reference.ResetFuel();
        Assert.Equal(expectedOnList, reference.Whnf(onList));
    }

    [Fact]
    public void Nesting_inside_a_container_that_is_not_positive_is_rejected()
    {
        // inductive Fn (α : Type) : Type | mk : (α → Nat) → Fn α
        // inductive Bad : Type | mk : Fn Bad → Bad
        //
        // `Fn Bad` holds a function out of `Bad`. The occurrence looks harmless where it is
        // written and is only seen to be negative in the container's own constructor.
        var f = NewFixture();
        f.AddNat();
        ExprArena a = f.Arena;

        f.Tc.AddInductive(new InductiveDecl(f.N("Fn"), [], f.Arrow(f.Type0, f.Type0), 1, 0,
        [
            new ConstructorDecl(f.Sub("Fn", "mk"),
                a.Forall(f.N("α"), f.Type0,
                    a.Forall(f.N("run"), f.Arrow(a.BVar(0), f.C("Nat")), a.App(f.C("Fn"), a.BVar(1))))),
        ]), f.Sub("Fn", "rec"));

        var bad = new InductiveDecl(f.N("Bad"), [], f.Type0, 0, 0,
        [
            new ConstructorDecl(f.Sub("Bad", "mk"), f.Arrow(f.App(f.C("Fn"), f.C("Bad")), f.C("Bad"))),
        ]);

        var ex = Assert.Throws<InductiveException>(() =>
            f.Tc.AddInductiveFamily([bad], [f.Sub("Bad", "rec")], k => f.AuxiliaryRecursor("Bad", k)));
        Assert.Equal(InductiveErrorCode.NotStrictlyPositive, ex.Code);
    }

    [Fact]
    public void Nested_index_cannot_range_over_a_member_of_the_block()
    {
        var f = NewFixture();
        ExprArena a = f.Arena;
        // Fam (A : Type) : A → Type
        f.Tc.AddInductive(new InductiveDecl(f.N("Fam"), [], f.Arrow(f.Type0, f.Arrow(a.BVar(0), f.Type0)), 1, 1,
        [
            new ConstructorDecl(f.Sub("Fam", "mk"), f.Arrow(f.Type0,
                f.Arrow(a.BVar(0), f.App(f.C("Fam"), a.BVar(1), a.BVar(0))))),
        ]), f.Sub("Fam", "rec"));

        ExprId t = f.C("T");
        var bad = new InductiveDecl(f.N("T"), [], f.Type0, 0, 0,
        [
            new ConstructorDecl(f.Sub("T", "leaf"), t),
            new ConstructorDecl(f.Sub("T", "node"), f.Arrow(t, f.Arrow(f.App(f.C("Fam"), t, a.BVar(0)), t))),
        ]);
        var ex = Assert.Throws<InductiveException>(() =>
            f.Tc.AddInductiveFamily([bad], [f.Sub("T", "rec")], k => f.AuxiliaryRecursor("T", k)));
        Assert.Equal(InductiveErrorCode.BadTelescope, ex.Code);
    }

    [Fact]
    public void A_nested_family_is_rejected_when_its_extra_recursors_cannot_be_named()
    {
        var f = NewFixture();
        f.AddList();

        var tree = new InductiveDecl(f.N("Tree"), [], f.Type0, 0, 0,
        [
            new ConstructorDecl(f.Sub("Tree", "node"), f.Arrow(f.App(f.C("List"), f.C("Tree")), f.C("Tree"))),
        ]);

        Assert.Throws<InductiveException>(() => f.Tc.AddInductive(tree, f.Sub("Tree", "rec")));
    }

    [Fact]
    public void An_auxiliary_recursor_cannot_take_a_name_that_is_already_declared()
    {
        // The extra recursors are the kernel's to generate, like the main one. A constant
        // already sitting under `Tree.rec_1` is not replaced and is not accepted in its place.
        var f = NewFixture();
        f.AddList();
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.Sub("Tree", "rec_1"), [], f.Type0, null);

        Assert.Throws<InductiveException>(() => f.AddTree());
    }

    [Fact]
    public void The_same_container_at_two_arguments_gives_two_members()
    {
        // inductive A : Type | mk : List A → List (List A) → A
        //
        // `List A` and `List (List A)` are different types with the same constructors, so
        // each gets its own motive, and the second brings nothing new in: its elements are
        // `List A`, which is already a member.
        var f = NewFixture();
        f.AddList();
        ExprId listA = f.App(f.C("List"), f.C("A"));
        ExprId listListA = f.App(f.C("List"), listA);

        RecursorMeta[] recursors = f.Tc.AddInductiveFamily(
            [
                new InductiveDecl(f.N("A"), [], f.Type0, 0, 0,
                [
                    new ConstructorDecl(f.Sub("A", "mk"), f.Arrow(listA, f.Arrow(listListA, f.C("A")))),
                ]),
            ],
            [f.Sub("A", "rec")],
            k => f.AuxiliaryRecursor("A", k));

        Assert.Equal(3, recursors.Length);
        Assert.Equal(3u, recursors[0].NumMotives);
        Assert.Equal(5u, recursors[0].NumMinors);   // mk, then nil and cons twice
        Assert.Equal(f.N("List"), recursors[1].InductiveName);
        Assert.Equal(f.N("List"), recursors[2].InductiveName);
    }

    /// <summary>
    /// A container's universe may be written differently from the family's and still be the
    /// same universe.
    /// </summary>
    /// <remarks>
    /// <c>Pair α β : Sort (max (u+1) (v+1))</c> nested in <c>Box.{max u v}</c>, which lives in
    /// <c>Sort ((max u v)+1)</c>. The two levels are equal under every assignment and are not
    /// the same expression. Lean's <c>Lean.PersistentHashMap.Node</c>, nested in
    /// <c>Array</c>, has this shape, and a comparison by form rejected it.
    /// </remarks>
    [Fact]
    public void A_container_in_an_equal_universe_written_differently_is_accepted()
    {
        var f = NewFixture();
        ExprArena a = f.Arena;
        LevelArena lv = f.Levels;

        // inductive Box.{w} (α : Sort (w+1)) : Sort (w+1) | mk : α → Box α
        LevelId w = lv.Param(f.N("w"));
        ExprId sortW = a.Sort(lv.Succ(w));
        ExprId box(uint alpha) => a.App(a.Const(f.N("Box"), [w]), a.BVar(alpha));
        f.Tc.AddInductive(new InductiveDecl(f.N("Box"), [f.N("w")], a.Forall(f.N("α"), sortW, sortW), 1, 0,
        [
            new ConstructorDecl(f.Sub("Box", "mk"),
                a.Forall(f.N("α"), sortW, a.Forall(f.N("value"), a.BVar(0), box(1)))),
        ]), f.Sub("Box", "rec"));

        // inductive Pair.{u, v} (α : Sort (u+1)) (β : Sort (v+1)) : Sort (max (u+1) (v+1))
        //   | mk : Box.{max u v} (Pair α β) → Pair α β
        LevelId u = lv.Param(f.N("u1"));
        LevelId v = lv.Param(f.N("v1"));
        ExprId sortU = a.Sort(lv.Succ(u));
        ExprId sortV = a.Sort(lv.Succ(v));
        ExprId pairSort = a.Sort(lv.Max(lv.Succ(u), lv.Succ(v)));
        ExprId pairConst = a.Const(f.N("Pair"), [u, v]);
        ExprId pair(uint alpha, uint beta) => a.App(a.App(pairConst, a.BVar(alpha)), a.BVar(beta));
        ExprId boxOfPair = a.App(a.Const(f.N("Box"), [lv.Max(u, v)]), pair(1, 0));

        RecursorMeta[] recursors = f.Tc.AddInductiveFamily(
            [
                new InductiveDecl(f.N("Pair"), [f.N("u1"), f.N("v1")],
                    a.Forall(f.N("α"), sortU, a.Forall(f.N("β"), sortV, pairSort)), 2, 0,
                [
                    new ConstructorDecl(f.Sub("Pair", "mk"),
                        a.Forall(f.N("α"), sortU, a.Forall(f.N("β"), sortV,
                            a.Forall(f.N("inner"), boxOfPair, pair(2, 1))))),
                ]),
            ],
            [f.Sub("Pair", "rec")],
            k => f.AuxiliaryRecursor("Pair", k));

        Assert.Equal(2, recursors.Length);
        Assert.Equal(f.N("Box"), recursors[1].InductiveName);
    }

    /// <summary>A container in a genuinely different universe is still refused.</summary>
    [Fact]
    public void A_container_in_a_different_universe_is_rejected()
    {
        var f = NewFixture();
        ExprArena a = f.Arena;
        LevelArena lv = f.Levels;

        // inductive Phantom (α : Type 1) : Type | mk : Phantom α      (ignores its parameter)
        ExprId type1 = a.Sort(lv.Literal(2));
        f.Tc.AddInductive(new InductiveDecl(f.N("Phantom"), [], a.Forall(f.N("α"), type1, f.Type0), 1, 0,
        [
            new ConstructorDecl(f.Sub("Phantom", "mk"),
                a.Forall(f.N("α"), type1, a.App(f.C("Phantom"), a.BVar(0)))),
        ]), f.Sub("Phantom", "rec"));

        // inductive Big : Type 1 | mk : Phantom Big → Big
        var ex = Assert.Throws<InductiveException>(() => f.Tc.AddInductiveFamily(
            [
                new InductiveDecl(f.N("Big"), [], type1, 0, 0,
                [
                    new ConstructorDecl(f.Sub("Big", "mk"),
                        f.Arrow(a.App(f.C("Phantom"), f.C("Big")), f.C("Big"))),
                ]),
            ],
            [f.Sub("Big", "rec")],
            k => f.AuxiliaryRecursor("Big", k)));

        Assert.Equal(InductiveErrorCode.BadElimination, ex.Code);
    }
}

public sealed class NestedInductiveTests(ValueKernelClassGuard guard) : NestedInductiveTestsBase(guard)
{
    protected override bool UseValueChecker => true;
}

public sealed class NestedInductiveTests_TermKernel(ValueKernelClassGuard guard) : NestedInductiveTestsBase(guard)
{
    protected override bool UseValueChecker => false;
}
