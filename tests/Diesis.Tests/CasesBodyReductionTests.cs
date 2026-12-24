// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// A definition whose body applies a cases-shaped definition to alternatives of its own,
/// such as a function defined by <c>match</c>. Full reduction selects the alternative
/// from the body. These cases fix the selected alternative, its fields, the frame the
/// body's arguments see, the order of extra and trailing arguments, and the stuck
/// result when the major premise is not a constructor.
/// </summary>
public sealed class CasesBodyReductionTests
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
            Tc = new TypeChecker(Env, Arena) { MotiveUniverse = Names.FromParts("u"), UseValueChecker = true };

            // Tree : Type with leaf, tip (p : Prop) and node (l : Tree) (q : Prop).
            ExprId tree = C("Tree");
            Tc.AddInductive(new InductiveDecl(N("Tree"), [], Type0, 0, 0,
            [
                new ConstructorDecl(N("leaf"), tree),
                new ConstructorDecl(N("tip"), Arrow(Prop, tree)),
                new ConstructorDecl(N("node"), Arrow(tree, Arrow(Prop, tree))),
            ]), N("Tree.rec"));
            foreach (string name in new[] { "P", "Q", "R", "X", "Y" })
            {
                Tc.AddDeclaration(ConstantKind.Axiom, N(name), [], Prop, null);
                Tc.AddDeclaration(ConstantKind.Axiom, N(name.ToLowerInvariant()), [], C(name), null);
            }
            Tc.AddDeclaration(ConstantKind.Axiom, N("t0"), [], Tree, null);
        }

        public ExprId Prop => Arena.Sort(LevelArena.Zero);
        public ExprId Type0 => Arena.Sort(Levels.Literal(1));
        public ExprId Tree => C("Tree");
        public NameId N(string s) => Names.FromParts(s);
        public ExprId C(string s) => Arena.Const(N(s), ReadOnlySpan<LevelId>.Empty);
        public ExprId Arrow(ExprId a, ExprId b) => Arena.Forall(N("_"), a, b);
        public ExprId Lam(ExprId domain, ExprId body) => Arena.Lam(N("x"), domain, body);
        public ExprId Apps(ExprId fn, params ExprId[] args)
        {
            foreach (ExprId arg in args) fn = Arena.App(fn, arg);
            return fn;
        }

        public ExprId Rec(ExprId result, ExprId leaf, ExprId tip, ExprId node, ExprId major)
            => Apps(Arena.Const(N("Tree.rec"), [Levels.Literal(1)]), Lam(Tree, result), leaf, tip, node, major);

        public ExprId Leaf => C("leaf");
        public ExprId Tip(ExprId p) => Apps(C("tip"), p);
        public ExprId Node(ExprId l, ExprId q) => Apps(C("node"), l, q);

        // cases (t : Tree) (A : R) (B : Prop → R) (C : Tree → Prop → R) : R
        // := Tree.rec (fun _ => R) A (fun p => B p) (fun l q ih => C l q) t
        public void AddCases(string name, ExprId result)
        {
            ExprArena a = Arena;
            ExprId type = Arrow(Tree, Arrow(result, Arrow(Arrow(Prop, result),
                Arrow(Arrow(Tree, Arrow(Prop, result)), result))));
            ExprId tip = Lam(Prop, Apps(a.BVar(2), a.BVar(0)));
            ExprId node = Lam(Tree, Lam(Prop, Lam(result, Apps(a.BVar(3), a.BVar(2), a.BVar(1)))));
            ExprId body = Rec(result, a.BVar(2), tip, node, a.BVar(3));
            ExprId value = Lam(Tree, Lam(result, Lam(Arrow(Prop, result), Lam(Arrow(Tree, Arrow(Prop, result)), body))));
            Tc.AddDeclaration(ConstantKind.Definition, N(name), [], type, value);
        }

        public void Define(string name, ExprId type, ExprId value)
            => Tc.AddDeclaration(ConstantKind.Definition, N(name), [], type, value);

        public void Accept(string name, ExprId goal, string proof)
            => Tc.AddDeclaration(ConstantKind.Theorem, N("thm_" + name), [], goal, C(proof));

        public void Reject(string name, ExprId goal, string proof)
            => Assert.Throws<TypeCheckException>(() => Accept(name, goal, proof));
    }

    // sel (t : Tree) (h : Prop) : Prop
    //   := cases t X (fun p => p) (fun l q => cases l h (fun _ => Y) (fun _ r => r))
    // Its alternatives are not forwarded binders, so it is not cases-shaped itself.
    private static void AddSel(Fixture f)
    {
        ExprArena a = f.Arena;
        f.AddCases("cases", f.Prop);
        ExprId inner = f.Apps(f.C("cases"), a.BVar(1), a.BVar(2),
            f.Lam(f.Prop, f.C("Y")), f.Lam(f.Tree, f.Lam(f.Prop, a.BVar(0))));
        ExprId body = f.Apps(f.C("cases"), a.BVar(1), f.C("X"), f.Lam(f.Prop, a.BVar(0)),
            f.Lam(f.Tree, f.Lam(f.Prop, inner)));
        f.Define("sel", f.Arrow(f.Tree, f.Arrow(f.Prop, f.Prop)), f.Lam(f.Tree, f.Lam(f.Prop, body)));
    }

    [Fact]
    public void A_body_matching_on_a_constructor_selects_its_alternative_and_fields()
    {
        var f = new Fixture();
        AddSel(f);
        ExprId Sel(ExprId major) => f.Apps(f.C("sel"), major, f.C("R"));

        f.Reject("leaf_wrong", Sel(f.Leaf), "r");
        f.Accept("leaf", Sel(f.Leaf), "x");
        f.Reject("tip_wrong", Sel(f.Tip(f.C("Q"))), "x");
        f.Accept("tip", Sel(f.Tip(f.C("Q"))), "q");
        // The node alternative matches its subtree field against the body's own binder h.
        f.Reject("node_leaf_wrong", Sel(f.Node(f.Leaf, f.C("Q"))), "q");
        f.Accept("node_leaf", Sel(f.Node(f.Leaf, f.C("Q"))), "r");
        f.Reject("node_tip_wrong", Sel(f.Node(f.Tip(f.C("P")), f.C("Q"))), "p");
        f.Accept("node_tip", Sel(f.Node(f.Tip(f.C("P")), f.C("Q"))), "y");
        f.Reject("node_node_wrong", Sel(f.Node(f.Node(f.Leaf, f.C("P")), f.C("Q"))), "q");
        f.Accept("node_node", Sel(f.Node(f.Node(f.Leaf, f.C("P")), f.C("Q"))), "p");
    }

    [Fact]
    public void The_body_reads_each_argument_from_its_own_binder()
    {
        var f = new Fixture();
        ExprArena a = f.Arena;
        f.AddCases("cases", f.Prop);
        // snd (s t : Tree) : Prop := cases t X (fun p => p) (fun l q => q)
        ExprId body = f.Apps(f.C("cases"), a.BVar(0), f.C("X"), f.Lam(f.Prop, a.BVar(0)),
            f.Lam(f.Tree, f.Lam(f.Prop, a.BVar(0))));
        f.Define("snd", f.Arrow(f.Tree, f.Arrow(f.Tree, f.Prop)), f.Lam(f.Tree, f.Lam(f.Tree, body)));

        f.Reject("first_wrong", f.Apps(f.C("snd"), f.Tip(f.C("P")), f.Leaf), "p");
        f.Accept("first", f.Apps(f.C("snd"), f.Tip(f.C("P")), f.Leaf), "x");
        f.Reject("second_wrong", f.Apps(f.C("snd"), f.Leaf, f.Tip(f.C("Q"))), "x");
        f.Accept("second", f.Apps(f.C("snd"), f.Leaf, f.Tip(f.C("Q"))), "q");
        f.Reject("node_wrong", f.Apps(f.C("snd"), f.Tip(f.C("P")), f.Node(f.Leaf, f.C("R"))), "p");
        f.Accept("node", f.Apps(f.C("snd"), f.Tip(f.C("P")), f.Node(f.Leaf, f.C("R"))), "r");
    }

    [Fact]
    public void Extra_arguments_of_the_call_precede_trailing_arguments_of_the_definition()
    {
        var f = new Fixture();
        ExprArena a = f.Arena;
        ExprId pp = f.Arrow(f.Prop, f.Prop);
        ExprId ppp = f.Arrow(f.Prop, pp);
        f.AddCases("cases2", ppp);
        // two (t : Tree) (h : Prop) : Prop → Prop
        //   := cases2 t (fun x y => y) (fun p x y => p) (fun l q x y => x) h
        // The call passes h as its own extra argument. A use supplies one more.
        ExprId body = f.Apps(f.C("cases2"), a.BVar(1),
            f.Lam(f.Prop, f.Lam(f.Prop, a.BVar(0))),
            f.Lam(f.Prop, f.Lam(f.Prop, f.Lam(f.Prop, a.BVar(2)))),
            f.Lam(f.Tree, f.Lam(f.Prop, f.Lam(f.Prop, f.Lam(f.Prop, a.BVar(1))))),
            a.BVar(0));
        f.Define("two", f.Arrow(f.Tree, f.Arrow(f.Prop, pp)), f.Lam(f.Tree, f.Lam(f.Prop, body)));
        ExprId Two(ExprId major) => f.Apps(f.C("two"), major, f.C("X"), f.C("Y"));

        f.Reject("leaf_wrong", Two(f.Leaf), "x");
        f.Accept("leaf", Two(f.Leaf), "y");
        f.Reject("tip_wrong", Two(f.Tip(f.C("Q"))), "y");
        f.Accept("tip", Two(f.Tip(f.C("Q"))), "q");
        f.Reject("node_wrong", Two(f.Node(f.Leaf, f.C("Q"))), "y");
        f.Accept("node", Two(f.Node(f.Leaf, f.C("Q"))), "x");
    }

    [Fact]
    public void A_major_premise_that_is_not_a_constructor_leaves_the_unfolded_call()
    {
        var f = new Fixture();
        ExprArena a = f.Arena;
        AddSel(f);
        ExprId stuck = f.Apps(f.C("sel"), f.C("t0"), f.C("R"));
        // The weak head is the cases application with the body's own alternatives.
        ExprId unfolded = f.Apps(f.C("cases"), f.C("t0"), f.C("X"), f.Lam(f.Prop, a.BVar(0)),
            f.Lam(f.Tree, f.Lam(f.Prop, f.Apps(f.C("cases"), a.BVar(1), f.C("R"),
                f.Lam(f.Prop, f.C("Y")), f.Lam(f.Tree, f.Lam(f.Prop, a.BVar(0)))))));
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("w"), [], unfolded, null);
        f.Accept("stuck", stuck, "w");
        f.Reject("stuck_leaf", stuck, "x");
        f.Reject("stuck_r", stuck, "r");

        // A different alternative in the stuck call is a different proposition.
        ExprId other = f.Apps(f.C("cases"), f.C("t0"), f.C("Y"), f.Lam(f.Prop, a.BVar(0)),
            f.Lam(f.Tree, f.Lam(f.Prop, f.Apps(f.C("cases"), a.BVar(1), f.C("R"),
                f.Lam(f.Prop, f.C("Y")), f.Lam(f.Tree, f.Lam(f.Prop, a.BVar(0)))))));
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("w2"), [], other, null);
        f.Reject("stuck_other", stuck, "w2");
    }

    [Fact]
    public void A_cases_definition_hidden_from_the_check_is_not_selected()
    {
        var f = new Fixture();
        AddSel(f);
        ExprId goal = f.Apps(f.C("sel"), f.Tip(f.C("P")), f.C("R"));
        var vc = new ValueChecker(f.Tc, f.Env, f.Arena, f.Levels);
        int visible = f.Env.Find(f.N("sel"))!.Order;
        Assert.ThrowsAny<Exception>(() =>
            vc.CheckDeclaration(ConstantKind.Theorem, f.N("early"), [], goal, f.C("p"),
                visible, visible, 0, null, 0, null, null, null, null, NameId.Anonymous, NameId.Anonymous));
        vc.CheckDeclaration(ConstantKind.Theorem, f.N("late"), [], goal, f.C("p"),
            f.Env.NextOrder, f.Env.NextOrder, 0, null, 0, null, null, null, null, NameId.Anonymous, NameId.Anonymous);
        Assert.Throws<TypeCheckException>(() =>
            vc.CheckDeclaration(ConstantKind.Theorem, f.N("late_wrong"), [], goal, f.C("x"),
                f.Env.NextOrder, f.Env.NextOrder, 0, null, 0, null, null, null, null, NameId.Anonymous, NameId.Anonymous));
    }
}
