// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// Definitions that only forward their arguments to a recursor, such as generated
/// <c>casesOn</c> definitions, matchers and <c>ite</c>, reduce to the selected
/// alternative. These cases fix which alternative and which fields it receives,
/// when induction hypotheses are needed, and when a redefinition takes effect.
/// </summary>
public sealed class CasesReductionTests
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

        // Tree.rec with the motive fun _ => result, applied to three minors and a major.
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

        public void Accept(string name, ExprId goal, string proof)
            => Tc.AddDeclaration(ConstantKind.Theorem, N("thm_" + name), [], goal, C(proof));

        public void Reject(string name, ExprId goal, string proof)
            => Assert.Throws<TypeCheckException>(() => Accept(name, goal, proof));
    }

#if DIESIS_V5
    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void Selecting_an_open_alternative_keeps_the_delta_slot_for_one_unfolding(bool wrapped)
    {
        var f = new Fixture();
        ExprArena a = f.Arena;
        f.AddCases("cases", f.Prop);
        if (wrapped)
        {
            // wrapper t p := cases t p (fun x => x) (fun _ x => x)
            f.Tc.AddDeclaration(ConstantKind.Definition, f.N("wrapper"), [],
                f.Arrow(f.Tree, f.Arrow(f.Prop, f.Prop)),
                f.Lam(f.Tree, f.Lam(f.Prop, f.Apps(f.C("cases"), a.BVar(1), a.BVar(0),
                    f.Lam(f.Prop, a.BVar(0)), f.Lam(f.Tree, f.Lam(f.Prop, a.BVar(0)))))));
        }

        // An open, unused alternative keeps comparison on the lazy delta path.
        ExprId major = f.Tip(f.C("P"));
        ExprId call = wrapped ? f.Apps(f.C("wrapper"), major, a.BVar(0))
            : f.Apps(f.C("cases"), major, a.BVar(0), f.Lam(f.Prop, a.BVar(0)),
                f.Lam(f.Tree, f.Lam(f.Prop, a.BVar(0))));
        var vc = new ValueChecker(f.Tc, f.Env, a, f.Levels);
        long fuel = TypeChecker.NoLimit;
        Assert.True(vc.DirectIsDefEq(call, f.C("P"), f.Env.NextOrder, 0, null, 0,
            null, null, null, null, NameId.Anonymous, NameId.Anonymous, ref fuel));
        ValueStore store = vc.StoreForTesting;
        uint Delta(string name)
        {
            uint head = store.MkConstMono(f.N(name));
            for (uint i = 0; i < store.ValueCount; i++)
                if (store.Nodes[i].Kind == ValKind.NeuApp && store.Nodes[i].A == head)
                    return store.Memos[i].DeltaOrDomain;
            throw new InvalidOperationException("Expected a saturated application of " + name);
        }
        Assert.Equal(0u, Delta("cases"));
        if (wrapped)
        {
            uint delta = Delta("wrapper");
            Assert.True(delta >= 2);
            Assert.Equal(ValKind.NeuApp, store.Nodes[delta - 2].Kind);
            Assert.Equal(store.MkConstMono(f.N("cases")), store.Nodes[delta - 2].A);
        }
        Assert.False(vc.DirectIsDefEq(call, f.C("Q"), f.Env.NextOrder, 0, null, 0,
            null, null, null, null, NameId.Anonymous, NameId.Anonymous, ref fuel));
    }
#endif

    [Fact]
    public void Cases_selects_the_constructor_alternative_and_its_fields()
    {
        var f = new Fixture();
        ExprArena a = f.Arena;
        f.AddCases("cases", f.Prop);
        ExprId Cases(ExprId major) => f.Apps(f.C("cases"), major, f.C("X"),
            f.Lam(f.Prop, a.BVar(0)), f.Lam(f.Tree, f.Lam(f.Prop, a.BVar(0))));

        f.Reject("leaf_wrong", Cases(f.Leaf), "p");
        f.Accept("leaf", Cases(f.Leaf), "x");
        f.Reject("tip_wrong", Cases(f.Tip(f.C("Q"))), "p");
        f.Accept("tip", Cases(f.Tip(f.C("P"))), "p");
        f.Reject("node_wrong", Cases(f.Node(f.Tip(f.C("P")), f.C("Q"))), "p");
        f.Accept("node", Cases(f.Node(f.Tip(f.C("P")), f.C("Q"))), "q");

        // The first field of node is the subtree. Reduce it in the alternative.
        ExprId nested = f.Apps(f.C("cases"), f.Node(f.Tip(f.C("R")), f.C("Q")), f.C("X"),
            f.Lam(f.Prop, a.BVar(0)),
            f.Lam(f.Tree, f.Lam(f.Prop, f.Apps(f.C("cases"), a.BVar(1), f.C("Y"),
                f.Lam(f.Prop, a.BVar(0)), f.Lam(f.Tree, f.Lam(f.Prop, a.BVar(0)))))));
        f.Reject("nested_wrong", nested, "q");
        f.Accept("nested", nested, "r");
    }

    [Fact]
    public void A_passed_through_minor_still_receives_the_induction_hypothesis()
    {
        var f = new Fixture();
        ExprArena a = f.Arena;
        // fold t A B C := Tree.rec (fun _ => Prop) A B C t, where C reads ih.
        ExprId nodeType = f.Arrow(f.Tree, f.Arrow(f.Prop, f.Arrow(f.Prop, f.Prop)));
        ExprId type = f.Arrow(f.Tree, f.Arrow(f.Prop, f.Arrow(f.Arrow(f.Prop, f.Prop), f.Arrow(nodeType, f.Prop))));
        ExprId value = f.Lam(f.Tree, f.Lam(f.Prop, f.Lam(f.Arrow(f.Prop, f.Prop), f.Lam(nodeType,
            f.Rec(f.Prop, a.BVar(2), a.BVar(1), a.BVar(0), a.BVar(3))))));
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("fold"), [], type, value);
        // A wrapper that reads the hypothesis cannot be shortened either.
        ExprId wrapped = f.Lam(f.Tree, f.Lam(f.Prop, f.Lam(f.Arrow(f.Prop, f.Prop), f.Lam(nodeType,
            f.Rec(f.Prop, a.BVar(2), a.BVar(1),
                f.Lam(f.Tree, f.Lam(f.Prop, f.Lam(f.Prop, f.Apps(a.BVar(3), a.BVar(2), a.BVar(1), a.BVar(0))))),
                a.BVar(3))))));
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("fold2"), [], type, wrapped);

        foreach (string fold in new[] { "fold", "fold2" })
        {
            ExprId goal = f.Apps(f.C(fold), f.Node(f.Node(f.Leaf, f.C("P")), f.C("Q")), f.C("X"),
                f.Lam(f.Prop, a.BVar(0)), f.Lam(f.Tree, f.Lam(f.Prop, f.Lam(f.Prop, a.BVar(0)))));
            f.Reject(fold + "_field", goal, "q");
            f.Reject(fold + "_inner", goal, "p");
            f.Accept(fold, goal, "x");
        }
    }

    [Fact]
    public void Matchers_forward_closed_arguments_and_discard_unused_binders()
    {
        var f = new Fixture();
        ExprArena a = f.Arena;
        f.AddCases("cases", f.Prop);
        // match t (h1 : Prop → Prop) (h2 : Prop → Prop) (h3 : Prop → Tree → Prop)
        //   := cases t (h1 R) (fun p => h2 p) (fun l q => h3 q l)
        // and ite-like: pick t (h : Prop) := cases t h (fun _ => h) (fun _ _ => Y)
        ExprId pp = f.Arrow(f.Prop, f.Prop);
        ExprId h3Type = f.Arrow(f.Prop, f.Arrow(f.Tree, f.Prop));
        ExprId matchType = f.Arrow(f.Tree, f.Arrow(pp, f.Arrow(pp, f.Arrow(h3Type, f.Prop))));
        ExprId matchValue = f.Lam(f.Tree, f.Lam(pp, f.Lam(pp, f.Lam(h3Type,
            f.Apps(f.C("cases"), a.BVar(3), f.Apps(a.BVar(2), f.C("R")),
                f.Lam(f.Prop, f.Apps(a.BVar(2), a.BVar(0))),
                f.Lam(f.Tree, f.Lam(f.Prop, f.Apps(a.BVar(2), a.BVar(0), a.BVar(1)))))))));
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("match"), [], matchType, matchValue);
        ExprId pickValue = f.Lam(f.Tree, f.Lam(f.Prop,
            f.Apps(f.C("cases"), a.BVar(1), a.BVar(0), f.Lam(f.Prop, a.BVar(1)),
                f.Lam(f.Tree, f.Lam(f.Prop, f.C("Y"))))));
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("pick"), [], f.Arrow(f.Tree, f.Arrow(f.Prop, f.Prop)), pickValue);

        ExprId id = f.Lam(f.Prop, a.BVar(0));
        ExprId Match(ExprId major, ExprId h3) => f.Apps(f.C("match"), major, id, id, h3);
        ExprId first = f.Lam(f.Prop, f.Lam(f.Tree, a.BVar(1)));
        ExprId second = f.Lam(f.Prop, f.Lam(f.Tree, f.Apps(f.C("pick"), a.BVar(0), f.C("X"))));

        f.Reject("closed_wrong", Match(f.Leaf, first), "x");
        f.Accept("closed", Match(f.Leaf, first), "r");
        f.Reject("forwarded_wrong", Match(f.Tip(f.C("Q")), first), "r");
        f.Accept("forwarded", Match(f.Tip(f.C("Q")), first), "q");
        f.Reject("order_wrong", Match(f.Node(f.Leaf, f.C("P")), second), "p");
        f.Accept("order", Match(f.Node(f.Tip(f.C("Q")), f.C("P")), second), "x");
        f.Accept("order_field", Match(f.Node(f.Leaf, f.C("P")), first), "p");
        f.Accept("pick_leaf", f.Apps(f.C("pick"), f.Leaf, f.C("P")), "p");
        f.Accept("pick_tip", f.Apps(f.C("pick"), f.Tip(f.C("Q")), f.C("P")), "p");
        f.Reject("pick_node_wrong", f.Apps(f.C("pick"), f.Node(f.Leaf, f.C("Q")), f.C("P")), "p");
        f.Accept("pick_node", f.Apps(f.C("pick"), f.Node(f.Leaf, f.C("Q")), f.C("P")), "y");
    }

    [Fact]
    public void Extra_arguments_follow_the_selected_alternative()
    {
        var f = new Fixture();
        ExprArena a = f.Arena;
        ExprId pp = f.Arrow(f.Prop, f.Prop);
        f.AddCases("cases1", pp);
        ExprId id = f.Lam(f.Prop, a.BVar(0));
        ExprId constant = f.Lam(f.Prop, f.C("X"));
        ExprId Goal(ExprId major, ExprId extra) => f.Apps(f.C("cases1"), major, constant,
            f.Lam(f.Prop, id), f.Lam(f.Tree, f.Lam(f.Prop, f.Lam(f.Prop, a.BVar(1)))), extra);

        f.Reject("leaf_wrong", Goal(f.Leaf, f.C("P")), "p");
        f.Accept("leaf", Goal(f.Leaf, f.C("P")), "x");
        f.Accept("tip", Goal(f.Tip(f.C("Q")), f.C("P")), "p");
        f.Reject("node_wrong", Goal(f.Node(f.Leaf, f.C("Q")), f.C("P")), "p");
        f.Accept("node", Goal(f.Node(f.Leaf, f.C("Q")), f.C("P")), "q");
    }

    [Fact]
    public void Redefining_the_cases_definition_changes_the_selected_alternative()
    {
        var f = new Fixture();
        ExprArena a = f.Arena;
        f.AddCases("cases", f.Prop);
        ExprId goal = f.Apps(f.C("cases"), f.Tip(f.C("P")), f.C("X"),
            f.Lam(f.Prop, a.BVar(0)), f.Lam(f.Tree, f.Lam(f.Prop, a.BVar(0))));
        var vc = new ValueChecker(f.Tc, f.Env, a, f.Levels);
        void Check(string proof) =>
            vc.CheckDeclaration(ConstantKind.Theorem, f.N("test"), [], goal, f.C(proof),
                f.Env.NextOrder, f.Env.NextOrder, 0, null, 0, null, null, null, null, NameId.Anonymous, NameId.Anonymous);
        Check("p");
        Assert.Throws<TypeCheckException>(() => Check("x"));

        // Same name and type, now sending tip to the leaf alternative.
        f.Env.Withdraw(f.N("cases"));
        ExprId type = f.Arrow(f.Tree, f.Arrow(f.Prop, f.Arrow(f.Arrow(f.Prop, f.Prop),
            f.Arrow(f.Arrow(f.Tree, f.Arrow(f.Prop, f.Prop)), f.Prop))));
        ExprId body = f.Rec(f.Prop, a.BVar(2), f.Lam(f.Prop, a.BVar(3)),
            f.Lam(f.Tree, f.Lam(f.Prop, f.Lam(f.Prop, f.Apps(a.BVar(3), a.BVar(2), a.BVar(1))))), a.BVar(3));
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("cases"), [], type,
            f.Lam(f.Tree, f.Lam(f.Prop, f.Lam(f.Arrow(f.Prop, f.Prop), f.Lam(f.Arrow(f.Tree, f.Arrow(f.Prop, f.Prop)), body)))));
        Check("x");
        Assert.Throws<TypeCheckException>(() => Check("p"));
    }

    [Fact]
    public void A_cases_definition_declared_later_is_not_visible()
    {
        var f = new Fixture();
        ExprArena a = f.Arena;
        f.AddCases("cases", f.Prop);
        ExprId goal = f.Apps(f.C("cases"), f.Tip(f.C("P")), f.C("X"),
            f.Lam(f.Prop, a.BVar(0)), f.Lam(f.Tree, f.Lam(f.Prop, a.BVar(0))));
        var vc = new ValueChecker(f.Tc, f.Env, a, f.Levels);
        int visible = f.Env.Find(f.N("cases"))!.Order;
        Assert.ThrowsAny<Exception>(() =>
            vc.CheckDeclaration(ConstantKind.Theorem, f.N("early"), [], goal, f.C("p"),
                visible, visible, 0, null, 0, null, null, null, null, NameId.Anonymous, NameId.Anonymous));
        vc.CheckDeclaration(ConstantKind.Theorem, f.N("late"), [], goal, f.C("p"),
            f.Env.NextOrder, f.Env.NextOrder, 0, null, 0, null, null, null, null, NameId.Anonymous, NameId.Anonymous);
    }
}
