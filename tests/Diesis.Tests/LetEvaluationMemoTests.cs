// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Threading;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// Shared <c>let</c> expressions in value position must be evaluated at most once per
/// distinct environment and universe substitution, while keeping linear <c>let</c> chains
/// iterative and preserving soundness.
/// </summary>
public sealed class LetEvaluationMemoTests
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
            Tc = new TypeChecker(Env, Arena) { UseValueChecker = true };
        }

        public NameId N(string name) => Names.FromParts(name);

        public void AddAxiom(NameId name, ExprId type)
            => Tc.AddDeclaration(ConstantKind.Axiom, name, [], type, null);

        public void AddTheorem(NameId name, ExprId type, ExprId value)
            => Tc.AddDeclaration(ConstantKind.Theorem, name, [], type, value);
    }

    [Fact]
    public void Closed_let_value_dag_stays_linear_in_traversal_steps()
    {
        var f = new Fixture();
        ExprId prop = f.Arena.Sort(LevelArena.Zero);
        NameId bName = f.N("B");
        NameId pName = f.N("P");
        NameId hName = f.N("h");
        NameId tName = f.N("t");
        NameId x = f.N("x");
        NameId y = f.N("y");
        NameId z = f.N("z");

        f.AddAxiom(bName, f.Arena.Forall(x, prop, f.Arena.Forall(x, prop, prop)));
        f.AddAxiom(pName, prop);

        ExprId bConst = f.Arena.Const(bName, []);
        ExprId pConst = f.Arena.Const(pName, []);
        ExprId bBody = f.Arena.App(f.Arena.App(bConst, f.Arena.BVar(1)), f.Arena.BVar(0));

        const int depth = 18;
        ExprId dag = pConst;
        ExprId goal = pConst;
        for (int k = 0; k < depth; k++)
        {
            dag = f.Arena.Let(y, prop, dag, f.Arena.Let(z, prop, dag, bBody));
            goal = f.Arena.App(f.Arena.App(bConst, goal), goal);
        }

        f.Tc.MaxTraverseStepsPerDeclaration = 50_000;
        f.AddAxiom(hName, dag);
        long axiomSteps = f.Tc.TraverseStepsThisDeclaration;

        f.AddTheorem(tName, goal, f.Arena.Const(hName, []));
        long theoremSteps = f.Tc.TraverseStepsThisDeclaration;

        Assert.True(axiomSteps < 5_000, $"Expected linear steps for axiom, got {axiomSteps}.");
        Assert.True(theoremSteps < 5_000, $"Expected linear steps for theorem, got {theoremSteps}.");
    }

    [Fact]
    public void Open_let_value_dag_stays_linear_in_traversal_steps()
    {
        var f = new Fixture();
        ExprId prop = f.Arena.Sort(LevelArena.Zero);
        NameId bName = f.N("B");
        NameId pName = f.N("P");
        NameId hName = f.N("h");
        NameId tName = f.N("t");
        NameId x = f.N("x");
        NameId y = f.N("y");
        NameId z = f.N("z");

        f.AddAxiom(bName, f.Arena.Forall(x, prop, f.Arena.Forall(x, prop, prop)));
        f.AddAxiom(pName, prop);

        ExprId bConst = f.Arena.Const(bName, []);
        ExprId pConst = f.Arena.Const(pName, []);
        ExprId bBody = f.Arena.App(f.Arena.App(bConst, f.Arena.BVar(2)), f.Arena.BVar(0));

        const int depth = 18;
        ExprId dag = f.Arena.BVar(0);
        ExprId goal = pConst;
        for (int k = 0; k < depth; k++)
        {
            ExprId letZ = f.Arena.Let(z, prop, dag, bBody);
            ExprId letX = f.Arena.Let(x, prop, f.Arena.BVar(1), letZ);
            dag = f.Arena.Let(y, prop, dag, letX);
            goal = f.Arena.App(f.Arena.App(bConst, goal), goal);
        }

        f.Tc.MaxTraverseStepsPerDeclaration = 50_000;
        f.AddAxiom(hName, f.Arena.App(f.Arena.Lam(x, prop, dag), pConst));
        long axiomSteps = f.Tc.TraverseStepsThisDeclaration;

        f.AddTheorem(tName, goal, f.Arena.Const(hName, []));
        long theoremSteps = f.Tc.TraverseStepsThisDeclaration;

        Assert.True(axiomSteps < 5_000, $"Expected linear steps for open axiom, got {axiomSteps}.");
        Assert.True(theoremSteps < 5_000, $"Expected linear steps for open theorem, got {theoremSteps}.");
    }

    [Fact]
    public void Proof_let_value_dag_under_proof_irrelevance_stays_linear()
    {
        var f = new Fixture();
        ExprId prop = f.Arena.Sort(LevelArena.Zero);
        NameId pName = f.N("P");
        NameId h1Name = f.N("h1");
        NameId h2Name = f.N("h2");
        NameId fName = f.N("f");
        NameId gName = f.N("G");
        NameId hName = f.N("h");
        NameId tName = f.N("t");
        NameId x = f.N("x");
        NameId y = f.N("y");
        NameId z = f.N("z");

        f.AddAxiom(pName, prop);
        ExprId pConst = f.Arena.Const(pName, []);
        f.AddAxiom(h1Name, pConst);
        f.AddAxiom(h2Name, pConst);
        f.AddAxiom(fName, f.Arena.Forall(x, pConst, f.Arena.Forall(x, pConst, pConst)));

        ExprId fConst = f.Arena.Const(fName, []);
        ExprId fBody = f.Arena.App(f.Arena.App(fConst, f.Arena.BVar(1)), f.Arena.BVar(0));

        const int depth = 18;
        ExprId dag = f.Arena.Const(h1Name, []);
        for (int k = 0; k < depth; k++)
            dag = f.Arena.Let(y, pConst, dag, f.Arena.Let(z, pConst, dag, fBody));

        ExprId gType = f.Arena.Forall(x, pConst, prop);
        ExprId thmType = f.Arena.Forall(
            gName, gType,
            f.Arena.Forall(hName, f.Arena.App(f.Arena.BVar(0), dag),
                f.Arena.App(f.Arena.BVar(1), f.Arena.Const(h2Name, []))));
        ExprId thmVal = f.Arena.Lam(
            gName, gType,
            f.Arena.Lam(hName, f.Arena.App(f.Arena.BVar(0), dag), f.Arena.BVar(0)));

        f.Tc.MaxTraverseStepsPerDeclaration = 50_000;
        f.AddTheorem(tName, thmType, thmVal);

        Assert.True(f.Tc.TraverseStepsThisDeclaration < 5_000,
            $"Expected linear steps for proof let DAG, got {f.Tc.TraverseStepsThisDeclaration}.");
    }

    [Fact]
    public void Body_shared_closed_let_dag_stays_linear()
    {
        var f = new Fixture();
        ExprId prop = f.Arena.Sort(LevelArena.Zero);
        NameId bName = f.N("B");
        NameId pName = f.N("P");
        NameId hName = f.N("h");
        NameId tName = f.N("t");
        NameId x = f.N("x");
        NameId y = f.N("y");
        NameId w = f.N("w");

        f.AddAxiom(bName, f.Arena.Forall(x, prop, f.Arena.Forall(x, prop, prop)));
        f.AddAxiom(pName, prop);

        ExprId bConst = f.Arena.Const(bName, []);
        ExprId pConst = f.Arena.Const(pName, []);

        // Each level binds y := e_k (referenced by w) and then enters e_k as its body.
        const int depth = 200;
        ExprId dag = pConst;
        for (int k = 0; k < depth; k++)
        {
            ExprId useY = f.Arena.App(f.Arena.App(bConst, f.Arena.BVar(0)), pConst);
            dag = f.Arena.Let(y, prop, dag, f.Arena.Let(w, prop, useY, dag));
        }

        f.Tc.MaxTraverseStepsPerDeclaration = 20_000;
        f.AddAxiom(hName, dag);
        f.AddTheorem(tName, pConst, f.Arena.Const(hName, []));

        Assert.True(f.Tc.TraverseStepsThisDeclaration < 5_000,
            $"Expected linear steps for body-shared let DAG, got {f.Tc.TraverseStepsThisDeclaration}.");
    }

    [Fact]
    public void Let_value_dag_with_mismatched_leaf_is_rejected_within_linear_steps()
    {
        var f = new Fixture();
        ExprId prop = f.Arena.Sort(LevelArena.Zero);
        NameId bName = f.N("B");
        NameId pName = f.N("P");
        NameId qName = f.N("Q");
        NameId hName = f.N("h");
        NameId tName = f.N("t");
        NameId x = f.N("x");
        NameId y = f.N("y");
        NameId z = f.N("z");

        f.AddAxiom(bName, f.Arena.Forall(x, prop, f.Arena.Forall(x, prop, prop)));
        f.AddAxiom(pName, prop);
        f.AddAxiom(qName, prop);

        ExprId bConst = f.Arena.Const(bName, []);
        ExprId pConst = f.Arena.Const(pName, []);
        ExprId qConst = f.Arena.Const(qName, []);
        ExprId bBody = f.Arena.App(f.Arena.App(bConst, f.Arena.BVar(1)), f.Arena.BVar(0));

        const int depth = 18;
        ExprId dag = pConst;
        ExprId goal = qConst;
        for (int k = 0; k < depth; k++)
        {
            dag = f.Arena.Let(y, prop, dag, f.Arena.Let(z, prop, dag, bBody));
            goal = f.Arena.App(f.Arena.App(bConst, goal), goal);
        }

        f.Tc.MaxTraverseStepsPerDeclaration = 50_000;
        f.AddAxiom(hName, dag);

        Assert.Throws<TypeCheckException>(() =>
            f.Tc.AddDeclaration(ConstantKind.Theorem, tName, [], goal, f.Arena.Const(hName, [])));
    }

    [Fact]
    public void Deep_linear_let_chain_stays_iterative()
    {
        var f = new Fixture();
        ExprId prop = f.Arena.Sort(LevelArena.Zero);
        NameId bName = f.N("B");
        NameId pName = f.N("P");
        NameId hName = f.N("h");
        NameId tName = f.N("t");
        NameId x = f.N("x");

        f.AddAxiom(bName, f.Arena.Forall(x, prop, f.Arena.Forall(x, prop, prop)));
        f.AddAxiom(pName, prop);

        ExprId bConst = f.Arena.Const(bName, []);
        ExprId pConst = f.Arena.Const(pName, []);

        const int depth = 2_000;
        ExprId expected = pConst;
        for (int k = 1; k < depth; k++)
            expected = f.Arena.App(f.Arena.App(bConst, expected), pConst);

        ExprId chain = f.Arena.BVar(0);
        for (int k = depth - 1; k >= 1; k--)
            chain = f.Arena.Let(x, prop, f.Arena.App(f.Arena.App(bConst, f.Arena.BVar(0)), pConst), chain);
        chain = f.Arena.Let(x, prop, pConst, chain);

        // The chain gets by with little stack. The statement that spells its value out is an application
        // as deep as the chain is long, which takes one frame for each level whoever checks it.
        OnStackOf(256 * 1024, () => f.AddAxiom(hName, chain));
        OnStackOf(64 * 1024 * 1024, () => f.AddTheorem(tName, expected, f.Arena.Const(hName, [])));
    }

    private static void OnStackOf(int bytes, Action work)
    {
        Exception? error = null;
        var thread = new Thread(() =>
        {
            try { work(); }
            catch (Exception e) { error = e; }
        }, maxStackSize: bytes);
        thread.Start();
        thread.Join();
        Assert.Null(error);
    }
}
