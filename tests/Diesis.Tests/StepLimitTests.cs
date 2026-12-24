// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// The value kernel counts every step once and holds that one count against the caller's
/// allowance, the allowance of an early argument comparison and a resource budget. Each
/// bound must act on exactly the step it names, however the three are combined.
/// </summary>
/// <remarks>
/// The tests fail when the allowance covers one step more or fewer than it was given, when a
/// resource budget is told only some of the steps, when a query hands back a remainder other
/// than what it left, and when an abandoned early comparison leaves its own deadline behind.
/// </remarks>
public sealed class StepLimitTests
{
    private sealed class World
    {
        public NameTable Names { get; } = new();
        public LevelArena Levels { get; } = new();
        public ExprArena Arena { get; }
        public Env Env { get; } = new();
        public TypeChecker Tc { get; }

        public World()
        {
            Arena = new ExprArena(Levels);
            Tc = new TypeChecker(Env, Arena) { MotiveUniverse = Names.FromParts("u_motive"), UseValueChecker = true };
        }

        public ExprId Prop => Arena.Sort(LevelArena.Zero);
        public NameId N(string s) => Names.FromParts(s);
        public ExprId C(string s) => Arena.Const(N(s), ReadOnlySpan<LevelId>.Empty);
        public ExprId Arrow(ExprId from, ExprId to) => Arena.Forall(N("_"), from, to);
        public ExprId Lam(ExprId domain, ExprId body) => Arena.Lam(N("x"), domain, body);

        public ExprId App(ExprId f, params ExprId[] arguments)
        {
            foreach (ExprId argument in arguments) f = Arena.App(f, argument);
            return f;
        }

        public ExprId Axiom(string name, ExprId type)
        {
            Tc.AddDeclaration(ConstantKind.Axiom, N(name), [], type, null);
            return C(name);
        }
    }

    /// <summary>
    /// A certificate <c>flips 40 true = true</c> by <c>Eq.refl</c>. With <paramref name="decisionHead"/>
    /// the function carries the name of the decision operator, which sends the closed call
    /// to the other reduction machine and the remaining allowance with it.
    /// </summary>
    private static (World World, ExprId Statement, ExprId Proof) Certificate(bool decisionHead)
    {
        var w = new World();
        ExprArena a = w.Arena;
        TestBuiltins b = TestBuiltins.Reserve(w.Names, a, w.Tc).AddNat().AddBool();
        LevelId one = w.Levels.Literal(1);
        NameId uName = w.N("u");
        LevelId u = w.Levels.Param(uName);
        NameId eq = w.N("Eq"), refl = w.Names.FromParts("Eq", "refl");
        w.Tc.AddInductive(
            new InductiveDecl(eq, [uName],
                a.Forall(w.N("α"), a.Sort(u), a.Forall(w.N("a"), a.BVar(0), a.Forall(w.N("b"), a.BVar(1), w.Prop))),
                2, 1,
                [new ConstructorDecl(refl, a.Forall(w.N("α"), a.Sort(u), a.Forall(w.N("a"), a.BVar(0),
                    w.App(a.Const(eq, [u]), a.BVar(1), a.BVar(0), a.BVar(0)))))]),
            w.Names.FromParts("Eq", "rec"));

        ExprId tt = a.Const(b.Names.BoolTrue, []), ff = a.Const(b.Names.BoolFalse, []);
        // not x := Bool.rec (motive := fun _ => Bool) true false x
        w.Tc.AddDeclaration(ConstantKind.Definition, w.N("not"), [], b.Arrow(b.Bool, b.Bool),
            w.Lam(b.Bool, w.App(a.Const(b.BoolRec, [one]), w.Lam(b.Bool, b.Bool), tt, ff, a.BVar(0))));
        // flips n x := Nat.rec (motive := fun _ => Bool) x (fun _ ih => not ih) n
        NameId flips = decisionHead ? w.Names.FromParts("Decidable", "decide") : w.N("flips");
        w.Tc.AddDeclaration(ConstantKind.Definition, flips, [], b.Arrow(b.Nat, b.Arrow(b.Bool, b.Bool)),
            w.Lam(b.Nat, w.Lam(b.Bool, w.App(a.Const(b.NatRec, [one]), w.Lam(b.Nat, b.Bool), a.BVar(0),
                w.Lam(b.Nat, w.Lam(b.Bool, w.App(w.C("not"), a.BVar(0)))), a.BVar(1)))));

        ExprId call = w.App(a.Const(flips, []), a.NatLit(40), tt);
        ExprId statement = w.App(a.Const(eq, [one]), b.Bool, call, tt);
        ExprId proof = w.App(a.Const(refl, [one]), b.Bool, tt);
        return (w, statement, proof);
    }

    private static long Certify(bool decisionHead, long allowance)
    {
        (World w, ExprId statement, ExprId proof) = Certificate(decisionHead);
        w.Tc.FuelPerDeclaration = allowance;
        long before = w.Tc.FuelBurned;
        w.Tc.AddDeclaration(ConstantKind.Theorem, w.N("certificate"), [], statement, proof);
        return w.Tc.FuelBurned - before;
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void An_allowance_covers_exactly_the_steps_it_names(bool decisionHead)
        => DriverStack.Run(() =>
        {
            long steps = Certify(decisionHead, TypeChecker.NoLimit);
            Assert.True(steps > 40, $"The certificate took only {steps} steps.");

            Assert.Equal(steps, Certify(decisionHead, steps));
            var declined = Assert.Throws<BudgetExceededException>(() => Certify(decisionHead, steps - 1));
            Assert.Contains("step ceiling", declined.Message, StringComparison.Ordinal);
        });

    private sealed class StopAtFirstStep : IResourceBudget
    {
        public void Check(string phase, long progress)
        {
            if (phase == "type-check") throw new BudgetExceededException("Stopped before fuel charge");
        }
    }

    [Fact]
    public void A_budget_that_stops_the_query_precedes_the_fuel_charge()
    {
        var w = new World();
        var checker = new ValueChecker(w.Tc, w.Env, w.Arena, w.Levels);
        long fuel = 10;
        long before = checker.FuelBurned;
        Assert.Throws<BudgetExceededException>(() => checker.DirectInfer(w.Prop, int.MaxValue,
            0, null, 0, null, new StopAtFirstStep(), null, null, default, default, ref fuel));
        Assert.Equal(before + 1, checker.FuelBurned);
        Assert.Equal(10, fuel);
    }

    private sealed class Recorder : IResourceBudget
    {
        public List<long> Steps { get; } = [];

        public void Check(string phase, long progress)
        {
            if (phase == "type-check") Steps.Add(progress);
        }
    }

    [Fact]
    public void A_resource_budget_is_told_every_step_in_order()
    {
        var w = new World();
        ExprArena a = w.Arena;
        w.Axiom("P", w.Prop);
        ExprId f = w.Axiom("F", w.Arrow(w.Prop, w.Arrow(w.Prop, w.Prop)));
        // d x y := F (F x y) (F y x)
        ExprId type = w.Arrow(w.Prop, w.Arrow(w.Prop, w.Prop));
        ExprId value = w.Lam(w.Prop, w.Lam(w.Prop,
            w.App(f, w.App(f, a.BVar(1), a.BVar(0)), w.App(f, a.BVar(0), a.BVar(1)))));

        var checker = new ValueChecker(w.Tc, w.Env, a, w.Levels);
        long Check(IResourceBudget? budget)
        {
            long before = checker.FuelBurned;
            checker.CheckDeclaration(
                ConstantKind.Definition, w.N("d"), [], type, value, w.Env.NextOrder, int.MaxValue,
                builtinsMask: 0, checkState: null, readableState: 0, cancellation: null,
                resourceBudget: budget, nat: null, str: null,
                natName: NameId.Anonymous, stringName: NameId.Anonymous);
            return checker.FuelBurned - before;
        }

        var recorder = new Recorder();
        long first = checker.FuelBurned;
        long steps = Check(recorder);
        Assert.True(steps > 3, $"The definition took only {steps} steps.");
        Assert.Equal(steps, recorder.Steps.Count);
        for (int i = 0; i < recorder.Steps.Count; i++)
            Assert.Equal(first + 1 + i, recorder.Steps[i]);

        // Without a budget nothing more is reported, and a later budget is told again.
        checker.InvalidateSession();
        Assert.Equal(steps, Check(null));
        Assert.Equal(steps, recorder.Steps.Count);
        checker.InvalidateSession();
        long third = checker.FuelBurned;
        Assert.Equal(steps, Check(recorder));
        Assert.Equal(2 * steps, recorder.Steps.Count);
        Assert.Equal(third + 1, recorder.Steps[(int)steps]);
    }

    [Fact]
    public void A_query_hands_back_the_allowance_it_did_not_use()
    {
        var w = new World();
        ExprArena a = w.Arena;
        ExprId p = w.Axiom("P", w.Prop);
        ExprId f = w.Axiom("F", w.Arrow(w.Prop, w.Arrow(w.Prop, w.Prop)));
        ExprId term = w.App(f, w.App(f, p, p), w.App(f, w.App(f, p, p), p));

        long Infer(ref long fuel)
        {
            var checker = new ValueChecker(w.Tc, w.Env, a, w.Levels);
            long before = checker.FuelBurned;
            try
            {
                Assert.Equal(w.Prop, checker.DirectInfer(term, int.MaxValue, 0, null, 0,
                    null, null, null, null, default, default, ref fuel));
            }
            finally
            {
                before = checker.FuelBurned - before;
            }
            return before;
        }

        long ample = 1_000;
        long used = Infer(ref ample);
        Assert.True(used > 1, $"The query took only {used} steps.");
        Assert.Equal(1_000 - used, ample);

        long exact = used;
        Assert.Equal(used, Infer(ref exact));
        Assert.Equal(0, exact);

        long unlimited = TypeChecker.NoLimit;
        Assert.Equal(used, Infer(ref unlimited));
        Assert.Equal(TypeChecker.NoLimit - used, unlimited);

        // The step that passes the allowance is counted before the query stops.
        long shortBy = used - 1;
        Assert.Throws<BudgetExceededException>(() => Infer(ref shortBy));
        Assert.Equal(-1, shortBy);
    }

    private static (World World, ExprId Left, ExprId Right) SlowArguments()
    {
        var w = new World();
        ExprArena a = w.Arena;
        ExprId d = w.Axiom("D", a.Sort(w.Levels.Literal(1)));
        ExprId x = w.Axiom("a", d), y = w.Axiom("b", d);
        // same x := x, at ordinary reducibility. first x y := x unfolds without looking.
        w.Tc.AddDeclaration(ConstantKind.Definition, w.N("same"), [], w.Arrow(d, d), w.Lam(d, a.BVar(0)));
        w.Tc.AddDeclaration(ConstantKind.Definition, w.N("first"), [], w.Arrow(d, w.Arrow(d, d)),
            w.Lam(d, w.Lam(d, a.BVar(1))), ReducibilityKind.Abbrev);
        // Equal, with equal arguments, but finding that takes more than one step.
        ExprId left = w.App(w.C("first"), x, w.App(w.C("same"), y));
        ExprId right = w.App(w.C("first"), x, y);
        w.Tc.EarlyArgumentSteps = 1;
        return (w, left, right);
    }

    [Fact]
    public void An_abandoned_early_comparison_leaves_the_allowance_in_force()
    {
        long Compare(long allowance)
        {
            (World w, ExprId left, ExprId right) = SlowArguments();
            w.Tc.ResetFuel(allowance);
            long before = w.Tc.FuelBurned;
            Assert.True(w.Tc.IsDefEq(left, right));
            Assert.Equal(1, w.Tc.SameHeadArgumentsAbandoned);
            return w.Tc.FuelBurned - before;
        }

        long steps = Compare(TypeChecker.NoLimit);
        Assert.True(steps > 2, $"The comparison took only {steps} steps.");
        Assert.Equal(steps, Compare(steps));
        // One step short stops on the allowance. It is never mistaken for the deadline
        // of the early comparison, which only ever gives that comparison up.
        Assert.Throws<BudgetExceededException>(() => Compare(steps - 1));
        for (long allowance = 0; allowance < steps; allowance++)
        {
            long given = allowance;
            Assert.Throws<BudgetExceededException>(() => Compare(given));
        }
    }
}
