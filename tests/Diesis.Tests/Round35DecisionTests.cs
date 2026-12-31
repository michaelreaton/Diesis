// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// A closed decision <c>Decidable.decide n x = b</c> proved by <c>Eq.refl b</c> is accepted exactly
/// when the call reduces to <c>b</c>, on every evaluator, and costs no more than its recursion.
/// </summary>
/// <remarks>
/// The tests fail when a decision is believed without reducing it, when it is compared with the
/// other Boolean, when a proof that a decision drops is worked on at every step, and when the
/// machine that still reduces projected Booleans is handed a wrong allowance. They also fail when a
/// decision compared as an argument, within a limit of steps, is not shared as one on its own is.
/// </remarks>
public sealed class Round35DecisionTests
{
    private enum Head { Decision, Plain, Projected, Stuck, Carrying, Twice }
    private static readonly Head[] Reducing = [Head.Decision, Head.Plain, Head.Projected, Head.Carrying];
    private static readonly int[] Sizes = [0, 1, 2, 31, 200];

    private static long Certify(Head head, int n, bool claim, long allowance = TypeChecker.NoLimit,
        bool useValueChecker = true, bool useMachine = true, bool twice = false, bool inside = false)
    {
        var names = new NameTable();
        var levels = new LevelArena();
        var a = new ExprArena(levels);
        var tc = new TypeChecker(new Env(), a)
        {
            MotiveUniverse = names.FromParts("u_motive"), UseValueChecker = useValueChecker, UseClosedBoolMachine = useMachine,
        };
        TestBuiltins b = TestBuiltins.Reserve(names, a, tc).AddNat().AddBool();
        LevelId one = levels.Literal(1);
        ExprId prop = a.Sort(LevelArena.Zero);
        NameId N(string s) => names.FromParts(s);
        ExprId C(NameId name) => a.Const(name, ReadOnlySpan<LevelId>.Empty);
        ExprId Lam(ExprId domain, ExprId body) => a.Lam(N("x"), domain, body);
        ExprId App(ExprId f, params ExprId[] arguments)
        {
            foreach (ExprId argument in arguments) f = a.App(f, argument);
            return f;
        }

        NameId eq = N("Eq"), refl = names.FromParts("Eq", "refl"), uName = N("u");
        LevelId u = levels.Param(uName);
        tc.AddInductive(
            new InductiveDecl(eq, [uName],
                a.Forall(N("α"), a.Sort(u), a.Forall(N("a"), a.BVar(0), a.Forall(N("b"), a.BVar(1), prop))), 2, 1,
                [new ConstructorDecl(refl, a.Forall(N("α"), a.Sort(u), a.Forall(N("a"), a.BVar(0),
                    App(a.Const(eq, [u]), a.BVar(1), a.BVar(0), a.BVar(0)))))]),
            names.FromParts("Eq", "rec"));

        ExprId tt = C(b.Names.BoolTrue), ff = C(b.Names.BoolFalse);
        // not x := Bool.rec (motive := fun _ => Bool) true false x
        tc.AddDeclaration(ConstantKind.Definition, N("not"), [], b.Arrow(b.Bool, b.Bool),
            Lam(b.Bool, App(a.Const(b.BoolRec, [one]), Lam(b.Bool, b.Bool), tt, ff, a.BVar(0))));

        NameId flips = head == Head.Plain ? N("flips") : names.FromParts("Decidable", "decide");
        ExprId call;
        if (head == Head.Stuck)
        {
            tc.AddDeclaration(ConstantKind.Axiom, flips, [], b.Arrow(b.Nat, b.Arrow(b.Bool, b.Bool)), null);
            call = App(C(flips), a.NatLit((ulong)n), tt);
        }
        else if (head == Head.Carrying)
        {
            // P with p : P and grow : P → P. The recursion passes a proof on and wraps it at
            // every step, and no step ever looks at it.
            tc.AddDeclaration(ConstantKind.Axiom, N("P"), [], prop, null);
            tc.AddDeclaration(ConstantKind.Axiom, N("p"), [], C(N("P")), null);
            tc.AddDeclaration(ConstantKind.Axiom, N("grow"), [], b.Arrow(C(N("P")), b.Arrow(C(N("P")), C(N("P")))), null);
            ExprId goal = b.Arrow(C(N("P")), b.Arrow(b.Bool, b.Bool));
            // Nat.rec (fun _ x => x) (fun _ ih h x => ih (grow h h) (not x)) n
            tc.AddDeclaration(ConstantKind.Definition, flips, [], b.Arrow(b.Nat, goal),
                Lam(b.Nat, App(a.Const(b.NatRec, [one]), Lam(b.Nat, goal),
                    Lam(C(N("P")), Lam(b.Bool, a.BVar(0))),
                    Lam(b.Nat, Lam(goal, Lam(C(N("P")), Lam(b.Bool,
                        App(a.BVar(2), App(C(N("grow")), a.BVar(1), a.BVar(1)), App(C(N("not")), a.BVar(0))))))),
                    a.BVar(0))));
            call = App(C(flips), a.NatLit((ulong)n), C(N("p")), tt);
        }
        else if (head == Head.Twice)
        {
            // Every step asks the one below it twice, so without sharing the work doubles.
            // Nat.rec (fun x => x) (fun _ ih x => Bool.rec false (ih x) (ih x)) n
            ExprId goal = b.Arrow(b.Bool, b.Bool);
            ExprId below = App(a.BVar(1), a.BVar(0));
            tc.AddDeclaration(ConstantKind.Definition, flips, [], b.Arrow(b.Nat, goal),
                Lam(b.Nat, App(a.Const(b.NatRec, [one]), Lam(b.Nat, goal), Lam(b.Bool, a.BVar(0)),
                    Lam(b.Nat, Lam(goal, Lam(b.Bool,
                        App(a.Const(b.BoolRec, [one]), Lam(b.Bool, b.Bool), ff, below, below)))),
                    a.BVar(0))));
            call = App(C(flips), a.NatLit((ulong)n), tt);
        }
        else
        {
            // Nat.rec x (fun _ ih => not ih) n
            tc.AddDeclaration(ConstantKind.Definition, flips, [], b.Arrow(b.Nat, b.Arrow(b.Bool, b.Bool)),
                Lam(b.Nat, Lam(b.Bool, App(a.Const(b.NatRec, [one]), Lam(b.Nat, b.Bool), a.BVar(0),
                    Lam(b.Nat, Lam(b.Bool, App(C(N("not")), a.BVar(0)))), a.BVar(1)))));
            call = App(C(flips), a.NatLit((ulong)n), tt);
            if (head == Head.Projected)
            {
                // structure Box where value : Bool, and box n := ⟨decide n true⟩.
                NameId box = N("Box"), mk = names.FromParts("Box", "mk");
                tc.AddInductive(new InductiveDecl(box, [], a.Sort(one), 0, 0,
                    [new ConstructorDecl(mk, a.Forall(N("value"), b.Bool, C(box)))]), names.FromParts("Box", "rec"));
                tc.AddDeclaration(ConstantKind.Definition, N("box"), [], b.Arrow(b.Nat, C(box)),
                    Lam(b.Nat, App(C(mk), App(C(flips), a.BVar(0), tt))));
                call = a.Proj(box, 0, App(C(N("box")), a.NatLit((ulong)n)));
            }
        }

        ExprId value = claim ? tt : ff;
        if (inside)
        {
            // keep call = keep value: the arguments are compared first, with a limit, and the
            // two calls are unfolded if that says no or gives up.
            tc.AddDeclaration(ConstantKind.Definition, N("keep"), [], b.Arrow(b.Bool, b.Bool),
                Lam(b.Bool, App(C(N("not")), App(C(N("not")), a.BVar(0)))));
            call = App(C(N("keep")), call);
            value = App(C(N("keep")), value);
        }
        ExprId statement = App(a.Const(eq, [one]), b.Bool, call, value);
        ExprId proof = App(a.Const(refl, [one]), b.Bool, value);
        if (twice)
        {
            // The opposite claim about the same call comes first and must leave nothing behind.
            ExprId other = claim ? ff : tt;
            Assert.Throws<TypeCheckException>(() => tc.AddDeclaration(ConstantKind.Theorem, N("opposite"), [],
                App(a.Const(eq, [one]), b.Bool, call, other), App(a.Const(refl, [one]), b.Bool, other)));
        }

        tc.FuelPerDeclaration = allowance;
        long before = tc.FuelBurned;
        int nodes = a.Count;
        tc.AddDeclaration(ConstantKind.Theorem, N("certificate"), [], statement, proof);
        Assert.Equal(nodes, a.Count);
        return tc.FuelBurned - before;
    }

    [Theory]
    [InlineData(true, true)]
    [InlineData(true, false)]
    [InlineData(false, true)]
    public void A_decision_is_accepted_exactly_when_it_reduces_to_its_claim(bool useValueChecker, bool useMachine)
        => DriverStack.Run(() =>
        {
            foreach (Head head in Reducing)
                foreach (int n in Sizes)
                {
                    bool even = n % 2 == 0;
                    Certify(head, n, even, useValueChecker: useValueChecker, useMachine: useMachine);
                    Assert.Throws<TypeCheckException>(() =>
                        Certify(head, n, !even, useValueChecker: useValueChecker, useMachine: useMachine));
                }
        });

    [Theory]
    [InlineData(true, true)]
    [InlineData(true, false)]
    [InlineData(false, true)]
    public void A_decision_compared_as_an_argument_has_the_same_answer(bool useValueChecker, bool useMachine)
        => DriverStack.Run(() =>
        {
            // The last size needs more steps than a comparison of arguments may take.
            foreach (Head head in Reducing)
                foreach (int n in (int[])[0, 1, 2, 31, 3_000])
                {
                    bool even = n % 2 == 0;
                    Certify(head, n, even, useValueChecker: useValueChecker, useMachine: useMachine, inside: true);
                    Assert.Throws<TypeCheckException>(() =>
                        Certify(head, n, !even, useValueChecker: useValueChecker, useMachine: useMachine, inside: true));
                }
            Assert.Throws<TypeCheckException>(() =>
                Certify(Head.Stuck, 4, claim: true, useValueChecker: useValueChecker, useMachine: useMachine, inside: true));
        });

    [Fact]
    public void A_decision_compared_as_an_argument_shares_what_it_computes_twice()
        => DriverStack.Run(() =>
        {
            long alone = Certify(Head.Twice, 60, claim: true);
            long inside = Certify(Head.Twice, 60, claim: true, inside: true);
            Assert.True(inside < 2 * alone, $"{alone} steps for the decision alone and {inside} as an argument.");
            Assert.Throws<TypeCheckException>(() => Certify(Head.Twice, 60, claim: false, inside: true));
        });

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void A_refused_claim_does_not_decide_the_opposite_one(bool claim)
        => DriverStack.Run(() =>
        {
            foreach (Head head in Reducing)
                Certify(head, claim ? 40 : 41, claim, twice: true);
        });

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void A_decision_that_is_stuck_equals_neither_Boolean(bool claim)
        => DriverStack.Run(() => Assert.Throws<TypeCheckException>(() => Certify(Head.Stuck, 4, claim)));

    [Fact]
    public void A_proof_that_a_decision_drops_costs_the_same_at_every_step()
        => DriverStack.Run(() =>
        {
            // The proof doubles at each step, written out as a tree.
            long few = Certify(Head.Carrying, 250, claim: true);
            long many = Certify(Head.Carrying, 1_000, claim: true);
            Assert.True(many < 5 * few, $"{few} steps for 250 and {many} for 1,000.");
            // Far past the point where a closed reduction moves to a scratch store.
            Certify(Head.Carrying, 20_000, claim: true);
            Assert.Throws<TypeCheckException>(() => Certify(Head.Carrying, 20_001, claim: true));
        });

    [Theory]
    [InlineData(0)]
    [InlineData(2)]
    [InlineData(4)]
    public void An_allowance_covers_exactly_the_steps_it_names(int head)
        => DriverStack.Run(() =>
        {
            long steps = Certify((Head)head, 40, claim: true);
            Assert.True(steps > 40, $"The certificate took only {steps} steps.");
            Assert.Equal(steps, Certify((Head)head, 40, claim: true, allowance: steps));
            var declined = Assert.Throws<BudgetExceededException>(
                () => Certify((Head)head, 40, claim: true, allowance: steps - 1));
            Assert.Contains("step ceiling", declined.Message, StringComparison.Ordinal);
        });
}
