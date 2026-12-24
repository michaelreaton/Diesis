// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
#if DIESIS_V5
using System.Reflection;
using System.Threading;
#endif
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// Two routes can decide a comparison, and either can be endlessly longer than the other: to
/// compare the arguments of a definition or to unfold it, to compute a sum or to unfold the other
/// side to it, to unfold the higher definition or the lower one. Neither route may be started and
/// never left, and what is found on the way may not change an answer.
/// </summary>
public abstract class Round39Slot310TestsBase(ValueKernelClassGuard guard) : DualKernelTestBase(guard)
{
    /// <summary>Recursor steps that no comparison here can pay for.</summary>
    protected const ulong Endless = 10_000_000;

    protected World NewWorld() => new(UseValueChecker);

    protected sealed class World
    {
        internal NameTable Names { get; } = new();
        internal LevelArena Levels { get; } = new();
        internal ExprArena A { get; }
        internal TypeChecker Tc { get; }
        internal ExprId Nat => C("Nat");

        internal World(bool useValueChecker)
        {
            A = new ExprArena(Levels);
            Tc = new TypeChecker(new Env(), A) { UseValueChecker = useValueChecker, MotiveUniverse = N("u") };
            TestBuiltins.Reserve(Names, A, Tc).AddNat().AddAdd();
            Axiom("a", Nat);
            Axiom("b", Nat);
            Axiom("g", Pi(1));

            // spin n x takes n steps and is x.
            ExprId rec = A.Const(Names.Str(N("Nat"), "rec"), [Levels.Literal(1)]);
            Define("spin", 2, 2, App(rec, Lam(Nat, Nat), V(0), Lam(Nat, Lam(Nat, V(0))), V(1)));
            // Each of these throws an argument away, the first two at once, the others one below the other.
            Define("left", 2, 3, V(1));
            Define("right", 2, 3, V(0));
            Define("down0", 2, 3, V(1));
            for (uint i = 1; i <= 12; i++) Define("down" + i, 2, 3 + i, App(C("down" + (i - 1)), V(1), V(0)));
            // Equal arguments are the short way here: unfolded, both sides are endless.
            Define("long", 1, 4, App(C("spin"), Lit(Endless), App(C("g"), V(0))));
            // pick n x y is x for zero and y for any other number, and lower than spin.
            Define("pick", 3, 1, App(rec, Lam(Nat, Nat), V(1), Lam(Nat, Lam(Nat, V(2))), V(2)));
            Define("high", 1, 9, App(C("spin"), V(0), C("a")));
        }

        internal NameId N(string s) => Names.FromParts(s);
        internal ExprId C(string s) => A.Const(N(s), ReadOnlySpan<LevelId>.Empty);
        internal ExprId V(uint i) => A.BVar(i);
        internal ExprId Lit(ulong n) => A.NatLit(n);
        internal ExprId Lam(ExprId d, ExprId b) => A.Lam(N("x"), d, b);
        internal ExprId Pi(int count) => count == 0 ? Nat : A.Forall(N("x"), Nat, Pi(count - 1));
        internal ExprId App(ExprId f, params ExprId[] args)
        {
            foreach (ExprId x in args) f = A.App(f, x);
            return f;
        }
        internal ExprId App(string f, params ExprId[] args) => App(C(f), args);
        internal ExprId Add(ExprId x, ExprId y) => App(A.Const(Names.Str(N("Nat"), "add"), []), x, y);
        internal ExprId Spin(ulong n, ExprId x) => App("spin", Lit(n), x);
        internal void Axiom(string name, ExprId type) => Tc.AddDeclaration(ConstantKind.Axiom, N(name), [], type, null);
        internal void Define(string name, int arity, uint height, ExprId body)
        {
            for (int i = 0; i < arity; i++) body = Lam(Nat, body);
            Tc.AddDeclaration(ConstantKind.Definition, N(name), [], Pi(arity), body, ReducibilityKind.Regular, height);
        }

        /// <summary>Compares as a declaration of its own.</summary>
        internal bool Equal(ExprId t, ExprId s, long steps)
        {
            Tc.ResetFuel(steps);
            return Tc.IsDefEq(t, s);
        }
    }

    /// <summary>
    /// Pairs with one part that takes so many steps, and whether they are equal. Every way in which
    /// one of the routes is the long one is here with its unequal neighbour.
    /// </summary>
    protected static List<(string What, bool Equal, ExprId Left, ExprId Right)> Pairs(World w, ulong n, ulong m)
    {
        ExprId a = w.C("a"), b = w.C("b"), sa = w.Spin(n, a), sb = w.Spin(m, b);
        ExprId sum = w.Add(w.Spin(n, w.Lit(3)), w.Lit(4));
        w.Define("sum4" + n, 0, 20, sum);
        w.Define("sum5" + n, 0, 20, w.Add(w.Spin(n, w.Lit(3)), w.Lit(5)));
        w.Define("seven" + n, 0, 20, w.Spin(m, w.Lit(7)));
        ExprId sum4 = w.C("sum4" + n), sum5 = w.C("sum5" + n), seven = w.C("seven" + n);
        return
        [
            ("the unequal argument is thrown away", true, w.App("left", a, sa), w.App("left", a, sb)),
            ("the unequal argument is kept", false, w.App("right", a, sa), w.App("right", a, sb)),
            ("the kept arguments differ", false, w.App("left", a, sa), w.App("left", b, sa)),
            ("thrown away twelve definitions down", true, w.App("down12", a, sa), w.App("down12", a, sb)),
            ("differ twelve definitions down", false, w.App("down12", a, sa), w.App("down12", b, sb)),
            ("thrown away inside another call", true, w.App("g", w.App("left", a, sa)), w.App("g", w.App("left", a, sb))),
            ("both are needed", true, w.App("right", b, sa), w.App("right", a, w.Spin(m, a))),
            ("the other side unfolds to the sum", true, sum, sum4),
            ("the sum on the right", true, sum4, sum),
            ("the other side unfolds to another sum", false, sum, sum5),
            ("another sum on the right", false, sum5, sum),
            ("only the value shows it", true, sum, seven),
            ("a branch that is returned", true, w.App("pick", w.Lit(0), w.App("high", w.Lit(n)), b), w.App("high", w.Lit(n))),
            ("a returned branch on the right", true, w.App("high", w.Lit(n)), w.App("pick", w.Lit(1), b, w.App("high", w.Lit(n)))),
            ("the branch that is not returned", false, w.App("pick", w.Lit(1), w.App("high", w.Lit(n)), b), w.App("high", w.Lit(n))),
            ("returned after the other branch", true, w.App("pick", w.Lit(1), w.App("high", w.Lit(n)), a), w.App("high", w.Lit(n))),
        ];
    }

    // Below, at and above the limits of every trial, on one side or on both.
    [Theory]
    [InlineData(0, 0)]
    [InlineData(5, 40)]
    [InlineData(55, 70)]
    [InlineData(70, 3)]
    [InlineData(1_000, 1_030)]
    [InlineData(1_030, 2)]
    [InlineData(4_090, 4_100)]
    public void The_answer_does_not_depend_on_the_length_of_a_route_or_on_the_allowance(int n, int m) => DriverStack.Run(() =>
    {
        foreach (long allowance in (long[])[0, 1, 60, 1_100, 5_000, 40_000, TypeChecker.DefaultEarlyArgumentSteps, long.MaxValue])
        {
            var w = NewWorld();
            w.Tc.EarlyArgumentSteps = allowance;
            foreach ((string what, bool equal, ExprId left, ExprId right) in Pairs(w, (ulong)n, (ulong)m))
            {
                Assert.True(w.Equal(left, right, TypeChecker.NoLimit) == equal, $"{what}, allowance {allowance}");
                Assert.True(w.Equal(right, left, TypeChecker.NoLimit) == equal, $"{what}, turned round, allowance {allowance}");
            }
        }
    });
}

public sealed class Round39Slot310Tests_TermKernel(ValueKernelClassGuard guard) : Round39Slot310TestsBase(guard)
{
    protected override bool UseValueChecker => false;
}

public sealed class Round39Slot310Tests(ValueKernelClassGuard guard) : Round39Slot310TestsBase(guard)
{
    protected override bool UseValueChecker => true;
#if DIESIS_V5
    private const BindingFlags Hidden = BindingFlags.Instance | BindingFlags.NonPublic;

    private static object Read(ValueChecker checker, string name)
        => typeof(ValueChecker).GetField(name, Hidden) is { } field ? field.GetValue(checker)!
            : typeof(ValueChecker).GetProperty(name, Hidden)!.GetValue(checker)!;

    /// <summary>Of both checkers there can be: one for declarations and one for single questions.</summary>
    private static void AssertNoTrialIsOpen(World w)
    {
        int seen = 0;
        foreach (string name in (string[])["_valueChecker", "_directChecker"])
        {
            if (typeof(TypeChecker).GetField(name, Hidden)!.GetValue(w.Tc) is not ValueChecker checker) continue;
            seen++;
            Assert.Equal(long.MaxValue, (long)Read(checker, "_earlyDeadline"));
            Assert.False((bool)Read(checker, "_onOtherRoute"));
        }
        Assert.InRange(seen, 1, 2);
    }

    [Theory]
    [InlineData("the unequal argument is thrown away", 10_000)]
    [InlineData("thrown away twelve definitions down", 60_000)]
    [InlineData("thrown away inside another call", 20_000)]
    [InlineData("the other side unfolds to the sum", 5_000)]
    [InlineData("the sum on the right", 5_000)]
    [InlineData("a branch that is returned", 1_000)]
    [InlineData("a returned branch on the right", 1_000)]
    public void A_short_route_is_found_beside_an_endless_one(string what, long steps)
    {
        var w = NewWorld();
        (_, bool equal, ExprId left, ExprId right) = Pairs(w, Endless, Endless + 1).Find(p => p.What == what);
        Assert.True(equal);
        Assert.True(w.Equal(left, right, steps));
        AssertNoTrialIsOpen(w);

        // Without an allowance the order is Lean's, and the endless route is not left.
        w = NewWorld();
        w.Tc.EarlyArgumentSteps = 0;
        (_, _, left, right) = Pairs(w, Endless, Endless + 1).Find(p => p.What == what);
        Assert.Throws<BudgetExceededException>(() => w.Equal(left, right, 200_000));
        AssertNoTrialIsOpen(w);
    }

    [Fact]
    public void Long_equal_arguments_are_still_compared_to_the_end_where_unfolding_is_endless()
    {
        foreach (ulong n in (ulong[])[10, 1_000, 1_100, 5_000, 60_000])
        {
            var w = NewWorld();
            Assert.True(w.Equal(w.App("long", w.Spin(n, w.C("a"))), w.App("long", w.C("a")), 140_000), $"{n} steps");
            AssertNoTrialIsOpen(w);
        }
    }

    [Fact]
    public void A_sum_is_computed_to_the_end_where_nothing_else_shows_it()
    {
        // The numbers are too large for anything that goes up to them one by one.
        const ulong large = 1_000_000_000_000;
        foreach (ulong n in (ulong[])[10, 1_100, 6_000, 50_000])
        {
            var w = NewWorld();
            ExprId sum = w.Add(w.Spin(n, w.Lit(large)), w.Lit(large));
            w.Define("twice", 0, 20, w.Spin(40_000, w.Lit(2 * large)));
            w.Define("other", 0, 20, w.Spin(40_000, w.Lit(2 * large + 1)));
            Assert.True(w.Equal(sum, w.C("twice"), 200_000), $"{n} steps");
            Assert.True(w.Equal(w.C("twice"), sum, 200_000), $"{n} steps, turned round");
            Assert.False(w.Equal(sum, w.C("other"), 200_000), $"{n} steps, unequal");
            AssertNoTrialIsOpen(w);
        }
    }

    [Fact]
    public void What_a_trial_took_in_vain_is_charged()
    {
        var w = NewWorld();
        ExprId a = w.C("a");
        // Unequal: the second route takes 18,000 steps to its end and shows nothing.
        Assert.False(w.Equal(w.App("right", a, w.Spin(9_000, a)), w.App("right", a, w.Spin(9_001, w.C("b"))), TypeChecker.NoLimit));
        Assert.InRange(w.Tc.EarlyStepsSpent, 18_000, 60_000);

        // A short comparison that is needed anyway costs nothing, whatever it says.
        w = NewWorld();
        Assert.True(w.Equal(w.Add(w.Spin(300, w.Lit(3)), w.Lit(4)), w.Spin(5, w.Lit(7)), TypeChecker.NoLimit));
        Assert.Equal(0, w.Tc.EarlyStepsSpent);
    }

    // take : D -> At (use short) -> D is applied to `late`, and then to something of the type
    // At (use proof). The proofs are compared by their types, and that of `proof` takes one judgment
    // within another for each binder. So a trial is given up inside them, with `late` read before.
    [Fact]
    public void A_trial_given_up_keeps_the_latest_constant_read_before_it() => DriverStack.Run(() =>
    {
        int wrong = 0, inside = 0;
        foreach (int binders in (int[])[10, 1_000, 4_000, 4_600, 5_500, 7_000])
        {
            var w = NewWorld();
            ExprId prop = w.A.Sort(LevelArena.Zero), type = w.A.Sort(w.Levels.Literal(1)), d = w.Nat;
            ExprId Arrow(ExprId from, ExprId to) => w.A.Forall(w.N("_"), from, to);
            w.Axiom("P", prop);
            w.Axiom("p", w.C("P"));
            ExprId proved = w.C("P"), proof = w.C("p");
            for (int i = 0; i < binders; i++) (proved, proof) = (Arrow(d, proved), w.Lam(d, proof));
            w.Axiom("short", proved);
            w.Tc.AddDeclaration(ConstantKind.Definition, w.N("use"), [], Arrow(proved, d), w.Lam(proved, w.C("a")));
            w.Axiom("At", Arrow(d, type));
            w.Axiom("x", w.App("At", w.App("use", proof)));
            w.Axiom("take", Arrow(d, Arrow(w.App("At", w.App("use", w.C("short"))), d)));
            w.Define("late", 0, 1, w.C("a"));
            ExprId judged = w.App("take", w.C("late"), w.C("x"));

            // A failed check ends the session, and with it what is known of the proof.
            Assert.Throws<TypeCheckException>(() => w.Define("bad", 0, 1, d));
            w.Tc.MaskProofArguments = false;
            w.Define("wanted", 0, 1, w.App("left", judged, w.C("a")));
            if (w.Tc.SameHeadArgumentsAbandoned > 0) inside++;

            ValueStore store = w.Tc.ValueCheckerForTesting!.StoreForTesting;
            Assert.True(store.TryGetCheckedExpr(judged, out ValueStore.CheckedExprSlot kept));
            if (kept.MaxConstOrder < w.Tc.Environment.Find(w.N("late"))!.Order) wrong++;
        }
        Assert.Equal(0, wrong);
        Assert.InRange(inside, 2, 5);
    });

    [Fact]
    public void Trials_in_vain_end_with_the_allowance()
    {
        var w = NewWorld();
        w.Define("probe", 1, 30, w.App("g", w.V(0)));
        for (uint i = 0; i < 40; i++)
        {
            // Unequal in the end, and neither route is short.
            w.Define("x" + i, 0, 40 + i, w.App("right", w.Lit(i), w.Spin(3_000 + i, w.C("a"))));
            w.Define("y" + i, 0, 40 + i, w.App("right", w.Lit(i), w.Spin(5_000 + i, w.C("b"))));
        }
        long most = 0;
        w.Tc.EarlyArgumentSteps = 20_000;
        w.Tc.ResetFuel();
        for (uint i = 0; i < 40; i++)
        {
            Assert.False(w.Tc.IsDefEq(w.App("probe", w.C("x" + i)), w.App("probe", w.C("y" + i))));
            most = Math.Max(most, w.Tc.EarlyStepsSpent);
            AssertNoTrialIsOpen(w);
        }
        // One trial of each kind can start on the last step left.
        Assert.InRange(most, 1, 20_000 + 32_768 + 3 * 4_096);
    }

    [Fact]
    public void An_exception_out_of_a_trial_leaves_none_open()
    {
        // The ceiling falls into the first route, into the second, or after both.
        for (long steps = 5; steps < 60_000; steps += steps < 1_500 ? 97 : 3_001)
        {
            var w = NewWorld();
            w.Tc.EarlyArgumentSteps = long.MaxValue;
            foreach ((string what, bool equal, ExprId left, ExprId right) in Pairs(w, Endless, 5_000))
            {
                try { Assert.True(w.Equal(left, right, steps) == equal, $"{what}, {steps} steps"); }
                catch (BudgetExceededException) { }
                AssertNoTrialIsOpen(w);
            }
            // The same checker goes on and has kept nothing wrong.
            w.Tc.ResetFuel();
            foreach ((string what, bool equal, ExprId left, ExprId right) in Pairs(w, 7, 9))
                Assert.True(w.Equal(left, right, TypeChecker.NoLimit) == equal, $"{what} after {steps} steps");
        }
    }

    [Fact]
    public void A_trial_that_runs_out_of_stack_is_left_and_the_other_route_answers()
    {
        Exception? failure = null;
        var thread = new Thread(() =>
        {
            try
            {
                var w = NewWorld();
                w.Define("nest0", 1, 50, w.App("g", w.V(0)));
                for (uint i = 1; i <= 900; i++)
                    w.Define("nest" + i, 1, 50 + i, w.App("g", w.App("nest" + (i - 1), w.V(0))));
                ExprId deepA = w.App("nest900", w.C("a")), deepB = w.App("nest900", w.C("b"));
                Assert.True(w.Equal(w.App("left", w.C("a"), deepA), w.App("left", w.C("a"), deepB), TypeChecker.NoLimit));
                AssertNoTrialIsOpen(w);
                foreach ((string what, bool equal, ExprId left, ExprId right) in Pairs(w, 7, 9))
                    Assert.True(w.Equal(left, right, TypeChecker.NoLimit) == equal, what);
                AssertNoTrialIsOpen(w);
            }
            catch (Exception e) { failure = e; }
        }, maxStackSize: 256 * 1024);
        thread.Start();
        thread.Join();
        Assert.Null(failure);
    }

    [Fact]
    public void A_declaration_is_admitted_or_refused_whatever_the_route()
    {
        var w = NewWorld();
        ExprId p = w.A.Forall(w.N("x"), w.Nat, w.A.Sort(LevelArena.Zero));
        w.Axiom("P", p);
        int next = 0;
        foreach ((string what, bool equal, ExprId left, ExprId right) in Pairs(w, 6_000, 2_000))
        {
            string proof = "h" + next++;
            w.Axiom(proof, w.App("P", left));
            void Admit() => w.Tc.AddDeclaration(ConstantKind.Theorem, w.N("t" + next), [], w.App("P", right), w.C(proof));
            if (equal) Admit();
            else Assert.True(Record.Exception(Admit) is TypeCheckException, what);
        }
    }
#endif
}
