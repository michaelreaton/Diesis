// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Globalization;
using System.Numerics;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// Numerals written with <c>Nat.succ</c>, and numerals compared with successors.
/// </summary>
/// <remarks>
/// As in Lean's kernel, <c>Whnf</c> turns <c>Nat.succ n</c> into a literal when <c>n</c> reduces
/// to a numeral, and a comparison takes one successor off each side at a time, a literal counting
/// as a successor (<c>is_def_eq_offset</c>). Neither has a limit: the work is bounded by the
/// numeral, and the recursion by the stack. See F-004 in <c>docs/findings.md</c> for the limits
/// these replaced.
/// </remarks>
public abstract class NatSuccessorTestsBase(ValueKernelClassGuard guard) : DualKernelTestBase(guard)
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

            // `Nat` and `Nat.add` as Lean's core library declares them, so that the kernel admits
            // them as the built-ins and computes on numerals with its own arithmetic.
            TestBuiltins.Reserve(Names, Arena, Tc).AddNat().AddAdd();
            ExprId natToNat = Arena.Forall(N("_"), C("Nat"), Arena.Forall(N("_"), C("Nat"), C("Nat")));
            ExprId wrappedAdd = Arena.Lam(
                N("a"),
                C("Nat"),
                Arena.Lam(
                    N("b"),
                    C("Nat"),
                    Arena.App(Arena.App(C(NatAdd), Arena.BVar(1)), Arena.BVar(0))));
            Tc.AddDeclaration(ConstantKind.Definition, N("wrappedAdd"), [], natToNat, wrappedAdd);
            ExprId natIdentityType = Arena.Forall(N("_"), C("Nat"), C("Nat"));
            ExprId wrappedNat = Arena.Lam(N("n"), C("Nat"), Arena.BVar(0));
            Tc.AddDeclaration(ConstantKind.Definition, N("wrappedNat"), [], natIdentityType, wrappedNat);
            Tc.AddDeclaration(ConstantKind.Axiom, N("x"), [], C("Nat"), null);
        }

        /// <summary><c>Nat.add a b</c>, which forces both operands to fold into numerals.</summary>
        public ExprId Add(ExprId a, ExprId b) => Arena.App(Arena.App(C(NatAdd), a), b);
        public NameId NatAdd => Sub("Nat", "add");
        public ExprId WrappedAdd(ExprId a, ExprId b) => Arena.App(Arena.App(C("wrappedAdd"), a), b);
        public ExprId WrappedNat(BigInteger value) => Arena.App(C("wrappedNat"), Arena.NatLit(value));

        public NameId N(string s) => Names.FromParts(s);
        public NameId Sub(string p, string c) => Names.Str(N(p), c);
        public ExprId C(string s) => Arena.Const(N(s), ReadOnlySpan<LevelId>.Empty);
        public ExprId C(NameId n) => Arena.Const(n, ReadOnlySpan<LevelId>.Empty);

        /// <summary>The unary form of a number, built one constructor at a time.</summary>
        public ExprId Unary(int n)
        {
            ExprId e = C(Sub("Nat", "zero"));
            ExprId succ = C(Sub("Nat", "succ"));
            for (int i = 0; i < n; i++) e = Arena.App(succ, e);
            return e;
        }
    }

    /// <summary>A long run of successors folds into a literal, with no limit on its length.</summary>
    [Fact]
    public void A_long_successor_run_folds_into_a_literal()
    {
        var f = NewFixture();

        Assert.Equal(f.Arena.NatLit(201UL), f.Tc.Whnf(f.Add(f.Unary(200), f.Unary(1))));
    }

    /// <summary><c>Nat.succ</c> of a numeral is the next numeral in weak head normal form.</summary>
    [Fact]
    public void Successor_of_a_numeral_folds_in_whnf()
    {
        var f = NewFixture();
        ExprId succ = f.C(f.Sub("Nat", "succ"));

        Assert.Equal(f.Arena.NatLit(5UL), f.Tc.Whnf(f.Arena.App(succ, f.Arena.NatLit(4UL))));
        Assert.Equal(f.Arena.NatLit(3UL), f.Tc.Whnf(f.Unary(3)));
        Assert.Equal(f.Arena.NatLit(1UL), f.Tc.Whnf(f.Arena.App(succ, f.WrappedNat(0))));
    }

    /// <summary>A successor of something that is not a numeral is already a normal form.</summary>
    [Fact]
    public void Successor_of_an_opaque_term_stays_a_successor()
    {
        var f = NewFixture();
        ExprId succX = f.Arena.App(f.C(f.Sub("Nat", "succ")), f.C("x"));

        Assert.Equal(succX, f.Tc.Whnf(succX));
    }

    /// <summary>Two identical terms are equal without either being computed.</summary>
    [Fact]
    public void Two_identical_runs_compare_equal()
    {
        var f = NewFixture();

        Assert.True(f.Tc.IsDefEq(
            f.Add(f.Unary(200), f.Unary(1)),
            f.Add(f.Unary(200), f.Unary(1))));
    }

    /// <summary>A run within reach still folds to the right value.</summary>
    [Fact]
    public void A_short_successor_run_folds()
    {
        var f = NewFixture();

        Assert.Equal(f.Arena.NatLit(21UL), f.Tc.Whnf(f.Add(f.Unary(20), f.Unary(1))));
    }

    /// <summary>A numeral above 2^64 is compared with its successor form in one step.</summary>
    /// <remarks>
    /// Drawn from a real declaration: `Int64.toBitVec_maxValue` in `Init` meets a numeral larger
    /// than 2^64 written as a successor. The offset rule takes one off each side and compares
    /// the two predecessors, which are the same literal.
    /// </remarks>
    [Fact]
    public void A_numeral_above_two_to_the_64_meets_its_successor_form()
    {
        var f = NewFixture();

        BigInteger v = BigInteger.Parse("27670116110564327423", CultureInfo.InvariantCulture);
        ExprId big = f.Arena.NatLit(v);
        ExprId asSucc = f.Arena.App(f.C(f.Sub("Nat", "succ")), f.Arena.NatLit(v - 1));

        Assert.True(f.Tc.IsDefEq(big, asSucc));
        Assert.True(f.Tc.IsDefEq(asSucc, big));
    }

    /// <summary>Successors are taken off both sides, a literal counting as one.</summary>
    [Fact]
    public void Offsets_compare_successors_and_literals()
    {
        var f = NewFixture();
        ExprId succ = f.C(f.Sub("Nat", "succ"));
        ExprId x = f.C("x");

        Assert.True(f.Tc.IsDefEq(f.Arena.NatLit(5UL), f.Unary(5)));
        Assert.True(f.Tc.IsDefEq(f.Arena.NatLit(0UL), f.C(f.Sub("Nat", "zero"))));
        Assert.True(f.Tc.IsDefEq(
            f.Arena.App(succ, f.Arena.App(succ, x)),
            f.Arena.App(succ, f.Arena.App(succ, x))));

        Assert.False(f.Tc.IsDefEq(f.Arena.NatLit(5UL), f.Unary(4)));
        Assert.False(f.Tc.IsDefEq(f.Arena.App(succ, x), f.Arena.NatLit(0UL)));
        Assert.False(f.Tc.IsDefEq(f.Arena.App(succ, x), f.C(f.Sub("Nat", "zero"))));
        Assert.False(f.Tc.IsDefEq(f.Arena.App(succ, x), f.Arena.NatLit(3UL)));
    }

    /// <summary>Adding one agrees with successor in both directions.</summary>
    [Fact]
    public void A_sum_with_a_positive_numeral_meets_a_successor()
    {
        var f = NewFixture();
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("y"), [], f.C("Nat"), null);
        ExprId succ = f.C(f.Sub("Nat", "succ"));
        ExprId x = f.C("x");
        ExprId y = f.C("y");
        ExprId One(ExprId e) => f.Arena.App(succ, e);

        Assert.True(f.Tc.IsDefEq(f.Add(x, f.Arena.NatLit(1UL)), One(x)));
        Assert.True(f.Tc.IsDefEq(One(x), f.Add(x, f.Arena.NatLit(1UL))));
        Assert.True(f.Tc.IsDefEq(f.Add(x, f.Arena.NatLit(2UL)), One(One(x))));
        Assert.True(f.Tc.IsDefEq(f.Add(x, f.Arena.NatLit(2UL)), One(f.Add(x, f.Arena.NatLit(1UL)))));
        Assert.True(f.Tc.IsDefEq(One(f.Add(x, f.Arena.NatLit(1UL))), f.Add(x, f.Arena.NatLit(2UL))));
        Assert.True(f.Tc.IsDefEq(f.WrappedAdd(x, f.Arena.NatLit(3UL)), One(One(One(x)))));
        Assert.True(f.Tc.IsDefEq(f.Add(x, One(y)), One(f.Add(x, y))));
        Assert.True(f.Tc.IsDefEq(One(f.Add(x, y)), f.Add(x, One(y))));

        Assert.False(f.Tc.IsDefEq(f.Add(x, f.Arena.NatLit(1UL)), One(y)));
        Assert.False(f.Tc.IsDefEq(f.Add(x, f.Arena.NatLit(2UL)), One(x)));
        Assert.False(f.Tc.IsDefEq(One(x), f.Add(x, f.Arena.NatLit(2UL))));
        Assert.False(f.Tc.IsDefEq(f.Add(x, f.Arena.NatLit(1UL)), x));
        Assert.False(f.Tc.IsDefEq(f.Add(x, One(y)), One(x)));
        Assert.False(f.Tc.IsDefEq(f.Add(x, One(y)), One(f.Add(y, x))));
        Assert.False(f.Tc.IsDefEq(f.Add(x, f.Arena.NatLit(1UL)), f.Arena.NatLit(0UL)));
        Assert.False(f.Tc.IsDefEq(f.Add(x, f.Arena.NatLit(1UL)), f.Arena.NatLit(5UL)));
    }

#if DIESIS_V5
    [Fact]
    public void Adding_a_computed_one_is_a_successor_but_adding_two_is_not()
    {
        var f = NewFixture();
        ExprId x = f.C("x");
        ExprId succX = f.Arena.App(f.C(f.Sub("Nat", "succ")), x);
        ExprId one = f.Arena.NatLit(1UL);
        ExprId sumOne = f.Add(x, f.Add(f.Arena.NatLit(0UL), one));
        ExprId sumTwo = f.Add(x, f.Add(one, one));
        Assert.False(f.Tc.IsDefEq(sumTwo, succX));
        Assert.False(f.Tc.IsDefEq(succX, sumTwo));
        Assert.True(f.Tc.IsDefEq(succX, sumOne));
        Assert.True(f.Tc.IsDefEq(sumOne, succX));
    }

    /// <summary>Other numerals retain the ordinary unfolding rules.</summary>
    [Fact]
    public void A_sum_with_a_large_numeral_still_meets_its_successor_form()
    {
        if (!UseValueChecker) return;
        var f = NewFixture();
        ExprId succ = f.C(f.Sub("Nat", "succ"));
        ExprId x = f.C("x");

        DriverStack.Run(() =>
        {
            Assert.True(f.Tc.IsDefEq(
                f.Add(x, f.Arena.NatLit(500UL)),
                f.Arena.App(succ, f.Add(x, f.Arena.NatLit(499UL)))));
            Assert.False(f.Tc.IsDefEq(
                f.Add(x, f.Arena.NatLit(500UL)),
                f.Arena.App(succ, f.Add(x, f.Arena.NatLit(498UL)))));
        });
    }
#endif

    /// <summary>Different literal tails on an opaque sum are different terms.</summary>
    /// <remarks>
    /// <c>(x + 57344) + 2</c> is <c>x + 57346</c>, not <c>x + 57345</c>: with <c>x</c> opaque, no
    /// arithmetic on numerals applies, and they must not be found equal. <c>Nat.add</c> is Lean's
    /// here, so the comparison unfolds it, and folding the successors it produces recurses once
    /// per successor, as Lean's <c>whnf</c> does; it runs on a thread with the stack the driver
    /// gives the checker.
    /// </remarks>
    [Fact]
    public void Different_literal_tails_on_an_opaque_sum_are_unequal()
    {
        var f = NewFixture();
        ExprId x = f.C("x");

        DriverStack.Run(() => Assert.False(f.Tc.IsDefEq(
            f.Add(f.Add(x, f.Arena.NatLit(57_344UL)), f.Arena.NatLit(2UL)),
            f.Add(x, f.Arena.NatLit(57_345UL)))));
    }
}

public sealed class NatSuccessorTests(ValueKernelClassGuard guard) : NatSuccessorTestsBase(guard)
{
    protected override bool UseValueChecker => true;
}

public sealed class NatSuccessorTests_TermKernel(ValueKernelClassGuard guard) : NatSuccessorTestsBase(guard)
{
    protected override bool UseValueChecker => false;
}
