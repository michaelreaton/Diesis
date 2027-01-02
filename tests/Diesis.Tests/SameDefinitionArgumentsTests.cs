// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// Two applications of the same definition or theorem have their arguments compared before
/// any other rule of definitional equality is tried.
/// </summary>
/// <remarks>
/// The comparison may only ever add the answer "equal", and only where congruence gives it.
/// Each test below fails under one way of getting that wrong: concluding "different" from
/// unequal arguments, concluding "equal" without comparing them, pairing terms that are not
/// applications of one unfoldable constant to the same number of arguments, comparing the
/// same pair twice, concluding anything from a comparison that was given up, or going on
/// making early comparisons in a declaration that has spent its allowance for them.
/// </remarks>
public abstract class SameDefinitionArgumentsTestsBase(ValueKernelClassGuard guard) : DualKernelTestBase(guard)
{

    protected Fixture NewFixture() => new(UseValueChecker);

    protected sealed class Fixture
    {
        public NameTable Names { get; } = new();
        public LevelArena Levels { get; } = new();
        public ExprArena Arena { get; }
        internal Env Env { get; } = new();
        internal TypeChecker Tc { get; }

        public ExprId D { get; }
        public ExprId A { get; }
        public ExprId B { get; }

        public Fixture(bool useValueChecker)
        {
            Arena = new ExprArena(Levels);
            Tc = new TypeChecker(Env, Arena) { UseValueChecker = useValueChecker };
            Tc.MotiveUniverse = Names.FromParts("u");

            D = Ax("D", Arena.Sort(Levels.Literal(1)));
            A = Ax("a", D);
            B = Ax("b", D);

            // same x := x, at ordinary reducibility.
            Def("same", Pi(D, D), Lam(D, Arena.BVar(0)));

            // first x y := x, reducible: Lean's kernel unfolds two of these without looking at
            // their arguments.
            Def("first", Pi(D, Pi(D, D)), Lam(D, Lam(D, Arena.BVar(1))), ReducibilityKind.Abbrev);

            // always x := a, at ordinary reducibility: equal whatever the argument.
            Def("always", Pi(D, D), Lam(D, A));
        }

        public NameId N(string s) => Names.FromParts(s);
        public ExprId C(string s) => Arena.Const(N(s), ReadOnlySpan<LevelId>.Empty);
        public ExprId Pi(ExprId domain, ExprId body) => Arena.Forall(N("x"), domain, body);
        public ExprId Lam(ExprId domain, ExprId body) => Arena.Lam(N("x"), domain, body);
        public ExprId App(ExprId f, params ExprId[] arguments)
        {
            foreach (ExprId argument in arguments) f = Arena.App(f, argument);
            return f;
        }

        public ExprId Ax(string name, ExprId type)
        {
            Tc.AddDeclaration(ConstantKind.Axiom, N(name), [], type, null);
            return C(name);
        }

        internal ExprId Def(
            string name, ExprId type, ExprId value, ReducibilityKind reducibility = ReducibilityKind.Regular)
        {
            Tc.AddDeclaration(ConstantKind.Definition, N(name), [], type, value, reducibility);
            return C(name);
        }
    }

    [Fact]
    public void Equal_arguments_make_two_applications_equal_before_anything_is_unfolded()
    {
        var f = NewFixture();
        ExprId left = f.App(f.C("first"), f.A, f.App(f.C("same"), f.B));
        ExprId right = f.App(f.C("first"), f.A, f.B);

        long equalBefore = f.Tc.SameHeadArgumentsEqual;
        Assert.True(f.Tc.IsDefEq(left, right));
        Assert.Equal(equalBefore + 1, f.Tc.SameHeadArgumentsEqual);
    }

    [Fact]
    public void Unequal_arguments_conclude_nothing_and_the_usual_rules_still_find_the_terms_equal()
    {
        var f = NewFixture();

        // The second arguments differ, and `first` ignores them.
        ExprId left = f.App(f.C("first"), f.A, f.A);
        ExprId right = f.App(f.C("first"), f.A, f.B);

        long checkedBefore = f.Tc.SameHeadArgumentChecks;
        long equalBefore = f.Tc.SameHeadArgumentsEqual;
        Assert.True(f.Tc.IsDefEq(left, right));
        Assert.Equal(checkedBefore + 1, f.Tc.SameHeadArgumentChecks);
        Assert.Equal(equalBefore, f.Tc.SameHeadArgumentsEqual);
    }

    [Fact]
    public void Applications_to_different_arguments_that_are_different_stay_different()
    {
        var f = NewFixture();
        ExprId left = f.App(f.C("same"), f.A);
        ExprId right = f.App(f.C("same"), f.B);

        Assert.False(f.Tc.IsDefEq(left, right));
        Assert.Equal(0, f.Tc.SameHeadArgumentsEqual);
    }

    [Fact]
    public void Two_proofs_of_different_statements_by_one_theorem_stay_different()
    {
        var f = NewFixture();
        ExprId p = f.Ax("P", f.Pi(f.D, f.Arena.Sort(LevelArena.Zero)));
        ExprId h = f.Ax("h", f.Pi(f.D, f.App(p, f.Arena.BVar(0))));
        f.Tc.AddDeclaration(
            ConstantKind.Theorem, f.N("th"), [],
            f.Pi(f.D, f.App(p, f.Arena.BVar(0))),
            f.Lam(f.D, f.App(h, f.Arena.BVar(0))));

        // P a and P b are different propositions, so their proofs are not interchangeable.
        Assert.False(f.Tc.IsDefEq(f.App(f.C("th"), f.A), f.App(f.C("th"), f.B)));

        // The same proposition, written two ways: equal through the arguments.
        long equalBefore = f.Tc.SameHeadArgumentsEqual;
        Assert.True(f.Tc.IsDefEq(f.App(f.C("th"), f.A), f.App(f.C("th"), f.App(f.C("same"), f.A))));
        Assert.Equal(equalBefore + 1, f.Tc.SameHeadArgumentsEqual);
    }

    [Fact]
    public void The_arguments_of_a_pair_are_compared_once()
    {
        var f = NewFixture();

        // `always` is of ordinary reducibility, so lazy unfolding would compare the arguments
        // of this pair too, had the first comparison not been remembered. A second comparison
        // of a with b would be answered by the cache and counted there.
        ExprId left = f.App(f.C("always"), f.A);
        ExprId right = f.App(f.C("always"), f.B);

        long checkedBefore = f.Tc.SameHeadArgumentChecks;
        long hitsBefore = f.Tc.DefEqCacheHits;
        Assert.True(f.Tc.IsDefEq(left, right));
        Assert.Equal(checkedBefore + 1, f.Tc.SameHeadArgumentChecks);
        Assert.Equal(hitsBefore, f.Tc.DefEqCacheHits);
    }

    [Fact]
    public void A_comparison_that_outlasts_the_allowance_is_given_up_and_the_usual_rules_decide()
    {
        var f = NewFixture();
        f.Tc.EarlyArgumentSteps = 1;

        // Equal, and the arguments are equal too, but finding that takes more than a step.
        ExprId left = f.App(f.C("first"), f.A, f.App(f.C("same"), f.B));
        ExprId right = f.App(f.C("first"), f.A, f.B);

        Assert.True(f.Tc.IsDefEq(left, right));
        Assert.Equal(1, f.Tc.SameHeadArgumentsAbandoned);
        Assert.Equal(0, f.Tc.SameHeadArgumentsEqual);
    }

    [Fact]
    public void Giving_up_does_not_make_different_terms_equal_or_equal_terms_different()
    {
        var f = NewFixture();
        f.Tc.EarlyArgumentSteps = 1;

        ExprId sameA = f.App(f.C("same"), f.App(f.C("same"), f.A));
        ExprId sameB = f.App(f.C("same"), f.App(f.C("same"), f.B));
        ExprId sameA2 = f.App(f.C("same"), f.App(f.C("first"), f.A, f.B));

        Assert.False(f.Tc.IsDefEq(sameA, sameB));
        Assert.True(f.Tc.IsDefEq(sameA, sameA2));
        Assert.Equal(1, f.Tc.SameHeadArgumentsAbandoned);
        Assert.Equal(0, f.Tc.SameHeadArgumentsEqual);
    }

    [Fact]
    public void When_the_allowance_is_spent_no_more_early_comparisons_are_made_in_the_declaration()
    {
        var f = NewFixture();
        f.Tc.EarlyArgumentSteps = 1;

        Assert.True(f.Tc.IsDefEq(
            f.App(f.C("first"), f.A, f.App(f.C("same"), f.B)),
            f.App(f.C("first"), f.A, f.B)));
        Assert.Equal(1, f.Tc.SameHeadArgumentsAbandoned);

        // Another pair that an early comparison would settle: it is settled by the usual
        // rules instead, and nothing more is tried or given up.
        long checkedBefore = f.Tc.SameHeadArgumentChecks;
        Assert.True(f.Tc.IsDefEq(
            f.App(f.C("first"), f.B, f.App(f.C("same"), f.A)),
            f.App(f.C("first"), f.B, f.A)));
        Assert.False(f.Tc.IsDefEq(f.App(f.C("same"), f.A), f.App(f.C("same"), f.B)));
        Assert.Equal(checkedBefore, f.Tc.SameHeadArgumentChecks);
        Assert.Equal(1, f.Tc.SameHeadArgumentsAbandoned);
    }

    [Fact]
    public void A_comparison_that_ends_without_finding_the_arguments_equal_uses_the_allowance_too()
    {
        var f = NewFixture();

        // Compared to the end and not equal: a and b are different.
        Assert.True(f.Tc.IsDefEq(f.App(f.C("first"), f.A, f.A), f.App(f.C("first"), f.A, f.B)));
        Assert.Equal(0, f.Tc.SameHeadArgumentsAbandoned);

        // That took at least one step, so an allowance of one is now spent.
        f.Tc.EarlyArgumentSteps = 1;
        long checkedBefore = f.Tc.SameHeadArgumentChecks;
        Assert.True(f.Tc.IsDefEq(
            f.App(f.C("first"), f.B, f.App(f.C("same"), f.A)),
            f.App(f.C("first"), f.B, f.A)));
        Assert.Equal(checkedBefore, f.Tc.SameHeadArgumentChecks);
    }

    [Fact]
    public void A_comparison_that_finds_the_arguments_equal_uses_none_of_the_allowance()
    {
        var f = NewFixture();
        f.Tc.EarlyArgumentSteps = 1_000;

        Assert.True(f.Tc.IsDefEq(
            f.App(f.C("first"), f.A, f.App(f.C("same"), f.B)),
            f.App(f.C("first"), f.A, f.B)));
        Assert.Equal(1, f.Tc.SameHeadArgumentsEqual);

        // Had that success been charged, an allowance of one would now be spent.
        f.Tc.EarlyArgumentSteps = 1;
        long checkedBefore = f.Tc.SameHeadArgumentChecks;
        f.Tc.IsDefEq(
            f.App(f.C("first"), f.B, f.App(f.C("same"), f.A)),
            f.App(f.C("first"), f.B, f.A));
        Assert.Equal(checkedBefore + 1, f.Tc.SameHeadArgumentChecks);
    }

    [Fact]
    public void The_next_declaration_has_the_whole_allowance_again()
    {
        var f = NewFixture();
        f.Tc.EarlyArgumentSteps = 1;

        Assert.True(f.Tc.IsDefEq(
            f.App(f.C("first"), f.A, f.App(f.C("same"), f.B)),
            f.App(f.C("first"), f.A, f.B)));
        Assert.Equal(1, f.Tc.SameHeadArgumentsAbandoned);

        f.Ax("c", f.D);

        long checkedBefore = f.Tc.SameHeadArgumentChecks;
        Assert.True(f.Tc.IsDefEq(
            f.App(f.C("first"), f.B, f.App(f.C("same"), f.A)),
            f.App(f.C("first"), f.B, f.A)));
        Assert.Equal(checkedBefore + 1, f.Tc.SameHeadArgumentChecks);
        Assert.Equal(2, f.Tc.SameHeadArgumentsAbandoned);
    }

    [Fact]
    public void A_declaration_admitted_with_its_scratch_kept_leaves_the_whole_allowance_too()
    {
        var f = NewFixture();

        // Without the rollback only the admission itself empties the per-declaration memos.
        f.Tc.RollbackScratchPerDeclaration = false;
        f.Tc.EarlyArgumentSteps = 1;

        Assert.True(f.Tc.IsDefEq(
            f.App(f.C("first"), f.A, f.App(f.C("same"), f.B)),
            f.App(f.C("first"), f.A, f.B)));
        Assert.Equal(1, f.Tc.SameHeadArgumentsAbandoned);

        f.Ax("c", f.D);

        long checkedBefore = f.Tc.SameHeadArgumentChecks;
        Assert.True(f.Tc.IsDefEq(
            f.App(f.C("first"), f.B, f.App(f.C("same"), f.A)),
            f.App(f.C("first"), f.B, f.A)));
        Assert.Equal(checkedBefore + 1, f.Tc.SameHeadArgumentChecks);
    }

    [Fact]
    public void A_declaration_that_is_refused_leaves_the_whole_allowance_for_the_next()
    {
        var f = NewFixture();
        f.Tc.EarlyArgumentSteps = 1;

        Assert.True(f.Tc.IsDefEq(
            f.App(f.C("first"), f.A, f.App(f.C("same"), f.B)),
            f.App(f.C("first"), f.A, f.B)));
        Assert.Equal(1, f.Tc.SameHeadArgumentsAbandoned);

        // bad : D := D, and D is a type, not an inhabitant of D. Nothing is admitted, so only
        // the rollback of the refused declaration's scratch empties the memos.
        Assert.Throws<TypeCheckException>(
            () => f.Tc.AddDeclaration(ConstantKind.Definition, f.N("bad"), [], f.D, f.D));

        long checkedBefore = f.Tc.SameHeadArgumentChecks;
        Assert.True(f.Tc.IsDefEq(
            f.App(f.C("first"), f.B, f.App(f.C("same"), f.A)),
            f.App(f.C("first"), f.B, f.A)));
        Assert.Equal(checkedBefore + 1, f.Tc.SameHeadArgumentChecks);
    }

    [Fact]
    public void An_allowance_of_nothing_makes_no_early_comparison_and_changes_no_answer()
    {
        var f = NewFixture();
        f.Tc.EarlyArgumentSteps = 0;

        Assert.True(f.Tc.IsDefEq(
            f.App(f.C("first"), f.A, f.App(f.C("same"), f.B)),
            f.App(f.C("first"), f.A, f.B)));
        Assert.True(f.Tc.IsDefEq(f.App(f.C("first"), f.A, f.A), f.App(f.C("first"), f.A, f.B)));
        Assert.False(f.Tc.IsDefEq(f.App(f.C("same"), f.A), f.App(f.C("same"), f.B)));
        Assert.Equal(0, f.Tc.SameHeadArgumentChecks);
        Assert.Equal(0, f.Tc.SameHeadArgumentsAbandoned);
    }

    [Theory]
    [InlineData(1)]
    [InlineData(2)]
    [InlineData(3)]
    [InlineData(5)]
    [InlineData(8)]
    public void A_comparison_given_up_with_others_running_inside_it_leaves_the_checker_as_it_was(long steps)
    {
        var f = NewFixture();

        // Applications of `first` nested eight deep on both sides, equal only after `same` is
        // unfolded at the bottom: comparisons of arguments start inside one another, and with
        // so few steps the outermost is given up while inner ones are running.
        ExprId left = f.App(f.C("same"), f.B);
        ExprId right = f.B;
        for (int i = 0; i < 8; i++)
        {
            left = f.App(f.C("first"), left, f.A);
            right = f.App(f.C("first"), right, f.A);
        }

        f.Tc.EarlyArgumentSteps = steps;
        Assert.True(f.Tc.IsDefEq(left, right));
        Assert.Equal(1, f.Tc.SameHeadArgumentsAbandoned);

        // With its ordinary allowance the checker compares arguments again and finishes: no
        // deadline of the comparison given up is still in force.
        f.Tc.EarlyArgumentSteps = TypeChecker.DefaultEarlyArgumentSteps;
        long equalBefore = f.Tc.SameHeadArgumentsEqual;
        Assert.True(f.Tc.IsDefEq(
            f.App(f.C("first"), f.B, f.App(f.C("same"), f.A)),
            f.App(f.C("first"), f.B, f.A)));
        Assert.Equal(equalBefore + 1, f.Tc.SameHeadArgumentsEqual);
        Assert.False(f.Tc.IsDefEq(f.App(f.C("same"), f.A), f.App(f.C("same"), f.B)));
    }

    [Fact]
    public void A_comparison_given_up_does_not_stop_lazy_unfolding_comparing_the_same_arguments()
        => DriverStack.Run(CheckLazyUnfolding);

    private void CheckLazyUnfolding()
    {
        var f = NewFixture();

        // costly x := same (same (… x)), two thousand deep, at ordinary reducibility.
        const int depth = 2_000;
        ExprId body = f.Arena.BVar(0);
        for (int i = 0; i < depth; i++) body = f.App(f.C("same"), body);
        f.Def("costly", f.Pi(f.D, f.D), f.Lam(f.D, body));

        f.Tc.EarlyArgumentSteps = 1;
        ExprId left = f.App(f.C("costly"), f.App(f.C("same"), f.B));
        ExprId right = f.App(f.C("costly"), f.B);

        long stepsBefore = f.Tc.FuelBurned;
        Assert.True(f.Tc.IsDefEq(left, right));
        Assert.Equal(1, f.Tc.SameHeadArgumentsAbandoned);

        // Lazy unfolding compared the two arguments, as Lean's does for a definition of
        // ordinary reducibility, and so never unfolded `costly`. Had the pair given up been
        // remembered as one whose arguments differ, it would have unfolded both sides and
        // taken a step for every `same` in them.
        Assert.True(f.Tc.FuelBurned - stepsBefore < depth);
    }

    [Fact]
    public void A_comparison_that_runs_out_of_stack_in_nested_definitions_is_given_up_and_the_usual_rules_decide()
    {
        Exception? failure = null;
        var thread = new System.Threading.Thread(
            () =>
            {
                try
                {
                    var f = NewFixture();
                    f.Tc.EarlyArgumentSteps = long.MaxValue;

                    // Compact AST (depth 1) whose lazy unfolding recurses one IsDefEq frame per
                    // definition inside ArgumentsEqualWithinSteps until stack space runs out
                    // (never overflowing stack during Eval).
                    ExprId fnType = f.Pi(f.D, f.D);
                    ExprId sameC = f.C("same");
                    NameId prev = f.N("same");
                    for (int k = 0; k < 4_000; k++)
                    {
                        NameId next = f.N($"nest_{k}");
                        ExprId prevC = f.Arena.Const(prev, []);
                        ExprId body = f.Lam(f.D, f.App(sameC, f.App(prevC, f.Arena.BVar(0))));
                        f.Tc.AddDeclaration(ConstantKind.Definition, next, [], fnType, body);
                        prev = next;
                    }

                    ExprId deepA = f.App(f.Arena.Const(prev, []), f.A);
                    ExprId deepB = f.App(f.Arena.Const(prev, []), f.B);

                    Assert.True(f.Tc.IsDefEq(
                        f.App(f.C("first"), f.A, deepA),
                        f.App(f.C("first"), f.A, deepB)));
                    Assert.Equal(1, f.Tc.SameHeadArgumentsAbandoned);

                    long equalBefore = f.Tc.SameHeadArgumentsEqual;
                    Assert.True(f.Tc.IsDefEq(
                        f.App(f.C("first"), f.B, f.App(f.C("same"), f.A)),
                        f.App(f.C("first"), f.B, f.A)));
                    Assert.Equal(equalBefore + 1, f.Tc.SameHeadArgumentsEqual);
                }
                catch (Exception e)
                {
                    failure = e;
                }
            },
            maxStackSize: 256 * 1024);
        thread.Start();
        thread.Join();

        Assert.Null(failure);
    }

    [Fact]
    public void A_checking_thread_has_the_allowance_of_the_checker_it_was_forked_from()
    {
        var f = NewFixture();
        f.Tc.EarlyArgumentSteps = 77;
        f.Arena.Freeze();
        f.Env.Freeze();

        TypeChecker fork = f.Tc.Fork(f.Arena.Fork(f.Levels.Clone()));

        Assert.Equal(77, fork.EarlyArgumentSteps);
    }

    [Fact]
    public void Applications_to_different_numbers_of_arguments_are_not_paired()
    {
        var f = NewFixture();
        ExprId one = f.App(f.C("first"), f.A);
        ExprId two = f.App(f.C("first"), f.A, f.B);

        long checkedBefore = f.Tc.SameHeadArgumentChecks;
        Assert.False(f.Tc.IsDefEq(one, two));
        Assert.Equal(checkedBefore, f.Tc.SameHeadArgumentChecks);
    }

    [Fact]
    public void A_head_that_cannot_be_unfolded_is_left_to_the_usual_order()
    {
        var f = NewFixture();
        ExprId g = f.Ax("g", f.Pi(f.D, f.D));

        long checkedBefore = f.Tc.SameHeadArgumentChecks;
        Assert.True(f.Tc.IsDefEq(f.App(g, f.A), f.App(g, f.App(f.C("same"), f.A))));
        Assert.False(f.Tc.IsDefEq(f.App(g, f.A), f.App(g, f.B)));
        Assert.Equal(checkedBefore, f.Tc.SameHeadArgumentChecks);
    }

    [Fact]
    public void The_same_definition_at_different_universe_levels_is_not_paired()
    {
        var f = NewFixture();
        NameId u = f.N("u");
        ExprId sortU = f.Arena.Sort(f.Levels.Param(u));

        // poly.{u} (α : Sort u) (x : D) : D := x
        f.Tc.AddDeclaration(
            ConstantKind.Definition, f.N("poly"), [u],
            f.Pi(sortU, f.Pi(f.D, f.D)),
            f.Lam(sortU, f.Lam(f.D, f.Arena.BVar(0))),
            ReducibilityKind.Abbrev);

        ExprId at1 = f.Arena.Const(f.N("poly"), [f.Levels.Literal(1)]);
        ExprId at2 = f.Arena.Const(f.N("poly"), [f.Levels.Literal(2)]);
        ExprId left = f.App(at1, f.Arena.Sort(LevelArena.Zero), f.A);
        ExprId right = f.App(at2, f.Arena.Sort(f.Levels.Literal(1)), f.A);

        long checkedBefore = f.Tc.SameHeadArgumentChecks;
        Assert.True(f.Tc.IsDefEq(left, right));
        Assert.Equal(checkedBefore, f.Tc.SameHeadArgumentChecks);
    }
}

public sealed class SameDefinitionArgumentsTests(ValueKernelClassGuard guard) : SameDefinitionArgumentsTestsBase(guard)
{
    protected override bool UseValueChecker => true;
}

public sealed class SameDefinitionArgumentsTests_TermKernel(ValueKernelClassGuard guard) : SameDefinitionArgumentsTestsBase(guard)
{
    protected override bool UseValueChecker => false;

    [Fact]
    public void A_comparison_that_runs_out_of_stack_is_given_up_and_the_usual_rules_decide()
    {
        Exception? failure = null;
        var thread = new System.Threading.Thread(
            () =>
            {
                try
                {
                    var f = NewFixture();

                    // No number of steps ends the comparison: only the stack can.
                    f.Tc.EarlyArgumentSteps = long.MaxValue;

                    // same (same (… a)) against same (same (… b)), far deeper than this
                    // thread's stack: comparing them recurses once for each `same`.
                    ExprId deepA = f.A;
                    ExprId deepB = f.B;
                    for (int i = 0; i < 2_000_000; i++)
                    {
                        deepA = f.App(f.C("same"), deepA);
                        deepB = f.App(f.C("same"), deepB);
                    }

                    // `first` throws its second argument away, so the usual order, unfolding
                    // it, never looks at the deep terms.
                    Assert.True(f.Tc.IsDefEq(
                        f.App(f.C("first"), f.A, deepA),
                        f.App(f.C("first"), f.A, deepB)));
                    Assert.Equal(1, f.Tc.SameHeadArgumentsAbandoned);

                    // And the checker is as it was: early comparisons are made again.
                    long equalBefore = f.Tc.SameHeadArgumentsEqual;
                    Assert.True(f.Tc.IsDefEq(
                        f.App(f.C("first"), f.B, f.App(f.C("same"), f.A)),
                        f.App(f.C("first"), f.B, f.A)));
                    Assert.Equal(equalBefore + 1, f.Tc.SameHeadArgumentsEqual);
                }
                catch (Exception e)
                {
                    failure = e;
                }
            },
            maxStackSize: 1024 * 1024);
        thread.Start();
        thread.Join();

        Assert.Null(failure);
    }
}
