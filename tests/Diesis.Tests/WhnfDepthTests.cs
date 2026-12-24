// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// A reduction too deep for the stack is declined by the kernel, not ended by the machine.
/// </summary>
/// <remarks>
/// <see cref="TypeChecker.Whnf"/> loops iteratively but the rules it applies do not: iota reduces
/// the major premise by calling back into it, as do projection and literal folding. So nesting is
/// a property of the term. On the full `Lean` environment that reached 179,316 frames and killed
/// the process, leaving no verdict for any of its 163,396 declarations.
///
/// See F-005 in <c>docs/findings.md</c>.
/// </remarks>
public sealed class WhnfDepthTests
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
            Tc = new TypeChecker(Env, Arena) { UseValueChecker = false };
            Tc.MotiveUniverse = Names.FromParts("u");
        }

        public NameId N(string s) => Names.FromParts(s);
        public NameId Sub(string p, string c) => Names.Str(N(p), c);
        public ExprId Small => Arena.Sort(Levels.Literal(1));
        public ExprId C(string s) => Arena.Const(N(s), ReadOnlySpan<LevelId>.Empty);
        public ExprId C(NameId n) => Arena.Const(n, ReadOnlySpan<LevelId>.Empty);
        public ExprId Arrow(ExprId a, ExprId b) => Arena.Forall(N("_"), a, b);
    }

    /// <summary>Runs a check on a thread with a stack of the given size.</summary>
    private static Exception? OnStackOf(int bytes, Action check)
    {
        Exception? thrown = null;
        var thread = new System.Threading.Thread(
            () =>
            {
                try { check(); }
                catch (Exception ex) { thrown = ex; }
            },
            bytes);
        thread.Start();
        thread.Join();
        return thrown;
    }

    /// <summary>A reduction deeper than the stack reports exhaustion instead of dying.</summary>
    /// <remarks>
    /// Run on a thread with a small stack, so that the real bound is met by a term of modest
    /// size. What matters is that the kernel raises <see cref="BudgetExceededException"/>,
    /// which the driver reports as no verdict, where a stack overflow would end the process:
    /// it cannot be caught, and this test would then take the whole test run down with it.
    ///
    /// Exhaustion is a distinct answer from inequality. Returning false here instead would
    /// manufacture a rejection of a declaration that is perfectly well typed.
    /// </remarks>
    [Fact]
    public void Reduction_deeper_than_the_stack_reports_exhaustion()
    {
        var f = new Fixture();

        // A unary numeral type, and a recursor whose reduction walks it one constructor at a
        // time — each step reducing the major premise, which is what nests.
        f.Tc.AddInductive(
            new InductiveDecl(f.N("M"), [], f.Small, 0, 0,
            [
                new ConstructorDecl(f.Sub("M", "zero"), f.C("M")),
                new ConstructorDecl(f.Sub("M", "succ"), f.Arrow(f.C("M"), f.C("M"))),
            ]),
            f.Sub("M", "rec"));

        // Nesting comes from the MAJOR PREMISE, not from the chain the recursor walks. Whnf's
        // own loop is iterative, so `rec ... (succ (succ ... zero))` does not nest at all — the
        // induction hypothesis lands in an argument, and whnf stops at the head without
        // evaluating arguments. The first draft of this test built exactly that and threw
        // nothing.
        //
        // What nests is a recursor whose major premise is itself a recursor application: iota
        // must reduce the major to expose a constructor, and that call re-enters Whnf. So the
        // term is rec(rec(rec(...(zero)))) and the depth is the nesting of that spine.
        ExprId rec = f.Arena.Const(f.Sub("M", "rec"), [f.Levels.Literal(1)]);
        ExprId motive = f.Arena.Lam(f.N("x"), f.C("M"), f.C("M"));
        ExprId zero = f.C(f.Sub("M", "zero"));
        ExprId ms = f.Arena.Lam(f.N("k"), f.C("M"), f.Arena.Lam(f.N("ih"), f.C("M"), zero));

        ExprId application = zero;
        for (int i = 0; i < 200_000; i++)
            application = f.Arena.App(
                f.Arena.App(f.Arena.App(f.Arena.App(rec, motive), zero), ms), application);

        Exception? ex = OnStackOf(1024 * 1024, () => f.Tc.Whnf(application));

        Assert.IsType<BudgetExceededException>(ex);
        Assert.Contains("stack", ex.Message, StringComparison.OrdinalIgnoreCase);
    }

    /// <summary>A reduction that fits the stack is not disturbed by the guard.</summary>
    /// <remarks>
    /// The must-not side. The same small stack as above, and a nesting it holds comfortably:
    /// a guard that fired here would turn a working declaration into one that quietly goes
    /// unchecked.
    /// </remarks>
    [Fact]
    public void A_reduction_that_fits_the_stack_is_unaffected()
    {
        var f = new Fixture();

        f.Tc.AddInductive(
            new InductiveDecl(f.N("M"), [], f.Small, 0, 0,
            [
                new ConstructorDecl(f.Sub("M", "zero"), f.C("M")),
                new ConstructorDecl(f.Sub("M", "succ"), f.Arrow(f.C("M"), f.C("M"))),
            ]),
            f.Sub("M", "rec"));

        ExprId zero = f.C(f.Sub("M", "zero"));
        ExprId succ = f.C(f.Sub("M", "succ"));
        ExprId rec = f.Arena.Const(f.Sub("M", "rec"), [f.Levels.Literal(1)]);
        ExprId motive = f.Arena.Lam(f.N("x"), f.C("M"), f.C("M"));
        ExprId ms = f.Arena.Lam(f.N("k"), f.C("M"), f.Arena.Lam(f.N("ih"), f.C("M"), zero));

        ExprId application = f.Arena.App(succ, zero);
        for (int i = 0; i < 100; i++)
            application = f.Arena.App(
                f.Arena.App(f.Arena.App(f.Arena.App(rec, motive), zero), ms), application);

        ExprId result = default;
        Exception? ex = OnStackOf(1024 * 1024, () => result = f.Tc.Whnf(application));

        Assert.Null(ex);
        Assert.Equal(zero, result);
    }

    /// <summary>The deepest nesting reached is reported.</summary>
    [Fact]
    public void The_deepest_nesting_reached_is_reported()
    {
        var f = new Fixture();

        Assert.Equal(0, f.Tc.MaxWhnfDepthSeen);

        f.Tc.Whnf(f.Arena.App(f.Arena.Lam(f.N("x"), f.Small, f.Arena.BVar(0)), f.Small));

        Assert.True(f.Tc.MaxWhnfDepthSeen >= 1);
    }
}
