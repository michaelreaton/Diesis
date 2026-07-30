using System;
using LeanSharp;
using Xunit;

namespace LeanSharp.Tests;

/// <summary>
/// Reduction depth is bounded by the kernel, not by the machine stack.
/// </summary>
/// <remarks>
/// <see cref="TypeChecker.Whnf"/> loops iteratively but the rules it applies do not: iota reduces
/// the major premise by calling back into it, as do projection and literal folding. So nesting is
/// a property of the term. On the full `Lean` environment that reached 179,316 frames and killed
/// the process — no verdict for any of the 163,396 declarations, which is the one outcome the
/// four-answer protocol has no room for.
///
/// See F-005 in <c>docs/conformance-protocol.md</c>.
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
            Tc = new TypeChecker(Env, Arena);
            Tc.MotiveUniverse = Names.FromParts("u");
        }

        public NameId N(string s) => Names.FromParts(s);
        public NameId Sub(string p, string c) => Names.Str(N(p), c);
        public ExprId Small => Arena.Sort(Levels.Literal(1));
        public ExprId C(string s) => Arena.Const(N(s), ReadOnlySpan<LevelId>.Empty);
        public ExprId C(NameId n) => Arena.Const(n, ReadOnlySpan<LevelId>.Empty);
        public ExprId Arrow(ExprId a, ExprId b) => Arena.Forall(N("_"), a, b);
    }

    /// <summary>A reduction deeper than the limit reports exhaustion instead of dying.</summary>
    /// <remarks>
    /// The limit is lowered rather than building a term deep enough to hit the real one: 65,536
    /// nested reductions would be a slow test of the same proposition. What matters is that the
    /// kernel raises <see cref="BudgetExceededException"/> — which the driver reports as
    /// EXHAUSTED — rather than letting the stack decide.
    ///
    /// Exhaustion is a distinct answer from inequality. Returning false here instead would be the
    /// EXHAUSTED-versus-FALSE conflation the conformance protocol exists to prevent, and would
    /// manufacture a rejection of a declaration that is perfectly well typed.
    /// </remarks>
    [Fact]
    public void Reduction_past_the_depth_limit_reports_exhaustion()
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

        f.Tc.MaxWhnfDepth = 8;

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
        for (int i = 0; i < 200; i++)
            application = f.Arena.App(
                f.Arena.App(f.Arena.App(f.Arena.App(rec, motive), zero), ms), application);

        var ex = Record.Exception(() => f.Tc.Whnf(application));

        Assert.IsType<BudgetExceededException>(ex);
        Assert.Contains("depth", ex.Message, StringComparison.OrdinalIgnoreCase);
    }

    /// <summary>An ordinary reduction is not disturbed by the limit existing.</summary>
    /// <remarks>
    /// The must-not side, and the one that matters for whether the guard is usable. A limit set
    /// too low turns working declarations into EXHAUSTED verdicts, which is worse than the crash
    /// it replaces: a crash is loud, and a spurious EXHAUSTED is a declaration quietly going
    /// unchecked while the run reports success.
    ///
    /// This is not hypothetical. The limit was first set to 4,096 on the assumption that real
    /// proofs nest shallowly, and `Init` then measured a deepest nesting of 2,052 — half of it.
    /// </remarks>
    [Fact]
    public void A_shallow_reduction_is_unaffected_by_the_limit()
    {
        var f = new Fixture();

        f.Tc.AddInductive(
            new InductiveDecl(f.N("M"), [], f.Small, 0, 0,
            [
                new ConstructorDecl(f.Sub("M", "zero"), f.C("M")),
                new ConstructorDecl(f.Sub("M", "succ"), f.Arrow(f.C("M"), f.C("M"))),
            ]),
            f.Sub("M", "rec"));

        f.Tc.MaxWhnfDepth = 64;

        ExprId zero = f.C(f.Sub("M", "zero"));
        ExprId succ = f.C(f.Sub("M", "succ"));
        ExprId rec = f.Arena.Const(f.Sub("M", "rec"), [f.Levels.Literal(1)]);
        ExprId motive = f.Arena.Lam(f.N("x"), f.C("M"), f.C("M"));
        ExprId ms = f.Arena.Lam(f.N("k"), f.C("M"), f.Arena.Lam(f.N("ih"), f.C("M"), zero));

        ExprId application = f.Arena.App(
            f.Arena.App(f.Arena.App(f.Arena.App(rec, motive), zero), ms),
            f.Arena.App(succ, zero));

        Assert.Equal(zero, f.Tc.Whnf(application));
    }

    /// <summary>The deepest nesting reached is reported, so the limit can be set from data.</summary>
    /// <remarks>
    /// Without this the only way to learn the headroom is to exceed it. The number is what caught
    /// the 4,096 guess: `Init` reports 2,052, and a limit at twice the largest observed value is
    /// not a limit, it is a countdown.
    /// </remarks>
    [Fact]
    public void The_deepest_nesting_reached_is_reported()
    {
        var f = new Fixture();

        Assert.Equal(0, f.Tc.MaxWhnfDepthSeen);

        f.Tc.Whnf(f.Arena.App(f.Arena.Lam(f.N("x"), f.Small, f.Arena.BVar(0)), f.Small));

        Assert.True(f.Tc.MaxWhnfDepthSeen >= 1);
        Assert.True(f.Tc.MaxWhnfDepthSeen < f.Tc.MaxWhnfDepth);
    }
}
