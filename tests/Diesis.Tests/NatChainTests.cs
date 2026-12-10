using System;
using System.Globalization;
using System.Numerics;
using Diesis;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// The guard on folding a run of successors into a literal.
/// </summary>
/// <remarks>
/// Folding <c>succ (succ (... zero))</c> is linear in the number of successors, and the fuel
/// budget cannot see the difference between a short run and one that cannot end — it counts
/// steps, and each is one step. See F-004 in <c>docs/conformance-protocol.md</c>.
///
/// The pair of cases here is the whole point: the guard has to stop a run that cannot finish
/// without stopping the ones real declarations need. On `Init` the longest run an accepted
/// declaration walks is 32,768, so the two are far apart — but only because the bound is on the
/// run length. A bound on the numeral's VALUE has no such gap, which is what the third case says.
/// </remarks>
public sealed class NatChainTests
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

            Tc.AddInductive(
                new InductiveDecl(N("Nat"), [], Arena.Sort(Levels.Literal(1)), 0, 0,
                [
                    new ConstructorDecl(Sub("Nat", "zero"), C("Nat")),
                    new ConstructorDecl(Sub("Nat", "succ"),
                        Arena.Forall(N("_"), C("Nat"), C("Nat"))),
                ]),
                Sub("Nat", "rec"));

            // `Nat.add` as an opaque constant with the accelerated implementation bound to it.
            // Folding a successor run into a literal only happens where arithmetic needs both
            // operands as numbers, so without an operation registered nothing ever folds a long
            // run in one go — a comparison walks the two chains in step instead, one IsDefEq
            // frame per successor, which never reaches the guard.
            ExprId natToNat = Arena.Forall(N("_"), C("Nat"), Arena.Forall(N("_"), C("Nat"), C("Nat")));
            Tc.AddDeclaration(ConstantKind.Axiom, N("Nat.add"), [], natToNat, null);
            ExprId wrappedAdd = Arena.Lam(
                N("a"),
                C("Nat"),
                Arena.Lam(
                    N("b"),
                    C("Nat"),
                    Arena.App(Arena.App(C("Nat.add"), Arena.BVar(1)), Arena.BVar(0))));
            Tc.AddDeclaration(ConstantKind.Definition, N("wrappedAdd"), [], natToNat, wrappedAdd);
            ExprId natIdentityType = Arena.Forall(N("_"), C("Nat"), C("Nat"));
            ExprId wrappedNat = Arena.Lam(N("n"), C("Nat"), Arena.BVar(0));
            Tc.AddDeclaration(ConstantKind.Definition, N("wrappedNat"), [], natIdentityType, wrappedNat);
            Tc.AddDeclaration(ConstantKind.Axiom, N("x"), [], C("Nat"), null);

            Tc.SetNatOps(new NatOps
            {
                Zero = Sub("Nat", "zero"),
                Succ = Sub("Nat", "succ"),
                Add = N("Nat.add"),
                BoolTrue = N("Bool.true"),
                BoolFalse = N("Bool.false"),
            });
            Tc.SetLiteralTypes(N("Nat"), N("String"));
        }

        /// <summary><c>Nat.add a b</c>, which forces both operands to fold into numerals.</summary>
        public ExprId Add(ExprId a, ExprId b) => Arena.App(Arena.App(C("Nat.add"), a), b);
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

    /// <summary>A run longer than the cap is left alone rather than walked.</summary>
    /// <remarks>
    /// It leaves the term STUCK, and does not raise. That distinction is the whole value of the
    /// guard: a stuck term is still a term, so a comparison whose two sides are structurally
    /// identical still succeeds without the fold ever happening. Raising instead would abandon a
    /// comparison that never needed it — measured on `Init`, that is the difference between 12
    /// failures and none.
    /// </remarks>
    [Fact]
    public void A_successor_run_past_the_cap_is_left_stuck()
    {
        var f = new Fixture();
        f.Tc.MaxNatChain = 32;

        ExprId stuck = f.Tc.Whnf(f.Add(f.Unary(200), f.Unary(1)));

        Assert.NotEqual(ExprKind.Lit, f.Arena.Kind(stuck));
    }

    /// <summary>A guard that stops short says so, and a run that never meets one does not.</summary>
    /// <remarks>
    /// Declining to reduce can only make two terms look different. An acceptance reached
    /// that way is still an acceptance, but a failure is not a refutation: the comparison
    /// that failed may be one the unfinished reduction would have settled. The count is what
    /// lets whoever reports the verdict tell "rejected" from "not decided".
    /// </remarks>
    [Fact]
    public void A_guard_that_stops_short_is_counted_for_the_declaration()
    {
        var f = new Fixture();
        f.Tc.MaxNatChain = 32;

        f.Tc.ResetFuel();
        f.Tc.Whnf(f.Add(f.Unary(8), f.Unary(1)));
        Assert.Equal(0, f.Tc.ReductionsDeclinedThisDeclaration);

        f.Tc.Whnf(f.Add(f.Unary(200), f.Unary(1)));
        Assert.True(f.Tc.ReductionsDeclinedThisDeclaration > 0);

        f.Tc.ResetFuel();
        Assert.Equal(0, f.Tc.ReductionsDeclinedThisDeclaration);
    }

    /// <summary>Two stuck runs that are the same term still compare equal.</summary>
    /// <remarks>
    /// The reason declining beats raising, stated directly. Neither side can be folded under the
    /// cap, and the comparison succeeds anyway because they are the same term — which is exactly
    /// what rescued the four `Int32`/`Int64` declarations that had exhausted since M3.
    /// </remarks>
    [Fact]
    public void Two_stuck_runs_that_are_identical_still_compare_equal()
    {
        var f = new Fixture();
        f.Tc.MaxNatChain = 32;

        Assert.True(f.Tc.IsDefEq(
            f.Add(f.Unary(200), f.Unary(1)),
            f.Add(f.Unary(200), f.Unary(1))));
    }

    /// <summary>A run within the cap still folds.</summary>
    /// <remarks>
    /// The must-not side, and the one that decides whether the guard is usable. A cap that
    /// stopped everything would pass the case above while turning working declarations into
    /// EXHAUSTED verdicts — which is worse than the cost it saves, because a spurious EXHAUSTED
    /// is a declaration quietly going unchecked while the run reports success.
    /// </remarks>
    [Fact]
    public void A_successor_run_within_the_cap_still_folds()
    {
        var f = new Fixture();
        f.Tc.MaxNatChain = 32;

        Assert.Equal(f.Arena.NatLit(21UL), f.Tc.Whnf(f.Add(f.Unary(20), f.Unary(1))));
    }

    /// <summary>A huge numeral is not itself a problem — only a long run is.</summary>
    /// <remarks>
    /// This is the case that says why the bound is on the run and not on the value, and it is
    /// drawn from a real declaration: `Int64.toBitVec_maxValue` is ACCEPTED on `Init` and expands
    /// 27,670,116,110,564,327,423, which is larger than 2^64. Any cap on the value that stops the
    /// declarations that cannot finish would also reject that one.
    ///
    /// Here a numeral far above the cap is compared against its own successor. One expansion
    /// settles it, so the run length is one and the guard must not fire.
    /// </remarks>
    [Fact]
    public void A_numeral_far_above_the_cap_is_fine_when_the_run_is_short()
    {
        var f = new Fixture();
        f.Tc.MaxNatChain = 32;

        // Larger than ulong.MaxValue, so it is a BigInteger literal — which is the point. The
        // declaration this is drawn from really does expand a numeral above 2^64 and finish.
        BigInteger v = BigInteger.Parse("27670116110564327423", CultureInfo.InvariantCulture);
        ExprId big = f.Arena.NatLit(v);
        ExprId asSucc = f.Arena.App(f.C(f.Sub("Nat", "succ")), f.Arena.NatLit(v - 1));

        Assert.True(f.Tc.IsDefEq(big, asSucc));
    }

    /// <summary>Right-literal additions reassociate definitionally without unary expansion.</summary>
    [Fact]
    public void Symbolic_add_literal_tails_are_combined()
    {
        var f = new Fixture();
        ExprId x = f.C("x");

        Assert.True(f.Tc.IsDefEq(
            f.Add(f.Add(x, f.Arena.NatLit(57_344UL)), f.Arena.NatLit(1UL)),
            f.Add(x, f.Arena.NatLit(57_345UL))));
    }

    /// <summary>The same rule preserves a zero tail inside a large-tail comparison.</summary>
    [Fact]
    public void Symbolic_add_zero_is_absorbed_when_the_large_tail_gate_is_open()
    {
        var f = new Fixture();
        ExprId x = f.C("x");

        Assert.True(f.Tc.IsDefEq(
            f.Add(f.Add(x, f.Arena.NatLit(57_345UL)), f.Arena.NatLit(0UL)),
            f.Add(x, f.Arena.NatLit(57_345UL))));
    }

    /// <summary>Literal-tail normalization is not cancellation or approximate arithmetic.</summary>
    [Fact]
    public void Different_symbolic_add_literal_tails_remain_unequal()
    {
        var f = new Fixture();
        ExprId x = f.C("x");

        Assert.False(f.Tc.IsDefEq(
            f.Add(f.Add(x, f.Arena.NatLit(57_344UL)), f.Arena.NatLit(2UL)),
            f.Add(x, f.Arena.NatLit(57_345UL))));
    }

    /// <summary>The tail accumulator remains exact above the machine-word range.</summary>
    [Fact]
    public void Symbolic_add_literal_tails_use_unbounded_arithmetic()
    {
        var f = new Fixture();
        ExprId x = f.C("x");
        BigInteger huge = BigInteger.Parse(
            "27670116110564327423000000000000000000",
            CultureInfo.InvariantCulture);

        Assert.True(f.Tc.IsDefEq(
            f.Add(f.Add(x, f.Arena.NatLit(huge)), f.Arena.NatLit(9UL)),
            f.Add(x, f.Arena.NatLit(huge + 9))));
    }

    /// <summary>Transparent notation-style wrappers are exposed before normalization.</summary>
    [Fact]
    public void Symbolic_add_literal_tails_are_found_through_a_transparent_wrapper()
    {
        var f = new Fixture();
        ExprId x = f.C("x");

        Assert.True(f.Tc.IsDefEq(
            f.WrappedAdd(f.WrappedAdd(x, f.WrappedNat(57_344)), f.WrappedNat(1)),
            f.WrappedAdd(x, f.WrappedNat(57_345))));
    }

    /// <summary>The default expansion allowance covers the measured Mathlib Char obligation.</summary>
    [Fact]
    public void Default_expansion_allowance_covers_the_measured_mathlib_char_obligation()
    {
        var f = new Fixture();

        Assert.Equal(TypeChecker.DefaultMaxNatExpansions, f.Tc.MaxNatExpansions);
        Assert.True(f.Tc.MaxNatExpansions >= 57_371);
    }
}
