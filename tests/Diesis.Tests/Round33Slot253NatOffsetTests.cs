// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Globalization;
using System.Numerics;
#if DIESIS_V5
using System.Reflection;
#endif
using Diesis.Cli;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// Sums of a variable and a numeral, on Lean's own declarations of <c>Nat</c>. The Arena's
/// <c>nat-lit-offset</c> states <c>x + 2^64 = (x + (2^64 - 1)) + 1</c>, which must not take a step
/// for every successor. Every comparison here has a ceiling on its steps, never on time, and the
/// same ceiling whatever the size of the numeral.
/// </summary>
public abstract class Round33Slot253NatOffsetTestsBase(ValueKernelClassGuard guard) : DualKernelTestBase(guard)
{
    private const long Ceiling = 2_000;

    private static readonly BigInteger TwoTo64 = BigInteger.One << 64;

    /// <summary>Around the change from a machine word to a big integer, and well away from it.</summary>
    private static readonly BigInteger[] Sizes =
        [4, 5, 300, 5000, BigInteger.One << 32, TwoTo64 - 1, TwoTo64, TwoTo64 + 1, TwoTo64 + 2, BigInteger.One << 200];

    /// <summary>Terms over the variables <c>x</c> (index 1) and <c>y</c> (index 0).</summary>
    private sealed class Lean
    {
        private readonly LeanCorePrelude _core;
        private readonly ExprArena _a;
        private int _next;

        internal Lean(bool useValueChecker)
        {
            _core = LeanCorePrelude.Load(useValueChecker);
            _a = _core.Arena;
            Names = CheckExport.BuiltinNamesOf(_core.Names);
            // The same recursion under a name the kernel gives no meaning to.
            Tc.AddDeclaration(ConstantKind.Definition, N("plus"), [],
                Arrow(Nat, Arrow(Nat, Nat)), _core.Env.Find(Names.NatAdd)!.Value!.Value);
        }

        internal TypeChecker Tc => _core.Tc;
        internal BuiltinNames Names { get; }
        internal ExprId Nat => C(Names.Nat);
        internal ExprId Zero => C(Names.NatZero);
        internal ExprId X => _a.BVar(1);
        internal ExprId Y => _a.BVar(0);

        internal NameId N(params string[] parts) => _core.Names.FromParts(parts);
        internal ExprId C(NameId name, params LevelId[] levels) => _a.Const(name, levels);
        internal ExprId Ap(ExprId f, params ExprId[] args)
        {
            foreach (ExprId arg in args) f = _a.App(f, arg);
            return f;
        }
        internal ExprId Arrow(ExprId from, ExprId to) => _a.Forall(N("_"), from, to);

        internal ExprId Lit(BigInteger n) => _a.NatLit(n);
        /// <summary><c>(n : Nat)</c> as it is elaborated, by way of <c>OfNat</c>.</summary>
        internal ExprId Of(BigInteger n)
            => Ap(C(N("OfNat", "ofNat"), LevelArena.Zero), Nat, Lit(n), Ap(C(N("instOfNatNat")), Lit(n)));
        internal ExprId Succ(ExprId n) => Ap(C(Names.NatSucc), n);
        internal ExprId Pred(ExprId n) => Ap(C(Names.NatPred), n);
        internal ExprId Add(ExprId a, ExprId b) => Ap(C(Names.NatAdd), a, b);
        internal ExprId Sub(ExprId a, ExprId b) => Ap(C(Names.NatSub), a, b);
        internal ExprId Mul(ExprId a, ExprId b) => Ap(C(Names.NatMul), a, b);
        internal ExprId Plus(ExprId a, ExprId b) => Ap(C(N("plus")), a, b);
        /// <summary><c>a + b</c> as it is elaborated, by way of <c>HAdd</c> and <c>Add</c>.</summary>
        internal ExprId HAdd(ExprId a, ExprId b) => Ap(
            C(N("HAdd", "hAdd"), LevelArena.Zero, LevelArena.Zero, LevelArena.Zero), Nat, Nat, Nat,
            Ap(C(N("instHAdd"), LevelArena.Zero), Nat, C(N("instAddNat"))), a, b);

        /// <summary><c>a + b</c> where the instance is <c>plus</c>.</summary>
        internal ExprId HPlus(ExprId a, ExprId b) => Ap(
            C(N("HAdd", "hAdd"), LevelArena.Zero, LevelArena.Zero, LevelArena.Zero), Nat, Nat, Nat,
            Ap(C(N("HAdd", "mk"), LevelArena.Zero, LevelArena.Zero, LevelArena.Zero), Nat, Nat, Nat, C(N("plus"))), a, b);

        /// <summary><c>Nat.rec first (fun _ ih => succ ih) count</c>, or with two successors a step.</summary>
        internal ExprId Rec(ExprId first, ExprId count, bool twice)
        {
            ExprId step = twice ? Succ(Succ(_a.BVar(0))) : Succ(_a.BVar(0));
            return Ap(C(N("Nat", "rec"), _core.Levels.Literal(1)), _a.Lam(N("_"), Nat, Nat), first,
                _a.Lam(N("_"), Nat, _a.Lam(N("ih"), Nat, step)), count);
        }

        /// <summary>A definition that is one such recursor call.</summary>
        internal ExprId Loop(ExprId first, ExprId count)
        {
            if (_core.Env.Find(N("loop")) is null)
                Tc.AddDeclaration(ConstantKind.Definition, N("loop"), [], Arrow(Nat, Arrow(Nat, Nat)),
                    Under(Rec(X, Y, twice: false)));
            return Ap(C(N("loop")), first, count);
        }

        /// <summary><c>fun x y => body</c>.</summary>
        internal ExprId Under(ExprId body) => _a.Lam(N("x"), Nat, _a.Lam(N("y"), Nat, body));

        /// <summary>Compares under the two binders, as one declaration of its own, within the ceiling.</summary>
        internal bool Equal(ExprId left, ExprId right)
        {
            Tc.FuelPerDeclaration = Ceiling;
            Tc.ResetFuel();
            try { return Tc.IsDefEq(Under(left), Under(right)); }
            finally
            {
                Tc.FuelPerDeclaration = TypeChecker.NoLimit;
                Tc.ResetFuel();
            }
        }

        /// <summary>Admits <c>theorem (x y : Nat) : left = right := rfl</c>, within the ceiling.</summary>
        internal void Prove(ExprId left, ExprId right)
        {
            LevelId one = _core.Levels.Literal(1);
            ExprId type = Ap(C(N("Eq"), one), Nat, left, right);
            ExprId proof = Ap(C(N("Eq", "refl"), one), Nat, left);
            Tc.FuelPerDeclaration = Ceiling;
            try
            {
                Tc.AddDeclaration(ConstantKind.Theorem, N("t" + (_next++).ToString(CultureInfo.InvariantCulture)), [],
                    _a.Forall(N("x"), Nat, _a.Forall(N("y"), Nat, type)), Under(proof));
            }
            finally { Tc.FuelPerDeclaration = TypeChecker.NoLimit; }
        }
    }

    private void Each(Func<Lean, BigInteger, (ExprId, ExprId)[]> pairs, bool equal)
    {
        var f = new Lean(UseValueChecker);
        foreach (BigInteger n in Sizes)
        {
            (ExprId, ExprId)[] all = pairs(f, n);
            for (int i = 0; i < all.Length; i++)
            {
                (ExprId l, ExprId r) = all[i];
                Assert.True(f.Equal(l, r) == equal, $"pair {i} at {n}");
                Assert.True(f.Equal(r, l) == equal, $"pair {i} at {n}, sides exchanged");
            }
        }
    }

    [Fact]
    public void The_arena_theorem_is_admitted()
    {
        var f = new Lean(UseValueChecker);
        foreach (BigInteger n in Sizes)
        {
            f.Prove(f.HAdd(f.X, f.Of(n)), f.HAdd(f.HAdd(f.X, f.Of(n - 1)), f.Of(1)));
            f.Prove(f.HAdd(f.HAdd(f.X, f.Of(n - 1)), f.Of(1)), f.HAdd(f.X, f.Of(n)));
        }
    }

    [Fact]
    public void A_false_offset_is_not_admitted()
    {
        var f = new Lean(UseValueChecker);
        foreach (BigInteger n in Sizes)
        {
            Assert.IsNotType<BudgetExceededException>(Record.Exception(
                () => f.Prove(f.HAdd(f.X, f.Of(n)), f.HAdd(f.HAdd(f.X, f.Of(n - 2)), f.Of(1)))) ?? new BudgetExceededException("admitted"));
        }
    }

    [Fact]
    public void Equal_offsets_meet_in_every_form()
        => Each((f, n) =>
        [
            (f.Add(f.X, f.Lit(n)), f.Add(f.Add(f.X, f.Lit(n - 1)), f.Lit(1))),
            (f.HAdd(f.X, f.Of(n)), f.Add(f.Add(f.X, f.Lit(n - 1)), f.Lit(1))),
            (f.Add(f.X, f.Lit(n)), f.HAdd(f.HAdd(f.X, f.Of(n - 1)), f.Of(1))),
            (f.Add(f.X, f.Lit(n)), f.Succ(f.Add(f.X, f.Lit(n - 1)))),
            (f.HAdd(f.X, f.Of(n)), f.Succ(f.HAdd(f.X, f.Of(n - 1)))),
            (f.Add(f.X, f.Lit(n)), f.Succ(f.Succ(f.Add(f.X, f.Lit(n - 2))))),
            (f.HAdd(f.X, f.Of(n)), f.HAdd(f.HAdd(f.X, f.Of(n - 2)), f.Of(2))),
            (f.HAdd(f.X, f.Of(n)), f.HAdd(f.HAdd(f.X, f.Of(n / 2)), f.Of(n - n / 2))),
            (f.HAdd(f.X, f.Of(n)), f.HAdd(f.HAdd(f.X, f.Of(1)), f.Of(n - 1))),
            (f.HAdd(f.HAdd(f.X, f.Of(n)), f.Of(5)), f.HAdd(f.HAdd(f.X, f.Of(5)), f.Of(n))),
            (f.HAdd(f.HAdd(f.HAdd(f.X, f.Of(n)), f.Of(3)), f.Of(4)), f.HAdd(f.X, f.Of(n + 7))),
            (f.HAdd(f.Succ(f.X), f.Of(n)), f.Succ(f.HAdd(f.X, f.Of(n)))),
            (f.HAdd(f.X, f.Succ(f.Of(n - 1))), f.HAdd(f.X, f.Of(n))),
            (f.HAdd(f.HAdd(f.X, f.Y), f.Of(n)), f.HAdd(f.HAdd(f.HAdd(f.X, f.Y), f.Of(n - 1)), f.Of(1))),
            (f.HAdd(f.X, f.HAdd(f.Of(1), f.Of(n - 1))), f.HAdd(f.X, f.Of(n))),
        ], equal: true);

    [Fact]
    public void Zero_and_closed_bases_keep_their_value()
        => Each((f, n) =>
        [
            (f.HAdd(f.HAdd(f.X, f.Of(n)), f.Of(0)), f.HAdd(f.X, f.Of(n))),
            (f.HAdd(f.HAdd(f.X, f.Zero), f.Of(n)), f.Succ(f.HAdd(f.X, f.Of(n - 1)))),
            (f.HAdd(f.X, f.Of(0)), f.X),
            (f.HAdd(f.Of(7), f.Of(n)), f.HAdd(f.HAdd(f.Of(7), f.Of(n - 1)), f.Of(1))),
            (f.HAdd(f.Zero, f.Of(n)), f.Succ(f.Of(n - 1))),
            (f.HAdd(f.Of(7), f.Of(n)), f.Of(n + 7)),
        ], equal: true);

    [Fact]
    public void Unequal_offsets_are_refused()
        => Each((f, n) =>
        [
            (f.HAdd(f.X, f.Of(n)), f.HAdd(f.HAdd(f.X, f.Of(n - 2)), f.Of(1))),
            (f.HAdd(f.X, f.Of(n)), f.HAdd(f.HAdd(f.X, f.Of(n)), f.Of(1))),
            (f.HAdd(f.X, f.Of(n)), f.HAdd(f.X, f.Of(n - 1))),
            (f.HAdd(f.X, f.Of(n)), f.Succ(f.HAdd(f.X, f.Of(n - 2)))),
            (f.HAdd(f.X, f.Of(n)), f.HAdd(f.HAdd(f.Y, f.Of(n - 1)), f.Of(1))),
            (f.HAdd(f.X, f.Of(n)), f.HAdd(f.Y, f.Of(n))),
            (f.HAdd(f.X, f.Of(n)), f.X),
            (f.HAdd(f.X, f.Of(n)), f.Y),
            (f.HAdd(f.X, f.Of(n)), f.Of(0)),
            (f.HAdd(f.X, f.Of(n)), f.Zero),
            (f.HAdd(f.X, f.Of(n)), f.HAdd(f.X, f.Of(0))),
            (f.HAdd(f.X, f.Of(n)), f.Of(n - 1)),
            (f.HAdd(f.X, f.Of(n)), f.Of(n)),
            (f.HAdd(f.X, f.Of(n)), f.Of(2 * n)),
            (f.HAdd(f.Of(n), f.X), f.HAdd(f.X, f.Of(n))),
            (f.HAdd(f.Of(7), f.Of(n)), f.HAdd(f.HAdd(f.Of(7), f.Of(n - 2)), f.Of(1))),
        ], equal: false);

    /// <summary>The sums of the binder just entered and of one further out.</summary>
    [Fact]
    public void Offsets_of_different_variables_stay_apart()
        => Each((f, n) =>
        [
            (f.HAdd(f.HAdd(f.X, f.Of(n)), f.Y), f.HAdd(f.HAdd(f.X, f.Of(n - 1)), f.Y)),
            (f.HAdd(f.HAdd(f.X, f.Y), f.Of(n)), f.HAdd(f.HAdd(f.Y, f.X), f.Of(n))),
        ], equal: false);

    /// <summary>Other operations with a variable, where one unfolding shows the answer.</summary>
    [Fact]
    public void One_unfolding_of_a_product_or_a_difference_is_enough()
        => Each((f, n) =>
        [
            (f.Mul(f.X, f.Lit(n)), f.Add(f.Mul(f.X, f.Lit(n - 1)), f.X)),
            (f.Sub(f.X, f.Lit(n)), f.Pred(f.Sub(f.X, f.Lit(n - 1)))),
        ], equal: true);

    /// <summary>
    /// A recursion that is not a built-in. Nothing takes several successors off at once here:
    /// the call and the recursor it stands for have to be seen as one.
    /// </summary>
    [Fact]
    public void A_recursion_of_ones_own_unfolds_once()
        => Each((f, n) =>
        [
            (f.Plus(f.X, f.Lit(n)), f.Plus(f.Plus(f.X, f.Lit(n - 1)), f.Lit(1))),
            (f.Plus(f.X, f.Lit(n)), f.Succ(f.Plus(f.X, f.Lit(n - 1)))),
            (f.HPlus(f.X, f.Of(n)), f.HPlus(f.HPlus(f.X, f.Of(n - 1)), f.Of(1))),
            (f.HPlus(f.X, f.Of(n)), f.Succ(f.HPlus(f.X, f.Of(n - 1)))),
            (f.HPlus(f.X, f.Of(n)), f.HPlus(f.HPlus(f.X, f.Of(n - 2)), f.Of(2))),
        ], equal: true);

    /// <summary>
    /// The same as theorems. Checking one compares whole statements first, and what that leaves
    /// behind decides which of the two names a recursive result goes by.
    /// </summary>
    [Fact]
    public void Theorems_about_a_recursion_of_ones_own_are_admitted()
    {
        foreach (BigInteger n in new[] { 300, TwoTo64, TwoTo64 + 1 })
        {
            foreach (bool exchanged in new[] { false, true })
            {
                var f = new Lean(UseValueChecker);
                (ExprId, ExprId)[] all =
                [
                    (f.Plus(f.X, f.Lit(n)), f.Plus(f.Plus(f.X, f.Lit(n - 1)), f.Lit(1))),
                    (f.HPlus(f.X, f.Of(n)), f.HPlus(f.HPlus(f.X, f.Of(n - 1)), f.Of(1))),
                    (f.HPlus(f.X, f.Of(n)), f.HPlus(f.HPlus(f.X, f.Of(n - 2)), f.Of(2))),
                    (f.HPlus(f.X, f.Of(n)), f.Succ(f.HPlus(f.X, f.Of(n - 1)))),
                ];
                foreach ((ExprId l, ExprId r) in all)
                {
                    if (exchanged) f.Prove(r, l);
                    else f.Prove(l, r);
                }
            }
        }
    }

    /// <summary>
    /// A call against the recursor it stands for, where only the very recursor call that one
    /// unfolding gives may count as the same.
    /// </summary>
    [Fact]
    public void A_call_equals_only_the_recursor_it_unfolds_to() => CompareCallsWithRecursors(_ => { });

    /// <param name="prepare">Runs on each checker after its first comparison.</param>
    protected void CompareCallsWithRecursors(Action<TypeChecker> prepare)
    {
        // Each pair alone, so that the call has not been unfolded, and then all in one session.
        for (int only = 0; only < 7; only++) Compare(Start(), only);
        Lean f = Start();
        for (int round = 0; round < 2; round++)
            for (int pair = 0; pair < 7; pair++) Compare(f, pair);

        Lean Start()
        {
            var lean = new Lean(UseValueChecker);
            Assert.False(lean.Equal(lean.X, lean.Y));
            prepare(lean.Tc);
            return lean;
        }

        static void Compare(Lean f, int pair)
        {
            ExprId call = f.Loop(f.X, f.Y);
            (ExprId other, bool equal) = pair switch
            {
                0 => (f.Rec(f.X, f.Y, twice: false), true),
                1 => (f.Rec(f.X, f.X, twice: false), false),
                2 => (f.Rec(f.Y, f.Y, twice: false), false),
                3 => (f.Rec(f.Y, f.X, twice: false), false),
                4 => (f.Rec(f.X, f.Y, twice: true), false),
                5 => (f.Rec(f.X, f.Succ(f.Y), twice: false), false),
                _ => (f.Rec(f.Zero, f.Y, twice: false), false),
            };
            Assert.True(f.Equal(call, other) == equal, $"pair {pair}");
            Assert.True(f.Equal(other, call) == equal, $"pair {pair}, sides exchanged");
        }
    }

    // ---- random sums against a normal form of their own ------------------

    /// <summary>
    /// The normal form of a sum by the two rules of <c>Nat.add</c> alone: successors on
    /// nothing, on a variable, or on a sum whose second operand is stuck.
    /// </summary>
    private readonly record struct Normal(string Base, int Successors);

    private static (ExprId Term, Normal Form) RandomSum(Lean f, Random random, int depth)
    {
        switch (depth == 0 ? random.Next(4) : random.Next(9))
        {
            case 0: return (f.X, new Normal("x", 0));
            case 1: return (f.Y, new Normal("y", 0));
            case 2:
                int n = random.Next(4);
                return (random.Next(2) == 0 ? f.Lit(n) : f.Of(n), new Normal("", n));
            case 3: return (f.Zero, new Normal("", 0));
            case 4:
                (ExprId inner, Normal form) = RandomSum(f, random, depth - 1);
                return (f.Succ(inner), form with { Successors = form.Successors + 1 });
            default:
                (ExprId a, Normal left) = RandomSum(f, random, depth - 1);
                (ExprId b, Normal right) = random.Next(3) == 0
                    ? RandomSum(f, random, depth - 1) : (f.Lit(depth), new Normal("", depth));
                Normal sum = right.Base.Length == 0
                    ? left with { Successors = left.Successors + right.Successors }
                    : new Normal($"({left.Base}+{left.Successors}+{right.Base})", right.Successors);
                return (random.Next(2) == 0 ? f.Add(a, b) : f.HAdd(a, b), sum);
        }
    }

    [Theory]
    [InlineData(1)]
    [InlineData(2)]
    [InlineData(3)]
    public void Random_sums_are_equal_exactly_when_their_normal_forms_are(int seed)
    {
        var f = new Lean(UseValueChecker);
        var random = new Random(seed);
        var seen = new Dictionary<Normal, ExprId>();
        int equal = 0, different = 0;
        for (int i = 0; i < 400; i++)
        {
            (ExprId left, Normal leftForm) = RandomSum(f, random, 4);
            (ExprId right, Normal rightForm) = RandomSum(f, random, 4);
            Assert.True(f.Equal(left, right) == (leftForm == rightForm), $"{i}: {leftForm} and {rightForm}");
            different += leftForm == rightForm ? 0 : 1;
            // Two terms that came out the same some time apart, and their neighbours.
            if (seen.TryGetValue(leftForm, out ExprId earlier) && earlier != left)
            {
                equal++;
                Assert.True(f.Equal(left, earlier), $"{i}: {leftForm}");
                Assert.False(f.Equal(f.Succ(left), earlier), $"{i}: {leftForm} and one more");
                Assert.False(f.Equal(left, f.Add(earlier, f.Lit(2))), $"{i}: {leftForm} and two more");
            }
            seen[leftForm] = left;
        }
        Assert.True(equal > 50 && different > 50, $"{equal} equal, {different} different");
    }
}

public sealed class Round33Slot253NatOffsetTests(ValueKernelClassGuard guard) : Round33Slot253NatOffsetTestsBase(guard)
{
    protected override bool UseValueChecker => true;

#if DIESIS_V5
    /// <summary>The same deep inside nested chains of projections, where no further one is followed.</summary>
    [Fact]
    public void A_call_equals_only_its_recursor_past_the_last_chain_followed()
        => CompareCallsWithRecursors(tc =>
        {
            // Comparisons asked from outside a declaration run in a checker of their own.
            object checker = typeof(TypeChecker).GetField("_directChecker", BindingFlags.Instance | BindingFlags.NonPublic)!.GetValue(tc)!;
            typeof(ValueChecker).GetField("_followDepth", BindingFlags.Instance | BindingFlags.NonPublic)!.SetValue(checker, 1_000);
        });
#endif
}

public sealed class Round33Slot253NatOffsetTests_TermKernel(ValueKernelClassGuard guard) : Round33Slot253NatOffsetTestsBase(guard)
{
    protected override bool UseValueChecker => false;
}
