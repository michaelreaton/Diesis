// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Reflection;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// A long closed reduction that the value kernel continues in its scratch stores gives the
/// answer it gives without them, whatever the session found before it.
/// </summary>
public sealed class ClosedScratchReductionTests
{
    private sealed class Fixture
    {
        public NameTable Names { get; } = new();
        public LevelArena Levels { get; } = new();
        public ExprArena Arena { get; }
        public Env Env { get; } = new();
        public TypeChecker Tc { get; }
        public TestBuiltins B { get; }
        public NameId EqName { get; }
        public NameId ReflName { get; }
        public NameId EqRecName { get; }
        public LevelId One { get; }

        public Fixture(bool useValueChecker)
        {
            Arena = new ExprArena(Levels);
            Tc = new TypeChecker(Env, Arena) { MotiveUniverse = Names.FromParts("u_motive"), UseValueChecker = useValueChecker };
            B = TestBuiltins.Reserve(Names, Arena, Tc).AddNat().AddBool();
            One = Levels.Literal(1);

            ExprArena a = Arena;
            NameId uName = Names.FromParts("u");
            LevelId u = Levels.Param(uName);
            ExprId sortU = a.Sort(u);
            ExprId prop = a.Sort(LevelArena.Zero);
            EqName = Names.FromParts("Eq");
            ReflName = Names.FromParts("Eq", "refl");
            EqRecName = Names.FromParts("Eq", "rec");
            ExprId eqType = a.Forall(N("α"), sortU,
                a.Forall(N("a"), a.BVar(0), a.Forall(N("b"), a.BVar(1), prop)));
            ExprId reflType = a.Forall(N("α"), sortU,
                a.Forall(N("a"), a.BVar(0),
                    a.App(a.App(a.App(a.Const(EqName, [u]), a.BVar(1)), a.BVar(0)), a.BVar(0))));
            Tc.AddInductive(
                new InductiveDecl(EqName, [uName], eqType, 2, 1, [new ConstructorDecl(ReflName, reflType)]),
                EqRecName);
        }

        public NameId N(string s) => Names.FromParts(s);
        public ExprId C(string s) => Arena.Const(N(s), ReadOnlySpan<LevelId>.Empty);

        public ExprId Eq(ExprId type, ExprId x, ExprId y)
            => Arena.App(Arena.App(Arena.App(Arena.Const(EqName, [One]), type), x), y);

        public ExprId Refl(ExprId type, ExprId x)
            => Arena.App(Arena.App(Arena.Const(ReflName, [One]), type), x);

        /// <summary><c>fun n => Nat.rec (motive := fun _ => Nat) zero (fun _ ih => ih) n</c>.</summary>
        public ExprId CountDownTo(ExprId zero)
        {
            ExprArena a = Arena;
            return a.Lam(N("n"), B.Nat,
                a.App(a.App(a.App(a.App(a.Const(B.NatRec, [One]),
                    a.Lam(N("_"), B.Nat, B.Nat)),
                    zero),
                    a.Lam(N("_"), B.Nat, a.Lam(N("ih"), B.Nat, a.BVar(0)))),
                    a.BVar(0)));
        }
    }

    /// <summary>
    /// <c>g n</c> counts <c>n</c> down and then gives <c>fn 0</c>, which is <c>1</c>. With
    /// <paramref name="unfoldFirst"/> an earlier theorem of the session has the kernel unfold
    /// <c>fn</c> to the function it is, and remember that.
    /// </summary>
    private static string? CheckCountDown(bool useValueChecker, bool unfoldFirst, int count, int sessionBudget = 0)
    {
        var f = new Fixture(useValueChecker);
        if (sessionBudget > 0) f.Tc.ValueSessionBudget = sessionBudget;
        ExprArena a = f.Arena;
        TestBuiltins b = f.B;
        ExprId natToNat = b.Arrow(b.Nat, b.Nat);

        // def fn : Nat → Nat := fun x => Nat.succ x
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("fn"), [], natToNat,
            a.Lam(f.N("x"), b.Nat, b.Succ(a.BVar(0))));
        // def g : Nat → Nat := fun n => Nat.rec (fn 0) (fun _ ih => ih) n
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("g"), [], natToNat,
            f.CountDownTo(a.App(f.C("fn"), a.NatLit(0))));

        if (unfoldFirst)
        {
            // theorem t1 : fn = (fun y => Nat.succ y) := Eq.refl fn
            ExprId lam = a.Lam(f.N("y"), b.Nat, b.Succ(a.BVar(0)));
            f.Tc.AddDeclaration(ConstantKind.Theorem, f.N("t1"), [],
                f.Eq(natToNat, f.C("fn"), lam), f.Refl(natToNat, f.C("fn")));
        }

        // theorem t2 : g count = 1 := Eq.refl 1
        ExprId lhs = a.App(f.C("g"), a.NatLit((ulong)count));
        try
        {
            f.Tc.AddDeclaration(ConstantKind.Theorem, f.N("t2"), [],
                f.Eq(b.Nat, lhs, a.NatLit(1)), f.Refl(b.Nat, a.NatLit(1)));
            return null;
        }
        catch (TypeCheckException e)
        {
            return e.Message;
        }
    }

    /// <summary>
    /// The copy into a scratch store once replaced the head <c>fn</c> of <c>fn 0</c> by the
    /// function <c>fn</c> had been unfolded to, leaving an application of a function that no
    /// rule reduces: the theorem was refused after the earlier one and accepted without it.
    /// </summary>
    [Theory]
    [InlineData(false, false, 3000)]
    [InlineData(false, true, 3000)]
    [InlineData(true, false, 3000)]
    [InlineData(true, true, 10)]
    [InlineData(true, true, 3000)]
    public void A_long_reduction_is_accepted_whether_or_not_its_head_was_unfolded_before(
        bool useValueChecker, bool unfoldFirst, int count)
    {
        Assert.Null(CheckCountDown(useValueChecker, unfoldFirst, count));
    }

    /// <summary>The verdict is the same whether the two theorems share a session or not.</summary>
    [Theory]
    [InlineData(1)]
    [InlineData(131_072)]
    public void A_long_reduction_is_accepted_whatever_the_session_budget(int sessionBudget)
    {
        Assert.Null(CheckCountDown(useValueChecker: true, unfoldFirst: true, count: 3000, sessionBudget));
    }

    /// <summary>
    /// A function read back inside a scratch store keeps its bound variable, when the session
    /// has free variables of its own.
    /// </summary>
    /// <remarks>
    /// <c>step</c> reduces by the K rule of <c>Eq.rec</c>, which asks whether
    /// <c>ap (fun x => x)</c> is <c>Bool.true</c>; that is a closed Boolean, read back to a
    /// term for the old kernel's machine. Reached at the bottom of a long count-down it is
    /// read back from a scratch store, whose locals are numbered from zero again. The readback
    /// once looked a local up among the session's free variables first, by number alone, so
    /// <c>fun x => x</c> went to the machine as <c>fun x => v</c> for a free variable
    /// <c>v</c> of the session, the K rule did not apply, and the reduction stopped on a term
    /// that was not in weak head normal form.
    /// </remarks>
    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void A_function_read_back_in_a_scratch_store_keeps_its_bound_variable(bool useValueChecker)
        => DriverStack.Run(() => CheckBoundVariable(useValueChecker));

    private static void CheckBoundVariable(bool useValueChecker)
    {
        var f = new Fixture(useValueChecker);
        ExprArena a = f.Arena;
        TestBuiltins b = f.B;
        ExprId boolToBool = b.Arrow(b.Bool, b.Bool);
        ExprId tt = a.Const(b.Names.BoolTrue, []);
        ExprId identity = a.Lam(f.N("x"), b.Bool, a.BVar(0));

        // def ap : (Bool → Bool) → Bool := fun h => h Bool.true
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("ap"), [], b.Arrow(boolToBool, b.Bool),
            a.Lam(f.N("h"), boolToBool, a.App(a.BVar(0), tt)));
        ExprId apIdentity = a.App(f.C("ap"), identity);
        // axiom hK : Bool.true = ap (fun x => x)
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("hK"), [], f.Eq(b.Bool, tt, apIdentity), null);
        // def step : Nat → Nat := fun n => Eq.rec (motive := fun _ _ => Nat) n hK
        ExprId motive = a.Lam(f.N("b"), b.Bool, a.Lam(f.N("h"), f.Eq(b.Bool, tt, a.BVar(0)), b.Nat));
        ExprId stepBody = a.App(a.App(a.App(a.App(a.App(a.App(
            a.Const(f.EqRecName, [f.One, f.One]), b.Bool), tt), motive), a.BVar(0)), apIdentity), f.C("hK"));
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("step"), [], b.Arrow(b.Nat, b.Nat),
            a.Lam(f.N("n"), b.Nat, stepBody));
        // def g : Nat → Nat := fun n => Nat.rec (step 1) (fun _ ih => ih) n
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("g"), [], b.Arrow(b.Nat, b.Nat),
            f.CountDownTo(a.App(f.C("step"), a.NatLit(1))));
        // axiom k : Nat → Nat → Nat
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("k"), [], b.BinaryNat, null);

        // A first comparison over free variables, so that the session knows them by number.
        DiscardAllTermCaches(f.Tc);
        ExprId K(ExprId x, ExprId y) => a.App(a.App(f.C("k"), x), y);
        ExprId five = a.NatLit(5), six = a.NatLit(6);
        ExprId left = five, right = six;
        for (int i = 0; i < 6; i++)
        {
            ExprId local = PushLocal(f.Tc, b.Nat);
            left = K(local, left);
            right = K(local, right);
        }

        long directBefore = f.Tc.ValueCheckerDirectCalls;
        Assert.False(f.Tc.IsDefEq(left, right));

        // The same session then reduces the count-down: the bottom of it is reached in a
        // scratch store.
        Assert.Equal(a.NatLit(1), f.Tc.Whnf(a.App(f.C("g"), a.NatLit(3000))));
        if (useValueChecker)
            Assert.Equal(directBefore + 2, f.Tc.ValueCheckerDirectCalls);
        else
            Assert.Equal(0, f.Tc.ValueCheckerDirectCalls);
    }

    /// <summary>
    /// A function whose body names a free variable is not a closed value, though the
    /// environment it captured is empty.
    /// </summary>
    /// <remarks>
    /// The count-down's step is <c>fun _ ih => keep ih v</c> for a free variable <c>v</c>.
    /// Taken for closed, the count-down moved into a scratch store, where the step's body was
    /// evaluated and <c>v</c> became a local of that store: the reduction ended in an internal
    /// error when the value in hand at a copy held that local, and otherwise the local's number
    /// was recorded as <c>v</c>'s among the session's own, so that a bound variable with that
    /// number in the session's store was afterwards read back as <c>v</c>.
    /// </remarks>
    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void A_function_over_a_free_variable_is_not_reduced_as_a_closed_term(bool useValueChecker)
        => DriverStack.Run(() => CheckFreeVariable(useValueChecker));

    private static void CheckFreeVariable(bool useValueChecker)
    {
        var f = new Fixture(useValueChecker);
        ExprArena a = f.Arena;
        TestBuiltins b = f.B;

        // def keep : Nat → Nat → Nat := fun x y => x
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("keep"), [], b.BinaryNat,
            a.Lam(f.N("x"), b.Nat, a.Lam(f.N("y"), b.Nat, a.BVar(1))));

        DiscardAllTermCaches(f.Tc);
        ExprId v = PushLocal(f.Tc, b.Nat);
        ExprId identity = a.Lam(f.N("x"), b.Nat, a.BVar(0));
        ExprId identityAgain = a.Lam(f.N("z"), b.Nat, a.BVar(0));

        long directBefore = f.Tc.ValueCheckerDirectCalls;
        Assert.Equal(identity, f.Tc.Whnf(identity));

        // Nat.rec (motive := fun _ => Nat) 1 (fun _ ih => keep ih v) 3000
        ExprId step = a.Lam(f.N("_"), b.Nat, a.Lam(f.N("ih"), b.Nat,
            a.App(a.App(f.C("keep"), a.BVar(0)), v)));
        ExprId countDown = a.App(a.App(a.App(a.App(a.Const(b.NatRec, [f.One]),
            a.Lam(f.N("_"), b.Nat, b.Nat)), a.NatLit(1)), step), a.NatLit(3000));
        Assert.Equal(a.NatLit(1), f.Tc.Whnf(countDown));

        Assert.Equal(identityAgain, f.Tc.Whnf(identityAgain));
        Assert.Equal(identity, f.Tc.Whnf(identity));
        if (useValueChecker)
            Assert.Equal(directBefore + 4, f.Tc.ValueCheckerDirectCalls);
        else
            Assert.Equal(0, f.Tc.ValueCheckerDirectCalls);
    }

    private static void DiscardAllTermCaches(TypeChecker tc)
    {
        MethodInfo method = typeof(TypeChecker).GetMethod(
            "DiscardAllTermCaches", BindingFlags.Instance | BindingFlags.NonPublic)
            ?? throw new InvalidOperationException("DiscardAllTermCaches method is missing.");
        method.Invoke(tc, null);
    }

    private static ExprId PushLocal(TypeChecker tc, ExprId type)
    {
        MethodInfo method = typeof(TypeChecker).GetMethod(
            "PushLocal", BindingFlags.Instance | BindingFlags.NonPublic)
            ?? throw new InvalidOperationException("PushLocal method is missing.");
        return (ExprId)method.Invoke(tc, [type])!;
    }
}
