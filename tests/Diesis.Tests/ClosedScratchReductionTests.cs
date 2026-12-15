using System;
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
            Tc = new TypeChecker(Env, Arena) { MotiveUniverse = Names.FromParts("u"), UseValueChecker = useValueChecker };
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
}
