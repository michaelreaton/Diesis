// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// A closed Boolean certificate <c>f n = b</c> proved by <c>Eq.refl b</c> is accepted exactly
/// when <c>f n</c> reduces to <c>b</c>, whichever evaluator the kernel picks for it.
/// </summary>
/// <remarks>
/// The function is written by hand by recursion, so no built-in arithmetic answers for it:
/// the kernel has to run the recursion to the end.
/// </remarks>
public sealed class ClosedBooleanCertificateTests
{
    [Theory]
    [InlineData(true, 600, true, true)]
    [InlineData(true, 600, false, false)]
    [InlineData(true, 601, true, false)]
    [InlineData(true, 601, false, true)]
    [InlineData(true, 0, true, true)]
    [InlineData(false, 600, true, true)]
    [InlineData(false, 601, true, false)]
    [InlineData(false, 601, false, true)]
    public void A_closed_Boolean_certificate_is_accepted_exactly_when_it_reduces_to_its_claim(
        bool useValueChecker, int n, bool claim, bool accepted)
        => DriverStack.Run(() => Assert.Equal(accepted, Check(useValueChecker, n, claim, twice: false)));

    /// <summary>A second certificate about the same call is decided by the same reduction.</summary>
    [Theory]
    [InlineData(true, 600, true, true)]
    [InlineData(true, 601, true, false)]
    [InlineData(true, 601, false, true)]
    public void A_repeated_closed_Boolean_certificate_keeps_its_verdict(
        bool useValueChecker, int n, bool claim, bool accepted)
        => DriverStack.Run(() => Assert.Equal(accepted, Check(useValueChecker, n, claim, twice: true)));

    [Theory]
    [InlineData(20, true, true)]
    [InlineData(20, false, false)]
    [InlineData(21, true, false)]
    [InlineData(21, false, true)]
    public void A_closed_call_with_two_wrapped_operands_checks_the_selected_result(
        int n, bool claim, bool accepted)
        => DriverStack.Run(() => Assert.Equal(accepted, Check(true, n, claim, twice: true, wrapped: true)));

    private static bool Check(bool useValueChecker, int n, bool claim, bool twice, bool wrapped = false)
    {
        var names = new NameTable();
        var levels = new LevelArena();
        var a = new ExprArena(levels);
        var env = new Env();
        var tc = new TypeChecker(env, a) { MotiveUniverse = names.FromParts("u_motive"), UseValueChecker = useValueChecker };
        TestBuiltins b = TestBuiltins.Reserve(names, a, tc).AddNat().AddBool();
        LevelId one = levels.Literal(1);
        NameId N(string s) => names.FromParts(s);
        ExprId C(string s) => a.Const(N(s), ReadOnlySpan<LevelId>.Empty);

        NameId uName = N("u");
        LevelId u = levels.Param(uName);
        NameId eqName = N("Eq"), reflName = names.FromParts("Eq", "refl");
        ExprId prop = a.Sort(LevelArena.Zero);
        tc.AddInductive(
            new InductiveDecl(eqName, [uName],
                a.Forall(N("α"), a.Sort(u), a.Forall(N("a"), a.BVar(0), a.Forall(N("b"), a.BVar(1), prop))),
                2, 1,
                [new ConstructorDecl(reflName, a.Forall(N("α"), a.Sort(u), a.Forall(N("a"), a.BVar(0),
                    a.App(a.App(a.App(a.Const(eqName, [u]), a.BVar(1)), a.BVar(0)), a.BVar(0)))))]),
            names.FromParts("Eq", "rec"));

        ExprId tt = a.Const(b.Names.BoolTrue, []), ff = a.Const(b.Names.BoolFalse, []);
        // def not : Bool → Bool := fun x => Bool.rec (motive := fun _ => Bool) true false x
        tc.AddDeclaration(ConstantKind.Definition, N("not"), [], b.Arrow(b.Bool, b.Bool),
            a.Lam(N("x"), b.Bool, a.App(a.App(a.App(a.App(a.Const(b.BoolRec, [one]),
                a.Lam(N("_"), b.Bool, b.Bool)), tt), ff), a.BVar(0))));
        // def even : Nat → Bool := fun n => Nat.rec (motive := fun _ => Bool) true (fun _ ih => not ih) n
        tc.AddDeclaration(ConstantKind.Definition, N("even"), [], b.Arrow(b.Nat, b.Bool),
            a.Lam(N("n"), b.Nat, a.App(a.App(a.App(a.App(a.Const(b.NatRec, [one]),
                a.Lam(N("_"), b.Nat, b.Bool)), tt),
                a.Lam(N("_"), b.Nat, a.Lam(N("ih"), b.Bool, a.App(C("not"), a.BVar(0))))),
                a.BVar(0))));

        ExprId value = claim ? tt : ff;
        ExprId call = a.App(C("even"), a.NatLit((ulong)n));
        if (wrapped)
        {
            // first Bool (even n) (even (n + 1)) must ignore the opposite result.
            tc.AddDeclaration(ConstantKind.Definition, N("first"), [],
                b.Arrow(a.Sort(one), b.Arrow(b.Bool, b.Arrow(b.Bool, b.Bool))),
                a.Lam(N("α"), a.Sort(one), a.Lam(N("x"), b.Bool, a.Lam(N("y"), b.Bool, a.BVar(1)))));
            ExprId opposite = a.App(C("even"), a.NatLit((ulong)n + 1));
            call = a.App(a.App(a.App(C("first"), b.Bool), call), opposite);
        }
        ExprId statement = a.App(a.App(a.App(a.Const(eqName, [one]), b.Bool), call), value);
        ExprId proof = a.App(a.App(a.Const(reflName, [one]), b.Bool), value);
        try
        {
            tc.AddDeclaration(ConstantKind.Theorem, N("t1"), [], statement, proof);
            if (twice) tc.AddDeclaration(ConstantKind.Theorem, N("t2"), [], statement, proof);
            return true;
        }
        catch (TypeCheckException)
        {
            return false;
        }
    }
}
