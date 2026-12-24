// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using Diesis.Cli;

namespace Diesis.Tests;

/// <summary>
/// The built-ins a hand-built environment needs, declared as Lean's core library declares them,
/// so that the kernel admits them as the built-ins and computes with them.
/// </summary>
/// <remarks>
/// A test that wants numerals or the kernel's arithmetic reserves the built-ins' names first,
/// exactly as the driver does, and then declares each one it needs. Nothing is bound by name:
/// a declaration that is not the built-in would be rejected here as it is in a file. The
/// structural operations are written as <c>Nat.rec</c> recursions with the defining equations
/// Lean's core library gives them; the well-founded ones (<c>div</c>, <c>mod</c>, <c>gcd</c>,
/// the bitwise operations) come from Lean's own declarations, in <see cref="LeanCorePrelude"/>.
/// </remarks>
internal sealed class TestBuiltins
{
    private readonly ExprArena _a;
    private readonly TypeChecker _tc;

    private TestBuiltins(NameTable names, ExprArena arena, TypeChecker tc)
    {
        _a = arena;
        _tc = tc;
        Names = CheckExport.BuiltinNamesOf(names);
        NatRec = names.FromParts("Nat", "rec");
        BoolRec = names.FromParts("Bool", "rec");
        Underscore = names.FromParts("_");
    }

    /// <summary>The reserved names, as the driver reserves them.</summary>
    public BuiltinNames Names { get; }

    public NameId NatRec { get; }
    public NameId BoolRec { get; }
    private NameId Underscore { get; }

    /// <summary>Reserves the built-ins' names in <paramref name="tc"/>, as the driver does.</summary>
    public static TestBuiltins Reserve(NameTable names, ExprArena arena, TypeChecker tc)
    {
        var builtins = new TestBuiltins(names, arena, tc);
        tc.ReserveBuiltins(builtins.Names);
        return builtins;
    }

    public ExprId Nat => C(Names.Nat);
    public ExprId Bool => C(Names.Bool);
    public ExprId Zero => C(Names.NatZero);
    public ExprId Succ(ExprId n) => _a.App(C(Names.NatSucc), n);
    public ExprId Arrow(ExprId from, ExprId to) => _a.Forall(Underscore, from, to);
    public ExprId BinaryNat => Arrow(Nat, Arrow(Nat, Nat));

    /// <summary><c>Nat</c>, with <c>Nat.zero</c> and <c>Nat.succ</c>, and its recursor <c>Nat.rec</c>.</summary>
    public TestBuiltins AddNat()
    {
        _tc.AddInductive(
            new InductiveDecl(Names.Nat, [], _a.Sort(_a.Levels.Literal(1)), 0, 0,
            [
                new ConstructorDecl(Names.NatZero, Nat),
                new ConstructorDecl(Names.NatSucc, Arrow(Nat, Nat)),
            ]),
            NatRec);
        return this;
    }

    /// <summary><c>Bool</c>, with <c>Bool.false</c> and <c>Bool.true</c> in that order.</summary>
    public TestBuiltins AddBool()
    {
        _tc.AddInductive(
            new InductiveDecl(Names.Bool, [], _a.Sort(_a.Levels.Literal(1)), 0, 0,
            [
                new ConstructorDecl(Names.BoolFalse, Bool),
                new ConstructorDecl(Names.BoolTrue, Bool),
            ]),
            BoolRec);
        return this;
    }

    /// <summary><c>Nat.pred n := Nat.rec 0 (fun m _ => m) n</c>.</summary>
    public TestBuiltins AddPred()
    {
        Define(Names.NatPred, Arrow(Nat, Nat),
            Lam(Nat, RecNat(Nat, Zero, Lam(Nat, Lam(Nat, _a.BVar(1))), _a.BVar(0))));
        return this;
    }

    /// <summary><c>Nat.add x y := Nat.rec x (fun _ ih => succ ih) y</c>.</summary>
    public TestBuiltins AddAdd()
    {
        Define(Names.NatAdd, BinaryNat, AddValue);
        return this;
    }

    /// <summary><c>Nat.sub x y := Nat.rec x (fun _ ih => pred ih) y</c>.</summary>
    public TestBuiltins AddSub()
        => DefineRecursion(Names.NatSub, _a.BVar(1), _a.App(C(Names.NatPred), _a.BVar(0)));

    /// <summary><c>Nat.mul x y := Nat.rec 0 (fun _ ih => add ih x) y</c>.</summary>
    public TestBuiltins AddMul()
        => DefineRecursion(Names.NatMul, Zero, Ap(C(Names.NatAdd), _a.BVar(0), _a.BVar(3)));

    /// <summary><c>Nat.pow x y := Nat.rec 1 (fun _ ih => mul ih x) y</c>.</summary>
    public TestBuiltins AddPow()
        => DefineRecursion(Names.NatPow, Succ(Zero), Ap(C(Names.NatMul), _a.BVar(0), _a.BVar(3)));

    /// <summary>
    /// <c>Nat.beq</c>: true on <c>0 0</c>, false on <c>0 (succ _)</c> and <c>(succ _) 0</c>,
    /// and <c>beq x y</c> on <c>(succ x) (succ y)</c>.
    /// </summary>
    public TestBuiltins AddBeq() => DefineBoolCases(Names.NatBeq, zeroAgainstSucc: C(Names.BoolFalse));

    /// <summary><c>Nat.ble</c>: as <c>Nat.beq</c>, except that <c>ble 0 (succ _)</c> is true.</summary>
    public TestBuiltins AddBle() => DefineBoolCases(Names.NatBle, zeroAgainstSucc: C(Names.BoolTrue));

    /// <summary>
    /// <c>name x y := Nat.rec base (fun _ ih => step) y</c>, where <paramref name="baseCase"/>
    /// sees <c>x</c> as <c>#1</c> and <paramref name="stepCase"/> sees <c>ih</c> as <c>#0</c>
    /// and <c>x</c> as <c>#3</c>.
    /// </summary>
    private TestBuiltins DefineRecursion(NameId name, ExprId baseCase, ExprId stepCase)
    {
        Define(name, BinaryNat, Recursion(baseCase, stepCase));
        return this;
    }

    /// <summary>
    /// <c>fun x y => Nat.rec base (fun _ ih => step) y</c>, where <paramref name="baseCase"/>
    /// sees <c>x</c> as <c>#1</c> and <paramref name="stepCase"/> sees <c>ih</c> as <c>#0</c>
    /// and <c>x</c> as <c>#3</c>.
    /// </summary>
    public ExprId Recursion(ExprId baseCase, ExprId stepCase)
        => Lam(Nat, Lam(Nat, RecNat(Nat, baseCase, Lam(Nat, Lam(Nat, stepCase)), _a.BVar(0))));

    /// <summary>The value <see cref="AddAdd"/> gives <c>Nat.add</c>.</summary>
    public ExprId AddValue => Recursion(_a.BVar(1), Succ(_a.BVar(0)));

    /// <summary>A comparison by recursion on the first argument, then case analysis on the second.</summary>
    private TestBuiltins DefineBoolCases(NameId name, ExprId zeroAgainstSucc)
    {
        ExprId natToBool = Arrow(Nat, Bool);
        // fun m => Nat.rec true (fun _ _ => zeroAgainstSucc) m
        ExprId onZero = Lam(Nat, RecNat(Bool, C(Names.BoolTrue), Lam(Nat, Lam(Bool, zeroAgainstSucc)), _a.BVar(0)));
        // fun _ ih m => Nat.rec false (fun m' _ => ih m') m
        ExprId onSucc = Lam(Nat, Lam(natToBool, Lam(Nat,
            RecNat(Bool, C(Names.BoolFalse), Lam(Nat, Lam(Bool, _a.App(_a.BVar(3), _a.BVar(1)))), _a.BVar(0)))));
        Define(name, Arrow(Nat, natToBool), Lam(Nat, RecNat(natToBool, onZero, onSucc, _a.BVar(0))));
        return this;
    }

    /// <summary><c>Nat.rec (motive := fun _ => result) zero succ major</c>.</summary>
    private ExprId RecNat(ExprId result, ExprId zero, ExprId succ, ExprId major)
        => Ap(_a.Const(NatRec, [_a.Levels.Literal(1)]), Lam(Nat, result), zero, succ, major);

    private void Define(NameId name, ExprId type, ExprId value)
        => _tc.AddDeclaration(ConstantKind.Definition, name, [], type, value);

    private ExprId C(NameId name) => _a.Const(name, ReadOnlySpan<LevelId>.Empty);
    private ExprId Lam(ExprId type, ExprId body) => _a.Lam(Underscore, type, body);

    private ExprId Ap(ExprId f, params ExprId[] args)
    {
        foreach (ExprId arg in args) f = _a.App(f, arg);
        return f;
    }
}
