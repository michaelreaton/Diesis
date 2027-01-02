// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// A thread that checks a part of a file makes levels of its own, and these have a mark in their numbers. Terms with
/// them are as good as any. If the thread takes such a level for none, it ends with an error, and the whole file is
/// checked again on one thread: the answer is the same, and the time is not.
/// </summary>
public sealed class LevelsOfAWorkerTests
{
    /// <summary>
    /// <c>flag.{5} = true</c>, where <c>flag.{u}</c> is <c>box.{u+2} (Sort (u+1))</c> and <c>box</c> is always true. No term
    /// that was there before has the level 7. The fast kernel gives this comparison to the other one, which then
    /// writes <c>box.{7}</c> down.
    /// </summary>
    [Theory]
    [InlineData(true, true)]
    [InlineData(true, false)]
    [InlineData(false, true)]
    [InlineData(false, false)]
    public void A_worker_writes_down_a_constant_with_a_level_that_it_made_itself(bool useValueChecker, bool right)
    {
        var names = new NameTable();
        var levels = new LevelArena();
        var a = new ExprArena(levels);
        var env = new Env();
        var tc = new TypeChecker(env, a) { MotiveUniverse = names.FromParts("u_motive"), UseValueChecker = useValueChecker };
        TestBuiltins b = TestBuiltins.Reserve(names, a, tc).AddNat().AddBool();
        NameId N(string s) => names.FromParts(s);
        NameId uName = N("u"), eqName = N("Eq"), reflName = names.FromParts("Eq", "refl");
        LevelId u = levels.Param(uName), one = levels.Literal(1);
        tc.AddInductive(
            new InductiveDecl(eqName, [uName],
                a.Forall(N("α"), a.Sort(u), a.Forall(N("a"), a.BVar(0), a.Forall(N("b"), a.BVar(1), a.Sort(LevelArena.Zero)))),
                2, 1,
                [new ConstructorDecl(reflName, a.Forall(N("α"), a.Sort(u), a.Forall(N("a"), a.BVar(0),
                    a.App(a.App(a.App(a.Const(eqName, [u]), a.BVar(1)), a.BVar(0)), a.BVar(0)))))]),
            names.FromParts("Eq", "rec"));

        ExprId yes = a.Const(b.Names.BoolTrue, []), no = a.Const(b.Names.BoolFalse, []);
        tc.AddDeclaration(ConstantKind.Definition, N("box"), [uName], a.Forall(N("α"), a.Sort(u), b.Bool), a.Lam(N("α"), a.Sort(u), yes));
        LevelId next = levels.Succ(u);
        tc.AddDeclaration(ConstantKind.Definition, N("flag"), [uName], b.Bool, a.App(a.Const(N("box"), [levels.Succ(next)]), a.Sort(next)));
        ExprId said = right ? yes : no;
        ConstantInfo theorem = tc.Register(ConstantKind.Theorem, N("t"), [],
            a.App(a.App(a.App(a.Const(eqName, [one]), b.Bool), a.Const(N("flag"), [levels.Literal(5)])), said),
            a.App(a.App(a.Const(reflName, [one]), b.Bool), said));

        tc.ScheduleRest();
        a.Freeze();
        env.Freeze();
        int before = levels.Count;
        LevelArena own = levels.ForkReusable();
        TypeChecker worker = tc.Fork(a.Fork(own));
        try
        {
            if (right) worker.CheckRegistered(theorem);
            else Assert.Throws<TypeCheckException>(() => worker.CheckRegistered(theorem));
        }
        finally
        {
            worker.FinishFork();
            env.Thaw();
            a.Thaw();
        }
        Assert.Equal(before, levels.Count);
        Assert.True(own.Count > before, "the worker needed no level of its own, and this test says nothing");
    }
}
