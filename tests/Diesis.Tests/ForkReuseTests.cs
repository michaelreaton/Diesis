// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// A fork takes the storage of a spent fork only when both are forks of the same checker.
/// </summary>
/// <remarks>
/// What a later fork takes from a spent one is not only empty arrays: the value checker goes
/// with it, bound to the environment it was made for. Two checkers over one arena can have
/// different environments under the same names, and a fork of the second that took the
/// storage of a fork of the first went on reading the first's environment: it accepted a
/// theorem a fresh fork of the second refuses.
/// </remarks>
public sealed class ForkReuseTests
{
    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void A_fork_does_not_take_the_storage_of_another_checkers_fork(bool useValueChecker)
    {
        var names = new NameTable();
        var levels = new LevelArena();
        var arena = new ExprArena(levels);
        var firstEnv = new Env();
        var secondEnv = new Env();
        var first = new TypeChecker(firstEnv, arena) { UseValueChecker = useValueChecker };
        var second = new TypeChecker(secondEnv, arena) { UseValueChecker = useValueChecker };
        NameId N(string name) => names.FromParts(name);
        ExprId C(string name) => arena.Const(N(name), []);
        ExprId prop = arena.Sort(LevelArena.Zero);

        // The same names in both, and `h` a proof of P in the first and of Q in the second.
        foreach (TypeChecker tc in (TypeChecker[])[first, second])
        {
            tc.AddDeclaration(ConstantKind.Axiom, N("P"), [], prop, null);
            tc.AddDeclaration(ConstantKind.Axiom, N("Q"), [], prop, null);
            tc.AddDeclaration(ConstantKind.Axiom, N("h"), [], C(ReferenceEquals(tc, first) ? "P" : "Q"), null);
        }
        ConstantInfo holds = first.Register(ConstantKind.Theorem, N("holds"), [], C("P"), C("h"));
        first.ScheduleRest();
        ConstantInfo doesNot = second.Register(ConstantKind.Theorem, N("doesNot"), [], C("P"), C("h"));
        second.ScheduleRest();

        arena.Freeze();
        firstEnv.Freeze();
        LevelArena firstLevels = levels.ForkReusable();
        ExprArena firstArena = arena.Fork(firstLevels);
        TypeChecker ofFirst = first.Fork(firstArena);
        ofFirst.CheckRegistered(holds);
        ofFirst.FinishFork();
        firstEnv.Thaw();
        arena.Thaw();

        arena.Freeze();
        secondEnv.Freeze();
        TypeChecker fresh = second.Fork(arena.Fork(levels.ForkReusable()));
        Assert.Throws<TypeCheckException>(() => fresh.CheckRegistered(doesNot));
        fresh.FinishFork();

        ExprArena secondArena = arena.Fork(levels.ForkReusable(firstLevels), firstArena);
        Assert.Throws<ArgumentException>(() => second.Fork(secondArena, spent: ofFirst));

        // The second checker forks onto the same arena without the other's storage, and its
        // fork answers from its own environment.
        TypeChecker onItsOwn = second.Fork(secondArena);
        Assert.Throws<TypeCheckException>(() => onItsOwn.CheckRegistered(doesNot));
        onItsOwn.FinishFork();
    }
}
