// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// What the value kernel keeps from one registered declaration to the next on the checker
/// that admits does not outlive a rollback of that checker's arena.
/// </summary>
/// <remarks>
/// The kept answers are keyed by term ids, and a rollback hands ids out again. A fork may
/// keep its session across rollbacks of its own arena, because the terms it keys by are in
/// the frozen arena it was forked from. The checker that admits also checks registered
/// declarations as of their place, between rounds, on the arena that rolls back: it was once
/// taken for a fork because it limits what is visible the same way.
/// </remarks>
public sealed class RegisteredCheckSessionTests
{
    [Fact]
    public void The_checker_that_admits_starts_a_new_session_after_its_arena_rolls_back()
    {
        var names = new NameTable();
        var levels = new LevelArena();
        var arena = new ExprArena(levels);
        var env = new Env();
        var tc = new TypeChecker(env, arena) { MotiveUniverse = names.FromParts("u"), UseValueChecker = true };

        ExprId type0 = arena.Sort(levels.Literal(1));
        NameId tName = names.FromParts("T");
        ExprId t = arena.Const(tName, ReadOnlySpan<LevelId>.Empty);
        ConstantInfo family = tc.Register(ConstantKind.Axiom, tName, [], type0, null);
        ConstantInfo a = tc.Register(ConstantKind.Axiom, names.FromParts("a"), [], t, null);
        ConstantInfo b = tc.Register(ConstantKind.Axiom, names.FromParts("b"), [], t, null);
        ConstantInfo c = tc.Register(ConstantKind.Axiom, names.FromParts("c"), [], t, null);
        tc.ScheduleRest();

        tc.CheckRegistered(family);
        long continued = tc.DeclarationsContinuingARun;
        long runs = tc.RunsOfDeclarations;

        // The arena as it was: the session goes on.
        tc.CheckRegistered(a);
        Assert.Equal(continued + 1, tc.DeclarationsContinuingARun);
        Assert.Equal(runs, tc.RunsOfDeclarations);

        // A rollback in between: a new session.
        int epoch = arena.Epoch;
        arena.RollbackTo(arena.Mark());
        Assert.Equal(epoch + 1, arena.Epoch);
        tc.CheckRegistered(b);
        Assert.Equal(continued + 1, tc.DeclarationsContinuingARun);
        Assert.Equal(runs + 1, tc.RunsOfDeclarations);

        tc.CheckRegistered(c);
        Assert.Equal(continued + 2, tc.DeclarationsContinuingARun);
    }
}
