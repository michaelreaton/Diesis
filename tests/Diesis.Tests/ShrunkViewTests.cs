// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// Questions asked of a fork, which looks at the environment as of the place of the declaration it
/// checked last. An answer must not come from a constant past that place.
/// </summary>
public class ShrunkViewTests
{
    private readonly NameTable _names = new();
    private readonly LevelArena _levels = new();
    private readonly ExprArena _arena;
    private readonly TypeChecker _tc;

    public ShrunkViewTests()
    {
        _arena = new ExprArena(_levels);
        _tc = new TypeChecker(new Env(), _arena) { MotiveUniverse = N("u") };
    }

    private NameId N(string s) => _names.FromParts(s);

    private ExprId C(string s) => _arena.Const(N(s), ReadOnlySpan<LevelId>.Empty);

    /// <summary>T, a : T, early := a, late := a, last := a, with a fork that may check the last three.
    /// The first of these has these universe parameters.</summary>
    private TypeChecker Fork(NameId[] parameters, out ConstantInfo early, out ConstantInfo last)
    {
        _tc.AddDeclaration(ConstantKind.Axiom, N("T"), [], _arena.Sort(_levels.Literal(1)), null);
        _tc.AddDeclaration(ConstantKind.Axiom, N("a"), [], C("T"), null);
        early = _tc.Register(ConstantKind.Definition, N("early"), parameters, C("T"), C("a"));
        _tc.Register(ConstantKind.Definition, N("late"), [], C("T"), C("a"));
        last = _tc.Register(ConstantKind.Definition, N("last"), [], C("T"), C("a"));
        C("late");
        _tc.ScheduleRest();
        _arena.Freeze();
        _tc.Environment.Freeze();
        return _tc.Fork(_arena.Fork(_levels.Fork()));
    }

    [Theory]
    [InlineData(false, false)]
    [InlineData(false, true)]
    [InlineData(true, false)]
    [InlineData(true, true)]
    public void A_question_does_not_read_past_the_place_of_the_last_check(bool askedBefore, bool refused)
    {
        // A name twice among the parameters is refused before anything is reduced, so that check
        // leaves no trace but the place it was made at.
        TypeChecker fork = Fork(refused ? [N("v"), N("v")] : [], out ConstantInfo early, out ConstantInfo last);
        if (askedBefore)
        {
            fork.CheckRegistered(last);
            Assert.Equal(C("a"), fork.Whnf(C("late")));
        }

        // Without values, or the question would begin a session of its own anyway.
        fork.UseValueChecker = false;
        if (refused) Assert.Throws<TypeCheckException>(() => fork.CheckRegistered(early));
        else fork.CheckRegistered(early);
        fork.UseValueChecker = true;
        Assert.Equal(C("late"), fork.Whnf(C("late")));
    }
}
