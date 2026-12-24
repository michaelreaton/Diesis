// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Linq;
using System.Threading.Tasks;
using Xunit;

namespace Diesis.Tests;

/// <summary>What a fork reads of the levels and universe lists it shares with its parent.</summary>
public sealed class Round35Slot267ForkTests
{
    private static NameId Name(int i) => new(i);

    [Fact]
    public void A_list_is_read_from_the_parent_and_from_the_fork_and_after_a_rollback()
    {
        var levels = new LevelArena();
        var arena = new ExprArena(levels);
        LevelId[] p = [.. Enumerable.Range(1, 40).Select(i => levels.Param(Name(i)))];
        ExprId[] shared = [.. Enumerable.Range(0, 38).Select(i => arena.Const(Name(1), [p[i], p[i + 1]]))];
        arena.Freeze();
        ExprArena fork = arena.Fork(levels.Fork());
        ExprId[] own = [.. Enumerable.Range(0, 38).Select(i => fork.Const(Name(2), [p[i + 1], p[i]]))];
        for (int i = 0; i < 38; i++)
        {
            Assert.Equal([p[i], p[i + 1]], fork.ConstLevels(shared[i]).ToArray());
            Assert.Equal([p[i + 1], p[i]], fork.ConstLevels(own[i]).ToArray());
        }

        // An index of neither is refused, on the fork, on the parent and below zero.
        Assert.Throws<ArgumentOutOfRangeException>(() => fork.LevelList(1_000).Length);
        Assert.Throws<ArgumentOutOfRangeException>(() => fork.LevelList(-1).Length);
        Assert.Throws<ArgumentOutOfRangeException>(() => arena.LevelList((int)fork.ConstLevelsId(own[0])).Length);
        arena.Thaw();

        // A list taken back is gone, and the next one gets its place and its own universes.
        ExprArena.ArenaMark mark = arena.Mark();
        for (int i = 0; i < 38; i++) arena.Const(Name(3), [p[i], p[i], p[i + 1]]);
        int last = (int)arena.ConstLevelsId(arena.Const(Name(3), [p[0], p[0], p[0]]));
        arena.RollbackTo(mark);
        Assert.Throws<ArgumentOutOfRangeException>(() => arena.LevelList(last).Length);
        ExprId next = arena.Const(Name(3), [p[5], p[6], p[7], p[8]]);
        Assert.Equal([p[5], p[6], p[7], p[8]], arena.ConstLevels(next).ToArray());
        for (int i = 0; i < 38; i++) Assert.Equal([p[i], p[i + 1]], arena.ConstLevels(shared[i]).ToArray());
    }

    [Fact]
    public void A_fork_normalizes_the_levels_of_its_parent_as_the_parent_does()
    {
        var random = new Random(35);
        for (int run = 0; run < 40; run++)
        {
            var levels = new LevelArena();
            var made = new System.Collections.Generic.List<LevelId> { LevelArena.Zero };
            for (int i = 1; i < 5; i++) made.Add(levels.Param(Name(i)));
            LevelId Any() => made[random.Next(made.Count)];
            for (int i = 0; i < 60; i++)
                made.Add(random.Next(3) switch { 0 => levels.Succ(Any()), 1 => levels.Max(Any(), Any()), _ => levels.IMax(Any(), Any()) });

            // The parent knows the normal forms of some of them only.
            foreach (LevelId l in made.Where(_ => random.Next(2) == 0).ToArray()) levels.Normalize(l);
            levels.Freeze();
            LevelArena fork = levels.ForkReusable();
            LevelId[] first = [.. made.Select(l => fork.Normalize(l))];
            Assert.Equal(first, made.Select(l => fork.Normalize(l)));
            levels.Thaw();

            // Handed on to the fork of a later round, over a parent that has grown.
            LevelId late = levels.Succ(levels.Param(Name(99)));
            levels.Freeze();
            LevelArena next = levels.ForkReusable(fork);
            Assert.Equal(first, made.Select(l => next.Normalize(l)));
            Assert.Equal(late, next.Normalize(late));
            levels.Thaw();
            for (int i = 0; i < made.Count; i++)
                Assert.True(levels.Equiv(made[i], levels.Normalize(made[i])));
            for (int i = 0; i < made.Count; i++)
                for (int j = 0; j < made.Count; j += 7)
                    Assert.Equal(levels.Normalize(made[i]) == levels.Normalize(made[j]), first[i] == first[j]);
        }
    }

    [Fact]
    public void A_frozen_fork_still_answers_what_its_parent_knows()
    {
        var levels = new LevelArena();
        LevelId l = levels.Max(levels.Param(Name(1)), levels.Succ(levels.Param(Name(1))));
        LevelId normal = levels.Normalize(l);
        levels.Freeze();
        LevelArena fork = levels.Fork();
        fork.Freeze();
        Assert.Equal(normal, fork.Normalize(l));
        Assert.Equal(normal, fork.Normalize(l));
    }

#if DIESIS_V5
    [Fact]
    public void Many_threads_enter_parameter_lists_that_share_a_place_and_none_is_mixed_up()
    {
        // All lists of one length whose first names are 64 apart share a place in the table.
        var names = new NameTable();
        var levels = new LevelArena();
        var arena = new ExprArena(levels);
        var env = new Env();
        var tc = new TypeChecker(env, arena) { UseValueChecker = true };
        tc.ShareFinishedChecks();
        for (int i = 0; i < 4000; i++) names.FromParts("n" + i);
        ExprId type = arena.Sort(levels.Literal(1)), value = arena.Sort(LevelArena.Zero);
        const int Lists = 40;
        var originals = new ConstantInfo[Lists];
        var repeats = new ConstantInfo[Lists];
        ExprId T(int i) => arena.Forall(new NameId(1), arena.Sort(levels.Literal(i + 2)), type);
        ExprId V(int i) => arena.Lam(new NameId(1), arena.Sort(levels.Literal(i + 2)), value);
        for (int i = 0; i < Lists; i++)
            originals[i] = tc.Register(ConstantKind.Definition, new NameId(3000 + i), [new NameId(64 + i * 64)], T(i), V(i));
        for (int i = 0; i < Lists; i++)
            repeats[i] = tc.Register(ConstantKind.Definition, new NameId(3500 + i),
                [new NameId(64 + (i % 2 == 0 ? i : i + 1) * 64)], T(i), V(i));
        tc.ScheduleRest();
        arena.Freeze();
        env.Freeze();
        TypeChecker[] forks = [.. Enumerable.Range(0, 4).Select(_ => tc.Fork(arena.Fork(levels.Fork())))];
        Parallel.For(0, 4, t =>
        {
            for (int i = t; i < Lists; i += 4) forks[t].CheckRegistered(originals[i]);
        });
        TypeChecker last = tc.Fork(arena.Fork(levels.Fork()));
        foreach (ConstantInfo c in repeats) last.CheckRegistered(c);

        // Same parameters: answered. Other parameters: checked.
        Assert.Equal(Lists / 2, last.RepeatedDeclarations);
    }
#endif
}
