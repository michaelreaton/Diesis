// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// The successor of a level is remembered, and instantiation looks at the stack only where it
/// goes deeper. Neither may change a level, whichever arena is asked and in what order.
/// </summary>
public sealed class Round33LevelTests
{
    [Fact]
    public void A_level_has_one_successor_in_every_arena()
    {
        var lv = new LevelArena();
        LevelId u = lv.Param(new NameId(1));
        LevelId up = lv.Succ(u);
        Assert.Equal((LevelKind.Succ, u), (lv.Kind(up), lv.ChildA(up)));
        Assert.Equal(up, lv.Succ(u));
        Assert.NotEqual(up, lv.Succ(up));

        // The parent knows no successor of v yet. Each arena then makes its own, at one id.
        LevelId v = lv.Param(new NameId(2));
        LevelArena copy = lv.Clone();
        lv.Freeze();
        LevelArena fork = lv.Fork(), reusable = lv.ForkReusable();
        foreach (LevelArena arena in new[] { copy, fork, reusable })
        {
            Assert.Equal(up, arena.Succ(u));
            LevelId other = arena.Max(u, v), next = arena.Succ(v);
            Assert.Equal((LevelKind.Succ, v), (arena.Kind(next), arena.ChildA(next)));
            Assert.Equal(next, arena.Succ(v));
            Assert.Equal((LevelKind.Succ, other), (arena.Kind(arena.Succ(other)), arena.ChildA(arena.Succ(other))));
            Assert.Equal(arena.Succ(arena.Succ(v)), arena.Succ(next));
        }
        lv.Thaw();
        // What the others made at the same ids is nothing to the first arena.
        LevelId w = lv.Param(new NameId(3));
        Assert.Equal((LevelKind.Succ, w), (lv.Kind(lv.Succ(w)), lv.ChildA(lv.Succ(w))));
        Assert.Equal((LevelKind.Succ, v), (lv.Kind(lv.Succ(v)), lv.ChildA(lv.Succ(v))));
    }

    [Fact]
    public void A_later_fork_keeps_the_successors_of_the_one_before_it_only_while_they_are_its_own()
    {
        var lv = new LevelArena();
        LevelId u = lv.Param(new NameId(1)), v = lv.Param(new NameId(2));
        lv.Freeze();
        LevelArena first = lv.ForkReusable();
        LevelId next = first.Succ(u);
        lv.Thaw();
        LevelId w = lv.Param(new NameId(3));
        lv.Freeze();
        LevelArena second = lv.ForkReusable(first);
        Assert.Equal(next, second.Succ(u));
        LevelId third = second.Succ(w);
        Assert.Equal((LevelKind.Succ, w), (second.Kind(third), second.ChildA(third)));
        Assert.NotEqual(next, second.Succ(v));

        // Now the parent makes the same level, at an id of its own.
        lv.Thaw();
        LevelId parents = lv.Succ(u);
        Assert.NotEqual(next, parents);
        lv.Freeze();
        LevelArena last = lv.ForkReusable(second);
        Assert.Equal(parents, last.Succ(u));
        Assert.Equal((LevelKind.Succ, v), (last.Kind(last.Succ(v)), last.ChildA(last.Succ(v))));
    }

    [Fact]
    public void A_level_of_another_arena_has_no_successor_here()
    {
        var lv = new LevelArena();
        lv.Succ(LevelArena.Zero);
        Assert.Throws<ArgumentOutOfRangeException>(() => lv.Succ(new LevelId(lv.Count)));
        Assert.Throws<ArgumentOutOfRangeException>(() => lv.Succ(new LevelId(-1)));
        Assert.Throws<ArgumentOutOfRangeException>(() => lv.Succ(new LevelId(int.MaxValue)));
        lv.Freeze();
        LevelArena fork = lv.Fork();
        Assert.Throws<ArgumentOutOfRangeException>(() => fork.Succ(new LevelId(fork.Count)));
    }

    [Fact]
    public void Successors_survive_growth_and_a_frozen_arena_still_answers()
    {
        var lv = new LevelArena();
        var known = new List<(LevelId Level, LevelId Next)>();
        for (int i = 0; i < 2000; i++)
        {
            LevelId p = lv.Param(new NameId(i));
            known.Add((p, lv.Succ(p)));
        }
        LevelId fresh = lv.Param(new NameId(5000));
        lv.Freeze();
        foreach ((LevelId level, LevelId next) in known)
        {
            Assert.Equal(next, lv.Succ(level));
            Assert.Equal((LevelKind.Succ, level), (lv.Kind(next), lv.ChildA(next)));
        }
        Assert.Throws<InvalidOperationException>(() => lv.Succ(fresh));
    }

    // Against a plain model: a level is a function of the parameters.
    [Theory]
    [InlineData(1, false)]
    [InlineData(2, true)]
    public void Instantiating_a_level_is_instantiating_its_value(int seed, bool counted)
    {
        var random = new Random(seed);
        var lv = new LevelArena();
        NameId[] names = [new(1), new(2), new(3)];
        var pool = new List<LevelId> { LevelArena.Zero };
        foreach (NameId n in names) pool.Add(lv.Param(n));
        pool.Add(lv.Param(new NameId(9)));
        for (int i = 0; i < 400; i++)
        {
            LevelId a = pool[random.Next(pool.Count)], b = pool[random.Next(pool.Count)];
            pool.Add(random.Next(3) switch { 0 => lv.Succ(a), 1 => lv.Max(a, b), _ => lv.IMax(a, b) });
        }

        long Value(LevelId l, Func<int, long> of) => lv.Kind(l) switch
        {
            LevelKind.Zero => 0,
            LevelKind.Succ => Value(lv.ChildA(l), of) + 1,
            LevelKind.Max => Math.Max(Value(lv.ChildA(l), of), Value(lv.ChildB(l), of)),
            LevelKind.IMax => Value(lv.ChildB(l), of) is var right && right == 0 ? 0 : Math.Max(Value(lv.ChildA(l), of), right),
            _ => of(lv.ParamName(l).Value),
        };

        for (int round = 0; round < 400; round++)
        {
            // Small levels only, since the model walks them as trees.
            LevelId l = pool[random.Next(60)];
            LevelId[] args = [pool[random.Next(20)], pool[random.Next(20)], pool[random.Next(20)]];
            if (counted) lv.Normalize(l, static () => { });
            LevelId got = lv.InstantiateParams(l, names, args);
            long[] outer = [random.Next(3), random.Next(3), random.Next(3), random.Next(3)];
            long Outer(int name) => outer[name == 9 ? 3 : name - 1];
            Assert.Equal(Value(l, n => n == 9 ? outer[3] : Value(args[n - 1], Outer)), Value(got, Outer));
        }
    }

    // One level inside the other far beyond the stack: refused, and the arena still works.
    [Fact]
    public void A_level_too_deep_for_the_stack_is_refused()
    {
        var lv = new LevelArena();
        NameId u = new(1);
        LevelId param = lv.Param(u), deep = param;
        for (int i = 0; i < 2_000_000; i++) deep = lv.Succ(deep);
        Assert.Throws<BudgetExceededException>(() => lv.InstantiateParams(deep, [u], [LevelArena.Zero]));
        Assert.Equal(lv.Literal(3), lv.InstantiateParams(lv.Succ(lv.Succ(param)), [u], [lv.Literal(1)]));
    }
}
