// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Threading.Tasks;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// Every read of a level first checks that its id belongs to the arena asked. An arena of its
/// own and both kinds of fork must refuse the same foreign ids, at every size and through every
/// reader, and must read their own levels as they were made.
/// </summary>
public sealed class Round34LevelRangeTests
{
    private const int ForkBit = 1 << 30;

    // None of these may make a level when it refuses: a new one could take the very id asked for.
    private static readonly (string Name, Action<LevelArena, LevelId> Read)[] Readers =
    [
        ("Kind", (a, l) => a.Kind(l)),
        ("Flags", (a, l) => a.Flags(l)),
        ("HasParam", (a, l) => a.HasParam(l)),
        ("HasMVar", (a, l) => a.HasMVar(l)),
        ("IsZero", (a, l) => a.IsZero(l)),
        ("IsAtomicNonZero", (a, l) => a.IsAtomicNonZero(l)),
        ("ChildA", (a, l) => a.ChildA(l)),
        ("ChildB", (a, l) => a.ChildB(l)),
        ("ParamName", (a, l) => a.ParamName(l)),
        ("MVarId", (a, l) => a.MVarId(l)),
        ("Succ", (a, l) => a.Succ(l)),
        ("Max", (a, l) => a.Max(LevelArena.Zero, l)),
        ("IMax", (a, l) => a.IMax(l, LevelArena.Zero)),
        ("Normalize", (a, l) => a.Normalize(l)),
        ("Equiv", (a, l) => a.Equiv(l, LevelArena.Zero)),
#if DIESIS_V5
        ("Inspect", (a, l) => a.Inspect(l, out _, out _, out _)),
        ("TryGetParamName", (a, l) => a.TryGetParamName(l, out _)),
        ("TryGetParamOrSuccParam", (a, l) => a.TryGetParamOrSuccParam(l, out _, out _)),
        ("IsSuccOf", (a, l) => a.IsSuccOf(l, LevelArena.Zero)),
        ("IsAlwaysPositive", (a, l) => a.IsAlwaysPositive(l)),
#endif
    ];

    private static void Refuses(LevelArena arena, params int[] ids)
    {
        int count = arena.Count;
        foreach (int id in ids)
            foreach ((string name, Action<LevelArena, LevelId> read) in Readers)
            {
                Exception? thrown = Record.Exception(() => read(arena, new LevelId(id)));
                Assert.True(thrown is ArgumentOutOfRangeException, $"{name} of {id}: {thrown?.GetType().Name ?? "no refusal"}");
            }
        Assert.Equal(count, arena.Count);
    }

    private static LevelArena Filled(int parameters)
    {
        var lv = new LevelArena();
        for (int i = 1; i <= parameters; i++) lv.Param(new NameId(i));
        return lv;
    }

    // Around the first array lengths, so that an array both exactly full and just grown is read.
    [Theory]
    [InlineData(0)]
    [InlineData(1)]
    [InlineData(30)]
    [InlineData(31)]
    [InlineData(32)]
    [InlineData(63)]
    [InlineData(100)]
    public void Only_the_levels_of_an_arena_are_read(int parameters)
    {
        LevelArena lv = Filled(parameters);
        Refuses(lv, lv.Count, lv.Count + 1, -1, int.MinValue, int.MaxValue, ForkBit, ForkBit | 1);
        for (int i = 1; i <= parameters; i++) Assert.Equal(new NameId(i), lv.ParamName(new LevelId(i)));

        lv = Filled(parameters);
        lv.Freeze();
        LevelArena plain = lv.Fork(), tagged = lv.ForkReusable();
        // Before a fork has made a level of its own, and with some of its own, past one growth.
        for (int own = 0; own <= 40; own += 20)
        {
            var made = new List<(LevelId Plain, LevelId Tagged, int Name)>();
            for (int i = 0; i < own; i++)
                made.Add((plain.Param(new NameId(1000 + i)), tagged.Param(new NameId(1000 + i)), 1000 + i));
            int plainCount = plain.Count, taggedOwn = tagged.Count - lv.Count;
            Refuses(plain, plainCount + 40, -1, int.MinValue, int.MaxValue, ForkBit);
            Refuses(tagged, lv.Count, lv.Count + 1, ForkBit | (taggedOwn + 40), -1, int.MinValue, int.MaxValue);
            foreach ((LevelId p, LevelId t, int name) in made)
            {
                Assert.Equal((new NameId(name), new NameId(name)), (plain.ParamName(p), tagged.ParamName(t)));
                Assert.Equal((lv.Count <= p.Value, true), (true, (t.Value & ForkBit) != 0));
            }
            for (int i = 1; i <= parameters; i++)
                Assert.Equal((new NameId(i), new NameId(i)), (plain.ParamName(new LevelId(i)), tagged.ParamName(new LevelId(i))));
        }
    }

    [Fact]
    public void The_first_id_past_each_range_is_refused_and_the_last_inside_is_read()
    {
        LevelArena lv = Filled(5);
        lv.Freeze();
        foreach ((LevelArena fork, int first) in new[] { (lv.Fork(), lv.Count), (lv.ForkReusable(), ForkBit) })
            for (int i = 0; i < 40; i++)
            {
                Assert.Throws<ArgumentOutOfRangeException>(() => fork.Kind(new LevelId(first + i)));
                Assert.Equal(new LevelId(first + i), fork.Param(new NameId(500 + i)));
                Assert.Equal(new NameId(500 + i), fork.ParamName(new LevelId(first + i)));
                Assert.Equal(new NameId(5), fork.ParamName(new LevelId(5)));
            }
    }

    [Fact]
    public void A_fork_does_not_see_what_its_parent_adds_later()
    {
        LevelArena lv = Filled(31);
        lv.Freeze();
        LevelArena fork = lv.ForkReusable();
        LevelId own = fork.Param(new NameId(900));
        int seen = lv.Count;
        lv.Thaw();
        // Far enough that the parent moves to a new array.
        for (int i = 0; i < 100; i++) lv.Param(new NameId(100 + i));
        Refuses(fork, seen, seen + 1, lv.Count - 1);
        for (int i = 1; i <= 31; i++) Assert.Equal(new NameId(i), fork.ParamName(new LevelId(i)));

        lv.Freeze();
        LevelArena next = lv.ForkReusable(fork);
        Assert.Equal(new NameId(900), next.ParamName(own));
        for (int i = 0; i < 100; i++) Assert.Equal(new NameId(100 + i), next.ParamName(new LevelId(seen + i)));
        Refuses(next, lv.Count);
        LevelId later = next.Succ(own);
        Assert.Equal((LevelKind.Succ, own), (next.Kind(later), next.ChildA(later)));
    }

    [Fact]
    public void A_copy_goes_its_own_way()
    {
        LevelArena lv = Filled(31);
        LevelArena copy = lv.Clone();
        for (int i = 0; i < 50; i++) copy.Param(new NameId(2000 + i));
        Refuses(lv, 32, 33, copy.Count - 1);
        LevelId mine = lv.Param(new NameId(7000));
        Assert.Equal((new NameId(7000), new NameId(2000)), (lv.ParamName(mine), copy.ParamName(mine)));
    }

    // Forks of several threads read one frozen parent while each adds levels of its own.
    [Fact]
    public async Task Forks_on_several_threads_read_one_parent()
    {
        LevelArena lv = Filled(200);
        lv.Freeze();
        LevelArena[] forks = [.. Enumerable.Range(0, 8).Select(i => i % 2 == 0 ? lv.Fork() : lv.ForkReusable())];
        await Task.WhenAll(forks.Select((fork, k) => Task.Run(() =>
        {
            for (int i = 1; i <= 200; i++)
            {
                LevelId low = new(i), next = fork.Succ(low), top = fork.Param(new NameId(10_000 + 1000 * k + i));
                Assert.Equal((new NameId(i), low), (fork.ParamName(low), fork.ChildA(next)));
                Assert.Equal(new NameId(10_000 + 1000 * k + i), fork.ParamName(top));
                Assert.Throws<ArgumentOutOfRangeException>(() => fork.Kind(new LevelId(int.MaxValue)));
            }
        })));
        Assert.Equal(201, lv.Count);
    }
}
