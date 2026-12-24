// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Reflection;
using Xunit;

namespace Diesis.Tests;

/// <summary>Arrays a checker has outgrown or left behind go back at once, and only those.</summary>
public sealed class Round34WorkerMemoryTests
{
    private static uint[] Numbered(int length)
    {
        var array = new uint[length];
        for (int i = 0; i < length; i++) array[i] = (uint)i + 1;
        return array;
    }

    [Theory]
    [InlineData(LargePages.MinDeadBytes / sizeof(uint) - 1, 0)]
    [InlineData(LargePages.MinDeadBytes / sizeof(uint), 1)]
    [InlineData(1_000_000, 1)]
    public void A_replaced_array_is_kept_whole_until_release_and_stays_an_ordinary_array(int length, int noted)
    {
        var retired = new RetiredArrays();
        uint[] array = Numbered(length);
        uint[] neighbour = Numbered(length);
        retired.Add(array);
        Assert.Equal(noted, retired.Count);
        for (int i = 0; i < length; i++) Assert.Equal((uint)i + 1, array[i]);
        retired.Release();
        Assert.Equal(0, retired.Count);

        // Pages go or stay, nothing else is ever read there, and no other array is touched.
        for (int i = 0; i < length; i++)
        {
            Assert.True(array[i] == 0 || array[i] == (uint)i + 1);
            Assert.Equal((uint)i + 1, neighbour[i]);
        }
        Array.Fill(array, 9u);
        GC.Collect(2, GCCollectionMode.Forced, blocking: true, compacting: true);
        Assert.True(Array.TrueForAll(array, v => v == 9u));
    }

    /// <summary>A range that is still in use keeps the larger bound: its owner writes there again.</summary>
    [Fact]
    public void A_range_of_a_living_array_below_the_larger_bound_is_not_given_back()
    {
        uint[] array = Numbered(LargePages.MinDiscardBytes / sizeof(uint));
        LargePages.DiscardRange(array, 1, array.Length - 1);
        for (int i = 0; i < array.Length; i++) Assert.Equal((uint)i + 1, array[i]);
    }

#if DIESIS_V5
    /// <summary>
    /// The tables of constants and of closed terms move to larger arrays. Every id must be the
    /// same before and after the old array goes, and a new session must find none of them.
    /// </summary>
    [Fact]
    public void Constant_and_closed_term_tables_keep_every_entry_when_the_old_arrays_go()
    {
        var store = new ValueStore(initialCapacity: 2_048);
        var levels = new LevelArena();
        const int Count = 60_000;
        LevelId one = levels.Succ(LevelArena.Zero);
        uint list = store.InternLevelList([one]);
        uint other = store.InternLevelList([LevelArena.Zero]);
        Assert.NotEqual(list, other);
        var poly = new uint[Count];
        for (int i = 0; i < Count; i++)
        {
            poly[i] = store.MkConst(new NameId(i + 1), list);
            store.PutEvalClosed(new ExprId((uint)i + 1), ValueStore.EmptySub, poly[i]);
        }
        for (int round = 0; round < 2; round++)
        {
            for (int i = 0; i < Count; i++)
            {
                Assert.Equal(poly[i], store.MkConst(new NameId(i + 1), list));
                Assert.True(store.TryGetEvalClosed(new ExprId((uint)i + 1), ValueStore.EmptySub, out uint value));
                Assert.Equal(poly[i], value);
            }
            Assert.NotEqual(poly[7], store.MkConst(new NameId(8), other));
            Assert.False(store.TryGetEvalClosed(new ExprId(Count + 1), ValueStore.EmptySub, out _));
            store.ReleaseRetired();
        }

        store.ResetSession(maxRetainedValues: 4_096, compactNow: false);
        for (int i = 0; i < Count; i += 97)
            Assert.False(store.TryGetEvalClosed(new ExprId((uint)i + 1), ValueStore.EmptySub, out _));
        store.ReleaseRetired();
        Assert.Equal(1, store.ValueCount);
        uint again = store.MkConst(new NameId(1), store.InternLevelList([one]));
        Assert.Equal(again, store.MkConst(new NameId(1), store.InternLevelList([one])));
    }

    /// <summary>
    /// Rounds in which the first thread adds the very levels a worker had made for itself: the
    /// worker's checker is replaced and all its tables go, while its store is used again. The
    /// checker after it must neither lose a right answer nor give a wrong one.
    /// </summary>
    [Fact]
    public void A_worker_whose_checker_is_replaced_accepts_and_refuses_as_a_fresh_one()
    {
        var names = new NameTable();
        var levels = new LevelArena();
        var arena = new ExprArena(levels);
        var env = new Env();
        var tc = new TypeChecker(env, arena) { UseValueChecker = true };
        NameId N(string name) => names.FromParts(name);
        ExprId C(string name) => arena.Const(N(name), []);
        ExprId prop = arena.Sort(LevelArena.Zero);
        tc.AddDeclaration(ConstantKind.Axiom, N("P"), [], prop, null);
        tc.AddDeclaration(ConstantKind.Axiom, N("Q"), [], prop, null);
        tc.AddDeclaration(ConstantKind.Axiom, N("p"), [], C("P"), null);

        LevelArena? spentLevels = null;
        ExprArena? spentArena = null;
        TypeChecker? spent = null;
        int replaced = 0;
        FieldInfo checkerField = typeof(TypeChecker).GetField("_valueChecker", BindingFlags.Instance | BindingFlags.NonPublic)!;
        LevelId level = LevelArena.Zero;
        for (int round = 0; round < 6; round++)
        {
            ExprId sort = arena.Sort(level);
            level = levels.Succ(level);
            ConstantInfo good = tc.Register(ConstantKind.Theorem, N("good" + round), [],
                arena.Forall(N("x"), C("P"), C("P")), arena.Lam(N("x"), C("P"), arena.BVar(0)));
            ConstantInfo type = tc.Register(ConstantKind.Definition, N("sort" + round), [], arena.Sort(level), sort);
            ConstantInfo bad = tc.Register(ConstantKind.Theorem, N("bad" + round), [], C("Q"), C("p"));
            tc.ScheduleRest(releaseCheckers: false);
            arena.Freeze();
            env.Freeze();
            LevelArena roundLevels = levels.ForkReusable(spentLevels);
            ExprArena roundArena = arena.Fork(roundLevels, spentArena);
            object? before = spent is null ? null : checkerField.GetValue(spent);
            TypeChecker fork = tc.Fork(roundArena, spent: spent);
            if (before is not null && !ReferenceEquals(before, checkerField.GetValue(fork))) replaced++;
            fork.CheckRegistered(good);
            fork.CheckRegistered(type);
            Assert.Throws<TypeCheckException>(() => fork.CheckRegistered(bad));

            // The worker makes the level that the next round's file adds.
            roundLevels.Succ(roundLevels.Succ(level));
            roundLevels.Succ(level);
            fork.FinishFork();
            env.Thaw();
            arena.Thaw();
            (spentLevels, spentArena, spent) = (roundLevels, roundArena, fork);
        }
        Assert.True(replaced > 0, "no round replaced the checker of its worker");
    }
#endif
}
