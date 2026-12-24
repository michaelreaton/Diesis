// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// The universe lists of an arena, instantiation of universe parameters, and the short path
/// by which a node made while checking is appended.
/// </summary>
public sealed class ArenaRepresentationTests
{
    private static (ExprArena Arena, LevelArena Levels, NameTable Names) Setup(int blockShift = 8)
    {
        var names = new NameTable();
        var levels = new LevelArena();
        return (new ExprArena(levels, blockShift: blockShift), levels, names);
    }

    private static LevelId[] Params(LevelArena levels, NameTable names, int from, int count)
    {
        var result = new LevelId[count];
        for (int i = 0; i < count; i++)
            result[i] = levels.Param(names.FromParts("u" + (from + i)));
        return result;
    }

    [Fact]
    public void Every_universe_list_keeps_its_members_while_the_pools_grow()
    {
        var (arena, levels, names) = Setup();
        NameId c = names.FromParts("c");
        var made = new List<(ExprId Term, LevelId[] Levels)>();
        for (int i = 0; i < 300; i++)
        {
            LevelId[] list = Params(levels, names, i, i % 7);
            made.Add((arena.Const(c, list), list));
        }

        foreach (var (term, list) in made)
        {
            Assert.Equal(list, arena.ConstLevels(term).ToArray());
            Assert.Equal(term, arena.Const(c, list));
            Assert.Equal(list.Length != 0, (arena.Flags(term) & ExprTraits.HasLevelParam) != 0);
        }
    }

    [Fact]
    public void A_universe_list_outside_the_arena_is_refused()
    {
        var (arena, levels, names) = Setup();
        arena.Const(names.FromParts("c"), Params(levels, names, 0, 2));
        Assert.Throws<ArgumentOutOfRangeException>(() => arena.LevelList(2));
        Assert.Throws<ArgumentOutOfRangeException>(() => arena.LevelList(-1));
        Assert.Throws<ArgumentOutOfRangeException>(() => arena.LevelList(int.MaxValue));

        arena.Freeze();
        ExprArena fork = arena.Fork(levels.Fork());
        Assert.Equal(2, fork.LevelList(1).Length);
        Assert.Throws<ArgumentOutOfRangeException>(() => fork.LevelList(2));
        Assert.Throws<ArgumentOutOfRangeException>(() => fork.LevelList(-1));
    }

    [Fact]
    public void A_fork_reads_inherited_lists_and_keeps_its_own_apart()
    {
        var (arena, levels, names) = Setup();
        NameId c = names.FromParts("c");
        LevelId[] shared = Params(levels, names, 0, 3);
        LevelId[] own = Params(levels, names, 3, 2);
        ExprId inherited = arena.Const(c, shared);
        arena.Freeze();

        ExprArena fork = arena.Fork(levels.Fork());
        Assert.Equal(inherited, fork.Const(c, shared));
        ExprId forked = fork.Const(c, own);
        Assert.Equal(shared, fork.ConstLevels(inherited).ToArray());
        Assert.Equal(own, fork.ConstLevels(forked).ToArray());

        arena.Thaw();
        // The parent numbers its next list as the fork numbered its own one.
        LevelId[] later = Params(levels, names, 5, 4);
        ExprId added = arena.Const(c, later);
        Assert.Equal(later, arena.ConstLevels(added).ToArray());
        Assert.Equal(shared, arena.ConstLevels(inherited).ToArray());
    }

    [Fact]
    public void Rolled_back_universe_lists_are_forgotten_and_their_places_reused()
    {
        var (arena, levels, names) = Setup();
        NameId c = names.FromParts("c");
        LevelId[] kept = Params(levels, names, 0, 2);
        ExprId keptTerm = arena.Const(c, kept);

        for (int round = 0; round < 3; round++)
        {
            ExprArena.ArenaMark mark = arena.Mark();
            var discarded = new List<LevelId[]>();
            // Enough to grow both pools far past their size at the mark, so that the large
            // rollback trims them.
            for (int i = 0; i < 2000; i++)
            {
                LevelId[] list = Params(levels, names, 10 * round + i, 1 + i % 5);
                discarded.Add(list);
                Assert.Equal(list, arena.ConstLevels(arena.Const(c, list)).ToArray());
            }

            arena.RollbackTo(mark);
            Assert.Equal(kept, arena.ConstLevels(keptTerm).ToArray());
            Assert.Throws<ArgumentOutOfRangeException>(() => arena.LevelList(2));

            // A list that was discarded is made again, in another place and order.
            LevelId[] again = discarded[^1];
            ExprId remade = arena.Const(c, again);
            Assert.Equal(again, arena.ConstLevels(remade).ToArray());
            Assert.Equal(keptTerm, arena.Const(c, kept));
            arena.RollbackTo(mark);
        }
    }

    [Fact]
    public void Instantiation_replaces_only_the_named_parameters()
    {
        var (_, levels, names) = Setup();
        NameId u = names.FromParts("u"), v = names.FromParts("v"), w = names.FromParts("w");
        LevelId pu = levels.Param(u), pv = levels.Param(v), pw = levels.Param(w);
        LevelId one = levels.Succ(LevelArena.Zero), two = levels.Succ(one);
        NameId[] ps = [u, v];
        LevelId[] args = [one, pw];

        Assert.Equal(one, levels.InstantiateParams(pu, ps, args));
        Assert.Equal(pw, levels.InstantiateParams(pv, ps, args));
        Assert.Equal(pw, levels.InstantiateParams(pw, ps, args));
        Assert.Equal(LevelArena.Zero, levels.InstantiateParams(LevelArena.Zero, ps, args));
        Assert.Equal(two, levels.InstantiateParams(two, ps, args));
        Assert.Equal(two, levels.InstantiateParams(levels.Succ(pu), ps, args));
        Assert.Equal(levels.Max(one, pw), levels.InstantiateParams(levels.Max(pu, pv), ps, args));
        Assert.Equal(levels.IMax(pw, one), levels.InstantiateParams(levels.IMax(pv, pu), ps, args));
        LevelId untouched = levels.IMax(pw, levels.Max(pw, two));
        Assert.Equal(untouched, levels.InstantiateParams(untouched, ps, args));
        LevelId meta = levels.MVar(0);
        Assert.Equal(meta, levels.InstantiateParams(meta, ps, args));

        Assert.Throws<ArgumentException>(() => levels.InstantiateParams(pu, ps, [one]));
        Assert.Throws<ArgumentOutOfRangeException>(() => levels.InstantiateParams(new LevelId(levels.Count), ps, args));
    }

    [Fact]
    public void Terms_appended_across_blocks_and_after_rollback_keep_their_bounds()
    {
        var (arena, _, names) = Setup();
        NameId x = names.FromParts("x");
        ExprId sort = arena.Sort(LevelArena.Zero);

        ExprArena.ArenaMark mark = arena.Mark();
        // Free variables first, so the blocks released below carry their arrays and contents.
        for (uint i = 0; i < 1000; i++)
            arena.App(arena.FVar(500 + i), arena.BVar(i % 40));
        arena.RollbackTo(mark);

        ExprId free = arena.FVar(7);
        var made = new List<(ExprId Term, uint MaxFVar, uint Support)>();
        for (uint i = 0; i < 1000; i++)
        {
            ExprId bound = arena.BVar(i % 40);
            uint support = i % 40 < 31 ? 1u << (int)(i % 40) : ExprArena.SupportWideBit;
            bool withFree = i % 97 == 0;
            ExprId term = arena.Lam(x, sort, arena.App(withFree ? free : sort, bound));
            uint under = ((support & ~ExprArena.SupportWideBit) >> 1) | (support & ExprArena.SupportWideBit);
            made.Add((term, withFree ? 8u : 0u, under));
        }

        foreach (var (term, maxFVar, support) in made)
        {
            Assert.Equal(maxFVar, arena.MaxFVarPlus1(term));
            Assert.Equal(support, arena.SupportMask(term));
        }
    }

    [Fact]
    public void A_frozen_arena_refuses_a_new_term_and_still_finds_an_old_one()
    {
        var (arena, _, _) = Setup();
        ExprId f = arena.BVar(0);
        ExprId made = arena.App(f, f);
        arena.Freeze();
        Assert.Equal(made, arena.App(f, f));
        Assert.Throws<InvalidOperationException>(() => arena.App(made, f));
        Assert.Equal(2, arena.Count);
    }

    private sealed class CountingBudget : IResourceBudget
    {
        public List<long> Progress { get; } = [];
        public long StopAt { get; init; } = long.MaxValue;

        public void Check(string phase, long progress)
        {
            if (phase != "arena") return;
            Progress.Add(progress);
            if (progress >= StopAt) throw new BudgetExceededException("stop");
        }
    }

    [Fact]
    public void A_budget_is_asked_at_the_same_counts_on_every_append_path()
    {
        var budget = new CountingBudget();
        var arena = new ExprArena(new LevelArena(), blockShift: 8, resourceBudget: budget);
        for (uint i = 0; i < 10_000; i++)
            arena.BVar(i);
        Assert.Equal(new long[] { 1, 4097, 8193 }, budget.Progress);

        var stopping = new CountingBudget { StopAt = 4097 };
        var bounded = new ExprArena(new LevelArena(), blockShift: 8, resourceBudget: stopping);
        for (uint i = 0; i < 4096; i++)
            bounded.BVar(i);
        Assert.Throws<BudgetExceededException>(() => bounded.BVar(4096));
    }
}
