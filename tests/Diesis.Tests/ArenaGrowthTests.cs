// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// The growth rule of the term arena's hash-consing table, tested as the pure functions it is
/// made of, because a table near the sizes where it used to fail holds a billion slots.
/// </summary>
public sealed class ArenaGrowthTests
{
    [Fact]
    public void Every_table_below_the_largest_grows_when_it_is_seventy_percent_full()
    {
        // The rule was computed in 32-bit arithmetic: count * 10 overflows once the table holds
        // 214,748,365 entries, so a table of 2^29 slots never reached its growth point. It
        // filled until linear probing found no empty slot and the probe never returned.
        for (int slots = 1 << 12; slots < ExprArena.MaxInternSlots; slots <<= 1)
        {
            int growAt = (int)Math.Ceiling(slots * 0.7);
            Assert.False(ExprArena.InternNeedsGrowth(growAt - 1, slots, ExprArena.MaxInternSlots),
                $"a table of {slots} slots grew below 70% load");
            Assert.True(ExprArena.InternNeedsGrowth(growAt, slots, ExprArena.MaxInternSlots),
                $"a table of {slots} slots did not grow at 70% load");
            Assert.True(ExprArena.InternNeedsGrowth(slots - 2, slots, ExprArena.MaxInternSlots),
                $"a table of {slots} slots did not grow when nearly full");
        }
    }

    [Fact]
    public void Growth_doubles_without_overflow_up_to_the_largest_table()
    {
        for (int slots = 1 << 12; slots < ExprArena.MaxInternSlots; slots <<= 1)
        {
            int grown = ExprArena.GrownInternSlots(slots);
            Assert.Equal((long)slots * 2, grown);
            Assert.True(grown <= ExprArena.MaxInternSlots);
        }
    }

    [Fact]
    public void The_largest_table_is_the_largest_power_of_two_array_the_runtime_allows()
    {
        Assert.True(System.Numerics.BitOperations.IsPow2(ExprArena.MaxInternSlots));
        Assert.True(ExprArena.MaxInternSlots <= Array.MaxLength);
        Assert.True((long)ExprArena.MaxInternSlots * 2 > Array.MaxLength);
    }

    [Fact]
    public void The_largest_table_never_grows_and_always_keeps_one_slot_empty()
    {
        int max = ExprArena.MaxInternSlots;
        Assert.False(ExprArena.InternNeedsGrowth((int)Math.Ceiling(max * 0.7), max, max));
        Assert.False(ExprArena.InternNeedsGrowth(max - 2, max, max));
        Assert.True(ExprArena.InternHasRoom(max - 2, max));
        Assert.False(ExprArena.InternHasRoom(max - 1, max));
    }

    private const int SmallMax = 1 << 12;

    [Fact]
    public void A_hash_match_still_requires_the_same_term()
    {
        // Both BVars hash to 0xbe23d826, so even the entire hash cannot distinguish them.
        var arena = new ExprArena(new LevelArena());
        ExprId first = arena.BVar(3_862);
        ExprId second = arena.BVar(110_708);
        Assert.NotEqual(first, second);
        Assert.Equal(first, arena.BVar(3_862));
        Assert.Equal(second, arena.BVar(110_708));

        // A small rollback deletes a packed slot from the main table. A later term
        // reuses its id, so a stale entry must not answer the next lookup.
        ExprArena.ArenaMark mark = arena.Mark();
        ExprId temporary = arena.FVar(0);
        arena.Mark();
        arena.RollbackTo(mark);
        Assert.Equal(temporary, arena.FVar(1));
        Assert.NotEqual(temporary, arena.FVar(0));
        Assert.Equal(second, arena.BVar(110_708));
    }

    [Fact]
    public void Growing_sealing_and_rolling_back_preserve_every_surviving_id()
    {
        var arena = new ExprArena(new LevelArena());
        const int Count = 6_000;
        for (uint i = 0; i < Count; i++) Assert.Equal(new ExprId(i), arena.BVar(i));
        arena.ExpectTerms(4 * Count);
        ExprArena.ArenaMark start = arena.Mark();
        for (uint i = Count; i < 2 * Count; i++) Assert.Equal(new ExprId(i), arena.BVar(i));
        for (uint i = 0; i < 2 * Count; i++) Assert.Equal(new ExprId(i), arena.BVar(i));

        arena.Mark();
        for (uint i = 0; i < 2 * Count; i++) Assert.Equal(new ExprId(i), arena.BVar(i));
        arena.RollbackTo(start);
        for (uint i = 0; i < Count; i++) Assert.Equal(new ExprId(i), arena.BVar(i));
        for (uint i = Count; i < 2 * Count; i++) Assert.Equal(new ExprId(i), arena.FVar(i));
        for (uint i = Count; i < 2 * Count; i++) Assert.NotEqual(new ExprId(i), arena.BVar(i));
    }

    [Fact]
    public void A_fork_numbers_scratch_relative_to_its_block_boundary()
    {
        var levels = new LevelArena();
        var arena = new ExprArena(levels);
        ExprId shared = arena.BVar(0);
        arena.Freeze();
        ExprArena fork = arena.Fork(levels.Fork());
        ExprArena.ArenaMark start = fork.Mark();
        ExprId first = fork.BVar(1);
        Assert.True(first.Value >= SmallMax);
        for (uint i = 2; i <= SmallMax; i++) fork.BVar(i);
        Assert.Equal(first, fork.BVar(1));
        Assert.Equal(shared, fork.BVar(0));
        fork.RollbackTo(start);
        Assert.Equal(first, fork.FVar(0));
        Assert.NotEqual(first, fork.BVar(1));
    }

    private static ExprArena SmallArena(LevelArena levels)
        => new(levels, blockShift: 8, expectedNodes: 0, resourceBudget: null, maxInternSlots: SmallMax);

    private static void FillToCapacity(ExprArena arena)
    {
        for (uint i = 1_000_000; arena.Count < SmallMax - 1; i++) arena.BVar(i);
    }

    [Fact]
    public void A_full_table_refuses_a_new_term_and_leaves_the_arena_intact()
    {
        var arena = SmallArena(new LevelArena());
        ExprId first = arena.BVar(0);
        ExprArena.ArenaMark mark = arena.Mark();
        FillToCapacity(arena);
        Assert.Equal(SmallMax - 1, arena.Count);

        ArenaCapacityException full = Assert.Throws<ArenaCapacityException>(() => arena.BVar(1));
        Assert.IsAssignableFrom<BudgetExceededException>(full);
        Assert.Equal(SmallMax - 1, arena.Count);

        // A term the table holds is still found: the probe ends at the slot kept empty.
        Assert.Equal(first, arena.BVar(0));
        Assert.Equal(SmallMax - 1, arena.Count);

        // Discarding scratch makes room again.
        arena.RollbackTo(mark);
        ExprId fresh = arena.BVar(1);
        Assert.Equal(first, arena.BVar(0));
        Assert.Equal(fresh, arena.BVar(1));
    }

    [Fact]
    public void A_declaration_that_meets_a_full_arena_is_out_of_budget_not_invalid()
        => RunFullArenaDeclarationCheck(useValueChecker: true);

    [Fact]
    public void A_declaration_that_meets_a_full_arena_is_out_of_budget_not_invalid_term_kernel()
        => RunFullArenaDeclarationCheck(useValueChecker: false);

    private static void RunFullArenaDeclarationCheck(bool useValueChecker)
    {
        var levels = new LevelArena();
        var names = new NameTable();
        var arena = SmallArena(levels);
        var env = new Env();
        var tc = new TypeChecker(env, arena) { UseValueChecker = useValueChecker };
        ExprId prop = arena.Sort(LevelArena.Zero);
        FillToCapacity(arena);
        int before = arena.Count;

        // Checking that Prop is a type builds Sort 1, which no longer fits.
        NameId name = names.FromParts("ax");
        Assert.Throws<ArenaCapacityException>(
            () => tc.AddDeclaration(ConstantKind.Axiom, name, [], prop, null));
        Assert.Equal(before, arena.Count);
        Assert.False(env.Contains(name));
    }
}
