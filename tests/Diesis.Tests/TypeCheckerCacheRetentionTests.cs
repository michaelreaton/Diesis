// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Reflection;
using Xunit;

namespace Diesis.Tests;

public sealed class TypeCheckerCacheRetentionTests
{
    private sealed class Fixture
    {
        public LevelArena Levels { get; } = new();
        public ExprArena Arena { get; }
        public TypeChecker Checker { get; }

        public Fixture(IResourceBudget? budget = null)
        {
            Arena = new ExprArena(Levels);
            Checker = new TypeChecker(new Env(), Arena, budget) { UseValueChecker = false };
        }
    }

    [Fact]
    public void Memo_population_is_bounded_and_returns_to_a_steady_retention_size()
    {
        var fixture = new Fixture();
        fixture.Checker.CacheEntryLimit = 1_000;

        List<ExprId> first = MakeSorts(fixture, 2_000);
        foreach (ExprId term in first)
            _ = fixture.Checker.Whnf(term);

        CacheRetention afterFirst = fixture.Checker.RetainedBytes;
        Assert.True(fixture.Checker.CacheEvictions > 0);
        Assert.InRange(afterFirst.WhnfEntries, 0, 1_000);
        Assert.True(afterFirst.MaxWhnfEntries >= 1_000);
        Assert.True(afterFirst.WhnfCapacity >= afterFirst.WhnfEntries);

        List<ExprId> second = MakeSorts(fixture, 2_000);
        foreach (ExprId term in second)
            _ = fixture.Checker.Whnf(term);

        CacheRetention afterSecond = fixture.Checker.RetainedBytes;
        Assert.InRange(afterSecond.WhnfEntries, 0, 1_000);
        Assert.Equal(afterFirst.WhnfCapacity, afterSecond.WhnfCapacity);
        Assert.Equal(afterFirst.TrackedBytes, afterSecond.TrackedBytes);
    }

    [Fact]
    public void High_water_is_reported_without_eviction_below_the_ceiling()
    {
        var fixture = new Fixture();
        fixture.Checker.CacheEntryLimit = 10_000;

        foreach (ExprId term in MakeSorts(fixture, 2_000))
            _ = fixture.Checker.Whnf(term);

        CacheRetention retained = fixture.Checker.RetainedBytes;
        Assert.Equal(2_000, retained.WhnfEntries);
        Assert.Equal(2_000, retained.MaxWhnfEntries);
        Assert.Equal(0, retained.Evictions);
    }

    [Fact]
    public void Evicting_memos_preserves_definitional_equality_verdicts()
    {
        bool[] withoutEviction = RunVerdicts(cacheEntryLimit: 10_000);
        bool[] withEviction = RunVerdicts(cacheEntryLimit: 1_000);

        Assert.Equal(withoutEviction, withEviction);
    }

    [Fact]
    public void Cache_entry_limit_must_be_positive()
    {
        var fixture = new Fixture();

        Assert.Throws<ArgumentOutOfRangeException>(() => fixture.Checker.CacheEntryLimit = 0);
        Assert.Throws<ArgumentOutOfRangeException>(() => fixture.Checker.CacheEntryLimit = -1);
    }

    [Fact]
    public void Cache_eviction_surfaces_the_cache_resource_phase()
    {
        var budget = new ThrowingBudget();
        var fixture = new Fixture(budget);
        fixture.Checker.CacheEntryLimit = 2;
        try
        {
            ResourceLimitException ex = Assert.Throws<ResourceLimitException>(() =>
            {
                foreach (ExprId term in MakeSorts(fixture, 3))
                    _ = fixture.Checker.Whnf(term);
            });

            Assert.Equal("cache", ex.Phase);
            Assert.Equal(1, ex.Progress);
        }
        finally
        {
            Subst.ResourceBudget = null;
        }
    }

    [Fact]
    public void Large_local_context_releases_spare_capacity_after_cleanup()
    {
        var fixture = new Fixture();
        ExprId sort = fixture.Arena.Sort(LevelArena.Zero);

        PushLocals(fixture.Checker, sort, 20_000);
        CacheRetention before = fixture.Checker.RetainedBytes;
        Assert.True(before.LocalContextCapacity >= 20_000);

        DiscardScratch(fixture.Checker);

        CacheRetention after = fixture.Checker.RetainedBytes;
        Assert.Equal(4_096, after.LocalContextCapacity);
        Assert.Equal(16_384, after.LocalContextBytes);
        Assert.Equal(
            after.WhnfBytes + after.WhnfCoreBytes + after.InferBytes + after.InferOnlyBytes
                + after.DefEqBytes
                + after.ConstLevelBytes + after.LocalContextBytes,
            after.TrackedBytes);
    }

    [Fact]
    public void Local_context_capacity_stays_warm_below_trim_threshold()
    {
        var fixture = new Fixture();
        ExprId sort = fixture.Arena.Sort(LevelArena.Zero);

        PushLocals(fixture.Checker, sort, 8_000);
        DiscardScratch(fixture.Checker);
        Assert.Equal(8_192, fixture.Checker.RetainedBytes.LocalContextCapacity);

        PushLocals(fixture.Checker, sort, 2_000);
        DiscardScratch(fixture.Checker);
        Assert.Equal(8_192, fixture.Checker.RetainedBytes.LocalContextCapacity);
    }

    [Fact]
    public void Local_context_lookup_is_valid_before_cleanup_and_absent_after_it()
    {
        var fixture = new Fixture();
        ExprId sort = fixture.Arena.Sort(LevelArena.Zero);
        ExprId local = PushLocal(fixture.Checker, sort);

        Assert.True(fixture.Checker.TryLocalType(fixture.Arena.FVarId(local), out ExprId type));
        Assert.Equal(sort, type);

        DiscardScratch(fixture.Checker);

        Assert.False(fixture.Checker.TryLocalType(fixture.Arena.FVarId(local), out _));
    }

    [Fact]
    public void Declaration_cleanup_trims_substitution_pool_high_water()
    {
        const int Depth = 100_000;
        var fixture = new Fixture();
        NameTable names = new();
        ExprId x = fixture.Arena.Const(names.FromParts("x"), ReadOnlySpan<LevelId>.Empty);
        ExprId y = fixture.Arena.Const(names.FromParts("y"), ReadOnlySpan<LevelId>.Empty);
        ExprId dag = fixture.Arena.App(fixture.Arena.BVar(0), fixture.Arena.BVar(2));
        for (int i = 0; i < Depth; i++)
            dag = fixture.Arena.App(dag, dag);

        Subst.Instantiate(fixture.Arena, dag, [x, y]);
        SubstRetention before = Subst.RetainedBytes;
        Assert.True(before.TrackedBytes >= 4 * 1024 * 1024);

        long trimsBefore = Subst.PoolTrims;
        DiscardScratch(fixture.Checker);

        SubstRetention after = Subst.RetainedBytes;
        Assert.True(Subst.PoolTrims > trimsBefore);
        Assert.True(after.TrackedBytes < before.TrackedBytes);
        Assert.True(after.MemoBytes <= 8L * 4_096 * 32);
    }

    private static List<ExprId> MakeSorts(Fixture fixture, int count)
    {
        var terms = new List<ExprId>(count);
        LevelId level = LevelArena.Zero;
        for (int i = 0; i < count; i++)
        {
            terms.Add(fixture.Arena.Sort(level));
            level = fixture.Levels.Succ(level);
        }

        return terms;
    }

    private static ExprId PushLocal(TypeChecker checker, ExprId type)
    {
        MethodInfo method = typeof(TypeChecker).GetMethod(
            "PushLocal", BindingFlags.Instance | BindingFlags.NonPublic)
            ?? throw new InvalidOperationException("PushLocal method is missing.");
        return (ExprId)(method.Invoke(checker, [type])
            ?? throw new InvalidOperationException("PushLocal returned no id."));
    }

    private static void PushLocals(TypeChecker checker, ExprId type, int count)
    {
        MethodInfo method = typeof(TypeChecker).GetMethod(
            "PushLocal", BindingFlags.Instance | BindingFlags.NonPublic)
            ?? throw new InvalidOperationException("PushLocal method is missing.");
        for (int i = 0; i < count; i++)
            _ = method.Invoke(checker, [type]);
    }

    private static void DiscardScratch(TypeChecker checker)
    {
        MethodInfo method = typeof(TypeChecker).GetMethod(
            "DiscardAllTermCaches", BindingFlags.Instance | BindingFlags.NonPublic)
            ?? throw new InvalidOperationException("DiscardAllTermCaches method is missing.");
        method.Invoke(checker, null);
    }

    private static bool[] RunVerdicts(int cacheEntryLimit)
    {
        var fixture = new Fixture();
        fixture.Checker.CacheEntryLimit = cacheEntryLimit;
        List<ExprId> terms = MakeSorts(fixture, 2_000);
        ExprId prop = fixture.Arena.Sort(LevelArena.Zero);
        var verdicts = new bool[terms.Count];
        for (int i = 0; i < terms.Count; i++)
            verdicts[i] = fixture.Checker.IsDefEq(terms[i], prop);

        return verdicts;
    }

    private sealed class ThrowingBudget : IResourceBudget
    {
        public void Check(string phase, long progress)
        {
            if (phase != "cache") return;

            throw new ResourceLimitException(
                phase,
                progress,
                currentBytes: 10,
                limitBytes: 9,
                reason: "cache test budget");
        }
    }

    /// <summary>
    /// The memos are emptied at the end of every run of declarations and filled again by the
    /// next. A table that was replaced each time was regrown each time, doubling by doubling;
    /// it is emptied where it stands, whether the boundary comes once or twice, and a single
    /// small declaration between two runs does not cost the next run its table.
    /// </summary>
    [Fact]
    public void A_filled_memo_table_is_emptied_in_place_and_not_regrown_by_the_next_run()
    {
        var fixture = new Fixture();
        List<ExprId> terms = MakeSorts(fixture, 40_000);
        foreach (ExprId term in terms) _ = fixture.Checker.Whnf(term);
        CacheRetention full = fixture.Checker.RetainedBytes;
        Assert.Equal(40_000, full.WhnfEntries);

        DiscardScratch(fixture.Checker);
        CacheRetention emptied = fixture.Checker.RetainedBytes;
        Assert.Equal(0, emptied.WhnfEntries);
        Assert.Equal(full.WhnfCapacity, emptied.WhnfCapacity);

        DiscardScratch(fixture.Checker);
        Assert.Equal(full.WhnfCapacity, fixture.Checker.RetainedBytes.WhnfCapacity);

        _ = fixture.Checker.Whnf(terms[0]);
        Assert.Equal(1, fixture.Checker.RetainedBytes.WhnfEntries);
        DiscardScratch(fixture.Checker);
        Assert.Equal(0, fixture.Checker.RetainedBytes.WhnfEntries);
        Assert.Equal(full.WhnfCapacity, fixture.Checker.RetainedBytes.WhnfCapacity);

        foreach (ExprId term in terms) _ = fixture.Checker.Whnf(term);
        Assert.Equal(40_000, fixture.Checker.RetainedBytes.WhnfEntries);
        Assert.Equal(full.WhnfCapacity, fixture.Checker.RetainedBytes.WhnfCapacity);
    }

    /// <summary>
    /// The other side of the same rule: a table one huge declaration grew is not cleared for
    /// every small declaration after it. Each entry the caches have held pays for sixteen
    /// slots cleared, and when that is spent the table is replaced by an empty one.
    /// </summary>
    [Fact]
    public void A_memo_table_far_larger_than_later_use_is_given_up_once_its_clearing_is_not_paid_for()
    {
        var fixture = new Fixture();
        List<ExprId> terms = MakeSorts(fixture, 200_000);
        foreach (ExprId term in terms) _ = fixture.Checker.Whnf(term);
        CacheRetention full = fixture.Checker.RetainedBytes;
        long held = full.WhnfEntries + full.WhnfCoreEntries + full.InferEntries + full.InferOnlyEntries
            + full.DefEqEntries + full.ConstLevelEntries;
        DiscardScratch(fixture.Checker);
        Assert.Equal(full.WhnfCapacity, fixture.Checker.RetainedBytes.WhnfCapacity);

        int periods = 0;
        while (fixture.Checker.RetainedBytes.WhnfCapacity == full.WhnfCapacity)
        {
            periods++;
            Assert.True(
                periods * full.WhnfCapacity <= 16 * (held + periods),
                $"Cleared {periods} times at {full.WhnfCapacity} slots for {held + periods} entries held.");
            _ = fixture.Checker.Whnf(terms[periods]);
            DiscardScratch(fixture.Checker);
            Assert.Equal(0, fixture.Checker.RetainedBytes.WhnfEntries);
        }

        Assert.True(periods > 1);
        Assert.True(fixture.Checker.RetainedBytes.WhnfCapacity < 16_384);
    }
}
