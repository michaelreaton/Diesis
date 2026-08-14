using System;
using System.Collections.Generic;
using LeanSharp;
using Xunit;

namespace LeanSharp.Tests;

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
            Checker = new TypeChecker(new Env(), Arena, budget);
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
                availableBytes: 8,
                reserveBytes: 7,
                reason: "cache test budget");
        }
    }
}
