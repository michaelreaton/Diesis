using System;
using System.Collections.Generic;
using System.IO;
using System.Text;
using LeanSharp;
using LeanSharp.Cli;
using LeanSharp.Load;
using Xunit;

namespace LeanSharp.Tests;

public sealed class ResourceBudgetTests
{
    private const long MiB = 1024L * 1024L;
    private const long GiB = 1024L * MiB;

    [Fact]
    public void Plan_keeps_a_quarter_of_physical_memory_for_the_process_and_reserve()
    {
        ResourcePlan plan = ResourceGuard.CalculatePlan(
            totalBytes: 64 * GiB,
            availableBytes: 32 * GiB,
            currentBytes: 128 * MiB);

        Assert.True(plan.Allowed);
        Assert.Equal(16 * GiB, plan.ReserveBytes);
        Assert.Equal(ResourceGuard.DefaultProcessLimitBytes, plan.LimitBytes);
        Assert.Equal(16 * GiB / ResourceGuard.InputExpansionMultiplier, plan.InputLimitBytes);
        Assert.True(plan.CurrentBytes < plan.LimitBytes);
    }

    [Theory]
    [InlineData(8L * 1024 * 1024, 4L * 1024 * 1024, 1L * 1024 * 1024)]
    [InlineData(64L * 1024 * 1024, 1L * 1024 * 1024, 1L * 1024 * 1024)]
    public void Plan_rejects_invalid_or_insufficient_headroom(long total, long available, long current)
    {
        ResourcePlan plan = ResourceGuard.CalculatePlan(total, available, current);

        Assert.False(plan.Allowed);
        Assert.NotEqual("memory reserve and process ceiling are available", plan.Reason);
    }

    [Fact]
    public void Reader_checks_the_budget_before_parsing_each_record()
    {
        var budget = new RecordingBudget();
        const string header =
            "{\"meta\":{\"exporter\":{\"name\":\"lean4export\",\"version\":\"3.1.0\"}," +
            "\"format\":{\"version\":\"3.1.0\"},\"lean\":{\"githash\":\"abc\",\"version\":\"4.33.0\"}}}";
        const string name = "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"Nat\"}}";
        using var stream = new MemoryStream(Encoding.UTF8.GetBytes(header + "\n" + name));

        new ExportReader(new ExportReaderOptions
        {
            ResourceBudget = budget,
            ProgressIntervalBytes = int.MaxValue,
        }).Read(stream);

        Assert.Equal(new[] { ("load", 1L), ("load", 2L) }, budget.Checks);
    }

    [Fact]
    public void Type_checker_propagates_resource_exhaustion_as_a_distinct_result()
    {
        var budget = new ThrowingBudget();
        var levels = new LevelArena();
        var arena = new ExprArena(levels);
        var checker = new TypeChecker(new Env(), arena, budget);

        ResourceLimitException ex = Assert.Throws<ResourceLimitException>(
            () => checker.Infer(arena.Sort(LevelArena.Zero)));

        Assert.Equal("type-check", ex.Phase);
        Assert.Equal(1, ex.Progress);
        Assert.Equal("test budget", ex.Reason);
    }

    [Fact]
    public void Reader_rejects_a_single_record_above_the_configured_cap()
    {
        string giant = "{\"unknown\":\"" + new string('x', 600) + "\"}";
        using var stream = new MemoryStream(Encoding.UTF8.GetBytes(ReaderTests.Header + "\n" + giant));

        ResourceLimitException ex = Assert.Throws<ResourceLimitException>(
            () => new ExportReader(new ExportReaderOptions { MaxLineBytes = 512 }).Read(stream));

        Assert.Equal("line-bytes", ex.Phase);
        Assert.Contains("configured line limit", ex.Reason);
    }

    [Fact]
    public void Reader_emits_a_separate_byte_check_for_large_record_batches()
    {
        var budget = new RecordingBudget();
        using var stream = new MemoryStream(Encoding.UTF8.GetBytes(
            ReaderTests.Header + "\n" + "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"Nat\"}}"));

        new ExportReader(new ExportReaderOptions
        {
            ResourceBudget = budget,
            ProgressIntervalBytes = 32,
        }).Read(stream);

        Assert.Contains(budget.Checks, check => check.Phase == "load-bytes");
    }

    [Fact]
    public void Arena_samples_the_shared_append_point()
    {
        var budget = new ThrowingBudget();
        var levels = new LevelArena();
        var arena = new ExprArena(levels, resourceBudget: budget);

        ResourceLimitException ex = Assert.Throws<ResourceLimitException>(
            () => arena.Sort(LevelArena.Zero));

        Assert.Equal("arena", ex.Phase);
        Assert.Equal(1, ex.Progress);
    }

    [Fact]
    public void Substitution_traversal_samples_the_shared_resource_budget()
    {
        var budget = new RecordingBudget();
        Subst.ResourceBudget = budget;
        try
        {
            var levels = new LevelArena();
            var arena = new ExprArena(levels);
            ExprId f = arena.Const(new NameTable().FromParts("f"), ReadOnlySpan<LevelId>.Empty);
            ExprId term = arena.BVar(0);
            for (int i = 0; i < 1_024; i++)
                term = arena.App(f, term);

            Subst.Instantiate1(arena, term, arena.Sort(LevelArena.Zero));

            Assert.Contains(budget.Checks, check => check.Phase == "subst");
        }
        finally
        {
            Subst.ResourceBudget = null;
        }
    }

    [Fact]
    public void Substitution_traversal_propagates_a_resource_stop()
    {
        var budget = new ThrowingBudget();
        Subst.ResourceBudget = budget;
        try
        {
            var levels = new LevelArena();
            var arena = new ExprArena(levels);
            ExprId f = arena.Const(new NameTable().FromParts("f"), ReadOnlySpan<LevelId>.Empty);
            ExprId term = arena.BVar(0);
            for (int i = 0; i < 1_024; i++)
                term = arena.App(f, term);

            ResourceLimitException ex = Assert.Throws<ResourceLimitException>(
                () => Subst.Instantiate1(arena, term, arena.Sort(LevelArena.Zero)));

            Assert.Equal("subst", ex.Phase);
            Assert.True(ex.Progress >= 256);
        }
        finally
        {
            Subst.ResourceBudget = null;
        }
    }

    [Fact]
    public void Multi_argument_resource_stop_returns_argument_storage()
    {
        var budget = new ThrowingBudget();
        Subst.ResourceBudget = budget;
        try
        {
            var levels = new LevelArena();
            var names = new NameTable();
            var arena = new ExprArena(levels);
            ExprId head = arena.Const(names.FromParts("f"), ReadOnlySpan<LevelId>.Empty);
            ExprId term = arena.BVar(0);
            for (int i = 0; i < 1_024; i++)
                term = arena.App(head, term);

            Assert.Throws<ResourceLimitException>(() =>
                Subst.Instantiate(
                    arena,
                    term,
                    [
                        arena.Sort(LevelArena.Zero),
                        arena.Sort(LevelArena.Zero),
                        arena.Sort(LevelArena.Zero)
                    ]));
        }
        finally
        {
            Subst.ResourceBudget = null;
        }

        var checkLevels = new LevelArena();
        var checkNames = new NameTable();
        var checkArena = new ExprArena(checkLevels);
        ExprId first = checkArena.Const(checkNames.FromParts("first"), ReadOnlySpan<LevelId>.Empty);
        ExprId second = checkArena.Const(checkNames.FromParts("second"), ReadOnlySpan<LevelId>.Empty);
        Assert.Equal(first, Subst.Instantiate(checkArena, checkArena.BVar(0), [first, second]));
    }

    [Fact]
    public void Resource_stop_report_is_explicitly_incomplete()
    {
        var error = new StringWriter();
        ResourceGuard.Report(
            new ResourceLimitException("check", 7, 100, 99, 200, 10, "test"),
            error);

        Assert.Contains("INCOMPLETE", error.ToString());
    }

    [Fact]
    public void Snapshot_sampler_observes_memory_committed_after_its_first_sample()
    {
        // Native macOS does not populate Process.PrivateMemorySize64 in the .NET runtime used by
        // the CLI. Guarded macOS operations fail closed before loading, so this sampler-only
        // assertion is inapplicable there; the platform smoke still verifies that rejection.
        if (OperatingSystem.IsMacOS())
            return;

        Func<ResourceSnapshot> sampler = ResourceGuard.CreateSnapshotSamplerForTest();
        ResourceSnapshot before = sampler();

        byte[] allocation = new byte[128 * (int)MiB];
        for (int offset = 0; offset < allocation.Length; offset += 4096)
            allocation[offset] = 1;

        ResourceSnapshot after = sampler();
        GC.KeepAlive(allocation);

        Assert.True(
            after.ProcessBytes > before.ProcessBytes,
            $"fresh sampler did not observe growth: before={before.ProcessBytes}, after={after.ProcessBytes}");
    }

    [Fact]
    public void Posix_address_space_limit_allows_the_current_virtual_footprint()
    {
        bool calculated = ResourceGuard.TryCalculateAddressSpaceLimit(
            virtualBytes: 2L * GiB,
            currentBytes: 128L * MiB,
            limitBytes: 512L * MiB,
            out long addressSpaceLimit);

        Assert.True(calculated);
        Assert.Equal(2L * GiB + 384L * MiB, addressSpaceLimit);
    }

    [Theory]
    [InlineData(0L, 128L * 1024 * 1024, 512L * 1024 * 1024)]
    [InlineData(2L * 1024 * 1024 * 1024, 512L * 1024 * 1024, 512L * 1024 * 1024)]
    public void Posix_address_space_limit_rejects_invalid_or_exhausted_inputs(
        long virtualBytes,
        long currentBytes,
        long limitBytes)
    {
        Assert.False(ResourceGuard.TryCalculateAddressSpaceLimit(
            virtualBytes,
            currentBytes,
            limitBytes,
            out _));
    }

    [Fact]
    public void Posix_address_space_limit_rejects_overflow_instead_of_wrapping()
    {
        Assert.False(ResourceGuard.TryCalculateAddressSpaceLimit(
            long.MaxValue - 10,
            currentBytes: 1,
            limitBytes: 100,
            out _));
    }

    [Fact]
    public void Posix_address_space_limit_never_raises_an_existing_hard_limit()
    {
        Assert.Equal(
            1L * GiB,
            ResourceGuard.ClampAddressSpaceLimit(4L * GiB, 1L * GiB));
        Assert.Equal(
            4L * GiB,
            ResourceGuard.ClampAddressSpaceLimit(4L * GiB, ulong.MaxValue));
    }

    [Theory]
    [InlineData(false, false, false, "linux-cgroup")]
    [InlineData(false, true, false, "linux-cgroup")]
    [InlineData(true, false, true, "linux-cgroup")]
    [InlineData(true, true, true, "linux-cgroup+rlimit-as")]
    public void Linux_boundary_requires_a_finite_cgroup_memory_ceiling(
        bool hasCgroupLimit,
        bool hasAddressSpaceLimit,
        bool expectedAllowed,
        string expectedMode)
    {
        bool allowed = ResourceGuard.ResolveLinuxBoundary(
            hasCgroupLimit,
            hasAddressSpaceLimit,
            out string mode,
            out string failure);

        Assert.Equal(expectedAllowed, allowed);
        Assert.Equal(expectedMode, mode);
        if (expectedAllowed)
            Assert.Empty(failure);
        else
            Assert.Contains("cgroup", failure, StringComparison.OrdinalIgnoreCase);
    }

    private sealed class RecordingBudget : IResourceBudget
    {
        public List<(string Phase, long Progress)> Checks { get; } = [];

        public void Check(string phase, long progress) => Checks.Add((phase, progress));
    }

    private sealed class ThrowingBudget : IResourceBudget
    {
        public void Check(string phase, long progress)
            => throw new ResourceLimitException(
                phase,
                progress,
                currentBytes: 10,
                limitBytes: 9,
                availableBytes: 8,
                reserveBytes: 7,
                reason: "test budget");
    }
}
