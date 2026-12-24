// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using System.Text;
using Diesis.Cli;
using Diesis.Load;
using Xunit;

namespace Diesis.Tests;

public sealed class ResourceBudgetTests
{
    private const long MiB = 1024L * 1024L;
    private const long GiB = 1024L * MiB;

    [Theory]
    [InlineData(null)]
    [InlineData("")]
    [InlineData("   ")]
    public void No_ceiling_is_imposed_unless_one_is_requested(string? requested)
    {
        ResourcePlan plan = ResourceGuard.CalculatePlan(requested, currentBytes: 128 * MiB);

        Assert.True(plan.Allowed);
        Assert.False(plan.HasLimit);
    }

    [Theory]
    [InlineData(null, 300, 300)]
    [InlineData("500", 300, 300)]
    [InlineData("300", 500, 300)]
    public void The_tighter_memory_limit_applies(string? environment, long command, long expected)
    {
        ResourcePlan plan = ResourceGuard.CalculatePlan(environment, 100, command);
        Assert.True(plan.Allowed);
        Assert.Equal(expected, plan.LimitBytes);
    }

    [Fact]
    public void A_command_limit_cannot_mask_a_bad_environment_limit()
    {
        Assert.False(ResourceGuard.CalculatePlan("invalid", 100, 500).Allowed);
    }

    [Fact]
    public void A_requested_ceiling_is_taken_as_given_however_large()
    {
        // The largest corpus measured so far needed more than 13 GiB. The ceiling is the
        // operator's number, never clamped to a share of the host or to a built-in cap.
        ResourcePlan plan = ResourceGuard.CalculatePlan(
            (512 * GiB).ToString(System.Globalization.CultureInfo.InvariantCulture),
            currentBytes: 128 * MiB);

        Assert.True(plan.Allowed);
        Assert.True(plan.HasLimit);
        Assert.Equal(512 * GiB, plan.LimitBytes);
    }

    [Theory]
    [InlineData("0")]
    [InlineData("-1")]
    [InlineData("8GiB")]
    [InlineData("1e9")]
    public void A_malformed_ceiling_is_rejected_rather_than_ignored(string requested)
    {
        ResourcePlan plan = ResourceGuard.CalculatePlan(requested, currentBytes: 128 * MiB);

        Assert.False(plan.Allowed);
        Assert.Contains(ResourceGuard.MemoryLimitEnvironmentVariable, plan.Reason, StringComparison.Ordinal);
    }

    [Theory]
    [InlineData(1L)]
    [InlineData(128L * 1024 * 1024)]
    public void A_ceiling_at_or_below_current_memory_is_rejected_before_loading(long requested)
    {
        ResourcePlan plan = ResourceGuard.CalculatePlan(
            requested.ToString(System.Globalization.CultureInfo.InvariantCulture),
            currentBytes: 128 * MiB);

        Assert.False(plan.Allowed);
        Assert.Contains("below current process memory", plan.Reason, StringComparison.Ordinal);
    }

    [Fact]
    public void Budget_stops_the_run_when_the_process_reaches_the_ceiling()
    {
        long processBytes = 100;
        var budget = new ResourceGuardBudget(() => processBytes, limitBytes: 1_000);

        budget.Check("type-check", 0);
        processBytes = 1_000;
        // Sampling is spaced by progress, so the next sample is taken once enough has passed.
        ResourceLimitException ex = Assert.Throws<ResourceLimitException>(
            () => budget.Check("type-check", 256));

        Assert.Equal("type-check", ex.Phase);
        Assert.Equal(1_000, ex.CurrentBytes);
        Assert.Equal(1_000, ex.LimitBytes);
    }

    [Theory]
    [InlineData("25714 1803 1112 220 0 3004 0", 1803L)]
    [InlineData("1 2", 2L)]
    public void Linux_resident_pages_are_read_from_the_second_statm_field(string statm, long expected)
    {
        Assert.True(ResourceGuard.TryParseStatmResidentPages(statm, out long pages));
        Assert.Equal(expected, pages);
    }

    [Theory]
    [InlineData("")]
    [InlineData("25714")]
    [InlineData("25714 x 3")]
    public void Malformed_statm_text_is_reported_not_guessed(string statm)
    {
        Assert.False(ResourceGuard.TryParseStatmResidentPages(statm, out _));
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
            new ResourceLimitException("check", 7, 100, 99, "test"),
            error);

        Assert.Contains("INCOMPLETE", error.ToString());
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
                reason: "test budget");
    }
}

/// <summary>
/// Runs alone. The assertion compares two readings of whole-process memory, so tests that
/// allocate or release memory on other threads at the same moment would decide its outcome.
/// </summary>
[CollectionDefinition(Name, DisableParallelization = true)]
public sealed class ProcessMemoryGroup
{
    public const string Name = "process memory (not parallel)";
}

[Collection(ProcessMemoryGroup.Name)]
public sealed class ProcessMemorySamplerTests
{
    private const int Bytes = 256 * 1024 * 1024;

    [Fact]
    public void Sampler_observes_memory_committed_after_its_first_sample()
    {
        // Garbage of earlier tests could be collected and given back to the system between the
        // two readings, and hide the growth.
        GC.Collect(GC.MaxGeneration, GCCollectionMode.Aggressive, blocking: true, compacting: true);
        Func<long> sampler = ResourceGuard.CreateProcessMemorySampler();
        long before = sampler();

        byte[] allocation = new byte[Bytes];
        for (int offset = 0; offset < allocation.Length; offset += 4096)
            allocation[offset] = 1;

        long after = sampler();
        GC.KeepAlive(allocation);

        // A stale sampler reports no growth at all; a fresh one sees most of the touched pages.
        Assert.True(
            after - before >= Bytes / 2,
            $"sampler did not observe the committed pages: before={before}, after={after}");
    }
}
