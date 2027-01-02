// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System.IO;
using Diesis.Cli;
using Xunit;

namespace Diesis.Tests;

public sealed class CheckExportObservabilityTests
{
    [Fact]
    public void Substitution_memory_report_includes_exact_stacks_and_memo_estimate()
    {
        string line = CheckExport.FormatSubstMemory(
            new SubstRetention(
                TrackedBytes: 12 * 1024 * 1024,
                WorkStackBytes: 8 * 1024 * 1024,
                ResultStackBytes: 2 * 1024 * 1024,
                MemoBytes: 2 * 1024 * 1024,
                PooledSlots: 2,
                PoolReleases: 7,
                PoolTrims: 3));

        Assert.Equal(
            "SubstMem    12.0   MB tracked retained (work 8.0, results 2.0, " +
            "memo estimate 2.0, slots 2, releases 7, trims 3)",
            line);
    }

    [Fact]
    public void Cache_memory_report_includes_breakdown_high_water_and_evictions()
    {
        string line = CheckExport.FormatCacheMemory(
            new CacheRetention(
                WhnfEntries: 3,
                WhnfCapacity: 4,
                InferEntries: 5,
                InferCapacity: 8,
                DefEqEntries: 7,
                DefEqCapacity: 8,
                ConstLevelEntries: 0,
                ConstLevelCapacity: 0,
                MaxWhnfEntries: 11,
                MaxInferEntries: 13,
                MaxDefEqEntries: 17,
                MaxConstLevelEntries: 0,
                Evictions: 2,
                LocalContextCapacity: 1_024));

        Assert.Equal(
            "CacheMem     0.0   MB tracked retained (whnf 0.0, whnf-core 0.0, infer 0.0, " +
            "infer-only 0.0, defeq 0.0, const-level 0.0, local-context 0.0, entries 15, " +
            "high-water 17, evictions 2)",
            line);
    }

    [Theory]
    [InlineData(0, 0, CheckExport.ExitAccepted)]
    [InlineData(1, 0, CheckExport.ExitRejected)]
    [InlineData(0, 1, CheckExport.ExitDeclined)]
    [InlineData(1, 1, CheckExport.ExitRejected)]
    public void Exit_code_accepts_only_a_fully_checked_file_and_declines_what_it_could_not_decide(
        int rejected,
        int undecided,
        int expected)
    {
        Assert.Equal(expected, CheckExport.ExitCodeFor(rejected, undecided));
    }

    [Theory]
    [InlineData(CheckExport.DeclarationVerdict.Accepted, "accepted")]
    [InlineData(CheckExport.DeclarationVerdict.Failed, "failed")]
    [InlineData(CheckExport.DeclarationVerdict.Budgeted, "budgeted")]
    public void Stopper_reports_target_verdict_and_one_based_index(
        object given,
        string expectedVerdict)
    {
        var verdict = (CheckExport.DeclarationVerdict)given;
        var output = new StringWriter { NewLine = "\n" };
        var stopper = new CheckExport.DeclarationStopper("Wanted.declaration", output);

        Assert.False(stopper.TryStop("Earlier.declaration", verdict, 40, 100));
        Assert.True(stopper.TryStop("Wanted.declaration", verdict, 41, 100));
        Assert.Equal(
            $"  STOP target=Wanted.declaration verdict={expectedVerdict} index=41/100\n",
            output.ToString());
    }

    [Fact]
    public void Empty_stop_target_never_stops()
    {
        var output = new StringWriter();
        var stopper = new CheckExport.DeclarationStopper("", output);

        Assert.False(stopper.TryStop(
            "Any.declaration",
            CheckExport.DeclarationVerdict.Accepted,
            1,
            1));
        Assert.Equal("", output.ToString());
    }

    [Fact]
    public void Stopper_reports_exact_target_work_metrics()
    {
        var output = new StringWriter { NewLine = "\n" };
        var stopper = new CheckExport.DeclarationStopper("Wanted.declaration", output);

        Assert.True(stopper.TryStop(
            "Wanted.declaration",
            CheckExport.DeclarationVerdict.Accepted,
            41,
            100,
            fuelBurned: 75_000_123,
            traverseSteps: 456_789,
            elapsedMs: 1_234));
        Assert.Equal(
            "  STOP target=Wanted.declaration verdict=accepted index=41/100 " +
            "fuel=75000123 traverse=456789 elapsedMs=1234\n",
            output.ToString());
    }

    [Fact]
    public void Stopper_prefix_target_handles_names_that_cannot_round_trip_through_environment()
    {
        var output = new StringWriter { NewLine = "\n" };
        var stopper = new CheckExport.DeclarationStopper(
            "AlgebraicGeometry.Scheme.Modules.toOpen_fromTilde*",
            output,
            targetFuel: 500_000_000);
        long fuelLimit = TypeChecker.NoLimit;

        using (stopper.ApplyTargetFuel(
            "AlgebraicGeometry.Scheme.Modules.toOpen_fromTilde\uD800_app",
            () => fuelLimit,
            value => fuelLimit = value))
        {
            Assert.Equal(500_000_000, fuelLimit);
        }

        Assert.True(stopper.TryStop(
            "AlgebraicGeometry.Scheme.Modules.toOpen_fromTilde\uD800_app",
            CheckExport.DeclarationVerdict.Budgeted,
            190_000,
            690_186));
    }

    [Fact]
    public void Stopper_visible_prefix_can_cross_hidden_unpaired_surrogates()
    {
        var stopper = new CheckExport.DeclarationStopper(
            "CartanMatrix.E8_det*",
            new StringWriter());

        Assert.True(stopper.TryStop(
            "CartanMatrix.E8\uD800_det\uD800",
            CheckExport.DeclarationVerdict.Failed,
            80_000,
            690_186));
        Assert.False(stopper.TryStop(
            "CartanMatrix.E7\uD800_det",
            CheckExport.DeclarationVerdict.Failed,
            80_000,
            690_186));
    }

    [Fact]
    public void Stopper_exact_target_uses_the_printable_declaration_name()
    {
        var stopper = new CheckExport.DeclarationStopper(
            "CategoryTheory.BraidedCategory.ofBifunctor.Forward.secondMap3_app_app_app",
            new StringWriter());

        Assert.True(stopper.TryStop(
            "CategoryTheory.BraidedCategory.ofBifunctor.Forward.secondMap3\uD800_app_app_app",
            CheckExport.DeclarationVerdict.Accepted,
            229_395,
            690_186));
        Assert.False(stopper.TryStop(
            "CategoryTheory.BraidedCategory.ofBifunctor.Forward.secondMap3\uD800_app_app_app_extra",
            CheckExport.DeclarationVerdict.Accepted,
            229_396,
            690_186));
    }

    [Fact]
    public void Target_work_override_applies_only_to_stop_target_and_restores()
    {
        var stopper = new CheckExport.DeclarationStopper(
            "Wanted.declaration",
            new StringWriter(),
            1_000_000_000);
        long workLimit = 32_000_000_000;

        using (stopper.ApplyTargetWork(
            "Earlier.declaration",
            () => workLimit,
            value => workLimit = value))
        {
            Assert.Equal(32_000_000_000, workLimit);
        }

        using (stopper.ApplyTargetWork(
            "Wanted.declaration",
            () => workLimit,
            value => workLimit = value))
        {
            Assert.Equal(1_000_000_000, workLimit);
        }

        Assert.Equal(32_000_000_000, workLimit);
    }

    /// <remarks>
    /// A value of <c>DIESIS_TARGET_WORK</c> that is not a positive number never gets here: the
    /// driver refuses it as a usage error (<c>DriverExitStatusTests</c>).
    /// </remarks>
    [Fact]
    public void No_target_work_does_not_change_limit()
    {
        var stopper = new CheckExport.DeclarationStopper(
            "Wanted.declaration",
            new StringWriter());
        long workLimit = 32_000_000_000;

        using (stopper.ApplyTargetWork(
            "Wanted.declaration",
            () => workLimit,
            value => workLimit = value))
        {
            Assert.Equal(32_000_000_000, workLimit);
        }
    }

    [Fact]
    public void Target_fuel_override_applies_only_to_stop_target_and_restores()
    {
        var stopper = new CheckExport.DeclarationStopper(
            "Wanted.declaration",
            new StringWriter(),
            targetFuel: 200_000_000);
        long fuelLimit = TypeChecker.NoLimit;

        using (stopper.ApplyTargetFuel(
            "Earlier.declaration",
            () => fuelLimit,
            value => fuelLimit = value))
        {
            Assert.Equal(TypeChecker.NoLimit, fuelLimit);
        }

        using (stopper.ApplyTargetFuel(
            "Wanted.declaration",
            () => fuelLimit,
            value => fuelLimit = value))
        {
            Assert.Equal(200_000_000, fuelLimit);
        }

        Assert.Equal(TypeChecker.NoLimit, fuelLimit);
    }

    [Fact]
    public void Targeted_sharing_enables_only_target_then_reports_and_resets()
    {
        var output = new StringWriter { NewLine = "\n" };
        var probe = new CheckExport.DeclarationSharingProbe("Wanted.declaration", output);
        Subst.MeasureSharing = false;

        Assert.False(probe.MeasureGlobally);
        Assert.False(probe.BeginTarget("Earlier.declaration"));
        Assert.False(Subst.MeasureSharing);
        Assert.True(probe.BeginTarget("Wanted.declaration"));
        Assert.True(Subst.MeasureSharing);

        probe.CompleteTarget("Wanted.declaration", measured: true, traverseSteps: 100, revisitedSteps: 25);

        Assert.False(Subst.MeasureSharing);
        Assert.Equal(
            "  SHARING target=Wanted.declaration revisited=25 traverse=100 percent=25.0%\n",
            output.ToString());
    }

    [Fact]
    public void Sharing_value_one_preserves_global_mode()
    {
        var probe = new CheckExport.DeclarationSharingProbe("1", new StringWriter());

        Assert.True(probe.MeasureGlobally);
        Assert.Equal("", probe.Target);
        Assert.False(probe.BeginTarget("1"));
    }

    [Fact]
    public void Failures_stream_each_independent_root_with_its_index()
    {
        var output = new StringWriter { NewLine = "\n" };
        var reporter = new CheckExport.FirstProblemReporter(output);

        reporter.ReportFailure("Dependent.cascade", "Unknown constant Root.failure", 1, 4);
        reporter.ReportFailure("Root.failure", "Value does not have its declared type", 2, 4);
        reporter.ReportFailure("Another.cascade", "Unknown constant Root.failure", 3, 4);
        reporter.ReportFailure("Later.failure", "Expected a type", 4, 4);

        Assert.Equal(
            "  !! FIRST FAILURE: Root.failure index=2/4 [value does not match declared type] " +
            "Value does not have its declared type\n" +
            "  !! FAILURE ROOT: Later.failure index=4/4 [expected a type] Expected a type\n",
            output.ToString());
    }

    [Fact]
    public void Budget_exhaustions_stream_each_root_with_its_index()
    {
        var output = new StringWriter { NewLine = "\n" };
        var reporter = new CheckExport.FirstProblemReporter(output);

        reporter.ReportBudget("Slow.first", "The type checker exceeded its traversal budget.", 5, 10);
        reporter.ReportBudget("Slow.second", "The type checker exceeded its budget.", 9, 10);

        Assert.Equal(
            "  !! FIRST BUDGET EXHAUSTION: Slow.first " +
            "index=5/10 The type checker exceeded its traversal budget.\n" +
            "  !! BUDGET ROOT: Slow.second index=9/10 " +
            "The type checker exceeded its budget.\n",
            output.ToString());
    }

    [Fact]
    public void Late_slow_declaration_prints_when_it_enters_the_rolling_top_set()
    {
        var output = new StringWriter { NewLine = "\n" };
        var reporter = new CheckExport.SlowDeclarationReporter(output, capacity: 2);

        reporter.Report(1_000, 10, "Early.one", 1, 4);
        reporter.Report(2_000, 20, "Early.two", 2, 4);
        reporter.Report(900, 9, "Late.fast", 3, 4);
        reporter.Report(3_000, 30, "Late.slowest", 4, 4);

        Assert.Equal(4, reporter.Count);
        Assert.Equal(6_900, reporter.TotalMilliseconds);
        Assert.Equal(
            "  SLOW     1.0s              10 steps  Early.one index=1/4\n" +
            "  SLOW     2.0s              20 steps  Early.two index=2/4\n" +
            "  SLOW ... rolling top 2 is full; later declarations print only when they enter it\n" +
            "  SLOW     3.0s              30 steps  Late.slowest index=4/4\n",
            output.ToString());
    }
}
