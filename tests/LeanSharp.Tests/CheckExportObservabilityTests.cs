using System.IO;
using LeanSharp;
using LeanSharp.Cli;
using Xunit;

namespace LeanSharp.Tests;

public sealed class CheckExportObservabilityTests
{
    [Theory]
    [InlineData(0, 0, 0)]
    [InlineData(1, 0, 1)]
    [InlineData(0, 1, 1)]
    [InlineData(1, 1, 1)]
    public void Exit_code_rejects_failures_and_exhausted_verdicts(
        int failed,
        int budget,
        int expected)
    {
        Assert.Equal(expected, CheckExport.ExitCodeFor(failed, budget));
    }

    [Theory]
    [InlineData(CheckExport.DeclarationVerdict.Accepted, "accepted")]
    [InlineData(CheckExport.DeclarationVerdict.Failed, "failed")]
    [InlineData(CheckExport.DeclarationVerdict.Budgeted, "budgeted")]
    public void Stopper_reports_target_verdict_and_one_based_index(
        CheckExport.DeclarationVerdict verdict,
        string expectedVerdict)
    {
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
            targetFuelText: "500000000");
        int fuelLimit = TypeChecker.DefaultFuel;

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
            "1000000000");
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

    [Theory]
    [InlineData(null)]
    [InlineData("")]
    [InlineData("0")]
    [InlineData("-1")]
    [InlineData("not-a-number")]
    public void Invalid_target_work_does_not_change_limit(string? targetWork)
    {
        var stopper = new CheckExport.DeclarationStopper(
            "Wanted.declaration",
            new StringWriter(),
            targetWork);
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
            targetFuelText: "200000000");
        int fuelLimit = TypeChecker.DefaultFuel;

        using (stopper.ApplyTargetFuel(
            "Earlier.declaration",
            () => fuelLimit,
            value => fuelLimit = value))
        {
            Assert.Equal(TypeChecker.DefaultFuel, fuelLimit);
        }

        using (stopper.ApplyTargetFuel(
            "Wanted.declaration",
            () => fuelLimit,
            value => fuelLimit = value))
        {
            Assert.Equal(200_000_000, fuelLimit);
        }

        Assert.Equal(TypeChecker.DefaultFuel, fuelLimit);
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
    public void First_failure_is_immediate_actionable_and_one_shot()
    {
        var output = new StringWriter { NewLine = "\n" };
        var reporter = new CheckExport.FirstProblemReporter(output);

        reporter.ReportFailure("Dependent.cascade", "Unknown constant Root.failure");
        reporter.ReportFailure("Root.failure", "Value does not have its declared type");
        reporter.ReportFailure("Later.failure", "Expected a type");

        Assert.Equal(
            "  !! FIRST FAILURE: Root.failure [value does not match declared type] " +
            "Value does not have its declared type\n",
            output.ToString());
    }

    [Fact]
    public void First_budget_exhaustion_names_the_declaration_and_is_one_shot()
    {
        var output = new StringWriter { NewLine = "\n" };
        var reporter = new CheckExport.FirstProblemReporter(output);

        reporter.ReportBudget("Slow.first", "The type checker exceeded its traversal budget.");
        reporter.ReportBudget("Slow.second", "The type checker exceeded its budget.");

        Assert.Equal(
            "  !! FIRST BUDGET EXHAUSTION: Slow.first " +
            "The type checker exceeded its traversal budget.\n",
            output.ToString());
    }
}
