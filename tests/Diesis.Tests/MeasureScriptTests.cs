// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Diagnostics;
using System.IO;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// <c>scripts/measure.ps1</c> times a program. Figures for a run that crashed are not a
/// measurement of the program, so the script reports the exit status and fails on any status
/// that is not one of the verdicts 0, 1 and 2.
/// </summary>
/// <remarks>Needs PowerShell 7 (<c>pwsh</c>), which CONTRIBUTING.md requires.</remarks>
public sealed class MeasureScriptTests
{
    private static string RepositoryRoot()
    {
        for (DirectoryInfo? d = new(AppContext.BaseDirectory); d is not null; d = d.Parent)
            if (File.Exists(Path.Combine(d.FullName, "Diesis.slnx")))
                return d.FullName;
        throw new InvalidOperationException("the repository root was not found above the test assembly");
    }

    /// <summary>Measures <c>pwsh -Command "exit status"</c> once.</summary>
    private static (int Exit, string Out) Measure(int status)
    {
        var psi = new ProcessStartInfo("pwsh")
        {
            RedirectStandardOutput = true,
            RedirectStandardError = true,
            UseShellExecute = false,
        };
        // Called through -Command, as from a PowerShell prompt, so that -Arguments is an array.
        string script = Path.Combine(RepositoryRoot(), "scripts", "measure.ps1").Replace("'", "''", StringComparison.Ordinal);
        psi.ArgumentList.Add("-NoProfile");
        psi.ArgumentList.Add("-Command");
        psi.ArgumentList.Add(
            $"& '{script}' -Runs 1 -Exe pwsh -Arguments '-NoProfile','-Command','exit {status}'; exit $LASTEXITCODE");

        using Process p = Process.Start(psi)!;
        System.Threading.Tasks.Task<string> stderr = p.StandardError.ReadToEndAsync();
        string stdout = p.StandardOutput.ReadToEnd();
        p.WaitForExit();
        return (p.ExitCode, stdout + stderr.Result);
    }

    [Theory]
    [InlineData(0)]
    [InlineData(1)]
    [InlineData(2)]
    public void A_verdict_is_reported_and_the_script_succeeds(int status)
    {
        (int exit, string output) = Measure(status);

        Assert.Equal(0, exit);
        Assert.Contains($"exit {status}", output, StringComparison.Ordinal);
    }

    [Theory]
    [InlineData(70)]
    [InlineData(134)]
    public void A_status_that_is_not_a_verdict_is_reported_and_fails_the_script(int status)
    {
        (int exit, string output) = Measure(status);

        Assert.Equal(status, exit);
        Assert.Contains($"exit {status}", output, StringComparison.Ordinal);
    }
}
