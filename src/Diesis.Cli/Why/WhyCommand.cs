// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.IO;
using System.Text.Json;
using Diesis.Cli.Compare;

namespace Diesis.Cli.Why;

/// <summary>
/// <c>--why AXIOM EXPORT</c>: checks the export exactly as <c>--check-export</c> does and, when the
/// kernel accepts it, reports where the axiom enters, how many theorems hang on each place, and how
/// named theorems come to rest on it.
/// </summary>
/// <remarks>
/// The kernel's verdict comes first. An export that is rejected or declined ends with the output and
/// the exit status of <c>--check-export</c>. To rest on the axiom is no reason to refuse here, as it
/// is for the gate; a target that the export does not declare is one for both.
/// </remarks>
internal static class WhyCommand
{
    /// <param name="guarded">Runs a body and turns its exceptions into exit statuses, for a file path to name.</param>
    public static int Run(ReadOnlySpan<string> args, Func<string, Func<int>, int> guarded)
    {
        if (WhyOptions.Parse(args, Console.Error) is not { } options)
        {
            Console.Error.WriteLine("usage:" + WhyOptions.Usage[6..]);
            return CheckExport.ExitUsage;
        }

        WhyReport? report = null;
        int exit = guarded(options.Path, () =>
        {
            // Compute the identity before memory pressure can prevent hashing the build.
            if (options.Shared.JsonPath is not null) _ = KernelIdentity.Value;
            Console.WriteLine($"Checking {SafeText.Of(options.Path)}");
            Console.Out.Flush();
            return QuietCheck.Run(options.Path, options.Jobs, options.Shared.MemoryLimitBytes,
                (file, checker, budget) => report = WhyReport.Build(file, checker.Environment, options, budget));
        });
        if (exit != CheckExport.ExitAccepted) report = null;
        else if (report is { Accepted: false }) exit = CheckExport.ExitRefused;

        // The report goes first, so that no verdict is printed for a run whose report was lost.
        if (options.Shared.JsonPath is { } path)
        {
            int written = guarded(path, () =>
            {
                WriteJson(path, options, exit, report);
                return CheckExport.ExitAccepted;
            });
            if (written != CheckExport.ExitAccepted) return written;
        }
        report?.Print(Console.Out);
        Console.Out.Flush();
        return exit;
    }

    private static void WriteJson(string path, WhyOptions options, int exit, WhyReport? report)
    {
        using FileStream stream = File.Create(path);
        using var w = new Utf8JsonWriter(stream, new JsonWriterOptions { Indented = true });
        w.WriteStartObject();
        w.WriteString("schema", WhyReport.Schema);
        w.WriteString("verdict", Gate.VerdictText(exit));
        w.WriteNumber("exitCode", exit);
        w.WriteString("reason", report is null ? Gate.VerdictText(exit) : report.Accepted ? Gate.ReasonToAccept(report.Declarations) : "target-missing");
        w.WriteBoolean("reported", report is not null);
        w.WriteString("kernel", KernelIdentity.Value);
        if (report is not null)
        {
            w.WriteStartObject("export");
            w.WriteString("path", options.Path);
            w.WriteString("sha256", FileDigest.Of(options.Path).ToHex());
            w.WriteEndObject();
            w.WriteNumber("listLimit", options.List);
            report.WriteJson(w);
        }
        else
        {
            w.WriteStartArray("failures");
            w.WriteStringValue($"the run ended with exit status {exit} before anything was reported; the output says why");
            w.WriteEndArray();
        }
        w.WriteEndObject();
    }
}
