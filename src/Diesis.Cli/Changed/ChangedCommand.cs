// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.IO;
using System.Text.Json;
using Diesis.Cli.Compare;

namespace Diesis.Cli.Changed;

/// <summary>
/// <c>--changed EXPORT</c>: checks an export as <c>--check-export</c> does, but leaves out every
/// declaration that an earlier accepted run of the same command checked and that is still the same,
/// with everything it rests on. After an accepted run a record for the next one is written.
/// </summary>
internal static class ChangedCommand
{
    /// <param name="guarded">Runs a body and turns its exceptions into exit statuses, for a file path to name.</param>
    public static int Run(ReadOnlySpan<string> args, Func<string, Func<int>, int> guarded)
    {
        if (ChangedOptions.Parse(args, Console.Error) is not { } options)
        {
            Console.Error.WriteLine("usage:" + ChangedOptions.Usage[6..]);
            return CheckExport.ExitUsage;
        }

        var run = new ChangedRun(options);
        int exit = guarded(options.Path, run.Execute);
        bool judged = exit is CheckExport.ExitAccepted or CheckExport.ExitRejected;

        // The report goes first, so that no verdict is printed for a run whose report was lost.
        if (options.JsonPath is { } path)
        {
            int written = guarded(path, () =>
            {
                WriteJson(path, options, exit, judged ? run.Report : null);
                return CheckExport.ExitAccepted;
            });
            if (written != CheckExport.ExitAccepted) return written;
        }
        if (judged) run.Report.Print(Console.Out, options, exit);
        Console.Out.Flush();
        return exit;
    }

    private static void WriteJson(string path, ChangedOptions options, int exit, ChangedReport? report)
    {
        using FileStream stream = File.Create(path);
        using var w = new Utf8JsonWriter(stream, new JsonWriterOptions { Indented = true });
        w.WriteStartObject();
        w.WriteString("schema", ChangedReport.Schema);
        w.WriteString("verdict", Gate.VerdictText(exit));
        w.WriteNumber("exitCode", exit);
        w.WriteString("reason", exit == CheckExport.ExitAccepted && report is not null
            ? Gate.ReasonToAccept(report.Declarations) : Gate.VerdictText(exit));
        w.WriteString("kernel", KernelIdentity.Value);
        w.WriteString("export", options.Path);
        w.WriteString("record", options.Record);
        w.WriteNumber("listLimit", options.List);
        report?.WriteJson(w);
        w.WriteEndObject();
    }
}
