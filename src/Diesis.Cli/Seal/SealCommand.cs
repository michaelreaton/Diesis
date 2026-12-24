// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Globalization;
using System.IO;
using System.Text.Json;
using Diesis.Cli.Compare;

namespace Diesis.Cli.Seal;

/// <summary>Checks an export, then tries making each requested definition opaque on its own.</summary>
internal static class SealCommand
{
    public const string Usage =
        "       diesis --seal NAME <export.ndjson> [--seal NAME ...] [--list N|all] [--json PATH]\n" +
        "              [--jobs N|auto] [--memory-limit BYTES]";

    private sealed record Options(string Path, List<string> Names, int Jobs, int List, GateOptions Shared);

    private static Options? Parse(ReadOnlySpan<string> args)
    {
        if (args.Length < 2 || args[0].StartsWith("--", StringComparison.Ordinal)
            || args[1].StartsWith("--", StringComparison.Ordinal) || args[1].Length == 0) return null;
        var names = new List<string> { args[0] };
        var shared = new List<string>();
        int jobs = 1, list = Compare.CompareOptions.DefaultList;
        for (int i = 2; i < args.Length; i += 2)
        {
            if (i + 1 == args.Length || args[i + 1].Length == 0) return null;
            string value = args[i + 1];
            switch (args[i])
            {
                case "--seal": names.Add(value); break;
                case "--jobs":
                    if (CheckExport.ParseJobs(value) is not { } parsed) return null;
                    jobs = parsed;
                    break;
                case "--list":
                    if (value == "all") list = int.MaxValue;
                    else if (!int.TryParse(value, NumberStyles.None, CultureInfo.InvariantCulture, out list) || list < 1) return null;
                    break;
                case "--json":
                case "--memory-limit":
                    shared.Add(args[i]);
                    shared.Add(value);
                    break;
                default: return null;
            }
        }
        var table = new NameTable();
        foreach (string name in names)
            if (!LeanName.TryParse(table, name, out _)) return null;
        if (GateOptions.Parse(shared.ToArray(), Console.Error) is not { } gate) return null;
        if (gate.JsonPath is { } json && string.Equals(Path.GetFullPath(args[1]), Path.GetFullPath(json), StringComparison.OrdinalIgnoreCase))
        {
            Console.Error.WriteLine("usage: --json would overwrite the export");
            return null;
        }
        return new Options(args[1], names, jobs, list, gate);
    }

    public static int Run(ReadOnlySpan<string> args, Func<string, Func<int>, int> guarded)
    {
        if (Parse(args) is not { } options)
        {
            Console.Error.WriteLine("usage:" + Usage[6..]);
            return CheckExport.ExitUsage;
        }
        SealReport? report = null;
        int exit = guarded(options.Path, () =>
        {
            if (options.Shared.JsonPath is not null) _ = KernelIdentity.Value;
            Console.WriteLine($"Checking {SafeText.Of(options.Path)}");
            Console.Out.Flush();
            return QuietCheck.Run(options.Path, options.Jobs, options.Shared.MemoryLimitBytes,
                (file, checker, budget) => report = SealReport.Build(file, checker, options.Names, options.List, budget));
        });
        if (exit != CheckExport.ExitAccepted) report = null;
        else if (report is null) exit = CheckExport.ExitInternalError;
        else if (!report.Passed) exit = CheckExport.ExitRefused;

        if (options.Shared.JsonPath is { } path)
        {
            int written = guarded(path, () =>
            {
                WriteJson(path, options, report, exit);
                return CheckExport.ExitAccepted;
            });
            if (written != CheckExport.ExitAccepted) return written;
        }
        report?.Print(Console.Out);
        return exit;
    }

    private static void WriteJson(string path, Options options, SealReport? report, int exit)
    {
        // Replace a previous report without following a link to the input.
        string temp = Path.Combine(Path.GetDirectoryName(Path.GetFullPath(path))!, Path.GetRandomFileName());
        var stream = new FileStream(temp, FileMode.CreateNew);
        try
        {
            using (stream)
            using (var w = new Utf8JsonWriter(stream, new JsonWriterOptions { Indented = true }))
            {
                w.WriteStartObject();
                w.WriteString("schema", "diesis-seal-report-1");
                w.WriteString("kernel", KernelIdentity.Value);
                w.WriteString("export", options.Path);
                w.WriteString("verdict", Gate.VerdictText(exit));
                w.WriteString("reason", exit == CheckExport.ExitRefused ? "seal-refused" : Gate.VerdictText(exit));
                w.WriteNumber("exitCode", exit);
                w.WriteBoolean("reported", report is not null);
                w.WriteNumber("listLimit", options.List);
                report?.WriteJson(w);
                w.WriteEndObject();
            }
            File.Move(temp, path, overwrite: true);
        }
        catch
        {
            File.Delete(temp);
            throw;
        }
    }
}
