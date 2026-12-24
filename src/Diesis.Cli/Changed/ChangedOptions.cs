// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Globalization;
using System.IO;

namespace Diesis.Cli.Changed;

/// <summary>The command line of <c>--changed</c>.</summary>
internal sealed class ChangedOptions
{
    public const string Usage =
        "       diesis --changed <export.ndjson> [--record PATH] [--list N|all] [--json PATH]\n" +
        "              [--jobs N|auto]";

    public const int DefaultList = 20;

    /// <summary>What <c>--jobs</c> is without being given: the threads there are, up to those of the measurements.</summary>
    public const int MostDefaultJobs = 8;

    /// <summary>What is added to the name of the export for the name of its record.</summary>
    public const string RecordSuffix = ".checked";

    private ChangedOptions(string path, string record)
    {
        Path = path;
        Record = record;
    }

    public string Path { get; }
    public string Record { get; }
    public string? JsonPath { get; private init; }
    public int Jobs { get; private init; }

    /// <summary>The most entries of one list that are shown, on the screen and in the JSON report.</summary>
    public int List { get; private init; }

    /// <summary>Parses what follows <c>--changed</c>; on a usage error writes it and returns null.</summary>
    public static ChangedOptions? Parse(ReadOnlySpan<string> args, TextWriter error)
    {
        if (args.Length < 1 || args[0].StartsWith("--", StringComparison.Ordinal)) return Fail(error, "--changed needs an export");
        string? record = null, json = null;
        int list = DefaultList, jobs = Math.Min(Environment.ProcessorCount, MostDefaultJobs);
        for (int i = 1; i < args.Length; i++)
        {
            string option = args[i];
            if (option is not ("--record" or "--jobs" or "--json" or "--list")) return Fail(error, $"unknown option '{option}'");
            if (i + 1 >= args.Length || args[i + 1].Length == 0) return Fail(error, $"{option} needs a value");
            string value = args[++i];
            switch (option)
            {
                case "--record":
                    record = value;
                    break;
                case "--json":
                    json = value;
                    break;
                case "--jobs":
                    if (CheckExport.ParseJobs(value) is not { } parsed)
                        return Fail(error, $"--jobs must be a whole number of threads from 1, or auto, not '{value}'");
                    jobs = parsed;
                    break;
                default:
                    if (value == "all") list = int.MaxValue;
                    else if (!int.TryParse(value, NumberStyles.None, CultureInfo.InvariantCulture, out list) || list < 1)
                        return Fail(error, $"--list needs a whole number from 1, or all, not '{value}'");
                    break;
            }
        }
        record ??= args[0] + RecordSuffix;
        if (SamePath(record, args[0])) return Fail(error, "--record would overwrite the export");
        if (json is not null && SamePath(json, args[0])) return Fail(error, "--json would overwrite the export");
        if (json is not null && SamePath(json, record)) return Fail(error, "--json would overwrite the record");
        return new ChangedOptions(args[0], record) { JsonPath = json, Jobs = jobs, List = list };
    }

    private static bool SamePath(string a, string b)
        => a.Length > 0 && b.Length > 0
           && string.Equals(System.IO.Path.GetFullPath(a), System.IO.Path.GetFullPath(b), StringComparison.OrdinalIgnoreCase);

    private static ChangedOptions? Fail(TextWriter error, string message)
    {
        error.WriteLine($"usage: {message}");
        return null;
    }
}
