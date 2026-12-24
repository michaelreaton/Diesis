// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Globalization;
using System.IO;

namespace Diesis.Cli.Why;

/// <summary>The command line of <c>--why</c>.</summary>
internal sealed class WhyOptions
{
    public const string Usage =
        "       diesis --why <AXIOM> <export.ndjson> [--target NAME ...] [--list N|all] [--json PATH]\n" +
        "              [--jobs N|auto] [--memory-limit BYTES]";

    public const int DefaultList = 20;

    private WhyOptions(string subject, string path, GateOptions shared)
    {
        Subject = subject;
        Path = path;
        Shared = shared;
    }

    /// <summary>The axiom, or any other constant, whose dependents are asked for.</summary>
    public string Subject { get; }
    public string Path { get; }

    /// <summary>The options that mean what they mean to <c>--check-export</c>.</summary>
    public GateOptions Shared { get; }

    public int Jobs { get; private init; } = 1;

    /// <summary>The most entries of one list that are shown, on the screen and in the JSON report.</summary>
    public int List { get; private init; } = DefaultList;

    /// <summary>Parses what follows <c>--why</c>; on a usage error writes it and returns null.</summary>
    public static WhyOptions? Parse(ReadOnlySpan<string> args, TextWriter error)
    {
        if (args.Length < 2 || args[0].StartsWith("--", StringComparison.Ordinal) || args[1].StartsWith("--", StringComparison.Ordinal))
            return Fail(error, "--why needs the name of an axiom and an export");

        var names = new NameTable();
        if (!LeanName.TryParse(names, args[0], out _)) return Fail(error, $"'{args[0]}' is not a well-formed name");

        var shared = new List<string>();
        int jobs = 1, list = DefaultList;
        for (int i = 2; i < args.Length; i++)
        {
            string option = args[i];
            if (option is not ("--jobs" or "--target" or "--json" or "--memory-limit" or "--list"))
                return Fail(error, $"unknown option '{option}'");
            if (i + 1 >= args.Length) return Fail(error, $"{option} needs a value");
            string value = args[++i];
            switch (option)
            {
                case "--jobs":
                    if (CheckExport.ParseJobs(value) is not { } parsed)
                        return Fail(error, $"--jobs must be a whole number of threads from 1, or auto, not '{value}'");
                    jobs = parsed;
                    break;
                case "--list":
                    if (value == "all") list = int.MaxValue;
                    else if (!int.TryParse(value, NumberStyles.None, CultureInfo.InvariantCulture, out list) || list < 1)
                        return Fail(error, $"--list needs a whole number from 1, or all, not '{value}'");
                    break;
                default:
                    if (option == "--target" && !LeanName.TryParse(names, value, out _))
                        return Fail(error, $"'{value}' is not a well-formed name");
                    shared.Add(option);
                    shared.Add(value);
                    break;
            }
        }
        if (GateOptions.Parse(shared.ToArray(), error) is not { } gate) return null;
        if (gate.JsonPath is { } json && SamePath(json, args[1]))
            return Fail(error, "--json would overwrite the export");
        return new WhyOptions(args[0], args[1], gate) { Jobs = jobs, List = list };
    }

    private static bool SamePath(string a, string b)
        => a.Length > 0 && b.Length > 0
           && string.Equals(System.IO.Path.GetFullPath(a), System.IO.Path.GetFullPath(b), StringComparison.OrdinalIgnoreCase);

    private static WhyOptions? Fail(TextWriter error, string message)
    {
        error.WriteLine($"usage: {message}");
        return null;
    }
}
