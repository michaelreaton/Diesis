// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Globalization;
using System.IO;

namespace Diesis.Cli.Compare;

/// <summary>The command line of <c>--compare</c>.</summary>
internal sealed class CompareOptions
{
    public const string Usage =
        "       diesis --compare <old.ndjson> <new.ndjson> [--jobs N|auto] [--all-theorems | --target NAME ...]\n" +
        "              [--allow-axioms NAME[=SHA256][,NAME[=SHA256]]...] [--json PATH] [--memory-limit BYTES]\n" +
        "              [--steps N|none] [--list N|all] [--width N]";

    /// <summary>
    /// Kernel steps for each proof that a rewritten declaration is equal to the old one. Running
    /// out reports a change, never an equality.
    /// </summary>
    public const long DefaultSteps = 1_000_000;

    public const int DefaultList = 20;
    public const int DefaultWidth = 200;

    private CompareOptions(string oldPath, string newPath, GateOptions shared)
    {
        OldPath = oldPath;
        NewPath = newPath;
        Shared = shared;
    }

    public string OldPath { get; }
    public string NewPath { get; }

    /// <summary>The options that mean what they mean to <c>--check-export</c>.</summary>
    public GateOptions Shared { get; }

    /// <summary>Whether targets were named. Otherwise the theorems of the old export are compared.</summary>
    public bool Named { get; private init; }

    /// <summary>Whether helpers and lemmas that only served other proofs count like any other theorem.</summary>
    public bool Every { get; private init; }

    public int Jobs { get; private init; } = 1;
    public long Steps { get; private init; } = DefaultSteps;

    /// <summary>The most entries of one list that are shown, on the screen and in the JSON report.</summary>
    public int List { get; private init; } = DefaultList;

    /// <summary>The most characters shown of one name or term.</summary>
    public int Width { get; private init; } = DefaultWidth;

    /// <summary>Parses what follows <c>--compare</c>; on a usage error writes it and returns null.</summary>
    public static CompareOptions? Parse(ReadOnlySpan<string> args, TextWriter error)
    {
        if (args.Length < 2 || args[0].StartsWith("--", StringComparison.Ordinal) || args[1].StartsWith("--", StringComparison.Ordinal))
            return Fail(error, "--compare needs the old export and the new one");

        var shared = new List<string>();
        bool named = false, every = false;
        int jobs = 1, list = DefaultList, width = DefaultWidth;
        long steps = DefaultSteps;
        for (int i = 2; i < args.Length; i++)
        {
            string option = args[i];
            if (option == "--all-theorems")
            {
                every = true;
                continue;
            }
            if (option is not ("--jobs" or "--target" or "--allow-axioms" or "--json" or "--memory-limit" or "--steps" or "--list" or "--width"))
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
                case "--steps":
                    if (value == "none") steps = TypeChecker.NoLimit;
                    else if (!TryCount(value, long.MaxValue, out steps))
                        return Fail(error, $"--steps needs a whole number from 1, or none, not '{value}'");
                    break;
                case "--list":
                {
                    long most = int.MaxValue;
                    if (value != "all" && !TryCount(value, int.MaxValue, out most))
                        return Fail(error, $"--list needs a whole number from 1, or all, not '{value}'");
                    list = (int)most;
                    break;
                }
                case "--width":
                {
                    // Room for the longest text doubles up in one string, which has an end.
                    if (!TryCount(value, int.MaxValue / 8, out long most))
                        return Fail(error, $"--width needs a whole number of characters from 1, not '{value}'");
                    width = (int)most;
                    break;
                }
                default:
                    named |= option == "--target";
                    shared.Add(option);
                    shared.Add(value);
                    break;
            }
        }
        if (named && every) return Fail(error, "--target and --all-theorems cannot be combined");
        if (!named) shared.Add("--all-theorems");
        if (GateOptions.Parse(shared.ToArray(), error) is not { } gate) return null;
        if (gate.JsonPath is { } json && (SamePath(json, args[0]) || SamePath(json, args[1])))
            return Fail(error, "--json would overwrite an export being compared");
        return new CompareOptions(args[0], args[1], gate) { Named = named, Every = every, Jobs = jobs, Steps = steps, List = list, Width = width };
    }

    private static bool SamePath(string a, string b)
        => a.Length > 0 && b.Length > 0 && string.Equals(Path.GetFullPath(a), Path.GetFullPath(b), StringComparison.OrdinalIgnoreCase);

    private static bool TryCount(string text, long most, out long count)
        => long.TryParse(text, NumberStyles.None, CultureInfo.InvariantCulture, out count) && count >= 1 && count <= most;

    private static CompareOptions? Fail(TextWriter error, string message)
    {
        error.WriteLine($"usage: {message}");
        return null;
    }
}
