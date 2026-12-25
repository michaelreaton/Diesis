// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.IO;
using System.Linq;
using System.Text.RegularExpressions;
using Diesis.Cli;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// A file states the type and the rules of a recursor, and they are compared with the derived ones. A
/// variable without a binder in them makes them wrong, whatever its number is. The comparison
/// once made a local for every number below it, and so one line of a file could take all the memory.
/// </summary>
public sealed class StatedRecursorVariableTests
{
    // The largest number Lean has for a variable, and one that Lean and the reader of the file refuse.
    private const int Largest = (1 << 20) - 2, Large = 100_000_000;

    /// <summary>The builtins up to the first family with two rules, with one term of its recursor replaced.</summary>
    private static (int Exit, string Out) Check(bool valueKernel, bool rule, string form, int variable)
    {
        string[] lines = LeanCorePrelude.Text().Split('\n');
        int at = Array.FindIndex(lines, line => line.Contains("\"inductive\":", StringComparison.Ordinal)
            && Regex.Count(line, "\"rhs\":") == 2 && Regex.Count(line, "\"rules\":") == 1);
        string record = lines[at];
        Group place = Regex.Match(record, rule ? "\"rhs\":(\\d+)" : "\"rules\":\\[.*?\\],\"type\":(\\d+)").Groups[1];
        Assert.True(place.Success);
        string[] before = lines[..at];
        int next = before.Select(line => Regex.Match(line, "\"ie\":(\\d+)")).Where(m => m.Success)
            .Max(m => int.Parse(m.Groups[1].Value, System.Globalization.CultureInfo.InvariantCulture)) + 1;
        string[] added = form switch
        {
            "as it is" => [],
            "alone" => [$$$"""{"bvar":{{{variable}}},"ie":{{{next}}}}"""],
            // As the type of the first binder, where the two are compared by definitional equality.
            _ =>
            [
                $$$"""{"bvar":{{{variable}}},"ie":{{{next}}}}""",
                rule
                    ? $$$"""{"ie":{{{next + 1}}},"lam":{"binderInfo":"default","body":{{{place.Value}}},"name":0,"type":{{{next}}}}}"""
                    : $$$"""{"forallE":{"binderInfo":"default","body":{{{place.Value}}},"name":0,"type":{{{next}}}},"ie":{{{next + 1}}}}""",
            ],
        };
        string term = added.Length == 0 ? place.Value : (next + added.Length - 1).ToString(System.Globalization.CultureInfo.InvariantCulture);
        string text = string.Join('\n', [.. before, .. added, record[..place.Index] + term + record[(place.Index + place.Length)..]]) + "\n";
        string path = Path.Combine(Directory.CreateTempSubdirectory("diesis-variable-").FullName, "export.ndjson");
        try
        {
            File.WriteAllText(path, text);
            (int exit, string output, _) = Diesis.Tests.Cli.RunWithKernel(valueKernel, "--check-export", path);
            return (exit, output);
        }
        finally { Directory.Delete(Path.GetDirectoryName(path)!, recursive: true); }
    }

    [Theory(Timeout = 60_000)]
    [InlineData(true, "alone", 0)]
    [InlineData(true, "alone", Largest)]
    [InlineData(true, "alone", Large)]
    [InlineData(true, "binder", 0)]
    [InlineData(true, "binder", Largest)]
    [InlineData(true, "binder", Large)]
    [InlineData(false, "alone", 0)]
    [InlineData(false, "alone", Largest)]
    [InlineData(false, "alone", Large)]
    [InlineData(false, "binder", 0)]
    [InlineData(false, "binder", Largest)]
    [InlineData(false, "binder", Large)]
    public async System.Threading.Tasks.Task A_variable_without_a_binder_is_refused_at_once(bool rule, string form, int variable)
    {
        foreach (bool valueKernel in new[] { true, false })
        {
            (int exit, string output) = await System.Threading.Tasks.Task.Run(() => Check(valueKernel, rule, form, variable));
            Assert.Equal(CheckExport.ExitRejected, exit);
            Assert.Contains(variable > Largest ? "A bound variable has the number" : "RecursorMismatch", output, StringComparison.Ordinal);
        }
    }

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void The_file_without_the_change_is_accepted(bool rule)
        => Assert.Equal(0, Check(true, rule, "as it is", 0).Exit);
}
