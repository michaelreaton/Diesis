// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Text;

namespace Diesis.Proving.Agreement;

/// <summary>What is known of one method after it was run beside its model.</summary>
internal enum Outcome
{
    /// <summary>Each run ended as the model says.</summary>
    Same,

    /// <summary>A run ended in another way than the model says.</summary>
    Different,

    /// <summary>There is no model.</summary>
    Refused,

    /// <summary>There is a model, and the method could not be run.</summary>
    NotRun,

    /// <summary>The process ended while the method ran.</summary>
    Died,

    /// <summary>The translator ended with an error, where it should have made a model or said what has none.</summary>
    Broken,

    /// <summary>There is a model. Nobody ran the method, and the three that follow are only counted too.</summary>
    Model,

    /// <summary>There is a model under a condition that Diesis names.</summary>
    Condition,

    /// <summary>There is no model because the method or its type has type parameters.</summary>
    Generic,
}

/// <summary>
/// The file with what was found. Each method has a line when it begins and one when it ends, both written at once: a method that takes the process with it has only the first.
/// </summary>
internal sealed class Report : IDisposable
{
    private readonly StreamWriter _file;
    private readonly HashSet<string> _done = [];

    /// <param name="path">The file. One that is there already goes on.</param>
    /// <param name="subject">What the answers are about. It stands in the first line.</param>
    /// <exception cref="InvalidDataException">The file is about something else, such as an earlier build of the assembly.</exception>
    public Report(string path, string subject)
    {
        string first = $"about\t{subject}";
        bool isNew = !File.Exists(path) || new FileInfo(path).Length == 0;
        if (!isNew && File.ReadLines(path).First() != first)
            throw new InvalidDataException($"{path} is about another build of the assembly, of a library beside it, of this program or of .NET, or about another number of inputs. Remove it, or name another file.");
        string? begun = null;
        if (!isNew)
        {
            foreach (string line in File.ReadLines(path).Skip(1))
            {
                string[] parts = line.Split('\t');
                if (parts[0] == "begin") begun = parts[1];
                else if (parts.Length > 1 && parts[1] == begun) begun = null;
                if (parts.Length > 1) _done.Add(parts[1]);
            }
        }
        // A text that a method gives can have half of a character. The ordinary writer throws then, and the difference would be lost.
        _file = new StreamWriter(path, append: true, new UTF8Encoding(encoderShouldEmitUTF8Identifier: false, throwOnInvalidBytes: false)) { AutoFlush = true };
        if (isNew) _file.WriteLine(first);
        if (begun is not null) End(begun, Outcome.Died, 0, 0, "the process ended while the method ran");
    }

    public bool IsDone(string method) => _done.Contains(method);

    public void Begin(string method) => _file.WriteLine($"begin\t{method}");

    /// <param name="method">The method.</param>
    /// <param name="outcome">How it ended.</param>
    /// <param name="runs">How often it was run and compared.</param>
    /// <param name="shared">In how many of these runs one object was in two places.</param>
    /// <param name="about">The difference, or why it was not run.</param>
    public void End(string method, Outcome outcome, int runs, int shared, string about)
        => _file.WriteLine(string.Join('\t', outcome, method, runs, shared, about.ReplaceLineEndings(" ").Replace('\t', ' ')));

    public void Dispose() => _file.Dispose();

    /// <summary>The methods in a report for which there is no answer, because the translator ended with an error or took the process with it. That is a fault of ours, and never a method without a model.</summary>
    public static IEnumerable<string> Faults(string path)
        => File.ReadLines(path).Select(static l => l.Split('\t')).Where(static p => p[0] is nameof(Outcome.Broken) or nameof(Outcome.Died)).Select(static p => $"{p[1]}: {p[^1]}");

    public static void Sum(IReadOnlyList<string> reports, TextWriter output)
    {
        (string Outcome, int Runs, int Shared, string About)[] all = [.. reports.SelectMany(File.ReadLines).Select(static l => l.Split('\t')).Where(static p => p.Length == 5)
            .Select(static p => (p[0], int.Parse(p[2], System.Globalization.CultureInfo.InvariantCulture), int.Parse(p[3], System.Globalization.CultureInfo.InvariantCulture), p[4]))];
        int models = all.Count(static a => a.Outcome is not (nameof(Outcome.Refused) or nameof(Outcome.Broken))), compared = all.Count(static a => a.Outcome is nameof(Outcome.Same) or nameof(Outcome.Different));
        output.WriteLine($"{all.Length} methods, {models} with a model, {compared} of them run and compared, {all.Count(static a => a.Shared > 0)} also with one object in two places, {all.Sum(static a => (long)a.Runs)} runs");
        foreach (IGrouping<string, (string, int, int, string)> outcome in all.GroupBy(static a => a.Outcome).OrderBy(static g => g.Key, StringComparer.Ordinal)) output.WriteLine($"{outcome.Count(),8} {outcome.Key}");
        output.WriteLine("Why a method with a model was not run:");
        foreach (var why in all.Where(static a => a.Outcome is nameof(Outcome.NotRun) or nameof(Outcome.Died)).GroupBy(static a => a.About.Split(": ")[0]).OrderByDescending(static g => g.Count()))
            output.WriteLine($"{why.Count(),8} {why.Key}");
    }
}
