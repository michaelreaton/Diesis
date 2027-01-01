// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Globalization;
using System.IO;
using System.Linq;
using System.Reflection.Metadata.Ecma335;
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

    /// <summary>The method or its type has type parameters, and a model is for one concrete type at a time.</summary>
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
    /// <param name="subject">What the answers are about, behind the word of the program that gives them, as <see cref="LibraryCheck.Subject"/> says it. It stands in the first line.</param>
    /// <param name="methods">Each method that gets an answer. The first line says how many, so that a report with fewer answers is never taken for a whole one.</param>
    /// <exception cref="InvalidDataException">The file is about something else, such as an earlier build of the assembly or another part of it. Or it has an answer about something that is no method here, or a method in it does not have one start and one answer behind that.</exception>
    public Report(string path, string subject, IReadOnlyCollection<string> methods)
    {
        string first = string.Create(CultureInfo.InvariantCulture, $"about\t{subject}\t{methods.Count}");
        bool isNew = !File.Exists(path) || new FileInfo(path).Length == 0;
        if (!isNew && File.ReadLines(path).First() != first)
            throw new InvalidDataException($"{path} is about another build of the assembly, of a library beside it, of this program or of .NET, about another part, or about another number of inputs. Remove it, or name another file.");
        string? begun = null;
        foreach ((string method, string[]? answer) in isNew ? [] : Read(path))
        {
            if (!methods.Contains(method)) throw new InvalidDataException($"{path} has an answer about {method}, which is none of the methods that it is about. Remove it, or name another file.");
            _done.Add(method);
            if (answer is null) begun = method;
        }
        // A text that a method gives can have half of a character. The ordinary writer throws then, and the difference would be lost.
        _file = new StreamWriter(path, append: true, new UTF8Encoding(encoderShouldEmitUTF8Identifier: false, throwOnInvalidBytes: false)) { AutoFlush = true };
        if (isNew) _file.WriteLine(first);
        if (begun is not null) End(begun, Outcome.Died, 0, 0, "the process ended while the method ran");
    }

    /// <summary>The methods by the names that they have in a report. The number before it is the one that the file gives them, and no two have the same.</summary>
    public static Dictionary<string, CilMethod> Named(IEnumerable<CilMethod> methods) => methods.ToDictionary(static m => $"{MetadataTokens.GetToken(m.Handle):x} {m.Display}");

    /// <summary>Each method in a report, and the five parts of its answer. Only the last one may have none yet.</summary>
    /// <exception cref="InvalidDataException">A method does not have one start and one answer behind that, or the last line is not whole.</exception>
    private static List<(string Method, string[]? Answer)> Read(string path)
    {
        if (!EndsWithALine(path)) throw new InvalidDataException($"{path} ends in the middle of a line. Remove it, or name another file.");
        var found = new List<(string Method, string[]? Answer)>();
        var seen = new HashSet<string>();
        string? begun = null;
        foreach (string line in File.ReadLines(path).Skip(1))
        {
            string[] cells = line.Split('\t');
            bool begins = cells[0] == "begin";
            if (cells.Length != (begins ? 2 : 5) || (begins ? begun is not null || !seen.Add(cells[1]) : cells[1] != begun))
                throw new InvalidDataException($"{path} does not have one start and one answer for each method: {line}. Remove it, or name another file.");
            begun = begins ? cells[1] : null;
            if (!begins) found.Add((cells[1], cells));
        }
        if (begun is not null) found.Add((begun, null));
        return found;
    }

    private static bool EndsWithALine(string path)
    {
        using FileStream file = File.OpenRead(path);
        file.Seek(-1, SeekOrigin.End);
        return file.ReadByte() == '\n';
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

    /// <summary>What reports say together. The first line of each says whether the methods were run, or only asked about. A method for which there is no answer, or with which the process ended, is not one with a model.</summary>
    /// <exception cref="InvalidDataException">Some of the reports are of runs beside the models, and others only say which methods have one. Or one is no whole report.</exception>
    public static void Sum(IReadOnlyList<string> reports, TextWriter output)
    {
        string[][] about = [.. reports.Select(static path => File.ReadLines(path).FirstOrDefault("").Split('\t') is ["about", "check" or "count", _, _] first ? first
            : throw new InvalidDataException($"{path} does not say in its first line whether it is of 'check' or of 'count', and of how many methods. Make it again."))];
        if (about.Select(static a => a[1]).Distinct().Count() > 1) throw new InvalidDataException("Some of these reports are of 'check', and others of 'count'. Each kind has a sum of its own.");
        int methods = about.Sum(static a => Number(a[3]));
        (string Outcome, int Runs, int Shared, string About)[] all = [.. reports.SelectMany(Read).Select(static m => m.Answer).OfType<string[]>().Select(static a => (a[0], Number(a[2]), Number(a[3]), a[4]))];
        int Of(params Outcome[] outcomes) => all.Count(a => outcomes.Any(o => a.Outcome == o.ToString()));
        bool isCount = about.Any(static a => a[1] == "count");
        output.WriteLine(isCount
            ? $"{methods} methods, {Of(Outcome.Model, Outcome.Condition)} with a model, {Of(Outcome.Condition)} of them under a condition. None was run"
            : $"{methods} methods, {Of(Outcome.Same, Outcome.Different, Outcome.NotRun)} with a model, {Of(Outcome.Same, Outcome.Different)} of them run and compared, {all.Count(static a => a.Shared > 0)} also with one object in two places, {all.Sum(static a => (long)a.Runs)} runs");
        foreach (IGrouping<string, (string, int, int, string)> outcome in all.GroupBy(static a => a.Outcome).OrderBy(static g => g.Key, StringComparer.Ordinal)) output.WriteLine($"{outcome.Count(),8} {outcome.Key}");
        if (methods != all.Length) output.WriteLine($"{methods - all.Length,8} without an answer");
        if (isCount) return;
        output.WriteLine("Why a method with a model was not run:");
        foreach (var why in all.Where(static a => a.Outcome == nameof(Outcome.NotRun)).GroupBy(static a => a.About.Split(": ")[0]).OrderByDescending(static g => g.Count()))
            output.WriteLine($"{why.Count(),8} {why.Key}");
    }

    private static int Number(string text) => int.Parse(text, CultureInfo.InvariantCulture);
}
