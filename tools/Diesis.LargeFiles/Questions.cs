// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Concurrent;
using System.Collections.Generic;
using System.Globalization;
using System.IO;
using System.Linq;
using System.Runtime.ExceptionServices;
using System.Text;
using System.Text.Json;
using System.Text.RegularExpressions;
using System.Threading;
using System.Threading.Tasks;

namespace Diesis.LargeFiles;

/// <summary>One run of the checker. The key says to what its answer belongs: the contents of the large file, of the test and of the programs, and the command.</summary>
internal sealed record Row(string Key, string Test, string Large, string Place, string What, int At, int Exit, double Seconds, long Bytes, long HostTerms, long Terms, int Declarations, string Said)
{
    public const string Alone = "alone", Wrong = "wrong", Right = "right";

    public bool AsExpected => Exit == (What == Right ? Answer.Accepted : Answer.Rejected);
}

/// <summary>Puts each test into the large file at each place, asks the checker, and says at the end whether every answer is there and as it has to be.</summary>
internal sealed class Questions : IDisposable
{
    private static readonly JsonSerializerOptions Spaced = new() { WriteIndented = true };

    private readonly Lock _writing = new();
    private readonly LargeFile _large;
    private readonly string _largeName;
    private readonly List<Test> _tests;
    private readonly string[] _places;
    private readonly Checker _checker;
    private readonly FileStream? _report;
    private readonly long _before;
    private readonly Dictionary<string, string> _keys;

    // An answer counts, also a wrong one, and is never asked for again. What ended without one is.
    private readonly List<Row> _rows = [];
    private readonly ConcurrentDictionary<string, string> _not = new();
    private readonly int _again;

    public Questions(LargeFile large, string largeName, List<Test> tests, string[] places, Checker checker, string? report)
    {
        (_large, _largeName, _tests, _places, _checker) = (large, largeName, tests, places, checker);
        string self = typeof(Questions).Module.ModuleVersionId.ToString();
        _keys = tests.ToDictionary(static test => test.Name, test => Contents.Of(large.Contents, test.Sha256, checker.Command, checker.Folder, checker.Programs.Hash, self));
        if (report is null) return;

        // Nobody else can write into it as long as this one runs.
        _report = new FileStream(report, FileMode.OpenOrCreate, FileAccess.ReadWrite, FileShare.None);
        byte[] text = new byte[_report.Length];
        _report.ReadExactly(text);
        // A last line that was cut off says nothing, and the next one must not stand behind it.
        _before = text.AsSpan().LastIndexOf((byte)'\n') + 1;
        _report.SetLength(_before);
        foreach (string line in Encoding.UTF8.GetString(text, 0, (int)_before).Split('\n', StringSplitOptions.RemoveEmptyEntries))
        {
            Row row = JsonSerializer.Deserialize<Row>(line)!;
            if (row.Key is null || _keys.GetValueOrDefault(row.Test) != row.Key) continue;
            if (row.Exit is Answer.Accepted or Answer.Rejected) _rows.Add(row); else _again++;
        }
    }

    public void Dispose() => _report?.Dispose();

    public void Ask(int workers)
    {
        try
        {
            Parallel.ForEach(Partitioner.Create(_tests, EnumerablePartitionerOptions.NoBuffering), new ParallelOptions { MaxDegreeOfParallelism = workers }, Ask);
        }
        catch (AggregateException e)
        {
            ExceptionDispatchInfo.Throw(e.InnerExceptions[0]);
        }
    }

    private void Ask(Test test)
    {
        try
        {
            if (Put(test) is { } why) _not[test.Name] = why;
        }
        catch (InvalidDataException e)
        {
            _not[test.Name] = e.Message;
        }
    }

    private static string[] Kinds(Test test) => test.Outcome == "accept" ? [Row.Right] : [Row.Wrong, Row.Right];

    private List<Row> Rows(Test test, string place, string what)
    {
        lock (_writing) return [.. _rows.Where(row => row.Test == test.Name && row.Place == place && row.What == what)];
    }

    // Says why the test cannot be put in, or null.
    private string? Put(Test test)
    {
        if (_places.All(place => Kinds(test).All(what => Rows(test, place, what).Count > 0))) return null;
        if (test.Sha256.Length == 0) return "it is a large file itself";
        byte[] text = File.ReadAllBytes(test.Path);
        if (Contents.Of(text) != test.Sha256) throw new IOException($"{test.Path} has changed since it was read first.");
        var small = new SmallFile(text);
        SmallFile.Plan plan = small.For(_large);
        if (plan.WhyNot is { } why) return why;
        int[] places = [.. _places.Select(place => place switch { "beginning" => plan.Earliest, "middle" => _large.Middle(plan.Earliest), _ => _large.Places.Count - 1 })];
        if (places.Distinct().Count() < places.Length) return "there are not so many places behind what it shares with the large file";

        int right = small.Lines;
        if (test.Outcome != "accept")
        {
            Answer alone = _checker.Check(small.Alone(_large.Header, small.Lines));
            if (alone.Exit == Answer.Accepted)
            {
                Answer own = _checker.Check(text);
                if (own.Exit == Answer.Rejected) return "what is wrong is its first line, and the large file has its own";
                if (own.Exit == Answer.Declined) return "the checker declines it alone, and accepts it with the first line of the large file";
                Note(new(_keys[test.Name], test.Name, _largeName, Row.Alone, Row.Wrong, -1, own.Exit, own.Seconds, text.Length, 0, small.Size(small.Lines).Terms, small.DeclarationsIn(plan, small.Lines), own.Said));
                return null;
            }
            if (alone.Exit == Answer.Declined) return "the checker declines it alone";
            if (!alone.IsOne || RightPart(small, alone) is not { } lines)
            {
                Console.WriteLine($"NO ANSWER about {test.Name} alone");
                return null;
            }
            right = lines;
        }
        foreach ((string place, int at) in _places.Zip(places))
        {
            foreach (string what in Kinds(test))
            {
                if (Rows(test, place, what).Count > 0) continue;
                int lines = what == Row.Wrong ? small.Lines : right;
                string path = _checker.NewPath();
                try
                {
                    // A declaration that the large file has already is left out. The numbers of names, levels and terms stay.
                    Counts size = small.Size(lines);
                    _large.Write(path, at, from => small.Moved(plan, lines, from).Written.ToArray(), size);
                    Answer answer = _checker.Check(path);
                    Note(new(_keys[test.Name], test.Name, _largeName, place, what, at, answer.Exit, answer.Seconds, new FileInfo(path).Length, _large.Total.Terms, _large.Total.Terms + size.Terms,
                        small.DeclarationsIn(plan, lines), answer.Said));
                }
                finally
                {
                    File.Delete(path);
                }
            }
        }
        return null;
    }

    // How many lines from the beginning of the file are right, which means that the checker accepts them alone. It says which declaration
    // is the first wrong one. Where that does not settle it, for a line that is no record, half of what is left is tried again and again.
    // More may be right than what is found. Null if the checker gave no answer about one of the parts.
    private int? RightPart(SmallFile small, Answer alone)
    {
        bool answered = true;
        bool Accepted(int lines)
        {
            if (lines == 0) return true;
            Answer answer = _checker.Check(small.Alone(_large.Header, lines));
            answered &= answer.IsOne;
            return answer.Exit == Answer.Accepted;
        }

        int low = 0, high = small.Lines;
        if (Regex.Match(alone.Output, @"FIRST FAILURE: .* index=(\d+)/") is { Success: true } first)
        {
            int before = small.LinesBefore(int.Parse(first.Groups[1].Value, CultureInfo.InvariantCulture));
            if (before < high)
            {
                if (!Accepted(before)) high = before;
                else if (!Accepted(before + 1)) return answered ? before : null;
                else low = before + 1;
            }
        }
        while (high - low > 1)
        {
            int middle = (low + high) / 2;
            if (Accepted(middle)) low = middle; else high = middle;
        }
        return answered ? low : null;
    }

    private void Note(Row row)
    {
        lock (_writing)
        {
            if (row.Exit is Answer.Accepted or Answer.Rejected) _rows.Add(row);
            _report?.Write(Encoding.UTF8.GetBytes(JsonSerializer.Serialize(row) + "\n"));
            _report?.Flush();
            if (!row.AsExpected)
                Console.WriteLine($"{(row is { What: Row.Wrong, Exit: Answer.Accepted } ? "ACCEPTED" : "NOT AS EXPECTED")} {row.What} {row.Test} {row.Place}: exit {row.Exit}, {row.Said}");
        }
    }

    /// <summary>Says what came out, and gives the exit status.</summary>
    /// <param name="summary">The file to write it to as well, or null.</param>
    public int Conclude(string? summary)
    {
        if (!_checker.Programs.AreTheSame())
        {
            // When it happened is not known, so no answer of this time counts.
            _report?.SetLength(_before);
            throw new IOException("A program of the checker has changed since the beginning. Nothing that it said counts.");
        }
        foreach (IGrouping<string, string> why in _not.GroupBy(static not => Regex.Replace(not.Value, @"\S+ (?=without)|(?<=has a )\S+(?= of its)", "X"), static not => not.Key))
            Console.WriteLine($"not put in, {why.Count():N0}: {why.Key}: {string.Join(", ", why.Order(StringComparer.Ordinal).Take(8))}");
        foreach (var group in _rows.GroupBy(static row => (row.Place, row.What)).OrderBy(static group => group.Key.ToString(), StringComparer.Ordinal))
            Console.WriteLine($"{group.Key.What} at the {group.Key.Place}: {group.Count():N0} runs, {group.Count(static row => row.Exit == Answer.Accepted):N0} accepted, {group.Count(static row => row.Exit == Answer.Rejected):N0} rejected");
        if (_rows.Where(static row => row.What == Row.Right && row.Declarations == 0).Select(static row => row.Test).Distinct().Count() is > 0 and var empty)
            Console.WriteLine($"{empty:N0} of the right parts have no declaration");
        if (_again > 0) Console.WriteLine($"{_again:N0} runs had ended without an answer before, and were asked again");

        // Each test at each place with all that belongs to it there, so that no missing answer can hide behind another one.
        List<Test> put = [.. _tests.Where(test => !_not.ContainsKey(test.Name))];
        int wanted = put.Count * _places.Length;
        int good = put.Sum(test => _places.Count(place => Kinds(test).All(what => Rows(test, place, what) is { Count: > 0 } rows && rows.TrueForAll(static row => row.AsExpected))));
        bool accepted = _rows.Exists(static row => row is { What: Row.Wrong, Exit: Answer.Accepted });
        int exit = accepted ? 1 : good == wanted && good > 0 ? 0 : 2;
        Console.WriteLine($"{put.Count:N0} tests at {_places.Length} places: {good:N0} of {wanted:N0} as it has to be");
        if (summary is not null)
        {
            var said = new
            {
                Large = _largeName,
                LargeSha256 = _large.Contents,
                HostTerms = _large.Total.Terms,
                HostDeclarations = _large.Places.Count - 1,
                _checker.Command,
                _checker.Folder,
                Programs = _checker.Programs.Hash,
                Places = _places,
                Tests = _tests.Select(test => new { test.Name, test.Outcome, test.Sha256, Key = _keys[test.Name], WhyNot = _not.GetValueOrDefault(test.Name) }),
                Good = good,
                Wanted = wanted,
                Again = _again,
                Exit = exit,
            };
            Whole.Write(summary, file => JsonSerializer.Serialize(file, said, Spaced), overwrite: true);
        }
        return exit;
    }
}
