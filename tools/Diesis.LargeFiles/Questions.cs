// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Concurrent;
using System.Collections.Generic;
using System.Globalization;
using System.IO;
using System.Linq;
using System.Runtime.ExceptionServices;
using System.Text.RegularExpressions;
using System.Threading.Tasks;

namespace Diesis.LargeFiles;

/// <summary>A small export that has to be rejected.</summary>
/// <param name="Name">What it is called in the report.</param>
/// <param name="Path">Where it lies.</param>
/// <param name="Sha256">What it has to be, if a list says so.</param>
internal sealed record Test(string Name, string Path, string? Sha256 = null);

/// <summary>One run of the checker: where in the large file, and with the wrong file or with its right part.</summary>
internal sealed record Row(string Place, string What, int At, int Exit, double Seconds, long Bytes, long Terms, int Declarations, string Said)
{
    public const string Alone = "alone", Wrong = "wrong", Right = "right";

    public bool AsExpected => Exit == (What == Right ? Answer.Accepted : Answer.Rejected);
}

/// <summary>A test and everything that was asked about it. If it could not be put in, it says why.</summary>
internal sealed record Asked(string Name, string Sha256, string? WhyNot, List<Row> Rows);

/// <summary>Puts each test into the large file at each place, and asks the checker.</summary>
internal sealed class Questions(LargeFile large, Checker checker)
{
    private static readonly string[] Places = ["beginning", "middle", "end"];

    public List<Asked> Ask(List<Test> tests, int workers)
    {
        var asked = new Asked[tests.Count];
        try
        {
            Parallel.ForEach(Partitioner.Create(Enumerable.Range(0, tests.Count), EnumerablePartitionerOptions.NoBuffering), new ParallelOptions { MaxDegreeOfParallelism = workers }, i => asked[i] = Ask(tests[i]));
        }
        catch (AggregateException e)
        {
            ExceptionDispatchInfo.Throw(e.InnerExceptions[0]);
        }
        return [.. asked];
    }

    private Asked Ask(Test test)
    {
        if (new FileInfo(test.Path).Length >= 64 << 20) return new(test.Name, "", "it is a large file itself", []);
        byte[] text = File.ReadAllBytes(test.Path);
        string hash = Contents.Of(text);
        if (test.Sha256 is not null && test.Sha256 != hash) throw new IOException($"{test.Path} is not the test {test.Name} of the list.");
        List<Row> rows = [];
        string? why;
        try
        {
            why = Put(test.Name, text, rows);
        }
        catch (InvalidDataException e)
        {
            why = e.Message;
        }
        return new(test.Name, hash, why, rows);
    }

    // Says why the test cannot be put in, or null.
    private string? Put(string name, byte[] text, List<Row> rows)
    {
        var small = new SmallFile(text);
        SmallFile.Plan plan = small.For(large);
        if (plan.WhyNot is { } why) return why;
        int[] places = [plan.Earliest, large.Middle(plan.Earliest), large.Places.Count - 1];
        if (places.Distinct().Count() < places.Length) return "there are not so many places behind what it shares with the large file";

        byte[] behindItsHeader = small.Alone(large.Header, small.Lines);
        Answer alone = checker.Check(behindItsHeader);
        if (alone.Exit == Answer.Accepted)
        {
            // Its own first line can be what is wrong. Then that line makes the difference, and the text without it is accepted each time.
            // A text that is accepted once and rejected once is no such case: something wrong was accepted.
            Answer own = text.AsSpan().SequenceEqual(behindItsHeader) ? alone : checker.Check(text);
            if (own.Exit != Answer.Accepted && checker.Check(behindItsHeader).Exit == Answer.Accepted)
            {
                if (own.Exit == Answer.Rejected) return "what is wrong is its first line, and the large file has its own";
                if (own.Exit == Answer.Declined) return "the checker declines it alone, and accepts it with the first line of the large file";
                Console.WriteLine($"NO ANSWER about {name} with its own first line");
                return null;
            }
            Note(new(Row.Alone, Row.Wrong, -1, alone.Exit, alone.Seconds, behindItsHeader.Length, small.Size(small.Lines).Terms, small.DeclarationsIn(plan, small.Lines), alone.Said));
            return null;
        }
        if (alone.Exit == Answer.Declined) return "the checker declines it alone";
        if (!alone.IsOne || RightPart(small, alone) is not { } right)
        {
            Console.WriteLine($"NO ANSWER about {name} alone");
            return null;
        }
        Counts first = large.Places[places[0]].Counts;
        if (small.Moved(plan, small.Lines, first).Written.SequenceEqual(small.Moved(plan, right, first).Written)) return "what is wrong in it is left out, because the large file has the same";
        foreach ((string place, int at) in Places.Zip(places))
        {
            foreach ((string what, int lines) in ((string, int)[])[(Row.Wrong, small.Lines), (Row.Right, right)])
            {
                string path = checker.NewPath();
                try
                {
                    // A declaration that the large file has already is left out. The numbers of names, levels and terms stay.
                    Counts size = small.Size(lines);
                    large.Write(path, at, from => small.Moved(plan, lines, from).Written.ToArray(), size);
                    Answer answer = checker.Check(path);
                    Note(new(place, what, at, answer.Exit, answer.Seconds, new FileInfo(path).Length, large.Total.Terms + size.Terms, small.DeclarationsIn(plan, lines), answer.Said));
                }
                finally
                {
                    File.Delete(path);
                }
            }
        }
        return null;

        void Note(Row row)
        {
            rows.Add(row);
            if (!row.AsExpected) Console.WriteLine($"{(row is { What: Row.Wrong, Exit: Answer.Accepted } ? "ACCEPTED" : "NOT AS EXPECTED")} {row.What} {name} {row.Place}: exit {row.Exit}, {row.Said}");
        }
    }

    // How many lines from the beginning of the file are right, which means that the checker accepts them alone. It says which declaration
    // is the first wrong one. Where that does not settle it, for a line that is no record, half of what is left is tried again and again.
    // The whole file was rejected, so it is never asked about again as a part of itself.
    // More may be right than what is found. Null if the checker gave no answer about one of the parts.
    private int? RightPart(SmallFile small, Answer alone)
    {
        bool answered = true;
        bool Accepted(int lines)
        {
            if (lines == 0) return true;
            Answer answer = checker.Check(small.Alone(large.Header, lines));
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
                else if (before + 1 == high || !Accepted(before + 1)) return answered ? before : null;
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

    /// <summary>Says what came out, and gives the exit status.</summary>
    public static int Conclude(List<Asked> asked)
    {
        foreach (IGrouping<string, string> why in asked.Where(static test => test.WhyNot is not null)
            .GroupBy(static test => Regex.Replace(test.WhyNot!, @"\S+ (?=without)|(?<=has a )\S+(?= of its)", "X"), static test => test.Name))
            Console.WriteLine($"not put in, {why.Count():N0}: {why.Key}: {string.Join(", ", why.Take(8))}");
        List<Row> rows = [.. asked.SelectMany(static test => test.Rows)];
        foreach (var group in rows.GroupBy(static row => (row.Place, row.What)))
            Console.WriteLine($"{group.Key.What} at the {group.Key.Place}: {group.Count():N0} runs, {group.Count(static row => row.Exit == Answer.Accepted):N0} accepted, {group.Count(static row => row.Exit == Answer.Rejected):N0} rejected");
        if (asked.Count(static test => test.Rows.Exists(static row => row is { What: Row.Right, Declarations: 0 })) is > 0 and var empty)
            Console.WriteLine($"{empty:N0} of the right parts have no declaration");

        // Each test at each place with both answers, so that no missing one can hide behind another.
        List<Asked> put = [.. asked.Where(static test => test.WhyNot is null)];
        int wanted = put.Count * Places.Length;
        int good = put.Sum(static test => Places.Count(place => test.Rows.FindAll(row => row.Place == place) is [{ What: Row.Wrong, AsExpected: true }, { What: Row.Right, AsExpected: true }]));
        Console.WriteLine($"{put.Count:N0} tests at {Places.Length} places: {good:N0} of {wanted:N0} as it has to be");
        return rows.Exists(static row => row is { What: Row.Wrong, Exit: Answer.Accepted }) ? 1 : good == wanted && good > 0 ? 0 : 2;
    }
}
