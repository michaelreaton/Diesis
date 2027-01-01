// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Concurrent;
using System.Collections.Generic;
using System.Diagnostics;
using System.Globalization;
using System.IO;
using System.Linq;
using System.Security.Cryptography;
using System.Text.Json;
using System.Text.RegularExpressions;
using System.Threading;
using System.Threading.Tasks;

namespace Diesis.LargeFiles;

/// <summary>
/// Asks a checker about small wrong exports inside of a large one, at its beginning, in its middle and at its end. Beside each
/// goes the longest part of the same file that is right, at the same place. The checker has to reject the one and to accept the other.
/// The exit status is 0 if it did so each time, 1 if it accepted something wrong, and 2 if it gave another answer somewhere.
/// </summary>
internal static class Program
{
    private const string Usage = """
        usage: Diesis.LargeFiles --run COMMAND --large FILE [options] TESTS
               Diesis.LargeFiles --copies N --of FILE --to FILE
          TESTS              exports, or a list of tests in JSON with "name", "outcome" and "path", such as current.json of scripts/arena-tests.py
          --run COMMAND      what a shell runs, with the file to check in $IN. Exit status 0 is accepted, 1 is rejected
          --in DIRECTORY     where it runs (here)
          --large FILE       the export to put them in
          --places A,B       beginning, middle, end (all three)
          --workers N        how many runs at the same time (1)
          --seconds N        the longest that a run may take (900)
          --only TEXT        only the tests with this in their name
          --part I/N         only each N-th test, from the I-th
          --right            the tests that are to be accepted, too. They go in whole
          --scratch FOLDER   where the large files are written (the folder for temporary files)
          --report FILE      a line of JSON for each run. What it has already is not run again
          --copies N         write a large export: N copies of a small one, each below a name of its own
        """;

    private sealed record Test(string Name, string Outcome, string Path);

    private sealed record Row(string Test, string Large, string Place, string What, int Exit, double Seconds, long Bytes, long Terms, string Said)
    {
        public bool AsExpected => What switch { "right" => Exit == 0, "wrong" => Exit == 1, _ => true };
    }

    private sealed record Answer(int Exit, string Said, double Seconds, string Output);

    public static int Main(string[] args)
    {
        var options = new Dictionary<string, string>();
        List<string> files = [];
        for (int i = 0; i < args.Length; i++)
        {
            if (args[i] == "--right") options["right"] = "";
            else if (!args[i].StartsWith("--", StringComparison.Ordinal)) files.Add(args[i]);
            else if (i + 1 < args.Length) options[args[i][2..]] = args[++i];
        }
        if (options.TryGetValue("copies", out string? copies) && options.TryGetValue("of", out string? of) && options.TryGetValue("to", out string? to))
        {
            Copies.Write(File.ReadAllBytes(of), int.Parse(copies, CultureInfo.InvariantCulture), to);
            return 0;
        }
        if (!options.TryGetValue("run", out string? command) || !options.TryGetValue("large", out string? largePath) || files.Count == 0)
        {
            Console.Error.WriteLine(Usage);
            return 64;
        }

        string[] part = options.GetValueOrDefault("part", "1/1").Split('/');
        List<Test> tests = [.. files.SelectMany(TestsOf)
            .Where(test => test.Outcome == "reject" || (test.Outcome == "accept" && options.ContainsKey("right")))
            .Where(test => test.Name.Contains(options.GetValueOrDefault("only", ""), StringComparison.Ordinal))
            .Where((_, i) => i % int.Parse(part[1], CultureInfo.InvariantCulture) == int.Parse(part[0], CultureInfo.InvariantCulture) - 1)];
        string scratch = Directory.CreateDirectory(Path.Combine(options.GetValueOrDefault("scratch", Path.GetTempPath()), $"large-{Guid.NewGuid():N}")).FullName;
        try
        {
            using var large = new LargeFile(largePath);
            Console.WriteLine($"{Path.GetFileName(largePath)}: {large.Total.Terms:N0} terms, {large.Places.Count - 1:N0} declarations. {tests.Count:N0} tests");
            var run = new Run(large, Path.GetFileName(largePath), command, options.GetValueOrDefault("in", "."), TimeSpan.FromSeconds(int.Parse(options.GetValueOrDefault("seconds", "900"), CultureInfo.InvariantCulture)),
                scratch, options.GetValueOrDefault("places", "beginning,middle,end").Split(','), options.GetValueOrDefault("report"));
            Parallel.ForEach(Partitioner.Create(tests, EnumerablePartitionerOptions.NoBuffering),
                new ParallelOptions { MaxDegreeOfParallelism = int.Parse(options.GetValueOrDefault("workers", "1"), CultureInfo.InvariantCulture) }, run.Ask);
            return run.Conclude();
        }
        finally
        {
            Directory.Delete(scratch, recursive: true);
        }
    }

    private static IEnumerable<Test> TestsOf(string path)
    {
        if (!path.EndsWith(".json", StringComparison.Ordinal)) return [new(Path.GetFileNameWithoutExtension(path), "reject", path)];
        using JsonDocument list = JsonDocument.Parse(File.ReadAllBytes(path));
        // The large ones are no tests to put in.
        return [.. list.RootElement.GetProperty("tests").EnumerateArray()
            .Select(test => new Test(test.GetProperty("name").GetString()!, test.GetProperty("outcome").GetString()!, test.GetProperty("path").GetString() ?? ""))
            .Where(test => test.Path.Length > 0 && new FileInfo(test.Path).Length < 64 << 20)];
    }

    private sealed class Run(LargeFile large, string largeName, string command, string folder, TimeSpan limit, string scratch, string[] places, string? report)
    {
        private readonly Lock _writing = new();
        private readonly List<Row> _rows = [.. report is not null && File.Exists(report)
            ? File.ReadLines(report).Select(line => JsonSerializer.Deserialize<Row>(line)!).Where(row => row.Large == largeName) : []];

        private readonly ConcurrentBag<(string Test, string Why)> _not = [];
        private readonly string _files = scratch;
        private int _number;

        public void Ask(Test test)
        {
            try
            {
                Put(test);
            }
            catch (InvalidDataException e)
            {
                _not.Add((test.Name, e.Message));
            }
        }

        private void Put(Test test)
        {
            string Key(string place, string what) => string.Join('\n', test.Name, place, what);
            HashSet<string> done;
            lock (_writing) done = [.. _rows.Where(row => row.Test == test.Name).Select(row => Key(row.Place, row.What))];
            string[] kinds = test.Outcome == "accept" ? ["right"] : ["wrong", "right"];
            if (places.All(place => kinds.All(what => done.Contains(Key(place, what))))) return;

            var small = new SmallFile(File.ReadAllBytes(test.Path));
            SmallFile.Plan plan = small.For(large);
            if (plan.WhyNot is { } why)
            {
                _not.Add((test.Name, why));
                return;
            }
            int right = small.Lines;
            if (test.Outcome != "accept")
            {
                Answer alone = Check(small.Alone(large.Header, small.Lines));
                Note(new(test.Name, largeName, "alone", "wrong", alone.Exit, alone.Seconds, 0, small.Size(small.Lines).Terms, alone.Said), again: true);
                if (alone.Exit == 1) right = LongestRight(small, alone);
                else if (alone.Exit == 0) { _not.Add((test.Name, "alone, with the first line of the large file, it is accepted")); return; }
            }
            foreach (string place in places)
            {
                int at = place switch
                {
                    "beginning" => plan.Earliest,
                    "middle" => large.Middle(plan.Earliest),
                    "end" => large.Places.Count - 1,
                    _ => throw new ArgumentException($"There is no place '{place}'."),
                };
                foreach (string what in kinds)
                {
                    if (done.Contains(Key(place, what))) continue;
                    int lines = what == "wrong" ? small.Lines : right;
                    // A declaration that the large file has already is left out. The numbers of names, levels and terms stay.
                    string path = Path.Combine(_files, $"{Interlocked.Increment(ref _number)}.ndjson");
                    Counts size = small.Size(lines);
                    large.Write(path, at, from => small.Moved(plan, lines, from).Written.ToArray(), size);
                    Answer answer = Check(path);
                    Note(new(test.Name, largeName, place, what, answer.Exit, answer.Seconds, new FileInfo(path).Length, large.Total.Terms + size.Terms, answer.Said));
                    File.Delete(path);
                }
            }
        }

        // How many lines of the file the checker accepts. It says which declaration is the first wrong one. Where that does not
        // settle it, for a line that is no record, half of what is left is tried again and again.
        private int LongestRight(SmallFile small, Answer alone)
        {
            bool Accepted(int lines) => lines == 0 || Check(small.Alone(large.Header, lines)).Exit == 0;
            int low = 0, high = small.Lines;
            if (Regex.Match(alone.Output, @"FIRST FAILURE: .* index=(\d+)/") is { Success: true } first)
            {
                int before = small.LinesBefore(int.Parse(first.Groups[1].Value, CultureInfo.InvariantCulture));
                if (before < high)
                {
                    if (!Accepted(before)) high = before;
                    else if (!Accepted(before + 1)) return before;
                    else low = before + 1;
                }
            }
            while (high - low > 1)
            {
                int middle = (low + high) / 2;
                if (Accepted(middle)) low = middle; else high = middle;
            }
            return low;
        }

        private Answer Check(byte[] text)
        {
            string path = Path.Combine(_files, $"{Interlocked.Increment(ref _number)}.ndjson");
            File.WriteAllBytes(path, text);
            try { return Check(path); }
            finally { File.Delete(path); }
        }

        private Answer Check(string path)
        {
            var start = new ProcessStartInfo("bash", ["-c", command]) { WorkingDirectory = folder, RedirectStandardOutput = true, RedirectStandardError = true };
            foreach (string name in start.Environment.Keys.Where(static name => name.StartsWith("DIESIS_", StringComparison.Ordinal) || name.StartsWith("DOTNET_TC", StringComparison.Ordinal)).ToArray())
                start.Environment.Remove(name);
            start.Environment["IN"] = path;
            var watch = Stopwatch.StartNew();
            using Process process = Process.Start(start)!;
            Task<string> error = process.StandardError.ReadToEndAsync(), output = process.StandardOutput.ReadToEndAsync();
            if (!process.WaitForExit(limit)) process.Kill(entireProcessTree: true);
            process.WaitForExit();
            string text = output.Result + error.Result;
            return new(process.ExitCode, Said(text), Math.Round(watch.Elapsed.TotalSeconds, 2), text);
        }

        // The lines that say where it was checked and why it was not accepted.
        private static string Said(string output) => string.Join(" | ", output.Split('\n').Select(static line => line.Trim()).Where(static line =>
            line.Contains("Checking again on one thread", StringComparison.Ordinal) || line.Contains("FIRST ", StringComparison.Ordinal)
            || line.Contains("declarations registered and", StringComparison.Ordinal) || line.StartsWith("VERDICT", StringComparison.Ordinal)
            || line.StartsWith("REJECTED", StringComparison.Ordinal) || line.StartsWith("DECLINED", StringComparison.Ordinal)
            || line.Contains("ERROR", StringComparison.Ordinal)).Select(static line => line.Length > 300 ? line[..300] : line));

        private void Note(Row row, bool again = false)
        {
            lock (_writing)
            {
                if (again) _rows.RemoveAll(other => other.Test == row.Test && other.Place == row.Place && other.What == row.What);
                _rows.Add(row);
                if (report is not null && !again) File.AppendAllText(report, JsonSerializer.Serialize(row) + "\n");
                if (!row.AsExpected) Console.WriteLine($"{(row is { What: "wrong", Exit: 0 } ? "ACCEPTED" : "NOT AS EXPECTED")} {row.What} {row.Test} {row.Place}: exit {row.Exit}, {row.Said}");
            }
        }

        public int Conclude()
        {
            foreach (IGrouping<string, (string Test, string Why)> why in _not.GroupBy(static not => Regex.Replace(not.Why, @"\S+ (?=without)|(?<=has a )\S+(?= of its)", "X")))
                Console.WriteLine($"not put in, {why.Count():N0}: {why.Key}: {string.Join(", ", why.Select(static not => not.Test).Order(StringComparer.Ordinal).Take(8))}");
            foreach (var group in _rows.GroupBy(static row => (row.Place, row.What)).OrderBy(static group => group.Key.ToString(), StringComparer.Ordinal))
                Console.WriteLine($"{group.Key.What} at the {group.Key.Place}: {group.Count():N0} runs, {group.Count(static row => row.Exit == 0):N0} accepted, "
                    + $"{group.Count(static row => row.Exit == 1):N0} rejected, {group.Count(static row => row.Exit is not (0 or 1)):N0} without an answer");
            if (_rows.Any(static row => row is { What: "wrong", Exit: 0 } && row.Place != "alone")) return 1;
            return _rows.TrueForAll(static row => row.AsExpected) ? 0 : 2;
        }
    }
}
