// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Globalization;
using System.IO;
using System.Linq;
using System.Text.Json;

namespace Diesis.LargeFiles;

/// <summary>A small export, and what has to come out for it.</summary>
internal sealed record Test(string Name, string Outcome, string Path, string Sha256);

/// <summary>
/// Asks a checker about small wrong exports inside of a large one, at its beginning, in its middle and at its end. Beside each goes a part
/// of the same file that is right, at the same place. The checker has to reject the one and to accept the other.
/// </summary>
internal static class Program
{
    private const string Usage = """
        usage: Diesis.LargeFiles --run COMMAND --large FILE [options] TESTS
               Diesis.LargeFiles --copies N --of FILE --to FILE
          TESTS              exports, or a list of tests in JSON with "name", "outcome" and "path", such as current.json of scripts/arena-tests.py
          --run COMMAND      what a shell runs, with the file to check in $IN. Exit status 0 is accepted, 1 is rejected, 2 is declined
          --in DIRECTORY     where it runs (here)
          --programs PATH    a file or folder that the command runs or reads. May be there more than once. --report needs it
          --large FILE       the export to put them in
          --places A,B       beginning, middle, end (all three)
          --workers N        how many runs at the same time (1)
          --seconds N        the longest that a run may take (900)
          --only TEXT        only the tests with this in their name
          --part I/N         only each N-th test, from the I-th
          --right            the tests that are to be accepted, too. They go in whole
          --scratch FOLDER   where the large files are written (the folder for temporary files)
          --report FILE      a line of JSON for each run. A run that has its answer there, for the same contents of everything, is not made again
          --summary FILE     what was asked and what came out, as JSON
          --copies N         write a large export: N copies of a small one, each below a name of its own
        The exit status is 0 if each test that could be put in was rejected at each place, and its right part accepted there. It is 1 if something
        wrong was accepted, 2 if anything else is missing or not as it has to be, and 64 for a command that is not understood.
        """;

    private static readonly string[] Known = ["run", "in", "programs", "large", "places", "workers", "seconds", "only", "part", "right", "scratch", "report", "summary", "copies", "of", "to"];
    private static readonly string[] Places = ["beginning", "middle", "end"];

    public static int Main(string[] args)
    {
        var options = new Dictionary<string, string>();
        List<string> files = [], programs = [];
        for (int i = 0; i < args.Length; i++)
        {
            if (!args[i].StartsWith("--", StringComparison.Ordinal)) files.Add(args[i]);
            else if (!Known.Contains(args[i][2..])) return Wrong($"{args[i]} is not known.");
            else if (args[i] == "--right") options["right"] = "";
            else if (i + 1 == args.Length) return Wrong($"{args[i]} says nothing.");
            else if (args[i] == "--programs") programs.Add(args[++i]);
            else if (!options.TryAdd(args[i][2..], args[++i])) return Wrong($"{args[i - 1]} is there twice.");
        }
        try
        {
            if (options.TryGetValue("copies", out string? copies) && options.TryGetValue("of", out string? of) && options.TryGetValue("to", out string? to))
            {
                Copies.Write(File.ReadAllBytes(of), int.Parse(copies, CultureInfo.InvariantCulture), to);
                return 0;
            }
            if (!options.ContainsKey("run") || !options.ContainsKey("large") || files.Count == 0) return Wrong("");
            if (options.ContainsKey("report") && programs.Count == 0)
                return Wrong("A report is for one build of the checker, so --programs has to say what the command runs.");
            return Ask(options, files, programs);
        }
        catch (Exception e) when (e is IOException or InvalidDataException or JsonException or FormatException or UnauthorizedAccessException)
        {
            Console.Error.WriteLine(e.Message);
            return 2;
        }
    }

    private static int Wrong(string why)
    {
        Console.Error.WriteLine($"{why}\n{Usage}".TrimStart());
        return 64;
    }

    private static int Ask(Dictionary<string, string> options, List<string> files, List<string> programs)
    {
        int Number(string name, int otherwise) => options.TryGetValue(name, out string? text) ? int.Parse(text, CultureInfo.InvariantCulture) : otherwise;
        string[] places = options.TryGetValue("places", out string? some) ? some.Split(',') : Places;
        if (places.Except(Places).FirstOrDefault() is { } place) return Wrong($"There is no place '{place}'.");
        int[] part = [.. options.GetValueOrDefault("part", "1/1").Split('/').Select(static text => int.Parse(text, CultureInfo.InvariantCulture))];
        if (part is not [> 0, > 0] || part[0] > part[1]) return Wrong("--part needs two numbers, such as 1/12.");

        List<Test> tests = [.. files.SelectMany(TestsOf)
            .Where(test => test.Outcome == "reject" || (test.Outcome == "accept" && options.ContainsKey("right")))
            .Where(test => test.Name.Contains(options.GetValueOrDefault("only", ""), StringComparison.Ordinal))
            .Where((_, i) => i % part[1] == part[0] - 1)
            .Select(Read)];
        if (tests.GroupBy(static test => test.Name).FirstOrDefault(static group => group.Count() > 1) is { } twice) return Wrong($"Two tests have the name {twice.Key}.");

        string folder = Path.GetFullPath(options.GetValueOrDefault("in", "."));
        string scratch = Directory.CreateDirectory(Path.Combine(options.GetValueOrDefault("scratch", Path.GetTempPath()), $"large-{Guid.NewGuid():N}")).FullName;
        try
        {
            string largePath = options["large"];
            using var large = new LargeFile(largePath);
            Console.WriteLine($"{Path.GetFileName(largePath)}: {large.Total.Terms:N0} terms, {large.Places.Count - 1:N0} declarations. {tests.Count:N0} tests");
            using var questions = new Questions(large, Path.GetFileName(largePath), tests, [.. places.Distinct()],
                new Checker(options["run"], folder, TimeSpan.FromSeconds(Number("seconds", 900)), new Programs(folder, programs), scratch), options.GetValueOrDefault("report"));
            questions.Ask(Number("workers", 1));
            return questions.Conclude(options.GetValueOrDefault("summary"));
        }
        finally
        {
            Directory.Delete(scratch, recursive: true);
        }
    }

    private static IEnumerable<Test> TestsOf(string path)
    {
        if (!path.EndsWith(".json", StringComparison.Ordinal)) return [new(Path.GetFileNameWithoutExtension(path), "reject", path, "")];
        using JsonDocument list = JsonDocument.Parse(File.ReadAllBytes(path));
        return [.. list.RootElement.GetProperty("tests").EnumerateArray()
            .Select(static test => new Test(test.GetProperty("name").GetString()!, test.GetProperty("outcome").GetString()!, test.GetProperty("path").GetString() ?? "", ""))];
    }

    /// <summary>The test with what it says, or with nothing if it is a large file itself. One that is asked for and not there is an error.</summary>
    private static Test Read(Test test)
    {
        if (test.Path.Length == 0) throw new FileNotFoundException($"There is no file for the test {test.Name}.");
        return new FileInfo(test.Path).Length >= 64 << 20 ? test : test with { Sha256 = Contents.Of(File.ReadAllBytes(test.Path)) };
    }
}
