// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Globalization;
using System.IO;
using System.Linq;
using System.Text.Json;

namespace Diesis.LargeFiles;

/// <summary>
/// Asks a checker about small wrong exports inside of a large one, at its beginning, in its middle and at its end. Beside each goes a part
/// of the same file that is right, at the same place. The checker has to reject the one and to accept the other.
/// </summary>
internal static class Program
{
    private const string Usage = """
        usage: Diesis.LargeFiles --run COMMAND --large FILE [options] TESTS
               Diesis.LargeFiles --copies N --of FILE --to FILE
          TESTS              exports, or a list of tests in JSON with "name", "outcome" and "path", such as current.json of scripts/arena-tests.py.
                             Of a list, those with the outcome "reject" are taken
          --run COMMAND      what a shell runs, with the file to check in $IN. Exit status 0 is accepted, 1 is rejected, 2 is declined
          --programs PATH    a file or folder that the command runs or reads. It is copied, and the command runs beside the copy. May be there
                             more than once. --report needs it
          --in FOLDER        where the paths of --programs begin (here)
          --large FILE       the export to put them in
          --workers N        how many runs at the same time (1)
          --seconds N        the longest that a run may take (900)
          --scratch FOLDER   where the copy and the large files are written (the folder for temporary files)
          --report FILE      a new file for what was asked and what came out, as JSON
          --copies N         write a large export: N copies of a small one, each below a name of its own
        The exit status is 0 if each test that could be put in was rejected at each place, and its right part accepted there. It is 1 if something
        wrong was accepted, 2 if anything else is missing or not as it has to be, and 64 for a command that is not understood, and on Windows.
        """;

    private static readonly string[] Known = ["run", "in", "programs", "large", "workers", "seconds", "scratch", "report", "copies", "of", "to"];
    private static readonly string[] ToWrite = ["copies", "of", "to"];
    private static readonly JsonSerializerOptions Spaced = new() { WriteIndented = true };

    public static int Main(string[] args) => Run(args, OperatingSystem.IsWindows());

    public static int Run(string[] args, bool onWindows)
    {
        // What "bash" starts there is often a WSL without a Linux in it. Then the checker has no answer about anything, and nothing says why.
        if (onWindows) return Wrong("This program asks checkers in the way of the Kernel Arena, with bash on Linux. It does not run on Windows. There it can be used inside of WSL, the Linux that Windows can have.");
        var options = new Dictionary<string, string>();
        List<string> files = [], programs = [];
        for (int i = 0; i < args.Length; i++)
        {
            if (!args[i].StartsWith("--", StringComparison.Ordinal)) files.Add(args[i]);
            else if (!Known.Contains(args[i][2..])) return Wrong($"{args[i]} is not known.");
            else if (i + 1 == args.Length) return Wrong($"{args[i]} says nothing.");
            else if (args[i] == "--programs") programs.Add(args[++i]);
            else if (!options.TryAdd(args[i][2..], args[++i])) return Wrong($"{args[i - 1]} is there twice.");
        }
        try
        {
            if (ToWrite.Any(options.ContainsKey))
            {
                // With a checker beside it, its exit status 0 would look like a test that was passed.
                if (options.Count != ToWrite.Length || !ToWrite.All(options.ContainsKey) || files.Count + programs.Count > 0) return Wrong("--copies, --of and --to write a file and ask nobody. They go together, and nothing else goes with them.");
                (string copies, string of, string to) = (options["copies"], options["of"], options["to"]);
                Copies.Write(File.ReadAllBytes(of), int.Parse(copies, CultureInfo.InvariantCulture), to);
                return 0;
            }
            if (!options.ContainsKey("run") || !options.ContainsKey("large") || files.Count == 0) return Wrong("");
            if (options.ContainsKey("report") && programs.Count == 0) return Wrong("A report is about one build of the checker, so --programs has to say what the command runs.");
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
        // Each path is made a whole one here, and everybody gets that one.
        string largePath = Path.GetFullPath(options["large"]), largeName = Path.GetFileName(largePath);
        string? report = options.TryGetValue("report", out string? path) ? Path.GetFullPath(path) : null;
        if (File.Exists(report)) throw new IOException($"{report} is there already. A report is about one call.");
        string from = Path.GetFullPath(options.GetValueOrDefault("in", "."));
        if (programs.Count > 0 && options["run"].Contains(from, StringComparison.Ordinal)) return Wrong($"The command names {from}. It runs in a copy of what it needs from there, so it has to name its programs without that folder.");
        List<Test> tests = [.. files.SelectMany(TestsOf)];
        if (tests.GroupBy(static test => test.Name).FirstOrDefault(static group => group.Count() > 1) is { } twice) return Wrong($"Two tests have the name {twice.Key}.");
        if (tests.Find(static test => !File.Exists(test.Path)) is { } gone) throw new FileNotFoundException($"There is no file for the test {gone.Name}.");

        string scratch = Directory.CreateDirectory(Path.Combine(Path.GetFullPath(options.GetValueOrDefault("scratch", Path.GetTempPath())), $"large-{Guid.NewGuid():N}")).FullName;
        try
        {
            using var large = new LargeFile(largePath);
            Console.WriteLine($"{largeName}: {large.Total.Terms:N0} terms, {large.Places.Count - 1:N0} declarations. {tests.Count:N0} tests");
            using var copy = new Programs(from, programs, Path.Combine(scratch, "checker"));
            var questions = new Questions(large, new Checker(options["run"], TimeSpan.FromSeconds(Number("seconds", 900)), copy, scratch));
            List<Asked> asked = questions.Ask(tests, Number("workers", 1));
            if (!copy.AreTheSame()) throw new IOException("The checker has changed its own programs. Nothing that it said counts.");
            if (!large.IsTheSame()) throw LargeFile.Changed();
            int exit = Questions.Conclude(asked);
            if (report is not null)
            {
                var said = new { Large = largeName, LargeSha256 = large.Hash, HostTerms = large.Total.Terms, HostDeclarations = large.Places.Count - 1, Command = options["run"], Programs = copy.Hash, Tests = asked, Exit = exit };
                Whole.Write(report, file => JsonSerializer.Serialize(file, said, Spaced));
            }
            return exit;
        }
        finally
        {
            Directory.Delete(scratch, recursive: true);
        }
    }

    private static IEnumerable<Test> TestsOf(string path)
    {
        if (!path.EndsWith(".json", StringComparison.Ordinal)) return [new(Path.GetFileNameWithoutExtension(path), Path.GetFullPath(path))];
        using JsonDocument list = JsonDocument.Parse(File.ReadAllBytes(path));
        return [.. list.RootElement.GetProperty("tests").EnumerateArray().Where(static test => test.GetProperty("outcome").GetString() == "reject")
            .Select(static test => new Test(test.GetProperty("name").GetString()!, test.GetProperty("path").GetString() is { Length: > 0 } file ? Path.GetFullPath(file) : "",
                test.TryGetProperty("sha256", out JsonElement hash) ? hash.GetString() : null))];
    }
}
