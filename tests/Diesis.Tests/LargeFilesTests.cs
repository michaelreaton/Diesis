// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Globalization;
using System.IO;
using System.Linq;
using System.Security.Cryptography;
using System.Text;
using System.Text.Json.Nodes;
using Diesis.LargeFiles;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// <c>tools/Diesis.LargeFiles</c> puts a small export into a large one. What it writes has to say the same as the two files did, or its
/// answers are about something else. Here a second reading of the format, by a JSON parser, says what a file declares.
/// </summary>
public sealed class LargeFilesTests : IDisposable
{
    private readonly string _dir = Directory.CreateTempSubdirectory("diesis-large-files-").FullName;

    public void Dispose() => Directory.Delete(_dir, recursive: true);

    private static readonly string[] IndexNames = ["in", "il", "ie"];

    private static string Gate => File.ReadAllText(ExportText.FixturePath("gate-a.ndjson"));

    private string Copies(int count)
    {
        string path = Path.Combine(_dir, $"copies{count}.ndjson");
        LargeFiles.Copies.Write(File.ReadAllBytes(ExportText.FixturePath("gate-a.ndjson")), count, path);
        return path;
    }

    private string PutIn(LargeFile large, string small, int at, out SmallFile.Plan plan)
    {
        var file = new SmallFile(Encoding.UTF8.GetBytes(small));
        SmallFile.Plan found = file.For(large);
        plan = found;
        Assert.Null(plan.WhyNot);
        string path = Path.Combine(_dir, "both.ndjson");
        large.Write(path, at, place => file.Moved(found, file.Lines, place).Written.ToArray(), file.Size(file.Lines));
        return File.ReadAllText(path);
    }

    // Each declaration with everything that it points at written out, in the order of the file. Every number has to be the next one.
    private static List<string> Said(string export)
    {
        var tables = new Dictionary<string, List<string>> { ["in"] = ["no name"], ["il"] = ["zero"], ["ie"] = [] };
        List<string> declarations = [];
        foreach (string line in export.Split('\n', StringSplitOptions.RemoveEmptyEntries).Skip(1))
        {
            JsonObject record = JsonNode.Parse(line)!.AsObject();
            string own = IndexNames.FirstOrDefault(record.ContainsKey, "");
            if (own.Length > 0)
            {
                Assert.Equal(tables[own].Count, (int)record[own]!);
                record.Remove(own);
            }
            string key = record.Single().Key;
            string said = Of(record[key]!, key, own.Length == 0 ? "declaration" : "");
            said = own == "in" ? said : Convert.ToHexString(SHA256.HashData(Encoding.UTF8.GetBytes(key + said)));
            if (own.Length > 0) tables[own].Add(said); else declarations.Add(said);
        }
        return declarations;

        string Of(JsonNode node, string key, string above) => node switch
        {
            JsonObject o => "{" + string.Join(",", o.Select(pair => pair.Key + ":" + Of(pair.Value!, pair.Key, key))) + "}",
            JsonArray a => "[" + string.Join(",", a.Select(item => Of(item!, key, above))) + "]",
            _ => key switch
            {
                "pre" or "name" or "levelParams" or "param" or "all" or "ctor" or "ctors" or "induct" or "typeName" => tables["in"][(int)node],
                "us" or "succ" or "max" or "imax" or "sort" => tables["il"][(int)node],
                "fn" or "arg" or "type" or "body" or "value" or "struct" or "rhs" or "expr" => tables["ie"][(int)node],
                _ => node.ToJsonString(),
            },
        };
    }

    [Fact]
    public void Wherever_a_file_is_put_in_every_declaration_says_what_it_said()
    {
        using var large = new LargeFile(Copies(3));
        List<string> of = Said(File.ReadAllText(Path.Combine(_dir, "copies3.ndjson"))), small = Said(Gate);
        Assert.Equal(of.Count, large.Places.Count - 1);
        for (int at = 0; at < large.Places.Count; at++)
        {
            string both = PutIn(large, Gate, at, out SmallFile.Plan plan);
            Assert.Empty(plan.Dropped);
            Assert.Empty(plan.Renamed);
            Assert.Equal([.. of.Take(at), .. small, .. of.Skip(at)], Said(both));
        }
    }

    [Fact]
    public void A_large_file_of_copies_is_accepted_and_has_no_name_that_a_kernel_knows()
    {
        foreach (int count in (int[])[1, 4])
        {
            string path = Copies(count), text = File.ReadAllText(path);
            (int exit, string output, _) = Cli.Run("--check-export", path, "--jobs", "2");
            Assert.True(exit == 0, output);
            Assert.Equal(count * Said(File.ReadAllText(Copies2())).Count, Said(text).Count);
            Assert.DoesNotContain("natVal", text, StringComparison.Ordinal);
            Assert.DoesNotContain("\"quot\"", text, StringComparison.Ordinal);
            Assert.DoesNotContain("\"axiom\"", text, StringComparison.Ordinal);
            using var large = new LargeFile(path);
            foreach (string known in (string[])["Nat", "Bool", "Eq", "True", "False", "Quot", "propext"])
                Assert.False(large.Declared.ContainsKey(Tables.Root(known)), known);
        }

        string Copies2()
        {
            string path = Path.Combine(_dir, "one.ndjson");
            File.Delete(path);
            LargeFiles.Copies.Write(File.ReadAllBytes(ExportText.FixturePath("gate-a.ndjson")), 1, path);
            return path;
        }
    }

    [Fact]
    public void What_the_large_file_has_word_for_word_is_not_put_in_again()
    {
        string path = Path.Combine(_dir, "large.ndjson");
        File.WriteAllText(path, Gate);
        using var large = new LargeFile(path);
        List<string> said = Said(Gate);
        // The same file again has nothing of its own, and goes in behind all that it takes from the large one.
        string both = PutIn(large, Gate, large.Places.Count - 1, out SmallFile.Plan plan);
        Assert.Equal(said.Count, plan.Dropped.Count);
        Assert.Equal(large.Places.Count - 1, plan.Earliest);
        Assert.Equal(said, Said(both));
    }

    [Fact]
    public void A_declaration_that_says_something_else_gets_a_name_of_its_own_and_so_does_all_that_rests_on_it()
    {
        ExportModel other = ExportModel.Load(ExportText.FixturePath("gate-a.ndjson"));
        other.Break("t_wrap");
        string changed = other.Write();
        string path = Path.Combine(_dir, "large.ndjson");
        File.WriteAllText(path, Gate);
        using var large = new LargeFile(path);
        string both = PutIn(large, changed, large.Places.Count - 1, out SmallFile.Plan plan);
        Assert.NotEmpty(plan.Renamed);
        List<string> said = Said(both), before = Said(Gate);
        Assert.Equal(before, said.Take(before.Count));
        Assert.True(said.Count > before.Count);
        Assert.Contains("(small)", both, StringComparison.Ordinal);
        // The large file is right, so what is wrong is the one that came in.
        (int exit, string output, _) = Cli.Run("--check-export", Path.Combine(_dir, "both.ndjson"), "--jobs", "2");
        Assert.Equal(1, exit);
        Assert.Contains("t_wrap (small)", output, StringComparison.Ordinal);
    }

    [Fact]
    public void A_file_that_would_take_from_the_large_one_what_it_lacks_is_not_put_in()
    {
        string path = Path.Combine(_dir, "large.ndjson");
        File.WriteAllText(path, Gate);
        using var large = new LargeFile(path);
        string header = Gate[..(Gate.IndexOf('\n', StringComparison.Ordinal) + 1)];
        string uses = header + """
            {"in":1,"str":{"pre":0,"str":"True"}}
            {"in":2,"str":{"pre":0,"str":"mine"}}
            {"const":{"name":1,"us":[]},"ie":0}
            {"axiom":{"isUnsafe":false,"levelParams":[],"name":2,"type":0}}

            """;
        Assert.Contains("uses True without declaring it", new SmallFile(Encoding.UTF8.GetBytes(uses)).For(large).WhyNot, StringComparison.Ordinal);
        string number = header + "{\"ie\":0,\"natVal\":\"1\"}\n";
        Assert.Contains("no Nat", new SmallFile(Encoding.UTF8.GetBytes(number)).For(large).WhyNot, StringComparison.Ordinal);
        string own = header + """
            {"in":1,"str":{"pre":0,"str":"Nat"}}
            {"ie":0,"sort":0}
            {"axiom":{"isUnsafe":false,"levelParams":[],"name":1,"type":0}}

            """;
        Assert.Contains("a Nat of its own", new SmallFile(Encoding.UTF8.GetBytes(own)).For(large).WhyNot, StringComparison.Ordinal);
    }

    [Theory]
    [InlineData("""{"in":9,"str":{"pre":4,"str":"4 \"5\": 6"}}""", """{"in":109,"str":{"pre":4,"str":"4 \"5\": 6"}}""")]
    [InlineData("""{"in":9,"num":{"i":7,"pre":5}}""", """{"in":109,"num":{"i":7,"pre":105}}""")]
    [InlineData("""{"il":8,"max":[5,4]}""", """{"il":1008,"max":[1005,4]}""")]
    [InlineData("""{"bvar":5,"ie":5}""", """{"bvar":5,"ie":10005}""")]
    [InlineData("""{"ie":9,"natVal":"12345"}""", """{"ie":10009,"natVal":"12345"}""")]
    [InlineData("""{"ie":9,"proj":{"idx":6,"struct":8,"typeName":7}}""", """{"ie":10009,"proj":{"idx":6,"struct":10008,"typeName":107}}""")]
    [InlineData("""{"ie":9,"letE":{"body":8,"name":5,"nondep":false,"type":4,"value":6}}""", """{"ie":10009,"letE":{"body":10008,"name":105,"nondep":false,"type":4,"value":10006}}""")]
    [InlineData("""{"const":{"name":6,"us":[5,6]},"ie":9}""", """{"const":{"name":106,"us":[1005,1006]},"ie":10009}""")]
    [InlineData("""{"def":{"all":[6],"hints":{"regular":7},"levelParams":[8],"name":6,"safety":"safe","type":9,"value":7}}""",
        """{"def":{"all":[106],"hints":{"regular":7},"levelParams":[108],"name":106,"safety":"safe","type":10009,"value":10007}}""")]
    // Numbers that are wrong stay wrong: more digits than a word has, a sign, a fraction.
    [InlineData("""{"app":{"arg":99999999999999999999,"fn":-5},"ie":5.5}""", """{"app":{"arg":100000000000000009999,"fn":-5},"ie":5.5}""")]
    // No record and no JSON: as it is.
    [InlineData("""]} "in" : """, """]} "in" : """)]
    public void Only_numbers_that_point_at_something_behind_the_place_are_moved(string line, string moved)
    {
        var to = new Bytes();
        var mover = new Mover(to, new(5, 5, 5), new(100, 1000, 10000));
        LargeFiles.Record.Visit(Encoding.UTF8.GetBytes(line), ref mover);
        Assert.Equal(moved, Encoding.UTF8.GetString(to.Written));
    }

    // Stands for a checker, and rejects what has the name "wrong" in it. Beside it lies what it is to do otherwise, and how often it was asked.
    // The report does not know of that, just as it would not know if something stops a checker.
    private const string Fake = """
        printf x >> asked
        . ./mood
        if grep -q '"wrong"' "$1"; then exit 1; fi

        """;

    private const string Mine = """
        {"in":1,"str":{"pre":0,"str":"mine"}}
        {"ie":0,"sort":0}
        {"axiom":{"isUnsafe":false,"levelParams":[],"name":1,"type":0}}
        {"in":2,"str":{"pre":0,"str":"wrong"}}
        {"axiom":{"isUnsafe":false,"levelParams":[],"name":2,"type":0}}

        """;

    private string Report => Path.Combine(_dir, "report.jsonl");

    private string Large => Path.Combine(_dir, "large.ndjson");

    private void Write(string name, string text) => File.WriteAllText(Path.Combine(_dir, name), text.ReplaceLineEndings("\n"));

    private void Begin()
    {
        Directory.CreateDirectory(Path.Combine(_dir, "checker"));
        Write("checker/run.sh", Fake);
        Write("checker/data", "data");
        Write("mood", "");
        Write("wrong.ndjson", Gate[..(Gate.IndexOf('\n', StringComparison.Ordinal) + 1)] + Mine);
        File.Move(Copies(4), Large);
    }

    private int Ask(params string[] more) => Ask("bash checker/run.sh \"$IN\"", more);

    private int Ask(string command, string[] more) => LargeFiles.Program.Main(["--run", command, "--in", _dir, "--programs", "checker", "--large", Large, "--scratch", _dir, "--report", Report, "--summary", Path.Combine(_dir, "summary.json"), .. more.Contains("--workers") ? (string[])[] : ["--workers", "3"],
        .. more, .. more.Any(static one => one.EndsWith(".json", StringComparison.Ordinal)) ? (string[])[] : [Path.Combine(_dir, "wrong.ndjson")]]);

    private int Asked => File.Exists(Path.Combine(_dir, "asked")) ? File.ReadAllText(Path.Combine(_dir, "asked")).Length : 0;

    private JsonNode Summary => JsonNode.Parse(File.ReadAllText(Path.Combine(_dir, "summary.json")))!;

    [Fact]
    public void A_run_without_an_answer_is_made_again_and_an_answer_is_not()
    {
        Begin();
        // Something ends the runs in the large file, and a last line is cut off.
        Write("mood", $"if [ $(wc -c < \"$1\") -gt {new FileInfo(Large).Length} ]; then exit 137; fi");
        Assert.Equal(2, Ask());
        File.AppendAllText(Report, "{\"Test\":\"wro");
        Write("mood", "");
        Assert.Equal(0, Ask());
        string[] rows = File.ReadAllLines(Report);
        Assert.Equal(6, rows.Count(static row => row.Contains("\"Exit\":137", StringComparison.Ordinal)));
        Assert.Equal(12, rows.Length);
        Assert.Equal(6, (int)Summary["Again"]!);
        // Everything has its answer, so a checker that would now accept all is not even asked.
        Write("mood", "exit 0");
        int asked = Asked;
        Assert.Equal(0, Ask());
        Assert.Equal(asked, Asked);
        Assert.Equal(rows, File.ReadAllLines(Report));

        // What was accepted and is wrong stays so, whatever the checker says later. Alone it is no better.
        foreach (string where in (string[])["-gt", "-lt"])
        {
            File.Delete(Report);
            Write("mood", $"if [ $(wc -c < \"$1\") {where} {new FileInfo(Large).Length} ]; then exit 0; fi");
            Assert.Equal(1, Ask());
            Write("mood", "");
            Assert.Equal(1, Ask());
        }
    }

    /// <summary>Names stay when what they stand for changes. Here a report is full, and the checker would accept everything if it is asked again.</summary>
    [Theory]
    [InlineData("nothing", 0)]
    [InlineData("the large file", 1)]
    [InlineData("the test", 1)]
    [InlineData("the command", 1)]
    [InlineData("a program", 1)]
    [InlineData("a new file beside the program", 1)]
    [InlineData("who may run the program", 1)]
    public void An_answer_counts_only_for_the_contents_that_it_was_given_for(string changed, int exit)
    {
        Begin();
        Assert.Equal(0, Ask());
        int asked = Asked;
        Write("mood", "exit 0");
        string command = "bash checker/run.sh \"$IN\"";
        switch (changed)
        {
            case "the large file": File.Move(Copies(5), Large, overwrite: true); break;
            case "the test": Write("wrong.ndjson", File.ReadAllText(Path.Combine(_dir, "wrong.ndjson")).Replace("mine", "yours", StringComparison.Ordinal)); break;
            case "the command": command += " more"; break;
            case "a program": Write("checker/data", "atad"); break;
            case "a new file beside the program": Write("checker/more", ""); break;
            case "who may run the program":
                if (OperatingSystem.IsWindows()) return;
                File.SetUnixFileMode(Path.Combine(_dir, "checker/run.sh"), UnixFileMode.UserRead | UnixFileMode.UserExecute);
                break;
            default: break;
        }
        Assert.Equal(exit, Ask(command, []));
        Assert.Equal(exit == 0, Asked == asked);
    }

    [Fact]
    public void Each_wrong_file_needs_the_right_one_at_the_same_place()
    {
        Begin();
        Assert.Equal(0, Ask());
        List<string> rows = [.. File.ReadAllLines(Report)];
        Assert.Equal((3, 3), ((int)Summary["Good"]!, (int)Summary["Wanted"]!));
        // One right answer is missing. In its place stands another one again, so the sums are what they were.
        string Of(string place) => rows.Single(row => row.Contains($"\"Place\":\"{place}\",\"What\":\"right\"", StringComparison.Ordinal));
        File.WriteAllLines(Report, [.. rows.Where(row => row != Of("end")), Of("middle")]);
        Write("mood", "if ! grep -q '\"wrong\"' \"$1\" && [ $(wc -c < \"$1\") -gt 9999 ]; then exit 137; fi");
        Assert.Equal(2, Ask());
        Assert.Equal(2, (int)Summary["Good"]!);
        Write("mood", "");
        Assert.Equal(0, Ask());
    }

    [Fact]
    public void A_part_that_the_checker_gives_no_answer_about_is_no_right_part()
    {
        Begin();
        Write("mood", "if ! grep -q '\"wrong\"' \"$1\"; then exit 137; fi");
        Assert.Equal(2, Ask());
        Assert.Empty(File.ReadAllLines(Report));
        Write("mood", "");
        Assert.Equal(0, Ask());
        Assert.Equal(3, File.ReadAllLines(Report).Count(static row => row.Contains("\"What\":\"right\"", StringComparison.Ordinal) && row.Contains("\"Declarations\":1,", StringComparison.Ordinal)));
    }

    [Fact]
    public void The_summary_says_how_large_the_large_file_is_without_what_was_put_in()
    {
        Begin();
        Assert.Equal(0, Ask());
        string[] lines = File.ReadAllLines(Large);
        Assert.Equal(lines.Count(static line => JsonNode.Parse(line)!["ie"] is not null), (int)Summary["HostTerms"]!);
        Assert.Equal(Convert.ToHexStringLower(SHA256.HashData(File.ReadAllBytes(Large))), (string)Summary["LargeSha256"]!);
        Assert.Equal(Convert.ToHexStringLower(SHA256.HashData(File.ReadAllBytes(Path.Combine(_dir, "wrong.ndjson")))), (string)Summary["Tests"]![0]!["Sha256"]!);
    }

    /// <summary>Something builds the checker again, or writes the large file again, while the tests run. The last one also puts the time of the file back.</summary>
    [Theory]
    [InlineData("printf x >> checker/data")]
    [InlineData("printf Z | dd of=large.ndjson bs=1 seek=5000 conv=notrunc 2> /dev/null")] // no number any more
    [InlineData("sed 's/copy1/copy9/' large.ndjson > other; cat other > large.ndjson")] // another name, and everything else is right
    [InlineData("cp -p checker/data when; printf atad > checker/data; touch -r when checker/data")]
    public void What_changes_during_a_run_ends_it_and_leaves_no_answer(string change)
    {
        Begin();
        Write("mood", $"if [ ! -e once ]; then touch once; {change}; fi");
        Assert.Equal(2, Ask("--workers", "1"));
        Assert.Empty(File.ReadAllLines(Report));
        Assert.False(File.Exists(Path.Combine(_dir, "summary.json")));
    }

    /// <summary>At the end everything is what it was, with the old times. But one answer came from another program.</summary>
    [Fact]
    public void A_change_that_is_undone_before_the_end_ends_the_run_too()
    {
        Begin();
        Write("mood", "if [ ! -e when ]; then cp -p checker/data when; printf atad > checker/data; else cp -p when checker/data; fi");
        Assert.Equal(2, Ask("--workers", "1"));
        Assert.Empty(File.ReadAllLines(Report));
    }

    [Fact]
    public void What_changes_the_checker_or_dotnet_from_outside_does_not_reach_it()
    {
        Begin();
        Write("mood", "if env | grep -qi LargeFilesTest; then exit 3; fi");
        string[] names = ["DIESIS_LargeFilesTest", "DOTNET_LargeFilesTest", "COMPlus_LargeFilesTest", "CORECLR_LargeFilesTest"];
        foreach (string name in names) Environment.SetEnvironmentVariable(name, "1");
        try { Assert.Equal(0, Ask()); }
        finally { foreach (string name in names) Environment.SetEnvironmentVariable(name, null); }
    }

    /// <summary>The second row is a program that would share the report. So there it is this one that has to refuse.</summary>
    [Theory]
    [InlineData(FileShare.None)]
    [InlineData(FileShare.ReadWrite)]
    public void Two_runs_do_not_write_into_one_report(FileShare other)
    {
        Begin();
        using (new FileStream(Report, FileMode.Create, FileAccess.ReadWrite, other)) Assert.Equal(2, Ask());
        Assert.Equal(0, Asked);
    }

    /// <summary>What lies behind such a link would change and the hash would not.</summary>
    [Fact]
    public void A_checker_with_a_link_to_another_folder_has_no_report()
    {
        if (OperatingSystem.IsWindows()) return; // not everybody may make one there
        Begin();
        Directory.CreateSymbolicLink(Path.Combine(_dir, "checker", "elsewhere"), _dir);
        Assert.Equal(2, Ask());
        Assert.Equal(0, Asked);
    }

    [Fact]
    public void A_file_has_its_name_only_when_all_of_it_is_written()
    {
        string path = Path.Combine(_dir, "half.ndjson");
        Assert.Throws<IOException>(() => Whole.Write(path, static file =>
        {
            file.WriteByte(1);
            throw new IOException("no space");
        }));
        Assert.Empty(Directory.GetFiles(_dir));
        Copies(1);
        Assert.Throws<IOException>(() => Copies(1));
    }

    /// <summary>A command that leaves something out must not end like one that tried everything.</summary>
    [Fact]
    public void What_is_missing_or_cannot_be_put_in_is_said()
    {
        Begin();
        string wrong = Path.Combine(_dir, "wrong.ndjson"), list = Path.Combine(_dir, "list.json");
        void List(params (string Name, string? Path)[] tests) => File.WriteAllText(list, new JsonObject
        {
            ["tests"] = new JsonArray([.. tests.Select(static test => new JsonObject { ["name"] = test.Name, ["outcome"] = "reject", ["path"] = test.Path })]),
        }.ToJsonString());

        Assert.Equal(64, LargeFiles.Program.Main(["--run", "exit 0", "--large", Large, "--report", Report, wrong]));
        foreach (string[] no in (string[][])[["--places", "start"], ["--part", "2/1"], ["--part", "1"], ["--larg", "x"], ["--large", "x"]]) Assert.Equal(64, Ask(no));
        List(("one", wrong), ("two", null));
        Assert.Equal(2, Ask(list));
        List(("one", wrong), ("two", Path.Combine(_dir, "gone.ndjson")));
        Assert.Equal(2, Ask(list));
        List(("one", wrong), ("one", wrong));
        Assert.Equal(64, Ask(list));
        Assert.Equal(0, Asked);
        // No test at all, and one that has only a single place in this file.
        List();
        Assert.Equal(2, Ask(list));
        Write("wrong.ndjson", File.ReadAllText(Large) + "{}");
        Assert.Equal(2, Ask());
        Assert.Contains("not so many places", (string)Summary["Tests"]![0]!["WhyNot"]!, StringComparison.Ordinal);
    }

    [Fact]
    public void A_checker_that_accepts_a_wrong_declaration_only_in_a_large_file_is_found()
    {
        string large = Copies(4), wrong = Path.Combine(_dir, "wrong.ndjson"), report = Path.Combine(_dir, "report.jsonl");
        ExportModel broken = ExportModel.Load(ExportText.FixturePath("gate-a.ndjson"));
        broken.Break("t_wrap");
        broken.Write(wrong);
        long between = new FileInfo(large).Length;
        string checker = $"dotnet '{Path.Combine(AppContext.BaseDirectory, "diesis.dll")}' --arena-export \"$IN\" --jobs 2 --second off";
        string size = "$(wc -c < \"$IN\")";

        Assert.Equal(0, Ask(checker));
        string[] rows = File.ReadAllLines(report);
        // Three places, a wrong one and a right one at each.
        Assert.Equal(6, rows.Length);
        Assert.Equal(3, rows.Count(static row => row.Contains("\"What\":\"wrong\"", StringComparison.Ordinal) && row.Contains("\"Exit\":1", StringComparison.Ordinal)));
        Assert.Equal(3, rows.Count(static row => row.Contains("\"What\":\"right\"", StringComparison.Ordinal) && row.Contains("\"Exit\":0", StringComparison.Ordinal)));

        // One that looks away when a file is large, one that refuses all large files, and one that gives no answer.
        Assert.Equal(1, Ask($"if [ {size} -gt {between} ]; then exit 0; fi; {checker}"));
        Assert.Equal(2, Ask($"if [ {size} -gt {between} ]; then exit 1; fi; {checker}"));
        Assert.Equal(2, Ask($"if [ {size} -gt {between} ]; then exit 2; fi; {checker}"));

        int Ask(string command)
        {
            File.Delete(report);
            return LargeFiles.Program.Main(["--run", command, "--large", large, "--scratch", _dir, "--workers", "3", "--programs", Path.Combine(AppContext.BaseDirectory, "diesis.dll"), "--report", report, wrong]);
        }
    }
}
