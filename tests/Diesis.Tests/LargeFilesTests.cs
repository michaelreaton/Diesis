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

    [Theory]
    [InlineData("\n")]
    [InlineData("\r\n")]
    public void A_file_that_would_take_from_the_large_one_what_it_lacks_is_not_put_in(string end)
    {
        string path = Path.Combine(_dir, "large.ndjson");
        File.WriteAllText(path, Gate);
        using var large = new LargeFile(path);
        string uses = Header + """
            {"in":1,"str":{"pre":0,"str":"True"}}
            {"in":2,"str":{"pre":0,"str":"mine"}}
            {"const":{"name":1,"us":[]},"ie":0}
            {"axiom":{"isUnsafe":false,"levelParams":[],"name":2,"type":0}}

            """;
        Assert.Contains("uses True without declaring it", new SmallFile(Encoding.UTF8.GetBytes(uses.ReplaceLineEndings(end))).For(large).WhyNot, StringComparison.Ordinal);
        string number = Header + "{\"ie\":0,\"natVal\":\"1\"}\n";
        Assert.Contains("no Nat", new SmallFile(Encoding.UTF8.GetBytes(number.ReplaceLineEndings(end))).For(large).WhyNot, StringComparison.Ordinal);
        string own = Header + """
            {"in":1,"str":{"pre":0,"str":"Nat"}}
            {"ie":0,"sort":0}
            {"axiom":{"isUnsafe":false,"levelParams":[],"name":1,"type":0}}

            """;
        Assert.Contains("a Nat of its own", new SmallFile(Encoding.UTF8.GetBytes(own.ReplaceLineEndings(end))).For(large).WhyNot, StringComparison.Ordinal);
    }

    /// <summary>A checker takes all of these for the same name. So the small file has another <c>t</c> and another <c>t.α</c>, and both need other names in the large one. Otherwise the
    /// checker would reject it because a name is there twice, and what is wrong in it would not be tried.</summary>
    [Theory]
    [InlineData("""{"in":1,"str":{"pre":0,"str":"t"}}""", """{"in":2,"str":{"pre":1,"str":"α"}}""")]
    [InlineData("""{"in": 1, "str": {"pre": 0, "str": "t"}}""", """{ "in" : 2 , "str" : { "pre" : 1 , "str" : "α" } } """)]
    [InlineData("""{"str":{"str":"t","pre":0},"in":1}""", """{"str":{"pre":1,"str":"α"},"in":2}""")]
    [InlineData("""{"in":1,"str":{"pre":0,"str":"\u0074"}}""", """{"in":2,"str":{"str":"\u03B1","pre":1}}""")]
    [InlineData("{\"in\"\t:1,\"str\":{\"pre\"\t:\t0,\"str\":\"t\"}}\t", "{\"in\":2,\"str\"\r:{\"pre\":1,\"str\":\"α\"}}\r")]
    public void A_name_is_the_same_however_its_line_is_written(string first, string second)
    {
        string path = Path.Combine(_dir, "large.ndjson"), third = """{"in":3,"str":{"pre":1,"str":"7"}}""", type = """{"ie":0,"sort":0}""";
        string[] axioms = [.. Enumerable.Range(1, 3).Select(static name => $$$"""{"axiom":{"isUnsafe":false,"levelParams":[],"name":{{{name}}},"type":0}}""")];
        static string Lines(params string[] lines) => Header + string.Join('\n', lines) + "\n";
        File.WriteAllText(path, Lines(["""{"in":1,"str":{"pre":0,"str":"t"}}""", """{"in":2,"str":{"pre":1,"str":"α"}}""", """{"in":3,"num":{"i":7,"pre":1}}""", type, .. axioms]));
        using var large = new LargeFile(path);
        Assert.Equal(3, large.Declared.Count);

        // The same declarations: nothing is left of the small file but its names and its type.
        string same = PutIn(large, Lines([first, second, type, .. axioms[..2]]), 3, out SmallFile.Plan plan);
        Assert.Equal((2, 0), (plan.Dropped.Count, plan.Renamed.Count));
        Assert.Equal(3, Said(same).Count);

        // Another type for both. The first one gets a name of its own, and with it all names below it.
        string other = Lines([first, second, third, """{"il":1,"succ":0}""", """{"ie":0,"sort":1}""", .. axioms[..2]]);
        string both = PutIn(large, other, 3, out plan);
        Assert.Empty(plan.Dropped);
        Assert.Equal(0, Assert.Single(plan.Renamed));
        List<string> names = [.. both.Split('\n', StringSplitOptions.RemoveEmptyEntries).Skip(1).Select(static line => JsonNode.Parse(line)!["str"]?["str"]).OfType<JsonNode>().Select(static name => (string)name!)];
        Assert.Equal(["t", "α", "t (small)", "α", "7"], names);
        Assert.Equal(5, Said(both).Distinct().Count());

        // A name that ends with a number cannot get another one, and that is said of the same name only.
        string numbers = other.Replace("\"name\":1,", "\"name\":3,", StringComparison.Ordinal);
        plan = new SmallFile(Encoding.UTF8.GetBytes(numbers.Replace("\"name\":2,", "\"name\":3,", StringComparison.Ordinal))).For(large);
        Assert.Equal((null, 0), (plan.WhyNot, plan.Renamed.Count)); // the large file has no text 7 below t
        foreach (string number in (string[])["""{"in":3,"num":{"i":7,"pre":1}}""", """{"num": {"pre": 1, "i": 7}, "in": 3}"""])
            Assert.Equal("its t.7 cannot have another name", new SmallFile(Encoding.UTF8.GetBytes(numbers.Replace(third, number, StringComparison.Ordinal))).For(large).WhyNot);
    }

    /// <summary>No name that a reader of JSON understands. The first one has half of a character.</summary>
    [Theory]
    [InlineData("""{"in":1,"str":{"pre":0,"str":"\ud800"}}""")]
    [InlineData("""{"in":1,"str":{"pre":0,"str":"t"}}}""")]
    [InlineData("""{"in":1,"str":{"pre":0,"str":"t","str":"t"}}""")]
    [InlineData("""{"in":1,"str":{"pre":0,"pre":0,"str":"t"}}""")]
    [InlineData("""{"in":1,"in":1,"str":{"pre":0,"str":"t"}}""")]
    [InlineData("""{"in":1,"str":{"pre":0,"str":"t"},"num":{"pre":0,"i":1}}""")]
    [InlineData("""{"in":1,"str":{"pre":0,"str":"t"},"num":{}}""")]
    [InlineData("""{"in":1,"str":{"pre":0,"str":7}}""")]
    [InlineData("""{"in":1,"num":{"pre":0,"i":"7"}}""")]
    [InlineData("""{"in":1,"str":{"str":"t"}}""")]
    [InlineData("""{"in":1,"str":{"pre":0}}""")]
    [InlineData("""{"in":1}""")]
    [InlineData("""{"in":1,"str":[]}""")]
    [InlineData("""{"in":1,"str":{"pre":"0","str":"t"}}""")]
    [InlineData("""{"str":{"pre":0,"str":"t"}}""")]
    [InlineData("""["in",1]""")]
    [InlineData("")]
    public void What_is_no_name_is_not_taken_for_one(string line)
        => Assert.Null(NameLine.Of(Encoding.UTF8.GetBytes(line)));

    /// <summary>In a file that has to be rejected this can be what is wrong.</summary>
    [Fact]
    public void A_name_that_cannot_be_read_goes_in_as_it_is()
    {
        using var large = new LargeFile(Copies(1));
        foreach (string line in (string[])["""{"in":1,"str":{"pre":0,"str":"\ud800"}}""", """{"in":1,"str":{"pre":0,"str":"t"}}}""", """{"in":1,"str":{"pre":0,"str":"t","str":"t"}}"""])
            Assert.Contains($"\n{line}\n", PutIn(large, $"{Header}{line}\n", 0, out _), StringComparison.Ordinal);
    }

    /// <summary>Whoever gets the reason has no object to close, and on Windows nobody can delete the file before it is closed.</summary>
    [Fact]
    public void A_large_file_that_is_refused_is_closed()
    {
        string path = Path.Combine(_dir, "large.ndjson");
        File.WriteAllText(path, Gate[..^1]);
        Assert.Contains("the last line has no end", Assert.Throws<InvalidDataException>(() => new LargeFile(path)).Message, StringComparison.Ordinal);
        using FileStream alone = new(path, FileMode.Open, FileAccess.ReadWrite, FileShare.None);
        Assert.NotEqual(0, alone.Length);
    }

    /// <summary>It asks nobody there and writes nothing, also when everything else is right.</summary>
    [Fact]
    public void On_Windows_the_program_says_where_it_runs_and_does_nothing()
    {
        string copies = Path.Combine(_dir, "copies.ndjson");
        string[][] calls = [[], ["--run", "exit 0", "--large", Large, WrongFile], ["--copies", "2", "--of", ExportText.FixturePath("gate-a.ndjson"), "--to", copies]];
        foreach (string[] call in calls)
        {
            (int exit, string said) = Said(() => LargeFiles.Program.Run(call, onWindows: true));
            Assert.Equal(64, exit);
            Assert.Contains("does not run on Windows. There it can be used inside of WSL", said, StringComparison.Ordinal);
            Assert.Empty(Directory.GetFileSystemEntries(_dir));
            if (OperatingSystem.IsWindows()) Assert.Equal((exit, said), Said(() => LargeFiles.Program.Main(call)));
        }
        // Everywhere else the last one writes its file.
        Assert.Equal(0, LargeFiles.Program.Run(calls[^1], onWindows: false));
        Assert.True(File.Exists(copies));

        static (int Exit, string Said) Said(Func<int> run)
        {
            TextWriter before = Console.Error;
            using var error = new StringWriter();
            Console.SetError(error);
            try { return (run(), error.ToString()); }
            finally { Console.SetError(before); }
        }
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

    // Stands for a checker, and rejects what has the name "wrong" in it, unless its settings are lenient. It runs in a copy, and "mood" lies where
    // the copy was made from: there stands what it is to do before that. So a test can change something while the checker runs.
    private string Fake => $"""
        D='{_dir.Replace('\\', '/')}'
        printf x >> "$D/asked"
        . "$D/mood"
        if grep -q lenient checker/settings; then exit 0; fi
        if grep -q '"wrong"' "$1"; then exit 1; fi

        """;

    private const string Mine = """
        {"in":1,"str":{"pre":0,"str":"mine"}}
        {"ie":0,"sort":0}
        {"axiom":{"isUnsafe":false,"levelParams":[],"name":1,"type":0}}
        {"in":2,"str":{"pre":0,"str":"wrong"}}
        {"axiom":{"isUnsafe":false,"levelParams":[],"name":2,"type":0}}

        """;

    private string Report => Path.Combine(_dir, "report.json");

    private string Large => Path.Combine(_dir, "large.ndjson");

    private string WrongFile => Path.Combine(_dir, "wrong.ndjson");

    private static string Header => Gate[..(Gate.IndexOf('\n', StringComparison.Ordinal) + 1)];

    private void Write(string name, string text) => File.WriteAllText(Path.Combine(_dir, name), text.ReplaceLineEndings("\n"));

    private void Begin()
    {
        Directory.CreateDirectory(Path.Combine(_dir, "checker"));
        Write("checker/run.sh", Fake);
        Write("checker/settings", "strict.");
        Write("mood", "");
        Write("wrong.ndjson", Header + Mine);
        File.Move(Copies(4), Large);
    }

    // Each call has a report of its own. What an earlier one said is gone.
    private int Ask(params string[] tests)
    {
        File.Delete(Report);
        return AskAgain("bash checker/run.sh \"$IN\"", tests);
    }

    private int AskAgain(string command, params string[] tests) => LargeFiles.Program.Main(["--run", command, "--in", _dir, "--programs", "checker", "--large", Large, "--scratch", _dir, "--report", Report, "--workers", "3",
        .. tests.Length > 0 ? tests : [WrongFile]]);

    private int Asked => File.Exists(Path.Combine(_dir, "asked")) ? File.ReadAllText(Path.Combine(_dir, "asked")).Length : 0;

    private JsonNode Found => JsonNode.Parse(File.ReadAllText(Report))!;

    private JsonArray Rows => Found["Tests"]![0]![nameof(Rows)]!.AsArray();

    // What is true of a file with the large one in it, and of none that is asked about alone.
    private string InTheLargeFile => $"[ $(wc -c < \"$1\") -gt {new FileInfo(Large).Length} ]";

    [Fact]
    public void The_report_says_what_was_asked_and_what_came_out()
    {
        if (OperatingSystem.IsWindows()) return; // the program does not run there
        Begin();
        Assert.Equal(0, Ask());
        string[] lines = File.ReadAllLines(Large);
        Assert.Equal(lines.Count(static line => JsonNode.Parse(line)!["ie"] is not null), (int)Found["HostTerms"]!);
        Assert.Equal(Convert.ToHexStringLower(SHA256.HashData(File.ReadAllBytes(Large))), (string)Found["LargeSha256"]!);
        Assert.Equal(Convert.ToHexStringLower(SHA256.HashData(File.ReadAllBytes(WrongFile))), (string)Found["Tests"]![0]!["Sha256"]!);
        // Three places, and at each the wrong one and its right part.
        Assert.Equal(["beginning wrong 1", "beginning right 0", "middle wrong 1", "middle right 0", "end wrong 1", "end right 0"], Rows.Select(static row => $"{row!["Place"]} {row["What"]} {row["Exit"]}"));
        Assert.Equal(3, Rows.Select(static row => (int)row!["At"]!).Distinct().Count());
        Assert.All(Rows.Where(static row => (string)row!["What"]! == "right"), static row => Assert.Equal(1, (int)row!["Declarations"]!));
        // Nothing stays behind, although nobody could write into the copy.
        Assert.Empty(Directory.GetDirectories(_dir, "large-*"));
    }

    /// <summary>An answer of an earlier call is not believed, and not written over.</summary>
    [Fact]
    public void A_report_that_is_there_is_refused()
    {
        if (OperatingSystem.IsWindows()) return; // the program does not run there
        Begin();
        Assert.Equal(0, Ask());
        (int asked, string report) = (Asked, File.ReadAllText(Report));
        Write("mood", "exit 0");
        Assert.Equal(2, AskAgain("bash checker/run.sh \"$IN\""));
        Assert.Equal((asked, report), (Asked, File.ReadAllText(Report)));
        Assert.Equal(1, Ask());
    }

    [Fact]
    public void Each_wrong_file_needs_the_right_one_at_the_same_place()
    {
        if (OperatingSystem.IsWindows()) return; // the program does not run there
        Begin();
        // One right part has no answer, or one is rejected, or one wrong file has no answer. All others are as they have to be.
        foreach ((string what, int exit) in ((string, int)[])[("!", 137), ("!", 1), ("", 137)])
        {
            Write("mood", $"if {what} grep -q '\"wrong\"' \"$1\" && {InTheLargeFile} && mkdir \"$D/once\" 2> /dev/null; then exit {exit}; fi");
            Assert.Equal(2, Ask());
            Assert.Equal(5, Rows.Count(static row => (bool)row!["AsExpected"]!));
            Directory.Delete(Path.Combine(_dir, "once"));
        }
        Write("mood", "");
        Assert.Equal(0, Ask());
    }

    [Fact]
    public void A_wrong_file_that_is_accepted_is_found_also_when_it_is_accepted_alone()
    {
        if (OperatingSystem.IsWindows()) return; // the program does not run there
        Begin();
        Write("mood", $"if {InTheLargeFile}; then exit 0; fi");
        Assert.Equal(1, Ask());
        Write("mood", "exit 0");
        Assert.Equal(1, Ask());
        // Once is enough.
        Write("mood", $"if grep -q '\"wrong\"' \"$1\" && {InTheLargeFile} && mkdir \"$D/once\" 2> /dev/null; then exit 0; fi");
        Assert.Equal(1, Ask());
    }

    /// <summary>The checker accepts the first text that it gets and rejects the same one then, or accepts it every other time. That is no fault of the first line, whether it is the one of the large file or not.</summary>
    [Theory]
    [InlineData("", "")]
    [InlineData(" ", "")]
    [InlineData("", "; rmdir \"$D/once\"")]
    public void A_wrong_file_that_is_accepted_once_is_accepted(string before, string andAgain)
    {
        if (OperatingSystem.IsWindows()) return; // the program does not run there
        Begin();
        Assert.Equal(Header.TrimEnd(), File.ReadLines(Large).First());
        Write("wrong.ndjson", before + Header + Mine);
        Write("mood", $"if mkdir \"$D/once\" 2> /dev/null; then exit 0; fi{andAgain}");
        Assert.Equal(1, Ask());
        Assert.Equal("alone wrong 0", string.Join(", ", Rows.Select(static row => $"{row!["Place"]} {row["What"]} {row["Exit"]}")));
    }

    [Theory]
    [InlineData(1, "what is wrong is its first line")]
    [InlineData(2, "the checker declines it alone, and accepts it with the first line of the large file")]
    [InlineData(137, null)]
    public void A_file_with_only_a_wrong_first_line_is_not_put_in(int exit, string? why)
    {
        if (OperatingSystem.IsWindows()) return; // the program does not run there
        Begin();
        Write("wrong.ndjson", " " + Header + Mine.Replace("wrong", "fine", StringComparison.Ordinal));
        Write("mood", $"if head -n 1 \"$1\" | grep '^ ' > /dev/null; then exit {exit}; fi");
        Assert.Equal(2, Ask());
        Assert.Empty(Rows);
        Assert.StartsWith(why ?? "", (string?)Found["Tests"]![0]!["WhyNot"] ?? "", StringComparison.Ordinal);
        Assert.Equal(why is null, Found["Tests"]![0]!["WhyNot"] is null);
    }

    // Rejects each text the first time and accepts it from then on.
    private const string OnlyOnce = "if mkdir \"$D/$(cksum < \"$1\" | tr ' ' '-')\" 2> /dev/null; then echo 'FIRST FAILURE: wrong index=2/2'; exit 1; fi; exit 0";

    [Fact]
    public void A_wrong_file_is_never_its_own_right_part()
    {
        if (OperatingSystem.IsWindows()) return; // the program does not run there
        Begin();
        // It says that the last declaration is the first wrong one. What comes before that is right, and all of it is the wrong file.
        Write("mood", $"if [ $(grep -c '\"axiom\"' \"$1\") -lt 2 ]; then exit 0; fi; {OnlyOnce}");
        Assert.Equal(0, Ask());
        Assert.Equal([2, 1, 2, 1, 2, 1], Rows.Select(static row => (int)row!["Declarations"]!));
    }

    [Fact]
    public void A_file_whose_fault_would_be_left_out_is_not_put_in()
    {
        if (OperatingSystem.IsWindows()) return; // the program does not run there
        Begin();
        string[] lines = Gate.Split('\n');
        int first = Array.FindIndex(lines, static line => line.StartsWith("{\"inductive\"", StringComparison.Ordinal));
        // The large file has this declaration too. So neither the one nor the repeated one is put in, and both files would be the same.
        Write("large.ndjson", Gate);
        Write("wrong.ndjson", string.Join('\n', [.. lines[..(first + 1)], lines[first], ""]));
        Write("mood", $"if [ $(wc -l < \"$1\") -le {first + 2} ]; then if [ $(grep -c '^{{\"inductive\"' \"$1\") -eq 2 ]; then exit 1; fi; exit 0; fi; {OnlyOnce}");
        Assert.Equal(2, Ask());
        Assert.Empty(Rows);
        Assert.StartsWith("what is wrong in it is left out", (string)Found["Tests"]![0]!["WhyNot"]!, StringComparison.Ordinal);
    }

    /// <summary>What is put in behind the last line would become a part of it. Then the checker rejects that line, and not what was put in.</summary>
    [Fact]
    public void A_large_file_without_an_end_of_its_last_line_is_refused()
    {
        if (OperatingSystem.IsWindows()) return; // the program does not run there
        Begin();
        File.WriteAllText(Large, File.ReadAllText(Large)[..^1]);
        Assert.Equal(2, Ask());
        Assert.Equal((0, false), (Asked, File.Exists(Report)));
    }

    [Fact]
    public void A_command_that_would_run_the_original_is_refused()
    {
        if (OperatingSystem.IsWindows()) return; // the program does not run there
        Begin();
        Assert.Equal(64, AskAgain($"bash '{_dir}/checker/run.sh' \"$IN\""));
        Assert.Equal(0, Asked);
        Assert.False(File.Exists(Report));
    }

    [Fact]
    public void A_part_that_the_checker_gives_no_answer_about_is_no_right_part()
    {
        if (OperatingSystem.IsWindows()) return; // the program does not run there
        Begin();
        Write("mood", "if ! grep -q '\"wrong\"' \"$1\"; then exit 137; fi");
        Assert.Equal(2, Ask());
        Assert.Empty(Rows);
        // Or about the whole file, the first time that it is asked. Everything after that is as it has to be.
        Write("mood", "if mkdir \"$D/once\" 2> /dev/null; then exit 137; fi");
        Assert.Equal(2, Ask());
        Assert.Empty(Rows);
    }

    /// <summary>Something replaces a file of the checker while it is asked, by one of the same size and with the same time, and puts the first one back at the end or not.</summary>
    [Theory]
    [InlineData("lenient", "strict.", 1)]
    [InlineData("strict.", "lenient", 0)]
    public void The_checker_that_answers_is_the_one_that_was_there_at_the_beginning(string first, string then, int exit)
    {
        if (OperatingSystem.IsWindows()) return; // the program does not run there
        Begin();
        Write("checker/settings", first);
        Assert.Equal(exit, Ask());
        string hash = (string)Found["Programs"]!;
        Write("other", then);
        File.SetLastWriteTimeUtc(Path.Combine(_dir, "other"), File.GetLastWriteTimeUtc(Path.Combine(_dir, "checker/settings")));
        Write("mood", "if [ ! -e \"$D/once\" ]; then touch \"$D/once\"; cp -p \"$D/other\" \"$D/checker/settings\"; fi");
        Assert.Equal(exit, Ask());
        Assert.Equal(then, File.ReadAllText(Path.Combine(_dir, "checker/settings")));
        Assert.Equal(hash, (string)Found["Programs"]!);
        // From now on it is another checker.
        Assert.Equal(1 - exit, Ask());
        Assert.NotEqual(hash, (string)Found["Programs"]!);
    }

    [Fact]
    public void A_checker_that_changes_itself_has_no_report()
    {
        if (OperatingSystem.IsWindows()) return; // the program does not run there
        Begin();
        Write("mood", "chmod u+w checker checker/settings; printf x >> checker/settings");
        Assert.Equal(2, Ask());
        Assert.False(File.Exists(Report));
        Assert.Empty(Directory.GetDirectories(_dir, "large-*"));
    }

    [Fact]
    public void A_checker_cannot_change_itself_by_mistake()
    {
        if (OperatingSystem.IsWindows() || Environment.IsPrivilegedProcess) return; // an administrator may write everywhere
        Begin();
        Write("mood", "printf lenient > checker/settings; touch checker/more");
        Assert.Equal(0, Ask());
    }

    [Fact]
    public void Who_may_run_a_program_belongs_to_what_it_is()
    {
        if (OperatingSystem.IsWindows()) return; // the program does not run there
        Begin();
        Assert.Equal(0, Ask());
        string hash = (string)Found["Programs"]!;
        File.SetUnixFileMode(Path.Combine(_dir, "checker/run.sh"), UnixFileMode.UserRead | UnixFileMode.UserWrite | UnixFileMode.UserExecute);
        Assert.Equal(0, Ask());
        Assert.NotEqual(hash, (string)Found["Programs"]!);
    }

    /// <summary>At the end the large file is what it was. In between it had another name in it, and everything else was right.</summary>
    [Fact]
    public void A_large_file_that_changes_for_a_while_has_no_report()
    {
        if (OperatingSystem.IsWindows()) return; // the program does not run there
        Begin();
        Write("first", File.ReadAllText(Large));
        Write("second", File.ReadAllText(Large).Replace("copy1", "copy9", StringComparison.Ordinal));
        Write("mood", $"if {InTheLargeFile}; then cat \"$D/first\" > \"$D/large.ndjson\"; else cat \"$D/second\" > \"$D/large.ndjson\"; fi");
        Assert.Equal(2, Ask());
        Assert.False(File.Exists(Report));
    }

    /// <summary>Something writes the large file again while the tests run. In the last row another one takes its name, and the first one is still open.</summary>
    [Theory]
    [InlineData("printf Z | dd of=\"$D/large.ndjson\" bs=1 seek=5000 conv=notrunc 2> /dev/null")] // no number any more
    [InlineData("sed 's/copy1/copy9/' \"$D/large.ndjson\" > \"$D/other\"; cat \"$D/other\" > \"$D/large.ndjson\"")] // another name, and everything else is right
    [InlineData("cp \"$D/large.ndjson\" \"$D/other\"; echo >> \"$D/other\"; mv \"$D/other\" \"$D/large.ndjson\"")]
    public void A_large_file_that_changes_while_the_tests_run_has_no_report(string change)
    {
        if (OperatingSystem.IsWindows()) return; // the program does not run there
        Begin();
        Write("mood", $"if [ ! -e \"$D/once\" ]; then touch \"$D/once\"; {change}; fi");
        Assert.Equal(2, Ask());
        Assert.False(File.Exists(Report));
    }

    [Fact]
    public void Only_what_stands_in_the_command_changes_the_checker()
    {
        if (OperatingSystem.IsWindows()) return; // the program does not run there
        Begin();
        Write("mood", "if env | grep -qi LargeFilesTest; then exit 0; fi");
        string[] names = ["DIESIS_LargeFilesTest", "DOTNET_LargeFilesTest", "MODE_LargeFilesTest", "LargeFilesTest"];
        foreach (string name in names) Environment.SetEnvironmentVariable(name, "1");
        try { Assert.Equal(0, Ask()); }
        finally { foreach (string name in names) Environment.SetEnvironmentVariable(name, null); }
        File.Delete(Report);
        Assert.Equal(1, AskAgain("LargeFilesTest=1 bash checker/run.sh \"$IN\""));
    }

    [Theory]
    [InlineData("settings", 0)]
    [InlineData("../checker/settings", 0)]
    [InlineData("../mood", 2)]
    public void What_lies_outside_of_the_folder_is_not_copied(string program, int exit)
    {
        if (OperatingSystem.IsWindows()) return; // the program does not run there
        Begin();
        Assert.Equal(exit, LargeFiles.Program.Main(["--run", "if grep -q '\"wrong\"' \"$IN\"; then exit 1; fi", "--in", Path.Combine(_dir, "checker"), "--programs", program, "--large", Large, "--scratch", _dir, "--report", Report, WrongFile]));
        Assert.Equal(exit == 0, File.Exists(Report));
    }

    /// <summary>The first one leads back to where it is. The other one would do no harm, and is refused as well.</summary>
    [Theory]
    [InlineData(".")]
    [InlineData("more")]
    public void A_link_to_another_folder_is_not_copied(string to)
    {
        if (OperatingSystem.IsWindows()) return; // the program does not run there
        Begin();
        Directory.CreateDirectory(Path.Combine(_dir, "more"));
        Directory.CreateSymbolicLink(Path.Combine(_dir, "checker", "elsewhere"), Path.Combine(_dir, to));
        Assert.Equal(2, Ask());
        Assert.Equal(0, Asked);
        Assert.Empty(Directory.GetDirectories(_dir, "large-*"));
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
        if (OperatingSystem.IsWindows()) return; // the program does not run there
        Begin();
        string list = Path.Combine(_dir, "list.json");
        void List(params (string Name, string? Path)[] tests) => File.WriteAllText(list, new JsonObject
        {
            ["tests"] = new JsonArray([.. tests.Select(static test => new JsonObject { ["name"] = test.Name, ["outcome"] = "reject", ["path"] = test.Path })]),
        }.ToJsonString());

        Assert.Equal(64, LargeFiles.Program.Main(["--run", "exit 0", "--large", Large, "--report", Report, WrongFile]));
        foreach (string[] no in (string[][])[["--larg", "x"], ["--large", "x"], ["--workers"]]) Assert.Equal(64, Ask([.. no, WrongFile]));
        // To write copies asks nobody, so it must not end with 0 when there is somebody to ask.
        string[] copies = ["--copies", "2", "--of", WrongFile, "--to", Path.Combine(_dir, "no.ndjson")];
        foreach (string[] no in (string[][])[[.. copies, "--run", "exit 0"], [.. copies, WrongFile], [.. copies, "--programs", "scripts"], copies[..4]]) Assert.Equal(64, LargeFiles.Program.Main(no));
        Assert.False(File.Exists(copies[^1]));
        List(("one", WrongFile), ("two", null));
        Assert.Equal(2, Ask(list));
        List(("one", WrongFile), ("two", Path.Combine(_dir, "gone.ndjson")));
        Assert.Equal(2, Ask(list));
        // A list says what each of them has to be.
        foreach ((string hash, int exit) in ((string, int)[])[(Convert.ToHexStringLower(SHA256.HashData(File.ReadAllBytes(WrongFile))), 0), (new string('0', 64), 2)])
        {
            List(("one", WrongFile));
            JsonNode withHash = JsonNode.Parse(File.ReadAllText(list))!;
            withHash["tests"]![0]!["sha256"] = hash;
            File.WriteAllText(list, withHash.ToJsonString());
            File.Delete(Path.Combine(_dir, "asked"));
            Assert.Equal(exit, Ask(list));
            Assert.Equal((exit == 0, exit == 0), (File.Exists(Report), Asked > 0));
        }
        File.Delete(Path.Combine(_dir, "asked"));
        List(("one", WrongFile), ("one", WrongFile));
        Assert.Equal(64, Ask(list));
        Assert.Equal(0, Asked);
        // Only those that have to be rejected are taken from a list.
        List(("one", WrongFile), ("two", Path.Combine(_dir, "gone.ndjson")));
        JsonNode both = JsonNode.Parse(File.ReadAllText(list))!;
        both["tests"]![1]!["outcome"] = "accept";
        File.WriteAllText(list, both.ToJsonString());
        Assert.Equal(0, Ask(list));
        Assert.Equal("one", (string)Assert.Single(Found["Tests"]!.AsArray())!["Name"]!);
        // No test at all.
        List();
        Assert.Equal(2, Ask(list));
        // One that has only a single place in this file, and a large file where the middle is the beginning.
        Write("wrong.ndjson", File.ReadAllText(Large) + "{}");
        Assert.Equal(2, Ask());
        Assert.Contains("not so many places", (string)Found["Tests"]![0]!["WhyNot"]!, StringComparison.Ordinal);
        Write("wrong.ndjson", Header + Mine);
        Write("large.ndjson", Header + """
            {"in":1,"str":{"pre":0,"str":"one"}}
            {"ie":0,"sort":0}
            {"axiom":{"isUnsafe":false,"levelParams":[],"name":1,"type":0}}

            """);
        Assert.Equal(2, Ask());
        Assert.Contains("not so many places", (string)Found["Tests"]![0]!["WhyNot"]!, StringComparison.Ordinal);
    }

    [Fact]
    public void A_checker_that_accepts_a_wrong_declaration_only_in_a_large_file_is_found()
    {
        if (OperatingSystem.IsWindows()) return; // the program does not run there
        File.Move(Copies(4), Large);
        ExportModel broken = ExportModel.Load(ExportText.FixturePath("gate-a.ndjson"));
        broken.Break("t_wrap");
        broken.Write(WrongFile);
        string checker = "dotnet diesis.dll --arena-export \"$IN\" --jobs 2 --second off", large = InTheLargeFile.Replace("$1", "$IN", StringComparison.Ordinal);

        Assert.Equal(0, Ask(checker));
        Assert.Equal(6, Rows.Count);

        // One that looks away when a file is large, one that refuses all large files, and one that gives no answer.
        Assert.Equal(1, Ask($"if {large}; then exit 0; fi; {checker}"));
        Assert.Equal(2, Ask($"if {large}; then exit 1; fi; {checker}"));
        Assert.Equal(2, Ask($"if {large}; then exit 2; fi; {checker}"));

        int Ask(string command)
        {
            File.Delete(Report);
            string[] programs = [.. Directory.GetFiles(AppContext.BaseDirectory).Select(static file => Path.GetFileName(file)!).Where(static name => name.StartsWith("diesis", StringComparison.OrdinalIgnoreCase) || name.EndsWith(".trees", StringComparison.Ordinal))];
            return LargeFiles.Program.Main(["--run", command, "--in", AppContext.BaseDirectory, .. programs.SelectMany(static name => (string[])["--programs", name]), "--large", Large, "--scratch", _dir, "--workers", "3", "--report", Report, WrongFile]);
        }
    }
}
