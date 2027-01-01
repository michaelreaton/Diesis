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
            return LargeFiles.Program.Main(["--run", command, "--large", large, "--scratch", _dir, "--workers", "3", "--report", report, wrong]);
        }
    }
}
