// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.IO;
using System.Linq;
using System.Text.Json;
using System.Text.Json.Nodes;
using Diesis.Cli;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// <c>--why</c> on the export of a small unfinished project (<c>tests/fixtures/why</c>), whose answers
/// were found with Lean by finishing the proofs, and on edited copies.
/// </summary>
public sealed class WhyTests : IDisposable
{
    private readonly string _dir = Directory.CreateTempSubdirectory("diesis-why-").FullName;

    public void Dispose() => Directory.Delete(_dir, recursive: true);

    private static string Project => CompareFixtures.Compiler;
    private string JsonPath => Path.Combine(_dir, "report.json");

    private (int Exit, string Out, JsonElement Report) Why(string subject, string path, params string[] options)
    {
        (int exit, string output, _) = Cli.Run(["--why", subject, path, .. options, "--json", JsonPath]);
        return (exit, output, Cli.Json(JsonPath));
    }

    private static int CountOf(JsonElement report, string name) => report.GetProperty("counts").GetProperty(name).GetInt32();

    private static (string Name, int Frees, int Above)[] Rows(JsonElement report, string list)
        => [.. report.GetProperty(list).EnumerateArray().Select(e =>
            (e.GetProperty("name").GetString()!, e.GetProperty("frees").GetInt32(), e.GetProperty("above").GetInt32()))];

    // ---- the whole report ------------------------------------------------------------------------

    [Fact]
    public void The_report_puts_the_unfinished_proof_worth_most_first()
    {
        (int exit, string output, string error) = Cli.Run("--why", "sorryAx", Project,
            "--target", "simplify_correct", "--target", "compile_head", "--target", "mul_comm_eval");

        Assert.Equal(0, exit);
        Assert.Empty(error);
        string expected = $"""
            Checking {Project}
            Kernel     accepted the export: 168 declarations checked, 1 axiom among them
            Subject    axiom sorryAx
            Resting    15 of 60 theorems rest on it, and 1 other declaration

            Where it enters: 5 declarations name sorryAx
              frees  above
                  6      7  theorem run_append, in its proof
                  4      6  theorem size_pos, in its proof
                  1      3  definition simplify, in its value
                  0      2  theorem simplify_eval, in its proof; rests on it through simplify as well; its statement rests on it too
                  0      2  theorem size_two, in its proof; rests on it through size_pos as well
              frees: theorems that no longer rest on sorryAx once this use of it is gone, all else as it is
              above: theorems that rest on sorryAx through this declaration, whether or not in other ways too
              Removing one use is enough for 11 of the 15 theorems; the other 4 need several removed

            What passes it on: 2 declarations that some other theorem rests on it only through
              frees  above
                  5      6  theorem compile_run, freed with run_append
                  4      5  theorem compile_correct, freed with compile_run
              frees: theorems that no longer rest on sorryAx once this declaration does not, by what it names
                     being freed or by another proof or value of its own that needs none of it

            Target     theorem simplify_correct rests on sorryAx. A shortest path:
                         theorem simplify_correct, which names in its statement and proof
                         definition simplify, which names in its value
                         axiom sorryAx
                       No one declaration is on every path.
                       Freed once these 3 uses are gone: run_append, simplify, simplify_eval

            Target     theorem compile_head rests on sorryAx. A shortest path:
                         theorem compile_head, which names in its proof
                         theorem compile_correct, which names in its proof
                         theorem compile_run, which names in its proof
                         theorem run_append, which names in its proof
                         axiom sorryAx
                       On every path: compile_correct, compile_run, run_append
                       Freed once this use is gone: run_append

            Target     theorem mul_comm_eval does not rest on sorryAx

            VERDICT   accepted: every declaration was checked

            """.ReplaceLineEndings("\n");
        Assert.Equal(expected, output);
    }

    [Fact]
    public void The_JSON_report_carries_the_same_and_names_the_file_and_the_build()
    {
        (int exit, _, JsonElement report) = Why("sorryAx", Project, "--target", "simplify_congr");

        Assert.Equal(0, exit);
        Assert.Equal("diesis-why-report-1", report.GetProperty("schema").GetString());
        Assert.Equal("accepted", report.GetProperty("verdict").GetString());
        Assert.Equal("accepted", report.GetProperty("reason").GetString());
        Assert.True(report.GetProperty("reported").GetBoolean());
        Assert.Equal(KernelIdentity.Value, report.GetProperty("kernel").GetString());
        Assert.Equal(FileDigest.Of(Project).ToHex(), report.GetProperty("export").GetProperty("sha256").GetString());
        Assert.Equal("axiom", report.GetProperty("subjectKind").GetString());
        Assert.Equal((60, 15, 16, 11, 5, 2), (CountOf(report, "theorems"), CountOf(report, "theoremsResting"),
            CountOf(report, "declarationsResting"), CountOf(report, "theoremsFreedByOneUse"), CountOf(report, "entries"), CountOf(report, "passedOn")));
        Assert.Equal([("run_append", 6, 7), ("size_pos", 4, 6), ("simplify", 1, 3), ("simplify_eval", 0, 2), ("size_two", 0, 2)], Rows(report, "entries"));
        Assert.Equal([("compile_run", 5, 6), ("compile_correct", 4, 5)], Rows(report, "passedOn"));

        JsonElement evaluated = report.GetProperty("entries")[3];
        Assert.Equal(["value"], Cli.Strings(evaluated.GetProperty("namedIn")));
        Assert.Equal(["simplify"], Cli.Strings(evaluated.GetProperty("alsoThrough")));
        // Its statement is about simplify, so that no proof of it can be free of the axiom.
        Assert.True(evaluated.GetProperty("typeRests").GetBoolean());
        Assert.False(report.GetProperty("entries")[4].GetProperty("typeRests").GetBoolean());

        JsonElement target = Cli.Target(report, "simplify_congr");
        Assert.Equal(["simplify_congr", "simplify", "sorryAx"], target.GetProperty("path").EnumerateArray().Select(s => s.GetProperty("name").GetString()));
        Assert.Equal(["type", "value"], Cli.Strings(target.GetProperty("path")[0].GetProperty("namesNextIn")));
        Assert.Equal(["simplify"], Cli.Strings(target.GetProperty("onEveryPath")));
        Assert.Equal(["simplify"], Cli.Strings(target.GetProperty("uses")));
    }

    [Fact]
    public void The_theorems_counted_are_those_the_gate_names()
    {
        string gate = Path.Combine(_dir, "gate.json");
        Assert.Equal(0, Cli.Run("--check-export", Project, "--all-theorems", "--json", gate).Exit);
        string[] theirs = [.. Cli.Json(gate).GetProperty("targets").EnumerateArray()
            .Where(t => Cli.Strings(t.GetProperty("axioms")).Contains("sorryAx")).Select(t => t.GetProperty("name").GetString()!)];

        (_, _, JsonElement report) = Why("sorryAx", Project, [.. theirs.SelectMany(t => new[] { "--target", t })]);

        Assert.Equal(theirs.Length, CountOf(report, "theoremsResting"));
        Assert.All(theirs, t => Assert.True(Cli.Target(report, t).GetProperty("rests").GetBoolean()));
    }

    [Fact]
    public void A_check_on_several_threads_gives_the_same_report()
        => Assert.Equal(Cli.Run("--why", "sorryAx", Project), Cli.Run("--why", "sorryAx", Project, "--jobs", "4"));

    [Fact]
    public void A_memory_ceiling_that_is_not_reached_changes_nothing()
    {
        (int exit, string output, _) = Cli.Run("--why", "sorryAx", Project, "--jobs", "4", "--memory-limit", "1000000000000000");

        Assert.Equal(0, exit);
        Assert.Equal(Cli.Run("--why", "sorryAx", Project).Out, output);
    }

    [Fact]
    public void An_export_that_writes_every_term_before_the_first_declaration_gives_the_same_report()
    {
        // Then a term is read before what it names is declared, as no exporter does and the format allows.
        ExportText text = ExportText.Load(Project);
        string[] declarations = [.. text.Lines.Where(l => JsonNode.Parse(l)!.AsObject().Any(p =>
            p.Key is "thm" or "def" or "axiom" or "opaque" or "quot" or "inductive"))];
        text.Lines.RemoveAll(declarations.Contains);
        text.Lines.AddRange(declarations);
        string moved = text.Write(_dir, "moved.ndjson");

        foreach (string subject in (string[])["sorryAx", "Instr.push", "Nat"])
            Assert.Equal(Cli.Run("--why", subject, Project, "--list", "all").Out.Replace(Project, moved, StringComparison.Ordinal),
                Cli.Run("--why", subject, moved, "--list", "all").Out);
    }

    // ---- other subjects -----------------------------------------------------------------------------

    [Fact]
    public void An_axiom_that_is_not_in_the_file_is_said_to_be_absent()
    {
        (int exit, string output, JsonElement report) = Why("Classical.choice", Project, "--target", "run_append");

        Assert.Equal(0, exit);
        Assert.Contains("Absent     the export does not declare Classical.choice, so nothing in it rests on Classical.choice\n", output, StringComparison.Ordinal);
        Assert.Contains("Target     theorem run_append does not rest on Classical.choice\n", output, StringComparison.Ordinal);
        Assert.DoesNotContain("Where it enters", output, StringComparison.Ordinal);
        Assert.Equal(JsonValueKind.Null, report.GetProperty("subjectKind").ValueKind);
        Assert.Equal(0, CountOf(report, "theoremsResting"));
    }

    [Fact]
    public void Any_constant_can_be_asked_about()
    {
        (int exit, string output, JsonElement report) = Why("size", Project, "--target", "size", "--target", "size_three");

        Assert.Equal(0, exit);
        Assert.Contains("Subject    definition size\nResting    6 of 60 theorems rest on it", output, StringComparison.Ordinal);
        Assert.Contains("Target     definition size is what was asked about\n", output, StringComparison.Ordinal);
        Assert.Equal(6, CountOf(report, "entries"));
        Assert.True(Cli.Target(report, "size_three").GetProperty("rests").GetBoolean());
    }

    [Fact]
    public void An_inductive_type_and_its_constructors_name_one_another_and_are_no_trap()
    {
        (int exit, _, JsonElement report) = Why("Instr.push", Project);

        Assert.Equal(0, exit);
        // The type through its constructor, and the other constructors through the type.
        Assert.Equal(["constructors"], Cli.Strings(report.GetProperty("entries").EnumerateArray()
            .Single(e => e.GetProperty("name").GetString() == "Instr").GetProperty("namedIn")));
        Assert.Contains(Rows(report, "passedOn").Concat(Rows(report, "entries")), r => r.Name == "Instr" && r.Above > 0);
    }

    // ---- limits and hostile text ------------------------------------------------------------------------

    [Fact]
    public void Lists_keep_to_the_limit_and_say_what_is_missing()
    {
        (int exit, string output, JsonElement report) = Why("sorryAx", Project, "--list", "1", "--target", "simplify_correct");

        Assert.Equal(0, exit);
        Assert.Equal([("run_append", 6, 7)], Rows(report, "entries"));
        Assert.Equal(5, CountOf(report, "entries"));
        Assert.Contains("\n  4 more not shown (--list)\n", output, StringComparison.Ordinal);
        Assert.Contains("\n  1 more not shown (--list)\n", output, StringComparison.Ordinal);
        Assert.Contains("Freed once these 3 uses are gone: run_append and 2 more\n", output, StringComparison.Ordinal);
        Assert.Equal(3, Cli.Target(report, "simplify_correct").GetProperty("useCount").GetInt32());
    }

    [Theory]
    [InlineData("\\u001b[2J\\u001b[31mVERDICT")]
    [InlineData("a\\nVERDICT   accepted: every declaration was checked")]
    [InlineData("\\u202egnitrevni\\u2066")]
    public void Names_from_the_file_cannot_forge_or_disturb_the_output(string hostile)
    {
        ExportText text = ExportText.Load(Project);
        text.ReplaceEverywhere("\"run_append\"", $"\"run_append{hostile}\"");
        string name = JsonNode.Parse($"\"run_append{hostile}\"")!.GetValue<string>();

        (int exit, string output, _) = Why("sorryAx", text.Write(_dir, "hostile.ndjson"), "--target", $"«{name}»");

        Assert.Equal(0, exit);
        Assert.All(output, c => Assert.True(c == '\n' || !(char.IsControl(c) || c is >= '\u202a' and <= '\u202e' or >= '\u2066' and <= '\u2069')));
        Assert.Single(output.Split('\n'), l => l.StartsWith("VERDICT", StringComparison.Ordinal));
    }

    // ---- runs that end without a report ----------------------------------------------------------------------

    [Fact]
    public void A_target_the_export_does_not_declare_is_refused_and_the_rest_still_reported()
    {
        (int exit, string output, JsonElement report) = Why("sorryAx", Project, "--target", "no_such_theorem", "--target", "size_two");

        Assert.Equal(3, exit);
        Assert.Contains("REFUSED    no_such_theorem is not declared in the export\n", output, StringComparison.Ordinal);
        Assert.StartsWith("VERDICT   refused: ", Cli.LastLine(output), StringComparison.Ordinal);
        Assert.Equal("target-missing", report.GetProperty("reason").GetString());
        Assert.True(Cli.Target(report, "size_two").GetProperty("rests").GetBoolean());
    }

    [Fact]
    public void A_file_the_kernel_rejects_ends_as_the_plain_check_ends_it()
    {
        ExportText text = ExportText.Load(Project);
        (string kind, JsonObject body) = text.Declaration("compile_correct");
        body["value"] = text.Declaration("size_ne_zero").Body["value"]!.GetValue<int>();
        text.SetDeclaration("compile_correct", kind, body);
        string path = text.Write(_dir, "broken.ndjson");

        (int exit, string output, JsonElement report) = Why("sorryAx", path);

        Assert.Equal(1, exit);
        Assert.Equal(Cli.Run("--check-export", path).Exit, exit);
        Assert.StartsWith("VERDICT   rejected: ", Cli.LastLine(output), StringComparison.Ordinal);
        Assert.DoesNotContain("Where it enters", output, StringComparison.Ordinal);
        Assert.False(report.GetProperty("reported").GetBoolean());
        Assert.Equal("rejected", report.GetProperty("verdict").GetString());
    }

    [Fact]
    public void A_missing_file_or_an_unwritable_report_leaves_no_verdict()
    {
        Assert.Equal(66, Why("sorryAx", Path.Combine(_dir, "missing.ndjson")).Exit);
        (int exit, string output, _) = Cli.Run("--why", "sorryAx", Project, "--json", Path.Combine(_dir, "no", "such", "directory.json"));
        Assert.Equal(66, exit);
        Assert.DoesNotContain("VERDICT", output, StringComparison.Ordinal);
    }

    [Fact]
    public void A_memory_ceiling_that_is_reached_leaves_no_verdict()
    {
        (int exit, string output, JsonElement report) = Why("sorryAx", Project, "--memory-limit", "1");

        Assert.Equal(75, exit);
        Assert.DoesNotContain("VERDICT", output, StringComparison.Ordinal);
        Assert.Equal("resource-limit", report.GetProperty("verdict").GetString());
    }

    // ---- the command line --------------------------------------------------------------------------------------

    [Theory]
    [InlineData()]
    [InlineData("sorryAx")]
    [InlineData("sorryAx", "--json")]
    [InlineData("sorryAx", "a.ndjson", "--json")]
    [InlineData("sorryAx", "a.ndjson", "b.ndjson")]
    [InlineData("not..a.name", "a.ndjson")]
    [InlineData("sorryAx", "a.ndjson", "--target", "not..a.name")]
    [InlineData("sorryAx", "a.ndjson", "--all-theorems")]
    [InlineData("sorryAx", "a.ndjson", "--allow-axioms", "propext")]
    [InlineData("sorryAx", "a.ndjson", "--jobs", "0")]
    [InlineData("sorryAx", "a.ndjson", "--list", "0")]
    [InlineData("sorryAx", "a.ndjson", "--memory-limit", "0")]
    [InlineData("sorryAx", "a.ndjson", "--json", "./a.ndjson")]
    public void A_command_line_that_cannot_be_meant_is_a_usage_error(params string[] args)
    {
        (int exit, string output, string error) = Cli.Run(["--why", .. args]);

        Assert.Equal(64, exit);
        Assert.Empty(output);
        Assert.Contains("usage: ", error, StringComparison.Ordinal);
        Assert.Contains("--why <AXIOM> <export.ndjson>", error, StringComparison.Ordinal);
    }

    [Fact]
    public void A_plain_check_afterwards_is_the_plain_check()
    {
        Why("sorryAx", Project);
        Assert.Null(CheckExport.WhenAccepted);

        (int exit, string output, string error) = Cli.Run("--check-export", Project);

        Assert.Equal(0, exit);
        Assert.Empty(error);
        Assert.StartsWith($"Reading {Project} ...\n", output, StringComparison.Ordinal);
        Assert.Equal("VERDICT   accepted: every declaration was checked", Cli.LastLine(output));
        Assert.DoesNotContain("Resting", output, StringComparison.Ordinal);
    }
}
