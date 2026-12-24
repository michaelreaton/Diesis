// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.IO;
using System.Linq;
using System.Text.Json;
using Xunit;

namespace Diesis.Tests;

public sealed class SealTests : IDisposable
{
    private readonly string _dir = Directory.CreateTempSubdirectory("diesis-seal-").FullName;
    private string JsonPath => Path.Combine(_dir, "report.json");

    public void Dispose() => Directory.Delete(_dir, recursive: true);

    private (int Exit, string Output, JsonElement Report) Run(string name, string file, params string[] options)
    {
        var (exit, output, _) = Cli.Run(["--seal", name, file, "--json", JsonPath, .. options]);
        return (exit, output, Cli.Json(JsonPath));
    }

    private static string[] Names(JsonElement trial, string key)
        => [.. trial.GetProperty(key).EnumerateArray().Select(e => e.GetProperty("name").GetString()!)];

    private string Write(string records)
    {
        string path = Path.Combine(_dir, "file.ndjson");
        File.WriteAllText(path, ProfileFixtures.Header + "\n" + records + "\n");
        return path;
    }

    // P : Prop, h : P, def D : Prop := P. All terms precede all declarations.
    private const string Alias = """
        {"in":1,"str":{"pre":0,"str":"P"}}
        {"in":2,"str":{"pre":0,"str":"h"}}
        {"in":3,"str":{"pre":0,"str":"D"}}
        {"in":4,"str":{"pre":0,"str":"usesBody"}}
        {"in":5,"str":{"pre":0,"str":"client"}}
        {"ie":0,"sort":0}
        {"ie":1,"const":{"name":1,"us":[]}}
        {"ie":2,"const":{"name":2,"us":[]}}
        {"ie":3,"const":{"name":3,"us":[]}}
        {"ie":4,"const":{"name":4,"us":[]}}
        {"axiom":{"isUnsafe":false,"levelParams":[],"name":1,"type":0}}
        {"axiom":{"isUnsafe":false,"levelParams":[],"name":2,"type":1}}
        {"def":{"all":[3],"hints":"abbrev","levelParams":[],"name":3,"safety":"safe","type":0,"value":1}}
        """;

    private const string Proofs = Alias + "\n" + """
        {"thm":{"all":[4],"levelParams":[],"name":4,"type":3,"value":2}}
        {"thm":{"all":[5],"levelParams":[],"name":5,"type":3,"value":4}}
        """;

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void A_lemma_can_fail_while_its_client_checks_against_the_statement(bool valueKernel)
    {
        string file = Write(Proofs);
        var (exit, output, error) = Cli.RunWithKernel(valueKernel, "--seal", "D", file, "--jobs", "3", "--json", JsonPath);
        Assert.Equal(3, exit);
        Assert.Empty(error);
        Assert.StartsWith("VERDICT   refused", Cli.LastLine(output), StringComparison.Ordinal);
        JsonElement report = Cli.Json(JsonPath);
        Assert.Equal("diesis-seal-report-1", report.GetProperty("schema").GetString());
        Assert.Equal(3, report.GetProperty("exitCode").GetInt32());
        Assert.NotEmpty(report.GetProperty("kernel").GetString()!);
        JsonElement trial = Assert.Single(report.GetProperty("trials").EnumerateArray());
        Assert.Equal(2, trial.GetProperty("examined").GetInt32());
        Assert.Equal(1, trial.GetProperty("assumptions").GetInt32());
        Assert.Equal(["usesBody"], Names(trial, "proofs"));
        Assert.Empty(Names(trial, "blocked"));
        Assert.Equal(0, Cli.Run("--check-export", file).Exit);
        Assert.Equal(ProfileFixtures.Header + "\n" + Proofs + "\n", File.ReadAllText(file));
    }

    [Fact]
    public void Losing_a_definition_body_makes_further_failures_uncertain()
    {
        string file = Write(Alias + "\n" + """
            {"def":{"all":[4],"hints":"abbrev","levelParams":[],"name":4,"safety":"safe","type":3,"value":2}}
            {"thm":{"all":[5],"levelParams":[],"name":5,"type":1,"value":4}}
            """);
        (int exit, _, JsonElement report) = Run("D", file);
        Assert.Equal(3, exit);
        JsonElement trial = report.GetProperty("trials")[0];
        Assert.Equal(["usesBody"], Names(trial, "definitions"));
        Assert.Empty(Names(trial, "proofs"));
        Assert.Equal(["client"], Names(trial, "possibleFallout"));
        Assert.Equal("usesBody", trial.GetProperty("possibleFallout")[0].GetProperty("because").GetString());
    }

    [Fact]
    public void A_type_that_needs_the_body_cannot_be_assumed()
    {
        // D : Type := Prop. P : D remains a type only as long as D unfolds.
        string file = Write("""
            {"in":1,"str":{"pre":0,"str":"D"}}
            {"in":2,"str":{"pre":0,"str":"P"}}
            {"in":3,"str":{"pre":0,"str":"h"}}
            {"in":4,"str":{"pre":0,"str":"client"}}
            {"il":1,"succ":0}
            {"ie":0,"sort":0}
            {"ie":1,"sort":1}
            {"ie":2,"const":{"name":1,"us":[]}}
            {"ie":3,"const":{"name":2,"us":[]}}
            {"ie":4,"const":{"name":3,"us":[]}}
            {"def":{"all":[1],"hints":"abbrev","levelParams":[],"name":1,"safety":"safe","type":1,"value":0}}
            {"axiom":{"isUnsafe":false,"levelParams":[],"name":2,"type":2}}
            {"axiom":{"isUnsafe":false,"levelParams":[],"name":3,"type":3}}
            {"thm":{"all":[4],"levelParams":[],"name":4,"type":3,"value":4}}
            """);
        (int exit, _, JsonElement report) = Run("D", file);
        Assert.Equal(3, exit);
        JsonElement trial = report.GetProperty("trials")[0];
        Assert.Equal(["h"], Names(trial, "unavailable"));
        Assert.Equal(["client"], Names(trial, "blocked"));
        Assert.Equal(0, trial.GetProperty("assumptions").GetInt32());
    }

    [Fact]
    public void A_use_that_does_not_unfold_the_definition_passes()
    {
        string file = Write(Alias + "\n" + """
            {"def":{"all":[4],"hints":"abbrev","levelParams":[],"name":4,"safety":"safe","type":0,"value":3}}
            """);
        (int exit, string output, JsonElement report) = Run("D", file);
        Assert.Equal(0, exit);
        Assert.True(report.GetProperty("trials")[0].GetProperty("passed").GetBoolean());
        Assert.Equal(1, report.GetProperty("trials")[0].GetProperty("examined").GetInt32());
        Assert.StartsWith("VERDICT   accepted", Cli.LastLine(output), StringComparison.Ordinal);
    }

    [Fact]
    public void A_bad_proof_anywhere_still_rejects_the_original_and_replaces_a_previous_report()
    {
        Assert.Equal(0, Run("D", Write(Alias)).Exit);
        string file = Write(Proofs.Replace("\"value\":4", "\"value\":0", StringComparison.Ordinal));
        (int exit, string output, JsonElement report) = Run("D", file, "--jobs", "3");
        Assert.Equal(1, exit);
        Assert.Contains("VERDICT   rejected", output, StringComparison.Ordinal);
        Assert.False(report.GetProperty("reported").GetBoolean());
        Assert.False(report.TryGetProperty("trials", out _));
    }

    [Theory]
    [InlineData("notThere")]
    [InlineData("sort_nil")]
    [InlineData("Nat")]
    public void A_missing_name_or_another_kind_is_refused(string name)
    {
        (int exit, _, JsonElement report) = Run(name, CompareFixtures.Before, "--seal", "twice");
        Assert.Equal(3, exit);
        Assert.Single(report.GetProperty("failures").EnumerateArray());
        Assert.Single(report.GetProperty("trials").EnumerateArray());
    }

    [Theory]
    [InlineData("--jobs", "0")]
    [InlineData("--list", "0")]
    [InlineData("--seal", "bad..name")]
    [InlineData("--memory-limit", "-1")]
    [InlineData("--manifest", "bad")]
    [InlineData("--allow-axioms", "propext")]
    public void Invalid_options_are_usage_errors(string option, string value)
        => Assert.Equal(64, Cli.Run("--seal", "sort", CompareFixtures.Before, option, value).Exit);

    [Fact]
    public void Independent_trials_match_the_failures_of_the_sorting_library_in_Lean()
    {
        (int exit, _, JsonElement report) = Run("sort", CompareFixtures.Before,
            "--seal", "insert", "--seal", "sort", "--seal", "twice", "--list", "all", "--jobs", "3");
        Assert.Equal(3, exit);
        JsonElement trials = report.GetProperty("trials");
        Assert.Equal(3, trials.GetArrayLength());
        Assert.Equal("sort", trials[0].GetProperty("definition").GetString());
        Assert.Equal(["sort_nil", "sort_singleton"], Names(trials[0], "equations"));
        Assert.Equal(["sort_sorted"], Names(trials[0], "proofs"));
        Assert.Equal(4, trials[0].GetProperty("examined").GetInt32());
        Assert.Equal("insert", trials[1].GetProperty("definition").GetString());
        Assert.Empty(Names(trials[1], "equations"));
        Assert.Equal(["sort_sorted", "sort_singleton"], Names(trials[1], "proofs"));
        Assert.Equal(["twice_id"], Names(trials[2], "equations"));
        Assert.All(trials.EnumerateArray(), t => Assert.Empty(Names(t, "blocked")));
    }

    [Fact]
    public void The_list_limit_does_not_change_counts_or_hide_other_groups()
    {
        (int exit, string output, JsonElement report) = Run("sort", CompareFixtures.Before, "--list", "1");
        Assert.Equal(3, exit);
        JsonElement trial = report.GetProperty("trials")[0];
        Assert.Equal(2, trial.GetProperty("equationsCount").GetInt32());
        Assert.Equal(["sort_nil"], Names(trial, "equations"));
        Assert.Equal(["sort_sorted"], Names(trial, "proofs"));
        Assert.Contains("1 more not shown", output, StringComparison.Ordinal);
    }

    [Fact]
    public void A_hostile_name_cannot_insert_a_verdict()
    {
        string file = Write(Proofs.Replace("usesBody", @"a\nVERDICT   accepted\u001b[2J", StringComparison.Ordinal));
        (int exit, string output, _) = Run("D", file);
        Assert.Equal(3, exit);
        Assert.Single(output.Split('\n'), l => l.StartsWith("VERDICT", StringComparison.Ordinal));
        Assert.DoesNotContain('\u001b', output);
    }

    [Fact]
    public void Missing_input_or_an_unwritable_report_has_no_verdict()
    {
        Assert.Equal(66, Run("D", Path.Combine(_dir, "missing.ndjson")).Exit);
        (int exit, string output, _) = Cli.Run("--seal", "D", Write(Proofs), "--json", Path.Combine(_dir, "missing", "report"));
        Assert.Equal(66, exit);
        Assert.DoesNotContain("VERDICT", output, StringComparison.Ordinal);
    }

    [Fact]
    public void A_resource_limit_cannot_give_a_clean_trial()
    {
        (int exit, string output, JsonElement report) = Run("D", Write(Proofs), "--memory-limit", "1");
        Assert.Equal(75, exit);
        Assert.False(report.GetProperty("reported").GetBoolean());
        Assert.DoesNotContain("VERDICT", output, StringComparison.Ordinal);
    }

    [Fact]
    public void A_name_known_to_the_kernel_affects_even_an_implicit_user()
    {
        string file = Write(Alias.Replace("\"D\"", "\"eagerReduce\"", StringComparison.Ordinal) + "\n" + """
            {"thm":{"all":[4],"levelParams":[],"name":4,"type":1,"value":2}}
            """);
        (int exit, _, JsonElement report) = Run("eagerReduce", file);
        Assert.Equal(0, exit);
        Assert.Equal(1, report.GetProperty("trials")[0].GetProperty("examined").GetInt32());
    }

    [Fact]
    public void A_declined_input_never_reaches_the_trials()
    {
        string file = Path.Combine(_dir, "headerless.ndjson");
        File.WriteAllText(file, Proofs + "\n");
        (int exit, string output, JsonElement report) = Run("D", file);
        Assert.Equal(2, exit);
        Assert.False(report.GetProperty("reported").GetBoolean());
        Assert.DoesNotContain("Opaque", output, StringComparison.Ordinal);
    }

    [Fact]
    public void A_report_cannot_overwrite_the_input()
    {
        string file = Write(Proofs);
        Assert.Equal(64, Cli.Run("--seal", "D", file, "--json", Path.Combine(_dir, ".", "file.ndjson")).Exit);
        Assert.Equal(0, Cli.Run("--check-export", file).Exit);
    }
}
