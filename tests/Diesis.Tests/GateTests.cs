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
/// The gate's policy outcomes, each on a real Lean 4.36 export (<c>tests/fixtures/gate</c>) or
/// an edited copy of it: what a target must be, what it states, which axioms it rests on.
/// </summary>
public abstract class GateTestsBase(ValueKernelClassGuard guard) : DualKernelTestBase(guard)
{
    private const string Standard = "propext,Quot.sound,Classical.choice";

    private readonly string _dir = Directory.CreateTempSubdirectory("diesis-gate-").FullName;

    protected override void DisposeCore()
    {
        Directory.Delete(_dir, recursive: true);
    }

    private string Json => Path.Combine(_dir, "report.json");

    private (int Exit, string Out, string Err) RunCli(params string[] args)
        => Cli.RunWithKernel(UseValueChecker, args);

    private (int Exit, string Out, JsonElement Report) Gate(string export, params string[] options)
    {
        (int exit, string output, _) = RunCli(["--check-export", export, .. options, "--json", Json]);
        return (exit, output, Cli.Json(Json));
    }

    private static string Fixture => ExportText.FixturePath("gate-a.ndjson");

    // ---- the axiom report, against Lean's #print axioms ---------------------------------------

    /// <summary>
    /// The expected lists are what Lean 4.36's <c>#print axioms</c> printed for each of these in
    /// <c>GateFixture.lean</c>: a theorem with no axioms, one for each standard axiom, an
    /// inductive type whose constructor's type uses one (reached only through the type's
    /// constructors), its constructor and recursor, a definition, and a user axiom.
    /// </summary>
    [Theory]
    [InlineData("t_none", "theorem", "")]
    [InlineData("t_propext", "theorem", "propext")]
    [InlineData("t_choice", "theorem", "Classical.choice")]
    [InlineData("t_quot", "theorem", "Quot.sound")]
    [InlineData("t_wrap", "theorem", "Classical.choice")]
    [InlineData("t_myax", "theorem", "myAx")]
    [InlineData("Wrap", "inductive", "Classical.choice")]
    [InlineData("Wrap.mk", "constructor", "Classical.choice")]
    [InlineData("Wrap.rec", "recursor", "Classical.choice")]
    [InlineData("pick", "definition", "Classical.choice")]
    [InlineData("Quot.lift", "quot", "")]
    public void The_axiom_report_is_what_Lean_prints(string name, string kind, string axioms)
    {
        (int exit, _, JsonElement report) = Gate(Fixture, "--target", name, "--expect-kind", $"{name}={kind}");

        Assert.Equal(0, exit);
        JsonElement target = Cli.Target(report, name);
        Assert.Equal(kind, target.GetProperty("kind").GetString());
        string[] expected = axioms.Length == 0 ? [] : axioms.Split(',');
        Assert.Equal(expected.OrderBy(a => a, StringComparer.Ordinal), Cli.Strings(target.GetProperty("axioms")));
    }

    // ---- passing --------------------------------------------------------------------------

    [Fact]
    public void Targets_within_the_standard_axioms_pass_and_the_verdict_says_so()
    {
        (int exit, string output, JsonElement report) = Gate(Fixture,
            "--target", "t_none", "--target", "t_propext", "--target", "t_choice", "--target", "t_quot", "--target", "t_wrap",
            "--allow-axioms", Standard);

        Assert.Equal(0, exit);
        Assert.Equal("VERDICT   accepted: every declaration was checked, and every target met the policy", Cli.LastLine(output));
        Assert.Equal("accepted", report.GetProperty("verdict").GetString());
        Assert.Equal(0, report.GetProperty("exitCode").GetInt32());
        Assert.All(report.GetProperty("allowedAxioms").EnumerateArray(), a => Assert.True(a.GetProperty("ok").GetBoolean()));
        Assert.All(report.GetProperty("targets").EnumerateArray(), t => Assert.True(t.GetProperty("passed").GetBoolean()));
    }

    [Fact]
    public void A_pinned_statement_that_matches_passes()
    {
        (_, _, JsonElement first) = Gate(Fixture, "--target", "t_propext");
        string statement = Cli.Target(first, "t_propext").GetProperty("statement").GetString()!;

        (int exit, _, _) = Gate(Fixture, "--expect-statement", $"t_propext={statement}");

        Assert.Equal(0, exit);
    }

    // ---- refused ----------------------------------------------------------------------------

    private static void AssertRefused(int exit, string output, JsonElement report)
    {
        Assert.Equal(3, exit);
        Assert.Equal(CheckExport.ExitRefused, exit);
        Assert.StartsWith("VERDICT   refused: the kernel accepted the file", Cli.LastLine(output), StringComparison.Ordinal);
        Assert.DoesNotContain("VERDICT   accepted", output, StringComparison.Ordinal);
        Assert.Equal("refused", report.GetProperty("verdict").GetString());
        Assert.Equal(3, report.GetProperty("exitCode").GetInt32());
    }

    [Fact]
    public void A_target_resting_on_an_axiom_outside_the_list_is_refused_and_the_axiom_named()
    {
        (int exit, string output, JsonElement report) = Gate(Fixture, "--target", "t_myax", "--allow-axioms", Standard);

        AssertRefused(exit, output, report);
        Assert.Equal(["myAx"], Cli.Strings(Cli.Target(report, "t_myax").GetProperty("disallowedAxioms")));
        Assert.Contains("t_myax depends on an axiom not allowed: myAx", output, StringComparison.Ordinal);
    }

    [Fact]
    public void A_missing_target_is_refused()
    {
        (int exit, string output, JsonElement report) = Gate(Fixture, "--target", "no_such_theorem");

        AssertRefused(exit, output, report);
        Assert.False(Cli.Target(report, "no_such_theorem").GetProperty("found").GetBoolean());
    }

    [Fact]
    public void A_target_is_a_theorem_unless_another_kind_is_asked_for()
    {
        (int exit, string output, JsonElement report) = Gate(Fixture, "--target", "myAx");

        AssertRefused(exit, output, report);
        Assert.Contains("myAx is an axiom, not a theorem", output, StringComparison.Ordinal);

        (int any, _, _) = Gate(Fixture, "--target", "myAx", "--expect-kind", "myAx=any");
        Assert.Equal(0, any);
    }

    [Fact]
    public void A_theorem_replaced_by_an_axiom_of_the_same_name_and_statement_is_refused()
    {
        ExportText export = ExportText.Load("gate-a.ndjson");
        (_, JsonObject thm) = export.Declaration("t_propext");
        export.SetDeclaration("t_propext", "axiom", new JsonObject
        {
            ["isUnsafe"] = false,
            ["levelParams"] = thm["levelParams"]!.DeepClone(),
            ["name"] = thm["name"]!.GetValue<int>(),
            ["type"] = thm["type"]!.GetValue<int>(),
        });
        string path = export.Write(_dir, "axiom-for-theorem.ndjson");

        // The kernel accepts the file: an axiom is a valid declaration.
        (int plain, _, _) = RunCli("--check-export", path);
        Assert.Equal(0, plain);

        (int exit, string output, JsonElement report) = Gate(path, "--target", "t_propext", "--allow-axioms", Standard);
        AssertRefused(exit, output, report);
        Assert.Contains("t_propext is an axiom, not a theorem", output, StringComparison.Ordinal);
        Assert.Equal(["t_propext"], Cli.Strings(Cli.Target(report, "t_propext").GetProperty("disallowedAxioms")));

        // Even when any kind is accepted, the axiom is its own dependency and is not allowed.
        (int anyKind, string anyOutput, JsonElement anyReport) = Gate(path, "--target", "t_propext", "--expect-kind", "t_propext=any", "--allow-axioms", Standard);
        AssertRefused(anyKind, anyOutput, anyReport);
    }

    [Fact]
    public void A_target_that_states_something_else_is_refused()
    {
        (_, _, JsonElement first) = Gate(Fixture, "--target", "t_choice");
        string other = Cli.Target(first, "t_choice").GetProperty("statement").GetString()!;

        (int exit, string output, JsonElement report) = Gate(Fixture, "--expect-statement", $"t_propext={other}");

        AssertRefused(exit, output, report);
        Assert.Contains("t_propext states", output, StringComparison.Ordinal);
    }

    /// <summary>
    /// An allow-list that trusted names would pass a file whose <c>propext</c> states anything.
    /// Here it states <c>True</c>, and a theorem rests on it.
    /// </summary>
    [Fact]
    public void A_standard_axiom_with_another_statement_is_not_allowed_by_its_name()
    {
        ExportText export = ExportText.Load("gate-a.ndjson");
        (_, JsonObject tNone) = export.Declaration("t_none");
        int trueType = tNone["type"]!.GetValue<int>();
        export.RemoveDeclaration("t_propext");
        (_, JsonObject propext) = export.Declaration("propext");
        propext["levelParams"] = new JsonArray();
        propext["type"] = trueType;
        export.SetDeclaration("propext", "axiom", propext);
        int propextConst = export.AddExpr(new JsonObject { ["const"] = new JsonObject { ["name"] = export.Name("propext"), ["us"] = new JsonArray() } });
        int fakeName = export.AddName("t_fake");
        export.Add("thm", new JsonObject
        {
            ["all"] = new JsonArray(fakeName),
            ["levelParams"] = new JsonArray(),
            ["name"] = fakeName,
            ["type"] = trueType,
            ["value"] = propextConst,
        });
        string path = export.Write(_dir, "fake-propext.ndjson");

        (int plain, _, _) = RunCli("--check-export", path);
        Assert.Equal(0, plain);

        (int exit, string output, JsonElement report) = Gate(path, "--target", "t_fake", "--allow-axioms", Standard);

        AssertRefused(exit, output, report);
        JsonElement allowed = report.GetProperty("allowedAxioms").EnumerateArray().Single(a => a.GetProperty("name").GetString() == "propext");
        Assert.False(allowed.GetProperty("ok").GetBoolean());
        Assert.Equal(["propext (statement is not the pinned one)"], Cli.Strings(Cli.Target(report, "t_fake").GetProperty("disallowedAxioms")));
    }

    [Fact]
    public void An_axiom_outside_the_standard_three_is_allowed_only_with_its_statement_pinned()
    {
        (int usage, _, string error) = RunCli("--check-export", Fixture, "--target", "t_myax", "--allow-axioms", "myAx");
        Assert.Equal(64, usage);
        Assert.Contains("must be pinned", error, StringComparison.Ordinal);

        (_, _, JsonElement first) = Gate(Fixture, "--target", "myAx", "--expect-kind", "myAx=axiom");
        string statement = Cli.Target(first, "myAx").GetProperty("statement").GetString()!;

        (int pinned, _, _) = Gate(Fixture, "--target", "t_myax", "--allow-axioms", $"{Standard},myAx={statement}");
        Assert.Equal(0, pinned);

        string wrong = new('0', 64);
        (int exit, string output, JsonElement report) = Gate(Fixture, "--target", "t_myax", "--allow-axioms", $"{Standard},myAx={wrong}");
        AssertRefused(exit, output, report);
    }

    [Fact]
    public void Every_theorem_can_be_judged_at_once()
    {
        (int exit, string output, JsonElement report) = Gate(Fixture, "--all-theorems", "--allow-axioms", Standard);

        AssertRefused(exit, output, report);
        string[] refused = [.. report.GetProperty("targets").EnumerateArray()
            .Where(t => !t.GetProperty("passed").GetBoolean()).Select(t => t.GetProperty("name").GetString()!)];
        Assert.Equal(["t_myax"], refused);
        Assert.True(report.GetProperty("targets").GetArrayLength() >= 6);
    }

    // ---- the kernel's verdict comes first ------------------------------------------------------

    [Fact]
    public void A_file_the_kernel_rejects_is_rejected_whatever_the_policy()
    {
        ExportText export = ExportText.Load("gate-a.ndjson");
        // t_choice's proof replaced by t_propext's, which comes earlier in the file.
        (_, JsonObject choice) = export.Declaration("t_choice");
        (_, JsonObject propext) = export.Declaration("t_propext");
        choice["value"] = propext["value"]!.GetValue<int>();
        export.SetDeclaration("t_choice", "thm", choice);
        string path = export.Write(_dir, "swapped.ndjson");

        (int exit, string output, JsonElement report) = Gate(path, "--target", "t_choice", "--allow-axioms", Standard);

        Assert.Equal(1, exit);
        Assert.Equal("kernel-rejected", report.GetProperty("reason").GetString());
        Assert.Equal(KernelIdentity.Value, report.GetProperty("kernel").GetString());
        Assert.StartsWith("VERDICT   rejected", Cli.LastLine(output), StringComparison.Ordinal);
        Assert.Equal("rejected", report.GetProperty("verdict").GetString());
        Assert.False(report.GetProperty("policyJudged").GetBoolean());
    }

    /// <summary>
    /// A report is asked for, but the export cannot even be read: the report must still be
    /// written and say rejected, so a report left from an earlier run is never taken for this one.
    /// </summary>
    [Fact]
    public void A_gate_run_on_an_unreadable_export_still_writes_its_report()
    {
        ExportText export = ExportText.Load("gate-a.ndjson");
        // t_propext's proof replaced by t_choice's, which is defined only later: not well formed.
        (_, JsonObject choice) = export.Declaration("t_choice");
        (_, JsonObject propext) = export.Declaration("t_propext");
        propext["value"] = choice["value"]!.GetValue<int>();
        export.SetDeclaration("t_propext", "thm", propext);
        string path = export.Write(_dir, "forward.ndjson");
        File.WriteAllText(Json, """{"schema":"diesis-gate-report-1","verdict":"accepted","exitCode":0}""");

        (int exit, string output, JsonElement report) = Gate(path, "--target", "t_propext", "--allow-axioms", Standard);

        Assert.Equal(1, exit);
        Assert.Equal("malformed-export", report.GetProperty("reason").GetString());
        Assert.Equal(KernelIdentity.Value, report.GetProperty("kernel").GetString());
        Assert.Contains("REJECTED  the export is not well formed", output, StringComparison.Ordinal);
        Assert.Equal("rejected", report.GetProperty("verdict").GetString());
        Assert.Equal(1, report.GetProperty("exitCode").GetInt32());
        Assert.False(report.GetProperty("policyJudged").GetBoolean());
    }

    [Fact]
    public void A_plain_check_has_no_gate_output()
    {
        (int exit, string output, _) = RunCli("--check-export", Fixture);

        Assert.Equal(0, exit);
        Assert.Equal("VERDICT   accepted: every declaration was checked", Cli.LastLine(output));
        Assert.DoesNotContain("Gate", output, StringComparison.Ordinal);
    }

    [Fact]
    public void An_axiom_allow_list_needs_a_target_selector()
    {
        (int exit, _, string error) = RunCli("--check-export", Fixture, "--allow-axioms", Standard);
        Assert.Equal(64, exit);
        Assert.Contains("--target", error, StringComparison.Ordinal);
    }

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void An_empty_theorem_selection_cannot_certify_an_export(bool headerOnly)
    {
        string path = Path.Combine(_dir, "prefix.ndjson");
        var lines = File.ReadLines(Fixture).TakeWhile(l => !l.StartsWith("{\"thm\"", StringComparison.Ordinal));
        File.WriteAllLines(path, headerOnly ? lines.Take(1) : lines);
        (int exit, string output, JsonElement report) = Gate(path, "--all-theorems", "--allow-axioms", Standard);
        Assert.Equal(3, exit);
        Assert.Empty(report.GetProperty("targets").EnumerateArray());
        Assert.Contains("no theorems", output, StringComparison.Ordinal);
        Assert.Equal("policy-refused", report.GetProperty("reason").GetString());
        Assert.Equal(3, Gate(path, "--all-theorems").Exit);
        (int plainExit, _, JsonElement plain) = Gate(path);
        Assert.Equal(0, plainExit);
        Assert.False(plain.GetProperty("policyJudged").GetBoolean());
    }

    [Fact]
    public void A_memory_stop_identifies_the_build_without_judging_the_policy()
    {
        (int exit, _, JsonElement report) = Gate(Fixture, "--memory-limit", "1", "--target", "t_none");
        Assert.Equal(75, exit);
        Assert.Equal("resource-limit", report.GetProperty("reason").GetString());
        Assert.Equal(KernelIdentity.Value, report.GetProperty("kernel").GetString());
        Assert.False(report.GetProperty("policyJudged").GetBoolean());
    }

    [Fact]
    public void Positional_target_pins_do_not_change_the_allowed_axiom_scheme()
    {
        (int exit, _, JsonElement report) = Gate(Fixture, "--statement-scheme", "v2",
            "--target", "t_choice", "--allow-axioms", Standard);
        Assert.Equal(0, exit);
        var choice = report.GetProperty("allowedAxioms").EnumerateArray()
            .Single(a => a.GetProperty("name").GetString() == "Classical.choice");
        Assert.Equal(StandardAxioms.Statement("Classical.choice").ToHex(), choice.GetProperty("statement").GetString());
    }

    [Fact]
    public void Positional_statements_respect_parameter_order_and_isolate_each_target()
    {
        // The same sort node appears under two different lists of parameters.
        string path = Path.Combine(_dir, "params.ndjson");
        File.WriteAllText(path, File.ReadLines(Fixture).First() + "\n" + """
            {"in":1,"str":{"pre":0,"str":"u"}}
            {"in":2,"str":{"pre":0,"str":"v"}}
            {"in":3,"str":{"pre":0,"str":"first"}}
            {"in":4,"str":{"pre":0,"str":"second"}}
            {"in":5,"str":{"pre":0,"str":"renamed"}}
            {"in":6,"str":{"pre":0,"str":"family"}}
            {"in":7,"str":{"pre":0,"str":"applied"}}
            {"in":8,"str":{"pre":0,"str":"alternate"}}
            {"il":1,"param":1}
            {"il":2,"param":2}
            {"ie":0,"sort":1}
            {"ie":1,"sort":2}
            {"il":3,"succ":1}
            {"il":4,"succ":2}
            {"axiom":{"isUnsafe":false,"levelParams":[1],"name":6,"type":0}}
            {"const":{"name":6,"us":[3]},"ie":2}
            {"const":{"name":6,"us":[4]},"ie":3}
            {"axiom":{"isUnsafe":false,"levelParams":[1],"name":7,"type":2}}
            {"axiom":{"isUnsafe":false,"levelParams":[2],"name":8,"type":3}}
            {"axiom":{"isUnsafe":false,"levelParams":[1,2],"name":3,"type":0}}
            {"axiom":{"isUnsafe":false,"levelParams":[2,1],"name":4,"type":0}}
            {"axiom":{"isUnsafe":false,"levelParams":[2,1],"name":5,"type":1}}
            """);
        string[] options = ["--expect-kind", "first=axiom", "--expect-kind", "second=axiom",
            "--expect-kind", "renamed=axiom", "--expect-kind", "applied=axiom", "--expect-kind", "alternate=axiom"];
        static string Pin(JsonElement r, string name) => Cli.Target(r, name).GetProperty("statement").GetString()!;
        (int legacyExit, _, JsonElement legacy) = Gate(path, options);
        Assert.Equal(0, legacyExit);
        Assert.NotEqual(Pin(legacy, "first"), Pin(legacy, "renamed"));
        (int exit, _, JsonElement report) = Gate(path, [.. options, "--statement-scheme", "v2"]);
        Assert.Equal(0, exit);
        Assert.Equal("v2", report.GetProperty("statementScheme").GetString());
        string pin = Pin(report, "first");
        Assert.NotEqual(Pin(legacy, "first"), pin);
        Assert.Equal(pin, Pin(report, "renamed"));
        Assert.Equal(Pin(report, "applied"), Pin(report, "alternate"));
        Assert.NotEqual(pin, Pin(report, "second"));
        Assert.Equal(0, Gate(path, "--statement-scheme", "v2", "--expect-kind", "renamed=axiom",
            "--expect-statement", $"renamed={pin}").Exit);
        Assert.Equal(3, Gate(path, "--statement-scheme", "v2", "--expect-kind", "second=axiom",
            "--expect-statement", $"second={pin}").Exit);
    }

    // ---- usage --------------------------------------------------------------------------------

    [Theory]
    [InlineData("--no-such-option", "x")]
    [InlineData("--memory-limit", "0")]
    [InlineData("--memory-limit", "-1")]
    [InlineData("--memory-limit", " ")]
    [InlineData("--memory-limit", "9223372036854775808")]
    [InlineData("--memory-limit", "1", "--memory-limit", "2")]
    [InlineData("--statement-scheme", "v3")]
    [InlineData("--target")]
    [InlineData("--expect-kind", "t_none=lemma")]
    [InlineData("--expect-statement", "t_none=abc")]
    [InlineData("--allow-axioms", "propext=xyz")]
    [InlineData("--manifest", "m.json")]
    [InlineData("--manifest-sha256", "0000000000000000000000000000000000000000000000000000000000000000")]
    [InlineData("--manifest", "m.json", "--manifest-sha256", "0000000000000000000000000000000000000000000000000000000000000000", "--write-manifest", "n.json")]
    public void A_malformed_gate_option_is_a_usage_error(params string[] options)
    {
        (int exit, string output, string error) = RunCli(["--check-export", Fixture, .. options]);

        Assert.Equal(64, exit);
        Assert.Contains("usage:", error, StringComparison.Ordinal);
        Assert.DoesNotContain("VERDICT", output, StringComparison.Ordinal);
    }
}

public sealed class GateTests(ValueKernelClassGuard guard) : GateTestsBase(guard)
{
    protected override bool UseValueChecker => true;
}

public sealed class GateTests_TermKernel(ValueKernelClassGuard guard) : GateTestsBase(guard)
{
    protected override bool UseValueChecker => false;
}
