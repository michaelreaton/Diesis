// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Text.Json;
using System.Text.Json.Nodes;
using System.Text.RegularExpressions;
using Diesis.Cli;
using Diesis.Load;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// The gate on a file that several threads checked: the same report, to the byte, as the check on
/// one thread gives, whatever the verdict, and none on anything that was not checked.
/// </summary>
public abstract class ParallelGateTestsBase(ValueKernelClassGuard guard) : DualKernelTestBase(guard)
{
    private const string Standard = "propext,Quot.sound,Classical.choice";
    private const string Again = "Checking again on one thread.";

    private readonly string _dir = Directory.CreateTempSubdirectory("diesis-jobs-gate-").FullName;

    private string Json => Path.Combine(_dir, "report.json");

    private static string Fixture => ExportText.FixturePath("gate-a.ndjson");

    protected override void DisposeCore()
    {
        CheckExport.BeforeDeclarationForTesting = null;
        Diesis.Cli.Gate.BeforeFindingAheadForTesting = null;
        Directory.Delete(_dir, recursive: true);
    }

    private (int Exit, string Out, byte[] Report) Run(string export, int jobs, string[] options)
    {
        File.WriteAllText(Json, "a report of an earlier run");
        string[] threads = jobs == 1 ? [] : ["--jobs", jobs.ToString()];
        (int exit, string output, _) = Cli.RunWithKernel(
            UseValueChecker, ["--check-export", export, .. threads, .. options, "--json", Json]);
        return (exit, output, File.ReadAllBytes(Json));
    }

    /// <summary>The report of the gate and the verdict, without the time it took.</summary>
    private static string Judgment(string output)
    {
        int at = output.LastIndexOf("\nGate\n", StringComparison.Ordinal);
        return Regex.Replace(at < 0 ? Cli.LastLine(output) : output[at..], @"(names, )\d+\.\ds", "$1");
    }

    /// <summary>Checks a file on one thread and on several, and that nothing the gate says differs.</summary>
    private JsonElement Same(string export, int expected, params string[] options)
    {
        (int exit, string output, byte[] report) = Run(export, 1, options);
        Assert.Equal(expected, exit);
        Assert.DoesNotContain("threads", output, StringComparison.Ordinal);

        foreach (int jobs in new[] { 2, 8 })
        {
            (int parallelExit, string parallelOutput, byte[] parallelReport) = Run(export, jobs, options);
            Assert.Equal(expected, parallelExit);
            Assert.Equal(report, parallelReport);
            Assert.Equal(Judgment(output), Judgment(parallelOutput));

            // What the kernel accepts the threads decide. One thread says what is wrong with the rest,
            // unless it cannot even be read.
            Assert.DoesNotContain("Checking on one thread:", parallelOutput, StringComparison.Ordinal);
            string reason = JsonNode.Parse(report)!["reason"]!.GetValue<string>();
            Assert.Equal(reason is "kernel-rejected" or "declined", parallelOutput.Contains(Again, StringComparison.Ordinal));
        }

        using JsonDocument parsed = JsonDocument.Parse(report);
        return parsed.RootElement.Clone();
    }

    // ---- the same report ------------------------------------------------

    [Theory]
    [InlineData(0)]
    [InlineData(0, "--target", "t_none", "--target", "t_propext", "--allow-axioms", Standard)]
    [InlineData(0, "--target", "t_choice", "--statement-scheme", "v2")]
    [InlineData(0, "--expect-kind", "Wrap=inductive", "--expect-kind", "Wrap.rec=recursor", "--expect-kind", "Wrap.mk=constructor", "--expect-kind", "Quot=quot", "--expect-kind", "pick=any")]
    [InlineData(0, "--all-theorems")]
    [InlineData(3, "--all-theorems", "--allow-axioms", Standard)]
    [InlineData(3, "--all-theorems", "--allow-axioms", Standard, "--statement-scheme", "v2", "--target", "t_wrap")]
    [InlineData(3, "--target", "t_none", "--target", "no.such", "--target", "t_propext")]
    [InlineData(3, "--target", "t_none", "--target", "«unclosed")]
    [InlineData(3, "--target", "pick")]
    [InlineData(3, "--expect-statement", "t_none=0000000000000000000000000000000000000000000000000000000000000000")]
    [InlineData(3, "--target", "t_myax", "--allow-axioms", "myAx=0000000000000000000000000000000000000000000000000000000000000000,propext")]
    [InlineData(3, "--target", "t_choice", "--allow-axioms", "propext")]
    public void The_report_on_an_accepted_file_is_the_one_of_one_thread(int exit, params string[] options)
        => Same(Fixture, exit, options);

    /// <summary>Thousands of declarations with every built-in, and literals in statements and in what they name.</summary>
    [Theory]
    [InlineData("v1")]
    [InlineData("v2")]
    public void Every_theorem_of_a_part_of_Leans_library_is_reported_alike(string scheme)
    {
        string path = Path.Combine(_dir, "prelude.ndjson");
        File.WriteAllText(path, LeanCorePrelude.Text());

        JsonElement report = Same(path, 0, "--all-theorems", "--allow-axioms", Standard, "--statement-scheme", scheme);

        Assert.True(report.GetProperty("targets").GetArrayLength() > 50);
    }

    [Fact]
    public void A_proof_by_sorry_is_refused()
    {
        ExportText export = ExportText.Load("gate-a.ndjson");
        export.ReplaceEverywhere("\"myAx\"", "\"sorryAx\"");

        JsonElement report = Same(export.Write(_dir, "sorry.ndjson"), 3, "--all-theorems", "--allow-axioms", Standard);

        Assert.Equal(["sorryAx"], Cli.Strings(Cli.Target(report, "t_myax").GetProperty("disallowedAxioms")));
    }

    [Fact]
    public void A_file_without_theorems_is_refused()
    {
        string path = Path.Combine(_dir, "none.ndjson");
        File.WriteAllLines(path, File.ReadLines(Fixture).TakeWhile(l => !l.StartsWith("{\"thm\"", StringComparison.Ordinal)));
        Same(path, 3, "--all-theorems", "--allow-axioms", Standard);
    }

    // ---- not accepted ---------------------------------------------------

    /// <summary>A copy of the fixture in which one theorem has the proof of another.</summary>
    private string WithProofOf(string theorem, string other)
    {
        ExportText export = ExportText.Load("gate-a.ndjson");
        (_, JsonObject changed) = export.Declaration(theorem);
        changed["value"] = export.Declaration(other).Body["value"]!.GetValue<int>();
        export.SetDeclaration(theorem, "thm", changed);
        return export.Write(_dir, theorem + ".ndjson");
    }

    [Theory]
    [InlineData("--target", "t_choice")]  // the theorem with the wrong proof
    [InlineData("--target", "t_none")]    // another one
    [InlineData("--all-theorems")]
    public void A_wrong_proof_is_rejected_whatever_is_asked(params string[] options)
    {
        JsonElement report = Same(WithProofOf("t_choice", "t_propext"), 1, [.. options, "--allow-axioms", Standard]);
        Assert.Equal("kernel-rejected", report.GetProperty("reason").GetString());
        Assert.False(report.GetProperty("policyJudged").GetBoolean());
    }

    [Fact]
    public void A_file_that_is_not_well_formed_is_rejected()
        => Same(WithProofOf("t_propext", "t_choice"), 1, "--target", "t_propext");

    [Fact]
    public void A_missing_file_has_no_verdict()
        => Assert.Equal("no-input", Same(Path.Combine(_dir, "nowhere.ndjson"), 66, "--target", "t_none")
            .GetProperty("reason").GetString());

    [Fact]
    public void A_declined_declaration_declines_the_file_whatever_is_asked()
    {
        CheckExport.BeforeDeclarationForTesting = name =>
        {
            if (name == "t_propext") throw new BudgetExceededException("the numeral is too large");
        };

        JsonElement report = Same(Fixture, 2, "--target", "t_none", "--allow-axioms", Standard);

        Assert.Equal(1, report.GetProperty("declarations").GetProperty("declined").GetInt32());
    }

    [Fact]
    public void A_check_on_several_threads_that_was_abandoned_leaves_nothing_in_the_report()
    {
        string[] options = ["--all-theorems", "--allow-axioms", Standard];
        (int exit, string output, byte[] report) = Run(Fixture, 1, options);
        int calls = 0;
        CheckExport.BeforeDeclarationForTesting = name =>
        {
            if (name == "t_wrap" && ++calls == 1) throw new InvalidOperationException("only on several threads");
        };

        (int second, string secondOutput, byte[] secondReport) = Run(Fixture, 4, options);

        Assert.Contains(Again, secondOutput, StringComparison.Ordinal);
        Assert.Equal(2, calls);
        Assert.Equal(exit, second);
        Assert.Equal(report, secondReport);
        Assert.Equal(Judgment(output), Judgment(secondOutput));
        Assert.Single(Regex.Matches(secondOutput, "^Gate$", RegexOptions.Multiline));
    }

    /// <summary>
    /// Memory that runs out for the report on several threads says nothing about the file, which one
    /// thread may still have room for. Any other fault there is one of the checker.
    /// </summary>
    [Theory]
    [InlineData(typeof(OutOfMemoryException), 3)]
    [InlineData(typeof(InvalidOperationException), 70)]
    public void A_fault_while_the_report_is_worked_out_on_several_threads(Type fault, int expected)
    {
        string[] options = ["--all-theorems", "--allow-axioms", Standard];
        (_, string output, byte[] report) = Run(Fixture, 1, options);
        // As it comes from one of the threads.
        Diesis.Cli.Gate.BeforeFindingAheadForTesting =
            () => throw new AggregateException((Exception)Activator.CreateInstance(fault)!);

        (int exit, string faulty, byte[] faultyReport) = Run(Fixture, 4, options);

        Assert.Equal(expected, exit);
        Assert.Equal(expected == 3, faulty.Contains(Again, StringComparison.Ordinal));
        if (expected == 3)
        {
            Assert.Equal(report, faultyReport);
            Assert.Equal(Judgment(output), Judgment(faulty));
        }
        else
        {
            Assert.Equal("internal-error", JsonNode.Parse(faultyReport)!["reason"]!.GetValue<string>());
            Assert.DoesNotContain("VERDICT", faulty, StringComparison.Ordinal);
        }
    }

    // ---- nothing is judged that was not checked -------------------------

    /// <summary>
    /// What a broken driver would do: ask for the judgment while a declaration is unchecked, without
    /// one of the declarations, or for a file that was not accepted. The gate answers none of them.
    /// </summary>
    [Theory]
    [InlineData("")]
    [InlineData("unchecked")]
    [InlineData("skipped")]
    [InlineData("not entered")]
    [InlineData("rejected")]
    public void The_gate_judges_nothing_that_was_not_checked(string fault)
    {
        string path = Path.Combine(_dir, "two.ndjson");
        File.WriteAllLines(path,
        [
            ProfileFixtures.Header,
            """{"in":1,"str":{"pre":0,"str":"A"}}""",
            """{"in":2,"str":{"pre":0,"str":"a"}}""",
            """{"il":1,"succ":0}""",
            """{"ie":0,"sort":1}""",
            """{"ie":1,"const":{"name":1,"us":[]}}""",
            """{"axiom":{"isUnsafe":false,"levelParams":[],"name":1,"type":0}}""",
            """{"axiom":{"isUnsafe":false,"levelParams":[],"name":2,"type":1}}""",
        ]);
        ExportFile file = ExportReader.ReadFile(path, new ExportReaderOptions { InternLoadedNodes = true });
        var env = new Env();
        var tc = new TypeChecker(env, file.Exprs) { UseValueChecker = UseValueChecker };
        GateOptions options = GateOptions.Parse(["--expect-kind", "A=axiom"], TextWriter.Null)!;
        Gate gate = Gate.Prepare(options, path, 2, out _)!;
        gate.Attach(file, env, tc);

        foreach (ExportedDeclaration d in file.Declarations)
        {
            var axiom = (ExportedAxiom)d;
            bool last = ReferenceEquals(d, file.Declarations[^1]);
            Assert.False(gate.TryAdmit(d));
            if (!last || fault != "skipped") tc.Register(ConstantKind.Axiom, axiom.Name, axiom.LevelParams, axiom.Type, null);
            if (!last || fault != "not entered") gate.Entered(d);
        }
        List<ConstantInfo> round = tc.ScheduleRest();
        foreach (ConstantInfo info in round)
            if (fault != "unchecked" || info != round[^1]) tc.CheckRegistered(info);

        int Conclude() => gate.Conclude(fault == "rejected" ? 1 : 0, "VERDICT", 0, 2, 0, 0, 0);

        TextWriter console = Console.Out;
        Console.SetOut(TextWriter.Null);
        try
        {
            if (fault.Length == 0) Assert.Equal(0, Conclude());
            else Assert.Throws<InvalidOperationException>(() => { Conclude(); });
        }
        finally
        {
            Console.SetOut(console);
        }
    }

    [Fact]
    public void A_manifest_is_never_used_on_several_threads()
    {
        GateOptions options = GateOptions.Parse(["--write-manifest", Path.Combine(_dir, "m.json")], TextWriter.Null)!;
        Assert.Throws<ArgumentException>(() => Gate.Prepare(options, Fixture, 2, out _));
    }
}

public sealed class ParallelGateTests(ValueKernelClassGuard guard) : ParallelGateTestsBase(guard)
{
    protected override bool UseValueChecker => true;
}

public sealed class ParallelGateTests_TermKernel(ValueKernelClassGuard guard) : ParallelGateTestsBase(guard)
{
    protected override bool UseValueChecker => false;
}
