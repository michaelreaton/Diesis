// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.IO;
using System.Linq;
using System.Text;
using System.Text.Json;
using Diesis.Cli;
using Diesis.Kernel;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// An export that ends after its first line, or that has names and terms and declares nothing. Nothing in it is wrong, so it is
/// accepted as Lean does it. Whoever expected a proof there has to see that there was none.
/// </summary>
public sealed class EmptyExportTests : IDisposable
{
    private const string Nothing = "the file has no declaration, so nothing was checked", Verdict = "VERDICT   accepted: " + Nothing;

    private readonly string _dir = Directory.CreateTempSubdirectory("diesis-empty-").FullName;

    public void Dispose() => Directory.Delete(_dir, recursive: true);

    private string Json => Path.Combine(_dir, "report.json");

    private string Write(string name, string text)
    {
        string path = Path.Combine(_dir, name);
        File.WriteAllText(path, text);
        return path;
    }

    private string Empty => Write("empty.ndjson", ProfileFixtures.Header + "\n");

    private static string OneAxiom
    {
        get
        {
            var b = new ExportBuilder();
            return b.Axiom("A", b.Sort(b.One)).Text;
        }
    }

    private static void SaysNothingWasChecked(string output)
    {
        Assert.Contains(Nothing, output, StringComparison.Ordinal);
        Assert.DoesNotContain("every declaration was checked", output, StringComparison.Ordinal);
        Assert.DoesNotContain("checked all", output, StringComparison.Ordinal);
    }

    [Theory]
    [InlineData("")]
    [InlineData("--second", "off")]
    [InlineData("--second", "all")]
    [InlineData("--jobs", "4")]
    [InlineData("--json", "")]
    [InlineData("--allow-axioms", "propext", "--all-theorems", "")]
    public void The_check_accepts_it_and_says_that_nothing_was_checked(params string[] options)
    {
        string names = "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"A\"}}\n{\"ie\":0,\"sort\":0}\n";
        options = [.. options.Where(static option => option.Length > 0)];
        if (options is ["--json"]) options = ["--json", Json];
        foreach (string path in new[] { Empty, Write("names.ndjson", ProfileFixtures.Header + "\n" + names) })
        {
            (int exit, string output, _) = Cli.Run(["--check-export", path, .. options]);
            SaysNothingWasChecked(output);
            if (options.Contains("--all-theorems"))
            {
                // The policy wants a theorem, and there is none.
                Assert.Equal(CheckExport.ExitRefused, exit);
                Assert.StartsWith($"VERDICT   refused: the kernel accepted the file ({Nothing}), and the policy refused it", Cli.LastLine(output), StringComparison.Ordinal);
                continue;
            }
            Assert.Equal(CheckExport.ExitAccepted, exit);
            Assert.Equal(Verdict, Cli.LastLine(output));
            if (!options.Contains("off")) Assert.Contains("SECOND    accepted too: a second kernel, written apart from the first, found no declaration either", output, StringComparison.Ordinal);
        }
    }

    [Fact]
    public void The_report_of_the_gate_has_a_reason_of_its_own_for_it()
    {
        Assert.Equal(CheckExport.ExitAccepted, Cli.Run("--check-export", Empty, "--json", Json).Exit);
        JsonElement report = Cli.Json(Json);
        Assert.Equal(("accepted", 0, "no-declarations"), (Text(report, "verdict"), report.GetProperty("exitCode").GetInt32(), Text(report, "reason")));

        Assert.Equal(CheckExport.ExitAccepted, Cli.Run("--check-export", Write("one.ndjson", OneAxiom), "--json", Json).Exit);
        Assert.Equal("accepted", Text(Cli.Json(Json), "reason"));
    }

    [Fact]
    public void A_manifest_of_it_admits_nothing_and_says_so()
    {
        string manifest = Path.Combine(_dir, "manifest.txt");
        (int exit, string output, _) = Cli.Run("--check-export", Empty, "--write-manifest", manifest);
        Assert.Equal((CheckExport.ExitAccepted, Verdict), (exit, Cli.LastLine(output)));
        string digest = output.Split("SHA-256 ")[1][..64];
        (exit, output, _) = Cli.Run("--check-export", Empty, "--manifest", manifest, "--manifest-sha256", digest);
        Assert.Equal((CheckExport.ExitAccepted, Verdict), (exit, Cli.LastLine(output)));
    }

    [Fact]
    public void Why_says_that_nothing_was_checked()
    {
        (int exit, string output, _) = Cli.Run("--why", "sorryAx", Empty, "--json", Json);
        Assert.Equal((CheckExport.ExitAccepted, Verdict), (exit, Cli.LastLine(output)));
        Assert.Equal(("accepted", "no-declarations"), (Text(Cli.Json(Json), "verdict"), Text(Cli.Json(Json), "reason")));
    }

    [Fact]
    public void Changed_says_that_nothing_was_checked_with_and_without_a_record()
    {
        string export = Empty;
        foreach (string expected in new[] { "there is no record", "Record     still holds" })
        {
            (int exit, string output, _) = Cli.Run("--changed", export, "--json", Json);
            Assert.Contains(expected, output, StringComparison.Ordinal);
            Assert.Equal((CheckExport.ExitAccepted, Verdict), (exit, Cli.LastLine(output)));
            Assert.Equal(("accepted", "no-declarations"), (Text(Cli.Json(Json), "verdict"), Text(Cli.Json(Json), "reason")));
        }

        // From something to nothing, and back.
        File.WriteAllText(export, OneAxiom);
        Assert.StartsWith("VERDICT   accepted: every declaration was checked", Cli.LastLine(Cli.Run("--changed", export, "--json", Json).Out), StringComparison.Ordinal);
        Assert.Equal("accepted", Text(Cli.Json(Json), "reason"));
        File.WriteAllText(export, ProfileFixtures.Header + "\n");
        Assert.Equal(Verdict, Cli.LastLine(Cli.Run("--changed", export).Out));
    }

    /// <summary>These two want something that an empty file does not have, so none of them accepts one.</summary>
    [Fact]
    public void Compare_and_seal_refuse_it()
    {
        string empty = Empty, one = Write("one.ndjson", OneAxiom);
        foreach (string[] command in new string[][] { ["--compare", empty, empty], ["--compare", one, empty], ["--compare", empty, one], ["--seal", "A", empty] })
        {
            (int exit, string output, _) = Cli.Run(command);
            Assert.Equal(CheckExport.ExitRefused, exit);
            Assert.StartsWith("VERDICT   refused", Cli.LastLine(output), StringComparison.Ordinal);
        }
    }

    [Fact]
    public void The_library_gives_it_as_the_reason()
    {
        const string Sentence = "The file has no declaration, so nothing was checked.";
        CheckResult result = ProofChecker.Check(Empty);
        Assert.Equal((CheckVerdict.Accepted, Sentence), (result.Verdict, result.Reason));
        Assert.Empty(result.Declarations);
        Assert.Equal("Every declaration was checked.", ProofChecker.Check(Write("one.ndjson", OneAxiom)).Reason);

        ProofSession session = ProofSession.Open(Empty);
        Assert.Equal((CheckVerdict.Accepted, Sentence), (session.Base.Verdict, session.Base.Reason));
        CheckResult nothing = session.Check(new MemoryStream(Encoding.UTF8.GetBytes(ProfileFixtures.Header + "\n")));
        Assert.Equal((CheckVerdict.Accepted, Sentence), (nothing.Verdict, nothing.Reason));
        Assert.Equal("Every declaration was checked.", session.Check(new MemoryStream(Encoding.UTF8.GetBytes(OneAxiom))).Reason);
    }

    /// <summary>It has nothing new in it, and yet it is not empty: its declaration is the one that was checked with the base.</summary>
    [Fact]
    public void A_question_that_only_repeats_the_base_is_not_taken_for_an_empty_one()
    {
        ProofSession session = ProofSession.Open(Write("base.ndjson", OneAxiom));
        CheckResult result = session.Check(new MemoryStream(Encoding.UTF8.GetBytes(OneAxiom)));
        Assert.Equal((CheckVerdict.Accepted, "Every declaration was checked."), (result.Verdict, result.Reason));
    }

    private static string? Text(JsonElement report, string field) => report.GetProperty(field).GetString();
}
