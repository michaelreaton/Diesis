// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using System.IO.Compression;
using System.Linq;
using System.Text;
using Diesis.Cli;
using Diesis.Cli.Project;
using Diesis.Kernel;
using Diesis.Load;
using Diesis.Second;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// Lean 4.33.1, 4.34.0 and 4.34.1 have the rules of 4.36.0 and one more: their kernel may run compiled code for
/// <c>Lean.reduceBool</c> and <c>Lean.reduceNat</c>. So their exports are checked, and one with these names is declined.
/// </summary>
public sealed class EarlierLeanTests : IDisposable
{
    private static readonly string[] Versions = ["4.33.1", "4.34.0", "4.34.1"];

    /// <summary>
    /// The theorems of tests/fixtures/native, and the name for which each is declined: by the first kernel, which looks at what a
    /// theorem states before it looks at the proof, and by the second, which begins with the proof.
    /// </summary>
    private static readonly (string Theorem, string First, string Second)[] NeedCode =
    [
        ("bool_by_code", "Lean.reduceBool", "Lean.reduceBool"),
        ("nat_by_code", "Lean.reduceNat", "Lean.reduceNat"),
        ("bool_by_axiom", "Lean.reduceBool", "Lean.ofReduceBool"),
        ("nat_by_axiom", "Lean.reduceNat", "Lean.ofReduceNat"),
    ];

    private readonly string _dir = Directory.CreateTempSubdirectory("diesis-earlier-").FullName;

    public void Dispose() => Directory.Delete(_dir, recursive: true);

    public static TheoryData<string> Covered => [.. Versions];

    public static TheoryData<string, string, string, string> NeedingCode
    {
        get
        {
            var data = new TheoryData<string, string, string, string>();
            foreach (string version in Versions)
                foreach ((string theorem, string first, string second) in NeedCode) data.Add(version, theorem, first, second);
            return data;
        }
    }

    private static bool IsCoveringBuild => LeanProfile.Version == "4.36.0";

    private static string Header(string version) => File.ReadAllText(Path.Combine(ProfileFixtures.DirectoryPath, version + ".json")).TrimEnd();

    /// <summary>The same export with the first line of another version of Lean.</summary>
    private static string As(string version, string export) => Header(version) + export[export.IndexOf('\n', StringComparison.Ordinal)..];

    private static string Native(string name)
    {
        using var packed = new GZipStream(File.OpenRead(Path.Combine(AppContext.BaseDirectory, "fixtures", "native", name + ".ndjson.gz")), CompressionMode.Decompress);
        return new StreamReader(packed).ReadToEnd();
    }

    private static string Gate => File.ReadAllText(Path.Combine(AppContext.BaseDirectory, "fixtures", "gate", "gate-a.ndjson"));

    private string Write(string text)
    {
        string path = Path.Combine(_dir, Guid.NewGuid().ToString("N") + ".ndjson");
        File.WriteAllText(path, text);
        return path;
    }

    private static MemoryStream Bytes(string text) => new(Encoding.UTF8.GetBytes(text));

    // ---- which versions

    [Theory]
    [MemberData(nameof(Covered))]
    public void Its_exports_are_checked_by_the_4_36_build_alone(string version)
    {
        string good = Write(As(version, Gate));
        string bad = Write(As(version, Gate) + "{\"ie\":100000,\"sort\":0}\n{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[],\"name\":1,\"type\":100000}}\n");
        foreach (string kernel in new[] { "1", "0" })
        {
            (int exit, string output, _) = Cli.RunWithKernel(kernel == "1", "--check-export", good, "--second", "all");
            Assert.Equal(IsCoveringBuild ? CheckExport.ExitAccepted : CheckExport.ExitDeclined, exit);
            Assert.Contains(IsCoveringBuild ? $"lean {version}, kernel 4.36.0" : "Expected Lean", output, StringComparison.Ordinal);
            if (IsCoveringBuild) Assert.Contains("SECOND    accepted too", output, StringComparison.Ordinal);
            Assert.Equal(IsCoveringBuild ? CheckExport.ExitRejected : CheckExport.ExitDeclined, Cli.RunWithKernel(kernel == "1", "--check-export", bad).Exit);
        }
    }

    /// <summary>The versions next to them, each with its own commit and with the commit of one that is covered.</summary>
    [Theory]
    [InlineData("4.33.0", "d8b18978322de05a8f3dba51ef03cf5461676c17")]
    [InlineData("4.34.0-rc1", "3447a668783dbce1a8fdb97101dd067687b2b418")]
    [InlineData("4.33.2", "")]
    [InlineData("4.34.2", "")]
    [InlineData("4.32.0", "")]
    [InlineData("4.33.1-rc1", "")]
    [InlineData("4.33", "")]
    [InlineData("", "")]
    public void The_versions_beside_them_are_declined(string version, string commit)
    {
        foreach (string covered in Versions)
        {
            string header = Header(covered).Replace($"\"version\":\"{covered}\"", $"\"version\":\"{version}\"", StringComparison.Ordinal);
            Assert.NotEqual(Header(covered), header);
            string ofCovered = header.Split("\"githash\":\"")[1][..40];
            foreach (string hash in new[] { ofCovered, commit.Length > 0 ? commit : ofCovered })
            {
                (int exit, string output, _) = Cli.Run("--check-export", Write(header.Replace(ofCovered, hash, StringComparison.Ordinal) + "\n"));
                Assert.Equal(CheckExport.ExitDeclined, exit);
                Assert.Contains("Expected Lean " + LeanProfile.Version, output, StringComparison.Ordinal);
            }
        }
    }

    [Theory]
    [MemberData(nameof(Covered))]
    public void It_is_declined_with_the_commit_of_another_version(string version)
    {
        string own = Header(version).Split("\"githash\":\"")[1][..40];
        foreach (string other in new[] { "4.33.1", "4.34.0", "4.34.1", "4.35.0", "4.36.0" })
        {
            if (other == version) continue;
            string hash = Header(other).Split("\"githash\":\"")[1][..40];
            Assert.Equal(CheckExport.ExitDeclined, Cli.Run("--check-export", Write(Header(version).Replace(own, hash, StringComparison.Ordinal) + "\n")).Exit);
        }
    }

    /// <summary>These headers are of files in the Lean Kernel Arena, and only its own command reads them.</summary>
    [Theory]
    [InlineData("4.29.1", "f72c35b3f637c8c6571d353742168ab66cc22c00")]
    [InlineData("4.29.1", "0000000000000000000000000000000000000000")]
    [InlineData("4.34.0-rc2", "6a10ac8c22beadecabdbb0919c2b50214762f91d")]
    [InlineData("4.34.1", "0000000000000000000000000000000000000000")]
    [InlineData("4.35.0", "generated")]
    public void A_header_that_only_the_Arena_has_is_declined_elsewhere(string version, string commit)
    {
        string covered = Header("4.34.1"), header = covered.Replace("\"version\":\"4.34.1\"", $"\"version\":\"{version}\"", StringComparison.Ordinal)
            .Replace(covered.Split("\"githash\":\"")[1][..40], commit, StringComparison.Ordinal);
        string export = Write(header + Gate[Gate.IndexOf('\n', StringComparison.Ordinal)..]);
        Assert.Equal(CheckExport.ExitDeclined, Cli.Run("--check-export", export).Exit);
        Assert.Equal(CheckExport.ExitDeclined, Cli.Run("--changed", export).Exit);
        Assert.Equal(CheckVerdict.Declined, ProofChecker.Check(export).Verdict);
        if (IsCoveringBuild) Assert.Equal(CheckExport.ExitAccepted, Cli.Run("--arena-export", export).Exit);
    }

    // ---- the version that the caller asked for

    /// <summary>
    /// With <c>--lean 4.33.1</c> a file cannot leave out the rule about compiled code by saying that it is of another version.
    /// </summary>
    [Theory]
    [MemberData(nameof(Covered))]
    public void A_file_of_another_version_than_the_one_asked_for_is_declined(string version)
    {
        if (!IsCoveringBuild) return;
        string own = Write(As(version, Native("own"))), native = Native("bool_by_axiom");
        Assert.Equal(CheckExport.ExitAccepted, Asked(version, "--check-export", own).Exit);
        foreach (string other in new[] { "4.33.1", "4.34.0", "4.34.1", "4.35.0", "4.36.0" })
        {
            if (other == version) continue;
            (int exit, string output) = Asked(version, "--check-export", Write(As(other, native)));
            Assert.Equal((other, CheckExport.ExitDeclined), (other, exit));
            Assert.Contains($"Expected Lean {version}, as asked for with --lean", output, StringComparison.Ordinal);
        }
        (int newer, string said) = Asked("4.36.0", "--check-export", own);
        Assert.Equal(CheckExport.ExitDeclined, newer);
        Assert.Contains("Expected Lean 4.36.0", said, StringComparison.Ordinal);
        Assert.Equal(CheckExport.ExitDeclined, Asked(version, "--arena-export", Write(As("4.36.0", native))).Exit);

        (int Exit, string Out) Asked(string lean, params string[] args) => OwnProcess.RunAskingFor(lean, _dir, null, args)!.Value;
    }

    /// <summary>What an earlier run accepted, it accepted as a file of the version that the file names.</summary>
    [Theory]
    [InlineData("4.36.0", "4.33.1", "bool_by_axiom")]
    [InlineData("4.35.0", "4.34.1", "bool_by_axiom")]
    [InlineData("4.33.1", "4.36.0", "own")]
    public void A_record_of_an_earlier_run_does_not_vouch_for_the_version_asked_for(string written, string asked, string content)
    {
        if (!IsCoveringBuild) return;
        string export = Write(As(written, Native(content)));
        Assert.Equal(CheckExport.ExitAccepted, Cli.Run("--changed", export).Exit);
        Assert.Contains("now or in the run that the record is from", Asked(written).Out, StringComparison.Ordinal);
        (int exit, string output) = Asked(asked);
        Assert.Equal(CheckExport.ExitDeclined, exit);
        Assert.Contains($"Expected Lean {asked}", output, StringComparison.Ordinal);
        // The same when the file is another one by now, but none of its declarations.
        File.WriteAllText(export, File.ReadAllText(export) + "{\"ie\":100000,\"sort\":0}\n");
        Assert.Equal(CheckExport.ExitDeclined, Asked(asked).Exit);

        (int Exit, string Out) Asked(string lean) => OwnProcess.RunAskingFor(lean, _dir, null, "--changed", export)!.Value;
    }

    /// <summary>Lean's own library says which Lean a project has. A module of another one has no place there, even if it imports nothing.</summary>
    [Theory]
    [MemberData(nameof(Covered))]
    public void A_module_of_another_version_than_the_project_is_refused(string version)
    {
        if (!IsCoveringBuild) return;
        using var fixture = new CompiledFixture();
        using var other = new CompiledFixture(version);
        Assert.Equal(CheckExport.ExitAccepted, fixture.Ask(CompiledFixture.Good).ExitCode);
        File.Copy(Path.Combine(other.Lean, "lib", "lean", "Init.olean"), Path.Combine(fixture.Lean, "lib", "lean", "Init.olean"), overwrite: true);
        Answer answer = fixture.Ask(CompiledFixture.Good);
        Assert.Equal(CheckExport.ExitRefused, answer.ExitCode);
        Assert.Contains($"it was compiled by Lean 4.36.0 ({LeanProfile.GitHash}), and the project has Lean {version}", string.Join('\n', answer.Findings.Select(static finding => finding.Text)), StringComparison.Ordinal);
    }

    [Theory]
    [MemberData(nameof(Covered))]
    public void A_project_of_another_version_than_the_one_asked_for_is_declined(string version)
    {
        if (!IsCoveringBuild) return;
        using var fixture = new CompiledFixture(version);
        (int right, string accepted) = OwnProcess.RunAskingFor(version, fixture.Project, fixture.Lean, CompiledFixture.Good)!.Value;
        Assert.True(right == CheckExport.ExitAccepted, accepted);
        (int wrong, string declined) = OwnProcess.RunAskingFor("4.36.0", fixture.Project, fixture.Lean, CompiledFixture.Good)!.Value;
        Assert.Equal(CheckExport.ExitDeclined, wrong);
        Assert.Contains($"This project uses Lean {version}, and --lean asks for 4.36.0", declined, StringComparison.Ordinal);
    }

    // ---- what may need compiled code

    /// <summary>
    /// Lean accepts all of these when it compiles them. The rules alone would reject the first two, which is a wrong answer
    /// for these versions, and the right one for 4.35.0.
    /// </summary>
    [Theory]
    [MemberData(nameof(NeedingCode))]
    public void An_export_that_may_need_compiled_code_is_declined_by_name(string version, string theorem, string name, string nameOfSecond)
    {
        string text = As(version, Native(theorem));
        SecondAnswer second = SecondKernel.Check(Bytes(text));
        Assert.Equal(SecondVerdict.CannotFinish, second.Verdict);
        Assert.Contains($"'{theorem}' uses '{nameOfSecond}'", second.Reason, StringComparison.Ordinal);
        Assert.Contains(version, second.Reason, StringComparison.Ordinal);
        if (!IsCoveringBuild) return;

        string export = Write(text), json = Path.Combine(_dir, "report.json"), expected = $"'{theorem}' uses '{name}'. The kernel of Lean {version} can run compiled code";
        foreach (string[] command in new string[][]
        {
            ["--check-export", export],
            ["--check-export", export, "--second", "all"],
            ["--check-export", export, "--target", theorem, "--allow-axioms", "propext", "--json", json],
            ["--compare", export, export],
            ["--why", "propext", export],
            ["--seal", "isSo", export],
            ["--changed", export],
        })
        {
            (int exit, string output, string error) = Cli.Run(command);
            Assert.True(exit == CheckExport.ExitDeclined, $"{command[0]} ended with {exit}");
            Assert.Contains(expected, output + error, StringComparison.Ordinal);
            Assert.DoesNotContain("VERDICT   accepted", output, StringComparison.Ordinal);
        }
        Assert.Equal("declined", Cli.Json(json).GetProperty("verdict").GetString());

        CheckResult result = ProofChecker.Check(export);
        Assert.Equal(CheckVerdict.Declined, result.Verdict);
        Assert.Contains(expected, result.Reason, StringComparison.Ordinal);
    }

    [Theory]
    [InlineData("bool_by_code", 1)]
    [InlineData("nat_by_code", 1)]
    [InlineData("bool_by_axiom", 0)]
    [InlineData("nat_by_axiom", 0)]
    public void From_4_35_on_the_names_mean_nothing_special(string theorem, int exit)
    {
        SecondAnswer second = SecondKernel.Check(Bytes(As("4.35.0", Native(theorem))));
        Assert.Equal(exit == 0 ? SecondVerdict.Accepted : SecondVerdict.Rejected, second.Verdict);
        if (IsCoveringBuild) Assert.Equal(exit, Cli.Run("--check-export", Write(As("4.35.0", Native(theorem)))).Exit);
    }

    /// <summary>Lean's own library has all four names, so without this nobody could check a file with it.</summary>
    [Theory]
    [MemberData(nameof(Covered))]
    public void What_Leans_library_declares_under_these_names_is_checked(string version)
    {
        string text = As(version, Native("own"));
        Assert.Equal(SecondVerdict.Accepted, SecondKernel.Check(Bytes(text)).Verdict);
        if (!IsCoveringBuild) return;
        (int exit, string output, _) = Cli.Run("--check-export", Write(text), "--second", "all");
        Assert.Equal(CheckExport.ExitAccepted, exit);
        Assert.Contains("SECOND    accepted too", output, StringComparison.Ordinal);
    }

    /// <summary>What stands on a base goes by the base. A question cannot lose the rule by a first line of its own.</summary>
    [Theory]
    [MemberData(nameof(Covered))]
    public void A_question_about_a_library_cannot_leave_the_rule_out(string version)
    {
        if (!IsCoveringBuild) return;
        ProofSession session = ProofSession.Open(Write(As(version, Native("own"))));
        Assert.Equal(CheckVerdict.Accepted, session.Base.Verdict);
        foreach (string first in new[] { version, "4.35.0", "4.36.0" })
        {
            CheckResult result = session.Check(Bytes(As(first, Native("bool_by_axiom"))));
            Assert.Equal(CheckVerdict.Declined, result.Verdict);
            Assert.Contains($"'bool_by_axiom' uses 'Lean.reduceBool'. The kernel of Lean {version} can run compiled code", result.Reason, StringComparison.Ordinal);
        }

        // The same with nothing declined before it: the question is answered, so the base is not what is wrong.
        ProofSession newer = ProofSession.Open(Write(As("4.35.0", Native("own"))));
        Assert.Equal(CheckVerdict.Accepted, newer.Check(Bytes(As("4.36.0", Native("bool_by_axiom")))).Verdict);
    }

    // ---- each form of the four names

    private const string IsTheOwn = "own", IsDeclined = "declined";

    /// <summary>
    /// <c>axiom Lean.ofReduceBool (a b : Bool) (h : Lean.reduceBool a = b) : a = b</c> with one thing changed, and other
    /// declarations of the names. Only what Lean's library has is let through, or a constant could take the place of <c>a</c>.
    /// </summary>
    public static TheoryData<string, string> Forms => new()
    {
        { "the axiom", IsTheOwn },
        { "the axiom with annotations", IsTheOwn },
        { "the axiom for Nat", IsTheOwn },
        { "the opaque constants", IsTheOwn },
        { "names that only look alike", IsTheOwn },
        { "a constant in place of the variable", IsDeclined },
        { "an annotated constant in place of the variable", IsDeclined },
        { "the other variable", IsDeclined },
        { "the hypothesis turned around", IsDeclined },
        { "the conclusion turned around", IsDeclined },
        { "another conclusion", IsDeclined },
        { "one variable of another type", IsDeclined },
        { "no hypothesis", IsDeclined },
        { "one hypothesis more", IsDeclined },
        { "another equality", IsDeclined },
        { "equality in another universe", IsDeclined },
        { "a universe parameter", IsDeclined },
        { "the function for Nat in the axiom for Bool", IsDeclined },
        { "the axiom under the name of the other", IsDeclined },
        { "a definition as Lean.reduceBool", IsDeclined },
        { "an axiom as Lean.reduceNat", IsDeclined },
        { "a theorem as Lean.ofReduceBool", IsDeclined },
        { "an opaque constant as Lean.ofReduceNat", IsDeclined },
        { "the name in the type of an axiom", IsDeclined },
        { "the name in the value of an opaque constant", IsDeclined },
        { "the name in the value of Lean.reduceBool", IsDeclined },
        { "the name in the value of a definition", IsDeclined },
        { "the name below binders", IsDeclined },
        { "the name in the value of a let", IsDeclined },
        { "the name in the type of a let", IsDeclined },
        { "the name in the body of a let", IsDeclined },
        { "the name in a projection", IsDeclined },
        { "the name below an annotation", IsDeclined },
        { "the axiom used by name", IsDeclined },
    };

    [Theory]
    [MemberData(nameof(Forms))]
    public void Only_what_Leans_library_has_under_these_names_is_let_through(string form, string expected)
    {
        var b = new ExportBuilder();
        Declare(b, form);
        foreach (string version in new[] { "4.33.1", "4.34.0", "4.34.0-rc2", "4.34.1", "4.29.1", "4.99.0" })
        {
            Assert.Equal((version, expected != IsTheOwn), (version, IsDeclinedByFirst(b.Text, version)));
            Assert.Equal((version, expected != IsTheOwn), (version, IsDeclinedBySecond(b.Text, version)));
        }
        foreach (string version in new[] { "4.35.0", "4.36.0", "4.37.0", "4.37.1", "4.38.0-rc1" })
        {
            Assert.Equal((version, false), (version, IsDeclinedByFirst(b.Text, version)));
            Assert.Equal((version, false), (version, IsDeclinedBySecond(b.Text, version)));
        }
    }

    [Theory]
    [InlineData("Lean", "reduceBool")]
    [InlineData("Lean", "reduceNat")]
    [InlineData("Lean", "ofReduceBool")]
    [InlineData("Lean", "ofReduceNat")]
    public void A_type_with_a_constructor_of_such_a_name_is_declined(string type, string constructor)
    {
        // Lean's kernel asks for the name alone, and a constructor is a constant too. The file need not mention it again.
        ExportBuilder b = new ExportBuilder().Enumeration(type, [constructor, "other"]);
        Assert.True(IsDeclinedByFirst(b.Text, "4.34.1"));
        Assert.True(IsDeclinedBySecond(b.Text, "4.34.1"));
        Assert.False(IsDeclinedByFirst(b.Text, "4.35.0"));
        Assert.False(IsDeclinedBySecond(b.Text, "4.35.0"));
    }

    private static bool IsDeclinedByFirst(string text, string version)
    {
        ExportFile file = new ExportReader(new ExportReaderOptions { RequireMatchingToolchain = false }).Read(Bytes(text));
        try
        {
            NativeEvaluation.Decline(file, version);
            return false;
        }
        catch (ExportFormatException ex) when (ex.Code == ExportErrorCode.NeedsCompiledCode)
        {
            Assert.Contains("'Lean.", ex.Message, StringComparison.Ordinal);
            Assert.Contains($"Lean {version} can run compiled code", ex.Message, StringComparison.Ordinal);
            return true;
        }
    }

    private static bool IsDeclinedBySecond(string text, string version)
    {
        string first = ProfileFixtures.Header, header = first.Replace($"\"version\":\"{LeanProfile.Version}\"", $"\"version\":\"{version}\"", StringComparison.Ordinal);
        SecondAnswer answer = SecondKernel.Check(Bytes(header + text[first.Length..]));
        bool declined = answer.Verdict == SecondVerdict.CannotFinish && answer.Reason.Contains("may run compiled code", StringComparison.Ordinal);
        if (declined) Assert.Contains("'Lean.", answer.Reason, StringComparison.Ordinal);
        return declined;
    }

    private static void Declare(ExportBuilder b, string form)
    {
        const string ReduceBool = "Lean.reduceBool", ReduceNat = "Lean.reduceNat", OfBool = "Lean.ofReduceBool", OfNat = "Lean.ofReduceNat";
        int type = b.Sort(b.One), prop = b.Sort(0), boolean = b.Const("Bool"), nat = b.Const("Nat");
        b.Axiom("Bool", type).Axiom("Nat", type).Axiom("c", boolean);

        int App(string function, int argument) => b.App(b.Const(function), argument);
        int Same(int left, int right, int? of = null) => b.Equal(of ?? boolean, left, right);
        // (a b : one) (h : hypothesis) : conclusion
        int Statement(int hypothesis, int conclusion, int? one = null, int? two = null) => b.Pi(one ?? boolean, b.Pi(two ?? one ?? boolean, b.Pi(hypothesis, conclusion)));
        int Own() => Statement(Same(App(ReduceBool, b.Var(1)), b.Var(0)), Same(b.Var(2), b.Var(1)));

        switch (form)
        {
            case "the axiom": b.Axiom(OfBool, Own()); break;
            case "the axiom with annotations":
                b.Axiom(OfBool, b.Annotated(b.Pi(boolean, b.Annotated(b.Annotated(b.Pi(b.Annotated(boolean),
                    b.Pi(Same(b.Annotated(App(ReduceBool, b.Annotated(b.Var(1)))), b.Var(0)), b.Annotated(Same(b.Var(2), b.Var(1))))))))));
                break;
            case "an annotated constant in place of the variable": b.Axiom(OfBool, b.Annotated(Statement(Same(App(ReduceBool, b.Annotated(b.Const("c"))), b.Var(0)), Same(b.Var(2), b.Var(1))))); break;
            case "the axiom for Nat": b.Axiom(OfNat, Statement(Same(App(ReduceNat, b.Var(1)), b.Var(0), nat), Same(b.Var(2), b.Var(1), nat), nat)); break;
            case "the opaque constants":
                b.Opaque(ReduceBool, b.Pi(boolean, boolean), b.Lam(boolean, b.Var(0))).Opaque(ReduceNat, b.Pi(nat, nat), b.Lam(nat, b.Var(0)));
                break;
            case "names that only look alike":
                foreach (string name in new[] { "reduceBool", "Lean.reduceBool.x", "Lean.reduceBools", "My.Lean.reduceBool", "Lean", "Lean.x.ofReduceNat" })
                    b.Definition(name, b.Pi(boolean, boolean), b.Lam(boolean, b.Var(0))).Axiom(name + ".used", Same(App(name, b.Const("c")), b.Const("c")));
                break;
            case "a constant in place of the variable": b.Axiom(OfBool, Statement(Same(App(ReduceBool, b.Const("c")), b.Var(0)), Same(b.Var(2), b.Var(1)))); break;
            case "the other variable": b.Axiom(OfBool, Statement(Same(App(ReduceBool, b.Var(0)), b.Var(0)), Same(b.Var(2), b.Var(1)))); break;
            case "the hypothesis turned around": b.Axiom(OfBool, Statement(Same(b.Var(0), App(ReduceBool, b.Var(1))), Same(b.Var(2), b.Var(1)))); break;
            case "the conclusion turned around": b.Axiom(OfBool, Statement(Same(App(ReduceBool, b.Var(1)), b.Var(0)), Same(b.Var(1), b.Var(2)))); break;
            case "another conclusion": b.Axiom(OfBool, Statement(Same(App(ReduceBool, b.Var(1)), b.Var(0)), Same(b.Var(2), b.Const("c")))); break;
            case "one variable of another type": b.Axiom(OfBool, Statement(Same(App(ReduceBool, b.Var(1)), b.Var(0)), Same(b.Var(2), b.Var(1)), boolean, nat)); break;
            case "no hypothesis": b.Axiom(OfBool, b.Pi(boolean, b.Pi(boolean, Same(App(ReduceBool, b.Var(1)), b.Var(0))))); break;
            case "one hypothesis more": b.Axiom(OfBool, b.Pi(boolean, Own())); break;
            case "another equality":
                int Other(int left, int right) => b.App(b.Const("HEq", b.One), boolean, left, right);
                b.Axiom(OfBool, Statement(Other(App(ReduceBool, b.Var(1)), b.Var(0)), Other(b.Var(2), b.Var(1))));
                break;
            case "equality in another universe":
                int Higher(int left, int right) => b.App(b.Const("Eq", b.Succ(b.One)), boolean, left, right);
                b.Axiom(OfBool, Statement(Higher(App(ReduceBool, b.Var(1)), b.Var(0)), Higher(b.Var(2), b.Var(1))));
                break;
            case "a universe parameter": b.Axiom(OfBool, Own(), "u"); break;
            case "the function for Nat in the axiom for Bool": b.Axiom(OfBool, Statement(Same(App(ReduceNat, b.Var(1)), b.Var(0)), Same(b.Var(2), b.Var(1)))); break;
            case "the axiom under the name of the other": b.Axiom(OfNat, Own()); break;
            case "a definition as Lean.reduceBool": b.Definition(ReduceBool, b.Pi(boolean, boolean), b.Lam(boolean, b.Var(0))); break;
            case "an axiom as Lean.reduceNat": b.Axiom(ReduceNat, b.Pi(nat, nat)); break;
            case "a theorem as Lean.ofReduceBool": b.Theorem(OfBool, prop, prop); break;
            case "an opaque constant as Lean.ofReduceNat": b.Opaque(OfNat, boolean, b.Const("c")); break;
            case "the name in the type of an axiom": b.Axiom("x", Same(App(ReduceBool, b.Const("c")), b.Const("c"))); break;
            case "the name in the value of an opaque constant": b.Opaque("x", boolean, App(ReduceBool, b.Const("c"))); break;
            case "the name in the value of Lean.reduceBool": b.Opaque(ReduceBool, b.Pi(boolean, boolean), b.Lam(boolean, App(ReduceBool, b.Var(0)))); break;
            case "the name in the value of a definition": b.Definition("x", boolean, App(ReduceBool, b.Const("c"))); break;
            case "the name below binders": b.Axiom("x", b.Pi(type, b.Pi(boolean, b.Pi(b.Pi(b.Const(ReduceNat), prop), prop)))); break;
            case "the name in the value of a let": b.Opaque("x", boolean, b.Let(boolean, App(ReduceBool, b.Const("c")), b.Var(0))); break;
            case "the name in the type of a let": b.Opaque("x", boolean, b.Let(App(ReduceBool, b.Const("c")), b.Const("c"), b.Var(0))); break;
            case "the name in the body of a let": b.Opaque("x", boolean, b.Let(boolean, b.Const("c"), App(ReduceBool, b.Var(0)))); break;
            case "the name in a projection": b.Opaque("x", boolean, b.Proj("Bool", 0, App(ReduceBool, b.Const("c")))); break;
            case "the name below an annotation": b.Opaque("x", boolean, b.Annotated(App(ReduceBool, b.Annotated(b.Const("c"))))); break;
            case "the axiom used by name": b.Axiom("x", b.Pi(b.Const(OfNat), prop)); break;
            default: throw new ArgumentException(form, nameof(form));
        }
    }

    // ---- compiled modules

    [Theory]
    [MemberData(nameof(Covered))]
    public void Its_compiled_modules_are_checked_and_one_that_needs_code_is_declined(string version)
    {
        using var fixture = new CompiledFixture(version);
        Answer good = fixture.Ask(CompiledFixture.Good), native = fixture.Ask(["Cases.Native"]);
        if (!IsCoveringBuild)
        {
            Assert.Equal(CheckExport.ExitDeclined, good.ExitCode);
            Assert.Contains(version, good.Summary, StringComparison.Ordinal);
            return;
        }
        Assert.Equal((CheckExport.ExitAccepted, version, true), (good.ExitCode, good.LeanVersion, good.CheckedTwice));
        Assert.Equal(CheckExport.ExitDeclined, native.ExitCode);
        Assert.Contains("'it_is_so' uses 'Lean.reduceBool'", string.Join('\n', [native.Summary, .. native.Findings.Select(static finding => finding.Text)]), StringComparison.Ordinal);
    }
}
