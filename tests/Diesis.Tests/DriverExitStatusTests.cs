// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.IO;
using System.IO.Compression;
using Diesis.Cli;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// The driver's exit status is its answer, so every status is checked here by running the real
/// entry point on a real file: 0, 1 and 2 are verdicts and nothing else may produce them.
/// </summary>
/// <remarks>
/// The entry point writes to the process console, which is redirected for each run. The test
/// assembly runs serially (see AssemblyInfo.cs), so no other test writes there meanwhile.
/// </remarks>
public abstract class DriverExitStatusTestsBase(ValueKernelClassGuard guard) : DualKernelTestBase(guard)
{
    private static string Header => ProfileFixtures.Header;

    // A : Type, a : A. Two axioms, so the whole file is checked and accepted.
    private static readonly string[] Valid =
    [
        Header,
        """{"in":1,"str":{"pre":0,"str":"A"}}""",
        """{"in":2,"str":{"pre":0,"str":"a"}}""",
        """{"in":3,"str":{"pre":0,"str":"bad"}}""",
        """{"il":1,"succ":0}""",
        """{"ie":0,"sort":1}""",
        """{"ie":1,"const":{"name":1,"us":[]}}""",
        """{"axiom":{"isUnsafe":false,"levelParams":[],"name":1,"type":0}}""",
        """{"axiom":{"isUnsafe":false,"levelParams":[],"name":2,"type":1}}""",
    ];

    // bad : A := A, and A is a type, not an inhabitant of A.
    private static readonly string[] Invalid =
    [
        .. Valid,
        """{"def":{"all":[3],"hints":"abbrev","levelParams":[],"name":3,"safety":"safe","type":1,"value":1}}""",
    ];

    private readonly string _dir = Directory.CreateTempSubdirectory("diesis-exit-").FullName;

    protected override void DisposeCore()
    {
        CheckExport.BeforeDeclarationForTesting = null;
        CheckExport.TermTableSlotsForTesting = null;
        Directory.Delete(_dir, recursive: true);
    }

    private string WriteExport(string name, params string[] lines)
    {
        string path = Path.Combine(_dir, name);
        File.WriteAllText(path, string.Join('\n', lines) + "\n");
        return path;
    }

    private (int Exit, string Out, string Err) Run(params string[] args)
        => Cli.RunWithKernel(UseValueChecker, args);

    private static string LastLine(string text)
    {
        string[] lines = text.TrimEnd('\n').Split('\n');
        return lines[^1];
    }

    private static void AssertNoVerdict(string output)
    {
        Assert.DoesNotContain("VERDICT", output, StringComparison.Ordinal);
    }

    [Theory]
    [InlineData("\"hasEta\":true,", "")]
    [InlineData("\"hasProjections\":true", "\"hasProjections\":false")]
    [InlineData("\"isImpredicative\":false", "\"isImpredicative\":true")]
    [InlineData("\"isK\":false", "\"isK\":true")]
    [InlineData("\"hasLargeElim\":true", "\"hasLargeElim\":false")]
    public void Renovated_inductives_must_declare_compatible_features(string field, string replacement)
    {
        if (!LeanProfile.Renovated) return;
        string valid = ProfileFixtures.Read438("gate-a");
        int start = valid.IndexOf(field, StringComparison.Ordinal);
        Assert.True(start >= 0);
        string broken = valid.Remove(start, field.Length).Insert(start, replacement);
        Assert.Equal(CheckExport.ExitRejected, Run("--check-export", WriteExport("bad-flags.ndjson", broken)).Exit);
    }

    [Fact]
    public void Arena_headers_do_not_authorize_gate_operations()
    {
        string historical = Header.Replace(LeanProfile.GitHash, "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9", StringComparison.Ordinal)
            .Replace(LeanProfile.Version, "4.36.0", StringComparison.Ordinal)
            .Replace("\"lean4export\",\"version\":\"3.2.0\"", "\"hand-crafted\",\"version\":\"3.1.0\"", StringComparison.Ordinal);
        string path = WriteExport("historical.ndjson", historical);
        string manifest = Path.Combine(_dir, "never.json");
        Assert.Equal(CheckExport.ExitUsage, Run("--arena-export", path, "--write-manifest", manifest).Exit);
        Assert.False(File.Exists(manifest));
        if (LeanProfile.Renovated)
        {
            Assert.Equal(CheckExport.ExitDeclined, Run("--check-export", path).Exit);
            Assert.Equal(CheckExport.ExitAccepted, Run("--arena-export", path).Exit);
            string unknown = WriteExport("unknown.ndjson", historical.Replace("611c117b", "bad", StringComparison.Ordinal));
            Assert.Equal(CheckExport.ExitDeclined, Run("--arena-export", unknown).Exit);
        }
    }

    // ---- verdicts -------------------------------------------------------

    [Fact]
    public void A_valid_file_is_accepted_with_status_0()
    {
        (int exit, string output, _) = Run("--check-export", WriteExport("valid.ndjson", Valid));

        Assert.Equal(0, exit);
        Assert.StartsWith("VERDICT   accepted", LastLine(output), StringComparison.Ordinal);
    }

    [Fact]
    public void An_ill_typed_declaration_is_rejected_with_status_1()
    {
        (int exit, string output, _) = Run("--check-export", WriteExport("invalid.ndjson", Invalid));

        Assert.Equal(1, exit);
        Assert.StartsWith("VERDICT   rejected", LastLine(output), StringComparison.Ordinal);
    }

    [Fact]
    public void The_cross_check_reports_what_it_re_checked_and_leaves_the_verdict_alone()
    {
        string path = WriteExport("valid.ndjson", Valid);
        (int plainExit, string plain, _) = Run("--check-export", path);
        (int exit, string output, _) = RunWith("DIESIS_CROSSCHECK", "1", "--check-export", path);

        Assert.Equal(plainExit, exit);
        Assert.Equal(LastLine(plain), LastLine(output));
        Assert.Contains("Cross-check: re-checking 2 constants with the reference checker", output, StringComparison.Ordinal);
        Assert.Contains("Cross-check agreed        2", output, StringComparison.Ordinal);
        Assert.Contains("Cross-check differed      0", output, StringComparison.Ordinal);
        Assert.DoesNotContain("Cross-check", plain, StringComparison.Ordinal);
    }

    // ---- usage ----------------------------------------------------------

    [Theory]
    [InlineData]
    [InlineData("--check-export")]
    [InlineData("--no-such-command", "file.ndjson")]
    [InlineData("--show", "file.ndjson")]
    [InlineData("--show", "file.ndjson", "Nat", "--lean=4.36.0")]
    public void A_usage_error_exits_64_which_no_verdict_uses(params string[] args)
    {
        (int exit, string output, string error) = Run(args);

        Assert.Equal(64, exit);
        Assert.Equal(CheckExport.ExitUsage, exit);
        Assert.Contains("usage: diesis --check-export", error, StringComparison.Ordinal);
        AssertNoVerdict(output);
    }

    // ---- ceilings the caller sets ---------------------------------------

    private (int Exit, string Out, string Err) RunWith(string variable, string value, params string[] args)
    {
        string? previous = Environment.GetEnvironmentVariable(variable);
        Environment.SetEnvironmentVariable(variable, value);
        try { return Run(args); }
        finally { Environment.SetEnvironmentVariable(variable, previous); }
    }

    [Theory]
    [InlineData("DIESIS_FUEL", "abc")]
    [InlineData("DIESIS_FUEL", "0")]
    [InlineData("DIESIS_FUEL", "-5")]
    [InlineData("DIESIS_WORK", "1e9")]
    [InlineData("DIESIS_CACHE", "99999999999")]
    [InlineData("DIESIS_LIMIT", "abc")]
    [InlineData("DIESIS_LIMIT", "0")]
    [InlineData("DIESIS_LIMIT", "99999999999")]
    [InlineData("DIESIS_SLOW", "abc")]
    [InlineData("DIESIS_SLOW", "-1")]
    [InlineData("DIESIS_TARGET_FUEL", "lots")]
    [InlineData("DIESIS_TARGET_WORK", "0")]
    [InlineData("DIESIS_EARLY_ARGUMENT_STEPS", "few")]
    [InlineData("DIESIS_EARLY_ARGUMENT_STEPS", "-1")]
    [InlineData("DIESIS_RUN_TERMS", "many")]
    [InlineData("DIESIS_RUN_TERMS", "-1")]
    [InlineData("DIESIS_RUN_TERMS", "99999999999")]
    public void A_numeric_switch_that_is_not_a_number_in_range_is_a_usage_error_not_ignored(string variable, string value)
    {
        (int exit, string output, string error) =
            RunWith(variable, value, "--check-export", WriteExport("valid.ndjson", Valid));

        Assert.Equal(CheckExport.ExitUsage, exit);
        Assert.Contains($"usage: {variable} must be a whole number", error, StringComparison.Ordinal);
        AssertNoVerdict(output);
    }

    [Theory]
    [InlineData("DIESIS_FUEL")]
    [InlineData("DIESIS_WORK")]
    public void A_declaration_that_reaches_a_ceiling_the_caller_set_is_declined(string variable)
    {
        string[] withDefinition =
        [
            .. Valid,
            """{"in":4,"str":{"pre":0,"str":"f"}}""",
            """{"in":5,"str":{"pre":0,"str":"x"}}""",
            """{"ie":2,"forallE":{"binderInfo":"default","body":1,"name":5,"type":1}}""",
            """{"ie":3,"bvar":0}""",
            """{"ie":4,"lam":{"binderInfo":"default","body":3,"name":5,"type":1}}""",
            """{"def":{"all":[4],"hints":"abbrev","levelParams":[],"name":4,"safety":"safe","type":2,"value":4}}""",
        ];
        string path = WriteExport("def.ndjson", withDefinition);

        (int unlimited, _, _) = Run("--check-export", path);
        Assert.Equal(CheckExport.ExitAccepted, unlimited);

        (int exit, string output, _) = RunWith(variable, "1", "--check-export", path);
        Assert.Equal(CheckExport.ExitDeclined, exit);
        Assert.StartsWith("VERDICT   declined", LastLine(output), StringComparison.Ordinal);
    }

    // ---- the order of the rules -----------------------------------------

    // A : Type, a : A, f x := x, g := a, P : A → Type, q : P (f g), and h : P (f a) := q.
    // Checking h compares f g with f a: two applications of one definition.
    private static readonly string[] SameDefinitionTwice =
    [
        Header,
        """{"in":1,"str":{"pre":0,"str":"A"}}""",
        """{"in":2,"str":{"pre":0,"str":"a"}}""",
        """{"in":3,"str":{"pre":0,"str":"f"}}""",
        """{"in":4,"str":{"pre":0,"str":"g"}}""",
        """{"in":5,"str":{"pre":0,"str":"P"}}""",
        """{"in":6,"str":{"pre":0,"str":"q"}}""",
        """{"in":7,"str":{"pre":0,"str":"h"}}""",
        """{"in":8,"str":{"pre":0,"str":"x"}}""",
        """{"il":1,"succ":0}""",
        """{"ie":0,"sort":1}""",
        """{"ie":1,"const":{"name":1,"us":[]}}""",
        """{"ie":2,"const":{"name":2,"us":[]}}""",
        """{"ie":3,"forallE":{"binderInfo":"default","body":1,"name":8,"type":1}}""",
        """{"ie":4,"bvar":0}""",
        """{"ie":5,"lam":{"binderInfo":"default","body":4,"name":8,"type":1}}""",
        """{"ie":6,"const":{"name":3,"us":[]}}""",
        """{"ie":7,"const":{"name":4,"us":[]}}""",
        """{"ie":8,"forallE":{"binderInfo":"default","body":0,"name":8,"type":1}}""",
        """{"ie":9,"const":{"name":5,"us":[]}}""",
        """{"ie":10,"app":{"fn":6,"arg":2}}""",
        """{"ie":11,"app":{"fn":6,"arg":7}}""",
        """{"ie":12,"app":{"fn":9,"arg":10}}""",
        """{"ie":13,"app":{"fn":9,"arg":11}}""",
        """{"ie":14,"const":{"name":6,"us":[]}}""",
        """{"axiom":{"isUnsafe":false,"levelParams":[],"name":1,"type":0}}""",
        """{"axiom":{"isUnsafe":false,"levelParams":[],"name":2,"type":1}}""",
        """{"def":{"all":[3],"hints":"abbrev","levelParams":[],"name":3,"safety":"safe","type":3,"value":5}}""",
        """{"def":{"all":[4],"hints":"abbrev","levelParams":[],"name":4,"safety":"safe","type":1,"value":2}}""",
        """{"axiom":{"isUnsafe":false,"levelParams":[],"name":5,"type":8}}""",
        """{"axiom":{"isUnsafe":false,"levelParams":[],"name":6,"type":13}}""",
        """{"def":{"all":[7],"hints":"abbrev","levelParams":[],"name":7,"safety":"safe","type":12,"value":14}}""",
    ];

    [Theory]
    [InlineData]
    [InlineData("--jobs", "2")]
    public void Arguments_are_compared_ahead_of_the_other_rules_unless_the_caller_turns_that_off(params string[] jobs)
    {
        string path = WriteExport("same-definition.ndjson", SameDefinitionTwice);

        (int exit, string output, _) = Run(["--check-export", path, .. jobs]);
        Assert.Equal(CheckExport.ExitAccepted, exit);
        Assert.Contains("compared first 1, found equal 1, given up 0", output, StringComparison.Ordinal);

        (int exitOff, string outputOff, _) =
            RunWith("DIESIS_EARLY_ARGUMENT_STEPS", "0", ["--check-export", path, .. jobs]);
        Assert.Equal(CheckExport.ExitAccepted, exitOff);
        Assert.Contains(
            "arguments are not compared ahead of Lean's order of rules", outputOff, StringComparison.Ordinal);
        Assert.Contains("compared first 0, found equal 0, given up 0", outputOff, StringComparison.Ordinal);

        // The same verdict on the same file by either order.
        Assert.Equal(LastLine(output), LastLine(outputOff));
        Assert.StartsWith("VERDICT   accepted", LastLine(outputOff), StringComparison.Ordinal);
    }

    [Fact]
    public void Consecutive_declarations_are_checked_as_a_run_unless_the_caller_turns_that_off()
    {
        string path = WriteExport("run-of-declarations.ndjson", SameDefinitionTwice);

        (int exit, string output, _) = Run(["--check-export", path]);
        Assert.Equal(CheckExport.ExitAccepted, exit);
        Assert.Contains("RUNS: 1 runs of declarations, 6 declarations checked", output, StringComparison.Ordinal);

        (int exitOff, string outputOff, _) = RunWith("DIESIS_RUN_TERMS", "0", ["--check-export", path]);
        Assert.Equal(CheckExport.ExitAccepted, exitOff);
        Assert.Contains("every declaration starts with empty memos", outputOff, StringComparison.Ordinal);
        Assert.Contains("RUNS: 0 runs of declarations, 0 declarations checked", outputOff, StringComparison.Ordinal);

        // The same verdict on the same file either way.
        Assert.Equal(LastLine(output), LastLine(outputOff));
        Assert.StartsWith("VERDICT   accepted", LastLine(outputOff), StringComparison.Ordinal);
    }

    // ---- internal faults ------------------------------------------------

    [Theory]
    [InlineData(typeof(InvalidOperationException))]
    [InlineData(typeof(IndexOutOfRangeException))]
    [InlineData(typeof(NullReferenceException))]
    [InlineData(typeof(ArgumentException))]
    public void A_fault_inside_the_checker_is_not_a_rejection(Type exceptionType)
    {
        CheckExport.BeforeDeclarationForTesting = name =>
        {
            if (name == "a")
                throw (Exception)Activator.CreateInstance(exceptionType, "invariant broken for the test")!;
        };

        (int exit, string output, string error) = Run("--check-export", WriteExport("valid.ndjson", Valid));

        Assert.Equal(70, exit);
        Assert.Equal(CheckExport.ExitInternalError, exit);
        AssertNoVerdict(output);

        // The declaration is named, and the exception is printed with its type and stack.
        Assert.Contains("INTERNAL ERROR", output, StringComparison.Ordinal);
        Assert.Contains("while checking a (declaration 2 of 2)", output, StringComparison.Ordinal);
        Assert.Contains(exceptionType.FullName!, error, StringComparison.Ordinal);
        Assert.Contains("invariant broken for the test", error, StringComparison.Ordinal);
        Assert.Contains("CheckExport.RunCore", error, StringComparison.Ordinal);
    }

    [Fact]
    public void Running_out_of_memory_is_a_resource_stop_and_not_a_verdict()
    {
        CheckExport.BeforeDeclarationForTesting = name =>
        {
            // The runtime raises OutOfMemoryException itself for an array longer than any
            // .NET array can be, which makes a real allocation failure without using memory.
            if (name == "a") GC.KeepAlive(new byte[Array.MaxLength + 1L]);
        };

        (int exit, string output, string error) = Run("--check-export", WriteExport("valid.ndjson", Valid));

        Assert.Equal(75, exit);
        Assert.Equal(ResourceGuard.ResourceLimitExitCode, exit);
        AssertNoVerdict(output);
        Assert.Contains("reason=out-of-memory", error, StringComparison.Ordinal);
        Assert.Contains("INCOMPLETE", error, StringComparison.Ordinal);
    }

    [Fact]
    public void A_fault_ends_the_run_at_the_faulting_declaration()
    {
        int seen = 0;
        CheckExport.BeforeDeclarationForTesting = name =>
        {
            seen++;
            if (name == "A") throw new InvalidOperationException("first declaration");
        };

        (int exit, _, _) = Run("--check-export", WriteExport("valid.ndjson", Valid));

        Assert.Equal(CheckExport.ExitInternalError, exit);
        Assert.Equal(1, seen);
    }

    // ---- input that cannot be read or is not an export ------------------

    [Fact]
    public void A_missing_input_file_exits_66_without_a_verdict()
    {
        (int exit, string output, string error) =
            Run("--check-export", Path.Combine(_dir, "does-not-exist.ndjson"));

        Assert.Equal(66, exit);
        Assert.Equal(CheckExport.ExitNoInput, exit);
        Assert.Contains("cannot read", error, StringComparison.Ordinal);
        AssertNoVerdict(output);
    }

    [Fact]
    public void A_directory_given_as_input_exits_66_without_a_verdict()
    {
        (int exit, string output, _) = Run("--check-export", _dir);

        Assert.Equal(CheckExport.ExitNoInput, exit);
        AssertNoVerdict(output);
    }

    [Fact]
    public void Malformed_json_is_a_rejection()
    {
        (int exit, string output, _) =
            Run("--check-export", WriteExport("bad.ndjson", Header, "{not json"));

        Assert.Equal(1, exit);
        Assert.StartsWith("REJECTED  the export is not well formed", LastLine(output), StringComparison.Ordinal);
    }

    [Fact]
    public void A_file_cut_inside_a_record_is_a_rejection()
    {
        string whole = string.Join('\n', Valid);
        string path = Path.Combine(_dir, "cut.ndjson");
        File.WriteAllText(path, whole[..(whole.Length - 20)]);

        (int exit, string output, _) = Run("--check-export", path);

        Assert.Equal(1, exit);
        Assert.StartsWith("REJECTED  the export is not well formed", LastLine(output), StringComparison.Ordinal);
    }

    /// <summary>
    /// A file with more distinct terms than the term table can hold cannot be checked by this
    /// process, and no amount of memory changes that: the table's bound is the largest array the
    /// runtime allows. So it is declined, as a declaration that fills the table while it is being
    /// checked is, and not reported as running out of memory (75), which promises that the same
    /// run can finish with more. A small table stands in for the real one.
    /// </summary>
    [Theory]
    [InlineData("--check-export")]
    [InlineData("--show")]
    public void An_export_with_more_terms_than_the_table_holds_is_declined(string command)
    {
        var lines = new System.Collections.Generic.List<string>(Valid);
        for (int i = 2; i < 5_000; i++) lines.Add($$"""{"ie":{{i}},"bvar":{{i}}}""");
        string path = WriteExport("many-terms.ndjson", [.. lines]);
        CheckExport.TermTableSlotsForTesting = 1 << 12;

        (int exit, string output, _) = command == "--show" ? Run(command, path, "A") : Run(command, path);

        Assert.Equal(CheckExport.ExitDeclined, exit);
        Assert.StartsWith("DECLINED  the export has more distinct terms than this checker can hold", LastLine(output), StringComparison.Ordinal);
    }

    /// <summary>
    /// The 4.36.0 build has the rules of 4.35.0 and says which kernel it is. A wrong commit, or
    /// another build, is no match.
    /// </summary>
    [Fact]
    public void Lean_4_35_exports_are_checked_by_the_4_36_build_alone()
    {
        string header = File.ReadAllText(Path.Combine(ProfileFixtures.DirectoryPath, "4.35.0.json")).TrimEnd();
        string good = WriteExport("good.ndjson", [header, .. Valid[1..]]);
        string bad = WriteExport("bad.ndjson", [header, .. Invalid[1..]]);
        string commit = WriteExport("commit.ndjson", [header.Replace("eb6cafb7", "eb6cafb8", StringComparison.Ordinal), .. Valid[1..]]);
        bool covered = LeanProfile.Version == "4.36.0";

        (int exit, string output, _) = Run("--check-export", good);
        Assert.Equal(covered ? CheckExport.ExitAccepted : CheckExport.ExitDeclined, exit);
        Assert.Contains(covered ? "lean 4.35.0, kernel 4.36.0" : "Expected Lean", output, StringComparison.Ordinal);
        Assert.Equal(covered ? CheckExport.ExitRejected : CheckExport.ExitDeclined, Run("--check-export", bad).Exit);
        Assert.Equal(CheckExport.ExitDeclined, Run("--check-export", commit).Exit);
    }

    [Theory]
    [InlineData("4.36.0")]
    [InlineData("4.37.0")]
    [InlineData("4.37.1")]
    [InlineData("4.38.0-rc1")]
    public void Only_the_built_toolchain_is_selected(string version)
    {
        string path = Path.Combine(ProfileFixtures.DirectoryPath, version + ".json");
        (int exit, string output, _) = Run("--check-export", path);
        Assert.Contains($"lean {LeanProfile.Version}", Diesis.Cli.KernelIdentity.Value, StringComparison.Ordinal);
        if (version == LeanProfile.Version)
        {
            Assert.Equal(CheckExport.ExitAccepted, exit);
            Assert.Contains($"kernel {version}", output, StringComparison.Ordinal);
        }
        else
        {
            Assert.Equal(CheckExport.ExitDeclined, exit);
            Assert.Contains("Expected Lean", output, StringComparison.Ordinal);
        }
    }

    [Theory]
    [InlineData("1")]
    [InlineData("2")]
    [InlineData("4")]
    public void Unsupported_or_ambiguous_metadata_cannot_authorize_a_manifest(string jobs)
    {
        string[] invalid =
        [
            Header.Replace(LeanProfile.Version, "4.37.2", StringComparison.Ordinal),
            Header.Replace(LeanProfile.Version, LeanProfile.Version + "-rc1", StringComparison.Ordinal),
            Header.Replace(LeanProfile.GitHash, "wrong", StringComparison.Ordinal),
            Header.Replace("lean4export", "other", StringComparison.Ordinal),
            Header.Replace("\"lean4export\",\"version\":\"" + LeanProfile.ExportVersion + "\"", "\"lean4export\",\"version\":\"3.1.1\"", StringComparison.Ordinal),
            Header.Replace("\"lean\":", "\"missing\":", StringComparison.Ordinal),
            Header.Replace("\"lean\":", "\"lean\":{},\"lean\":", StringComparison.Ordinal),
            Header.Replace("\"githash\":", "\"githash\":\"bad\",\"githash\":", StringComparison.Ordinal),
            Header.Replace("\"version\":", "\"vers\\u0069on\":\"bad\",\"version\":", StringComparison.Ordinal),
            Header.Replace("\"format\":", "\"format\":{},\"format\":", StringComparison.Ordinal),
            Header.Replace("\"exporter\":", "\"exporter\":{},\"exporter\":", StringComparison.Ordinal),
            Header + "\n" + Header,
            Valid[1] + "\n" + Header,
        ];
        string manifest = Path.Combine(_dir, "unexpected.json");
        foreach (string text in invalid)
        {
            string file = WriteExport("ambiguous.ndjson", text);
            (int exit, string output, _) = Run("--check-export", file, "--jobs", jobs, "--write-manifest", manifest);
            Assert.Equal(CheckExport.ExitDeclined, exit);
            Assert.Contains("BadHeader", output, StringComparison.Ordinal);
            Assert.False(File.Exists(manifest));
        }
    }

    // The same declaration bodies replayed through leanchecker --from-export on each line.
    // The constructor is missing a parameter (partialEta), or a proof field (etaCtor).
    // The alias hides a non-proof field, which must still be compared.
    [Theory]
    [InlineData("partial", "partialEta", true)]
    [InlineData("etaCtor", "etaCtor", true)]
    [InlineData("etaCtorAlias", "etaCtorAlias", false)]
    [InlineData("extra", "tooManyLevels", false)]
    public void Kernel_replay_matches_Lean(string fixture, string declaration, bool acceptedBy437)
    {
        using var archive = File.OpenRead(Path.Combine(ProfileFixtures.DirectoryPath, (LeanProfile.Renovated ? "438-" : "") + fixture + ".ndjson.gz"));
        using var reader = new StreamReader(new GZipStream(archive, CompressionMode.Decompress));
        _ = reader.ReadLine();
        string path = WriteExport("replay.ndjson", Header, reader.ReadToEnd().TrimEnd('\n'));
        (int exit, string output, _) = Run("--check-export", path, "--target", declaration,
            "--expect-kind", declaration + (fixture == "etaCtor" ? "=definition" : "=theorem"));
        if (acceptedBy437 && LeanProfile.PartialStructureEta)
        {
            Assert.Equal(CheckExport.ExitAccepted, exit);
            Assert.Contains("target " + declaration, output, StringComparison.Ordinal);
        }
        else
        {
            Assert.Equal(CheckExport.ExitRejected, exit);
            Assert.Contains("FIRST FAILURE: " + declaration, output, StringComparison.Ordinal);
            Assert.Contains(fixture == "extra" ? "universe parameters" : "value does not match declared type",
                output, StringComparison.Ordinal);
        }
    }

    [Fact]
    public void An_unknown_format_version_is_declined()
    {
        string header = Header.Replace("\"format\":{\"version\":\"" + LeanProfile.ExportVersion + "\"}", "\"format\":{\"version\":\"9.0.0\"}", StringComparison.Ordinal);
        (int exit, string output, _) = Run("--check-export", WriteExport("future.ndjson", header));

        Assert.Equal(2, exit);
        Assert.StartsWith("DECLINED  the export is in a format this checker does not read", LastLine(output), StringComparison.Ordinal);
    }

    [Fact]
    public void An_empty_file_is_declined_as_not_an_export_this_checker_reads()
    {
        (int exit, string output, _) = Run("--check-export", WriteExport("empty.ndjson"));

        Assert.Equal(2, exit);
        Assert.Contains("did not begin with a meta record", output, StringComparison.Ordinal);
    }

    [Fact]
    public void A_diagnostic_command_on_a_malformed_file_reports_it_instead_of_crashing()
    {
        (int exit, string output, _) =
            Run("--show", WriteExport("bad.ndjson", Header, "{not json"), "A");

        Assert.Equal(1, exit);
        Assert.Contains("the export is not well formed", output, StringComparison.Ordinal);
    }
}

public sealed class DriverExitStatusTests(ValueKernelClassGuard guard) : DriverExitStatusTestsBase(guard)
{
    protected override bool UseValueChecker => true;
}

public sealed class DriverExitStatusTests_TermKernel(ValueKernelClassGuard guard) : DriverExitStatusTestsBase(guard)
{
    protected override bool UseValueChecker => false;
}
