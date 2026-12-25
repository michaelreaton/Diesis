// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Text.Json;
using System.Text.Json.Nodes;
using Diesis.Cli;
using Diesis.Tests.Rulebook;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// Admission from a manifest: what a full check vouched for is admitted without its check, and
/// nothing else is, whatever the certificate does to look like the base.
/// </summary>
public abstract class ManifestTestsBase(ValueKernelClassGuard guard) : DualKernelTestBase(guard)
{
    private readonly string _dir = Directory.CreateTempSubdirectory("diesis-manifest-").FullName;

    protected override void DisposeCore()
    {
        Directory.Delete(_dir, recursive: true);
    }

    private string Manifest => Path.Combine(_dir, "base.manifest.json");
    private string Json => Path.Combine(_dir, "report.json");

    /// <summary>Checks <paramref name="basePath"/> in full and writes its manifest; returns the manifest's SHA-256.</summary>
    private (int Exit, string Out, string Err) RunCli(params string[] args)
        => Cli.RunWithKernel(UseValueChecker, args);

    private string WriteManifest(string basePath)
    {
        (int exit, string output, _) = RunCli("--check-export", basePath, "--write-manifest", Manifest);
        Assert.Equal(0, exit);
        Assert.Contains("manifest written to", output, StringComparison.Ordinal);
        return Sha(Manifest);
    }

    private static string Sha(string path) => Fingerprint.Of(File.ReadAllBytes(path)).ToHex();

    private (int Exit, string Out, JsonElement Report) WithManifest(string certificate, string sha, params string[] options)
    {
        (int exit, string output, _) = Cli.RunWithKernel(UseValueChecker, ["--check-export", certificate, "--manifest", Manifest, "--manifest-sha256", sha, "--json", Json, .. options]);
        return (exit, output, File.Exists(Json) ? Cli.Json(Json) : default);
    }

    private static int Admitted(JsonElement report) => report.GetProperty("declarations").GetProperty("admittedFromManifest").GetInt32();
    private static int Checked(JsonElement report) => report.GetProperty("declarations").GetProperty("checked").GetInt32();

    private static readonly string BaseA = ExportText.FixturePath("gate-a.ndjson");

    /// <summary>
    /// The base without the user's part: Init's declarations only, as a library a certificate
    /// would be checked against.
    /// </summary>
    private string LibraryOnly()
    {
        ExportText export = ExportText.Load("gate-a.ndjson");
        foreach (string name in new[] { "t_none", "t_propext", "t_choice", "t_quot", "t_wrap", "t_myax", "myAx", "Wrap", "pick" })
            export.RemoveDeclaration(name);
        return export.Write(_dir, "library.ndjson");
    }

    private static int Admissible(string path)
        => File.ReadLines(path).Count(l => l.StartsWith("{\"thm\"", StringComparison.Ordinal) || l.StartsWith("{\"def\"", StringComparison.Ordinal)
                                           || l.StartsWith("{\"axiom\"", StringComparison.Ordinal) || l.StartsWith("{\"opaque\"", StringComparison.Ordinal));

    [Fact]
    public void A_certificate_on_a_checked_base_admits_the_base_and_checks_the_rest()
    {
        string library = LibraryOnly();
        string sha = WriteManifest(library);

        // The certificate is the whole closure, numbered differently from the base.
        (int exit, string output, JsonElement report) = WithManifest(ExportText.FixturePath("gate-b.ndjson"), sha,
            "--target", "t_propext", "--allow-axioms", "propext,Quot.sound,Classical.choice");

        Assert.Equal(0, exit);
        // Every definition, theorem and axiom of the library is admitted, and nothing else:
        // the user's six theorems, myAx and pick are checked.
        Assert.Equal(Admissible(library), Admitted(report));
        Assert.Equal(Admissible(ExportText.FixturePath("gate-b.ndjson")) - Admissible(library),
                     Checked(report) + report.GetProperty("declarations").GetProperty("assumedAxiomsChecked").GetInt32() - QuotDeclarations(ExportText.FixturePath("gate-b.ndjson")));
        Assert.Contains($"admitted from the manifest {sha}", Cli.LastLine(output), StringComparison.Ordinal);
        Assert.Contains("declarations admitted without checking", output, StringComparison.Ordinal);
    }

    /// <summary>
    /// The quotient declarations, which are always checked and counted with the checked
    /// declarations. (Inductive declarations are always checked too, but counted apart.)
    /// </summary>
    private static int QuotDeclarations(string path)
        => File.ReadLines(path).Count(l => l.StartsWith("{\"quot\"", StringComparison.Ordinal));

    [Fact]
    public void The_same_file_with_its_own_manifest_admits_every_definition_theorem_and_axiom()
    {
        string sha = WriteManifest(BaseA);
        int admissible = Admissible(BaseA);

        (int exit, _, JsonElement report) = WithManifest(BaseA, sha);

        Assert.Equal(0, exit);
        Assert.Equal(admissible, Admitted(report));
    }

    // ---- the manifest itself --------------------------------------------------------------------

    [Fact]
    public void A_manifest_whose_bytes_are_not_the_pinned_ones_is_refused()
    {
        string sha = WriteManifest(BaseA);
        File.AppendAllText(Manifest, " ");

        (int exit, string output, JsonElement report) = WithManifest(BaseA, sha);

        Assert.Equal(3, exit);
        Assert.Equal(KernelIdentity.Value, report.GetProperty("kernel").GetString());
        Assert.Equal("manifest-refused", report.GetProperty("reason").GetString());
        Assert.StartsWith("REFUSED   the manifest", Cli.LastLine(output), StringComparison.Ordinal);
        Assert.Contains("not the pinned", output, StringComparison.Ordinal);
        Assert.DoesNotContain("VERDICT", output, StringComparison.Ordinal);
        Assert.Equal("refused", report.GetProperty("verdict").GetString());
    }

    [Fact]
    public void A_manifest_written_by_another_kernel_build_is_refused_even_when_pinned()
    {
        WriteManifest(BaseA);
        JsonObject m = JsonNode.Parse(File.ReadAllText(Manifest))!.AsObject();
        m["kernel"] = "diesis 0.0 build sha256:" + new string('0', 64);
        File.WriteAllText(Manifest, m.ToJsonString());

        (int exit, string output, _) = WithManifest(BaseA, Sha(Manifest));

        Assert.Equal(3, exit);
        Assert.Contains("written by kernel build", output, StringComparison.Ordinal);
    }

    [Fact]
    public void A_manifest_is_written_only_by_a_run_that_accepted_the_file()
    {
        // t_choice's proof replaced by t_propext's: well formed, and rejected by the kernel.
        ExportText export = ExportText.Load("gate-a.ndjson");
        (_, JsonObject choice) = export.Declaration("t_choice");
        (_, JsonObject propext) = export.Declaration("t_propext");
        choice["value"] = propext["value"]!.GetValue<int>();
        export.SetDeclaration("t_choice", "thm", choice);

        (int exit, string output, _) = RunCli("--check-export", export.Write(_dir, "bad.ndjson"), "--write-manifest", Manifest);

        Assert.Equal(1, exit);
        Assert.False(File.Exists(Manifest));
        Assert.Contains("manifest not written", output, StringComparison.Ordinal);
    }

    // ---- certificates that try to pass for the base ----------------------------------------------

    /// <summary>
    /// A proof term swapped for another theorem's, under the original name and statement: not
    /// in the manifest, so checked, so rejected.
    /// </summary>
    [Fact]
    public void A_base_theorem_with_another_proof_is_checked_and_rejected()
    {
        string sha = WriteManifest(BaseA);
        ExportText export = ExportText.Load("gate-b.ndjson");
        (_, JsonObject choice) = export.Declaration("t_choice");
        (_, JsonObject propext) = export.Declaration("t_propext");
        propext["value"] = choice["value"]!.GetValue<int>();
        export.SetDeclaration("t_propext", "thm", propext);

        (int exit, string output, _) = WithManifest(export.Write(_dir, "swapped.ndjson"), sha);

        Assert.Equal(1, exit);
        Assert.StartsWith("VERDICT   rejected", Cli.LastLine(output), StringComparison.Ordinal);
    }

    /// <summary>
    /// A base definition altered and kept under its name: it is checked, and so is everything
    /// that depends on it, because their fingerprints cover it.
    /// </summary>
    [Fact]
    public void An_altered_base_definition_is_checked_and_so_is_everything_above_it()
    {
        string sha = WriteManifest(BaseA);
        (_, _, JsonElement intact) = WithManifest(ExportText.FixturePath("gate-b.ndjson"), sha);

        ExportText export = ExportText.Load("gate-b.ndjson");
        (_, JsonObject pick) = export.Declaration("pick");
        // One field altered, and the declaration is still valid, so the run is accepted.
        pick["hints"] = new JsonObject { ["regular"] = 9 };
        export.SetDeclaration("pick", "def", pick);

        (int exit, _, JsonElement report) = WithManifest(export.Write(_dir, "altered.ndjson"), sha);

        Assert.Equal(0, exit);
        // pick, t_choice (mentions pick), Wrap's block (always checked anyway) and t_wrap
        // (mentions Wrap, whose fingerprint covers pick) lose their admission.
        Assert.Equal(Admitted(intact) - 3, Admitted(report));
    }

    [Fact]
    public void A_renamed_copy_of_a_base_theorem_is_checked()
    {
        string sha = WriteManifest(BaseA);
        ExportText export = ExportText.Load("gate-b.ndjson");
        (_, JsonObject tNone) = export.Declaration("t_none");
        int copy = export.AddName("t_none_copy");
        tNone["name"] = copy;
        tNone["all"] = new JsonArray(copy);
        export.Add("thm", tNone);

        (int exit, _, JsonElement report) = WithManifest(export.Write(_dir, "copy.ndjson"), sha);
        (_, _, JsonElement intact) = WithManifest(ExportText.FixturePath("gate-b.ndjson"), sha);

        Assert.Equal(0, exit);
        Assert.Equal(Admitted(intact), Admitted(report));
        Assert.Equal(Checked(intact) + 1, Checked(report));
    }

    [Fact]
    public void A_name_clash_with_a_base_declaration_is_rejected()
    {
        string sha = WriteManifest(BaseA);
        ExportText export = ExportText.Load("gate-b.ndjson");
        export.Lines.Add(export.Lines[export.DeclarationLine("t_none")]);

        (int exit, string output, _) = WithManifest(export.Write(_dir, "twice.ndjson"), sha);

        Assert.Equal(1, exit);
        Assert.Contains("already declared", output, StringComparison.Ordinal);
    }

    /// <summary>
    /// Universe parameter names are covered (by name, not position), so a copy with renamed
    /// parameters is not taken for the base's.
    /// </summary>
    [Fact]
    public void Renamed_universe_parameters_are_checked()
    {
        string Base(string universe)
        {
            var book = new Book(LeanProfile.Version);
            Rulebook.Lv u = Rulebook.Lv.P(universe);
            TLocal a = T.Local("a", T.Sort(u));
            book.Def("Same", T.Arrow(T.Sort(u), T.Sort(u)), T.Lam(a, a), universe);
            string path = Path.Combine(_dir, universe + ".ndjson");
            File.WriteAllText(path, book.Text);
            return path;
        }
        string sha = WriteManifest(Base("u"));

        (int intactExit, _, JsonElement intact) = WithManifest(Base("u"), sha);
        Assert.Equal((0, 1), (intactExit, Admitted(intact)));
        (int exit, _, JsonElement report) = WithManifest(Base("w"), sha);
        Assert.Equal((0, 0), (exit, Admitted(report)));
    }

    /// <summary>
    /// A copy in which the universe of a motive has another name than the one Lean gives it is
    /// refused with a manifest too, as Lean's own checker refuses it ("Invalid recursor").
    /// </summary>
    [Fact]
    public void A_renamed_motive_universe_is_refused()
    {
        string sha = WriteManifest(BaseA);
        ExportText export = ExportText.Load("gate-b.ndjson");
        export.ReplaceEverywhere("\"str\":\"u\"}", "\"str\":\"w\"}");

        (int exit, string output, _) = WithManifest(export.Write(_dir, "renamed-u.ndjson"), sha);

        Assert.Equal(1, exit);
        Assert.Contains("True.rec", output, StringComparison.Ordinal);
    }

    /// <summary>
    /// Binder annotations are not covered, because the kernel's answer does not depend on them,
    /// and the exporter's sharing changes them between exports. A copy that differs only there
    /// is admitted: that is the reuse the design wants, and it is sound.
    /// </summary>
    [Fact]
    public void Binder_annotations_alone_do_not_prevent_admission()
    {
        string sha = WriteManifest(BaseA);
        ExportText export = ExportText.Load("gate-b.ndjson");
        export.ReplaceEverywhere("\"binderInfo\":\"implicit\"", "\"binderInfo\":\"default\"");
        (_, _, JsonElement intact) = WithManifest(ExportText.FixturePath("gate-b.ndjson"), sha);

        (int exit, _, JsonElement report) = WithManifest(export.Write(_dir, "binders.ndjson"), sha);

        Assert.Equal(0, exit);
        Assert.Equal(Admitted(intact), Admitted(report));
    }

    /// <summary>
    /// The kernel computes with a built-in only after checking its declaration to be Lean's own.
    /// A manifest run makes that check too: it admits no declaration with a reserved name, and
    /// ends with the same built-ins trusted as the full check.
    /// </summary>
    [Fact]
    public void Built_ins_are_checked_in_full_whatever_the_manifest_lists()
    {
        string prelude = Path.Combine(_dir, "prelude.ndjson");
        File.WriteAllText(prelude, LeanCorePrelude.Text());

        (int fullExit, string full, _) = RunCli("--check-export", prelude, "--write-manifest", Manifest);
        Assert.Equal(0, fullExit);
        string trusted = BuiltinsLine(full);
        Assert.DoesNotContain(" 0   of", trusted, StringComparison.Ordinal);

        (int exit, string output, JsonElement report) = WithManifest(prelude, Sha(Manifest));

        Assert.Equal(0, exit);
        Assert.Equal(trusted, BuiltinsLine(output));
        Assert.True(Admitted(report) > 0);
        Assert.True(Admitted(report) < Admissible(prelude));
    }

    private static string BuiltinsLine(string output)
        => output.Split('\n').Single(line => line.StartsWith("Built-ins", StringComparison.Ordinal));

    /// <summary>
    /// A string literal's meaning depends on <c>String.ofList</c>, which the declaration need not
    /// name. With the base's own <c>String.ofList</c> the literal's declaration is admitted. A
    /// certificate that declares <c>String.ofList</c> otherwise is not accepted on the manifest's
    /// word: the name is a built-in's, it is checked, and it is not Lean's declaration.
    /// </summary>
    [Fact]
    public void A_literal_is_admitted_only_with_the_string_constants_Lean_declares()
    {
        string[] prelude = LeanCorePrelude.Text().TrimEnd('\n').Split('\n');
        var names = new Dictionary<string, int> { [""] = 0 };
        var text = new Dictionary<int, string> { [0] = "" };
        int nextName = 1, nextExpr = 0;
        foreach (string line in prelude)
        {
            JsonElement record = JsonElement.Parse(line);
            if (record.TryGetProperty("in", out JsonElement id))
            {
                bool isString = record.TryGetProperty("str", out JsonElement part);
                if (!isString) part = record.GetProperty("num");
                string prefix = text[part.GetProperty("pre").GetInt32()];
                string component = isString ? part.GetProperty("str").GetString()! : part.GetProperty("i").GetRawText();
                string full = (prefix.Length == 0 ? "" : prefix + ".") + component;
                text[id.GetInt32()] = full;
                names[full] = id.GetInt32();
            }
            if (record.TryGetProperty("in", out JsonElement anyName)) nextName = Math.Max(nextName, anyName.GetInt32() + 1);
            if (record.TryGetProperty("ie", out JsonElement expr)) nextExpr = Math.Max(nextExpr, expr.GetInt32() + 1);
        }

        // def s : String := "a"
        string[] literal =
        [
            $$$"""{"in":{{{nextName}}},"str":{"pre":0,"str":"s"}}""",
            $$$"""{"const":{"name":{{{names["String"]}}},"us":[]},"ie":{{{nextExpr}}}}""",
            $$$"""{"ie":{{{nextExpr + 1}}},"strVal":"a"}""",
            $$$"""{"def":{"all":[{{{nextName}}}],"hints":"abbrev","levelParams":[],"name":{{{nextName}}},"safety":"safe","type":{{{nextExpr}}},"value":{{{nextExpr + 1}}}}}""",
        ];

        string Write(string file, IEnumerable<string> lines)
        {
            string path = Path.Combine(_dir, file);
            File.WriteAllLines(path, lines);
            return path;
        }

        string library = Write("string-library.ndjson", prelude);
        string withLiteral = Write("string-base.ndjson", prelude.Concat(literal));
        string sha = WriteManifest(withLiteral);

        // The same file again: s is admitted, so no more is checked than for the library alone.
        (int same, _, JsonElement sameReport) = WithManifest(withLiteral, sha);
        (int alone, _, JsonElement aloneReport) = WithManifest(library, sha);
        Assert.Equal(0, same);
        Assert.Equal(0, alone);
        Assert.Equal(Checked(aloneReport), Checked(sameReport));
        Assert.Equal(Admitted(aloneReport) + 1, Admitted(sameReport));

        // String.ofList declared as an axiom of its own type: not Lean's declaration.
        int ofList = names["String.ofList"];
        int at = Array.FindIndex(prelude, line => line.StartsWith("{\"def\":", StringComparison.Ordinal)
            && JsonElement.Parse(line).GetProperty("def").GetProperty("name").GetInt32() == ofList);
        Assert.True(at >= 0, "String.ofList is not a definition in the prelude");
        int type = JsonElement.Parse(prelude[at]).GetProperty("def").GetProperty("type").GetInt32();
        string[] altered = [.. prelude];
        altered[at] = $$$"""{"axiom":{"isUnsafe":false,"levelParams":[],"name":{{{ofList}}},"type":{{{type}}}}}""";

        (int other, string output, _) = WithManifest(Write("string-other.ndjson", altered.Concat(literal)), sha);
        Assert.Equal(1, other);
        Assert.Contains("String.ofList", output, StringComparison.Ordinal);
        Assert.Contains("is reserved for a built-in", output, StringComparison.Ordinal);
    }

    [Fact]
    public void A_manifest_run_with_a_policy_still_judges_the_policy()
    {
        string sha = WriteManifest(BaseA);

        (int exit, string output, JsonElement report) = WithManifest(ExportText.FixturePath("gate-b.ndjson"), sha,
            "--target", "t_myax", "--allow-axioms", "propext,Quot.sound,Classical.choice");

        Assert.Equal(3, exit);
        Assert.StartsWith("VERDICT   refused", Cli.LastLine(output), StringComparison.Ordinal);
        Assert.Equal(["myAx"], Cli.Strings(Cli.Target(report, "t_myax").GetProperty("disallowedAxioms")));
    }

    [Fact]
    public void Manifest_entries_are_sorted_distinct_and_counted()
    {
        WriteManifest(BaseA);
        JsonObject m = JsonNode.Parse(File.ReadAllText(Manifest))!.AsObject();
        List<string> entries = [.. m["fingerprints"]!.AsArray().Select(e => e!.GetValue<string>())];

        Assert.Equal(ManifestFile.Schema, m["schema"]!.GetValue<string>());
        Assert.Equal(Fingerprinter.Scheme, m["fingerprintScheme"]!.GetValue<string>());
        Assert.Equal(KernelIdentity.Value, m["kernel"]!.GetValue<string>());
        Assert.Equal(entries.Count, m["count"]!.GetValue<int>());
        Assert.Equal(entries.OrderBy(e => e, StringComparer.Ordinal), entries);
        Assert.Equal(entries.Count, entries.Distinct().Count());
    }
}

public sealed class ManifestTests(ValueKernelClassGuard guard) : ManifestTestsBase(guard)
{
    protected override bool UseValueChecker => true;
}

public sealed class ManifestTests_TermKernel(ValueKernelClassGuard guard) : ManifestTestsBase(guard)
{
    protected override bool UseValueChecker => false;
}
