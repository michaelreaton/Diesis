// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using System.IO.Pipes;
using System.Linq;
using System.Text;
using System.Text.Json;
using System.Threading.Tasks;
using Diesis.Cli;
using Diesis.Cli.Changed;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// <c>--changed</c>: what a record of an accepted run vouches for is left out, nothing else is, and
/// the verdict is the one of a full check, whatever was done to the export or to the record.
/// </summary>
public abstract class ChangedTestsBase(ValueKernelClassGuard guard) : DualKernelTestBase(guard)
{
    private readonly string _dir = Directory.CreateTempSubdirectory("diesis-changed-").FullName;

    protected override void DisposeCore()
    {
        ChangedRun.BeforeStepForTesting = null;
        ChangedRun.AnyPartForTesting = false;
        Directory.Delete(_dir, recursive: true);
    }

    private string Export => Path.Combine(_dir, "export.ndjson");
    private string Record => Export + ".checked";
    private string Json => Path.Combine(_dir, "report.json");

    private static ExportModel Gate() => ExportModel.Load(ExportText.FixturePath("gate-a.ndjson"));

    private (int Exit, string Out, string Err) RunCli(params string[] args) => Cli.RunWithKernel(UseValueChecker, args);

    private int FullCheck(string path) => RunCli("--check-export", path).Exit;

    private (int Exit, string Out, JsonElement Report) Changed(params string[] options)
    {
        File.Delete(Json);
        (int exit, string output, _) = RunCli(["--changed", Export, "--json", Json, .. options]);
        return (exit, output, Cli.Json(Json));
    }

    private static int Count(JsonElement report, string name) => report.GetProperty("counts").GetProperty(name).GetInt32();

    private static string[] Names(JsonElement report, string list)
        => [.. report.GetProperty(list).EnumerateArray().Select(e => e.GetProperty("name").GetString()!)];

    private static string? Reason(JsonElement report) => report.GetProperty("recordNotUsedBecause").GetString();

    /// <summary>Checks an export for the first time, which writes its record.</summary>
    private ExportModel Begin(ExportModel? model = null)
    {
        model ??= Gate();
        model.Write(Export);
        (int exit, _, JsonElement report) = Changed();
        Assert.Equal(0, exit);
        Assert.True(report.GetProperty("recordWritten").GetBoolean() || Reason(report) is null);
        return model;
    }

    /// <summary>Writes an edited export and checks it with the record and in full. Both must say the same.</summary>
    private (int Exit, string Out, JsonElement Report) Edited(ExportModel model, params string[] options)
    {
        model.Write(Export);
        int full = FullCheck(Export);
        (int exit, string output, JsonElement report) = Changed(options);
        Assert.Equal(full, exit);
        return (exit, output, report);
    }

    // ---- what is left out and what is not --------------------------------------------------

    [Fact]
    public void The_first_run_checks_everything_and_writes_a_record_that_the_second_one_uses()
    {
        Gate().Write(Export);
        (int exit, string output, JsonElement report) = Changed();
        Assert.Equal(0, exit);
        Assert.Contains("there is no record", output, StringComparison.Ordinal);
        Assert.Contains("VERDICT   accepted: every declaration was checked\n", output, StringComparison.Ordinal);
        Assert.True(report.GetProperty("checkedWholeExport").GetBoolean());
        Assert.Contains("there is no record", Reason(report), StringComparison.Ordinal);
        Assert.False(File.Exists(Record + ".partial"));

        byte[] record = File.ReadAllBytes(Record);
        (exit, output, report) = Changed();
        Assert.Equal(0, exit);
        Assert.Null(Reason(report));
        Assert.False(report.GetProperty("checkedWholeExport").GetBoolean());
        Assert.Equal(Gate().Declarations.Count, Count(report, "unchanged"));
        Assert.Equal(0, Count(report, "checked"));
        Assert.Contains("nothing to check", output, StringComparison.Ordinal);
        Assert.Contains("now or in the run that the record is from", output, StringComparison.Ordinal);
        Assert.Equal(record, File.ReadAllBytes(Record));
    }

    [Fact]
    public void An_export_with_other_line_ends_is_checked_in_full_and_gets_no_record()
    {
        void WithCarriageReturns() => File.WriteAllText(Export, File.ReadAllText(Export).Replace("\n", "\r\n", StringComparison.Ordinal));
        ExportModel model = Gate();
        model.Write(Export);
        WithCarriageReturns();
        for (int run = 0; run < 2; run++)
        {
            (int exit, _, JsonElement report) = Changed();
            Assert.Equal(0, exit);
            Assert.True(report.GetProperty("checkedWholeExport").GetBoolean());
            Assert.False(report.GetProperty("recordWritten").GetBoolean());
            Assert.Contains("not in the layout", report.GetProperty("recordNotWrittenBecause").GetString(), StringComparison.Ordinal);
            Assert.False(File.Exists(Record));
        }

        // The record of the same export with the usual line ends does not vouch for it either.
        Begin(model);
        byte[] record = File.ReadAllBytes(Record);
        WithCarriageReturns();
        (int second, _, JsonElement other) = Changed();
        Assert.Equal(0, second);
        Assert.True(other.GetProperty("checkedWholeExport").GetBoolean());
        Assert.False(other.GetProperty("recordWritten").GetBoolean());
        Assert.Equal(record, File.ReadAllBytes(Record));
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void The_same_declarations_with_other_numbers_are_unchanged(bool backwards)
    {
        ExportModel model = Begin();
        model.PartsBackwards = backwards;
        // One declaration more at the beginning moves every number.
        ExportModel.Node name = model.Name("extra");
        model.Declarations.Insert(1, ExportModel.Axiom(name, model.Declaration("t_none"), model.Declaration("t_none")["type"]));
        (int exit, string output, JsonElement report) = Edited(model);
        Assert.Equal(0, exit);
        Assert.Equal(["extra"], Names(report, "changed"));
        Assert.Equal(["extra"], Names(report, "axiomsChanged"));
        Assert.Contains("AXIOMS that are new or changed", output, StringComparison.Ordinal);
        Assert.Equal(0, Count(report, "affected"));
        Assert.Equal(0, Count(report, "removed"));
        Assert.True(report.GetProperty("recordWritten").GetBoolean());

        (_, _, report) = Changed();
        Assert.Equal(model.Declarations.Count, Count(report, "unchanged"));
    }

    [Theory]
    [InlineData("a number left out")]
    [InlineData("a variable with a number Lean does not have")]
    public void A_line_that_no_declaration_needs_is_judged_as_in_a_full_check(string what)
    {
        Begin();
        byte[] record = File.ReadAllBytes(Record);
        string text = File.ReadAllText(Export);
        int end = text.LastIndexOf('\n', text.Length - 2) + 1;
        bool gap = what == "a number left out";
        string line = gap ? $"{{\"in\":{CountOf(text, "in") + 2},\"str\":{{\"pre\":0,\"str\":\"gap\"}}}}\n"
            : $"{{\"bvar\":1048575,\"ie\":{CountOf(text, "ie")}}}\n";
        File.WriteAllText(Export, text[..end] + line + text[end..]);
        // Lean 4.38 wants the numbers one after the other, the versions before it do not.
        int expected = gap && !LeanProfile.Renovated ? CheckExport.ExitAccepted : CheckExport.ExitRejected;
        Assert.Equal(expected, FullCheck(Export));
        for (int i = 0; i < 2; i++) Assert.Equal(expected, Changed().Exit);
        Assert.Equal(record, File.ReadAllBytes(Record));
    }

    [Fact]
    public void A_changed_definition_affects_what_rests_on_it_and_nothing_else()
    {
        ExportModel model = Begin();
        model.Rewrite("pick");
        (int exit, _, JsonElement report) = Edited(model);
        Assert.Equal(0, exit);
        Assert.Equal(["pick"], Names(report, "changed"));
        Assert.Equal(["t_choice", "Wrap", "t_wrap"], Names(report, "affected"));
    }

    [Fact]
    public void A_changed_proof_is_checked_with_what_rests_on_it()
    {
        ExportModel model = Begin();
        model.Rewrite("t_quot");
        (int exit, _, JsonElement report) = Edited(model);
        Assert.Equal(0, exit);
        Assert.Equal(["t_quot"], Names(report, "changed"));
        Assert.Equal([], Names(report, "affected"));
        Assert.False(report.GetProperty("checkedWholeExport").GetBoolean());
        Assert.InRange(Count(report, "takenOver"), 1, model.Declarations.Count - 1);
    }

    [Fact]
    public void A_broken_proof_is_rejected_every_time_and_the_record_stays_as_it_was()
    {
        ExportModel model = Begin();
        byte[] record = File.ReadAllBytes(Record);
        model.Break("t_quot");
        for (int i = 0; i < 2; i++)
        {
            (int exit, string output, JsonElement report) = Edited(model);
            Assert.Equal(1, exit);
            Assert.Contains("rejected: 1 declaration(s) are not valid", output, StringComparison.Ordinal);
            Assert.Contains("VERDICT   rejected", Cli.LastLine(output), StringComparison.Ordinal);
            Assert.False(report.GetProperty("recordWritten").GetBoolean());
            Assert.Equal(record, File.ReadAllBytes(Record));
        }
        Begin();
        Assert.Equal(record, File.ReadAllBytes(Record));
    }

    [Fact]
    public void A_rejected_first_run_leaves_no_record()
    {
        ExportModel model = Gate();
        model.Break("t_quot");
        model.Write(Export);
        (int exit, _, JsonElement report) = Changed();
        Assert.Equal(1, exit);
        Assert.False(report.GetProperty("recordWritten").GetBoolean());
        Assert.False(File.Exists(Record));
        Assert.Equal(1, Changed().Exit);
    }

    [Fact]
    public void What_is_no_longer_there_is_named()
    {
        ExportModel model = Begin();
        model.Declarations.RemoveAt(model.IndexOf("t_none"));
        (int exit, _, JsonElement report) = Edited(model);
        Assert.Equal(0, exit);
        Assert.Equal(["t_none"], Names(report, "removed"));
        Assert.Equal(0, Count(report, "checked"));
        Assert.True(report.GetProperty("recordWritten").GetBoolean());

        // It is not in the new record either.
        (_, _, report) = Edited(Gate());
        Assert.Equal(["t_none"], Names(report, "changed"));
    }

    [Theory]
    [InlineData("1", 1)]
    [InlineData("all", 3)]
    public void Lists_are_as_long_as_asked_and_counts_are_whole(string list, int shown)
    {
        ExportModel model = Begin();
        model.Rewrite("pick");
        (_, string output, JsonElement report) = Edited(model, "--list", list);
        Assert.Equal(3, Count(report, "affected"));
        Assert.Equal(shown, Names(report, "affected").Length);
        Assert.Equal(shown < 3, output.Contains("2 more not shown (--list)", StringComparison.Ordinal));
    }

    [Fact]
    public void Several_threads_and_one_say_the_same()
    {
        ExportModel model = Begin();
        model.Rewrite("t_propext");
        (int exit, _, JsonElement report) = Edited(model, "--jobs", "1");
        Assert.Equal(0, exit);
        Assert.Equal(["t_propext"], Names(report, "changed"));
        model.Break("t_propext");
        Assert.Equal(1, Edited(model, "--jobs", "1").Exit);
        Assert.Equal(1, Edited(model, "--jobs", "4").Exit);
    }

    /// <summary>What the comparison alone says about the export that is there now.</summary>
    private Dictionary<string, Status> Compared()
    {
        using CheckRecord record = CheckRecord.Open(Record, KernelOfRecords());
        using Microsoft.Win32.SafeHandles.SafeFileHandle file = File.OpenHandle(Export);
        long length = RandomAccess.GetLength(file);
        var tables = ExportTables.Read(file, length, new Place(record.Header.Length, 0, 0, 0, 0, 0, 0), 0, record.Skeletons,
            new Fingerprint[LeafDigests.CountFor(length)], 1);
        var changes = new Changes(record, tables, 1);
        var names = new NameTable();
        return Enumerable.Range(0, changes.DeclarationCount)
            .ToDictionary(i => names.Format(changes.InternDeclaration(names, i)), i => changes.States[i]);
    }

    private string KernelOfRecords()
    {
        string? previous = Environment.GetEnvironmentVariable("DIESIS_VALUE_CHECKER");
        Environment.SetEnvironmentVariable("DIESIS_VALUE_CHECKER", UseValueChecker ? "1" : "0");
        try { return ChangedRun.Kernel(); }
        finally { Environment.SetEnvironmentVariable("DIESIS_VALUE_CHECKER", previous); }
    }

    // ---- things that look unchanged and are not --------------------------------------------

    [Fact]
    public void A_statement_that_changed_affects_the_proof_that_uses_it()
    {
        // The axiom that t_myax cites says something else now. The line of t_myax is the same.
        ExportModel model = Begin();
        model.Declaration("myAx")["type"] = model.Declaration("t_none")["type"];
        (int exit, _, JsonElement report) = Edited(model);
        Assert.Equal(1, exit);
        Assert.Equal(["myAx"], Names(report, "changed"));
        Assert.Equal(["t_myax"], Names(report, "affected"));
    }

    [Fact]
    public void What_a_declaration_rests_on_must_still_stand_before_it()
    {
        ExportModel model = Begin();
        ExportModel.Node axiom = model.Declaration("myAx");
        model.Declarations.Remove(axiom);
        model.Declarations.Add(axiom);
        Assert.NotEqual(0, Edited(model).Exit);
    }

    [Fact]
    public void What_a_declaration_rests_on_must_still_be_there()
    {
        ExportModel model = Begin();
        model.Declarations.RemoveAt(model.IndexOf("myAx"));
        Assert.NotEqual(0, Edited(model).Exit);
    }

    [Fact]
    public void A_name_under_which_something_else_was_accepted_vouches_for_nothing()
    {
        // t_none has the proof of t_myax and the other way round.
        ExportModel model = Begin();
        ExportModel.Node one = model.Declaration("t_none"), other = model.Declaration("t_myax");
        (one["value"], other["value"]) = (other["value"], one["value"]);
        Assert.Equal(1, Edited(model).Exit);
    }

    [Fact]
    public void A_constant_declared_twice_is_no_case_for_the_record()
    {
        ExportModel model = Begin();
        model.Declarations.Add(model.Declaration("t_none"));
        (int exit, _, JsonElement report) = Edited(model);
        Assert.NotEqual(0, exit);
        Assert.Contains("twice", Reason(report), StringComparison.Ordinal);
    }

    [Fact]
    public void A_name_stated_twice_does_not_make_two_constants_of_one()
    {
        // The second t_none has a line of its own for its name.
        ExportModel model = Begin();
        ExportModel.Node again = model.Declaration("t_none").Copy();
        ExportModel.Node name = model.Name("t_none");
        for (int i = 0; i < again.Parts.Count; i++)
            if (ReferenceEquals(again.Parts[i], model.Declaration("t_none")["name"])) again.Parts[i] = name;
        model.Declarations.Add(again);
        (int exit, _, JsonElement report) = Edited(model);
        Assert.NotEqual(0, exit);
        Assert.Contains("states a name twice", Reason(report), StringComparison.Ordinal);
    }

    [Fact]
    public void Constants_the_kernel_looks_up_by_name_may_stand_in_the_common_beginning()
    {
        ExportModel model = Gate();
        model.Pad(model.IndexOf("Nat") + 1);
        Begin(model);
        model.Rewrite("t_quot");
        (int exit, _, JsonElement report) = Edited(model);
        Assert.Equal(0, exit);
        Assert.Equal(["t_quot"], Names(report, "changed"));
        Assert.Equal(0, Count(report, "affected"));
        AssertRecordIsAsNew();
    }

    [Fact]
    public void An_export_that_ends_where_a_leaf_of_the_recorded_one_does_is_shorter()
    {
        ExportModel model = Gate();
        model.Pad();
        int missing = LeafDigests.LeafBytes - (Encoding.UTF8.GetByteCount(model.Write()) % LeafDigests.LeafBytes);
        ExportModel.Node name = model.Declarations[1]["name"];
        name.Text[^1] = name.Text[^1].Replace("\"}}", new string('y', missing) + "\"}}", StringComparison.Ordinal);
        string shorter = model.Write();
        Assert.Equal(0, Encoding.UTF8.GetByteCount(shorter) % LeafDigests.LeafBytes);
        model.Declarations.Add(ExportModel.Axiom(model.Name("last"), model.Declaration("t_none"), model.Declaration("t_none")["type"]));
        Assert.StartsWith(shorter, model.Write(), StringComparison.Ordinal);
        Begin(model);
        model.Declarations.RemoveAt(model.Declarations.Count - 1);
        (int exit, _, JsonElement report) = Edited(model);
        Assert.Equal(0, exit);
        Assert.Equal(["last"], Names(report, "removed"));
    }

    [Fact]
    public void A_name_of_the_common_beginning_is_not_stated_again_after_it()
    {
        ExportModel model = Gate();
        model.Pad();
        Begin(model);
        ExportModel.Node first = model.Declarations[1], again = first.Copy(), name = first["name"].Copy();
        for (int i = 0; i < again.Parts.Count; i++)
            if (ReferenceEquals(again.Parts[i], first["name"])) again.Parts[i] = name;
        model.Declarations.Add(again);
        (int exit, _, JsonElement report) = Edited(model);
        Assert.NotEqual(0, exit);
        Assert.Contains("states a name twice", Reason(report), StringComparison.Ordinal);
    }

    [Fact]
    public void A_name_in_the_common_beginning_declares_nothing_by_itself()
    {
        // A binder at the beginning has the name of an axiom that is declared near the end.
        ExportModel model = Gate();
        ExportModel.Node early = model.Declaration("True");
        ExportModel.Node name = model.Declaration("myAx")["name"], theorem = model.Declaration("t_none").Copy();
        ExportModel.Node own = model.Name("early");
        for (int i = 0; i < theorem.Parts.Count; i++)
            if (ReferenceEquals(theorem.Parts[i], model.Declaration("t_none")["name"])) theorem.Parts[i] = own;
        theorem["value"] = ExportModel.Apply(model.Lambda(theorem["type"], ExportModel.Variable(0), name), theorem["value"]);
        model.Pad();
        model.Declarations.Insert(model.Declarations.IndexOf(early) + 1, theorem);
        Begin(model);
        model.Declarations.RemoveAt(model.IndexOf("myAx"));
        ChangedRun.AnyPartForTesting = true;
        (int exit, _, JsonElement report) = Edited(model);
        Assert.NotEqual(0, exit);
        if (exit == 1 && Reason(report) is null) Assert.Contains("t_myax", Names(report, "affected"));
    }

    [Fact]
    public void A_constant_the_kernel_looks_up_by_name_counts_from_where_it_appears()
    {
        ExportModel model = Begin();
        ExportModel.Node name = model.Name("add", model.Declaration("Nat")["name"]);
        int at = model.IndexOf("t_quot");
        model.Declarations.Insert(at, ExportModel.Axiom(name, model.Declaration("t_none"), model.Declaration("t_none")["type"]));
        model.Write(Export);
        Dictionary<string, Status> found = Compared();
        Assert.Equal(Status.Changed, found["Nat.add"]);
        Assert.Equal(Status.Affected, found["t_quot"]);
        Assert.Equal(Status.Unchanged, found["t_propext"]);
        Assert.Equal(FullCheck(Export), Changed().Exit);
    }

    [Theory]
    [InlineData("isUnsafe\":false", "isUnsafe\":true")]
    [InlineData("numParams\":0", "numParams\":1")]
    [InlineData("k\":true", "k\":false")]
    [InlineData("k\":false", "k\":true")]
    [InlineData("isRec\":false", "isRec\":true")]
    public void Every_flag_and_number_of_a_declaration_counts(string from, string to)
    {
        ExportModel original = Begin();
        for (int i = 0; i < original.Declarations.Count; i++)
        {
            ExportModel model = Gate();
            List<string> text = model.Declarations[i].Text;
            int at = text.FindIndex(t => t.Contains(from, StringComparison.Ordinal));
            if (at < 0) continue;
            text[at] = text[at].Replace(from, to, StringComparison.Ordinal);
            (int exit, _, JsonElement report) = Edited(model);
            // One that is declined, or refused while it is read, is for the full check to report.
            if (exit != CheckExport.ExitDeclined && Reason(report) is null) Assert.Contains(model.NameOf(model.Declarations[i]), Names(report, "changed"));
            Begin();
        }
    }

    [Fact]
    public void The_brackets_of_a_binder_count_for_an_inductive_type_and_for_nothing_else()
    {
        ExportModel model = Begin();
        ExportModel.Node type = model.Declaration("t_quot")["type"];
        Assert.Contains("\"binderInfo\":\"implicit\"", type.Text[0], StringComparison.Ordinal);
        type.Text[0] = type.Text[0].Replace("implicit", "default", StringComparison.Ordinal);
        (_, _, JsonElement report) = Edited(model);
        Assert.Equal(0, Count(report, "changed") + Count(report, "affected"));

        ExportModel.Node recursor = model.Declaration("Wrap");
        foreach (ExportModel.Node part in recursor.Parts.OfType<ExportModel.Node>().Where(p => p.Table == 'e').ToList())
        {
            int at = part.Text.FindIndex(t => t.Contains("\"binderInfo\":\"implicit\"", StringComparison.Ordinal));
            if (at < 0) continue;
            part.Text[at] = part.Text[at].Replace("implicit", "strictImplicit", StringComparison.Ordinal);
        }
        (_, _, report) = Edited(model);
        Assert.Contains("Wrap", Names(report, "affected"));
    }

    [Fact]
    public void Another_name_for_a_binder_changes_nothing()
    {
        ExportModel model = Begin();
        foreach (ExportModel.Node term in model.Terms)
            if (term.At("name") >= 0 && term.Whole.Contains("binderInfo", StringComparison.Ordinal)) term["name"] = model.Name("other" + term.At("name"));
        ExportModel.Node one = model.Name("one");
        foreach (ExportModel.Node term in model.Terms)
            if (term.At("name") >= 0 && term.Whole.Contains("binderInfo", StringComparison.Ordinal)) term["name"] = one;
        (int exit, _, JsonElement report) = Edited(model);
        Assert.Equal(0, exit);
        Assert.Equal(0, Count(report, "changed") + Count(report, "affected"));
    }

    [Fact]
    public void A_constant_the_kernel_looks_up_by_name_affects_everything_after_it()
    {
        ExportModel model = Begin();
        int nat = model.IndexOf("Nat");
        ExportModel.Node before = model.Declaration("t_propext"), after = model.Declaration("t_quot");
        Assert.True(model.Declarations.IndexOf(before) < nat && nat < model.Declarations.IndexOf(after));
        Assert.DoesNotContain("Nat", after.Whole, StringComparison.Ordinal);

        // Nat stands somewhere else, or is another type.
        model.Declarations.RemoveAt(nat);
        (_, _, JsonElement report) = Edited(model);
        Assert.Contains("t_quot", Names(report, "affected"));
        Assert.DoesNotContain("t_propext", Names(report, "affected"));

        model = Begin();
        ExportModel.Node type = model.Declaration("Nat");
        int at = type.Text.FindIndex(t => t.Contains("\"isUnsafe\":false", StringComparison.Ordinal));
        type.Text[at] = type.Text[at].Replace("\"isUnsafe\":false", "\"isUnsafe\":true", StringComparison.Ordinal);
        (_, _, report) = Edited(model);
        Assert.Contains("t_quot", Names(report, "affected"));
        Assert.DoesNotContain("t_propext", Names(report, "affected"));
    }

    [Fact]
    public void What_the_reader_refuses_is_for_the_full_check_to_judge()
    {
        ExportModel model = Begin();
        List<string> text = model.Declaration("Quot.sound").Text;
        text[0] = text[0].Replace("isUnsafe\":false", "isUnsafe\":true", StringComparison.Ordinal);
        (int exit, _, JsonElement report) = Edited(model);
        Assert.Equal(1, exit);
        Assert.Contains("no verdict", Reason(report), StringComparison.Ordinal);
        Assert.True(report.GetProperty("checkedWholeExport").GetBoolean());
    }

    // A built-in is trusted only once its own declaration has passed its check.
    [Fact]
    public void A_built_in_is_checked_though_it_is_unchanged()
    {
        ExportModel model = Gate();
        string text = model.Write();
        int names = CountOf(text, "in"), levels = CountOf(text, "il"), terms = CountOf(text, "ie");
        text += $$$"""
            {"in":{{{names + 1}}},"str":{"pre":0,"str":"outParam"}}
            {"in":{{{names + 2}}},"str":{"pre":0,"str":"level"}}
            {"il":{{{levels + 1}}},"param":{{{names + 2}}}}
            {"ie":{{{terms}}},"sort":{{{levels + 1}}}}
            {"forallE":{"binderInfo":"default","body":{{{terms}}},"name":0,"type":{{{terms}}}},"ie":{{{terms + 1}}}}
            {"bvar":0,"ie":{{{terms + 2}}}}
            {"ie":{{{terms + 3}}},"lam":{"binderInfo":"default","body":{{{terms + 2}}},"name":0,"type":{{{terms}}}}}
            {"def":{"all":[{{{names + 1}}}],"hints":"abbrev","levelParams":[{{{names + 2}}}],"name":{{{names + 1}}},"safety":"safe","type":{{{terms + 1}}},"value":{{{terms + 3}}}}}

            """.ReplaceLineEndings("\n");
        model = Begin(ExportModel.Parse(text));
        model.Rewrite("t_quot");
        (int exit, _, JsonElement report) = Edited(model);
        Assert.Equal(0, exit);
        Assert.Null(Reason(report));
        Assert.Equal(["t_quot"], Names(report, "changed"));
    }

    [Theory]
    [InlineData("does not end with a declaration", true)]
    [InlineData("last line of the export does not end", false)]
    public void An_export_that_ends_with_anything_but_a_whole_declaration_is_checked_in_full(string reason, bool newline)
    {
        ExportModel model = Begin();
        model.Break(model.NameOf(model.Declarations.Last(d => d.Text[0].StartsWith("{\"thm\"", StringComparison.Ordinal))));
        string text = model.Write();
        File.WriteAllText(Export, newline ? $"{text}{{\"in\":{CountOf(text, "in") + 1},\"str\":{{\"pre\":0,\"str\":\"end\"}}}}\n" : text.TrimEnd('\n'));
        (int exit, _, JsonElement report) = Changed();
        Assert.Equal(FullCheck(Export), exit);
        Assert.NotEqual(0, exit);
        Assert.Contains(reason, Reason(report), StringComparison.Ordinal);
    }

    private static int CountOf(string text, string index)
        => text.Split('\n').Count(l => l.Contains($"\"{index}\":", StringComparison.Ordinal));

    [Fact]
    public void An_export_that_names_what_it_does_not_declare_gets_no_record()
    {
        // A term that no declaration has. The check does not mind it, with a record or without.
        ExportModel model = Begin();
        string text = File.ReadAllText(Export);
        int end = text.LastIndexOf("{\"thm\"", StringComparison.Ordinal);
        int terms = CountOf(text, "ie"), names = CountOf(text, "in");
        File.WriteAllText(Export, text[..end] + $"{{\"in\":{names + 1},\"str\":{{\"pre\":0,\"str\":\"nothing\"}}}}\n"
            + $"{{\"const\":{{\"name\":{names + 1},\"us\":[]}},\"ie\":{terms}}}\n" + text[end..]);
        Assert.Equal(0, FullCheck(Export));
        for (int i = 0; i < 2; i++)
        {
            (int exit, _, JsonElement report) = Changed();
            Assert.Equal(0, exit);
            Assert.Equal(i == 0, Reason(report) is null);
            Assert.False(report.GetProperty("recordWritten").GetBoolean());
            Assert.Contains("not declared before", report.GetProperty("recordNotWrittenBecause").GetString(), StringComparison.Ordinal);
            File.Delete(Record);
        }
    }

    [Fact]
    public void An_export_that_states_a_name_twice_gets_no_record()
    {
        ExportModel model = Gate();
        ExportModel.Node one = model.Declaration("t_none"), type = one["type"], proof = one["value"];
        for (int i = 0; i < 2; i++) proof = ExportModel.Apply(model.Lambda(type, ExportModel.Variable(0), model.Name("h")), proof);
        one["value"] = proof;
        model.Write(Export);
        (int exit, _, JsonElement report) = Changed();
        Assert.Equal(0, exit);
        Assert.Contains("states a name twice", report.GetProperty("recordNotWrittenBecause").GetString(), StringComparison.Ordinal);
        Assert.False(File.Exists(Record));
    }

    [Fact]
    public void What_a_new_record_takes_from_the_one_before_is_whole()
    {
        // Long enough for a large piece of a table to be copied without looking at it.
        ExportModel model = Gate();
        model.Pad(count: 3000);
        Begin(model);
        model.Rewrite("t_quot");
        Assert.True(Edited(model).Report.GetProperty("recordWritten").GetBoolean());
        AssertRecordIsAsNew();
        model.Rewrite("t_quot");
        Assert.Null(Reason(Edited(model).Report));
    }

    [Fact]
    public void A_line_that_no_declaration_needs_is_read_all_the_same()
    {
        Begin();
        string text = File.ReadAllText(Export);
        int end = text.LastIndexOf("{\"thm\"", StringComparison.Ordinal);
        int terms = text.Split('\n').Count(l => l.Contains("\"ie\":", StringComparison.Ordinal));
        File.WriteAllText(Export, text[..end] + $"{{\"bvar\":4294967295,\"ie\":{terms}}}\n" + text[end..]);
        int full = FullCheck(Export);
        Assert.NotEqual(0, full);
        Assert.Equal(full, Changed().Exit);
    }

    // ---- lines in no order or layout that an exporter writes -------------------------------

    public static TheoryData<string, string> OtherLayouts => new()
    {
        { "{\"in\":2,", "{ \"in\":2," },
        { "{\"bvar\":(\\d+),\"ie\":(\\d+)}", "{\"ie\":$2,\"bvar\":$1}" },
        { "}\n", "}\r\n" },
        { "}\n", "}\n\n" },
        { "\"pre\":0", "\"pre\":00" },
        { "\"str\":\"motive\"", "\"str\":\"\\u006dotive\"" },
    };

    [Theory]
    [MemberData(nameof(OtherLayouts))]
    public void Another_layout_is_checked_as_a_full_check_would(string from, string to)
    {
        ExportModel model = Begin();
        model.Rewrite("t_quot");
        model.Write(Export);
        string text = File.ReadAllText(Export);
        // The second line that has it, as the first may be the header.
        int first = text.IndexOf('\n', StringComparison.Ordinal) + 1;
        string other = new System.Text.RegularExpressions.Regex(from).Replace(text, to, 1, first);
        Assert.NotEqual(text, other);
        File.WriteAllText(Export, other);
        Assert.Equal(FullCheck(Export), Changed().Exit);
    }

    [Theory]
    [InlineData("no end")]
    [InlineData("a gap")]
    [InlineData("no declarations")]
    [InlineData("empty")]
    [InlineData("another header")]
    public void An_export_that_the_tables_do_not_hold_is_checked_in_full(string what)
    {
        Begin();
        string text = File.ReadAllText(Export);
        int lastTerm = text.Split('\n').Count(l => l.Contains("\"ie\":", StringComparison.Ordinal)) - 1;
        text = what switch
        {
            "no end" => text.TrimEnd('\n'),
            "a gap" => System.Text.RegularExpressions.Regex.Replace(text, $"(\"(?:ie|value|body|fn|arg|type)\":){lastTerm}\\b", $"${{1}}{lastTerm + 7}"),
            "no declarations" => text[..(text.IndexOf('\n', StringComparison.Ordinal) + 1)],
            "empty" => "",
            _ => text.Replace("\"githash\":\"", "\"githash\":\"0", StringComparison.Ordinal),
        };
        File.WriteAllText(Export, text);
        int full = FullCheck(Export);
        (int exit, _, JsonElement report) = Changed();
        Assert.Equal(full, exit);
        if (exit is 0 or 1) Assert.True(report.GetProperty("checkedWholeExport").GetBoolean());
    }

    // ---- the record ------------------------------------------------------------------------

    /// <summary>A broken export next to its good record, and what a run says after the record was changed.</summary>
    private (int Exit, JsonElement Report) WithRecord(byte[] record, bool broken)
    {
        File.WriteAllBytes(Record, record);
        (int exit, _, JsonElement report) = Changed();
        Assert.Equal(broken ? 1 : 0, exit);
        return (exit, report);
    }

    [Fact]
    public void No_byte_of_the_record_can_be_damaged_unnoticed()
    {
        ExportModel model = Begin();
        byte[] record = File.ReadAllBytes(Record);
        model.Rewrite("t_choice");
        model.Break("t_quot");
        model.Write(Export);
        for (int at = 0; at < record.Length; at += 1 + (record.Length / 400))
        {
            byte[] damaged = [.. record];
            damaged[at] ^= (byte)(1 << (at % 8));
            WithRecord(damaged, broken: true);
        }
        Assert.Null(Reason(WithRecord(record, broken: true).Report));
    }

    [Fact]
    public void A_record_that_is_cut_short_or_something_else_is_not_used()
    {
        ExportModel model = Begin();
        byte[] record = File.ReadAllBytes(Record);
        model.Rewrite("t_choice");
        model.Write(Export);
        byte[] export = File.ReadAllBytes(Export);
        foreach (byte[] other in (byte[][])[[], record[..7], record[..20], record[..(record.Length / 2)], record[..^1], [.. record, 0], export])
        {
            (_, JsonElement report) = WithRecord(other, broken: false);
            Assert.Contains(other.Length < 16 || other.AsSpan().StartsWith(record.AsSpan(0, 8)) ? "damaged" : "not a record", Reason(report), StringComparison.Ordinal);
            Assert.True(report.GetProperty("checkedWholeExport").GetBoolean());
            // The next run has a good one again.
            Assert.Null(Reason(Changed().Report));
        }
    }

    [Fact]
    public void A_run_that_was_interrupted_while_it_wrote_leaves_the_record_that_was_there()
    {
        ExportModel model = Begin();
        File.WriteAllText(Record + ".partial", "half of it");
        model.Rewrite("t_quot");
        (int exit, _, JsonElement report) = Edited(model);
        Assert.Equal(0, exit);
        Assert.Null(Reason(report));
        Assert.False(File.Exists(Record + ".partial"));
        Assert.Equal(0, Count(Changed().Report, "changed"));
    }

    [Fact]
    public void A_record_of_other_settings_or_another_build_is_not_used()
    {
        Begin();
        string? previous = Environment.GetEnvironmentVariable("DIESIS_CLCACHE");
        Environment.SetEnvironmentVariable("DIESIS_CLCACHE", "0");
        try { Assert.Contains("another build", Reason(Changed().Report), StringComparison.Ordinal); }
        finally { Environment.SetEnvironmentVariable("DIESIS_CLCACHE", previous); }
        // Now the record is of those settings.
        Assert.Contains("another build", Reason(Changed().Report), StringComparison.Ordinal);
        Assert.Contains(KernelIdentity.Value, ChangedRun.Kernel(), StringComparison.Ordinal);
    }

    [Theory]
    [InlineData("DIESIS_LIMIT", "3")]
    [InlineData("DIESIS_FUEL", "1000000000")]
    [InlineData("DIESIS_MEMORY_LIMIT_BYTES", "64000000000000")]
    public void A_run_that_is_limited_neither_uses_nor_writes_a_record(string setting, string value)
    {
        ExportModel model = Begin();
        byte[] record = File.ReadAllBytes(Record);
        model.Rewrite("t_quot");
        model.Write(Export);
        string? previous = Environment.GetEnvironmentVariable(setting);
        Environment.SetEnvironmentVariable(setting, value);
        try
        {
            int full = FullCheck(Export);
            (int exit, string output, JsonElement report) = Changed();
            Assert.Equal(full, exit);
            Assert.Contains($"{(setting == "DIESIS_FUEL" ? "a ceiling" : setting)} is set", output, StringComparison.Ordinal);
            if (exit == 0) Assert.False(report.GetProperty("recordWritten").GetBoolean());
        }
        finally { Environment.SetEnvironmentVariable(setting, previous); }
        Assert.Equal(record, File.ReadAllBytes(Record));
    }

    [Fact]
    public void A_record_that_cannot_be_written_does_not_change_the_verdict()
    {
        Gate().Write(Export);
        string nowhere = Path.Combine(_dir, "no such directory", "record");
        (int exit, string output, JsonElement report) = Changed("--record", nowhere);
        Assert.Equal(0, exit);
        Assert.False(report.GetProperty("recordWritten").GetBoolean());
        Assert.NotNull(report.GetProperty("recordNotWrittenBecause").GetString());
        Assert.Contains("Record     not written", output, StringComparison.Ordinal);
    }

    // ---- an export that changes while it is read -------------------------------------------

    // As a program would that knows nothing of the locks of .NET. Where the system enforces them, on
    // Windows, no file can change like this.
    private void Overwrite(string text)
    {
        try
        {
            using var stream = new FileStream(Export, FileMode.Open, FileAccess.Write, FileShare.ReadWrite);
            stream.Write(Encoding.UTF8.GetBytes(text));
            stream.SetLength(stream.Position);
        }
        catch (IOException) when (OperatingSystem.IsWindows()) { }
    }

    private (int Exit, string Out, JsonElement Report) WhileItChanges(string step, string text)
    {
        ChangedRun.BeforeStepForTesting = at =>
        {
            if (at != step) return;
            Overwrite(text);
            // Once. The run may begin again.
            ChangedRun.BeforeStepForTesting = null;
        };
        try { return Changed(); }
        finally
        {
            if (!OperatingSystem.IsWindows())
            {
                Assert.Null(ChangedRun.BeforeStepForTesting);
                Assert.Equal(text, File.ReadAllText(Export));
            }
            ChangedRun.BeforeStepForTesting = null;
        }
    }

    [Theory]
    [InlineData("compare", true)]
    [InlineData("check", true)]
    [InlineData("check", false)]
    [InlineData("record", true)]
    public void An_export_that_changes_during_a_run_is_not_vouched_for(string step, bool part)
    {
        ChangedRun.AnyPartForTesting = part;
        ExportModel model = Gate(), other = Gate();
        model.Rewrite("t_quot");
        other.Break("t_quot");
        string good = model.Write(), broken = other.Write();
        // Of one length, so that nothing but the bytes tells them apart.
        int length = Math.Max(good.Length, broken.Length);
        (good, broken) = (WithNameUpTo(length, good), WithNameUpTo(length, broken));

        // A good one becomes a broken one, and the other way round. A broken one gets no record.
        foreach (bool toBroken in step == "record" ? (bool[])[true] : [true, false])
        {
            ExportModel recorded = Gate();
            // So little is known that all of it is checked.
            if (!part) recorded.Declarations.RemoveRange(3, recorded.Declarations.Count - 3);
            Begin(recorded);
            File.WriteAllText(Export, toBroken ? good : broken);
            (int exit, _, JsonElement report) = WhileItChanges(step, toBroken ? broken : good);
            Assert.True(exit is 0 or 1);
            if (exit == 0 && step == "check" && !OperatingSystem.IsWindows())
                Assert.Contains("changed while it was read", Reason(report), StringComparison.Ordinal);
            File.WriteAllText(Export, broken);
            Assert.Equal(1, Changed().Exit);
            File.WriteAllText(Export, good);
            Assert.Equal(0, Changed().Exit);
        }
    }

    [Fact]
    public void An_export_from_a_pipe_is_checked_and_gets_no_record()
    {
        if (!OperatingSystem.IsLinux()) return;
        ExportModel broken = Gate();
        broken.Break("t_quot");
        foreach (ExportModel model in (ExportModel[])[Gate(), broken])
        {
            Assert.Equal(model == broken ? 1 : 0,
                ThroughAPipe(model, path => RunCli("--changed", path, "--record", Record, "--json", Json).Exit));
            Assert.Contains("read twice", Reason(Cli.Json(Json)), StringComparison.Ordinal);
            Assert.False(File.Exists(Record));
        }
    }

    [Fact]
    public void A_broken_export_from_a_pipe_is_rejected_on_any_number_of_threads()
    {
        if (!OperatingSystem.IsLinux()) return;
        ExportModel broken = Gate();
        broken.Break("t_quot");
        foreach (string jobs in (string[])["1", "3"])
        {
            Assert.Equal(CheckExport.ExitAccepted, ThroughAPipe(Gate(), path => RunCli("--check-export", path, "--jobs", jobs).Exit));
            Assert.Equal(CheckExport.ExitRejected, ThroughAPipe(broken, path => RunCli("--check-export", path, "--jobs", jobs).Exit));
        }
    }

    private static int ThroughAPipe(ExportModel model, Func<string, int> run)
    {
        byte[] text = Encoding.UTF8.GetBytes(model.Write());
        // This end stays open until the run is over, however soon the other one is closed.
        using var reader = new AnonymousPipeServerStream(PipeDirection.In);
        Task written = Task.Run(() =>
        {
            using var writer = new AnonymousPipeClientStream(PipeDirection.Out, reader.ClientSafePipeHandle);
            writer.Write(text);
        });
        int exit = run($"/proc/self/fd/{reader.SafePipeHandle.DangerousGetHandle()}");
        Assert.True(written.Wait(TimeSpan.FromMinutes(1)), "The export was not read to its end.");
        return exit;
    }

    // One more name before the last declaration, that makes the text as long as another one with such a name.
    private static string WithNameUpTo(int length, string text)
    {
        int names = CountOf(text, "in");
        int last = text.LastIndexOf('\n', text.Length - 2) + 1;
        return $"{text[..last]}{{\"in\":{names + 1},\"str\":{{\"pre\":0,\"str\":\"{new string('~', length + 1 - text.Length)}\"}}}}\n{text[last..]}";
    }

    [Fact]
    public void An_export_that_changes_after_the_first_check_gets_no_record()
    {
        Gate().Write(Export);
        string text = File.ReadAllText(Export).Replace("\"t_quot\"", "\"t_quit\"", StringComparison.Ordinal);
        (int exit, _, JsonElement report) = WhileItChanges("record", text);
        Assert.Equal(0, exit);
        if (OperatingSystem.IsWindows()) return;
        Assert.Contains("changed while it was read", report.GetProperty("recordNotWrittenBecause").GetString(), StringComparison.Ordinal);
        Assert.False(File.Exists(Record));
    }

    [Fact]
    public void A_first_line_that_changes_during_a_run_is_noticed()
    {
        ExportModel model = Gate();
        string header = model.Header;
        model.Header = header.Replace("{\"meta\":", "{ \"meta\":", StringComparison.Ordinal);
        Begin(model);
        model.Rewrite("t_quot");
        model.Write(Export);
        model.Header = header.Replace("{\"meta\":", "{\"meta\": ", StringComparison.Ordinal);
        Assert.Equal(0, WhileItChanges("compare", model.Write()).Exit);
        // The record is of the first line that is there now.
        Assert.Null(Reason(Changed().Report));
    }

    // ---- random edits ----------------------------------------------------------------------

    [Theory]
    [InlineData(1)]
    [InlineData(2)]
    [InlineData(3)]
    [InlineData(4)]
    public void After_any_edits_the_verdict_is_that_of_a_full_check(int seed)
    {
        var random = new Random(seed);
        ExportModel model = Gate();
        // Every other time long enough for the exports to have a common beginning.
        if (seed % 2 == 0) model.Pad(seed % 4 == 0 ? model.IndexOf("Nat") + 1 : 1);
        model.Write(Export);
        Changed();
        string accepted = File.ReadAllText(Export);
        int used = 0, left = 0;
        var verdicts = new int[4];
        for (int i = 0; i < 60; i++)
        {
            string what = "";
            for (int edits = random.Next(1, 4); edits > 0; edits--) what += RandomEdits.Edit(model, random) + "; ";
            model.Write(Export);
            int full = FullCheck(Export);
            ChangedRun.AnyPartForTesting = random.Next(8) != 0;
            (int exit, string output, JsonElement report) = Changed("--jobs", random.Next(2) == 0 ? "1" : "3");
            Assert.True(full == exit, $"seed {seed}, step {i}: {what} full {full}, with the record {exit}\n{output}");
            verdicts[exit]++;
            if (exit is 0 or 1 && Reason(report) is null)
            {
                used++;
                if (!report.GetProperty("checkedWholeExport").GetBoolean()) left++;
            }
            if (exit == 0)
            {
                accepted = File.ReadAllText(Export);
                if (File.Exists(Record) && report.GetProperty("recordWritten").GetBoolean()) AssertRecordIsAsNew();
            }
            // Mostly the mistake is taken back, and sometimes there is another one on top of it.
            else if (random.Next(4) != 0) model = ExportModel.Parse(accepted);
        }
        // The edits have to be of all kinds for this to say anything.
        Assert.True(verdicts[0] >= 10 && verdicts[1] >= 10 && used >= 30 && left >= 20,
            $"accepted, rejected, declined: {string.Join(", ", verdicts[..3])}; record used {used}, checks left out {left}");
    }

    // The record that was carried on from an earlier one says what one of a first run says.
    private void AssertRecordIsAsNew()
    {
        string other = Record + ".new";
        File.Delete(other);
        Assert.Equal(0, RunCli("--changed", Export, "--record", other).Exit);
        string kernel = KernelOfRecords();
        using CheckRecord carried = CheckRecord.Open(Record, kernel), fresh = CheckRecord.Open(other, kernel);
        Assert.Equal(fresh.ExportLength, carried.ExportLength);
        Assert.Equal(fresh.Header, carried.Header);
        Assert.Equal(fresh.ExportDigests, carried.ExportDigests);
        Assert.Equal(fresh.KnownNames, carried.KnownNames);
        static T[] All<T>(CheckRecord.Column<T> column) where T : unmanaged => column.Part(0, column.Count, 1);
        Assert.Equal(All(fresh.NamePrefix), All(carried.NamePrefix));
        Assert.Equal(All(fresh.NameEnd), All(carried.NameEnd));
        Assert.Equal(All(fresh.Text), All(carried.Text));
        Assert.Equal(All(fresh.LevelKind), All(carried.LevelKind));
        Assert.Equal(All(fresh.LevelA), All(carried.LevelA));
        Assert.Equal(All(fresh.LevelB), All(carried.LevelB));
        Assert.Equal(All(fresh.TermKind), All(carried.TermKind));
        Assert.Equal(All(fresh.TermA), All(carried.TermA));
        Assert.Equal(All(fresh.TermB), All(carried.TermB));
        Assert.Equal(All(fresh.Further), All(carried.Further));
        Assert.Equal(All(fresh.Declarations), All(carried.Declarations));
        Assert.Equal(All(fresh.Numbers), All(carried.Numbers));
        Assert.Equal(All(fresh.Skeleton).Select(s => fresh.Skeletons.Text((int)s)), All(carried.Skeleton).Select(s => carried.Skeletons.Text((int)s)));
    }

    // ---- the command line ------------------------------------------------------------------

    [Theory]
    [InlineData]
    [InlineData("--record")]
    [InlineData("x", "--record")]
    [InlineData("x", "--record", "x")]
    [InlineData("x", "--json", "x")]
    [InlineData("x", "--json", "x.checked")]
    [InlineData("x", "--jobs", "0")]
    [InlineData("x", "--list", "0")]
    [InlineData("x", "--list", "-1")]
    [InlineData("x", "--other", "1")]
    public void A_wrong_command_line_is_a_usage_error(params string[] args)
    {
        (int exit, _, string error) = RunCli(["--changed", .. args]);
        Assert.Equal(CheckExport.ExitUsage, exit);
        Assert.Contains("usage: ", error, StringComparison.Ordinal);
        Assert.Contains("--changed", error, StringComparison.Ordinal);
    }

    [Fact]
    public void No_export_is_no_verdict()
    {
        Assert.Equal(CheckExport.ExitNoInput, RunCli("--changed", Export).Exit);
    }
}

public sealed class ChangedClassicTests(ValueKernelClassGuard guard) : ChangedTestsBase(guard)
{
    protected override bool UseValueChecker => false;
}

public sealed class ChangedValueTests(ValueKernelClassGuard guard) : ChangedTestsBase(guard)
{
    protected override bool UseValueChecker => true;
}
