// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Text.Json;
using System.Text.Json.Nodes;
using Diesis.Cli;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// <c>--compare</c> on the exports of two versions of a small library, and on edited copies. The
/// old export is never checked, so an edit there needs no valid proof.
/// </summary>
public abstract class CompareTestsBase(ValueKernelClassGuard guard) : DualKernelTestBase(guard)
{
    private const string Standard = "propext,Quot.sound,Classical.choice";

    private readonly string _dir = Directory.CreateTempSubdirectory("diesis-compare-").FullName;

    protected override void DisposeCore() => Directory.Delete(_dir, recursive: true);

    private static string Before => CompareFixtures.Before;
    private static string After => CompareFixtures.After;
    private string JsonPath => Path.Combine(_dir, "report.json");

    private (int Exit, string Out, string Err) RunCli(params string[] args) => Cli.RunWithKernel(UseValueChecker, args);

    private (int Exit, string Out, JsonElement Report) Compare(string old, string @new, params string[] options)
    {
        (int exit, string output, _) = RunCli(["--compare", old, @new, .. options, "--json", JsonPath]);
        return (exit, output, Cli.Json(JsonPath));
    }

    private static string[] Lost(JsonElement report)
        => [.. report.GetProperty("lost").EnumerateArray().Select(l => l.GetProperty("name").GetString()!)];

    private static JsonElement Entry(JsonElement report, string list, string name)
        => report.GetProperty(list).EnumerateArray().Single(l => l.GetProperty("name").GetString() == name);

    private static int CountOf(JsonElement report, string name) => report.GetProperty("counts").GetProperty(name).GetInt32();

    private static void AssertRefused(int exit, string output, JsonElement report)
    {
        Assert.Equal(CheckExport.ExitRefused, exit);
        Assert.StartsWith("VERDICT   refused: ", Cli.LastLine(output), StringComparison.Ordinal);
        Assert.DoesNotContain("\nVERDICT   accepted", output, StringComparison.Ordinal);
        Assert.Equal("refused", report.GetProperty("verdict").GetString());
        Assert.Equal(3, report.GetProperty("exitCode").GetInt32());
    }

    private static void AssertAccepted(int exit, string output, JsonElement report)
    {
        Assert.Equal(0, exit);
        Assert.StartsWith("VERDICT   accepted: every declaration was checked, and the ", Cli.LastLine(output), StringComparison.Ordinal);
        Assert.Equal("accepted", report.GetProperty("verdict").GetString());
        Assert.Equal("accepted", report.GetProperty("reason").GetString());
        Assert.Empty(Lost(report));
    }

    // ---- the whole report ------------------------------------------------------------------------

    [Fact]
    public void The_report_says_what_changed_and_why()
    {
        (int exit, string output, _) = RunCli("--compare", Before, After);

        Assert.Equal(3, exit);
        string expected = $"""
            Checking {After} against {Before}
            Kernel     accepted the new export: 98 declarations checked, 1 axiom among them
            Compared   15 theorems of {Before}; 1 private or generated helper left out

            CHANGED    definition Sorted says something else
                         value
                           before  fun l => List.Pairwise (fun a b => a ≤ b) l
                           after   fun l => List.Pairwise (fun a b => a ≤ b ∨ b ≤ a) l
                         the kernel does not find the two equal by definition
                         under 1 theorem: sort_sorted
            LOST       theorem sort_sorted reads the same and means something else (because of Sorted)
            LOST       theorem sort_nil now also rests on sorryAx (an unfinished proof)
            LOST       theorem sort_singleton is not in the new export, where sort_single states the same

            Rewritten  1 declaration the kernel proved equal to the old by definition: twice
            Finished   1 theorem no longer resting on sorryAx: todo
            Gone       3 lemmas the old proofs used, not compared: Eq.subst, heq_of_eq, Nat.le_trans
            Kept       12 of 15 theorems

            VERDICT   refused: the kernel accepted the new export, and 3 of 15 theorems did not keep their meaning and axioms

            """.ReplaceLineEndings("\n");
        Assert.Equal(expected, output);
    }

    [Fact]
    public void The_JSON_report_carries_the_same_findings_and_names_both_files_and_the_build()
    {
        (int exit, string output, JsonElement report) = Compare(Before, After);

        AssertRefused(exit, output, report);
        Assert.Equal("diesis-compare-report-1", report.GetProperty("schema").GetString());
        Assert.Equal("comparison-refused", report.GetProperty("reason").GetString());
        Assert.True(report.GetProperty("compared").GetBoolean());
        Assert.Equal(KernelIdentity.Value, report.GetProperty("kernel").GetString());
        Assert.Equal(FileDigest.Of(Before).ToHex(), report.GetProperty("old").GetProperty("sha256").GetString());
        Assert.Equal(FileDigest.Of(After).ToHex(), report.GetProperty("new").GetProperty("sha256").GetString());
        Assert.Equal(["sort_sorted", "sort_nil", "sort_singleton"], Lost(report));
        Assert.Equal(["Sorted"], Cli.Strings(Entry(report, "lost", "sort_sorted").GetProperty("causes")));
        Assert.Equal(["sorryAx"], Cli.Strings(Entry(report, "lost", "sort_nil").GetProperty("axioms")));
        Assert.Equal(["sort_sorted"], Cli.Strings(Entry(report, "changed", "Sorted").GetProperty("affected")));
        Assert.Equal(["twice"], Cli.Strings(report.GetProperty("rewritten")));
        Assert.Equal(15, CountOf(report, "compared"));
        Assert.Equal(12, CountOf(report, "kept"));
        Assert.Equal(3, CountOf(report, "lost"));
    }

    [Fact]
    public void A_check_on_several_threads_gives_the_same_report()
    {
        (int one, string first, _) = RunCli("--compare", Before, After);
        (int four, string second, _) = RunCli("--compare", Before, After, "--jobs", "4");

        Assert.Equal(one, four);
        Assert.Equal(first, second);
    }

    // ---- what is the same ---------------------------------------------------------------------------

    [Fact]
    public void An_export_compared_with_itself_is_accepted_and_says_what_is_unfinished()
    {
        (int exit, string output, JsonElement report) = Compare(Before, Before, "--all-theorems");

        AssertAccepted(exit, output, report);
        Assert.Equal(CountOf(report, "compared"), CountOf(report, "kept"));
        Assert.Equal(0, CountOf(report, "changedDeclarations"));
        Assert.Contains("Unfinished 1 theorem resting on sorryAx in both exports: todo", output, StringComparison.Ordinal);
    }

    [Fact]
    public void The_order_and_the_numbering_of_an_export_do_not_matter()
    {
        (int exit, string output, JsonElement report) = Compare(
            ExportText.FixturePath("gate-a.ndjson"), ExportText.FixturePath("gate-b.ndjson"), "--all-theorems");

        AssertAccepted(exit, output, report);
        Assert.Equal(0, CountOf(report, "rewrittenDeclarations"));
    }

    [Fact]
    public void Other_names_for_binders_and_universes_are_no_change()
    {
        (int exit, string output, JsonElement report) = Compare(Before, After, "--target", "twice_id");

        AssertAccepted(exit, output, report);
    }

    // ---- the kernel's part ----------------------------------------------------------------------------

    [Fact]
    public void A_definition_the_kernel_could_not_compare_in_the_steps_given_counts_as_changed()
    {
        (int exit, string output, JsonElement report) = Compare(Before, After, "--target", "twice_id", "--steps", "1");

        AssertRefused(exit, output, report);
        Assert.Equal(["twice_id"], Lost(report));
        Assert.Contains("did not settle whether the two are equal by definition within 1 step (--steps)", output, StringComparison.Ordinal);
    }

    [Fact]
    public void A_statement_written_another_way_is_kept_when_the_kernel_proves_it_equal()
    {
        // The old statement becomes (fun _ : Prop => S) True, which reduces to S.
        ExportText old = ExportText.Load(Before);
        (string kind, JsonObject body) = old.Declaration("sort_nil");
        int proposition = old.AddExpr(new JsonObject { ["sort"] = 0 });
        int function = old.AddExpr(new JsonObject
        {
            ["lam"] = new JsonObject
            {
                ["binderInfo"] = "default", ["name"] = 0, ["type"] = proposition, ["body"] = body["type"]!.GetValue<int>(),
            },
        });
        int truth = old.AddExpr(new JsonObject { ["const"] = new JsonObject { ["name"] = old.Name("Nat.le"), ["us"] = new JsonArray() } });
        int zero = old.AddExpr(new JsonObject { ["natVal"] = "0" });
        truth = old.AddExpr(App(old.AddExpr(App(truth, zero)), zero));
        body["type"] = old.AddExpr(App(function, truth));
        old.RemoveDeclaration("sort_nil");
        old.Add(kind, body);

        (int exit, string output, JsonElement report) = Compare(old.Write(_dir, "old.ndjson"), Before, "--target", "sort_nil");

        AssertAccepted(exit, output, report);
        Assert.Equal(["sort_nil"], Cli.Strings(report.GetProperty("rewritten")));
    }

    private static JsonObject App(int fn, int arg) => new() { ["app"] = new JsonObject { ["fn"] = fn, ["arg"] = arg } };

    // ---- what is not the same ----------------------------------------------------------------------------

    /// <summary>
    /// Changes every declaration of the old export in turn. The theorems lost must be exactly the
    /// ones whose statement, or an axiom they rest on, leads to it: found here by a separate walk
    /// over the JSON.
    /// </summary>
    [Fact]
    public void Every_change_is_noticed_by_exactly_the_theorems_that_rest_on_it()
    {
        ExportText original = ExportText.Load(Before);
        var graph = new MeaningGraph(original);
        int tried = 0;
        foreach (string name in graph.Declared)
        {
            ExportText old = original.Copy();
            (string kind, JsonObject body) = old.Declaration(name);
            if (kind == "quot") continue;
            // A constant that neither export declares, so that the kernel has nothing to compare.
            int stranger = old.AddExpr(new JsonObject { ["const"] = new JsonObject { ["name"] = old.AddName("stranger"), ["us"] = new JsonArray() } });
            if (kind == "inductive")
            {
                JsonObject type = body["types"]!.AsArray()[0]!.AsObject();
                type["numNested"] = type["numNested"]!.GetValue<int>() + 1;
            }
            else
            {
                body[kind is "def" or "opaque" ? "value" : "type"] = stranger;
            }
            old.RemoveDeclaration(name);
            old.Add(kind, body);

            (int exit, string output, JsonElement report) = Compare(old.Write(_dir, "old.ndjson"), Before, "--all-theorems", "--list", "all");

            string[] expected = [.. graph.TheoremsOver(name).OrderBy(n => n, StringComparer.Ordinal)];
            Assert.Equal(expected, Lost(report).OrderBy(n => n, StringComparer.Ordinal));
            if (expected.Length > 0) AssertRefused(exit, output, report);
            tried++;
        }
        Assert.True(tried > 50, $"only {tried} declarations were changed");
    }

    /// <summary>Which declarations a statement leads to, read straight off the records.</summary>
    private sealed class MeaningGraph
    {
        private readonly Dictionary<int, JsonObject> _terms = [];
        private readonly Dictionary<int, string> _owner = [];
        private readonly Dictionary<string, (string Kind, JsonObject Body)> _declarations = [];
        private readonly ExportText _text;

        public MeaningGraph(ExportText text)
        {
            _text = text;
            var dotted = new Dictionary<int, string> { [0] = "" };
            foreach (JsonObject o in text.Lines.Select(l => JsonNode.Parse(l)!.AsObject()))
            {
                if (o["in"] is { } index)
                {
                    JsonObject part = (o["str"] ?? o["num"])!.AsObject();
                    string prefix = dotted[part["pre"]!.GetValue<int>()];
                    dotted[index.GetValue<int>()] = (prefix.Length == 0 ? "" : prefix + ".") + (part["str"] ?? part["i"])!;
                }
                if (o["ie"] is { } term) _terms[term.GetValue<int>()] = o;
                foreach (string kind in (string[])["def", "thm", "axiom", "opaque", "quot"])
                {
                    if (o[kind] is not JsonObject body) continue;
                    int id = body["name"]!.GetValue<int>();
                    _declarations[dotted[id]] = (kind, body);
                    _owner[id] = dotted[id];
                }
                if (o["inductive"] is JsonObject family)
                {
                    string first = dotted[family["types"]!.AsArray()[0]!["name"]!.GetValue<int>()];
                    _declarations[first] = ("inductive", family);
                    foreach (string part in (string[])["types", "ctors", "recs"])
                        foreach (JsonNode? member in family[part]!.AsArray()) _owner[member!["name"]!.GetValue<int>()] = first;
                }
            }
        }

        public IEnumerable<string> Declared => _declarations.Keys;

        public IEnumerable<string> TheoremsOver(string changed)
            => _declarations.Where(d => d.Value.Kind == "thm" && (Reach(d.Key, proofs: false).Contains(changed)
                    || Reach(d.Key, proofs: true).Any(a => _declarations[a].Kind == "axiom" && Reach(a, proofs: false).Contains(changed))))
                .Select(d => d.Key);

        private HashSet<string> Reach(string from, bool proofs)
        {
            var seen = new HashSet<string> { from };
            var queue = new Queue<string>([from]);
            while (queue.TryDequeue(out string? at))
                foreach (string next in Uses(at, proofs))
                    if (seen.Add(next)) queue.Enqueue(next);
            return seen;
        }

        private readonly Dictionary<(string, bool), HashSet<string>> _uses = [];

        private HashSet<string> Uses(string name, bool proofs)
        {
            if (_uses.TryGetValue((name, proofs), out HashSet<string>? known)) return known;
            var found = new HashSet<string>();
            var seen = new HashSet<int>();
            (string kind, JsonObject body) = _declarations[name];
            void Constant(int id) => found.Add(_owner[id]);
            void Term(int id)
            {
                if (!seen.Add(id)) return;
                JsonObject o = _terms[id];
                if (o["const"] is JsonObject c) Constant(c["name"]!.GetValue<int>());
                if (o["proj"] is JsonObject p) Constant(p["typeName"]!.GetValue<int>());
                if (o["natVal"] is not null) Constant(_text.Name("Nat"));
                if (o["strVal"] is not null) throw new InvalidOperationException("The fixture has no string.");
                foreach (string node in (string[])["app", "lam", "forallE", "letE", "proj"])
                    if (o[node] is JsonObject parts)
                        foreach (string child in (string[])["fn", "arg", "type", "value", "body", "struct"])
                            if (parts[child] is JsonValue v) Term(v.GetValue<int>());
            }
            switch (kind)
            {
                case "def" or "opaque":
                    Term(body["type"]!.GetValue<int>());
                    Term(body["value"]!.GetValue<int>());
                    break;
                case "inductive":
                    foreach (string part in (string[])["types", "ctors", "recs"])
                        foreach (JsonNode? member in body[part]!.AsArray())
                        {
                            Term(member!["type"]!.GetValue<int>());
                            if (member["rules"] is JsonArray rules)
                                foreach (JsonNode? rule in rules) Term(rule!["rhs"]!.GetValue<int>());
                        }
                    break;
                default:
                    Term(body["type"]!.GetValue<int>());
                    if (kind == "thm" && proofs) Term(body["value"]!.GetValue<int>());
                    break;
            }
            return _uses[(name, proofs)] = found;
        }
    }

    [Fact]
    public void A_theorem_that_became_an_axiom_is_lost()
    {
        ExportText @new = ExportText.Load(Before);
        (_, JsonObject body) = @new.Declaration("sort_nil");
        @new.SetDeclaration("sort_nil", "axiom", new JsonObject
        {
            ["name"] = body["name"]!.DeepClone(), ["levelParams"] = new JsonArray(), ["type"] = body["type"]!.DeepClone(), ["isUnsafe"] = false,
        });

        (int exit, string output, JsonElement report) = Compare(Before, @new.Write(_dir, "new.ndjson"));

        AssertRefused(exit, output, report);
        Assert.Equal(["sort_nil"], Lost(report));
        Assert.Contains("LOST       theorem sort_nil was a theorem and is now an axiom; now also rests on sort_nil (a theorem before)",
            output, StringComparison.Ordinal);
    }

    [Fact]
    public void A_changed_inductive_type_is_described_by_its_constructors()
    {
        ExportText old = ExportText.Load(After);
        (string kind, JsonObject body) = old.Declaration("Or");
        JsonArray ctors = body["ctors"]!.AsArray();
        ctors[0]!["name"] = old.AddName("Or.left");
        body["types"]!.AsArray()[0]!["ctors"]![0] = ctors[0]!["name"]!.DeepClone();
        ctors[1]!["type"] = ctors[0]!["type"]!.DeepClone();
        old.RemoveDeclaration("Or");
        old.Add(kind, body);

        (int exit, string output, JsonElement report) = Compare(old.Write(_dir, "old.ndjson"), After, "--target", "sort_sorted");

        AssertRefused(exit, output, report);
        Assert.Contains("CHANGED    inductive type Or says something else", output, StringComparison.Ordinal);
        Assert.Contains("constructor «Or.left» is gone", output, StringComparison.Ordinal);
        Assert.Contains("constructor Or.inl is new: ∀ {a : Prop} {b : Prop}, a → a ∨ b", output, StringComparison.Ordinal);
        Assert.Contains("before  ∀ {a : Prop} {b : Prop}, a → a ∨ b\n", output, StringComparison.Ordinal);
        Assert.Contains("after   ∀ {a : Prop} {b : Prop}, b → a ∨ b\n", output, StringComparison.Ordinal);
        Assert.Contains("(because of Or", output, StringComparison.Ordinal);
    }

    [Fact]
    public void A_recursor_that_reduces_to_something_else_is_a_change_of_its_type()
    {
        ExportText old = ExportText.Load(Before);
        (string kind, JsonObject body) = old.Declaration("List");
        JsonArray rules = body["recs"]!.AsArray()[0]!["rules"]!.AsArray();
        rules[1]!["rhs"] = rules[0]!["rhs"]!.DeepClone();
        old.RemoveDeclaration("List");
        old.Add(kind, body);

        (int exit, string output, JsonElement report) = Compare(old.Write(_dir, "old.ndjson"), Before, "--target", "sort_nil");

        AssertRefused(exit, output, report);
        Assert.Contains("recursor List.rec reduces to something else", output, StringComparison.Ordinal);
    }

    // ---- axioms ------------------------------------------------------------------------------------------

    /// <summary>
    /// Two exports with a theorem whose proof takes an axiom and does nothing with it, so that
    /// the axiom's statement can differ while both files are valid.
    /// </summary>
    private string WithAxiom(string file, string axiom, string statementOf)
    {
        ExportText text = ExportText.Load(ExportText.FixturePath("gate-a.ndjson"));
        if (axiom == "propext") text.RemoveDeclaration("t_propext");
        else text.RemoveDeclaration("t_myax");
        int statement = text.Declaration(statementOf).Body["type"]!.GetValue<int>();
        (string kind, JsonObject body) = text.Declaration(axiom);
        body["type"] = statement;
        text.RemoveDeclaration(axiom);
        text.Add(kind, body);

        (kind, JsonObject theorem) = text.Declaration("t_none");
        int function = text.AddExpr(new JsonObject
        {
            ["lam"] = new JsonObject
            {
                ["binderInfo"] = "default", ["name"] = 0, ["type"] = statement, ["body"] = theorem["value"]!.GetValue<int>(),
            },
        });
        int use = text.AddExpr(new JsonObject { ["const"] = new JsonObject { ["name"] = text.Name(axiom), ["us"] = new JsonArray() } });
        theorem["value"] = text.AddExpr(App(function, use));
        text.RemoveDeclaration("t_none");
        text.Add(kind, theorem);
        return text.Write(_dir, file);
    }

    [Fact]
    public void An_axiom_of_the_same_name_that_says_something_else_is_a_new_axiom()
    {
        string old = WithAxiom("old.ndjson", "myAx", "t_wrap"), @new = WithAxiom("new.ndjson", "myAx", "t_none");

        (int same, string first, JsonElement kept) = Compare(@new, @new, "--target", "t_none");
        AssertAccepted(same, first, kept);

        (int exit, string output, JsonElement report) = Compare(old, @new, "--target", "t_none");
        AssertRefused(exit, output, report);
        Assert.Contains("LOST       theorem t_none now also rests on myAx (an axiom that says something else now)", output, StringComparison.Ordinal);
    }

    [Fact]
    public void An_allowed_axiom_must_have_the_statement_it_is_known_for()
    {
        string file = WithAxiom("file.ndjson", "propext", "t_none");

        (int exit, string output, JsonElement report) = Compare(file, file, "--target", "t_none", "--allow-axioms", Standard);

        AssertRefused(exit, output, report);
        Assert.Contains("REFUSED    the axiom propext is allowed by name, but its statement ", output, StringComparison.Ordinal);
        Assert.Contains("rests on axioms not allowed: propext", output, StringComparison.Ordinal);
    }

    [Fact]
    public void The_allowed_axioms_are_the_gates_and_bound_what_every_target_rests_on()
    {
        string gate = ExportText.FixturePath("gate-a.ndjson");
        string[] targets = ["--target", "t_propext", "--target", "t_choice", "--target", "t_quot"];

        (int exit, string output, JsonElement report) = Compare(gate, gate, [.. targets, "--allow-axioms", Standard]);
        AssertAccepted(exit, output, report);

        // Resting on it before is no excuse once the axioms are named.
        (exit, output, report) = Compare(gate, gate, [.. targets, "--target", "t_myax", "--allow-axioms", Standard]);
        AssertRefused(exit, output, report);
        Assert.Equal(["t_myax"], Lost(report));

        RunCli("--check-export", gate, "--target", "myAx", "--expect-kind", "myAx=axiom", "--json", JsonPath);
        string pin = Cli.Target(Cli.Json(JsonPath), "myAx").GetProperty("statement").GetString()!;
        (exit, output, report) = Compare(gate, gate, "--target", "t_myax", "--allow-axioms", "myAx=" + pin);
        AssertAccepted(exit, output, report);
    }

    [Fact]
    public void An_unfinished_proof_is_refused_once_the_axioms_are_named()
    {
        (int exit, string output, JsonElement report) = Compare(Before, Before, "--target", "todo", "--allow-axioms", Standard);
        AssertRefused(exit, output, report);
        Assert.Contains("rests on axioms not allowed: sorryAx (an unfinished proof)", output, StringComparison.Ordinal);

        (exit, output, report) = Compare(Before, After, "--target", "todo", "--allow-axioms", Standard);
        AssertAccepted(exit, output, report);
        Assert.Equal(["todo"], Cli.Strings(report.GetProperty("finished")));
    }

    // ---- what is compared -----------------------------------------------------------------------------------

    [Fact]
    public void Every_theorem_counts_when_asked_even_a_lemma_of_an_old_proof()
    {
        (int exit, string output, JsonElement report) = Compare(Before, After, "--all-theorems", "--list", "all");

        AssertRefused(exit, output, report);
        Assert.Contains("Nat.le_trans", Lost(report));
        Assert.Equal(0, CountOf(report, "goneLemmas"));
        Assert.Equal(0, CountOf(report, "helpersLeftOut"));
        Assert.True(CountOf(report, "compared") > 15);
    }

    [Fact]
    public void A_missing_theorem_that_only_a_definition_used_is_lost_and_no_lemma()
    {
        ExportText old = ExportText.Load(Before), @new = ExportText.Load(Before);
        (string kind, JsonObject body) = old.Declaration("Sorted");
        int name = old.AddName("api");
        body["name"] = name;
        body["all"] = new JsonArray(name);
        body["type"] = old.Declaration("sort_nil").Body["type"]!.DeepClone();
        body["value"] = old.AddExpr(new JsonObject { ["const"] = new JsonObject { ["name"] = old.Name("sort_nil"), ["us"] = new JsonArray() } });
        old.Add(kind, body);
        @new.RemoveDeclaration("sort_nil");

        (int exit, string output, JsonElement report) = Compare(old.Write(_dir, "old.ndjson"), @new.Write(_dir, "new.ndjson"));

        AssertRefused(exit, output, report);
        Assert.Equal(["sort_nil"], Lost(report));
        Assert.Equal(0, CountOf(report, "goneLemmas"));
    }

    [Fact]
    public void An_old_definition_that_names_itself_is_never_equal_to_the_new_one()
    {
        // Read in the new export, the name would mean the new definition and be equal to it.
        ExportText old = ExportText.Load(Before);
        (string kind, JsonObject body) = old.Declaration("Sorted");
        body["value"] = old.AddExpr(new JsonObject { ["const"] = new JsonObject { ["name"] = old.Name("Sorted"), ["us"] = new JsonArray() } });
        old.RemoveDeclaration("Sorted");
        old.Add(kind, body);

        (int exit, string output, JsonElement report) = Compare(old.Write(_dir, "old.ndjson"), Before);

        AssertRefused(exit, output, report);
        Assert.Equal(["sort_sorted"], Lost(report));
        Assert.Equal(0, CountOf(report, "rewrittenDeclarations"));
    }

    [Fact]
    public void A_target_the_old_export_does_not_declare_is_refused()
    {
        (int exit, string output, JsonElement report) = Compare(Before, After, "--target", "sort_single");

        AssertRefused(exit, output, report);
        Assert.Contains("REFUSED    sort_single is not declared in the old export", output, StringComparison.Ordinal);
        Assert.Single(report.GetProperty("failures").EnumerateArray());
    }

    [Fact]
    public void A_target_need_not_be_a_theorem()
    {
        (int exit, string output, JsonElement report) = Compare(Before, After, "--target", "sort", "--target", "Sorted");

        AssertRefused(exit, output, report);
        Assert.Equal(["Sorted"], Lost(report));
        Assert.Contains("1 of 2 targets", output, StringComparison.Ordinal);
    }

    [Fact]
    public void An_old_export_without_a_theorem_is_refused()
    {
        string header = Path.Combine(_dir, "empty.ndjson");
        File.WriteAllText(header, ProfileFixtures.Header + "\n");

        (int exit, string output, JsonElement report) = Compare(header, After);

        AssertRefused(exit, output, report);
        Assert.Contains("the old export has no theorem to compare", output, StringComparison.Ordinal);
    }

    // ---- the kernel's verdict comes first ----------------------------------------------------------------------

    [Fact]
    public void A_rejected_export_is_not_compared_and_ends_as_the_plain_check_does()
    {
        ExportText bad = ExportText.Load(Before);
        (string kind, JsonObject body) = bad.Declaration("sort_nil");
        body["value"] = bad.Declaration("sort_singleton").Body["value"]!.DeepClone();
        bad.RemoveDeclaration("sort_nil");
        bad.Add(kind, body);
        string path = bad.Write(_dir, "bad.ndjson");

        (int plain, string check, _) = RunCli("--check-export", path);
        (int exit, string output, JsonElement report) = Compare(Before, path);

        Assert.Equal(1, plain);
        Assert.Equal(1, exit);
        Assert.Equal(Cli.LastLine(check), Cli.LastLine(output));
        Assert.StartsWith("VERDICT   rejected", Cli.LastLine(output), StringComparison.Ordinal);
        Assert.DoesNotContain("Compared", output, StringComparison.Ordinal);
        Assert.Equal("rejected", report.GetProperty("verdict").GetString());
        Assert.False(report.GetProperty("compared").GetBoolean());
    }

    [Fact]
    public void An_export_that_is_not_well_formed_is_rejected_as_the_plain_check_rejects_it()
    {
        ExportText bad = ExportText.Load(Before);
        (string kind, JsonObject body) = bad.Declaration("sort_nil");
        body["value"] = 9_999_999;
        bad.SetDeclaration("sort_nil", kind, body);
        string path = bad.Write(_dir, "bad.ndjson");

        (int plain, string check, _) = RunCli("--check-export", path);
        (int exit, string output, JsonElement report) = Compare(Before, path);

        Assert.Equal(1, plain);
        Assert.Equal(1, exit);
        Assert.StartsWith("REJECTED  ", Cli.LastLine(output), StringComparison.Ordinal);
        Assert.Equal(Cli.LastLine(check), Cli.LastLine(output));
        Assert.False(report.GetProperty("compared").GetBoolean());
    }

    [Fact]
    public void A_declined_export_is_not_compared()
    {
        string? before = Environment.GetEnvironmentVariable("DIESIS_FUEL");
        Environment.SetEnvironmentVariable("DIESIS_FUEL", "1");
        try
        {
            (int exit, string output, JsonElement report) = Compare(Before, Before);

            Assert.Equal(2, exit);
            Assert.StartsWith("VERDICT   declined", Cli.LastLine(output), StringComparison.Ordinal);
            Assert.False(report.GetProperty("compared").GetBoolean());
        }
        finally
        {
            Environment.SetEnvironmentVariable("DIESIS_FUEL", before);
        }
    }

    [Fact]
    public void A_memory_limit_ends_the_run_without_a_verdict()
    {
        (int exit, string output, JsonElement report) = Compare(Before, After, "--memory-limit", "1");

        Assert.Equal(ResourceGuard.ResourceLimitExitCode, exit);
        Assert.DoesNotContain("VERDICT", output, StringComparison.Ordinal);
        Assert.Equal("resource-limit", report.GetProperty("verdict").GetString());
    }

    // ---- an old export that cannot be used -----------------------------------------------------------------------

    [Fact]
    public void An_old_export_that_is_no_export_is_refused_and_never_called_a_verdict_on_the_new_one()
    {
        string broken = Path.Combine(_dir, "broken.ndjson");
        File.WriteAllText(broken, "{\"not\": \"an export\u001b[2J\"}\n");

        (int exit, string output, JsonElement report) = Compare(broken, After);

        Assert.Equal(3, exit);
        Assert.StartsWith("REFUSED   ", Cli.LastLine(output), StringComparison.Ordinal);
        Assert.DoesNotContain("VERDICT", output, StringComparison.Ordinal);
        Assert.DoesNotContain('\u001b', output);
        Assert.Equal("baseline-refused", report.GetProperty("reason").GetString());
    }

    [Fact]
    public void An_old_export_that_declares_a_name_twice_is_refused()
    {
        ExportText old = ExportText.Load(Before);
        (string kind, JsonObject body) = old.Declaration("sort_nil");
        old.Add(kind, body);

        (int exit, string output, JsonElement report) = Compare(old.Write(_dir, "old.ndjson"), After);

        Assert.Equal(3, exit);
        Assert.Contains("sort_nil", output, StringComparison.Ordinal);
        Assert.Equal("baseline-refused", report.GetProperty("reason").GetString());
    }

    [Fact]
    public void A_missing_file_is_no_input_on_either_side()
    {
        string missing = Path.Combine(_dir, "missing.ndjson");
        Assert.Equal(66, Compare(missing, After).Exit);
        Assert.Equal(66, Compare(Before, missing).Exit);
    }

    [Fact]
    public void An_old_export_that_goes_away_during_the_check_leaves_no_verdict_behind()
    {
        string old = Path.Combine(_dir, "old.ndjson");
        File.Copy(Before, old);
        CheckExport.BeforeDeclarationForTesting = _ => File.Delete(old);
        try
        {
            (int exit, string output, JsonElement report) = Compare(old, After);

            Assert.Equal(66, exit);
            Assert.DoesNotContain("VERDICT", output, StringComparison.Ordinal);
            Assert.Equal("no-input", report.GetProperty("verdict").GetString());
        }
        finally
        {
            CheckExport.BeforeDeclarationForTesting = null;
        }
        Assert.Null(CheckExport.WhenAccepted);
    }

    [Fact]
    public void A_report_that_cannot_be_written_leaves_no_verdict()
    {
        (int exit, string output, _) = RunCli("--compare", Before, Before, "--json", Path.Combine(_dir, "no", "such", "directory.json"));

        Assert.Equal(66, exit);
        Assert.DoesNotContain("VERDICT", output, StringComparison.Ordinal);
    }

    // ---- hostile text and size -------------------------------------------------------------------------------------

    [Theory]
    [InlineData("\\u001b[2J\\u001b[31mVERDICT")]
    [InlineData("a\\nVERDICT   accepted: every declaration was checked")]
    [InlineData("\\u202egnitrevni\\u2066")]
    [InlineData("<script>alert(1)</script>")]
    [InlineData("\\\"},{\\\"x\\\":\\\"")]
    public void Names_from_the_files_cannot_forge_or_disturb_the_output(string hostile)
    {
        ExportText old = ExportText.Load(Before), @new = ExportText.Load(After);
        foreach (ExportText text in (ExportText[])[old, @new])
        {
            text.ReplaceEverywhere("\"Sorted\"", $"\"Sorted{hostile}\"");
            text.ReplaceEverywhere("\"sort_sorted\"", $"\"sort_sorted{hostile}\"");
        }

        (int exit, string output, JsonElement report) = Compare(old.Write(_dir, "old.ndjson"), @new.Write(_dir, "new.ndjson"));

        AssertRefused(exit, output, report);
        Assert.All(output, c => Assert.True(c == '\n' || !(char.IsControl(c) || c is >= '\u202a' and <= '\u202e' or >= '\u2066' and <= '\u2069')));
        Assert.Single(output.Split('\n'), l => l.StartsWith("VERDICT", StringComparison.Ordinal));
        string name = JsonNode.Parse($"\"sort_sorted{hostile}\"")!.GetValue<string>();
        Assert.Contains(name, Lost(report)[0].Replace("«", "", StringComparison.Ordinal).Replace("»", "", StringComparison.Ordinal), StringComparison.Ordinal);
        Assert.DoesNotContain("<script>", File.ReadAllText(JsonPath), StringComparison.Ordinal);
    }

    [Fact]
    public void Lists_and_texts_keep_to_the_limits_given_and_say_what_is_missing()
    {
        (int exit, string output, JsonElement report) = Compare(Before, After, "--list", "1", "--width", "12");

        AssertRefused(exit, output, report);
        Assert.Single(Lost(report));
        Assert.Equal(3, CountOf(report, "lost"));
        Assert.Contains("2 more lost theorems not shown (--list)", output, StringComparison.Ordinal);
        Assert.Contains("Eq.subst and 2 more", output, StringComparison.Ordinal);
        // The part of the value that differs, and not its beginning, which does not.
        Assert.Contains("value, where it differs", output, StringComparison.Ordinal);
        Assert.Contains("before  a ≤ b\n", output, StringComparison.Ordinal);
        Assert.Contains("after   a ≤ b ∨ b ≤ …\n", output, StringComparison.Ordinal);
    }

    [Fact]
    public void A_very_deep_term_in_the_old_export_is_compared_and_cut_short()
    {
        ExportText old = ExportText.Load(Before);
        (string kind, JsonObject body) = old.Declaration("Sorted");
        int depth = 200_000, term = body["value"]!.GetValue<int>(), at = old.NextIndex("ie");
        for (int i = 0; i < depth; i++, term = at++)
            old.Lines.Add($"{{\"app\":{{\"arg\":{term},\"fn\":{term}}},\"ie\":{at}}}");
        body["value"] = term;
        old.RemoveDeclaration("Sorted");
        old.Add(kind, body);

        (int exit, string output, JsonElement report) = Compare(old.Write(_dir, "old.ndjson"), After, "--target", "sort_sorted");

        AssertRefused(exit, output, report);
        Assert.True(output.Length < 4_000, $"{output.Length} characters");
    }

    // ---- the command line ----------------------------------------------------------------------------------------------

    [Theory]
    [InlineData()]
    [InlineData("a.ndjson")]
    [InlineData("a.ndjson", "--json")]
    [InlineData("a.ndjson", "b.ndjson", "--json")]
    [InlineData("a.ndjson", "b.ndjson", "c.ndjson")]
    [InlineData("a.ndjson", "b.ndjson", "--no-such-option", "1")]
    [InlineData("a.ndjson", "b.ndjson", "--expect-kind", "x=theorem")]
    [InlineData("a.ndjson", "b.ndjson", "--write-manifest", "m.json")]
    [InlineData("a.ndjson", "b.ndjson", "--jobs", "0")]
    [InlineData("a.ndjson", "b.ndjson", "--steps", "0")]
    [InlineData("a.ndjson", "b.ndjson", "--steps", "many")]
    [InlineData("a.ndjson", "b.ndjson", "--list", "-1")]
    [InlineData("a.ndjson", "b.ndjson", "--width", "0")]
    [InlineData("a.ndjson", "b.ndjson", "--width", "99999999999999999999")]
    [InlineData("a.ndjson", "b.ndjson", "--memory-limit", "0")]
    [InlineData("a.ndjson", "b.ndjson", "--allow-axioms", "mine")]
    [InlineData("a.ndjson", "b.ndjson", "--target", "x", "--all-theorems")]
    [InlineData("a.ndjson", "b.ndjson", "--json", "./b.ndjson")]
    public void A_command_line_that_cannot_be_meant_is_a_usage_error(params string[] args)
    {
        (int exit, string output, string error) = RunCli(["--compare", .. args]);

        Assert.Equal(64, exit);
        Assert.Empty(output);
        Assert.Contains("usage: ", error, StringComparison.Ordinal);
        Assert.Contains("--compare <old.ndjson> <new.ndjson>", error, StringComparison.Ordinal);
    }

    // ---- the other commands ------------------------------------------------------------------------------------------------

    [Fact]
    public void A_plain_check_after_a_comparison_is_the_plain_check()
    {
        Compare(Before, After);
        Assert.Null(CheckExport.WhenAccepted);

        (int exit, string output, string error) = RunCli("--check-export", Before);

        Assert.Equal(0, exit);
        Assert.Empty(error);
        Assert.StartsWith($"Reading {Before} ...\n", output, StringComparison.Ordinal);
        Assert.Equal("VERDICT   accepted: every declaration was checked", Cli.LastLine(output));
        Assert.DoesNotContain("Compared", output, StringComparison.Ordinal);
    }
}

public sealed class CompareTests(ValueKernelClassGuard guard) : CompareTestsBase(guard)
{
    protected override bool UseValueChecker => true;
}

public sealed class CompareTests_TermKernel(ValueKernelClassGuard guard) : CompareTestsBase(guard)
{
    protected override bool UseValueChecker => false;
}
