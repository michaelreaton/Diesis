// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Text.Json;
using Diesis.Cli.Compare;
using Diesis.Load;
using static Diesis.Cli.Compare.ReportText;

namespace Diesis.Cli.Why;

/// <summary>A declaration of one of the two lists.</summary>
/// <param name="NamedIn">For a declaration that names the subject itself, where: <c>type</c>, <c>value</c>.</param>
/// <param name="TypeRests">Whether its type rests on the subject, so that no other proof or value would free it.</param>
/// <param name="Also">What else it names that rests on the subject without it.</param>
/// <param name="FreedWith">The nearest declaration that frees it with itself, or null when no one declaration does.</param>
internal sealed record WhyEntry(ConstantKind Kind, string Name, int Frees, int Above,
    IReadOnlyList<string> NamedIn, bool TypeRests, IReadOnlyList<string> Also, int AlsoCount, string? FreedWith);

/// <summary>One declaration of a path; <paramref name="NamesNextIn"/> is empty for the last.</summary>
internal sealed record WhyStep(ConstantKind Kind, string Name, IReadOnlyList<string> NamesNextIn);

/// <summary>What was found about one named target.</summary>
internal sealed record WhyTarget(string Name, ConstantKind Kind, bool Rests, IReadOnlyList<WhyStep> Path,
    IReadOnlyList<string> OnEveryPath, int OnEveryPathCount, IReadOnlyList<string> Uses, int UseCount);

/// <summary>What <c>--why</c> found, as text ready to show. No list is longer than was asked for, only its true length.</summary>
internal sealed class WhyReport
{
    public const string Schema = "diesis-why-report-1";

    private const string InType = "type", InValue = "value", InConstructors = "constructors";

    public required string Subject { get; init; }

    /// <summary>Null when the export does not declare the subject.</summary>
    public ConstantKind? Kind { get; private init; }
    public int Declarations { get; private init; }
    public int Axioms { get; private init; }
    public int Theorems { get; private init; }
    public int TheoremsResting { get; private set; }
    public int DeclarationsResting { get; private set; }
    public int FreedByOneUse { get; private set; }
    public int EntryCount { get; private set; }
    public List<WhyEntry> Entries { get; } = [];
    public int PassedOnCount { get; private set; }
    public List<WhyEntry> PassedOn { get; } = [];
    public List<WhyTarget> Targets { get; } = [];
    public List<string> Failures { get; } = [];

    public bool Accepted => Failures.Count == 0;

    public static WhyReport Build(ExportFile file, Env env, WhyOptions options, IResourceBudget? budget)
    {
        ConstantInfo? Declared(string text) => LeanName.TryParse(file.Names, text, out NameId id) ? env.Find(id) : null;

        ConstantInfo? subject = Declared(options.Subject);
        var report = new WhyReport
        {
            Subject = SafeText.Of(options.Subject),
            Kind = subject?.Kind,
            Declarations = file.Declarations.Count,
            Axioms = file.Declarations.Count(d => d is ExportedAxiom),
            Theorems = file.Declarations.Count(d => d is ExportedTheorem),
        };
        DependentGraph? graph = subject is null ? null : new DependentGraph(file, env, subject, budget is null ? options.Jobs : 1, budget);
        Dependents? dependents = graph is null ? null : new Dependents(graph);
        string Name(int node) => SafeText.Name(file.Names, graph![node].Name);
        List<string> Names(IEnumerable<int> nodes) => [.. nodes.Take(options.List).Select(Name)];

        if (graph is not null && dependents is not null)
        {
            WhyEntry Entry(Worth worth, bool names)
            {
                int node = worth.Node, with = dependents.NearestOnEveryPath(node);
                List<int> also = names ? dependents.OtherWays(node) : [];
                NamedIn where = names ? graph.NamedWhere(node)[graph.Named(node).IndexOf(0)] : NamedIn.None;
                return new WhyEntry(graph[node].Kind, Name(node), worth.Frees, worth.Above, Parts(where),
                    dependents.InType(node), Names(also), also.Count, with == 0 ? null : Name(with));
            }

            budget?.Check("counting theorems", 0);
            report.TheoremsResting = dependents.Theorems;
            report.DeclarationsResting = graph.Count - 1;
            report.FreedByOneUse = dependents.FreedByOneUse;
            report.EntryCount = dependents.Entries.Count;
            report.Entries.AddRange(dependents.RankEntries(options.List).Select(w => Entry(w, names: true)));
            report.PassedOn.AddRange(dependents.RankPassedOn(options.List, out int passedOn).Select(w => Entry(w, names: false)));
            report.PassedOnCount = passedOn;
        }

        var seen = new HashSet<int>();
        foreach (string text in options.Shared.Targets)
        {
            if (Declared(text) is not { } target)
            {
                report.Failures.Add($"{SafeText.Of(text)} is not declared in the export");
                continue;
            }
            if (!seen.Add(target.Name.Value)) continue;
            string shown = SafeText.Name(file.Names, target.Name);
            int node = graph?.Find(target.Name) ?? -1;
            if (node <= 0)
            {
                report.Targets.Add(new WhyTarget(shown, target.Kind, node == 0, [], [], 0, [], 0));
                continue;
            }
            List<int> every = dependents!.OnEveryPathFrom(node), uses = dependents.EntriesUnder(node);
            report.Targets.Add(new WhyTarget(shown, target.Kind, true,
                [.. dependents.PathFrom(node).Select(s => new WhyStep(graph![s.Node].Kind, Name(s.Node), Parts(s.NamesNext)))],
                Names(every), every.Count, Names(uses), uses.Count));
        }
        return report;
    }

    private static List<string> Parts(NamedIn where)
    {
        var parts = new List<string>();
        if ((where & NamedIn.Type) != 0) parts.Add(InType);
        if ((where & NamedIn.Value) != 0) parts.Add(InValue);
        if ((where & NamedIn.Constructors) != 0) parts.Add(InConstructors);
        return parts;
    }

    // ---- printing -------------------------------------------------------------------------------

    /// <summary>The parts of a declaration in a reader's words: a theorem has a statement and a proof.</summary>
    private static string PartsText(ConstantKind kind, IReadOnlyList<string> parts) => string.Join(" and ", parts.Select(p => p switch
    {
        InType when kind is ConstantKind.Theorem or ConstantKind.Axiom => "statement",
        InValue when kind == ConstantKind.Theorem => "proof",
        _ => p,
    }));

    private static bool HasValue(ConstantKind kind) => kind is ConstantKind.Theorem or ConstantKind.Definition or ConstantKind.Opaque;

    private static void PrintList(TextWriter o, List<WhyEntry> list, Func<WhyEntry, string> note)
    {
        int frees = Math.Max(5, list.Max(e => N(e.Frees).Length)), above = Math.Max(5, list.Max(e => N(e.Above).Length));
        o.WriteLine($"  {"frees".PadLeft(frees)}  {"above".PadLeft(above)}");
        foreach (WhyEntry e in list)
            o.WriteLine($"  {N(e.Frees).PadLeft(frees)}  {N(e.Above).PadLeft(above)}  {KindText(e.Kind)} {e.Name}{note(e)}");
    }

    private static string EntryNote(WhyEntry e)
        => $", in its {PartsText(e.Kind, e.NamedIn)}"
           + (e.AlsoCount > 0 ? $"; rests on it through {e.Also[0]}{(e.AlsoCount > 1 ? $" and {N(e.AlsoCount - 1)} more" : "")} as well" : "")
           + (e.NamedIn.Contains(InType) ? "" : TypeNote(e));

    private static string PassedOnNote(WhyEntry e)
        => (e.FreedWith is null ? ", freed by no one declaration below it" : $", freed with {e.FreedWith}") + TypeNote(e);

    /// <summary>Said where a new proof or value alone would not do.</summary>
    private static string TypeNote(WhyEntry e)
        => HasValue(e.Kind) && e.TypeRests ? $"; its {PartsText(e.Kind, [InType])} rests on it too" : "";

    public void Print(TextWriter o)
    {
        o.WriteLine($"Kernel     accepted the export: {Count(Declarations, "declaration")} checked, {Count(Axioms, "axiom")} among them");
        if (Kind is not { } kind)
        {
            o.WriteLine($"Absent     the export does not declare {Subject}, so nothing in it rests on {Subject}");
        }
        else
        {
            o.WriteLine($"Subject    {KindText(kind)} {Subject}");
            o.WriteLine($"Resting    {N(TheoremsResting)} of {Count(Theorems, "theorem")} rest on it, and {Count(DeclarationsResting - TheoremsResting, "other declaration")}");
        }
        if (EntryCount > 0) PrintEntries(o);
        if (PassedOnCount > 0) PrintPassedOn(o);
        foreach (WhyTarget t in Targets) PrintTarget(o, t);

        if (EntryCount > 0 || Targets.Count > 0 || Failures.Count > 0) o.WriteLine();
        foreach (string f in Failures) o.WriteLine($"REFUSED    {f}");
        o.WriteLine(Accepted
            ? "VERDICT   accepted: " + CheckExport.WhatWasChecked(Declarations)
            : $"VERDICT   refused: the kernel accepted the export, and {Count(Failures.Count, "target")} asked about {(Failures.Count == 1 ? "is" : "are")} not in it");
    }

    private void PrintEntries(TextWriter o)
    {
        o.WriteLine();
        o.WriteLine($"Where it enters: {Count(EntryCount, "declaration")} name{(EntryCount == 1 ? "s" : "")} {Subject}");
        PrintList(o, Entries, EntryNote);
        if (EntryCount > Entries.Count) o.WriteLine($"  {N(EntryCount - Entries.Count)} more not shown (--list)");
        o.WriteLine($"  frees: theorems that no longer rest on {Subject} once this use of it is gone, all else as it is");
        o.WriteLine($"  above: theorems that rest on {Subject} through this declaration, whether or not in other ways too");
        int rest = TheoremsResting - FreedByOneUse;
        if (TheoremsResting > 0)
            o.WriteLine($"  Removing one use is enough for {N(FreedByOneUse)} of the {Count(TheoremsResting, "theorem")}"
                + (rest == 0 ? "" : $"; {(rest == 1 ? "the other one needs" : $"the other {N(rest)} need")} several removed"));
    }

    private void PrintPassedOn(TextWriter o)
    {
        o.WriteLine();
        o.WriteLine($"What passes it on: {Count(PassedOnCount, "declaration")} that some other theorem rests on it only through");
        PrintList(o, PassedOn, PassedOnNote);
        if (PassedOnCount > PassedOn.Count) o.WriteLine($"  {N(PassedOnCount - PassedOn.Count)} more not shown (--list)");
        o.WriteLine($"  frees: theorems that no longer rest on {Subject} once this declaration does not, by what it names");
        o.WriteLine("         being freed or by another proof or value of its own that needs none of it");
    }

    private void PrintTarget(TextWriter o, WhyTarget t)
    {
        o.WriteLine();
        string what = $"Target     {KindText(t.Kind)} {t.Name}";
        if (t.Path.Count == 0)
        {
            o.WriteLine(t.Rests ? $"{what} is what was asked about" : $"{what} does not rest on {Subject}");
            return;
        }
        o.WriteLine($"{what} rests on {Subject}. A shortest path:");
        foreach (WhyStep s in t.Path)
            o.WriteLine($"             {KindText(s.Kind)} {s.Name}" + (s.NamesNextIn.Count == 0 ? "" : $", which names in its {PartsText(s.Kind, s.NamesNextIn)}"));
        o.WriteLine(t.OnEveryPathCount == 0
            ? "           No one declaration is on every path."
            : $"           On every path: {JoinNames(t.OnEveryPath, t.OnEveryPathCount)}");
        o.WriteLine($"           Freed once {(t.UseCount == 1 ? "this use is" : $"these {N(t.UseCount)} uses are")} gone: {JoinNames(t.Uses, t.UseCount)}");
    }

    public void WriteJson(Utf8JsonWriter w)
    {
        static void Strings(Utf8JsonWriter w, string name, IEnumerable<string> values)
        {
            w.WriteStartArray(name);
            foreach (string value in values) w.WriteStringValue(value);
            w.WriteEndArray();
        }

        w.WriteString("subject", Subject);
        if (Kind is { } kind) w.WriteString("subjectKind", KindText(kind)); else w.WriteNull("subjectKind");
        w.WriteStartObject("counts");
        w.WriteNumber("declarationsChecked", Declarations);
        w.WriteNumber("axiomsChecked", Axioms);
        w.WriteNumber("theorems", Theorems);
        w.WriteNumber("theoremsResting", TheoremsResting);
        w.WriteNumber("declarationsResting", DeclarationsResting);
        w.WriteNumber("theoremsFreedByOneUse", FreedByOneUse);
        w.WriteNumber("entries", EntryCount);
        w.WriteNumber("passedOn", PassedOnCount);
        w.WriteEndObject();

        void Entry(WhyEntry e, bool names)
        {
            w.WriteStartObject();
            w.WriteString("kind", KindText(e.Kind));
            w.WriteString("name", e.Name);
            w.WriteNumber("frees", e.Frees);
            w.WriteNumber("above", e.Above);
            w.WriteBoolean("typeRests", e.TypeRests);
            if (names)
            {
                Strings(w, "namedIn", e.NamedIn);
                w.WriteNumber("alsoThroughCount", e.AlsoCount);
                Strings(w, "alsoThrough", e.Also);
            }
            else if (e.FreedWith is null) w.WriteNull("freedWith");
            else w.WriteString("freedWith", e.FreedWith);
            w.WriteEndObject();
        }
        w.WriteStartArray("entries");
        foreach (WhyEntry e in Entries) Entry(e, names: true);
        w.WriteEndArray();
        w.WriteStartArray("passedOn");
        foreach (WhyEntry e in PassedOn) Entry(e, names: false);
        w.WriteEndArray();

        w.WriteStartArray("targets");
        foreach (WhyTarget t in Targets)
        {
            w.WriteStartObject();
            w.WriteString("name", t.Name);
            w.WriteString("kind", KindText(t.Kind));
            w.WriteBoolean("rests", t.Rests);
            w.WriteStartArray("path");
            foreach (WhyStep s in t.Path)
            {
                w.WriteStartObject();
                w.WriteString("kind", KindText(s.Kind));
                w.WriteString("name", s.Name);
                Strings(w, "namesNextIn", s.NamesNextIn);
                w.WriteEndObject();
            }
            w.WriteEndArray();
            w.WriteNumber("onEveryPathCount", t.OnEveryPathCount);
            Strings(w, "onEveryPath", t.OnEveryPath);
            w.WriteNumber("useCount", t.UseCount);
            Strings(w, "uses", t.Uses);
            w.WriteEndObject();
        }
        w.WriteEndArray();
        Strings(w, "failures", Failures);
    }
}
