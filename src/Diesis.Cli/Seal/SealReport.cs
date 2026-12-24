// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Diagnostics;
using System.IO;
using System.Linq;
using System.Text.Json;
using Diesis.Cli.Compare;
using Diesis.Load;
using static Diesis.Cli.Compare.ReportText;

namespace Diesis.Cli.Seal;

/// <summary>The output of the trials. No environment or expression arena escapes the check.</summary>
internal sealed class SealReport
{
    private int _declarations;
    private TimeSpan _indexTime;
    private readonly List<SealResult> _results = [];
    private readonly List<string> _failures = [];

    public bool Passed => _failures.Count == 0 && _results.TrueForAll(r => r.Passed);

    public static SealReport Build(ExportFile file, TypeChecker accepted, List<string> names, int list, IResourceBudget? budget)
    {
        var report = new SealReport { _declarations = file.Declarations.Count };
        var subjects = new HashSet<NameId>();
        var targets = new List<NameId>();
        foreach (string text in names)
        {
            if (!LeanName.TryParse(file.Names, text, out NameId name)
                || accepted.Environment.Find(name) is not { Kind: ConstantKind.Definition })
                report._failures.Add($"{SafeText.Of(text)} is not a definition in this export");
            else if (accepted.IsReservedName(name))
                report._failures.Add($"{SafeText.Of(text)} is reserved by the kernel");
            else if (subjects.Add(name)) targets.Add(name);
        }
        if (targets.Count == 0) return report;

        var watch = Stopwatch.StartNew();
        var index = new SealIndex(new ExportSide(file, new StructuralNumbers()), subjects, budget);
        report._indexTime = watch.Elapsed;
        foreach (NameId subject in targets)
        {
            watch.Restart();
            var result = new SealResult(file.Names, subject, list);
            var trial = new SealTrial(index, accepted.Environment, subject, result);
            var replay = new SealReplay(file, trial);
            int exit = CheckExport.Replay(replay, budget);
            if (exit != (result.Passed ? CheckExport.ExitAccepted : CheckExport.ExitRefused))
                throw new InvalidOperationException("The replay did not give a complete report.");
            result.Elapsed = watch.Elapsed;
            report._results.Add(result);
        }
        return report;
    }

    public void Print(TextWriter output)
    {
        output.WriteLine($"Kernel     accepted the original export, {Count(_declarations, "declaration")} checked");
        foreach (SealResult result in _results) result.Print(output);
        foreach (string failure in _failures) output.WriteLine($"REFUSED    {failure}");
        output.WriteLine(Passed
            ? "VERDICT   accepted: the export also checked with each definition made opaque separately"
            : "VERDICT   refused: the original export passed, but at least one seal did not");
    }

    public void WriteJson(Utf8JsonWriter w)
    {
        w.WriteNumber("declarations", _declarations);
        w.WriteNumber("indexSeconds", _indexTime.TotalSeconds);
        w.WriteStartArray("failures");
        foreach (string failure in _failures) w.WriteStringValue(failure);
        w.WriteEndArray();
        w.WriteStartArray("trials");
        foreach (SealResult result in _results) result.WriteJson(w);
        w.WriteEndArray();
    }
}

internal sealed class SealResult(NameTable names, NameId subject, int list)
{
    private sealed record Entry(string Name, string Reason, string? Type = null, string? Value = null, string? Expected = null,
        string? Actual = null, string? Because = null);

    private sealed class Group(string key, string title)
    {
        public string Key => key;
        public string Title => title;
        public int Total { get; private set; }
        public List<Entry> Entries { get; } = [];
        public bool Show(int limit) => ++Total <= limit;
    }

    private readonly Group _equations = new("equations", "Equations with the definition on one side");
    private readonly Group _proofs = new("proofs", "Other proofs that failed");
    private readonly Group _definitions = new("definitions", "Definitions and opaque values that failed");
    private readonly Group _uncertain = new("possibleFallout", "Failures that may be fallout of a missing body");
    private readonly Group _missing = new("unavailable", "Could not check or keep as an assumption");
    private readonly Group _blocked = new("blocked", "Not examined because a declaration is missing");

    private Group[] Groups => [_equations, _proofs, _definitions, _uncertain, _missing, _blocked];
    private string Name(NameId id) => SafeText.Name(names, id);
    public int Dependents { get; set; }
    public TimeSpan Elapsed { get; set; }
    public int Missing => _missing.Total;
    public bool Passed => Groups.All(g => g.Total == 0);

    public void Block(ExportedDeclaration d, NameId cause)
    {
        if (_blocked.Show(list)) _blocked.Entries.Add(new(Name(d.Name), "not examined", Because: Name(cause)));
    }

    public void Unavailable(ExportedDeclaration d, string reason)
    {
        if (_missing.Show(list)) _missing.Entries.Add(new(Name(d.Name), SafeText.Of(reason)));
    }

    public void Break(SealIndex index, ConstantInfo c, TypeCheckException error, NameId? cause)
    {
        ExprArena a = index.File.Exprs;
        Group group = cause.HasValue ? _uncertain
            : c.Kind != ConstantKind.Theorem ? _definitions
            : Equation(a, c.Type) ? _equations : _proofs;
        if (!group.Show(list)) return;

        string Text(ExprId t) => index.Text.Write(t, new Scope(), full: false).Text;
        string? expected = null, actual = null;
        if (error.Expected.TryResolve(a, out ExprId e) && error.Actual.TryResolve(a, out ExprId v))
        {
            expected = Text(e);
            actual = Text(v);
        }
        // The value checker reports some mismatches without a term pair. Show the
        // exported body in that case, so a reader can still see e.g. an Eq.refl.
        string? value = expected is null && c.Value is { } body ? Text(body) : null;
        string reason = error.Message.Replace($"#{c.Name.Value} ", $"{Name(c.Name)} ", StringComparison.Ordinal);
        group.Entries.Add(new(Name(c.Name), SafeText.Of(reason), Text(c.Type), value, expected, actual,
            cause is { } id ? Name(id) : null));
    }

    // Recognise the shape, not a naming convention. A case equation need not be named eq_N,
    // and we cannot tell from an export alone whether Lean generated it.
    private bool Equation(ExprArena a, ExprId t)
    {
        bool Head(ExprId side)
        {
            while (a.Kind(side) == ExprKind.App) side = a.AppFn(side);
            return a.Kind(side) == ExprKind.Const && a.ConstName(side) == subject;
        }
        while (a.Kind(t) == ExprKind.ForallE) t = a.BindingBody(t);
        if (a.Kind(t) != ExprKind.App) return false;
        ExprId left = a.AppFn(t);
        if (a.Kind(left) != ExprKind.App) return false;
        ExprId type = a.AppFn(left);
        if (a.Kind(type) != ExprKind.App) return false;
        ExprId eq = a.AppFn(type);
        return a.Kind(eq) == ExprKind.Const && a.ConstName(eq) == names.FromParts("Eq")
            && (Head(a.AppArg(left)) || Head(a.AppArg(t)));
    }

    public void Print(TextWriter output)
    {
        output.WriteLine();
        output.WriteLine($"Opaque     {Name(subject)} alone, {Count(Dependents, "dependent declaration")} examined");
        if (Passed) output.WriteLine("           All checks passed.");
        if (_proofs.Total + _equations.Total + _definitions.Total + _uncertain.Total > 0)
            output.WriteLine("           Failed proofs and values below were replaced by assumptions for this trial only.");
        foreach (Group g in Groups)
        {
            if (g.Total == 0) continue;
            output.WriteLine($"{g.Title} ({N(g.Total)})");
            foreach (Entry entry in g.Entries)
            {
                string cause = entry.Because is not { } name ? "" :
                    g == _blocked ? $"  (missing {name})" : $"  (may be fallout of {name})";
                output.WriteLine($"  {entry.Name}{cause}");
                if (entry.Type is not null) output.WriteLine($"    type      {entry.Type}");
                if (entry.Value is not null) output.WriteLine($"    value     {entry.Value}");
                output.WriteLine($"    {entry.Reason}");
                if (entry.Expected is not null)
                {
                    output.WriteLine($"    expected  {entry.Expected}");
                    output.WriteLine($"    actual    {entry.Actual}");
                }
            }
            if (g.Total > g.Entries.Count) output.WriteLine($"  {N(g.Total - g.Entries.Count)} more not shown (--list)");
        }
    }

    public void WriteJson(Utf8JsonWriter w)
    {
        w.WriteStartObject();
        w.WriteString("definition", Name(subject));
        w.WriteBoolean("passed", Passed);
        w.WriteNumber("examined", Dependents);
        w.WriteNumber("seconds", Elapsed.TotalSeconds);
        w.WriteNumber("assumptions", _proofs.Total + _equations.Total + _definitions.Total + _uncertain.Total);
        foreach (Group g in Groups)
        {
            w.WriteNumber(g.Key + "Count", g.Total);
            w.WriteStartArray(g.Key);
            foreach (Entry e in g.Entries)
            {
                w.WriteStartObject();
                w.WriteString("name", e.Name);
                w.WriteString("reason", e.Reason);
                if (e.Type is not null) w.WriteString("type", e.Type);
                if (e.Value is not null) w.WriteString("value", e.Value);
                if (e.Expected is not null) w.WriteString("expected", e.Expected);
                if (e.Actual is not null) w.WriteString("actual", e.Actual);
                if (e.Because is not null) w.WriteString("because", e.Because);
                w.WriteEndObject();
            }
            w.WriteEndArray();
        }
        w.WriteEndObject();
    }
}
