// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Globalization;
using System.IO;
using System.Text.Json;
using Diesis.Cli.Compare;

namespace Diesis.Cli.Changed;

/// <summary>What <c>--changed</c> tells about a run.</summary>
internal sealed class ChangedReport
{
    public const string Schema = "diesis-changed-report-1";

    internal readonly record struct Entry(string Kind, string Name);

    /// <summary>Some declarations: how many, and the names of the first of them.</summary>
    internal sealed record Group(int Count, List<Entry> Shown)
    {
        public static Group None { get; } = new(0, []);
    }

    /// <summary>Why the record was not used, or null when it was.</summary>
    public string? NotUsed { get; set; }

    /// <summary>Whether the kernel checked the whole export, with or without a record.</summary>
    public bool CheckedAll { get; set; }

    /// <summary>How many the export has. Known once it is compared with a record or accepted.</summary>
    public int Declarations { get; set; }
    public Group Changed { get; set; } = Group.None;
    public Group Affected { get; set; } = Group.None;
    public Group Removed { get; set; } = Group.None;

    /// <summary>The axioms among the changed ones.</summary>
    public Group Axioms { get; set; } = Group.None;

    /// <summary>Declarations the kernel checked, and those it took over because the others rest on them.</summary>
    public int Checked { get; set; }
    public int TakenOver { get; set; }

    /// <summary>Whether a new record was written, and if it was not although it should be, why.</summary>
    public bool Written { get; set; }
    public string? NotWritten { get; set; }

    public double CompareSeconds { get; set; }
    public double CheckSeconds { get; set; }
    public double WriteSeconds { get; set; }

    private int Unchanged => Declarations - Changed.Count - Affected.Count;

    private static string N(int number) => number.ToString("N0", CultureInfo.InvariantCulture);

    private static string Seconds(double seconds) => seconds.ToString("F1", CultureInfo.InvariantCulture) + " s";

    /// <param name="exit">The verdict: accepted or rejected.</param>
    public void Print(TextWriter o, ChangedOptions options, int exit)
    {
        bool accepted = exit == CheckExport.ExitAccepted;
        if (NotUsed is null)
        {
            o.WriteLine($"Record     {SafeText.Of(options.Record)}");
            o.WriteLine($"Unchanged  {N(Unchanged),9}  accepted by an earlier run of this build, as the record says"
                + (CheckedAll ? "; checked again" : ""));
            o.WriteLine($"Changed    {N(Changed.Count),9}  new, or not as they were");
            o.WriteLine($"Affected   {N(Affected.Count),9}  as they were, but resting on something that is not");
            o.WriteLine($"Removed    {N(Removed.Count),9}  no longer in the export");
            PrintGroup(o, "Changed", Changed);
            PrintGroup(o, "Affected", Affected);
            PrintGroup(o, "Removed", Removed);
            if (Axioms.Count > 0) PrintGroup(o, "AXIOMS that are new or changed", Axioms);
            o.WriteLine();
        }
        o.WriteLine(CheckedAll
            ? $"Kernel     checked the whole export{(NotUsed is null ? ", since most of it rests on what changed" : "")}"
            : Checked + TakenOver == 0
                ? "Kernel     had nothing to check"
                : $"Kernel     checked {N(Checked)} declarations, and took over {N(TakenOver)} unchanged ones they rest on");
        o.WriteLine(Written ? $"Record     written to {SafeText.Of(options.Record)}"
            : NotWritten is not null ? $"Record     not written: {SafeText.Of(NotWritten)}"
            : accepted ? "Record     still holds" : "Record     left as it was");
        o.WriteLine($"Time       {Seconds(CompareSeconds + CheckSeconds + WriteSeconds)}: {Seconds(CompareSeconds)} to compare, "
            + $"{Seconds(CheckSeconds)} to check, {Seconds(WriteSeconds)} to write the record");
        o.WriteLine(!accepted ? "VERDICT   rejected: the kernel does not accept every declaration; its report is above"
            : CheckedAll || Declarations == 0 ? "VERDICT   accepted: " + CheckExport.WhatWasChecked(Declarations)
            : "VERDICT   accepted: every declaration was checked, now or in the run that the record is from");
    }

    private static void PrintGroup(TextWriter o, string title, Group group)
    {
        if (group.Count == 0) return;
        o.WriteLine();
        o.WriteLine($"{title}:");
        foreach (Entry entry in group.Shown) o.WriteLine($"  {entry.Kind} {entry.Name}");
        if (group.Count > group.Shown.Count) o.WriteLine($"  {N(group.Count - group.Shown.Count)} more not shown (--list)");
    }

    public void WriteJson(Utf8JsonWriter w)
    {
        w.WriteBoolean("recordUsed", NotUsed is null);
        if (NotUsed is null) w.WriteNull("recordNotUsedBecause");
        else w.WriteString("recordNotUsedBecause", NotUsed);
        w.WriteBoolean("recordWritten", Written);
        if (NotWritten is null) w.WriteNull("recordNotWrittenBecause");
        else w.WriteString("recordNotWrittenBecause", NotWritten);
        w.WriteBoolean("checkedWholeExport", CheckedAll);
        w.WriteStartObject("seconds");
        w.WriteNumber("compare", Math.Round(CompareSeconds, 3));
        w.WriteNumber("check", Math.Round(CheckSeconds, 3));
        w.WriteNumber("writeRecord", Math.Round(WriteSeconds, 3));
        w.WriteEndObject();
        if (NotUsed is not null) return;

        w.WriteStartObject("counts");
        w.WriteNumber("declarations", Declarations);
        w.WriteNumber("unchanged", Unchanged);
        w.WriteNumber("changed", Changed.Count);
        w.WriteNumber("affected", Affected.Count);
        w.WriteNumber("removed", Removed.Count);
        w.WriteNumber("axiomsChanged", Axioms.Count);
        if (!CheckedAll)
        {
            w.WriteNumber("checked", Checked);
            w.WriteNumber("takenOver", TakenOver);
        }
        w.WriteEndObject();
        Write(w, "changed", Changed);
        Write(w, "affected", Affected);
        Write(w, "removed", Removed);
        Write(w, "axiomsChanged", Axioms);
    }

    private static void Write(Utf8JsonWriter w, string name, Group group)
    {
        w.WriteStartArray(name);
        foreach (Entry entry in group.Shown)
        {
            w.WriteStartObject();
            w.WriteString("kind", entry.Kind);
            w.WriteString("name", entry.Name);
            w.WriteEndObject();
        }
        w.WriteEndArray();
    }
}
