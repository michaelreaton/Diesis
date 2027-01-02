// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Diagnostics;
using System.IO;
using System.Linq;
using Diesis.Cli.Compare;
using Diesis.Cli.Session;
using Diesis.Load;
using Microsoft.Win32.SafeHandles;

namespace Diesis.Cli.Changed;

/// <summary>One run of <c>--changed</c>.</summary>
/// <remarks>
/// It ends with the export accepted in two ways only: the kernel accepted all of it, or it accepted
/// everything that is not in a record of this build. A rejection is the kernel's too. Whatever else
/// happens on the way, from a record that is damaged to a line that the comparison does not know,
/// leads to the check of the whole export.
/// </remarks>
internal sealed class ChangedRun(ChangedOptions options)
{
    private int _jobs = options.Jobs;

    public ChangedReport Report { get; private set; } = new();

    // Called with "compare", "check" and "record" before each of these steps.
    internal static Action<string>? BeforeStepForTesting { get; set; }

    public int Execute()
    {
        Console.WriteLine($"Checking {SafeText.Of(options.Path)}");
        Console.Out.Flush();
        if (WhyNoRecord() is { } reason) return CheckAll(reason, kernel: null);

        string kernel = KernelIdentity.WithSettings();
        using SafeFileHandle export = File.OpenHandle(options.Path);
        if (!CanBeReadTwice(export))
        {
            // A check on several threads that comes to no end would have to read it again.
            _jobs = 1;
            return CheckAll("the export is not a file that can be read twice", kernel: null);
        }
        // The record says at which byte of the file each declaration stands.
        if (CompressedExport.IsCompressed(export)) return CheckAll("the export is compressed, and only a plain one can have a record", kernel: null);
        try
        {
            if (!File.Exists(options.Record)) reason = $"there is no record at {options.Record} yet";
            else
            {
                using CheckRecord record = CheckRecord.Open(options.Record, kernel);
                return CheckChanges(export, record, kernel);
            }
        }
        catch (Exception ex) when (IsNoAnswer(ex))
        {
            reason = ex.Message;
        }
        // The counts of a comparison that did not come to its end are not reported.
        Report = new ChangedReport();
        return CheckAll(reason, kernel);
    }

    private static bool CanBeReadTwice(SafeFileHandle export)
    {
#if NET11_0_OR_GREATER
        return export.Type == FileHandleType.RegularFile;
#else
        // Only the library is built for .NET 10, and it has no command that comes here.
        try
        {
            return RandomAccess.GetLength(export) >= 0;
        }
        catch (NotSupportedException)
        {
            return false;
        }
#endif
    }

    // What says that the comparison is not possible, and nothing about the export.
    private static bool IsNoAnswer(Exception ex)
        => ex is NotCoveredException or IOException or UnauthorizedAccessException or OverflowException or OutOfMemoryException;

    // Settings that stop, limit or inspect single declarations are for a check of all of them.
    private static string? WhyNoRecord()
    {
        if (!string.IsNullOrWhiteSpace(Environment.GetEnvironmentVariable(ResourceGuard.MemoryLimitEnvironmentVariable)))
            return $"{ResourceGuard.MemoryLimitEnvironmentVariable} is set";
        var host = new Host(TextWriter.Null, TextWriter.Null, null, null);
        return CheckExport.ReadLimitSettings(host) is { } limits
            ? CheckExport.WhyOnOneThread(limits, null, null, host)
            : "a setting cannot be read";
    }

    // ---- with a record ---------------------------------------------------------------------

    /// <summary>
    /// The part of all terms, one in so many, above which the whole export is checked. A part costs
    /// a comparison and a copy on top of its check.
    /// </summary>
    private const int LargestPart = 2;

    /// <summary>So that a small export is not always checked as a whole.</summary>
    internal static bool AnyPartForTesting { get; set; }

    private int CheckChanges(SafeFileHandle export, CheckRecord record, string kernel)
    {
        long started = Stopwatch.GetTimestamp();
        long length = RandomAccess.GetLength(export);
        byte[] header = HeaderOf(export, length, out Fingerprint firstLeaf);
        if (!IsRead(header)) throw new NotCoveredException("the first line of the export says that it is not for this check");
        if (!header.AsSpan().SequenceEqual(record.Header))
            throw new NotCoveredException("the record is of an export with another first line, from another Lean or another exporter");

        BeforeStepForTesting?.Invoke("compare");
        var digests = new Fingerprint[LeafDigests.CountFor(length)];
        int same = LeafDigests.CountSame(export, length, record.ExportDigests, digests, options.Jobs);
        if (length == record.ExportLength && same == digests.Length)
        {
            Report.Declarations = checked((int)record.Declarations.Count);
            Report.CompareSeconds = SecondsSince(started);
            return CheckExport.ExitAccepted;
        }

        int before = DeclarationsWithin(record, (long)same * LeafDigests.LeafBytes);
        Place start = before == 0 ? new Place(header.Length, 0, 0, 0, 0, 0, 0) : record.Declarations[before - 1];
        ExportTables tables = ExportTables.Read(export, length, start, before, record.Skeletons, digests, options.Jobs);
        if (digests[0] != firstLeaf) throw ChangedMeanwhile();
        var changes = new Changes(record, tables, options.Jobs);
        if (changes.DeclarationCount == 0) throw new NotCoveredException("the export has no declarations");
        var selection = new Selection(changes);
        Describe(changes);

        int exit = CheckExport.ExitAccepted;
        if (!selection.IsEmpty)
        {
            BeforeStepForTesting?.Invoke("check");
            if (selection.SelectedTerms > changes.TermCount / LargestPart && !AnyPartForTesting)
            {
                Report.CompareSeconds = SecondsSince(started);
                Report.CheckedAll = true;
                exit = CheckWhole(export, length, digests);
            }
            else
            {
                selection.Copy(export, length, header, digests, options.Jobs);
                Report.CompareSeconds = SecondsSince(started);
                exit = CheckPart(selection);
            }
            if (exit != CheckExport.ExitAccepted) return exit;
        }
        else
        {
            Report.CompareSeconds = SecondsSince(started);
        }

        WriteRecord(() => changes.EveryConstantDeclared
            ? new CheckRecord.Contents
            {
                Kernel = kernel,
                ExportLength = length,
                Header = header,
                ExportDigests = digests,
                Skeletons = record.Skeletons,
                KnownNames = changes.KnownNames,
                Tables = tables,
                Earlier = record,
            }
            : throw CheckRecord.NamedTooEarly());
        return exit;
    }

    private static NotCoveredException ChangedMeanwhile() => new("the export changed while it was read");

    /// <summary>The first line, with the digest of the leaf it was read from.</summary>
    private static byte[] HeaderOf(SafeFileHandle export, long length, out Fingerprint leaf)
    {
        var first = new byte[Math.Min(length, LeafDigests.LeafBytes)];
        LeafDigests.ReadExactly(export, first, 0);
        leaf = Fingerprint.Of(first);
        int end = first.AsSpan().IndexOf((byte)'\n') + 1;
        return end > 0 ? first[..end] : throw new NotCoveredException("the export has no first line");
    }

    // How many declarations of the record end within the first bytes of its export.
    private static int DeclarationsWithin(CheckRecord record, long bytes)
    {
        long low = 0, high = record.Declarations.Count;
        while (low < high)
        {
            long middle = (low + high) / 2;
            if (record.Declarations[middle].Bytes <= bytes) low = middle + 1;
            else high = middle;
        }
        return checked((int)low);
    }

    /// <summary>
    /// Whether a whole check would take an export with this first line. The run that a record is from can have been one for another version of Lean.
    /// </summary>
    private static bool IsRead(byte[] header)
    {
        try
        {
            _ = new ExportReader(CheckedBase.ReaderOptions).Read(new MemoryStream(header));
            return true;
        }
        catch (ExportFormatException)
        {
            return false;
        }
    }

    private int CheckPart(Selection selection)
    {
        long started = Stopwatch.GetTimestamp();
        var part = new PartialCheck(selection.OpenText, selection.Unchanged);
        int exit = Check(part, out string output);
        Report.CheckSeconds = SecondsSince(started);
        // The part holds everything its declarations rest on, so a rejection of one of them is a
        // rejection by a check of all. Any other end says nothing about the export.
        if (exit != CheckExport.ExitAccepted && !(exit == CheckExport.ExitRejected && part.Reached))
            throw new NotCoveredException("the check of the changed declarations alone came to no verdict");
        (Report.Checked, Report.TakenOver) = part.Counts;
        if (exit == CheckExport.ExitRejected)
        {
            Console.WriteLine("The report of the check of what is new, changed or affected, with what it rests on:");
            Console.WriteLine();
            Console.Write(output);
            Console.WriteLine();
        }
        return exit;
    }

    // The whole export, when the comparison showed that nearly all of it has to be checked anyway.
    private int CheckWhole(SafeFileHandle export, long length, Fingerprint[] digests)
    {
        int exit = CheckReading(export, length, out Fingerprint[]? read);
        if (exit == CheckExport.ExitAccepted && (read is null || !read.AsSpan().SequenceEqual(digests))) throw ChangedMeanwhile();
        return exit;
    }

    // ---- without a record ------------------------------------------------------------------

    private int CheckAll(string reason, string? kernel)
    {
        Report.NotUsed = reason;
        Report.CheckedAll = true;
        Console.WriteLine($"Checking all of it: {SafeText.Of(reason)}");
        Console.Out.Flush();
        if (kernel is null)
        {
            long started = Stopwatch.GetTimestamp();
            int verdict = Check(null, out string output);
            Report.CheckSeconds = SecondsSince(started);
            if (verdict != CheckExport.ExitAccepted) Console.Write(output);
            else Report.NotWritten = reason;
            return verdict;
        }

        using SafeFileHandle export = File.OpenHandle(options.Path);
        long length = RandomAccess.GetLength(export);
        int exit = CheckReading(export, length, out Fingerprint[]? read);
        if (exit != CheckExport.ExitAccepted) return exit;
        WriteRecord(() =>
        {
            byte[] header = HeaderOf(export, length, out Fingerprint firstLeaf);
            var digests = new Fingerprint[LeafDigests.CountFor(length)];
            var skeletons = new Skeletons();
            ExportTables tables = ExportTables.Read(
                export, length, new Place(header.Length, 0, 0, 0, 0, 0, 0), 0, skeletons, digests, options.Jobs);
            if (read is null || !read.AsSpan().SequenceEqual(digests) || digests[0] != firstLeaf) throw ChangedMeanwhile();
            return CheckRecord.OfWhole(kernel, length, header, digests, skeletons, tables, options.Jobs);
        });
        return exit;
    }

    // ---- both ------------------------------------------------------------------------------

    /// <summary>Checks the whole export and says which bytes the kernel's reader was given.</summary>
    private int CheckReading(SafeFileHandle export, long length, out Fingerprint[]? read)
    {
        long started = Stopwatch.GetTimestamp();
        DigestingStream? lines = null;
        int exit;
        string output;
        try
        {
            exit = Check(new PartialCheck(() =>
            {
                // A check on several threads that comes to no end is done again on one.
                lines?.Dispose();
                return lines = new DigestingStream(export, length, options.Jobs);
            }, vouched: null), out output);
            read = lines?.Finish();
        }
        finally
        {
            lines?.Dispose();
        }
        Report.CheckSeconds = SecondsSince(started);
        if (exit != CheckExport.ExitAccepted) Console.Write(output);
        return exit;
    }

    private int Check(PartialCheck? part, out string output)
    {
        using var held = new StringWriter { NewLine = Console.Out.NewLine };
        try
        {
            return CheckExport.RunCli(options.Path, null, _jobs, null, host: new Host(held, Console.Error, part, Report.CheckedAll ? Report : null));
        }
        finally
        {
            output = held.ToString();
        }
    }

    /// <summary>The command line, with the report kept for later and only a part to check.</summary>
    /// <param name="ofWhole">Is told how many declarations the export has, if all of them are checked.</param>
    private sealed class Host(TextWriter report, TextWriter error, PartialCheck? part, ChangedReport? ofWhole) : CheckHost
    {
        public override TextWriter Out => report;
        public override TextWriter Error => error;
        public override PartialCheck? Part => part;

        public override void Accepted(ExportFile file, TypeChecker checker, IResourceBudget? budget)
        {
            if (ofWhole is not null) ofWhole.Declarations = file.Declarations.Count;
            base.Accepted(file, checker, budget);
        }
    }

    // The export is accepted by now. That there is no record for the next run does not change it.
    private void WriteRecord(Func<CheckRecord.Contents> contents)
    {
        long started = Stopwatch.GetTimestamp();
        try
        {
            BeforeStepForTesting?.Invoke("record");
            CheckRecord.Write(options.Record, contents(), options.Jobs);
            Report.Written = true;
        }
        catch (Exception ex) when (IsNoAnswer(ex))
        {
            Report.NotWritten = ex.Message;
        }
        Report.WriteSeconds = SecondsSince(started);
    }

    private void Describe(Changes changes)
    {
        var names = new NameTable();
        ChangedReport.Entry EntryOf(int declaration, bool old) => new(
            changes.KindOf(declaration, old) switch { "thm" => "theorem", "def" => "definition", "quot" => "quotient", var kind => kind },
            SafeText.Name(names, changes.InternDeclaration(names, declaration, old)));
        ChangedReport.Group GroupOf(int count, IEnumerable<int> declarations, bool old = false)
            => new(count, [.. declarations.Take(options.List).Select(d => EntryOf(d, old))]);
        IEnumerable<int> With(Status status)
            => Enumerable.Range(0, changes.States.Length).Where(i => changes.States[i] == status).Select(i => i + changes.DeclarationsBefore);

        Report.Declarations = changes.DeclarationCount;
        Report.Changed = GroupOf(changes.ChangedCount, With(Status.Changed));
        Report.Affected = GroupOf(changes.AffectedCount, With(Status.Affected));
        Report.Removed = GroupOf(changes.Removed.Count, changes.Removed, old: true);
        List<int> axioms = [.. With(Status.Changed).Where(d => changes.KindOf(d) == "axiom")];
        Report.Axioms = GroupOf(axioms.Count, axioms);
    }

    private static double SecondsSince(long started) => Stopwatch.GetElapsedTime(started).TotalSeconds;
}
