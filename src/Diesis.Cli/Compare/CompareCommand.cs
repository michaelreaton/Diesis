using System;
using System.IO;
using System.Text.Json;
using Diesis.Load;

namespace Diesis.Cli.Compare;

/// <summary>
/// <c>--compare OLD NEW</c>: checks the new export exactly as <c>--check-export</c> does and, when
/// the kernel accepts it, reports which theorems of the old one kept their meaning and axioms.
/// </summary>
/// <remarks>
/// The kernel's verdict comes first. A new export that is rejected or declined ends with the
/// output and the exit status of <c>--check-export</c>, and nothing is compared. The comparison
/// can only turn an accepted run into a refused one.
/// </remarks>
internal static class CompareCommand
{
    /// <param name="guarded">Runs a body and turns its exceptions into exit statuses, for a file path to name.</param>
    public static int Run(ReadOnlySpan<string> args, Func<string, Func<int>, int> guarded)
    {
        if (CompareOptions.Parse(args, Console.Error) is not { } options)
        {
            Console.Error.WriteLine("usage:" + CompareOptions.Usage[6..]);
            return CheckExport.ExitUsage;
        }

        ComparisonReport? report = null;
        string? refusal = null;
        int exit = guarded(options.NewPath, () => Check(options, out report, out refusal));
        if (exit != CheckExport.ExitAccepted) report = null;
        else if (report is not null) exit = report.Accepted ? CheckExport.ExitAccepted : CheckExport.ExitRefused;

        // The report goes first, so that no verdict is printed for a run whose report was lost.
        if (options.Shared.JsonPath is { } path)
        {
            int written = guarded(path, () =>
            {
                WriteJson(path, options, exit, report, refusal);
                return CheckExport.ExitAccepted;
            });
            if (written != CheckExport.ExitAccepted) return written;
        }
        if (report is not null) report.Print(Console.Out, Shown(options.OldPath));
        else if (refusal is not null) Console.WriteLine($"REFUSED   {Shown(options.OldPath)} cannot be compared with: {refusal}");
        Console.Out.Flush();
        return exit;
    }

    private static string Shown(string path) => SafeText.Of(path);

    private static int Check(CompareOptions options, out ComparisonReport? report, out string? refusal)
    {
        if (options.Shared.JsonPath is not null) _ = KernelIdentity.Value;
        // Found out now and not after the check of a large file.
        try
        {
            using FileStream probe = File.OpenRead(options.OldPath);
        }
        catch (Exception ex) when (ex is IOException or UnauthorizedAccessException)
        {
            report = null;
            refusal = null;
            return CheckExport.ReportNoInput(options.OldPath, ex, Console.Error);
        }

        Console.WriteLine($"Checking {Shown(options.NewPath)} against {Shown(options.OldPath)}");
        Console.Out.Flush();

        // The check's own report is long. It is held back, and shown in full unless the kernel
        // accepted the file.
        TextWriter output = Console.Out;
        using var held = new StringWriter { NewLine = output.NewLine };
        ComparisonReport? found = null;
        string? refused = null;
        bool accepted = false;
        int exit = CheckExport.ExitInternalError;
        Console.SetOut(held);
        CheckExport.WhenAccepted = (file, checker, budget) =>
        {
            accepted = true;
            try
            {
                found = Compare(options, file, checker, budget);
            }
            catch (BaselineRefusedException ex)
            {
                refused = ex.Message;
            }
        };
        try
        {
            exit = CheckExport.RunCli(options.NewPath, null, options.Jobs, options.Shared.MemoryLimitBytes);
        }
        finally
        {
            CheckExport.WhenAccepted = null;
            Console.SetOut(output);
            // Nor when the comparison failed after that: the kernel's verdict is not this run's.
            if (!accepted) output.Write(held.ToString());
        }
        report = found;
        refusal = refused;
        if (exit != CheckExport.ExitAccepted) return exit;
        if (refused is not null) return CheckExport.ExitRefused;
        return found is not null ? exit : throw new InvalidOperationException("The check accepted the file and nothing was compared.");
    }

    private static ComparisonReport Compare(CompareOptions options, ExportFile file, TypeChecker checker, IResourceBudget? budget)
    {
        ExportFile old;
        try
        {
            old = ExportReader.ReadFile(options.OldPath, new ExportReaderOptions
            {
                ResourceBudget = budget,
                RequireMatchingToolchain = true,
                RequireSequentialIndices = false,
                InternLoadedNodes = false,
            });
        }
        catch (ExportFormatException ex)
        {
            throw new BaselineRefusedException($"it cannot be read as an export: {SafeText.Of(ex.Message)}");
        }
        return ComparisonReport.Build(old, file, checker, options, budget);
    }

    private static void WriteJson(string path, CompareOptions options, int exit, ComparisonReport? report, string? refusal)
    {
        using FileStream stream = File.Create(path);
        using var w = new Utf8JsonWriter(stream, new JsonWriterOptions { Indented = true });
        w.WriteStartObject();
        w.WriteString("schema", ComparisonReport.Schema);
        w.WriteString("verdict", Gate.VerdictText(exit));
        w.WriteNumber("exitCode", exit);
        w.WriteString("reason", report is not null
            ? report.Accepted ? "accepted" : "comparison-refused"
            : refusal is not null ? "baseline-refused" : Gate.VerdictText(exit));
        w.WriteBoolean("compared", report is not null);
        w.WriteString("kernel", KernelIdentity.Value);
        if (report is not null)
        {
            Export("old", options.OldPath);
            Export("new", options.NewPath);
            w.WriteNumber("listLimit", options.List);
            w.WriteNumber("widthLimit", options.Width);
            report.WriteJson(w);
        }
        else
        {
            w.WriteStartArray("failures");
            w.WriteStringValue(refusal ?? $"the run ended with exit status {exit} before anything was compared; the output says why");
            w.WriteEndArray();
        }
        w.WriteEndObject();

        void Export(string name, string file)
        {
            w.WriteStartObject(name);
            w.WriteString("path", file);
            w.WriteString("sha256", FileDigest.Of(file).ToHex());
            w.WriteEndObject();
        }
    }
}
