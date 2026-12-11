using System;
using System.IO;
using Diesis.Load;

namespace Diesis.Cli;

/// <summary>
/// The checker as a standalone executable.
/// </summary>
/// <remarks>
/// <para>
/// Deliberately has no benchmark dependency: this is the binary that gets published with
/// NativeAOT so its verdicts can be compared against the JIT's. A kernel whose answers depend on
/// which code generator compiled it has a bug in one of them, and that comparison is only
/// possible if something in the tree can actually be AOT-published.
/// </para>
/// <para>
/// Exit statuses 0, 1 and 2 are verdicts (accepted, rejected, declined) and are produced only
/// by a check that ran to its end. Every other outcome uses a status from the sysexits range
/// so that no caller can read it as a verdict: <see cref="CheckExport.ExitUsage"/> (64),
/// <see cref="CheckExport.ExitNoInput"/> (66), <see cref="CheckExport.ExitInternalError"/> (70)
/// and <see cref="ResourceGuard.ResourceLimitExitCode"/> (75). A run with gate options can also
/// end with <see cref="CheckExport.ExitRefused"/> (3): the kernel accepted the file and the
/// policy refused it.
/// </para>
/// </remarks>
public static class Program
{
    public static int Main(string[] args)
    {
        ArgumentNullException.ThrowIfNull(args);

        if (args.Length == 2 && args[0] == "--check-export")
            return RunGuarded(args[1], budget => CheckExport.Run(args[1], reportTop: 10, resourceBudget: budget));

        if (args.Length > 2 && args[0] == "--check-export")
        {
            // Gate options: targets, an axiom policy, a JSON report, a manifest. A plain check
            // takes none and is unchanged.
            if (GateOptions.Parse(args.AsSpan(2), Console.Error) is not { } gate)
            {
                Console.Error.WriteLine(GateOptions.Usage);
                return CheckExport.ExitUsage;
            }
            int exit = RunGuarded(args[1], budget => CheckExport.Run(args[1], reportTop: 10, resourceBudget: budget, gate: gate));
            if (gate.JsonPath is not null && !gate.ReportWritten)
                Gate.WriteBareReport(gate, exit, $"the run ended with exit status {exit} before the gate judged it; the output says why");
            return exit;
        }

        if (args.Length > 2 && args[0] == "--show")
            return RunGuarded(args[1], budget => ShowConstant.Run(args[1], args[2..], budget));

        Console.Error.WriteLine("usage: diesis --check-export <export.ndjson>");
        Console.Error.WriteLine(GateOptions.Usage);
        Console.Error.WriteLine("       diesis --show <export.ndjson> <Name>...");
        return CheckExport.ExitUsage;
    }

    private static int RunGuarded(string path, Func<IResourceBudget?, int> body)
    {
        if (!ResourceGuard.TryEnter(Console.Error, out IResourceBudget? budget))
            return ResourceGuard.ResourceLimitExitCode;

        try
        {
            // CheckExport.Run owns the single large reduction stack. The show commands do not
            // recurse through terms, so wrapping either path in another stack-sized thread only
            // reserves virtual address space and adds a context switch.
            return body(budget);
        }
        catch (ResourceLimitException ex)
        {
            ResourceGuard.Report(ex, Console.Error);
            return ResourceGuard.ResourceLimitExitCode;
        }
        catch (OutOfMemoryException ex)
        {
            ResourceGuard.ReportOutOfMemory(ex, Console.Error);
            return ResourceGuard.ResourceLimitExitCode;
        }
        catch (ExportFormatException ex)
        {
            // The check reports these itself; the diagnostic commands let them through.
            return CheckExport.ReportUnreadable(ex);
        }
        catch (Exception ex) when (ex is IOException or UnauthorizedAccessException)
        {
            return CheckExport.ReportNoInput(path, ex, Console.Error);
        }
        catch (Exception ex)
        {
            return CheckExport.ReportInternalError(ex, Console.Out, Console.Error);
        }
    }
}
