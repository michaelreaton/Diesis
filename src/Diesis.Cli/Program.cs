// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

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
/// and <see cref="ResourceGuard.ResourceLimitExitCode"/> (75). A run with gate options,
/// <c>--compare</c>, <c>--seal</c> or <c>--why</c> can also end with <see cref="CheckExport.ExitRefused"/> (3):
/// the kernel accepted the file and what was asked of it does not hold.
/// </para>
/// </remarks>
public static class Program
{
    public static int Main(string[] args)
    {
        ArgumentNullException.ThrowIfNull(args);
        if (KernelStart.Fault() is { } fault)
        {
            Console.Error.WriteLine($"diesis: internal error: {fault}");
            return CheckExport.ExitInternalError;
        }

        if (args.Length >= 1 && args[0] == "--compare")
            return Compare.CompareCommand.Run(args.AsSpan(1), RunGuarded);
        if (args.Length >= 1 && args[0] == "--why")
            return Why.WhyCommand.Run(args.AsSpan(1), RunGuarded);
        if (args.Length >= 1 && args[0] == "--seal")
            return Seal.SealCommand.Run(args.AsSpan(1), RunGuarded);
        if (args.Length >= 1 && args[0] == "--changed")
            return Changed.ChangedCommand.Run(args.AsSpan(1), RunGuarded);
        if (Server.ServerCommand.Takes(args))
            return Server.ServerCommand.Run(args.AsSpan(1));
        if (Project.ProjectCommand.Takes(args))
            return Project.ProjectCommand.Run(args, RunGuarded, PrintUsage);

        // How many threads check: `--jobs N` after the file, or DIESIS_JOBS; one unless asked.
        // The option is taken out here, so that what remains is read as it always was.
        int jobs = 1;
        bool arena = args.Length >= 2 && args[0] == "--arena-export";
        if (args.Length >= 2 && (args[0] == "--check-export" || arena))
        {
            string? asked = Environment.GetEnvironmentVariable("DIESIS_JOBS");
            string source = "DIESIS_JOBS";
            int at = Array.IndexOf(args, "--jobs", 2);
            if (at >= 0)
            {
                if (at + 1 >= args.Length)
                {
                    Console.Error.WriteLine("usage: --jobs takes a number of threads, or auto");
                    return CheckExport.ExitUsage;
                }

                asked = args[at + 1];
                source = "--jobs";
                args = [.. args[..at], .. args[(at + 2)..]];
            }

            if (asked is not null)
            {
                if (CheckExport.ParseJobs(asked) is not { } parsed)
                {
                    Console.Error.WriteLine(
                        $"usage: {source} must be a whole number of threads from 1, or auto, not '{asked}'");
                    return CheckExport.ExitUsage;
                }

                jobs = parsed;
            }

            double second = SecondOpinion.UsualLimit;
            int secondAt = Array.IndexOf(args, "--second", 2);
            if (secondAt >= 0)
            {
                if (secondAt + 1 >= args.Length || SecondOpinion.ParseLimit(args[secondAt + 1]) is not { } limit)
                {
                    Console.Error.WriteLine("usage: --second takes off, all, or a number of seconds such as 10s");
                    return CheckExport.ExitUsage;
                }

                second = limit;
                args = [.. args[..secondAt], .. args[(secondAt + 2)..]];
            }

            if (arena && args.Length != 2)
            {
                Console.Error.WriteLine("usage: --arena-export <file> [--jobs N|auto] [--second off|N|all]");
                return CheckExport.ExitUsage;
            }

            GateOptions? gate = null;
            long? memoryLimit = null;
            if (args.Length > 2)
            {
                gate = GateOptions.Parse(args.AsSpan(2), Console.Error);
                if (gate is null)
                {
                    Console.Error.WriteLine(GateOptions.Usage);
                    return CheckExport.ExitUsage;
                }
                memoryLimit = gate.MemoryLimitBytes;
                // A memory ceiling alone must not turn on fingerprinting or the gate.
                if (!gate.RequiresGate) gate = null;
            }

            int exit = RunGuarded(args[1], () =>
            {
                // Compute the identity before memory pressure can prevent hashing the build.
                if (gate?.JsonPath is not null) _ = KernelIdentity.Value;
                return CheckExport.RunCli(args[1], gate, jobs, memoryLimit, new CheckHost(second) { ReadsArenaHeaders = arena });
            });
            if (gate?.JsonPath is not null && !gate.ReportWritten)
                Gate.WriteBareReport(gate, exit, $"the run ended with exit status {exit} before the gate judged it; the output says why");
            return exit;
        }

        // No option goes with it. What looks like one is not taken for a name that the file does not have.
        if (args.Length > 2 && args[0] == "--show" && !Array.Exists(args[2..], static name => name.StartsWith("--", StringComparison.Ordinal)))
            return RunGuarded(args[1], () => ResourceGuard.TryEnter(Console.Error, out IResourceBudget? budget)
                ? ShowConstant.Run(args[1], args[2..], budget)
                : ResourceGuard.ResourceLimitExitCode);

        Console.Error.WriteLine(Project.ProjectCommand.Usage);
        PrintUsage();
        return CheckExport.ExitUsage;
    }

    private static void PrintUsage()
    {
        Console.Error.WriteLine("usage: diesis --check-export <export.ndjson> [--jobs N|auto] [--second off|N|all]");
        Console.Error.WriteLine(GateOptions.Usage);
        Console.Error.WriteLine(Compare.CompareOptions.Usage);
        Console.Error.WriteLine(Why.WhyOptions.Usage);
        Console.Error.WriteLine(Seal.SealCommand.Usage);
        Console.Error.WriteLine(Changed.ChangedOptions.Usage);
        Console.Error.WriteLine("       diesis --show <export.ndjson> <Name>...");
        Console.Error.WriteLine(Server.ServerCommand.Usage);
    }

    /// <summary>Runs a command and turns whatever it throws into a message and an exit status that is no verdict.</summary>
    /// <param name="path">The file the command is about, for the message that it cannot be read.</param>
    public static int RunGuarded(string path, Func<int> body)
    {
        ArgumentNullException.ThrowIfNull(body);
        try
        {
            return body();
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
