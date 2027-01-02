// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using System.Runtime.ExceptionServices;
using System.Threading;
using Diesis.Cli;
using Diesis.Cli.Session;

namespace Diesis.Kernel;

/// <summary>Checks Lean proofs with a kernel that shares no code with Lean's own.</summary>
public static class ProofChecker
{
    /// <summary>
    /// The Lean version whose rules this package follows. A file from a version with other rules
    /// is declined.
    /// </summary>
    public static string LeanVersion => LeanProfile.Version;

    /// <summary>
    /// Checks every declaration in a file written by lean4export (<c>lake env leanexport</c>) and
    /// returns the verdict. The call blocks until the check is finished. Several checks may run at
    /// the same time.
    /// </summary>
    /// <remarks>
    /// The check runs inside the calling process. It writes nothing to the console and reads no
    /// environment variables. A proof can need gigabytes of memory, and .NET cannot always
    /// recover when memory runs out: the process can end. For files you do not trust, run the
    /// command-line tool in a process of its own, with limits on time and memory.
    /// </remarks>
    /// <param name="exportPath">The path of the export file. <c>gzip</c> may have compressed it.</param>
    /// <param name="options">What to report, and limits for the check.</param>
    /// <exception cref="IOException">The file could not be opened or read, or it is compressed and damaged.</exception>
    /// <exception cref="UnauthorizedAccessException">The file may not be read.</exception>
    /// <exception cref="ArgumentException">A name in <see cref="CheckOptions.Names"/> is not a well-formed Lean name.</exception>
    /// <exception cref="ArgumentOutOfRangeException">The number of threads or the memory limit is not positive.</exception>
    /// <exception cref="OperationCanceledException">The check was cancelled.</exception>
    /// <exception cref="CheckerFaultException">The checker itself failed. This is no verdict.</exception>
    public static CheckResult Check(string exportPath, CheckOptions? options = null)
        => CheckAndKeep(exportPath, options, keep: false, out _);

    internal static CheckResult CheckAndKeep(string exportPath, CheckOptions? options, bool keep, out CheckedBase? kept)
    {
        kept = null;
        ArgumentException.ThrowIfNullOrEmpty(exportPath);
        options ??= new CheckOptions();
        ArgumentOutOfRangeException.ThrowIfLessThan(options.Threads, 1, nameof(options));
        if (options.MemoryLimitBytes is { } limit) ArgumentOutOfRangeException.ThrowIfNegativeOrZero(limit, nameof(options));
        string[] names = CopyNames(options.Names);
        options.CancellationToken.ThrowIfCancellationRequested();

        var host = new LibraryHost(names, keep);
        int exit;
        using (options.CancellationToken.Register(static state => ((CheckCancellation)state!).Request(), host.Stop))
        {
            try
            {
                IResourceBudget? budget = options.MemoryLimitBytes is { } bytes
                    ? new ResourceGuardBudget(ResourceGuard.CreateProcessMemorySampler(), bytes)
                    : null;
                exit = CheckExport.RunFor(host, exportPath, options.Threads, budget);
            }
            catch (OperationCanceledException) when (options.CancellationToken.IsCancellationRequested)
            {
                throw new OperationCanceledException(options.CancellationToken);
            }
            catch (ResourceLimitException)
            {
                return Declined("The process reached the memory limit set for the check.");
            }
            catch (OutOfMemoryException)
            {
                return Declined("There was not enough memory to finish the check.");
            }
            catch (Exception ex) when (ex is not (IOException or UnauthorizedAccessException))
            {
                throw new CheckerFaultException("The checker failed. This is a defect in the checker and no verdict on the file.", ex);
            }
        }

        // The reader's own exception, with its stack: a missing file is the caller's to handle.
        if (host.InputFailure is { } failure) ExceptionDispatchInfo.Throw(failure);

        kept = host.Kept;
        return exit switch
        {
            CheckExport.ExitAccepted when host.WasAccepted
                => new CheckResult(CheckVerdict.Accepted, CheckExport.WhatWasCheckedSentence(host.DeclarationCount), null, host.CheckedTwice, host.SecondOpinion, host.Axioms, host.Declarations),
            CheckExport.ExitRejected => Failed(CheckVerdict.Rejected, host),
            CheckExport.ExitDeclined => Failed(CheckVerdict.Declined, host),
            _ => throw new CheckerFaultException($"The checker ended without a verdict (status {exit})."),
        };
    }

    internal static string[] CopyNames(IReadOnlyCollection<string>? names)
    {
        if (names is null) return [];
        string[] copy = [.. names];
        var scratch = new NameTable();
        foreach (string name in copy)
            if (!LeanName.TryParse(scratch, name, out _))
                throw new ArgumentException($"'{name}' is not a well-formed Lean name.", nameof(names));
        return copy;
    }

    private static CheckResult Failed(CheckVerdict verdict, LibraryHost host)
        => new(verdict, host.Reason ?? "The check ended without a reason.", host.FailedDeclaration, host.CheckedTwice, host.SecondOpinion, [], EmptyDeclarations);

    private static CheckResult Declined(string reason) => new(CheckVerdict.Declined, reason, null, false, "", [], EmptyDeclarations);

    private static readonly IReadOnlyDictionary<string, DeclarationInfo> EmptyDeclarations = new Dictionary<string, DeclarationInfo>().AsReadOnly();
}
