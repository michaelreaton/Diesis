// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.IO;
using Diesis.Load;

namespace Diesis.Cli;

/// <summary>
/// The program a check runs in: where its report goes, which settings it reads, who may stop it
/// and who hears what it found. This one is the command line, which is the whole process.
/// </summary>
/// <remarks>
/// A check that another program calls shares the console, the environment and everything static
/// with that program and with other checks. It reaches the first two through this alone. Nothing
/// here can turn an answer of the kernel into another one: the driver tells, and asks only what it is to check.
/// </remarks>
internal class CheckHost
{
    public static CheckHost CommandLine { get; } = new();

    protected CheckHost()
    {
    }

    /// <summary>The command line with another limit for the second kernel.</summary>
    public CheckHost(double secondLimit) => SecondLimit = secondLimit;

    /// <summary>Where the report of the check goes. Read once at the start of each check.</summary>
    public virtual TextWriter Out => Console.Out;

    public virtual TextWriter Error => Console.Error;

    /// <summary>
    /// For <c>--arena-export</c>: reads some old and hand-made headers that the Arena's files have
    /// (<see cref="ExportReaderOptions"/>), and prints less about a file that is accepted. Nothing else may depend on it: what is
    /// measured there is the check that everybody gets.
    /// </summary>
    public bool ReadsArenaHeaders { get; init; }

    /// <summary>Whether anybody reads the counts and timings of the report.</summary>
    public virtual bool WantsReport => true;

    /// <summary>The value of a <c>DIESIS_</c> variable, or null when it is not set.</summary>
    public virtual string? Setting(string variable) => Environment.GetEnvironmentVariable(variable);

    /// <summary>A request to end the check without an answer.</summary>
    public virtual CheckCancellation? Stop => null;

    /// <summary>
    /// For <c>--changed</c>: where the export is read, and what need not be checked. Null for a
    /// check of the whole file at the path.
    /// </summary>
    public virtual PartialCheck? Part => null;

    /// <summary>The text of the whole export, when it is in memory and not in a file, for a second kernel to read. It must not change.</summary>
    public virtual (Func<Stream> Open, long Bytes)? WholeText => null;

    /// <summary>How many seconds of processor time a second kernel may take to confirm the verdict.</summary>
    public double SecondLimit { get; } = SecondOpinion.UsualLimit;

    /// <summary>The processor time of this process, by which a limit is measured. Only the difference between two values means anything.</summary>
    public virtual TimeSpan ProcessorTime => Environment.CpuUsage.TotalTime;

    /// <summary>The first kernel has its verdict, and the second one begins. Nobody has to wait for that to see the first.</summary>
    /// <param name="verdict">The verdict of the first kernel.</param>
    /// <param name="atMost">How long the second one may take, in words.</param>
    public virtual void First(string verdict, string atMost) => Out.WriteLine($"FIRST     {verdict} (a second kernel looks at it now, {atMost})");

    /// <summary>Whether a second kernel confirmed the verdict, and what it said or why it said nothing.</summary>
    public virtual void Second(bool confirmed, string said) => Out.WriteLine("SECOND    " + said);

    /// <summary>The second kernel contradicts the first, so the file is declined.</summary>
    public virtual void Disagreement(string? declaration, string reason)
    {
    }

    /// <summary>A declaration that was rejected or could not be finished, in file order.</summary>
    public virtual void Problem(string declaration, string reason)
    {
    }

    /// <summary>The export could not be loaded, which is the verdict.</summary>
    public virtual void Unreadable(ExportFormatException problem)
    {
    }

    /// <summary>The file could not be opened or read, so there is no verdict.</summary>
    public virtual void NoInput(Exception problem)
    {
    }

    /// <summary>Every declaration was checked and accepted. Called on the thread of the check, before it ends.</summary>
    public virtual void Accepted(ExportFile file, TypeChecker checker, IResourceBudget? budget)
        => CheckExport.WhenAccepted?.Invoke(file, checker, budget);

    public void ThrowIfStopped()
    {
        if (Stop is { Requested: true }) throw new OperationCanceledException("The caller stopped the check.");
    }
}
