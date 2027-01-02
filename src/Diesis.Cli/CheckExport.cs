// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Diagnostics;
using System.Globalization;
using System.IO;
using System.Linq;
using Diesis.Load;

namespace Diesis.Cli;

/// <summary>
/// Checks every declaration of a Lean export in file order and reports the verdict on the file.
/// </summary>
/// <remarks>
/// <para>
/// Definitions, theorems, opaque constants and quotients go to the kernel's
/// <see cref="TypeChecker.AddDeclaration"/> and <see cref="TypeChecker.AddQuot"/>; axioms are
/// admitted once their type is checked, and counted. For an inductive record the kernel checks
/// the family and derives its recursors, and the driver then requires every recursor the record
/// states to be the derived one: identical, or definitionally equal with the same counts, flags
/// and computation rules. A family whose record disagrees is withdrawn and rejected.
/// </para>
/// <para>
/// The exit status is the verdict on the whole file (<see cref="ExitCodeFor"/>). The rest of the
/// report, the counts, timings and caches, is for the person running it.
/// </para>
/// </remarks>
public static class CheckExport
{
    internal enum DeclarationVerdict
    {
        Accepted,
        Failed,
        Budgeted,
    }

    /// <summary>Every declaration was checked and accepted.</summary>
    public const int ExitAccepted = 0;

    /// <summary>A declaration is not valid, or the file is not a well-formed export.</summary>
    public const int ExitRejected = 1;

    /// <summary>
    /// No verdict: something could not be checked, so the file is neither vouched for nor
    /// condemned.
    /// </summary>
    public const int ExitDeclined = 2;

    /// <summary>The command line was not understood (sysexits <c>EX_USAGE</c>). No verdict.</summary>
    public const int ExitUsage = 64;

    /// <summary>The input file could not be opened or read (sysexits <c>EX_NOINPUT</c>). No verdict.</summary>
    public const int ExitNoInput = 66;

    /// <summary>
    /// The checker itself failed: an exception that is not one of the kernel's answers (sysexits
    /// <c>EX_SOFTWARE</c>). No verdict, whatever had been checked before it.
    /// </summary>
    public const int ExitInternalError = 70;

    /// <summary>
    /// Refused by the gate's policy: the kernel accepted every declaration, but a target is
    /// missing, is of another kind, states something else or depends on an axiom that is not
    /// allowed; or the manifest given cannot be used. Produced only when gate options are
    /// given, never by a plain check, and never to be read as accepted.
    /// </summary>
    public const int ExitRefused = 3;

    /// <summary>
    /// Called with each declaration's name just before it is checked. Tests use it to raise a
    /// fault inside the per-declaration check, which no valid kernel path does on purpose.
    /// </summary>
    internal static Action<string>? BeforeDeclarationForTesting { get; set; }

    /// <summary>
    /// Called before each round on several threads: whether it is the last, and the checker whose
    /// forks do the work.
    /// </summary>
    internal static Action<bool, TypeChecker>? BeforeRoundForTesting { get; set; }

    /// <summary>The room of a worker, when set, in place of the one that follows from the size of the file.</summary>
    internal static int? ValueRoomForTesting { get; set; }

    /// <summary>
    /// Set by a test in place of <see cref="FirstThreadMs"/>, so that its answer does not depend on how busy the computer is.
    /// </summary>
    internal static long? FirstThreadMsForTesting { get; set; }

    /// <summary>
    /// The largest the reader's term table may grow, when set. Tests use a small table to reach
    /// what a file with more distinct terms than the real one holds does.
    /// </summary>
    internal static int? TermTableSlotsForTesting { get; set; }

    /// <summary>
    /// Called with the file and the checker that accepted it, at the end of a check that accepted
    /// every declaration. Set by <see cref="QuietCheck"/> alone, for the
    /// commands that report on such a file. It cannot change the verdict.
    /// </summary>
    internal static Action<ExportFile, TypeChecker, IResourceBudget?>? WhenAccepted { get; set; }

    /// <summary>How many checks in this process have started threads for their rounds.</summary>
    internal static int RoundThreadsStarted { get; private set; }

    /// <summary>The verdict on a whole file, as a process exit code.</summary>
    /// <param name="rejected">
    /// Declarations found invalid while every earlier declaration had been checked. A failure
    /// after an unchecked declaration may only be its consequence and is counted in
    /// <paramref name="undecided"/> instead.
    /// </param>
    /// <param name="undecided">
    /// Declarations that were declined, failed after one that was, or were not reached.
    /// </param>
    /// <remarks>
    /// Accepting means every declaration was checked by this kernel. A file with anything left
    /// undecided is declined however much of it passed, because "accepted" from a proof checker
    /// is a statement about the whole file.
    /// </remarks>
    internal static int ExitCodeFor(int rejected, int undecided)
        => rejected > 0 ? ExitRejected
         : undecided > 0 ? ExitDeclined
         : ExitAccepted;

    /// <summary>Stops a run immediately after one exact declaration name has been processed.</summary>
    internal sealed class DeclarationStopper(
        string target,
        TextWriter output,
        long? targetWork = null,
        long? targetFuel = null)
    {
        private readonly long? _targetWork = targetWork;
        private readonly long? _targetFuel = targetFuel;

        public bool HasTarget => target.Length > 0;

        public IDisposable ApplyTargetWork(
            string declaration,
            Func<long> getWorkLimit,
            Action<long> setWorkLimit)
        {
            if (_targetWork is not long targetWork
                || !Matches(declaration))
            {
                return NoopScope.Instance;
            }

            long previous = getWorkLimit();
            setWorkLimit(targetWork);
            return new RestoreScope<long>(previous, setWorkLimit);
        }

        public IDisposable ApplyTargetFuel(
            string declaration,
            Func<long> getFuelLimit,
            Action<long> setFuelLimit)
        {
            if (_targetFuel is not long targetFuel
                || !Matches(declaration))
            {
                return NoopScope.Instance;
            }

            long previous = getFuelLimit();
            setFuelLimit(targetFuel);
            return new RestoreScope<long>(previous, setFuelLimit);
        }

        public bool TryStop(
            string declaration,
            DeclarationVerdict verdict,
            int oneBasedIndex,
            int declarationCount)
        {
            if (!Matches(declaration))
                return false;

            string verdictText = verdict.ToString().ToLowerInvariant();
            output.WriteLine(FormattableString.Invariant(
                $"  STOP target={target} verdict={verdictText} index={oneBasedIndex}/{declarationCount}"));
            output.Flush();
            return true;
        }

        public bool TryStop(
            string declaration,
            DeclarationVerdict verdict,
            int oneBasedIndex,
            int declarationCount,
            long fuelBurned,
            long traverseSteps,
            long elapsedMs)
        {
            if (!Matches(declaration))
                return false;

            string verdictText = verdict.ToString().ToLowerInvariant();
            output.WriteLine(FormattableString.Invariant(
                $"  STOP target={target} verdict={verdictText} index={oneBasedIndex}/{declarationCount} fuel={fuelBurned} traverse={traverseSteps} elapsedMs={elapsedMs}"));
            output.Flush();
            return true;
        }

        private bool Matches(string declaration)
            => MatchesTarget(target, declaration);

        private sealed class RestoreScope<T>(T previous, Action<T> restore) : IDisposable
        {
            private bool _disposed;

            public void Dispose()
            {
                if (_disposed)
                    return;

                restore(previous);
                _disposed = true;
            }
        }

        private sealed class NoopScope : IDisposable
        {
            public static NoopScope Instance { get; } = new();

            public void Dispose()
            {
            }
        }
    }

    /// <summary>Measures substitution sharing globally or for one exact declaration.</summary>
    internal sealed class DeclarationSharingProbe(string setting, TextWriter output)
    {
        public bool MeasureGlobally => setting == "1";

        public string Target => MeasureGlobally ? "" : setting;

        public bool BeginTarget(string declaration)
        {
            bool matches = Target.Length > 0
                && string.Equals(Target, declaration, StringComparison.Ordinal);
            if (matches)
                Subst.MeasureSharing = true;
            return matches;
        }

        public void CompleteTarget(
            string declaration,
            bool measured,
            long traverseSteps,
            long revisitedSteps)
        {
            if (!measured)
                return;

            Subst.MeasureSharing = false;
            double percent = traverseSteps == 0 ? 0 : 100.0 * revisitedSteps / traverseSteps;
            output.WriteLine(FormattableString.Invariant(
                $"  SHARING target={declaration} revisited={revisitedSteps} traverse={traverseSteps} percent={percent:F1}%"));
            output.Flush();
        }
    }

    /// <summary>Writes every actionable failure and budget exhaustion as they happen.</summary>
    /// <remarks>
    /// A missing declaration causes dependent declarations to fail too. Those cascades are useful
    /// in the final histogram but are not candidates for the first actionable failure.
    /// </remarks>
    internal sealed class FirstProblemReporter(TextWriter output)
    {
        private bool _reportedFailure;
        private bool _reportedBudget;

        public void ReportFailure(
            string declaration,
            string reason,
            int declarationIndex,
            int declarationCount)
        {
            string cause = CauseOf(reason);
            if (cause == CascadeCause)
                return;

            string label = _reportedFailure ? "FAILURE ROOT" : "FIRST FAILURE";
            output.WriteLine(
                $"  !! {label}: {declaration} index={declarationIndex}/{declarationCount} " +
                $"[{cause}] {Truncate(reason)}");
            output.Flush();
            _reportedFailure = true;
        }

        public void ReportBudget(
            string declaration,
            string reason,
            int declarationIndex,
            int declarationCount)
        {
            string label = _reportedBudget ? "BUDGET ROOT" : "FIRST BUDGET EXHAUSTION";
            output.WriteLine(
                $"  !! {label}: {declaration} index={declarationIndex}/{declarationCount} " +
                Truncate(reason));
            output.Flush();
            _reportedBudget = true;
        }
    }

    /// <summary>
    /// Streams the first slow declarations and any later declaration that enters the rolling top set.
    /// </summary>
    internal sealed class SlowDeclarationReporter(TextWriter output, int capacity)
    {
        private readonly List<long> _topMilliseconds = capacity > 0
            ? new List<long>(capacity)
            : throw new ArgumentOutOfRangeException(nameof(capacity));

        public int Count { get; private set; }
        public long TotalMilliseconds { get; private set; }

        public void Report(
            long milliseconds,
            long traverseSteps,
            string declaration,
            int declarationIndex,
            int declarationCount)
        {
            Count++;
            TotalMilliseconds += milliseconds;

            bool enteredTopSet;
            if (_topMilliseconds.Count < capacity)
            {
                _topMilliseconds.Add(milliseconds);
                enteredTopSet = true;
            }
            else
            {
                int shortestIndex = 0;
                for (int i = 1; i < _topMilliseconds.Count; i++)
                {
                    if (_topMilliseconds[i] < _topMilliseconds[shortestIndex])
                        shortestIndex = i;
                }

                enteredTopSet = milliseconds > _topMilliseconds[shortestIndex];
                if (enteredTopSet)
                    _topMilliseconds[shortestIndex] = milliseconds;
            }

            if (enteredTopSet)
            {
                output.WriteLine(
                    $"  SLOW {milliseconds / 1000.0,7:F1}s  {traverseSteps,14:N0} steps  " +
                    $"{declaration} index={declarationIndex}/{declarationCount}");
                output.Flush();
            }

            if (Count == capacity)
            {
                output.WriteLine(
                    $"  SLOW ... rolling top {capacity} is full; " +
                    "later declarations print only when they enter it");
                output.Flush();
            }
        }
    }

    /// <summary>
    /// Runs the check on a worker with a large stack.
    /// </summary>
    /// <remarks>
    /// <para>
    /// <c>Whnf</c>, <c>IsDefEq</c> and inference recurse on the thread's stack, and the kernel
    /// declines a declaration when the stack runs out (see <c>TypeChecker.Burn</c>). So the
    /// stack size is the recursion bound, and the largest the thread API accepts is used.
    /// Evaluating a numeral built by <c>n</c> nested <c>+ 1</c> needs <c>n</c> levels of
    /// <c>Whnf</c>, as it does in Lean's kernel, and the Arena has tests with 2^19.
    /// </para>
    /// <para>
    /// This reserves address space, not memory: pages are committed only as the recursion
    /// reaches them.
    /// </para>
    /// <para>
    /// Whatever the worker throws is rethrown on the calling thread, where
    /// <see cref="Program"/> turns it into an exit status. An exception left unhandled on the
    /// worker would end the process with the runtime's own status and no explanation.
    /// </para>
    /// </remarks>
    internal static int Run(
        string path, int reportTop, IResourceBudget? resourceBudget = null, GateOptions? gate = null, int jobs = 1)
    {
        ArgumentOutOfRangeException.ThrowIfLessThan(jobs, 1);
        return RunOnWorker(() => RunWithJobs(path, reportTop, resourceBudget, gate, jobs, CheckHost.CommandLine));
    }

    /// <summary>
    /// The check for a program that calls it (<c>Diesis.Kernel</c>): the one of
    /// <c>--check-export</c>, with <paramref name="host"/> in the place of the process.
    /// </summary>
    internal static int RunFor(CheckHost host, string path, int jobs, IResourceBudget? resourceBudget)
        => RunOnWorker(() =>
        {
            // The numbers in a reason are written the same way whatever the calling program's language.
            CultureInfo.CurrentCulture = CultureInfo.InvariantCulture;
            return RunWithJobs(path, 10, resourceBudget, null, jobs, host);
        });

    // A seal runs inside the accepting worker, with its reserved stack and its memory ceiling.
    internal static int Replay(Seal.SealReplay replay, IResourceBudget? budget)
        => RunWithJobs("", 10, budget, null, 1, replay);

    internal static int RunCli(
        string path, GateOptions? gate, int jobs, long? memoryLimit, bool arena = false, CheckHost? host = null)
    {
        // Reserve the worker stack before sizing RLIMIT_AS from the process footprint.
        // The stack's untouched virtual pages are not resident memory.
        return RunOnWorker(() => ResourceGuard.TryEnter(Console.Error, out IResourceBudget? budget, memoryLimit)
            ? RunWithJobs(path, 10, budget, gate, jobs, host ?? CheckHost.CommandLine, arena)
            : ResourceGuard.ResourceLimitExitCode);
    }

    private static int RunOnWorker(Func<int> check)
    {
        KernelStart.Require();
        int exit = ExitInternalError;
        long workerValueCheckerOps = 0;
        System.Runtime.ExceptionServices.ExceptionDispatchInfo? failure = null;
        var worker = new System.Threading.Thread(
            () =>
            {
                try
                {
                    LastRunValueCheckerOperations = 0;
                    exit = check();
                    workerValueCheckerOps = LastRunValueCheckerOperations;
                }
                catch (Exception ex)
                {
                    workerValueCheckerOps = LastRunValueCheckerOperations;
                    failure = System.Runtime.ExceptionServices.ExceptionDispatchInfo.Capture(ex);
                }
            },
            maxStackSize: int.MaxValue);

        worker.Start();
        worker.Join();
        _threadCliValueCheckerOps += workerValueCheckerOps;
        failure?.Throw();

        return exit;
    }

    /// <summary>
    /// An exception from inside the check of one declaration that is not one of the kernel's
    /// answers: not a rejection (<see cref="TypeCheckException"/>, <see cref="InductiveException"/>),
    /// not a declined declaration (<see cref="BudgetExceededException"/>), and not a resource
    /// stop. It means the checker is broken, so the run ends without a verdict.
    /// </summary>
    internal sealed class CheckerFaultException(string declaration, int index, int count, Exception inner)
        : Exception($"the checker failed while checking {declaration} (declaration {index} of {count})", inner)
    {
        public string Declaration { get; } = declaration;
    }

    /// <summary>Reports a fault in the checker itself. Never a verdict.</summary>
    internal static int ReportInternalError(Exception ex, TextWriter output, TextWriter error)
    {
        string where = ex is CheckerFaultException fault
            ? fault.Message
            : "the checker failed outside the check of any declaration";
        Exception cause = ex is CheckerFaultException { InnerException: { } inner } ? inner : ex;

        output.WriteLine();
        output.WriteLine($"INTERNAL ERROR  {where}: {cause.GetType().FullName}: {cause.Message}");
        output.WriteLine("  This is a defect in the checker, not a verdict on the file. No verdict was reached.");
        output.Flush();
        error.WriteLine($"INTERNAL ERROR  {where}");
        error.WriteLine(cause.ToString());
        error.Flush();
        return ExitInternalError;
    }

    /// <summary>The input could not be opened or read. Not a verdict on its contents.</summary>
    internal static int ReportNoInput(string path, Exception ex, TextWriter error)
    {
        error.WriteLine($"diesis: cannot read {path}: {ex.Message}");
        error.Flush();
        return ExitNoInput;
    }

    /// <summary>
    /// What the verdict on an accepted file rests on. A file without a declaration has nothing wrong in it and is
    /// accepted, and whoever expects a proof there has to be told.
    /// </summary>
    internal static string WhatWasChecked(int declarations)
        => declarations == 0 ? "the file has no declaration, so nothing was checked" : "every declaration was checked";

    /// <summary>The same as a sentence of its own.</summary>
    internal static string WhatWasCheckedSentence(int declarations)
        => declarations == 0 ? "The file has no declaration, so nothing was checked." : "Every declaration was checked.";

    /// <summary>The verdict on a file the reader would not load.</summary>
    /// <remarks>
    /// A format this reader was not written against is declined: it may be a perfectly good
    /// proof. So is a file with more distinct terms than the term table can hold, one with an
    /// annotation inside an inductive type or a quotient constant, and one for which its version of
    /// Lean may run compiled code. Everything
    /// else is a file that states something no valid export states, including a declaration
    /// marked unsafe or partial, and that is a rejection.
    /// </remarks>
    internal static int ReportUnreadable(ExportFormatException ex, TextWriter? output = null)
    {
        (string line, int exit) = Unreadable(ex);
        (output ?? Console.Out).WriteLine(line);
        return exit;
    }

    private static (string Line, int Exit) Unreadable(ExportFormatException ex) => ex.Code switch
    {
        ExportErrorCode.BadHeader =>
            ($"DECLINED  the export is in a format this checker does not read: {ex.Message}", ExitDeclined),
        ExportErrorCode.TermTableFull =>
            ($"DECLINED  the export has more distinct terms than this checker can hold: {ex.Message}", ExitDeclined),
        ExportErrorCode.AnnotatedDeclaration =>
            ($"DECLINED  the export has annotations where this checker does not keep them: {ex.Message}", ExitDeclined),
        ExportErrorCode.Compressed =>
            ($"DECLINED  the export is compressed: {ex.Message}", ExitDeclined),
        ExportErrorCode.NeedsNativeCode =>
            ($"DECLINED  the export may need compiled code to be run, which this checker never does: {ex.Message}", ExitDeclined),
        _ => ($"REJECTED  the export is not well formed: {ex.Message}", ExitRejected),
    };

    /// <summary>
    /// Whether the collector's dynamic adaptation to application size is on, as the runtime
    /// itself reports the settings it started with. The project turns it off; reported from
    /// the running process so that a build which lost the setting says so.
    /// </summary>
    internal static bool CollectorAdapts() =>
        GC.GetConfigurationVariables().TryGetValue("GCDynamicAdaptationMode", out object? mode)
        && Convert.ToInt64(mode, CultureInfo.InvariantCulture) != 0;

    /// <summary>
    /// The most a heap may allocate in its young generation before a collection, in bytes, as
    /// the runtime reports the setting it started with; the project sets it.
    /// </summary>
    internal static long CollectorYoungBudget() =>
        GC.GetConfigurationVariables().TryGetValue("GCGen0MaxBudget", out object? budget)
            ? Convert.ToInt64(budget, CultureInfo.InvariantCulture)
            : 0;

    /// <summary>
    /// The heaps of the collector, as the runtime reports them: one for each processor, and
    /// not more than the project allows.
    /// </summary>
    internal static long CollectorHeaps() =>
        GC.GetConfigurationVariables().TryGetValue("HeapCount", out object? heaps)
            ? Convert.ToInt64(heaps, CultureInfo.InvariantCulture)
            : 0;

    internal static string FormatSubstMemory(SubstRetention retained)
    {
        const double MiB = 1024.0 * 1024.0;
        return $"SubstMem {retained.TrackedBytes / MiB,7:N1}   MB tracked retained " +
               $"(work {retained.WorkStackBytes / MiB:N1}, " +
               $"results {retained.ResultStackBytes / MiB:N1}, " +
               $"memo estimate {retained.MemoBytes / MiB:N1}, " +
               $"slots {retained.PooledSlots}, releases {retained.PoolReleases:N0}, " +
               $"trims {retained.PoolTrims:N0})";
    }

    internal static string FormatCacheMemory(CacheRetention retained)
    {
        const double MiB = 1024.0 * 1024.0;
        return $"CacheMem {retained.TrackedBytes / MiB,7:N1}   MB tracked retained " +
               $"(whnf {retained.WhnfBytes / MiB:N1}, " +
               $"whnf-core {retained.WhnfCoreBytes / MiB:N1}, " +
               $"infer {retained.InferBytes / MiB:N1}, " +
               $"infer-only {retained.InferOnlyBytes / MiB:N1}, " +
               $"defeq {retained.DefEqBytes / MiB:N1}, " +
               $"const-level {retained.ConstLevelBytes / MiB:N1}, " +
               $"local-context {retained.LocalContextBytes / MiB:N1}, " +
               $"entries {retained.TotalEntries:N0}, " +
               $"high-water {retained.MaxEntries:N0}, " +
               $"evictions {retained.Evictions:N0})";
    }

    /// <summary>The numbers a caller set in the environment. Null means unset.</summary>
    internal readonly record struct LimitSettings(
        long? Fuel,
        long? Work,
        long? CacheEntries,
        long? Declarations,
        long? SlowMilliseconds,
        long? TargetFuel,
        long? TargetWork,
        long? EarlyArgumentSteps,
        long? RunTerms,
        long? ForkRunTerms = null,
        long? ForkChunk = null,
        long? PolyCacheThreshold = null,
        long? FirstThreadSteps = null);

    /// <summary>
    /// The terms a run of declarations may leave for its next declaration, unless
    /// <c>DIESIS_RUN_TERMS</c> says otherwise (<see cref="TypeChecker.RunTerms"/>). A bound on
    /// memory, not on what is checked: measured beside 65,536, 16,777,216 and no bound in
    /// docs/performance.md.
    /// </summary>
    internal const int DefaultRunTerms = 1 << 20;

    /// <summary>
    /// The steps the checks before the first round on several threads may take on the thread
    /// that admits, in the Arena's mode, unless <c>DIESIS_FIRST_THREAD_STEPS</c> says
    /// otherwise. About what starting the threads and their checkers costs, so a file that
    /// takes fewer never pays for them, and one that takes more pays little more than before.
    /// </summary>
    internal const long DefaultFirstThreadSteps = 1 << 17;

    /// <summary>
    /// The steps every later round but the last may take on that thread before the others
    /// join it. The checker that admits goes on in one session from round to round. The others
    /// begin where they know little, and find again what it knows: that costs more than nearly
    /// all of the many rounds of a library would gain by being shared out.
    /// </summary>
    internal const long RoundFirstSteps = 1 << 18;

    // The term kernel keeps nothing on that thread from round to round.
    private const long RoundFirstStepsOfTermKernel = 1 << 15;

    // A step has no fixed cost: one of the arithmetic of the kernel can take seconds. The
    // default limits therefore also end after this long, before the threads start and in a
    // later round.
    private const long FirstThreadMs = 1_000;
    private const long RoundFirstMs = 1_000;
    private const long RoundFirstMsOfTermKernel = 100;

    // How long an admission may take while what it can read is still unchecked. One that takes
    // longer is begun again after those checks, without a limit.
    private const long AheadMs = 3_000;

    // How many steps a check may take in a last round that is not in file order, before it is
    // put off to the end of the round. In all of Mathlib none takes that many, and two take a quarter.
    internal const long DefaultStepsBeforePostponed = 1 << 20;
    internal static long StepsBeforePostponed { get; set; } = DefaultStepsBeforePostponed;

    /// <summary>
    /// About how many terms of the file one session of a fork goes through before it is full,
    /// for each term the session may keep (<see cref="TypeChecker.ForkRunTerms"/>): 7 in 32.
    /// On all of Mathlib with eight threads, chunks of 1.1, 1.6 and 2.4 million terms took
    /// 136.1, 135.9 and 137.6 billion instructions, and file order 138.8.
    /// </summary>
    /// <remarks>
    /// A session longer than the default one goes through many chunks. Theirs is the size at which
    /// related declarations lie together, and does not grow with the session.
    /// </remarks>
    internal static long RelatedChunkTerms(int forkRunTerms) => Math.Min(forkRunTerms, TypeChecker.DefaultForkRunTerms) * 7L / 32;

    /// <summary>
    /// For how many values each worker makes room, or zero for sessions of the default length.
    /// </summary>
    /// <remarks>
    /// <para>
    /// A session that ends makes its worker find again what it knew. One that lasts for the
    /// worker's whole share of the file costs less, if its tables need not grow for it. Mathlib
    /// makes 0.42 values for each of its terms, and its workers between 0.9 and 1.25 times their share.
    /// </para>
    /// <para>
    /// Two things have to fit. What the workers fill must stay a sixth below the use at which the
    /// collector calls memory scarce, or it is not worth the danger of swapping. And what they
    /// reserve counts against the limit that the collector keeps to, which in a container is three
    /// quarters of the container's, though part of it is never touched.
    /// </para>
    /// </remarks>
    /// <param name="terms">The terms of the file.</param>
    /// <param name="jobs">The workers.</param>
    /// <param name="limit">The most the process may reserve, in bytes.</param>
    /// <param name="scarce">The use of the machine or the container at which memory is scarce.</param>
    /// <param name="used">What of it is in use, by this process or another.</param>
    internal static int LongSessionRoom(long terms, int jobs, long limit, long scarce, long used)
    {
        long room = (long)System.Numerics.BitOperations.RoundUpToPowerOf2((ulong)Math.Max(1, terms / (2L * jobs)));
        room = Math.Min(room, TypeChecker.MostValueRoom);
        for (; room > DefaultRunTerms; room >>= 1)
        {
            long values = Math.Min(terms * 42 / 100, room * 7 / 8 * jobs);
            bool filled = values * BytesFilledForValue + jobs * BytesOfAWorker <= scarce - scarce / 6 - used;
            bool reserved = (room * TypeChecker.BytesReservedForValue + BytesOfAWorker) * jobs <= limit - limit / 16 - used;
            if (filled && reserved) return (int)room;
        }
        return 0;
    }

    // Measured on Mathlib: 48 million values took 5 GB more than sessions of the default length,
    // and the tables that do not follow the session take about 200 MB for each worker.
    private const int BytesFilledForValue = 112;
    private const long BytesOfAWorker = 200_000_000;

    /// <summary>What of the memory the process may use is in use, by this process or another.</summary>
    private static long MemoryInUse()
    {
        // The collector looks at the machine or the container only when it collects.
        GCMemoryInfo last = GC.GetGCMemoryInfo();
        long now = GC.GetTotalMemory(false);
        long used = Math.Max(now, last.MemoryLoadBytes + Math.Max(0, now - last.HeapSizeBytes));
        // In a container the machine may have more to give than the container allows.
        return ResourceGuard.TryReadMachineAvailableBytes(out long available)
            ? Math.Max(used, last.TotalAvailableMemoryBytes - available) : used;
    }

    // Up to this many terms a file is swept for what its admissions can reach, and begins on the
    // first thread. A larger one needs the threads, so its admissions do not wait for checks.
    private const int SweptTerms = 1 << 20;

    // The parallel decoder repays its threads and buffers only on files larger than this.
    private const long SequentialReadBytes = 16 * 1024 * 1024;

    // The term kernel retains its measured chunk size. Value workers can share
    // the checked types of adjacent declarations over much longer runs.
    private const int TermKernelForkChunk = 16;

    /// <summary>
    /// Reads the numeric switches: <c>DIESIS_FUEL</c>, <c>DIESIS_WORK</c>, <c>DIESIS_CACHE</c>,
    /// <c>DIESIS_LIMIT</c>, <c>DIESIS_SLOW</c>, <c>DIESIS_TARGET_FUEL</c>,
    /// <c>DIESIS_TARGET_WORK</c>, <c>DIESIS_EARLY_ARGUMENT_STEPS</c>, <c>DIESIS_RUN_TERMS</c>
    /// and <c>DIESIS_FIRST_THREAD_STEPS</c>.
    /// Unset means the default.
    /// A value that is set and is not a whole number in range is refused, because ignoring it
    /// would run without the setting the caller believes is in force.
    /// </summary>
    internal static LimitSettings? ReadLimitSettings(CheckHost host)
    {
        bool ok = true;
        long? Read(string variable, long min, long max)
        {
            string? text = host.Setting(variable);
            if (text is null) return null;
            if (long.TryParse(text, NumberStyles.None, CultureInfo.InvariantCulture, out long value)
                && value >= min && value <= max)
                return value;
            host.Error.WriteLine($"usage: {variable} must be a whole number from {min} to {max}, not '{text}'");
            ok = false;
            return null;
        }

        var settings = new LimitSettings(
            Read("DIESIS_FUEL", 1, long.MaxValue),
            Read("DIESIS_WORK", 1, long.MaxValue),
            Read("DIESIS_CACHE", 1, int.MaxValue),
            Read("DIESIS_LIMIT", 1, int.MaxValue),
            Read("DIESIS_SLOW", 0, long.MaxValue),
            Read("DIESIS_TARGET_FUEL", 1, long.MaxValue),
            Read("DIESIS_TARGET_WORK", 1, long.MaxValue),
            Read("DIESIS_EARLY_ARGUMENT_STEPS", 0, long.MaxValue),
            Read("DIESIS_RUN_TERMS", 0, int.MaxValue),
            Read("DIESIS_FORK_RUN_TERMS", 0, int.MaxValue),
            Read("DIESIS_FORK_CHUNK", 1, int.MaxValue),
            Read("DIESIS_POLY_CACHE", 0, 255),
            Read("DIESIS_FIRST_THREAD_STEPS", 0, long.MaxValue));
        return ok ? settings : null;
    }

    internal static ReducibilityKind ReducibilityOf(ReducibilityHint hint) => hint.Kind switch
    {
        ReducibilityHintKind.Opaque => ReducibilityKind.Opaque,
        ReducibilityHintKind.Abbrev => ReducibilityKind.Abbrev,
        _ => ReducibilityKind.Regular,
    };

    internal static uint? HeightOf(ReducibilityHint hint) => hint.Kind == ReducibilityHintKind.Regular ? hint.Height : null;

    /// <summary>Enters every name into the table that a check hands the kernel to look up by itself.</summary>
    internal static void NamesKnownToKernel(NameTable names)
    {
        BuiltinNamesOf(names);
        EagerReduceOf(names);
        QuotNamesOf(names);
    }

    internal static NameId EagerReduceOf(NameTable names) => names.FromParts("eagerReduce");

    internal static QuotNames QuotNamesOf(NameTable names) => new(
        Quot: names.FromParts("Quot"),
        Mk: names.FromParts("Quot", "mk"),
        Lift: names.FromParts("Quot", "lift"),
        Ind: names.FromParts("Quot", "ind"),
        Eq: names.FromParts("Eq"));

    /// <summary>
    /// The names of the built-ins in an export's name table. <c>FromParts</c> interns, so this
    /// resolves to the ids the export already created rather than making new ones.
    /// </summary>
    internal static BuiltinNames BuiltinNamesOf(NameTable names) => new()
    {
        Nat = names.FromParts("Nat"),
        NatZero = names.FromParts("Nat", "zero"),
        NatSucc = names.FromParts("Nat", "succ"),
        Bool = names.FromParts("Bool"),
        BoolFalse = names.FromParts("Bool", "false"),
        BoolTrue = names.FromParts("Bool", "true"),
        NatAdd = names.FromParts("Nat", "add"),
        NatSub = names.FromParts("Nat", "sub"),
        NatMul = names.FromParts("Nat", "mul"),
        NatDiv = names.FromParts("Nat", "div"),
        NatMod = names.FromParts("Nat", "mod"),
        NatPow = names.FromParts("Nat", "pow"),
        NatGcd = names.FromParts("Nat", "gcd"),
        NatBeq = names.FromParts("Nat", "beq"),
        NatBle = names.FromParts("Nat", "ble"),
        NatLand = names.FromParts("Nat", "land"),
        NatLor = names.FromParts("Nat", "lor"),
        NatXor = names.FromParts("Nat", "xor"),
        NatShiftLeft = names.FromParts("Nat", "shiftLeft"),
        NatShiftRight = names.FromParts("Nat", "shiftRight"),
        NatPred = names.FromParts("Nat", "pred"),
        NatBitwise = names.FromParts("Nat", "bitwise"),
        CharOfNat = names.FromParts("Char", "ofNat"),
        // `String.ofList`, not `String.mk`: a kernel rule may not depend on a constant that
        // happens to have been declared yet, and `String.ofList` is in `Init.Prelude` right
        // after the structure, before anything that could mention a string.
        StringOfList = names.FromParts("String", "ofList"),
        OptParam = names.FromParts("optParam"),
        AutoParam = names.FromParts("autoParam"),
        OutParam = names.FromParts("outParam"),
        SemiOutParam = names.FromParts("semiOutParam"),
        StringType = names.FromParts("String"),
        CharType = names.FromParts("Char"),
        ListType = names.FromParts("List"),
        ListNil = names.FromParts("List", "nil"),
        ListCons = names.FromParts("List", "cons"),
        ByteArrayMk = names.FromParts("ByteArray", "mk"),
        ArrayMk = names.FromParts("Array", "mk"),
        ByteType = names.FromParts("UInt8"),
        UInt8OfNat = names.FromParts("UInt8", "ofNat"),
        Not = names.FromParts("Not"),
        Eq = names.FromParts("Eq"),
        LeLe = names.FromParts("LE", "le"),
        InstLENat = names.FromParts("instLENat"),
        NatDecLe = names.FromParts("Nat", "decLe"),
        NatDecEq = names.FromParts("Nat", "decEq"),
        BoolDecEq = names.FromParts("Bool", "decEq"),
        Ite = names.FromParts("ite"),
        Dite = names.FromParts("dite"),
        DecidableDecide = names.FromParts("Decidable", "decide"),
        NatDivGo = names.FromParts("Nat", "div", "go"),
        NatModCoreGo = names.FromParts("Nat", "modCore", "go"),
        WellFoundedNatFix = names.FromParts("WellFounded", "Nat", "fix"),
    };

    /// <summary>
    /// Checks on one thread, or first on several when the caller asked for that and nothing it
    /// asked for needs one (<see cref="WhyOnOneThread"/>).
    /// </summary>
    /// <remarks>
    /// The check on several threads can end in one way only, with the file accepted. On
    /// anything else it is abandoned and the file is checked again on one thread, from the
    /// start: a rejection, a declined declaration and every report about them are the
    /// single-threaded check's and no other's (docs/design.md, section 11). The gate judges a file
    /// after it was accepted, so it can refuse one that several threads checked.
    /// </remarks>
    private static int RunWithJobs(
        string path, int reportTop, IResourceBudget? resourceBudget, GateOptions? gateOptions, int jobs, CheckHost host, bool arena = false)
    {
        if (jobs > 1)
        {
            if (ReadLimitSettings(host) is not { } limits)
                return ExitUsage;

            // What does not end as accepted on several threads is read again.
            string? once = host.Part is null && !CanReadAgain(path) ? "the export can be read only once" : null;
            if ((once ?? WhyOnOneThread(limits, resourceBudget, gateOptions, host)) is { } reason)
            {
                host.Out.WriteLine($"Checking on one thread: {reason}.");
            }
            else
            {
                if (RunCore(path, reportTop, null, gateOptions, jobs, host, arena) is { } accepted)
                    return accepted;

                host.ThrowIfStopped();

                host.Out.WriteLine();
                host.Out.WriteLine(
                    "The check on several threads did not end with the file accepted, which is the only " +
                    "thing it can conclude. Checking again on one thread.");
                host.Out.WriteLine();
            }
        }

        return RunCore(path, reportTop, resourceBudget, gateOptions, jobs: 1, host, arena)
               ?? throw new InvalidOperationException("The single-threaded check ended without a result.");
    }

    /// <summary>
    /// Whether the path names something with a length, and no pipe. The file is not opened for this:
    /// closing it again would end a named pipe for whoever writes to it.
    /// </summary>
    private static bool CanReadAgain(string path)
    {
        // A path that cannot be opened is reported by the reader.
        if (!File.Exists(path)) return true;
        var file = new FileInfo(path);
        // The length of a link is its own. /dev/stdin and /proc/self/fd name a pipe by a link to nowhere.
        FileSystemInfo? named = file.LinkTarget is null ? file : file.ResolveLinkTarget(returnFinalTarget: true);
        return named is FileInfo { Exists: true, Length: > 0 };
    }

    /// <summary>
    /// Why a run for which several threads were asked is checked on one, or null when it is
    /// checked on several. Everything that stops, limits, traces or measures single
    /// declarations is defined by the single-threaded check alone. So is a manifest: whether a
    /// declaration is checked depends on its fingerprint, and that on what was admitted before it.
    /// </summary>
    internal static string? WhyOnOneThread(
        LimitSettings limits, IResourceBudget? resourceBudget, GateOptions? gateOptions, CheckHost host)
    {
        if (gateOptions is { NamesManifest: true }) return "a manifest is read and written in file order";
        if (resourceBudget is not null) return "a memory limit is accounted on one thread";
        if (limits.Fuel is not null || limits.Work is not null || limits.TargetFuel is not null
            || limits.TargetWork is not null)
            return "a ceiling is set for the run";
        if (limits.Declarations is not null) return "DIESIS_LIMIT is set";
        foreach (string variable in (string[])["DIESIS_STOP", "DIESIS_TRACE", "DIESIS_SHARING", "DIESIS_CROSSCHECK"])
            if (!string.IsNullOrEmpty(host.Setting(variable)))
                return $"{variable} is set";
        return null;
    }

    /// <summary>
    /// Reads a worker count: a whole number from 1, or <c>auto</c> for the number of
    /// processors this process may use. Null when the text is neither.
    /// </summary>
    internal static int? ParseJobs(string text)
    {
        if (text == "auto") return Environment.ProcessorCount;
        return int.TryParse(text, NumberStyles.None, CultureInfo.InvariantCulture, out int jobs) && jobs >= 1
            ? jobs
            : null;
    }

    /// <summary>What the rounds of a check on several threads have done so far.</summary>
    private sealed class RoundProgress
    {
        public const int HeartbeatEvery = 25_000;

        /// <summary>Registered declarations checked, on any thread.</summary>
        public int Checked;

        /// <summary>Rounds run on forks, and declarations checked in them.</summary>
        public int RoundsOnThreads;
        public int CheckedOnThreads;

        /// <summary>Rounds run on the first thread, and declarations checked in them.</summary>
        public int RoundsOnFirstThread;
        public int CheckedOnFirstThread;

        /// <summary>Milliseconds spent finding what admissions read, and in the rounds of
        /// each kind.</summary>
        public long SchedulingMs;
        public long OnThreadsMs;
        public long OnFirstThreadMs;

        public long HeartbeatBase;
        public readonly object Reporting = new();

        /// <summary>How many declarations a thread checks before it counts them for all.</summary>
        public const int CountedTogether = 64;

        /// <summary>Counts declarations checked, fewer than 25,000, and says so every 25,000.</summary>
        public void Count(int more, Stopwatch sw, int jobs, TextWriter output)
        {
            int done = System.Threading.Interlocked.Add(ref Checked, more);
            int past = done % HeartbeatEvery;
            if (past >= more) return;
            done -= past;
            lock (Reporting)
            {
                long now = sw.ElapsedMilliseconds;
                output.WriteLine(
                    $"  ..{done,9:N0} declarations checked on up to {jobs:N0} threads  " +
                    $"[{(now - HeartbeatBase) / 1000.0,6:F1}s for the last {HeartbeatEvery:N0}]");
                output.Flush();
                HeartbeatBase = now;
            }
        }
    }

    /// <summary>
    /// The threads that check rounds beside the thread that admits: one fewer than the run
    /// was given, started when the first round needs them and kept until the run ends.
    /// </summary>
    /// <remarks>
    /// A run has hundreds of rounds, and starting a thread costs more than most of them: each
    /// has the stack of the single-threaded check, because the stack is the recursion bound
    /// (see Run), and a smaller one would decline what that accepts. Between rounds the
    /// threads wait and touch nothing; a round's work reaches them and their end reaches the
    /// caller under one lock, so each side sees what the other wrote.
    /// </remarks>
    private sealed class RoundThreads : IDisposable
    {
        private readonly object _gate = new();
        private readonly System.Threading.Thread[] _threads;
        private readonly long[]?[] _substCounters;
        private Action<int>? _work;
        private int _generation;
        private int _running;
        private bool _stopping;

        /// <summary>
        /// For each thread of a round, the first included, the fork of the arena it made for
        /// the round before: finished with, and given to the next one for its memory.
        /// </summary>
        public ExprArena?[] Spent { get; }

        /// <summary>
        /// For each thread of a round, the checker fork from the round before: finished with,
        /// and given to the next round's fork for its cleared empty memo and stack storage.
        /// </summary>
        public TypeChecker?[] SpentCheckers { get; }

        /// <summary>
        /// For each thread of a round, the forked level arena from the round before, so fork-local
        /// derived levels (and the worker's warm ValueStore) remain valid across parallel rounds.
        /// </summary>
        public LevelArena?[] SpentLevels { get; }

        public RoundThreads(int helpers)
        {
            Spent = new ExprArena?[helpers + 1];
            SpentCheckers = new TypeChecker?[helpers + 1];
            SpentLevels = new LevelArena?[helpers + 1];
            _threads = new System.Threading.Thread[helpers];
            _substCounters = new long[helpers][];
            for (int h = 0; h < helpers; h++)
            {
                int helper = h;
                _threads[h] = new System.Threading.Thread(() => Loop(helper), maxStackSize: int.MaxValue)
                {
                    IsBackground = true,
                };
                _threads[h].Start();
            }
        }

        private void Loop(int helper)
        {
            int seen = 0;
            try
            {
                while (true)
                {
                    Action<int> work;
                    lock (_gate)
                    {
                        while (!_stopping && _generation == seen) System.Threading.Monitor.Wait(_gate);
                        if (_stopping) return;
                        seen = _generation;
                        work = _work!;
                    }

                    try
                    {
                        // The work catches what a check throws; the thread that admits is
                        // worker 0, the helpers follow.
                        work(helper + 1);
                    }
                    finally
                    {
                        lock (_gate)
                        {
                            _running--;
                            System.Threading.Monitor.PulseAll(_gate);
                        }
                    }
                }
            }
            finally
            {
                _substCounters[helper] = Subst.CaptureCounters();
            }
        }

        /// <summary>
        /// Runs the work on every thread, the caller's included, and returns when all have
        /// ended it.
        /// </summary>
        public void Run(Action<int> work)
        {
            lock (_gate)
            {
                _work = work;
                _running = _threads.Length;
                _generation++;
                System.Threading.Monitor.PulseAll(_gate);
            }

            try
            {
                work(0);
            }
            finally
            {
                lock (_gate)
                {
                    while (_running > 0) System.Threading.Monitor.Wait(_gate);
                    _work = null;
                }
            }
        }

        /// <summary>Ends the threads and waits for them.</summary>
        public void Dispose()
        {
            lock (_gate)
            {
                if (_stopping) return;
                _stopping = true;
                System.Threading.Monitor.PulseAll(_gate);
            }

            foreach (System.Threading.Thread thread in _threads) thread.Join();
        }

        /// <summary>
        /// Adds the substitution work the threads counted to the calling thread's, for the
        /// report of a run that was accepted. The threads must have ended.
        /// </summary>
        public void AddSubstCounters()
        {
            foreach (long[]? counters in _substCounters)
                if (counters is not null) Subst.AddCounters(counters);
        }
    }

    /// <summary>
    /// What the order of the last round needs and what is known long before that round, or while
    /// the round is still being put together: worked out beside the first thread, which then only has to fetch it.
    /// </summary>
    private sealed class OrderAhead
    {
        public OrderAhead(ExportFile file)
        {
            int known = file.Names.Count;
            Places = new(() => RelatedOrder.Places(file.Names, file.Declarations, known));
        }

        /// <summary>The places of all declarations in the tree of names.</summary>
        public Ahead<RelatedOrder.NamePlaces?> Places { get; }

        /// <summary><see cref="TypeChecker.NamesOnlyEarlierConstants"/>, once all is registered.</summary>
        public Ahead<bool>? GoesBack { get; set; }
    }

    /// <summary>Holds the threads of one check on several threads, so that they end with it
    /// however it ends.</summary>
    private sealed class RoundThreadsOwner
    {
        public RoundThreads? Threads;
    }

    // Reserve a contiguous range from the current remainder. Take one of the given
    // number of pieces of a worker's share, tapering to single declarations at the
    // tail. A stale estimate
    // must be retried: adding it after another claim could overshoot even Int32.MaxValue.
    internal static bool TryClaimRange(
        ref int next, int count, int jobs, int maxChunk, out int start, out int end, int pieces = 4)
    {
        do
        {
            start = System.Threading.Volatile.Read(ref next);
            int remaining = count - start;
            if (remaining == 0)
            {
                end = start;
                return false;
            }
            int take = Math.Clamp(remaining / jobs / pieces, 1, maxChunk);
            end = start + take;
        }
        while (System.Threading.Interlocked.CompareExchange(ref next, end, start) != start);
        return true;
    }

    // The declarations that some admission of the file can reach, by their number (AdmissionCone).
    // What is admitted in full here is what the loop of the check admits in full.
    private static ulong[]? ReachedByAdmissions(ExportFile file, TypeChecker tc)
    {
        List<ExportedDeclaration> declarations = file.Declarations;
        var cone = new AdmissionCone(file.Exprs, file.Names.Count, declarations.Count);
        foreach (ExportedDeclaration declaration in declarations)
        {
            switch (declaration)
            {
                case ExportedInductive ind:
                    cone.Admitted(System.Runtime.InteropServices.CollectionsMarshal.AsSpan(TermsOf(ind)));
                    break;
                case ExportedQuot q:
                    cone.Admitted([q.Type]);
                    break;
                default:
                    (ExprId type, ExprId value) = TermsOf(declaration);
                    if (tc.IsReservedName(declaration.Name)) cone.Admitted([type, value]);
                    else cone.Registered(declaration.Name, type, value);
                    break;
            }
        }

        return cone.Sweep();
    }

    private static (ExprId Type, ExprId Value) TermsOf(ExportedDeclaration declaration) => declaration switch
    {
        ExportedTheorem thm => (thm.Type, thm.Value),
        ExportedDefinition def => (def.Type, def.Value),
        ExportedOpaque op => (op.Type, op.Value),
        ExportedAxiom ax => (ax.Type, ax.Type),
        _ => throw new InvalidOperationException("The declaration is not one that is registered."),
    };

    // Everything the admission of a family and the comparison of its stated recursors can read:
    // the terms of the whole record.
    private static List<ExprId> TermsOf(ExportedInductive ind)
    {
        var terms = new List<ExprId>();
        foreach (InductiveType type in ind.Types) terms.Add(type.Type);
        foreach (ConstructorInfo ctor in ind.Ctors) terms.Add(ctor.Type);
        foreach (RecursorInfo rec in ind.Recs)
        {
            terms.Add(rec.Type);
            foreach (RecursorRule rule in rec.Rules) terms.Add(rule.Rhs);
        }

        return terms;
    }

    // How far the terms of a file reach with each declaration, which says about how much there
    // is to check up to it: a file writes the terms of a declaration right before it.
    private static uint[] TermsUpTo(List<ConstantInfo> round)
    {
        var upTo = new uint[round.Count];
        uint reached = 0;
        for (int i = 0; i < upTo.Length; i++)
        {
            ConstantInfo c = round[i];
            upTo[i] = reached = Math.Max(reached, Math.Max(c.Type.Value, c.Value.GetValueOrDefault().Value));
        }

        return upTo;
    }

    /// <summary>
    /// Checks one round of scheduled declarations, each on one of the run's threads. True
    /// when every check passed; false when one did not or could not be finished, in which
    /// case nothing about the file has been decided.
    /// </summary>
    /// <remarks>
    /// The threads share the frozen arena, levels and environment and only read them. Each
    /// has a fork of the checker, with the terms and levels it makes and its caches its own,
    /// so nothing one of them writes is visible to another. A declaration is taken by exactly one thread:
    /// the next index comes from one counter. Each thread therefore takes declarations in
    /// file order, as the single-threaded check does. The forks live for the round: when it
    /// ends the arena and the environment are thawed, and the first thread goes on admitting.
    /// That thread is one of the round's, with a fork like the others.
    /// </remarks>
    private static bool CheckRoundOnThreads(
        ExportFile file,
        Env env,
        TypeChecker tc,
        List<ConstantInfo> round,
        bool last,
        bool fewCuts,
        int[] declarationOfOrder,
        RoundThreads threads,
        int jobs,
        int maxChunk,
        long slowMs,
        SlowDeclarationReporter slowDeclarations,
        Stopwatch sw,
        RoundProgress progress,
        CheckHost host,
        OrderAhead? ahead)
    {
        var cancellation = new CheckCancellation(host.Stop);
        var forks = new TypeChecker?[jobs];
        var arenas = new ExprArena?[jobs];
        // The value kernel keeps what it finds over a long run of declarations.
        // The last round of the Arena's mode is cut as rarely as it can be.
        uint[]? work = null;
        long stepsEach = long.MaxValue;
        bool anyPlace = false;
        // Related declarations together, and then not in file order.
        if (last && fewCuts)
        {
            work = RelatedOrder.Apply(round, file.Names, tc.AllBuiltinsFrom, RelatedChunkTerms(tc.ForkRunTerms),
                ahead?.GoesBack is { } asked ? asked.Result : tc.NamesOnlyEarlierConstants, out anyPlace, file.Exprs, threads.Run,
                ahead is null ? null : ahead.Places.Result);
            if (work is not null) stepsEach = StepsBeforePostponed;
        }
        var postponed = new List<ConstantInfo>();
        // Freezing is the next that writes to what this reads.
        ahead?.GoesBack?.Wait();
        RoundPieces pieces = last && fewCuts
            ? new RoundPieces(work ?? TermsUpTo(round), jobs)
            : new RoundPieces(round.Count, jobs, maxChunk, tc.UseValueChecker, halve: last && tc.UseValueChecker);
        int passed = 0;
        int failures = 0;

        try
        {
            file.Exprs.Freeze();
        }
        catch (BudgetExceededException)
        {
            // The term table is full: declined, which the single-threaded check reports.
            return false;
        }

        env.Freeze();
        try
        {
            CheckPieces(round);
            // What took too long is checked now, without a limit and in file order. All
            // else has passed, so what comes before the earliest invalid one is valid here
            // too, and that one is reached.
            if (postponed.Count != 0 && failures == 0 && !cancellation.Requested)
            {
                stepsEach = long.MaxValue;
                postponed.Sort(static (x, y) => x.Order.CompareTo(y.Order));
                pieces = new RoundPieces(postponed.Count, jobs, int.MaxValue, wholeShares: true, halve: true);
                CheckPieces(postponed);
            }
        }
        finally
        {
            env.Thaw();
            file.Exprs.Thaw();
        }

        void CheckPieces(List<ConstantInfo> toCheck) => threads.Run(worker =>
        {
            TypeChecker? fork = forks[worker];
            int mine = 0;
            try
            {
                if (fork is null)
                {
                    // The thread's forks of the round before are finished with, and give the
                    // new ones their node block, cleared scratch table, reusable fork levels,
                    // and warm value store.
                    LevelArena levels = file.Levels.ForkReusable(threads.SpentLevels[worker]);
                    threads.SpentLevels[worker] = levels;
                    ExprArena arena = file.Exprs.Fork(levels, threads.Spent[worker]);
                    threads.Spent[worker] = arena;
                    fork = tc.Fork(arena, cancellation, threads.SpentCheckers[worker]);
                    threads.SpentCheckers[worker] = fork;
                    arenas[worker] = arena;
                    forks[worker] = fork;
                }

                // The end of one check is the start of the next. The clock that ticks every few
                // milliseconds is enough to see what takes a second, and costs less to read.
                long endMs = Environment.TickCount64;
                while (!cancellation.Requested && pieces.TryTake(worker, out int i))
                {
                    ConstantInfo info = toCheck[i];
                    long startMs = endMs;
                    if (stepsEach != long.MaxValue)
                    {
                        if (!fork.TryCheckRegistered(info, stepsEach, anyPlace))
                        {
                            lock (postponed) postponed.Add(info);
                            endMs = Environment.TickCount64;
                            continue;
                        }
                    }
                    else
                        fork.CheckRegistered(info);
                    endMs = Environment.TickCount64;
                    long ms = endMs - startMs;
                    mine++;
                    if (mine % RoundProgress.CountedTogether == 0)
                        progress.Count(RoundProgress.CountedTogether, sw, jobs, host.Out);

                    if (ms < slowMs) continue;
                    lock (progress.Reporting)
                    {
                        slowDeclarations.Report(
                            ms,
                            fork.TraverseStepsThisDeclaration,
                            file.Names.Format(info.Name),
                            declarationOfOrder[info.Order] + 1,
                            file.Declarations.Count);
                    }
                }
                // It writes a line, which can fail like the rest, so this is not left for the end below.
                if (mine % RoundProgress.CountedTogether is not 0 and int rest) progress.Count(rest, sw, jobs, host.Out);
            }
            catch (Exception)
            {
                // Whatever it is — a declaration that is not valid, one that could not be
                // finished, the stop another thread asked for, a fault — the file is not
                // accepted by this check, and the single-threaded one says what it is.
                System.Threading.Interlocked.Increment(ref failures);
                cancellation.Request();
            }
            finally
            {
                System.Threading.Interlocked.Add(ref passed, mine);
                fork?.FinishFork();
            }
        });

        // Every declaration is handed out once, so as many checks passed as there are
        // declarations exactly when each one's did.
        if (failures != 0 || cancellation.Requested || passed != round.Count)
            return false;

        for (int w = 0; w < jobs; w++)
        {
            // A thread that came to the round after the others had taken everything made no
            // fork, or made one and checked nothing with it.
            if (forks[w] is not { } fork) continue;
            tc.AddCounters(fork);
            file.Exprs.AddCounters(arenas[w]!);
        }

        // Every thread ended without a failure and every declaration of the round was taken:
        // each was checked, and passed.
        tc.ConfirmChecked(round);
        progress.RoundsOnThreads++;
        progress.CheckedOnThreads += round.Count;
        return true;
    }

    /// <summary>
    /// One check of the file. <paramref name="jobs"/> of 1 is the single-threaded check, the
    /// reference. With more, the result is the accepted status or null: null says the check
    /// on several threads decided nothing and the file must be checked on one.
    /// </summary>
    private static int? RunCore(
        string path, int reportTop, IResourceBudget? resourceBudget, GateOptions? gateOptions, int jobs, CheckHost host, bool arena)
    {
        var roundThreads = new RoundThreadsOwner();
        try
        {
            return RunCore(path, reportTop, resourceBudget, gateOptions, jobs, roundThreads, host, arena);
        }
        finally
        {
            roundThreads.Threads?.Dispose();
        }
    }

    private static int? RunCore(
        string path, int reportTop, IResourceBudget? resourceBudget, GateOptions? gateOptions, int jobs,
        RoundThreadsOwner roundThreads, CheckHost host, bool arena)
    {
        if (ReadLimitSettings(host) is not { } limits)
            return ExitUsage;

        TextWriter report = host.Out;

        // One run's: nothing an earlier run in this process counted, or a check on several
        // threads that was abandoned, may reach this one's report.
        var tallies = new ReportTallies();

        PartialCheck? part = host.Part;
        DeclarationGate? gate = part?.NewGate(report);
        if (gateOptions is not null)
        {
            gate = Gate.Prepare(gateOptions, path, jobs, out int refusal);
            if (gate is null) return refusal;
        }

        string traced = host.Setting("DIESIS_TRACE") ?? "";
        var sharingProbe = new DeclarationSharingProbe(
            host.Setting("DIESIS_SHARING") ?? "",
            report);
        bool useInferOnly = host.Setting("DIESIS_INFERONLY") != "0";
        bool useWhnfCoreCache = host.Setting("DIESIS_WHNFCORECACHE") != "0";
        bool useConstLevelCache = host.Setting("DIESIS_CLCACHE") != "0";
        bool useScopedLocals = host.Setting("DIESIS_SCOPEDLOCALS") != "0";
        bool useValueChecker = host.Setting("DIESIS_VALUE_CHECKER") != "0"
            && traced.Length == 0
            && !sharingProbe.MeasureGlobally
            && sharingProbe.Target.Length == 0
            && useInferOnly
            && useWhnfCoreCache
            && useConstLevelCache
            && useScopedLocals;

        report.WriteLine($"Reading {path} ...");
        var swRead = Stopwatch.StartNew();
        long readerAlloc0 = GC.GetTotalAllocatedBytes(false);
        (long, DateTime)? stamp = SecondOpinion.Stamp(path);
        ExportFile file;

        // Why the file was refused, if that is a rule of Diesis which Lean does not have.
        string? ownRule = null;
        try
        {
            // The format asks only that an index be unused when defined and defined before use;
            // consecutive numbering is what exporters happen to do, not what the format requires.
            // Bulk non-interning load is the default only when the value kernel is active (its
            // ValueStore hash-conses values dynamically). The classic kernel relies on loaded
            // nodes being present in ExprArena's intern table for O(1) unfolded-loop sharing
            // (perf/loop-unfolded-once), so it defaults to interned loading unless overridden.
            string? internEnv = host.Setting("DIESIS_INTERN_LOAD");
            bool internLoaded = TermTableSlotsForTesting is not null
                || (internEnv is not null ? internEnv == "1" : !useValueChecker);
            var readerOptions = new ExportReaderOptions
            {
                ResourceBudget = resourceBudget,
                RequireMatchingToolchain = true,
                IsExcerpt = part?.IsExcerpt == true,
                ArenaHeaders = arena,
                RequireSequentialIndices = false,
                TermTableSlots = TermTableSlotsForTesting,

                // The vector scanner can enter bulk records directly without
                // building a queue of decoded copies. Keep parallel decoding
                // where we need the general reader or the scalar scanner.
                // The opt-in Arena latency run spends more CPU to overlap
                // decoding with ordered insertion on a cold process.
                DecodeAhead = jobs > 1 && (internLoaded || resourceBudget is not null
                    || (arena && host.Setting("DIESIS_ARENA_LATENCY") == "1")
                    || (!System.Runtime.Intrinsics.Vector256.IsHardwareAccelerated
                        && !(arena && new FileInfo(path).Length is > 0 and < SequentialReadBytes))),
                DecodeWorkers = jobs > 1 ? Math.Max(1, jobs - 1) : 1,
                InternLoadedNodes = internLoaded,
                NumberAhead = jobs > 1,
            };
            // A separate diagnostic run, only after this file passed in full. Give the
            // ordinary driver a fresh environment and the very terms that passed.
            if (host is Seal.SealReplay replay)
            {
                file = replay.File;
                gate = replay.Trial;
            }
            else if ((part is null ? gate?.Open() : part.Open()) is { } opened)
            {
                using Stream lines = opened;
                file = new ExportReader(readerOptions).Read(lines);
            }
            else
            {
                file = ExportReader.ReadFile(path, readerOptions);
            }
        }
        catch (ExportFormatException ex)
        {
            host.Unreadable(ex);
            (string line, int unreadable) = Unreadable(ex);
            (unreadable, line) = AskTwice(unreadable, line);
            report.WriteLine(line);
            return unreadable;
        }
        catch (Exception ex) when (ex is IOException or UnauthorizedAccessException)
        {
            host.NoInput(ex);
            return ReportNoInput(path, ex, host.Error);
        }
        long readerAlloc = GC.GetTotalAllocatedBytes(false) - readerAlloc0;
        swRead.Stop();

        report.WriteLine($"  exporter {file.Metadata.ExporterName} {file.Metadata.ExporterVersion}, " +
                          $"format {file.Metadata.FormatVersion}, lean {file.Metadata.LeanVersion}, kernel {LeanProfile.Version}");
        report.WriteLine($"  {file.Declarations.Count:N0} declarations, {file.Exprs.Count:N0} terms, " +
                          $"{file.Names.Count:N0} names, {file.Levels.Count:N0} levels in {swRead.Elapsed.TotalSeconds:F1}s");
        report.WriteLine();

        var env = new Env();
        var tc = new TypeChecker(env, file.Exprs, resourceBudget);
        if (host.Stop is { } stop) tc.StopWhen(stop);
        host.ThrowIfStopped();
        gate?.Attach(file, env, tc);

        // The constants the kernel computes with or relies on by name. Reserving them trusts
        // nothing: each is admitted only as the declaration Lean's core library gives it, and
        // only then used.
        tc.ReserveBuiltins(BuiltinNamesOf(file.Names));
        tc.EagerReduce = EagerReduceOf(file.Names);

        // Ceilings exist only when the caller asks for them (see TypeChecker.NoLimit).
        if (limits.Fuel is long fuelValue)
        {
            tc.FuelPerDeclaration = fuelValue;
            report.WriteLine($"  step ceiling per declaration set to {fuelValue:N0} (DIESIS_FUEL)");
        }

        // A deterministic memo ceiling keeps one pathological declaration from committing an
        // unobserved dictionary resize. It is deliberately independent of host pressure so a
        // cache miss cannot change a logical verdict merely because the machine is different.
        if (limits.CacheEntries is long cacheValue)
        {
            tc.CacheEntryLimit = (int)cacheValue;
            report.WriteLine($"  term memo cache entry limit set to {cacheValue:N0}");
        }

        // The traversal ceiling is separate from the step ceiling: one step can drive a
        // substitution over millions of nodes. A declaration stopped by either says which.
        if (limits.Work is long workValue)
        {
            tc.MaxTraverseStepsPerDeclaration = workValue;
            report.WriteLine($"  traversal ceiling per declaration set to {workValue:N0} (DIESIS_WORK)");
        }

        // What a declaration may spend comparing arguments ahead of Lean's order of rules
        // (TypeChecker.EarlyArgumentSteps). It chooses a route and no answer, so it is no
        // ceiling and the check on several threads keeps it. Zero is Lean's order alone.
        if (limits.EarlyArgumentSteps is long earlyValue)
        {
            tc.EarlyArgumentSteps = earlyValue;
            report.WriteLine(earlyValue == 0
                ? "  arguments are not compared ahead of Lean's order of rules (DIESIS_EARLY_ARGUMENT_STEPS)"
                : $"  steps per declaration for comparing arguments ahead of Lean's order of rules set to {earlyValue:N0} (DIESIS_EARLY_ARGUMENT_STEPS)");
        }

        // Consecutive declarations keep their terms and memos for one another up to this many
        // terms (TypeChecker.RunTerms). It chooses what is remembered and no answer.
        int defaultTerms = DefaultRunTerms;
        if (useValueChecker) defaultTerms *= 7;
        tc.RunTerms = defaultTerms;
        if (limits.RunTerms is long runValue)
        {
            tc.RunTerms = (int)runValue;
            report.WriteLine(runValue == 0
                ? "  every declaration starts with empty memos (DIESIS_RUN_TERMS)"
                : $"  terms a run of declarations may keep set to {runValue:N0} (DIESIS_RUN_TERMS)");
        }

        if (limits.PolyCacheThreshold is long polyCacheValue)
        {
            tc.PolyCacheThreshold = (int)polyCacheValue;
            report.WriteLine($"  polymorphic instance cache threshold set to {polyCacheValue:N0} (DIESIS_POLY_CACHE)");
        }

        if (jobs > 1 && useValueChecker) tc.ShareFinishedChecks();
        int forkChunk = useValueChecker ? int.MaxValue : TermKernelForkChunk;
        if (jobs > 1)
        {
            // Give each value worker the sequential session by default. Preserve
            // the division of a caller-specified aggregate budget across workers.
            tc.ForkRunTerms = limits.ForkRunTerms is long forkRunValue
                ? (int)forkRunValue
                : useValueChecker && limits.RunTerms is null ? defaultTerms : tc.RunTerms / jobs;
            // A session ends at seven eighths of its room, so that the room is enough for it. A
            // ceiling on memory or a length somebody asked for leaves it as it is.
            if (useValueChecker && resourceBudget is null && limits.RunTerms is null && limits.ForkRunTerms is null)
            {
                long used = MemoryInUse();
                GCMemoryInfo memory = GC.GetGCMemoryInfo();
                tc.ValueRoom = ValueRoomForTesting
                    ?? LongSessionRoom(file.Exprs.Count, jobs, memory.TotalAvailableMemoryBytes, memory.HighMemoryLoadThresholdBytes, used);
                if (tc.ValueRoom != 0) tc.ForkRunTerms = 7 * tc.ValueRoom;
            }
            if (limits.ForkRunTerms is long explicitForkRun)
            {
                report.WriteLine(explicitForkRun == 0
                    ? "  worker forks start every declaration with empty memos (DIESIS_FORK_RUN_TERMS)"
                    : $"  terms a worker fork run may keep set to {explicitForkRun:N0} (DIESIS_FORK_RUN_TERMS)");
            }
            if (limits.ForkChunk is long forkChunkValue)
            {
                forkChunk = (int)forkChunkValue;
                report.WriteLine($"  worker chunk size ceiling set to {forkChunk:N0} (DIESIS_FORK_CHUNK)");
            }
        }

        // Tracing drills into the two terms a failure reported, and rollback discards exactly
        // those. Retain scratch only for the named declaration: disabling rollback for the
        // whole prefix turns a targeted diagnostic into tens of gigabytes of unrelated debris.
        if (traced.Length > 0)
            report.WriteLine($"  keeping reduction debris only for trace target {traced}");

        if (host.Setting("DIESIS_NOPOOL") is not null)
        {
            Subst.PoolStacks = false;
            report.WriteLine("  substitution stacks not pooled");
        }

        if (host.Setting("DIESIS_PROOF_ARGUMENTS") == "0")
        {
            tc.MaskProofArguments = false;
            report.WriteLine("  arguments that are proofs are compared like any other (DIESIS_PROOF_ARGUMENTS=0)");
        }

        if (!useInferOnly)
        {
            tc.UseInferOnly = false;
            report.WriteLine("  inference inside reduction checks arguments (DIESIS_INFERONLY=0)");
        }

        if (!useWhnfCoreCache)
        {
            tc.UseWhnfCoreCache = false;
            report.WriteLine("  reduction without delta not cached (DIESIS_WHNFCORECACHE=0)");
        }

        if (!useConstLevelCache)
        {
            tc.UseConstLevelCache = false;
            report.WriteLine("  unfolding cache disabled (DIESIS_CLCACHE=0)");
        }

        if (!useScopedLocals)
        {
            tc.UseScopedLocals = false;
            report.WriteLine("  a new variable for every binder entered (DIESIS_SCOPEDLOCALS=0)");
        }

        tc.UseValueChecker = useValueChecker;
        if (useValueChecker)
            tc.ValueSessionBudget = tc.RunTerms > 0 ? Math.Max(1, tc.RunTerms / 8) : 0;
        Subst.MeasureSharing = sharingProbe.MeasureGlobally;
        if (sharingProbe.MeasureGlobally)
        {
            report.WriteLine("  measuring DAG sharing (slow; diagnostic only)");
        }
        else if (sharingProbe.Target.Length > 0)
        {
            report.WriteLine($"  measuring DAG sharing only for {sharingProbe.Target}");
        }

        int loadedNodes = file.Exprs.Count;

        int assumed = 0, checkedOk = 0, failed = 0, budget = 0;

        // What the exit code is made of. A failure counts as a rejection only while everything
        // before it was checked; after a declaration that was declined, a failure may be
        // nothing more than its consequence.
        int rejected = 0, processed = 0;
        int nestedFamilies = 0;
        var budgetNames = new List<string>();
        int inductivesChecked = 0;
        int recursorsMatched = 0, recursorsMismatched = 0;
        int recursorsDefEq = 0;
        int kFlagMismatches = 0;
        var kMismatchNames = new List<string>();
        int etaFlagMismatches = 0;
        var etaMismatchNames = new List<string>();
        QuotNames quotNames = QuotNamesOf(file.Names);
        // A name the table did not have is in no term of the file.
        int namesInFile = file.Names.Count;
        NameId nestedPrefix = file.Names.FromParts("_nested");
        bool namesNestedPrefix = nestedPrefix.Value < namesInFile;
        var mismatches = new List<string>();
        var failures = new List<(string Name, string Reason)>();
        var checkedTheorems = new List<NameId>();
        var firstProblems = new FirstProblemReporter(report);
        var stopper = new DeclarationStopper(
            host.Setting("DIESIS_STOP") ?? "",
            report,
            limits.TargetWork,
            limits.TargetFuel);

        var sw = Stopwatch.StartNew();

        // A declaration limit, so that an experiment about the hot path costs a minute instead of
        // ten. Everything that has worked on this project came from making diagnosis cheap.
        int limit = int.MaxValue;
        if (limits.Declarations is long limitValue)
        {
            limit = (int)limitValue;
            report.WriteLine($"  stopping after {limit:N0} declarations (DIESIS_LIMIT)");
        }

        int seen = 0;

        // Read where a stretch of inductive types begins and where it ends.
        long allocInductives = 0, allocDriver = 0;
        long allocMark = GC.GetAllocatedBytesForCurrentThread();
        bool allocOfInductives = false;
        void CountAllocation(bool nextIsInductive)
        {
            long now = GC.GetAllocatedBytesForCurrentThread();
            if (allocOfInductives) allocInductives += now - allocMark; else allocDriver += now - allocMark;
            allocMark = now;
            allocOfInductives = nextIsInductive;
        }

        // A heartbeat, because until now this printed nothing between the header and the summary.
        // That was tolerable while a corpus took eight minutes. On Mathlib the run passed twelve
        // HOURS with three lines of output and no way to tell whether it was nearly done or had
        // barely started — which also means no way to decide whether killing it would waste ten
        // minutes or ten hours. Progress that is only visible at the end is not progress you can
        // act on.
        //
        // Every 25,000 declarations rather than on a timer: the interval is then reproducible
        // across runs and machines, and two runs can be compared line for line.
        const int HeartbeatEvery = 25_000;
        long heartbeatBase = sw.ElapsedMilliseconds;

        // Anything slower than this gets named. One second is chosen so that a healthy corpus
        // says nothing at all — `Init` checks 57,351 declarations in about ninety seconds, so a
        // one-second declaration is already four orders of magnitude off the median — while a
        // corpus in trouble explains itself immediately.
        long slowMs = 1000;
        if (limits.SlowMilliseconds is long slowValue)
        {
            slowMs = slowValue;
            report.WriteLine($"  naming declarations slower than {slowMs:N0} ms (DIESIS_SLOW)");
        }

        var slowDeclarations = new SlowDeclarationReporter(report, capacity: 40);

        // On several threads: this loop admits inductive types, quotient constants and the
        // built-ins in full and only registers every other declaration. A registered
        // declaration is checked in a round: before the first admission that can read it
        // (CheckWhatItReads), or after the loop with all the rest. On one thread nothing is
        // registered and there are no rounds.
        bool onThreads = jobs > 1;
        var rounds = new RoundProgress();
        int[] declarationOfOrder = onThreads ? new int[1024] : [];
        int registeredCount = 0;
        // The declarations that some admission can reach, by their number, or null when unknown.
        ulong[]? reached = null;
        if (onThreads)
            report.WriteLine($"  checking on {jobs:N0} threads; a file that is not accepted is checked again on one");
        int declarationIndex = 0;
        // When the admission in full began on several threads, or -1. All else is only registered there.
        long inFullFromMs = -1;

        // The threads and their checkers cost more than checking a small file does. Rounds
        // therefore start here, on the thread that admits, until they have taken this many
        // steps together. What is left of the round goes to the threads. Later rounds may take
        // a few steps here first, except the last, which holds most of a large file.
        // The steps decide and not the size of the file: a short one can hold a long check.
        long firstThreadSteps = limits.FirstThreadSteps ?? (arena ? DefaultFirstThreadSteps : 0);
        long roundFirstSteps = Math.Min(
            limits.FirstThreadSteps ?? (arena ? long.MaxValue : 0),
            tc.UseValueChecker ? RoundFirstSteps : RoundFirstStepsOfTermKernel);
        long roundFirstMs = tc.UseValueChecker ? RoundFirstMs : RoundFirstMsOfTermKernel;
        bool timed = limits.FirstThreadSteps is null;
        long firstThreadMs = FirstThreadMsForTesting ?? FirstThreadMs;
        bool threadsStarted = firstThreadSteps == 0;

        // Where the threads are needed anyway, what is admitted in full is admitted before all
        // it can read is checked, and those checks are left to the last round, where the threads
        // share them in file order. A small file never gets there.
        bool mayAdmitAhead = arena && onThreads && tc.UseValueChecker && roundFirstSteps > 0;
        bool largeFile = file.Exprs.Count > SweptTerms;
        // The Arena's mode has no round before the last on a large file. Where no session is longer
        // than the default one, all rounds go on in the same tables.
        tc.ShortRounds = onThreads && !arena && tc.ValueRoom != 0;
        OrderAhead? orderAhead = null;
        if (mayAdmitAhead && largeFile)
        {
            threadsStarted = true;
            tc.MakeRoomToRegister(file.Declarations.Count, file.Names.Count);
            declarationOfOrder = new int[(int)Math.Min(file.Names.Count, 2L * file.Declarations.Count)];
            // Not where the last round may be too short to be ordered: that is known only when it begins.
            if (forkChunk == int.MaxValue && file.Exprs.Count >= 2 * RelatedOrder.FewestChunks * RelatedChunkTerms(tc.ForkRunTerms))
                orderAhead = new OrderAhead(file);
        }

        // One round of scheduled declarations. A round of fewer declarations than there are
        // threads is checked here, on the thread that admits, in file order: forks for it
        // would cost more than they save. So is the start of any round before the threads are
        // needed. Throws when a check does not pass; the caller is in the check on several
        // threads, which then ends without a result.
        void CheckRound(List<ConstantInfo> round, bool last = false, bool onForksOnly = false)
        {
            if (round.Count == 0) return;
            long roundStartMs = sw.ElapsedMilliseconds;
            // Which limits hold is settled before the round: threads that become needed in
            // the middle of it are used for the rest of it.
            long steps = !threadsStarted ? firstThreadSteps : last ? 0 : roundFirstSteps;
            long ms = !threadsStarted ? firstThreadMs : roundFirstMs;
            int here = 0;
            while (here < round.Count
                && !onForksOnly && (round.Count < jobs || (steps > 0 && (!timed || sw.ElapsedMilliseconds - roundStartMs < ms))))
            {
                ConstantInfo info = round[here++];
                long startMs = sw.ElapsedMilliseconds;
                long startSteps = tc.FuelBurned;
                tc.CheckRegistered(info);
                long took = sw.ElapsedMilliseconds - startMs;
                steps -= tc.FuelBurned - startSteps;
                rounds.Count(1, sw, jobs, report);
                if (took >= slowMs)
                    slowDeclarations.Report(
                        took,
                        tc.TraverseStepsThisDeclaration,
                        file.Names.Format(info.Name),
                        declarationOfOrder[info.Order] + 1,
                        file.Declarations.Count);
            }

            if (here > 0)
            {
                rounds.RoundsOnFirstThread++;
                rounds.CheckedOnFirstThread += here;
                long hereMs = sw.ElapsedMilliseconds - roundStartMs;
                rounds.OnFirstThreadMs += hereMs;
                if (!threadsStarted)
                {
                    firstThreadSteps = steps;
                    firstThreadMs -= hereMs;
                    threadsStarted = steps <= 0 || (timed && firstThreadMs <= 0);
                }
                if (here == round.Count) return;
                round = round[here..];
                roundStartMs += hereMs;
                if (last) tc.ReleaseIdleCheckers();
            }

            if (last) tc.ShortRounds = false;
            BeforeRoundForTesting?.Invoke(last, tc);
            if (!CheckRoundOnThreads(
                    file, env, tc, round, last, mayAdmitAhead && forkChunk == int.MaxValue, declarationOfOrder, StartedThreads(), jobs, forkChunk,
                    slowMs, slowDeclarations, sw, rounds, host, last ? orderAhead : null))
                throw new InvalidOperationException("A round of checks on several threads did not pass.");
            rounds.OnThreadsMs += sw.ElapsedMilliseconds - roundStartMs;
        }

        // The threads of the rounds, started by the first that needs them.
        RoundThreads StartedThreads()
        {
            if (roundThreads.Threads is null)
            {
                roundThreads.Threads = new RoundThreads(jobs - 1);
                RoundThreadsStarted++;
            }
            return roundThreads.Threads;
        }

        // Before anything is admitted in full on several threads, the registered declarations
        // its check can read are checked: an admission never runs against a declaration that
        // was only registered, which may not be valid and against which a check need not end.
        void CheckWhatItReads(ReadOnlySpan<ExprId> terms)
        {
            if (!onThreads) return;
            long startMs = sw.ElapsedMilliseconds;
            List<ConstantInfo> round = tc.ScheduleCone(terms);
            rounds.SchedulingMs += sw.ElapsedMilliseconds - startMs;
            CheckRound(round);
        }

        // Admits something in full: after the checks of all it can read or, in a file that needs
        // the threads, ahead of them. An attempt ahead that fails says nothing about the file,
        // since what it read may not be valid. All of that is then checked, and the admission
        // begins again. After one that succeeded the caller ends it (EndAdmissionAhead).
        T AdmitInFull<T>(ExprId[] terms, Func<T> admit)
        {
            if (mayAdmitAhead && threadsStarted)
            {
                tc.BeginAdmissionAhead(terms, AheadMs);
                try
                {
                    return admit();
                }
                catch (Exception)
                {
                    tc.EndAdmissionAhead();
                }
            }

            CheckWhatItReads(terms);
            return admit();
        }

        // A built-in is checked as it is admitted on any number of threads: the kernel
        // computes with it only once its declaration was checked to be Lean's.
        void Admit(
            ConstantKind kind, NameId name, NameId[] levelParams, ExprId type, ExprId? value,
            ReducibilityKind reducibility = ReducibilityKind.Regular, uint? hintHeight = null)
        {
            if (!onThreads)
            {
                tc.AddDeclaration(kind, name, levelParams, type, value, reducibility, hintHeight);
            }
            else if (tc.IsReservedName(name))
            {
                AdmitBuiltin(kind, name, levelParams, type, value, reducibility, hintHeight);
            }
            else
            {
                RegisterOne(tc, kind, name, levelParams, type, value, reducibility, hintHeight);
            }
        }

        void RegisterOne(
            TypeChecker kernel, ConstantKind kind, NameId name, NameId[] levelParams, ExprId type, ExprId? value,
            ReducibilityKind reducibility, uint? hintHeight)
        {
            bool awaited = reached is not null && (reached[declarationIndex >> 6] >> (declarationIndex & 63) & 1) != 0;
            ConstantInfo info = kernel.Register(kind, name, levelParams, type, value, reducibility, hintHeight, awaited);
            if (info.Order >= declarationOfOrder.Length)
                Array.Resize(ref declarationOfOrder, checked((info.Order + 1) * 2));
            declarationOfOrder[info.Order] = declarationIndex;
            registeredCount++;
        }

        // Registers the declarations from this one on, up to the first that is admitted in full or
        // to the end given, and returns the number of that one. Negative if one was refused.
        // What the loop below does around a declaration serves the checks made there, and a
        // declaration that is only registered has none.
        int RegisterRun(int from, int end)
        {
            TypeChecker kernel = tc;
            List<ExportedDeclaration> declarations = file.Declarations;
            int at = from, axioms = 0;
            try
            {
                for (; at < end; at++)
                {
                    ExportedDeclaration decl = declarations[at];
                    if (kernel.IsReservedName(decl.Name)) break;
                    ConstantKind kind;
                    ExprId type;
                    ExprId? value;
                    ReducibilityKind reducibility = ReducibilityKind.Regular;
                    uint? height = null;
                    if (decl is ExportedTheorem thm)
                    {
                        (kind, type, value) = (ConstantKind.Theorem, thm.Type, thm.Value);
                        checkedTheorems.Add(thm.Name);
                    }
                    else if (decl is ExportedDefinition def)
                    {
                        (kind, type, value) = (ConstantKind.Definition, def.Type, def.Value);
                        reducibility = ReducibilityOf(def.Hints);
                        height = HeightOf(def.Hints);
                    }
                    else if (decl is ExportedOpaque op)
                    {
                        (kind, type, value) = (ConstantKind.Opaque, op.Type, op.Value);
                        reducibility = ReducibilityKind.Opaque;
                    }
                    else if (decl is ExportedAxiom ax)
                    {
                        (kind, type, value) = (ConstantKind.Axiom, ax.Type, null);
                        axioms++;
                    }
                    else break;

                    host.ThrowIfStopped();
                    declarationIndex = at;
                    RegisterOne(kernel, kind, decl.Name, decl.LevelParams, type, value, reducibility, height);
                }
            }
            catch (Exception)
            {
                // As in the loop below: what this is, is for the single-threaded check to say.
                return -1;
            }
            assumed += axioms;
            checkedOk += at - from - axioms;
            return at;
        }

        // Each in a function of its own: what a lambda captures is allocated where the function
        // that has it begins, and Admit and the loop below run for every declaration.
        void AdmitBuiltin(
            ConstantKind kind, NameId name, NameId[] levelParams, ExprId type, ExprId? value,
            ReducibilityKind reducibility, uint? hintHeight)
        {
            if (inFullFromMs < 0) inFullFromMs = Environment.TickCount64;
            AdmitInFull(
                value is { } v ? [type, v] : [type],
                () => tc.AddDeclaration(kind, name, levelParams, type, value, reducibility, hintHeight));
            tc.EndAdmissionAhead();
        }

        void AdmitQuot(ExportedQuot q)
        {
            if (inFullFromMs < 0) inFullFromMs = Environment.TickCount64;
            RequireQuotientLevels(q, file.Names);
            AdmitInFull(
                [q.Type],
                () => tc.AddQuot(quotNames, (QuotConstant)(int)q.Kind, q.Name, q.LevelParams, q.Type));
            tc.EndAdmissionAhead();
        }

        // Admits a family and leaves its admission open for the comparison with the record.
        (InductiveAdmission Admission, RecursorMeta[] Recursors) AdmitFamily(ExportedInductive ind, GeneratedFamilyPlan plan)
            => AdmitInFull(
                onThreads ? [.. TermsOf(ind)] : [],
                () => StatedFamily.Admit(tc, plan, file.Names));

        bool hasTargetHooks = traced.Length > 0
            || sharingProbe.Target.Length > 0
            || stopper.HasTarget;

        // Parts of the report. They are functions so that a run compiles only what it prints.
        void ReportEssentials()
        {
            report.WriteLine($"Alloc     {GC.GetTotalAllocatedBytes(false) / (1024.0 * 1024 * 1024),7:F1}   GB allocated in total, " +
                              $"gen0/1/2 collections {GC.CollectionCount(0):N0}/{GC.CollectionCount(1):N0}/{GC.CollectionCount(2):N0}");
            report.WriteLine($"  WORK: fuel burned {tc.FuelBurned:N0}, universe level steps {tc.LevelSteps:N0}");
        }

        void ReportWork()
        {
            report.WriteLine($"Depth     {tc.MaxDefEqDepthSeen,7:N0}   deepest IsDefEq nesting");
            // Reported next to it because the two nest independently. Whnf nests through iota,
            // projection and literal folding; each level is a step against the ceiling and is
            // bounded by the stack check, and this is the deepest the run went.
            report.WriteLine($"Whnf      {tc.MaxWhnfDepthSeen,7:N0}   deepest Whnf nesting");
            // How much of the run was the tail. On `Lean` one declaration is 37% of all traversal
            // work, so an average over the corpus is mostly a statement about that declaration —
            // this line is what makes that visible without reading a profile.
            if (slowDeclarations.Count > 0)
                report.WriteLine($"Slow      {slowDeclarations.Count,7:N0}   declarations over {slowMs:N0} ms, " +
                                  $"{slowDeclarations.TotalMilliseconds / 1000.0:N1}s of " +
                                  $"{sw.Elapsed.TotalSeconds:N1}s total " +
                                  $"({100.0 * slowDeclarations.TotalMilliseconds / Math.Max(sw.ElapsedMilliseconds, 1):F1}%)");
            // How much of the arena is the library, and how much was created while checking and
            // kept. Each declaration's scratch terms are rolled back when it finishes; inductive
            // families keep theirs, because their derived recursor types must outlive them.
            long grown = file.Exprs.Count - loadedNodes;
            report.WriteLine($"Arena     {file.Exprs.Count,7:N0}   nodes ({loadedNodes:N0} loaded, " +
                              $"{grown:N0} created while checking, {(double)grown / Math.Max(loadedNodes, 1):F1}x)");
            ArenaRetention retained = file.Exprs.RetainedBytes;
            report.WriteLine($"ArenaMem  {retained.TrackedBytes / (1024.0 * 1024),7:N1}   MB tracked retained " +
                              $"(nodes {retained.NodeBlockBytes / (1024.0 * 1024):N1}, " +
                              $"maxFVar {retained.MaxFVarBlockBytes / (1024.0 * 1024):N1}, " +
                              $"intern {retained.InternSlotBytes / (1024.0 * 1024):N1})");
            report.WriteLine($"  retained side tables {retained.LevelSideTableBytes / (1024.0 * 1024):N1} MB, " +
                              $"literals {retained.LiteralSideTableBytes / (1024.0 * 1024):N1} MB, " +
                              $"binder estimate {retained.BinderNameDictionaryBytes / (1024.0 * 1024):N1} MB, " +
                              $"spare {retained.SpareBlockBytes / (1024.0 * 1024):N1} MB");
            report.WriteLine(FormatSubstMemory(Subst.RetainedBytes));
            report.WriteLine(FormatCacheMemory(tc.RetainedBytes));
            GCMemoryInfo gc = GC.GetGCMemoryInfo();
            report.WriteLine($"GC        {gc.HeapSizeBytes / (1024.0 * 1024):N1}   MB heap, " +
                              $"{gc.FragmentedBytes / (1024.0 * 1024):N1} MB fragmented");
            report.WriteLine($"Memory    {System.Environment.WorkingSet / (1024 * 1024),7:N0}   MB working set" +
                              $"  (server GC: {System.Runtime.GCSettings.IsServerGC}, adapting: {CollectorAdapts()}, " +
                              $"young budget: {CollectorYoungBudget() / (1024 * 1024):N0} MB a heap, heaps: {CollectorHeaps()})");

            // Total allocation, which is transient garbage rather than retained terms, and the
            // collections it caused.
            report.WriteLine($"Alloc     {GC.GetTotalAllocatedBytes(false) / (1024.0 * 1024 * 1024),7:F1}   GB allocated in total, " +
                              $"gen0/1/2 collections {GC.CollectionCount(0):N0}/{GC.CollectionCount(1):N0}/{GC.CollectionCount(2):N0}");

            // Sibling steps inside AddDeclaration, so these partition rather than nest. Anything they
            // do not account for is the driver, the reader, or inductives.
            double gb = 1024.0 * 1024 * 1024;
            report.WriteLine($"  by phase: EnsureSort {tc.AllocEnsureSort / gb:F1} GB, " +
                              $"Infer {tc.AllocInfer / gb:F1} GB, " +
                              $"IsDefEq {tc.AllocIsDefEq / gb:F1} GB, " +
                              $"HeightOf {tc.AllocHeight / gb:F1} GB, " +
                              $"rollback {tc.AllocRollback / gb:F1} GB, " +
                              $"tail {tc.AllocTail / gb:F1} GB");
            report.WriteLine($"  inductives {allocInductives / gb:F1} GB, " +
                              $"all other declarations {allocDriver / gb:F1} GB (includes the phases above)");
            report.WriteLine($"  AddDeclaration total {tc.AllocAddDeclaration / gb:F1} GB");
            report.WriteLine($"  calls: WhnfCore {tc.WhnfCoreCalls:N0}, InferCore {tc.InferCoreCalls:N0}, " +
                              $"IsDefEqCore {tc.IsDefEqCoreCalls:N0}, SpineOf {tc.SpineOfCalls:N0} " +
                              $"(avg {(tc.SpineOfCalls == 0 ? 0 : (double)tc.SpineOfArgs / tc.SpineOfCalls):F1} args)");
            report.WriteLine($"  calls: Traverse {Subst.TraverseCalls:N0} (pool miss {Subst.TraverseFallbackCalls:N0}), " +
                              $"Instantiate1 {Subst.Instantiate1Calls:N0}, " +
                              $"InternLevelList {file.Exprs.InternLevelListCalls:N0}, " +
                              $"arena blocks {file.Exprs.BlocksAllocated:N0} " +
                              $"(reused {file.Exprs.BlocksReused:N0}, intern resizes {file.Exprs.InternResizes:N0})");
            report.WriteLine($"  memo: Traverse hits {Subst.TraverseMemoHits:N0}, " +
                              $"instantiate hits {Subst.InstantiateMemoHits:N0}, " +
                              $"Instantiate1 hits {Subst.Instantiate1MemoHits:N0}, " +
                              $"Lift hits {Subst.LiftMemoHits:N0}, " +
                              $"Abstract hits {Subst.AbstractMemoHits:N0}");
            report.WriteLine($"  WORK: Traverse steps {Subst.TraverseSteps:N0} " +
                              $"({(Subst.TraverseCalls == 0 ? 0 : (double)Subst.TraverseSteps / Subst.TraverseCalls):F1}/call), " +
                              $"intern probe steps {file.Exprs.ProbeSteps:N0} " +
                              $"({(file.Exprs.ProbeCalls == 0 ? 0 : (double)file.Exprs.ProbeSteps / file.Exprs.ProbeCalls):F2}/call)");
            report.WriteLine($"  WORK: worst ACCEPTED declaration {tc.MaxTraverseStepsAccepted:N0} steps " +
                              $"({file.Names.Format(tc.MaxTraverseStepsAcceptedName)})");
            report.WriteLine($"  WORK: second worst {tc.SecondTraverseStepsAccepted:N0} steps " +
                              $"({file.Names.Format(tc.SecondTraverseStepsAcceptedName)})");
            report.WriteLine($"  WORK by kind: Instantiate {Subst.StepsInstantiate:N0}, " +
                              $"Instantiate1 {Subst.StepsInstantiate1:N0}, " +
                              $"Lift {Subst.StepsLift:N0}, Abstract {Subst.StepsAbstract:N0}");
            report.WriteLine($"  Abstract: {Subst.AbstractCalls:N0} calls, {Subst.AbstractVars:N0} vars, " +
                              $"{(Subst.AbstractCalls == 0 ? 0 : (double)Subst.StepsAbstract / Subst.AbstractCalls):F0} steps/call, " +
                              $"{(Subst.AbstractCalls == 0 ? 0 : (double)Subst.AbstractVars / Subst.AbstractCalls):F1} vars/call");
            report.WriteLine($"  Abstract: {Subst.AbstractHits:N0} rewrites from " +
                              $"{Subst.AbstractFVarsSeen:N0} free variables seen over " +
                              $"{Subst.StepsAbstract:N0} nodes walked " +
                              $"({(Subst.StepsAbstract == 0 ? 0 : 100.0 * Subst.AbstractHits / Subst.StepsAbstract):F4}% productive)");
            if (Subst.MeasureSharing)
            {
                long ts = Subst.TraverseSteps;
                report.WriteLine($"  SHARING: {Subst.RevisitedSteps:N0} of {ts:N0} steps revisited a " +
                                  $"(node, depth) already seen in the same traversal " +
                                  $"({(ts == 0 ? 0 : 100.0 * Subst.RevisitedSteps / ts):F1}%)");
            }

            report.WriteLine($"  WORK: fuel burned {tc.FuelBurned:N0}, universe level steps {tc.LevelSteps:N0}");
            report.WriteLine($"  WORK: level instantiation {tc.LevelInstantiationSteps:N0} steps over " +
                              $"{tc.LevelInstantiationCalls:N0} calls " +
                              $"({(tc.LevelInstantiationCalls == 0 ? 0 : (double)tc.LevelInstantiationSteps / tc.LevelInstantiationCalls):F0}/call), " +
                              $"{tc.LevelInstantiationIdentities:N0} by the parameters themselves");

            long instSteps = Subst.StepsInstantiate + Subst.StepsInstantiate1;
            long instWork = Subst.InstantiateSubstituted + Subst.InstantiateRenumbered;
            report.WriteLine($"  Instantiate: {Subst.InstantiateSubstituted:N0} substituted, " +
                              $"{Subst.InstantiateRenumbered:N0} renumbered, {Subst.InstantiateInert:N0} inert, " +
                              $"over {instSteps:N0} nodes " +
                              $"({(instSteps == 0 ? 0 : 100.0 * instWork / instSteps):F2}% productive)");
            long wT = tc.WhnfCacheHits + tc.WhnfCacheMisses, dT = tc.DefEqCacheHits + tc.DefEqCacheMisses;
            report.WriteLine($"  CACHE: whnf {tc.WhnfCacheHits:N0}/{wT:N0} " +
                              $"({(wT == 0 ? 0 : 100.0 * tc.WhnfCacheHits / wT):F1}% hit), " +
                              $"defeq {tc.DefEqCacheHits:N0}/{dT:N0} " +
                              $"({(dT == 0 ? 0 : 100.0 * tc.DefEqCacheHits / dT):F1}% hit)");
            long iT = tc.InferCacheHits + tc.InferCacheMisses;
            report.WriteLine($"  CACHE: infer {tc.InferCacheHits:N0}/{iT:N0} " +
                              $"({(iT == 0 ? 0 : 100.0 * tc.InferCacheHits / iT):F1}% hit), " +
                              $"proof-irrelevance checks {tc.ProofIrrelevanceChecks:N0}");
            report.WriteLine($"  DEFEQ: arguments of the same definition compared first {tc.SameHeadArgumentChecks:N0}, " +
                              $"found equal {tc.SameHeadArgumentsEqual:N0}, given up {tc.SameHeadArgumentsAbandoned:N0}");
            report.WriteLine($"  DEFEQ: differing arguments not compared, being proofs or never read {tc.ProofArgumentsNotCompared:N0}");
            long oT = tc.InferOnlyCacheHits + tc.InferOnlyCacheMisses;
            report.WriteLine($"  CACHE: infer-only {tc.InferOnlyCacheHits:N0}/{oT:N0} " +
                              $"({(oT == 0 ? 0 : 100.0 * tc.InferOnlyCacheHits / oT):F1}% hit)");
            report.WriteLine($"  LOCALS: binders entered with the variable of an earlier entry {tc.ScopedLocalReuses:N0}");
            report.WriteLine($"  RUNS: {tc.RunsOfDeclarations:N0} runs of declarations, " +
                              $"{tc.DeclarationsContinuingARun:N0} declarations checked with the terms and memos of the ones before");
            long cT = tc.WhnfCoreCacheHits + tc.WhnfCoreCacheMisses;
            report.WriteLine($"  CACHE: whnf-core {tc.WhnfCoreCacheHits:N0}/{cT:N0} " +
                              $"({(cT == 0 ? 0 : 100.0 * tc.WhnfCoreCacheHits / cT):F1}% hit)");
            report.WriteLine($"  CACHE: kept across declarations: constant types {tc.ConstTypeCacheHits:N0}, " +
                              $"closed-term types {tc.KeptTypeHits:N0}, equalities {tc.KeptEqualityHits:N0}");
            report.WriteLine($"  reader {readerAlloc / gb:F1} GB, " +
                              $"unattributed {(GC.GetTotalAllocatedBytes(false) - readerAlloc - tc.AllocEnsureSort
                                  - tc.AllocInfer - tc.AllocIsDefEq - tc.AllocHeight - tc.AllocRollback) / gb:F1} GB");
        }

        void ReportFamilies()
        {
            report.WriteLine($"Inductives checked   {inductivesChecked,6:N0}");
            report.WriteLine($"Recursors matched    {recursorsMatched,6:N0}   " +
                              $"generated type identical to Lean's own");
            report.WriteLine($"Recursors differing  {recursorsMismatched,6:N0}   " +
                              $"syntactically; {recursorsDefEq:N0} of them in binder annotations alone, " +
                              $"{recursorsMismatched - recursorsDefEq:N0} not");
            if (mismatches.Count > 0)
                report.WriteLine($"  e.g. {string.Join(", ", mismatches)}");
            report.WriteLine($"Recursor rules       {tc.RulesIdentical + tc.RulesEqualUpToBinderInfo,6:N0}   " +
                              $"as derived; {tc.RulesEqualUpToBinderInfo:N0} of them with binder annotations " +
                              "written differently");
            report.WriteLine($"K flag disagreements {kFlagMismatches,5:N0}");
            if (kMismatchNames.Count > 0)
                report.WriteLine($"  {string.Join(", ", kMismatchNames)}");
            report.WriteLine($"Eta flag disagreements {etaFlagMismatches,3:N0}");
            if (etaMismatchNames.Count > 0)
                report.WriteLine($"  {string.Join(", ", etaMismatchNames)}");
            report.WriteLine($"Structures {tc.StructureCount,7:N0}   projection-capable; " +
                              $"{tc.EtaStructureCount:N0} eta-capable, " +
                              $"{tc.StructureCount - tc.EtaStructureCount:N0} without eta, being recursive or indexed");
            (int trustedBuiltins, int reservedBuiltins) = tc.BuiltinCounts;
            report.WriteLine($"Built-ins {trustedBuiltins,8:N0}   of {reservedBuiltins:N0} admitted, each checked to be the declaration Lean's core library gives it");

            // The differing recursors grouped by the kind of their first difference, so that a
            // handful of causes does not read as one undifferentiated number.
            if (tallies.RecursorDifferences.Count > 0)
            {
                report.WriteLine();
                report.WriteLine("Recursor differences by shape:");
                foreach ((string shape, int n) in tallies.RecursorDifferences.OrderByDescending(kv => kv.Value))
                {
                    report.WriteLine($"  {n,7:N0}  {shape}");
                    if (tallies.RecursorDifferenceExamples.TryGetValue(shape, out List<string>? ex))
                        report.WriteLine($"           {string.Join(", ", ex)}");
                }
            }
        }

        // More and shorter rounds in ascending places. That pays where this thread checks
        // them itself, in one session, and not where each is handed out from its start.
        if (onThreads && tc.UseValueChecker && roundFirstSteps > 0 && !largeFile)
        {
            long startMs = sw.ElapsedMilliseconds;
            reached = ReachedByAdmissions(file, tc);
            rounds.SchedulingMs += sw.ElapsedMilliseconds - startMs;
        }

        // The end of one declaration is the start of the next, by the clock that costs least to read.
        long lastDeclEndMs = Environment.TickCount64;
        // The last declaration always takes the way of the loop, which ends there. (A limit means one thread.)
        bool registersInRuns = onThreads && !hasTargetHooks && gate is null && BeforeDeclarationForTesting is null;
        int lastOfRuns = file.Declarations.Count - 1;
        for (int next = 0; next < file.Declarations.Count; next++)
        {
            if (registersInRuns && next < lastOfRuns)
            {
                int reachedNow = RegisterRun(next, lastOfRuns);
                if (reachedNow < 0) return null;
                if (reachedNow != next && allocOfInductives) CountAllocation(false);
                next = processed = seen = reachedNow;
            }
            ExportedDeclaration decl = file.Declarations[next];
            long declStartMs = lastDeclEndMs;
            string? declarationName = hasTargetHooks ? file.Names.Format(decl.Name) : null;
            string DeclName() => declarationName ??= file.Names.Format(decl.Name);
            string DeclText() => LeanName.Format(file.Names, decl.Name);
            declarationIndex = processed;
            processed++;
            bool everythingBeforeWasChecked = budget == 0;
            DeclarationVerdict declarationVerdict = DeclarationVerdict.Accepted;
            // Read by the target hooks alone.
            long sharingTraverseStart = hasTargetHooks ? Subst.TraverseSteps : 0;
            long sharingRevisitedStart = hasTargetHooks ? Subst.RevisitedSteps : 0;
            long fuelStart = tc.FuelBurned;
            bool measuringTargetSharing = hasTargetHooks && sharingProbe.Target.Length > 0 && sharingProbe.BeginTarget(declarationName!);
            bool previousRollback = tc.RollbackScratchPerDeclaration;
            if (traced.Length > 0 && MatchesTarget(traced, declarationName!))
                tc.RollbackScratchPerDeclaration = false;
            using IDisposable? targetWork = hasTargetHooks && stopper.HasTarget
                ? stopper.ApplyTargetWork(
                    declarationName!,
                    () => tc.MaxTraverseStepsPerDeclaration,
                    value => tc.MaxTraverseStepsPerDeclaration = value)
                : null;
            using IDisposable? targetFuel = hasTargetHooks && stopper.HasTarget
                ? stopper.ApplyTargetFuel(
                    declarationName!,
                    () => tc.FuelPerDeclaration,
                    value => tc.FuelPerDeclaration = value)
                : null;

            if (seen > 0 && seen % HeartbeatEvery == 0 && !onThreads)
            {
                long ms = sw.ElapsedMilliseconds;
                report.WriteLine(
                    $"  ..{seen,9:N0}/{file.Declarations.Count:N0}  {checkedOk:N0} ok, {failed:N0} failed, " +
                    $"{budget:N0} budget  [{(ms - heartbeatBase) / 1000.0,6:F1}s for the last {HeartbeatEvery:N0}]");
                report.Flush();
                heartbeatBase = ms;
            }

            // Split the loop body by declaration kind. AddDeclaration reports its own phases;
            // everything else — the inductive path, with its recursor generation and comparison —
            // is invisible without this, and 44% of the run's allocation was unattributed.
            bool isInductive = decl is ExportedInductive;
            if (isInductive != allocOfInductives) CountAllocation(isInductive);
            if (isInductive && onThreads) inFullFromMs = Environment.TickCount64;

            try
            {
                BeforeDeclarationForTesting?.Invoke(DeclName());
                host.ThrowIfStopped();

                // A declaration the manifest vouches for is admitted without its check; every
                // other one goes to the kernel below.
                if (gate is not null && gate.TryAdmit(decl)) { }
                else switch (decl)
                {
                    case ExportedAxiom ax:
                        Admit(ConstantKind.Axiom, ax.Name, ax.LevelParams, ax.Type, null);
                        assumed++;
                        break;

                    case ExportedTheorem thm:
                        Admit(ConstantKind.Theorem, thm.Name, thm.LevelParams, thm.Type, thm.Value);
                        checkedOk++;
                        checkedTheorems.Add(thm.Name);
                        break;

                    case ExportedDefinition def:
                        Admit(ConstantKind.Definition, def.Name, def.LevelParams, def.Type, def.Value,
                            ReducibilityOf(def.Hints), HeightOf(def.Hints));
                        checkedOk++;
                        break;

                    case ExportedOpaque op:
                        Admit(ConstantKind.Opaque, op.Name, op.LevelParams, op.Type, op.Value,
                            ReducibilityKind.Opaque);
                        checkedOk++;
                        break;

                    case ExportedQuot q:
                        // Quot is primitive: its computation rule is built in rather than
                        // derived from constructors. The kernel admits each of the four
                        // constants only at the one type that rule is sound for, so these are
                        // checked declarations and not assumptions.
                        AdmitQuot(q);
                        checkedOk++;
                        break;

                    case ExportedInductive ind:
                    {
                        // What the record says about itself is checked before anything in it is
                        // used: who owns which constructor, that every member lists the same
                        // family, and that the recursors are the family's own and no others.
                        ValidateFamilyRecord(ind);
                        if (namesNestedPrefix) RefuseNestedPrefix(ind, nestedPrefix, file.Exprs, file.Names);
                        GeneratedFamilyPlan plan = BuildFamilyPlan(ind, file.Names);
                        InductiveDecl[] declarations = plan.Declarations;

                        tc.MotiveUniverse = MotiveUniverseOf(declarations[0].LevelParams, file.Names);

                        // A family the driver rejects below, after the kernel admitted it, is
                        // withdrawn again, as Lean keeps nothing of a declaration that fails.
                        (InductiveAdmission opened, RecursorMeta[] derivedRecursors) = AdmitFamily(ind, plan);
                        using InductiveAdmission admission = opened;

                        int nestedCount = derivedRecursors.Length - declarations.Length;
                        RecursorInfo[] exportedRecursors = StatedFamily.RecursorsOf(ind, tc, derivedRecursors, file.Names);
                        if (nestedCount > 0) nestedFamilies++;

                        inductivesChecked += declarations.Length;

                        // Lean exports whether a type is recursive, which decides structure eta.
                        // The kernel derives the same fact from the constructor fields, so the
                        // two are compared rather than assumed to agree.
                        foreach (InductiveType type in ind.Types)
                        {
                            bool structure = type.Ctors.Length == 1 && type.NumIndices == 0;
                            bool etaCapable = tc.TryEtaStructureConstructor(type.Name, out _);
                            if (etaCapable != (type.Features?.Eta ?? (structure && !type.IsRec)))
                            {
                                etaFlagMismatches++;
                                if (etaMismatchNames.Count < reportTop)
                                    etaMismatchNames.Add(
                                        $"{file.Names.Format(type.Name)} (lean isRec={type.IsRec}, ours eta={etaCapable})");
                            }
                        }

                        // The kernel has derived its own recursors and uses only those. What the
                        // export states about them is now compared, and a recursor that differs
                        // is a rejection: the file claims an eliminator this family does not
                        // have, and everything after it was elaborated against that claim.
                        InductiveException? firstRecursorMismatch = null;
                        foreach (RecursorInfo exported in exportedRecursors)
                        {
                            string? difference = StatedFamily.Difference(
                                tc, file.Exprs, file.Names, exported, out bool identical, out bool equal);
                            bool isK = tc.FindRecursor(exported.Name)!.IsK;
                            if (isK != exported.K)
                            {
                                kFlagMismatches++;
                                if (kMismatchNames.Count < reportTop)
                                    kMismatchNames.Add($"{file.Names.Format(exported.Name)} (lean={exported.K}, ours={isK})");
                            }

                            if (identical) recursorsMatched++;
                            else
                            {
                                recursorsMismatched++;
                                if (equal) recursorsDefEq++;

                                ConstantInfo generated = env.Get(exported.Name);
                                string? where = FirstDifference(file.Exprs, generated.Type, exported.Type);

                                // Keyed on the SHAPE of the difference, not on where it was found.
                                // The path is a property of the recursor — `/body/body/dom/...` is
                                // as good as unique — so keying on the whole string produces one
                                // bucket per recursor and says nothing. What repeats, and therefore
                                // what can be characterized, is the kind pair after the colon.
                                string shape = ShapeOf(where);
                                tallies.RecursorDifferences[shape] = tallies.RecursorDifferences.TryGetValue(shape, out int rn) ? rn + 1 : 1;
                                if (!tallies.RecursorDifferenceExamples.TryGetValue(shape, out List<string>? ex))
                                    tallies.RecursorDifferenceExamples[shape] = ex = [];
                                if (ex.Count < 4) ex.Add(file.Names.Format(exported.Name));

                                if (mismatches.Count < reportTop)
                                    mismatches.Add($"{file.Names.Format(exported.Name)} [{where}]");
                            }

                            if (difference is not null)
                                firstRecursorMismatch ??= StatedFamily.Mismatch(file.Names, exported, difference);
                        }

                        if (firstRecursorMismatch is not null) throw firstRecursorMismatch;

                        admission.Commit();
                        tc.EndAdmissionAhead();
                        break;
                    }
                }

                if (seen + 1 == file.Declarations.Count) tc.CheckQuotients(quotNames);
                gate?.Entered(decl);
            }
            catch (Exception) when (onThreads)
            {
                // Not accepted, out of memory while the threads hold their share of it, or a
                // fault: the check on several threads ends here, and what this is, is for
                // the single-threaded check to say.
                return null;
            }
            catch (OperationCanceledException) when (host.Stop is { Requested: true })
            {
                // Whoever called the check wants no answer any more, and gets none.
                throw;
            }
            catch (BudgetExceededException ex)
            {
                budget++;
                declarationVerdict = DeclarationVerdict.Budgeted;
                string nameText = DeclName();

                // Named, not just counted. A declined declaration is no verdict, which is
                // different from a rejection, and an outcome nobody can attribute to a
                // declaration is not one anyone can act on. These also do not enter the
                // environment, so they head their own cascades.
                firstProblems.ReportBudget(
                    nameText,
                    ex.Message,
                    seen + 1,
                    file.Declarations.Count);
                budgetNames.Add(nameText);
                host.Problem(DeclText(), KernelMessage.WithNames(ex.Message, file.Names));
            }
            catch (InductiveException ex)
            {
                failed++;
                if (everythingBeforeWasChecked) rejected++;
                declarationVerdict = DeclarationVerdict.Failed;
                string nameText = DeclName();
                host.Problem(DeclText(), KernelMessage.WithNames(ex.Message, file.Names));
                firstProblems.ReportFailure(
                    nameText,
                    ex.Message,
                    seen + 1,
                    file.Declarations.Count);
                tallies.Categorize(nameText, ex.Message);
                if (failures.Count < reportTop)
                    failures.Add((nameText, Truncate(ex.Message) + "  <- " + TopFrame(ex)));
            }
            catch (TypeCheckException ex)
            {
                failed++;
                if (everythingBeforeWasChecked) rejected++;
                if (ex.Message.Contains("is reserved for a built-in", StringComparison.Ordinal)) ownRule ??= $"{DeclText()}: {ex.Message}";
                declarationVerdict = DeclarationVerdict.Failed;
                string nameText = DeclName();
                host.Problem(DeclText(), KernelMessage.WithNames(ex.Message, file.Names));
                firstProblems.ReportFailure(
                    nameText,
                    ex.Message,
                    seen + 1,
                    file.Declarations.Count);

                // When a named declaration is being traced, print the two types that failed
                // to match. The message alone never says enough to act on.
                if (traced.Length > 0 && MatchesTarget(traced, nameText))
                {
                    var pp = new Printer(file.Exprs, file.Names);
                    report.WriteLine($"TRACE {traced}: {ex.Message}");
                    report.WriteLine($"  at       {TopFrame(ex)}");
                    if (ex.Expected.TryResolve(file.Exprs, out ExprId expected)
                        && ex.Actual.TryResolve(file.Exprs, out ExprId actual))
                    {
                        Drill(tc, pp, file.Exprs, expected, actual, depth: 0);

                        // Ask the naive kernel the same question. It normalizes fully and
                        // has no lazy delta, so if it accepts a pair the fast kernel
                        // rejected, the defect is in the fast kernel's strategy rather than
                        // in a missing rule — and if it rejects too, the two terms really do
                        // not converge and the cause is upstream of definitional equality.
                        var referee = new Diesis.Ref.RefChecker(env, file.Exprs, tc);
                        referee.ResetFuel();
                        string verdict;
                        try { verdict = referee.IsDefEq(expected, actual) ? "ACCEPTS" : "also rejects"; }
                        catch (BudgetExceededException) { verdict = "ran out of budget"; }
                        catch (TypeCheckException e2) { verdict = $"errored: {Truncate(e2.Message)}"; }

                        report.WriteLine($"  naive kernel {verdict}");
                    }

                    report.WriteLine();
                }

                tallies.Categorize(nameText, ex.Message);
                if (failures.Count < reportTop)
                    failures.Add((nameText, Truncate(ex.Message) + "  <- " + TopFrame(ex)));
            }
            catch (Exception ex) when (ex is not (ResourceLimitException or OutOfMemoryException))
            {
                // The kernel answers with the three exceptions above and nothing else. Anything
                // else — an index out of range, a null reference, a broken invariant — says
                // the checker is wrong, and counting it as a rejection would let a bug in the
                // checker pass for a verdict on the file.
                throw new CheckerFaultException(DeclName(), seen + 1, file.Declarations.Count, ex);
            }

            tc.RollbackScratchPerDeclaration = previousRollback;

            // Name the declarations that are actually costing the time, as they happen.
            //
            // This is the other half of the heartbeat and the more useful half. The heartbeat
            // says the run is moving; this says WHAT is slow, while there is still a chance to
            // act on it. The Mathlib run that motivated both spent twelve hours in silence, and
            // the whole diagnosis afterwards — that a handful of declarations were each burning
            // the full traversal budget — is something these two lines would have said in the
            // first ten minutes.
            //
            // It costs one clock read and one subtraction per DECLARATION, and nothing for one that
            // is only registered here and checked later on another thread. The kernel's per-node
            // path is untouched: everything printed here comes from counters the kernel already
            // maintains for its own budgeting, so observability rides along on work that was
            // being done anyway rather than adding any.
            if (onThreads && inFullFromMs < 0 && !hasTargetHooks)
            {
                seen++;
                continue;
            }

            lastDeclEndMs = Environment.TickCount64;
            long declMs = lastDeclEndMs - (inFullFromMs >= 0 ? inFullFromMs : declStartMs);
            inFullFromMs = -1;
            if (declMs >= slowMs)
            {
                slowDeclarations.Report(
                    declMs,
                    tc.TraverseStepsThisDeclaration,
                    DeclName(),
                    seen + 1,
                    file.Declarations.Count);
            }

            if (measuringTargetSharing)
                sharingProbe.CompleteTarget(
                    declarationName!,
                    measuringTargetSharing,
                    Subst.TraverseSteps - sharingTraverseStart,
                    Subst.RevisitedSteps - sharingRevisitedStart);

            if (hasTargetHooks && stopper.HasTarget && stopper.TryStop(
                declarationName!,
                declarationVerdict,
                seen + 1,
                file.Declarations.Count,
                tc.FuelBurned - fuelStart,
                Subst.TraverseSteps - sharingTraverseStart,
                declMs))
                break;

            // Nothing after the traced declaration can inform it, and at library scale the
            // rest is the difference between a ten-second loop and a thirteen-minute one.
            if (traced.Length > 0 && MatchesTarget(traced, declarationName!)) break;

            if (++seen >= limit) break;
        }
        CountAllocation(false);

        if (onThreads)
        {
            report.WriteLine(
                $"  {registeredCount:N0} declarations registered and {inductivesChecked:N0} inductive types admitted " +
                $"in {sw.Elapsed.TotalSeconds:F1}s; {rounds.Checked:N0} of the declarations were checked first, " +
                $"because an admission could read them: {rounds.CheckedOnThreads:N0} in " +
                $"{rounds.RoundsOnThreads:N0} rounds on several threads ({rounds.OnThreadsMs / 1000.0:F1}s), " +
                $"{rounds.CheckedOnFirstThread:N0} in {rounds.RoundsOnFirstThread:N0} rounds on this one " +
                $"({rounds.OnFirstThreadMs / 1000.0:F1}s); finding them took {rounds.SchedulingMs / 1000.0:F1}s");
            report.Flush();
            try
            {
                // The last round: whatever no admission could read.
                if (mayAdmitAhead && threadsStarted)
                {
                    CheckRound(tc.ScheduleRestWithoutRepeats(onThreads: work => StartedThreads().Run(work), scheduled: () =>
                    {
                        if (orderAhead is not null) orderAhead.GoesBack = new(tc.NamesOnlyEarlierConstants);
                    }), last: true, onForksOnly: true);
                    tc.ConfirmRepeats();
                }
                else
                {
                    CheckRound(tc.ScheduleRest(releaseCheckers: threadsStarted), last: true);
                }
            }
            catch (Exception)
            {
                return null;
            }

            if (tc.UncheckedCount != 0)
                throw new InvalidOperationException(
                    $"{tc.UncheckedCount:N0} registered declaration(s) were left unchecked.");

            // Every check passed. The threads end here, and what they counted joins the
            // report below.
            if (roundThreads.Threads is { } ended)
            {
                ended.Dispose();
                ended.AddSubstCounters();
            }
        }

        sw.Stop();

        int total = assumed + checkedOk + failed + budget + (gate?.Admitted ?? 0);
        report.WriteLine($"Checked   {checkedOk,7:N0}   definitions, theorems, opaques and quotient constants verified");
        report.WriteLine($"Assumed   {assumed,7:N0}   axioms, admitted once their type was checked");
        report.WriteLine($"Failed    {failed,7:N0}");
        report.WriteLine($"Budget    {budget,7:N0}   declined: stack, numeral size, term table, or a ceiling set for the run");
        // The Arena reads the exit status. An accepted file gets only the lines that the
        // measuring scripts read: compiling and formatting the full report costs more
        // than checking a small file does. --check-export prints all of it.
        bool brief = !host.WantsReport || ((arena || part is not null) && failed == 0 && budget == 0);
        if (brief) ReportEssentials();
        else ReportWork();
        if (budgetNames.Count > 0)
            report.WriteLine($"  {string.Join(", ", budgetNames)}");
        // CPU time alongside wall clock. Wall clock on a machine running other work has been
        // swinging 403-957s across identical runs, which is too noisy to judge a change by; CPU
        // time is far less sensitive to contention and is the number to compare.
        TimeSpan cpu = Environment.CpuUsage.TotalTime;
        report.WriteLine($"Total     {total,7:N0}   in {sw.Elapsed.TotalSeconds:F1}s wall " +
                          $"({total / Math.Max(sw.Elapsed.TotalSeconds, 1e-9):N0}/s), " +
                          $"{cpu.TotalSeconds:F1}s CPU");
        report.WriteLine();

        if (!brief) ReportFamilies();
        report.WriteLine();

        if (tallies.Causes.Count > 0)
        {
            // Grouped rather than listed. Failures cascade -- a declaration that failed is not
            // admitted, so every one that uses it reports an unknown constant -- and a raw list
            // is mostly noise.
            report.WriteLine("Failures by cause:");
            var ordered = new List<KeyValuePair<string, int>>(tallies.Causes);
            ordered.Sort((x, y) => y.Value.CompareTo(x.Value));
            foreach ((string cause, int n) in ordered)
            {
                report.WriteLine($"  {n,7:N0}  {cause}");
                if (tallies.ExamplesByCause.TryGetValue(cause, out List<string>? names))
                    report.WriteLine($"           {string.Join(", ", names)}");
            }
            report.WriteLine();

            report.WriteLine($"Examples:");
            foreach ((string name, string reason) in failures)
                report.WriteLine($"  {name,-38} {reason}");
            report.WriteLine();
        }

        // Cross-check every admitted declaration with the naive kernel. Its only job is to
        // disagree; a disagreement is a bug in the fast kernel's optimizations, which a
        // library run cannot find on its own because it exercises the fast paths by
        // definition.
        if (host.Setting("DIESIS_CROSSCHECK") is not null)
        {
            var referee = new Diesis.Ref.RefChecker(env, file.Exprs, tc);
            int agreed = 0, disagreed = 0, refBudget = 0;
            var disagreements = new List<string>();

            // The reference is far slower than the production checker, and a library takes it
            // hours, so this phase reports as the check does: a heartbeat at a fixed number of
            // constants, each disagreement and each constant the reference could not finish when
            // it happens, and the slowest re-checks as they are found. A run stopped from outside
            // then says how far it got.
            const int CrossCheckHeartbeatEvery = 1_000;
            int toRecheck = env.Constants.Count();
            int rechecked = 0;
            var slowRechecks = new SlowDeclarationReporter(report, capacity: 40);
            report.WriteLine($"Cross-check: re-checking {toRecheck:N0} constants with the reference checker");

            var swRef = Stopwatch.StartNew();
            foreach (ConstantInfo info in env.Constants)
            {
                long startMs = swRef.ElapsedMilliseconds;
                try { referee.Recheck(info); agreed++; }
                catch (BudgetExceededException ex)
                {
                    refBudget++;
                    report.WriteLine($"  cross-check stopped: {file.Names.Format(info.Name)} [{Truncate(ex.Message)}]");
                }
                catch (TypeCheckException ex)
                {
                    disagreed++;
                    string what = $"{file.Names.Format(info.Name)} [{Truncate(ex.Message)}]";
                    report.WriteLine($"  cross-check DIFFERED: {what}");
                    if (disagreements.Count < reportTop)
                        disagreements.Add(what);
                }

                rechecked++;
                long ms = swRef.ElapsedMilliseconds - startMs;
                if (ms >= slowMs)
                    slowRechecks.Report(ms, referee.Steps, file.Names.Format(info.Name), rechecked, toRecheck);
                if (rechecked % CrossCheckHeartbeatEvery == 0)
                {
                    report.WriteLine($"  cross-check {rechecked:N0} of {toRecheck:N0}: agreed {agreed:N0}, " +
                                      $"differed {disagreed:N0}, stopped {refBudget:N0}, {swRef.Elapsed.TotalSeconds:F1}s");
                    report.Flush();
                }
            }
            swRef.Stop();

            report.WriteLine($"Cross-check agreed   {agreed,6:N0}");
            report.WriteLine($"Cross-check differed {disagreed,6:N0}");
            report.WriteLine($"Cross-check budget   {refBudget,6:N0}   stopped by the naive kernel's stack or the step ceiling");
            report.WriteLine($"  in {swRef.Elapsed.TotalSeconds:F1}s");
            if (disagreements.Count > 0)
                report.WriteLine($"  e.g. {string.Join(", ", disagreements)}");
            report.WriteLine();
        }

        // A concrete end-to-end result: one real theorem, with what it rests on.
        if (!brief && checkedTheorems.Count > 0)
        {
            NameId sample = checkedTheorems[checkedTheorems.Count / 2];
            NameId[] closure = env.AxiomClosure(file.Exprs, sample);
            report.WriteLine($"Sample verified theorem: {file.Names.Format(sample)}");
            report.WriteLine($"  rests on {closure.Length} axioms and quotient constants");
            int shown = 0;
            foreach (NameId n in closure)
            {
                if (shown++ >= 8) { report.WriteLine("    ..."); break; }
                report.WriteLine($"    {file.Names.Format(n)}");
            }
        }

        int unprocessed = file.Declarations.Count - processed;
        LastRunValueCheckerOperations = tc.ValueCheckerOperations;
        int undecided = budget + (failed - rejected) + unprocessed;
        int exitCode = ExitCodeFor(rejected, undecided);
        report.WriteLine();
        string verdictLine = exitCode switch
        {
            ExitAccepted => "VERDICT   accepted: " + WhatWasChecked(file.Declarations.Count),
            ExitRejected => $"VERDICT   rejected: {rejected:N0} declaration(s) are not valid",
            _ => "VERDICT   declined: " + string.Join(", ", new[]
                {
                    budget > 0 ? $"{budget:N0} could not be finished (stack, numeral size, term table, or a ceiling set for the run)" : null,
                    failed - rejected > 0
                        ? $"{failed - rejected:N0} failed after an unchecked declaration" : null,
                    unprocessed > 0 ? $"{unprocessed:N0} were not reached" : null,
                }.Where(static part => part is not null)),
        };
        (exitCode, verdictLine) = AskTwice(exitCode, verdictLine);
        if (gate is not null)
        {
            try
            {
                return gate.Conclude(exitCode, verdictLine, checkedOk, assumed, failed, budget + (failed - rejected), unprocessed);
            }
            catch (Exception ex) when (onThreads && RanOutOfMemory(ex))
            {
                // The check on one thread holds less, and has the last word.
                return null;
            }
        }
        report.WriteLine(verdictLine);
        if (exitCode == ExitAccepted) host.Accepted(file, tc, resourceBudget);
        return exitCode;

        // A part of a file, the terms of an earlier check and a pipe cannot be read by another kernel.
        (int, string) AskTwice(int exit, string line) =>
            host.WholeText is { } text ? SecondOpinion.Join(text.Open, text.Bytes, () => true, exit, line, host.SecondLimit, host, ownRule)
            : part is null && host is not Seal.SealReplay && CanReadAgain(path)
                ? SecondOpinion.Join(path, stamp, exit, line, host.SecondLimit, host, ownRule)
                : (exit, line);
    }

    // Work shared among threads throws what they threw as one exception.
    private static bool RanOutOfMemory(Exception ex) => ex is OutOfMemoryException
        || (ex is AggregateException several && several.Flatten().InnerExceptions.Any(static e => e is OutOfMemoryException));

    [ThreadStatic]
    private static long _threadCliValueCheckerOps;

    internal static long ThreadValueCheckerOperations => _threadCliValueCheckerOps;

    [ThreadStatic]
    private static long _lastRunValueCheckerOps;

    internal static long LastRunValueCheckerOperations
    {
        get => _lastRunValueCheckerOps;
        private set => _lastRunValueCheckerOps = value;
    }

    private static bool MatchesTarget(string target, string declaration)
    {
        if (target.Length == 0)
            return false;

        return target.EndsWith('*')
            ? StartsWithVisiblePrefix(
                declaration.AsSpan(),
                target.AsSpan(0, target.Length - 1))
            : EqualsVisible(declaration.AsSpan(), target.AsSpan());
    }

    private static bool EqualsVisible(
        ReadOnlySpan<char> declaration,
        ReadOnlySpan<char> target)
    {
        int di = 0;
        int ti = 0;
        while (true)
        {
            while (di < declaration.Length && IsUnpairedSurrogate(declaration, di))
                di++;
            while (ti < target.Length && IsUnpairedSurrogate(target, ti))
                ti++;

            if (di >= declaration.Length || ti >= target.Length)
                return di >= declaration.Length && ti >= target.Length;
            if (declaration[di++] != target[ti++])
                return false;
        }
    }

    private static bool StartsWithVisiblePrefix(
        ReadOnlySpan<char> declaration,
        ReadOnlySpan<char> prefix)
    {
        int di = 0;
        for (int pi = 0; pi < prefix.Length; pi++)
        {
            while (di < declaration.Length && IsUnpairedSurrogate(declaration, di))
                di++;

            if (di >= declaration.Length || declaration[di] != prefix[pi])
                return false;
            di++;
        }

        return true;
    }

    private static bool IsUnpairedSurrogate(ReadOnlySpan<char> text, int index)
    {
        char c = text[index];
        if (char.IsHighSurrogate(c))
            return index + 1 >= text.Length || !char.IsLowSurrogate(text[index + 1]);
        if (char.IsLowSurrogate(c))
            return index == 0 || !char.IsHighSurrogate(text[index - 1]);
        return false;
    }

    /// <summary>What the kernel is handed for one inductive record, and the recursors it states.</summary>
    internal sealed class GeneratedFamilyPlan(
        InductiveDecl[] declarations,
        NameId[] recursorNames,
        RecursorInfo?[] recursors)
    {
        public InductiveDecl[] Declarations { get; } = declarations;

        /// <summary>The name the kernel gives each member's recursor: <c>Member.rec</c>.</summary>
        public NameId[] RecursorNames { get; } = recursorNames;
        /// <summary>The recursor the record states for each member, where it states one.</summary>
        public RecursorInfo?[] Recursors { get; } = recursors;
    }

    /// <summary>
    /// Checks that an inductive record is consistent with itself before any of it is used.
    /// </summary>
    /// <remarks>
    /// A record lists types, constructors and recursors separately and cross-refers between
    /// them, so it can describe things no declaration produces: a constructor of a type that
    /// is not in the family, two types that each claim to be a family of one, a constructor
    /// numbered out of order. Each is a way to get a constant admitted that the family's own
    /// check never looks at.
    /// </remarks>
    internal static void ValidateFamilyRecord(ExportedInductive family)
    {
        static InductiveException Malformed(string message)
            => new(InductiveErrorCode.MalformedRecord, message);

        if (family.Types.Length == 0)
            throw Malformed("an inductive record declares no type");

        InductiveType first = family.Types[0];
        var memberNames = new HashSet<int>();
        foreach (InductiveType type in family.Types)
        {
            if (!memberNames.Add(type.Name.Value))
                throw Malformed("a type is declared twice in one family");
            if (type.All.Length != family.Types.Length)
                throw Malformed("a type's member list is not the family it is declared in");
            for (int i = 0; i < family.Types.Length; i++)
                if (type.All[i] != family.Types[i].Name)
                    throw Malformed("a type's member list is not the family it is declared in");
            if (type.NumParams != first.NumParams)
                throw Malformed("the members of a family disagree about the number of parameters");
            if (!type.LevelParams.AsSpan().SequenceEqual(first.LevelParams))
                throw Malformed("the members of a family disagree about their universe parameters");
        }

        var constructors = new Dictionary<int, ConstructorInfo>();
        foreach (ConstructorInfo ctor in family.Ctors)
            if (!constructors.TryAdd(ctor.Name.Value, ctor))
                throw Malformed("a constructor is declared twice in one family");

        int owned = 0;
        foreach (InductiveType type in family.Types)
        {
            for (int position = 0; position < type.Ctors.Length; position++)
            {
                if (!constructors.TryGetValue(type.Ctors[position].Value, out ConstructorInfo? ctor))
                    throw Malformed("a type lists a constructor the record does not declare");
                if (ctor.Induct != type.Name)
                    throw Malformed("a constructor is listed by a type other than the one it names");
                if (ctor.Cidx != (uint)position)
                    throw Malformed("a constructor's index is not its position in its type's list");
                if (ctor.NumParams != type.NumParams)
                    throw Malformed("a constructor disagrees with its type about the number of parameters");
                if (!ctor.LevelParams.AsSpan().SequenceEqual(first.LevelParams))
                    throw Malformed("a constructor disagrees with its type about universe parameters");
                owned++;
            }
        }

        // Positions are distinct within a type and a constructor names one type, so equal
        // counts mean every constructor is listed exactly once.
        if (owned != family.Ctors.Length)
            throw Malformed("the record declares a constructor that no type in it lists");

        var recursorNames = new HashSet<int>();
        foreach (RecursorInfo recursor in family.Recs)
        {
            if (!recursorNames.Add(recursor.Name.Value))
                throw Malformed("a recursor is declared twice in one family");
            if (recursor.All.Length != family.Types.Length)
                throw Malformed("a recursor's member list is not the family it is declared in");
            for (int i = 0; i < family.Types.Length; i++)
                if (recursor.All[i] != family.Types[i].Name)
                    throw Malformed("a recursor's member list is not the family it is declared in");
        }
    }

    /// <summary>
    /// Refuses a quotient constant whose universe parameters are not named as Lean names them,
    /// which its checker compares with the rest of the declaration.
    /// </summary>
    internal static void RequireQuotientLevels(ExportedQuot stated, NameTable names)
    {
        NameId[] levels = stated.Kind == QuotKind.Lift ? [names.FromParts("u"), names.FromParts("v")] : [names.FromParts("u")];
        if (!stated.LevelParams.AsSpan().SequenceEqual(levels))
            throw new TypeCheckException($"this quotient constant has {levels.Length} universe parameter(s), named {string.Join(", ", levels.Select(names.Format))}");
    }

    /// <summary>
    /// Refuses a family whose types or constructors mention a name below <c>_nested</c>, as a
    /// constant or as the structure of a projection.
    /// </summary>
    /// <remarks>
    /// Lean reserves the prefix (<c>check_no_nested_aux</c>) for the copies of containers that
    /// its check of a nested family makes. This kernel makes no copies, so the name means nothing
    /// to it, and the family is refused only because Lean refuses it.
    /// </remarks>
    internal static void RefuseNestedPrefix(ExportedInductive family, NameId prefix, ExprArena a, NameTable names)
    {
        var seen = new HashSet<ExprId>();
        var pending = new Stack<ExprId>();
        foreach (InductiveType type in family.Types) pending.Push(type.Type);
        foreach (ConstructorInfo ctor in family.Ctors) pending.Push(ctor.Type);
        while (pending.TryPop(out ExprId e))
        {
            if (!seen.Add(e)) continue;
            switch (a.Kind(e))
            {
                case ExprKind.Const:
                    RefuseBelow(a.ConstName(e));
                    break;
                case ExprKind.Proj:
                    RefuseBelow(a.ProjStruct(e));
                    pending.Push(a.ProjExpr(e));
                    break;
                case ExprKind.App:
                    pending.Push(a.AppFn(e));
                    pending.Push(a.AppArg(e));
                    break;
                case ExprKind.Lam:
                case ExprKind.ForallE:
                    pending.Push(a.BindingDomain(e));
                    pending.Push(a.BindingBody(e));
                    break;
                case ExprKind.LetE:
                    pending.Push(a.LetType(e));
                    pending.Push(a.LetValue(e));
                    pending.Push(a.LetBody(e));
                    break;
            }
        }

        void RefuseBelow(NameId name)
        {
            for (NameId n = name; names.TryDecompose(n, out NameId above, out _, out _); n = above)
                if (n == prefix)
                    throw new InductiveException(InductiveErrorCode.MalformedRecord,
                        $"{names.Format(name)} uses the reserved prefix _nested");
        }
    }

    /// <summary>
    /// Requires that every constructor of a container that a family nests in has the name of its type
    /// in front.
    /// </summary>
    /// <remarks>
    /// Lean copies the container, and each type declared with it, under a helper name and puts that
    /// name in place of the type's in front of each constructor (<c>elim_nested_inductive_fn</c>). A
    /// constructor without it keeps its name, which is taken, and Lean refuses the family. This kernel
    /// makes no copies, so the name means nothing to it, and the family is refused only because Lean
    /// refuses it. A private constructor has such a name.
    /// </remarks>
    /// <param name="nested">The derived recursors of the nested occurrences, one for each copy Lean makes.</param>
    internal static void RequireNamesOfContainers(ReadOnlySpan<RecursorMeta> nested, NameTable names)
    {
        foreach (RecursorMeta copy in nested)
            foreach (NameId ctor in copy.CtorNames)
                if (!IsBelow(ctor, copy.InductiveName))
                    throw new InductiveException(InductiveErrorCode.MalformedRecord,
                        $"a container's constructor without its type's name: {names.Format(ctor)} of {names.Format(copy.InductiveName)}");

        bool IsBelow(NameId name, NameId prefix)
        {
            for (NameId n = name; names.TryDecompose(n, out NameId above, out _, out _); n = above)
                if (above == prefix) return true;
            return false;
        }
    }

    /// <summary>
    /// Turns a validated inductive record into what the kernel checks, and pairs every declared
    /// member with the recursor the record states for it.
    /// </summary>
    /// <remarks>
    /// Each declared member's recursor is named <c>Member.rec</c>; those of nested occurrences
    /// are named by the caller of <see cref="TypeChecker.AddInductiveFamily"/>. The names are the
    /// kernel's to choose, not the record's: a record that offers any other recursor, or one more,
    /// or one fewer, is describing eliminators the family does not have. That is judged after
    /// the family itself has been checked, so a family that is invalid is reported as that and
    /// not as a record with the wrong recursors.
    /// </remarks>
    internal static GeneratedFamilyPlan BuildFamilyPlan(ExportedInductive family, NameTable names)
    {
        var constructors = new Dictionary<int, ConstructorInfo>();
        foreach (ConstructorInfo ctor in family.Ctors) constructors[ctor.Name.Value] = ctor;

        var stated = new Dictionary<int, RecursorInfo>();
        foreach (RecursorInfo recursor in family.Recs) stated[recursor.Name.Value] = recursor;

        var declarations = new InductiveDecl[family.Types.Length];
        var recursorNames = new NameId[family.Types.Length];
        var recursors = new RecursorInfo?[family.Types.Length];
        for (int i = 0; i < family.Types.Length; i++)
        {
            InductiveType type = family.Types[i];
            recursorNames[i] = names.Str(type.Name, "rec");
            stated.TryGetValue(recursorNames[i].Value, out recursors[i]);

            var ctorDecls = new ConstructorDecl[type.Ctors.Length];
            for (int c = 0; c < ctorDecls.Length; c++)
                ctorDecls[c] = new ConstructorDecl(type.Ctors[c], constructors[type.Ctors[c].Value].Type);

            declarations[i] = new InductiveDecl(type.Name, type.LevelParams, type.Type,
                type.NumParams, type.NumIndices, ctorDecls, type.Features);
        }

        return new GeneratedFamilyPlan(declarations, recursorNames, recursors);
    }

    /// <summary>
    /// The terms of the one recursor the record states for a family of one, handed to the kernel
    /// so that it need not make them a second time. They have no part in what it derives.
    /// </summary>
    internal static StatedRecursor? StatedOf(GeneratedFamilyPlan plan)
    {
        if (plan.Recursors.Length != 1 || plan.Recursors[0] is not { } only) return null;
        var rules = new ExprId[only.Rules.Length];
        for (int i = 0; i < rules.Length; i++) rules[i] = only.Rules[i].Rhs;
        return new StatedRecursor(only.Type, rules);
    }

    /// <summary>
    /// Lean's name for the universe a recursor eliminates into: <c>u</c>, or the first of
    /// <c>u_1</c>, <c>u_2</c>, … that is no universe parameter of the family.
    /// </summary>
    internal static NameId MotiveUniverseOf(NameId[] family, NameTable names)
    {
        NameId u = names.FromParts("u");
        for (int i = 1; Array.IndexOf(family, u) >= 0; i++)
            u = names.FromParts("u_" + i.ToString(CultureInfo.InvariantCulture));
        return u;
    }

    /// <summary>
    /// What, if anything, the record states about its types and constructors that is not what the
    /// kernel derived: how many fields a constructor has, and whether a type is recursive.
    /// </summary>
    /// <remarks>
    /// Nothing the kernel does rests on either. Lean's own program for export files compares them,
    /// the second from format 3.2.0 on, and so refuses a file that misstates them.
    /// </remarks>
    internal static string? DescribeMemberDifference(
        ExportedInductive family, TypeChecker tc, RecursorMeta[] derived, NameTable names)
    {
        var stated = new Dictionary<int, ConstructorInfo>();
        foreach (ConstructorInfo ctor in family.Ctors) stated[ctor.Name.Value] = ctor;

        for (int i = 0; i < family.Types.Length; i++)
        {
            InductiveType type = family.Types[i];
            if (type.Features is not null && tc.FindInductive(type.Name)!.IsRecursive != type.IsRec)
                return $"the record states isRec = {(type.IsRec ? "true" : "false")} for {names.Format(type.Name)} and the kernel derives the opposite";

            for (int c = 0; c < type.Ctors.Length; c++)
            {
                uint fields = derived[i].CtorFieldCounts[c];
                if (stated[type.Ctors[c].Value].NumFields != fields)
                    return $"the record states {stated[type.Ctors[c].Value].NumFields} field(s) for {names.Format(type.Ctors[c])} and it has {fields}";
            }
        }

        return null;
    }

    /// <summary>
    /// What, if anything, a stated recursor gets wrong about the one the kernel derived, apart
    /// from its type.
    /// </summary>
    internal static string? DescribeRecursorDifference(
        ExprArena terms,
        RecursorInfo stated,
        RecursorMeta derived,
        ConstantInfo generated)
    {
        if (!generated.LevelParams.AsSpan().SequenceEqual(stated.LevelParams))
            return stated.LevelParams.Length > generated.LevelParams.Length
                ? "it eliminates into every universe and the family only into Prop"
                : "its universe parameters are not the derived ones";
        if (stated.NumParams != derived.NumParams) return "its parameter count differs";
        if (stated.NumIndices != derived.NumIndices) return "its index count differs";
        if (stated.NumMotives != derived.NumMotives) return "its motive count differs";
        if (stated.NumMinors != derived.NumMinors) return "its minor premise count differs";
        if (stated.K != derived.IsK) return "its K flag differs";
        if (stated.Rules.Length != derived.RuleRightHandSides.Length) return "its rule count differs";
        // Comparing such a type would make a local for every number up to that of the variable.
        if (terms.LooseBVars(stated.Type) != 0) return "its type names a variable that has no binder";
        for (int i = 0; i < stated.Rules.Length; i++)
        {
            if (stated.Rules[i].Ctor != derived.CtorNames[i]) return "its rules name other constructors";
            if (stated.Rules[i].NFields != derived.CtorFieldCounts[i]) return "a rule's field count differs";
        }

        return null;
    }

    /// <summary>
    /// Reports the first structural difference between two terms, as a path.
    /// </summary>
    /// <remarks>
    /// More useful than printing both terms: recursor types are large, and what is wanted is
    /// the position and nature of the first divergence, not a wall of syntax to eyeball.
    /// </remarks>
    internal static string? FirstDifference(ExprArena a, ExprId x, ExprId y, string path = "")
    {
        if (a.SameLeaf(x, y)) return null;

        ExprKind kx = a.Kind(x), ky = a.Kind(y);
        if (kx != ky) return $"{path}: kind {kx} vs {ky}";

        switch (kx)
        {
            case ExprKind.ForallE:
            case ExprKind.Lam:
                if (a.Binder(x) != a.Binder(y))
                    return $"{path}: binder annotation {a.Binder(x)} vs {a.Binder(y)}";
                return FirstDifference(a, a.BindingDomain(x), a.BindingDomain(y), path + "/dom")
                    ?? FirstDifference(a, a.BindingBody(x), a.BindingBody(y), path + "/body");

            case ExprKind.App:
                return FirstDifference(a, a.AppFn(x), a.AppFn(y), path + "/fn")
                    ?? FirstDifference(a, a.AppArg(x), a.AppArg(y), path + "/arg");

            case ExprKind.Sort:
                return $"{path}: different universes";

            case ExprKind.Const:
                return a.ConstName(x) != a.ConstName(y)
                    ? $"{path}: different constants"
                    : $"{path}: same constant, different universe arguments";

            case ExprKind.BVar:
                return $"{path}: bvar {a.BVarIndex(x)} vs {a.BVarIndex(y)}";

            case ExprKind.Proj:
                return FirstDifference(a, a.ProjExpr(x), a.ProjExpr(y), path + "/proj");

            default:
                return $"{path}: differing {kx}";
        }
    }

    /// <summary>The two subterms at the place <see cref="FirstDifference"/> reports.</summary>
    private static (ExprId X, ExprId Y)? FirstDifferingPair(ExprArena a, ExprId x, ExprId y)
    {
        if (a.SameLeaf(x, y)) return null;

        ExprKind kind = a.Kind(x);
        if (kind != a.Kind(y)) return (x, y);

        switch (kind)
        {
            case ExprKind.ForallE:
            case ExprKind.Lam:
                if (a.Binder(x) != a.Binder(y)) return (x, y);
                return FirstDifferingPair(a, a.BindingDomain(x), a.BindingDomain(y))
                    ?? FirstDifferingPair(a, a.BindingBody(x), a.BindingBody(y));

            case ExprKind.App:
                return FirstDifferingPair(a, a.AppFn(x), a.AppFn(y))
                    ?? FirstDifferingPair(a, a.AppArg(x), a.AppArg(y));

            case ExprKind.Proj:
                return FirstDifferingPair(a, a.ProjExpr(x), a.ProjExpr(y)) ?? (x, y);

            default:
                return (x, y);
        }
    }

    /// <summary>The kind of a difference, with the path it was found at stripped off.</summary>
    /// <remarks>
    /// <see cref="FirstDifference"/> returns "<c>&lt;path&gt;: &lt;what&gt;</c>", and the path is
    /// effectively unique per recursor. Grouping by the whole string gives one bucket per
    /// recursor, which is a list wearing a histogram's clothes.
    /// </remarks>
    private static string ShapeOf(string? where)
    {
        if (where is null) return "?";
        int colon = where.IndexOf(": ", StringComparison.Ordinal);
        return colon < 0 ? where : where[(colon + 2)..];
    }

    /// <summary>What one run counts for the parts of its report that group by cause.</summary>
    private sealed class ReportTallies
    {
        public readonly Dictionary<string, int> RecursorDifferences = [];
        public readonly Dictionary<string, List<string>> RecursorDifferenceExamples = [];
        public readonly Dictionary<string, int> Causes = [];

        /// <summary>Up to a handful of named examples per cause, rather than the first few overall.</summary>
        /// <remarks>
        /// Collecting examples globally is close to useless once one cause dominates: the list
        /// fills with cascade failures and the interesting minority never appears. Keeping
        /// examples per cause is what makes the tail diagnosable.
        /// </remarks>
        public readonly Dictionary<string, List<string>> ExamplesByCause = [];

        public void Categorize(string name, string message)
        {
            string cause = CauseOf(message);
            Causes[cause] = Causes.TryGetValue(cause, out int n) ? n + 1 : 1;

            if (!ExamplesByCause.TryGetValue(cause, out List<string>? list))
                ExamplesByCause[cause] = list = [];
            if (list.Count < 12) list.Add(name);
        }
    }

    private const string CascadeCause = "depends on a declaration that failed earlier (cascade)";

    private static string CauseOf(string message)
    {
        return message switch
        {
            _ when message.Contains("projections require", StringComparison.Ordinal)
                => "structure projection",
            _ when message.Contains("Unknown constant", StringComparison.Ordinal)
                => CascadeCause,
            _ when message.Contains("wrong type", StringComparison.Ordinal)
                => "argument type mismatch",
            _ when message.Contains("non-function type", StringComparison.Ordinal)
                => "applied a non-function",
            _ when message.Contains("Expected a type", StringComparison.Ordinal)
                => "expected a type",
            _ when message.Contains("does not have its declared type", StringComparison.Ordinal)
                => "value does not match declared type",
            _ => "other",
        };
    }

    /// <summary>The first frame of our own code in a stack trace.</summary>
    /// <remarks>
    /// Reasoning about which check rejected a declaration from the message alone kept
    /// producing plausible wrong answers. The throw site is not ambiguous.
    /// </remarks>
    internal static string TopFrame(Exception ex)
    {
        string? trace = ex.StackTrace;
        if (trace is null) return "";

        // Infer, IsDefEq and Whnf recur, so the innermost frames are always the same three
        // names and say nothing. What identifies the failure is the first frame that is not
        // one of them: which check was running when inference was called.
        foreach (string line in trace.Split('\n'))
        {
            string t = line.Trim();
            if (!t.Contains("Diesis.", StringComparison.Ordinal)) continue;
            if (t.Contains(".Infer", StringComparison.Ordinal)) continue;
            if (t.Contains(".IsDefEq", StringComparison.Ordinal)) continue;
            if (t.Contains(".Whnf", StringComparison.Ordinal)) continue;
            if (t.Contains(".EnsureSort", StringComparison.Ordinal)) continue;

            int at = t.IndexOf(" in ", StringComparison.Ordinal);
            string frame = at > 0 ? t[..at] : t;
            return frame.Replace("at Diesis.TypeChecker.", "", StringComparison.Ordinal)
                        .Replace("at Diesis.Bench.", "", StringComparison.Ordinal);
        }

        return "";
    }

    /// <summary>
    /// Reduces both sides, and when they agree on a head, descends into the first argument
    /// where they still differ.
    /// </summary>
    /// <remarks>
    /// A mismatch reported at the top of a term is almost never where the problem is. Two
    /// sides routinely reduce to the same head and disagree several arguments down, so
    /// printing only the outermost pair shows the symptom and hides the cause. This walks to
    /// the innermost disagreement, which is the term that actually failed to reduce.
    /// </remarks>
    private static void Drill(TypeChecker tc, Printer pp, ExprArena a, ExprId x, ExprId y, int depth)
    {
        string pad = new(' ', 2 + depth * 2);
        Console.WriteLine($"{pad}expected {Shorten(pp.Print(x))}");
        Explain(tc, pp, pad + "  E", x);
        Console.WriteLine($"{pad}actual   {Shorten(pp.Print(y))}");
        Explain(tc, pp, pad + "  A", y);

        if (depth >= 6) return;

        ExprId nx = Last(tc, x), ny = Last(tc, y);
        (ExprId hx, List<ExprId> ax) = Spine(a, nx);
        (ExprId hy, List<ExprId> ay) = Spine(a, ny);

        if (hx != hy || ax.Count != ay.Count || ax.Count == 0)
        {
            // The spine comparison cannot go further: the heads differ, or the two are
            // binders. Say where the first structural difference is and show the two
            // subterms there in full, since the shortened lines above usually agree.
            if (FirstDifferingPair(a, nx, ny) is { } pair)
            {
                Console.WriteLine($"{pad}-- first structural difference at {FirstDifference(a, nx, ny)}");
                Console.WriteLine($"{pad}   expected there: {pp.Print(pair.X)}");
                Console.WriteLine($"{pad}   actual there:   {pp.Print(pair.Y)}");
            }

            return;
        }

        for (int i = 0; i < ax.Count; i++)
        {
            if (ax[i] == ay[i]) continue;
            Console.WriteLine($"{pad}-- heads agree; argument {i} differs:");
            Drill(tc, pp, a, ax[i], ay[i], depth + 1);
            return;
        }
    }

    private static ExprId Last(TypeChecker tc, ExprId e)
    {
        List<(TypeChecker.ReductionRule Rule, ExprId Term)> steps;
        try { steps = tc.ExplainWhnf(e); }
        catch (ResourceLimitException) { throw; }
        catch (Exception) { return e; }
        return steps.Count == 0 ? e : steps[^1].Term;
    }

    private static (ExprId Head, List<ExprId> Args) Spine(ExprArena a, ExprId e)
    {
        var args = new List<ExprId>();
        while (a.Kind(e) == ExprKind.App) { args.Add(a.AppArg(e)); e = a.AppFn(e); }
        args.Reverse();
        return (e, args);
    }

    /// <summary>Prints the reduction sequence of a term, one rule per line.</summary>
    private static void Explain(TypeChecker tc, Printer pp, string label, ExprId term)
    {
        List<(TypeChecker.ReductionRule Rule, ExprId Term)> steps;
        try { steps = tc.ExplainWhnf(term); }
        catch (ResourceLimitException) { throw; }
        catch (Exception ex) { Console.WriteLine($"    {label}: reduction threw {ex.GetType().Name}"); return; }

        if (steps.Count == 0)
        {
            Console.WriteLine($"    {label}: already stuck");
            return;
        }

        foreach ((TypeChecker.ReductionRule rule, ExprId t) in steps)
            Console.WriteLine($"    {label} --{rule,-16}--> {Shorten(pp.Print(t))}");
    }

    private static string Shorten(string s) => s.Length <= 150 ? s : s[..150] + "…";

    private static string Truncate(string s)
        => s.Length <= 76 ? s : s[..76] + "...";
}
