using System;
using System.Collections.Generic;
using System.Diagnostics;
using System.Globalization;
using System.IO;
using System.Linq;
using Diesis;
using Diesis.Load;

namespace Diesis.Cli;

/// <summary>
/// Drives the kernel over a real Lean export and reports what it was able to verify.
/// </summary>
/// <remarks>
/// <para>
/// M1 has no inductive types, constructors or recursors, so their exported types are admitted
/// as <b>axioms</b> rather than checked. This is deliberate and is made visible rather than
/// glossed: a theorem checked in this mode has had its proof term genuinely verified, but
/// against assumed inductive machinery, and the axiom closure says exactly that.
/// </para>
/// <para>
/// When M2 lands and inductives are checked for real, those constants stop being axioms and
/// disappear from every closure. The size of the closure is therefore a live measure of how
/// much is still taken on trust — which is the honest way to report partial progress.
/// </para>
/// </remarks>
public static class CheckExport
{
    public enum DeclarationVerdict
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
    /// Called with each declaration's name just before it is checked. Tests use it to raise a
    /// fault inside the per-declaration check, which no valid kernel path does on purpose.
    /// </summary>
    internal static Action<string>? BeforeDeclarationForTesting { get; set; }

    /// <summary>The verdict on a whole file, as a process exit code.</summary>
    /// <param name="rejected">
    /// Declarations found invalid while every earlier declaration had been checked. A failure
    /// after an unchecked declaration may only be its consequence and is counted in
    /// <paramref name="undecided"/> instead.
    /// </param>
    /// <param name="undecided">
    /// Declarations that ran out of budget, were taken on trust, or failed downstream of one
    /// that was.
    /// </param>
    /// <remarks>
    /// Accepting means every declaration was checked by this kernel. A file with anything
    /// taken on trust is declined however much of it passed, because "accepted" from a proof
    /// checker is a statement about the whole file.
    /// </remarks>
    public static int ExitCodeFor(int rejected, int undecided)
        => rejected > 0 ? ExitRejected
         : undecided > 0 ? ExitDeclined
         : ExitAccepted;

    /// <summary>Stops a run immediately after one exact declaration name has been processed.</summary>
    public sealed class DeclarationStopper(
        string target,
        TextWriter output,
        string? targetWorkText = null,
        string? targetFuelText = null)
    {
        private readonly long? _targetWork = ParseTargetWork(targetWorkText);
        private readonly long? _targetFuel = ParseTargetFuel(targetFuelText);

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

        private static long? ParseTargetWork(string? text)
            => long.TryParse(text, NumberStyles.None, CultureInfo.InvariantCulture, out long value)
                && value > 0
                ? value
                : null;

        private static long? ParseTargetFuel(string? text)
            => long.TryParse(text, NumberStyles.None, CultureInfo.InvariantCulture, out long value)
                && value > 0
                ? value
                : null;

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
    public sealed class DeclarationSharingProbe(string setting, TextWriter output)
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
    public sealed class FirstProblemReporter(TextWriter output)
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
    public sealed class SlowDeclarationReporter(TextWriter output, int capacity)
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
    public static int Run(string path, int reportTop, IResourceBudget? resourceBudget = null)
    {
        int exit = ExitInternalError;
        System.Runtime.ExceptionServices.ExceptionDispatchInfo? failure = null;
        var worker = new System.Threading.Thread(
            () =>
            {
                try
                {
                    exit = RunCore(path, reportTop, resourceBudget);
                }
                catch (Exception ex)
                {
                    failure = System.Runtime.ExceptionServices.ExceptionDispatchInfo.Capture(ex);
                }
            },
            maxStackSize: int.MaxValue);

        worker.Start();
        worker.Join();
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

    /// <summary>The verdict on a file the reader would not load.</summary>
    /// <remarks>
    /// A format this reader was not written against is declined: it may be a perfectly good
    /// proof. Everything else is a file that states something no valid export states, including
    /// a declaration marked unsafe or partial, and that is a rejection.
    /// </remarks>
    internal static int ReportUnreadable(ExportFormatException ex)
    {
        bool unsupported = ex.Code == ExportErrorCode.BadHeader;
        Console.WriteLine(unsupported
            ? $"DECLINED  the export is in a format this checker does not read: {ex.Message}"
            : $"REJECTED  the export is not well formed: {ex.Message}");
        return unsupported ? ExitDeclined : ExitRejected;
    }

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

    /// <summary>The ceilings a caller asked for in the environment. Null means none.</summary>
    internal readonly record struct LimitSettings(long? Fuel, long? Work, long? CacheEntries);

    /// <summary>
    /// Reads <c>DIESIS_FUEL</c>, <c>DIESIS_WORK</c> and <c>DIESIS_CACHE</c>. Unset means no
    /// ceiling. A value that is set and is not a positive integer is refused, because ignoring
    /// it would run without the ceiling the caller believes is in force.
    /// </summary>
    internal static LimitSettings? ReadLimitSettings(TextWriter error)
    {
        bool ok = true;
        long? Read(string variable, long max)
        {
            string? text = Environment.GetEnvironmentVariable(variable);
            if (text is null) return null;
            if (long.TryParse(text, NumberStyles.None, CultureInfo.InvariantCulture, out long value)
                && value > 0 && value <= max)
                return value;
            error.WriteLine($"usage: {variable} must be a whole number from 1 to {max}, not '{text}'");
            ok = false;
            return null;
        }

        var settings = new LimitSettings(
            Read("DIESIS_FUEL", long.MaxValue),
            Read("DIESIS_WORK", long.MaxValue),
            Read("DIESIS_CACHE", int.MaxValue));
        return ok ? settings : null;
    }

    private static int RunCore(string path, int reportTop, IResourceBudget? resourceBudget)
    {
        if (ReadLimitSettings(Console.Error) is not { } limits)
            return ExitUsage;

        string traced = Environment.GetEnvironmentVariable("DIESIS_TRACE") ?? "";

        Console.WriteLine($"Reading {path} ...");
        var swRead = Stopwatch.StartNew();
        long readerAlloc0 = GC.GetTotalAllocatedBytes(false);
        ExportFile file;
        try
        {
            // The format asks only that an index be unused when defined and defined before use;
            // consecutive numbering is what exporters happen to do, not what the format requires.
            file = ExportReader.ReadFile(
                path,
                new ExportReaderOptions
                {
                    ResourceBudget = resourceBudget,
                    RequireSequentialIndices = false,
                });
        }
        catch (ExportFormatException ex)
        {
            return ReportUnreadable(ex);
        }
        catch (Exception ex) when (ex is IOException or UnauthorizedAccessException)
        {
            return ReportNoInput(path, ex, Console.Error);
        }
        long readerAlloc = GC.GetTotalAllocatedBytes(false) - readerAlloc0;
        swRead.Stop();

        Console.WriteLine($"  exporter {file.Metadata.ExporterName} {file.Metadata.ExporterVersion}, " +
                          $"format {file.Metadata.FormatVersion}, lean {file.Metadata.LeanVersion}");
        Console.WriteLine($"  {file.Declarations.Count:N0} declarations, {file.Exprs.Count:N0} terms, " +
                          $"{file.Names.Count:N0} names, {file.Levels.Count:N0} levels in {swRead.Elapsed.TotalSeconds:F1}s");
        Console.WriteLine();

        var env = new Env();
        var tc = new TypeChecker(env, file.Exprs, resourceBudget);

        // Nat and String literals are typed at these constants. FromParts interns, so this
        // resolves to the ids the export already created rather than making new ones.
        tc.SetLiteralTypes(file.Names.FromParts("Nat"), file.Names.FromParts("String"));

        // The kernel special-cases these rather than unfolding their definitions: unary
        // arithmetic is unusable at scale, and a literal that cannot meet a constructor
        // makes numerals opaque to definitional equality.
        tc.SetNatOps(new NatOps
        {
            Zero = file.Names.FromParts("Nat", "zero"),
            Succ = file.Names.FromParts("Nat", "succ"),
            Add = file.Names.FromParts("Nat", "add"),
            Sub = file.Names.FromParts("Nat", "sub"),
            Mul = file.Names.FromParts("Nat", "mul"),
            Div = file.Names.FromParts("Nat", "div"),
            Mod = file.Names.FromParts("Nat", "mod"),
            Pow = file.Names.FromParts("Nat", "pow"),
            Gcd = file.Names.FromParts("Nat", "gcd"),
            Beq = file.Names.FromParts("Nat", "beq"),
            Ble = file.Names.FromParts("Nat", "ble"),
            Land = file.Names.FromParts("Nat", "land"),
            Lor = file.Names.FromParts("Nat", "lor"),
            Xor = file.Names.FromParts("Nat", "xor"),
            ShiftLeft = file.Names.FromParts("Nat", "shiftLeft"),
            ShiftRight = file.Names.FromParts("Nat", "shiftRight"),
            BoolTrue = file.Names.FromParts("Bool", "true"),
            BoolFalse = file.Names.FromParts("Bool", "false"),
        });

        tc.EagerReduce = file.Names.FromParts("eagerReduce");
        // Stripped from the types of a recursor's binders, as Lean's kernel strips them.
        tc.TypeAnnotations = new TypeAnnotationNames
        {
            OptParam = file.Names.FromParts("optParam"),
            AutoParam = file.Names.FromParts("autoParam"),
            OutParam = file.Names.FromParts("outParam"),
            SemiOutParam = file.Names.FromParts("semiOutParam"),
        };

        tc.SetStringOps(new StringOps
        {
            StringOfList = file.Names.FromParts("String", "ofList"),
            CharType = file.Names.FromParts("Char"),
            CharOfNat = file.Names.FromParts("Char", "ofNat"),
            ListNil = file.Names.FromParts("List", "nil"),
            ListCons = file.Names.FromParts("List", "cons"),
        });

        // Ceilings exist only when the caller asks for them (see TypeChecker.NoLimit).
        if (limits.Fuel is long fuelValue)
        {
            tc.FuelPerDeclaration = fuelValue;
            Console.WriteLine($"  step ceiling per declaration set to {fuelValue:N0} (DIESIS_FUEL)");
        }

        // A deterministic memo ceiling keeps one pathological declaration from committing an
        // unobserved dictionary resize. It is deliberately independent of host pressure so a
        // cache miss cannot change a logical verdict merely because the machine is different.
        if (limits.CacheEntries is long cacheValue)
        {
            tc.CacheEntryLimit = (int)cacheValue;
            Console.WriteLine($"  term memo cache entry limit set to {cacheValue:N0}");
        }

        // The traversal ceiling is separate from the step ceiling: one step can drive a
        // substitution over millions of nodes. A declaration stopped by either says which.
        if (limits.Work is long workValue)
        {
            tc.MaxTraverseStepsPerDeclaration = workValue;
            Console.WriteLine($"  traversal ceiling per declaration set to {workValue:N0} (DIESIS_WORK)");
        }

        // Tracing drills into the two terms a failure reported, and rollback discards exactly
        // those. Retain scratch only for the named declaration: disabling rollback for the
        // whole prefix turns a targeted diagnostic into tens of gigabytes of unrelated debris.
        if (traced.Length > 0)
        {
            Console.WriteLine($"  keeping reduction debris only for trace target {traced}");
        }
        else if (Environment.GetEnvironmentVariable("DIESIS_ROLLBACK") == "0")
        {
            tc.RollbackScratchPerDeclaration = false;
            Console.WriteLine("  keeping reduction debris (DIESIS_ROLLBACK=0)");
        }

        if (Environment.GetEnvironmentVariable("DIESIS_NOPOOL") is not null)
        {
            Subst.PoolStacks = false;
            Console.WriteLine("  substitution stacks not pooled");
        }

        if (Environment.GetEnvironmentVariable("DIESIS_INFERONLY") == "0")
        {
            tc.UseInferOnly = false;
            Console.WriteLine("  inference inside reduction checks arguments (DIESIS_INFERONLY=0)");
        }

        if (Environment.GetEnvironmentVariable("DIESIS_WHNFCORECACHE") == "0")
        {
            tc.UseWhnfCoreCache = false;
            Console.WriteLine("  reduction without delta not cached (DIESIS_WHNFCORECACHE=0)");
        }

        if (Environment.GetEnvironmentVariable("DIESIS_CLCACHE") == "0")
        {
            tc.UseConstLevelCache = false;
            Console.WriteLine("  unfolding cache disabled (DIESIS_CLCACHE=0)");
        }

        var sharingProbe = new DeclarationSharingProbe(
            Environment.GetEnvironmentVariable("DIESIS_SHARING") ?? "",
            Console.Out);
        Subst.MeasureSharing = sharingProbe.MeasureGlobally;
        if (sharingProbe.MeasureGlobally)
        {
            Console.WriteLine("  measuring DAG sharing (slow; diagnostic only)");
        }
        else if (sharingProbe.Target.Length > 0)
        {
            Console.WriteLine($"  measuring DAG sharing only for {sharingProbe.Target}");
        }

        int loadedNodes = file.Exprs.Count;

        int assumed = 0, checkedOk = 0, failed = 0, budget = 0;

        // What the exit code is made of. A failure counts as a rejection only while everything
        // before it was checked; after a declaration that was skipped or taken on trust, a
        // failure may be nothing more than its consequence.
        int rejected = 0, processed = 0;
        int nestedFamilies = 0;
        var budgetNames = new List<string>();
        int inductivesChecked = 0, unsupportedInductives = 0, certifiedNestedIota = 0;
        int recursorsMatched = 0, recursorsMismatched = 0;
        int recursorsDefEq = 0;
        int kFlagMismatches = 0;
        var kMismatchNames = new List<string>();
        int etaFlagMismatches = 0;
        var etaMismatchNames = new List<string>();
        var quotNames = new QuotNames(
            Quot: file.Names.FromParts("Quot"),
            Mk: file.Names.FromParts("Quot", "mk"),
            Lift: file.Names.FromParts("Quot", "lift"),
            Ind: file.Names.FromParts("Quot", "ind"),
            Eq: file.Names.FromParts("Eq"),
            EqRefl: file.Names.FromParts("Eq", "refl"));
        var mismatches = new List<string>();
        var failures = new List<(string Name, string Reason)>();
        var checkedTheorems = new List<NameId>();
        var firstProblems = new FirstProblemReporter(Console.Out);
        var stopper = new DeclarationStopper(
            Environment.GetEnvironmentVariable("DIESIS_STOP") ?? "",
            Console.Out,
            Environment.GetEnvironmentVariable("DIESIS_TARGET_WORK"),
            Environment.GetEnvironmentVariable("DIESIS_TARGET_FUEL"));

        var sw = Stopwatch.StartNew();

        // A declaration limit, so that an experiment about the hot path costs a minute instead of
        // ten. Everything that has worked on this project came from making diagnosis cheap.
        int limit = int.MaxValue;
        if (Environment.GetEnvironmentVariable("DIESIS_LIMIT") is { } limitText
            && int.TryParse(limitText, out int limitValue) && limitValue > 0)
        {
            limit = limitValue;
            Console.WriteLine($"  stopping after {limit:N0} declarations");
        }

        int seen = 0;

        long allocInductives = 0, allocDriver = 0;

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
        if (Environment.GetEnvironmentVariable("DIESIS_SLOW") is { } slowText
            && long.TryParse(slowText, out long slowValue) && slowValue >= 0)
        {
            slowMs = slowValue;
            Console.WriteLine($"  naming declarations slower than {slowMs:N0} ms");
        }

        var slowDeclarations = new SlowDeclarationReporter(Console.Out, capacity: 40);

        foreach (ExportedDeclaration decl in file.Declarations)
        {
            long declStartMs = sw.ElapsedMilliseconds;
            string declarationName = file.Names.Format(decl.Name);
            processed++;
            bool everythingBeforeWasChecked = budget == 0 && unsupportedInductives == 0;
            DeclarationVerdict declarationVerdict = DeclarationVerdict.Accepted;
            long sharingTraverseStart = Subst.TraverseSteps;
            long sharingRevisitedStart = Subst.RevisitedSteps;
            long fuelStart = tc.FuelBurned;
            bool measuringTargetSharing = sharingProbe.BeginTarget(declarationName);
            bool previousRollback = tc.RollbackScratchPerDeclaration;
            if (MatchesTarget(traced, declarationName))
                tc.RollbackScratchPerDeclaration = false;
            using IDisposable targetWork = stopper.ApplyTargetWork(
                declarationName,
                () => tc.MaxTraverseStepsPerDeclaration,
                value => tc.MaxTraverseStepsPerDeclaration = value);
            using IDisposable targetFuel = stopper.ApplyTargetFuel(
                declarationName,
                () => tc.FuelPerDeclaration,
                value => tc.FuelPerDeclaration = value);

            if (seen > 0 && seen % HeartbeatEvery == 0)
            {
                long ms = sw.ElapsedMilliseconds;
                Console.WriteLine(
                    $"  ..{seen,9:N0}/{file.Declarations.Count:N0}  {checkedOk:N0} ok, {failed:N0} failed, " +
                    $"{budget:N0} budget  [{(ms - heartbeatBase) / 1000.0,6:F1}s for the last {HeartbeatEvery:N0}]");
                Console.Out.Flush();
                heartbeatBase = ms;
            }

            // Split the loop body by declaration kind. AddDeclaration reports its own phases;
            // everything else — the inductive path, with its recursor generation and comparison —
            // is invisible without this, and 44% of the run's allocation was unattributed.
            long declA0 = GC.GetAllocatedBytesForCurrentThread();
            bool isInductive = decl is ExportedInductive;

            try
            {
                BeforeDeclarationForTesting?.Invoke(declarationName);

                switch (decl)
                {
                    case ExportedAxiom ax:
                        tc.AddDeclaration(ConstantKind.Axiom, ax.Name, ax.LevelParams, ax.Type, null);
                        assumed++;
                        break;

                    case ExportedTheorem thm:
                        tc.AddDeclaration(ConstantKind.Theorem, thm.Name, thm.LevelParams, thm.Type, thm.Value);
                        checkedOk++;
                        checkedTheorems.Add(thm.Name);
                        break;

                    case ExportedDefinition def:
                        tc.AddDeclaration(ConstantKind.Definition, def.Name, def.LevelParams, def.Type, def.Value,
                            def.Hints.Kind switch
                            {
                                ReducibilityHintKind.Opaque => ReducibilityKind.Opaque,
                                ReducibilityHintKind.Abbrev => ReducibilityKind.Abbrev,
                                _ => ReducibilityKind.Regular,
                            },
                            def.Hints.Kind == ReducibilityHintKind.Regular ? def.Hints.Height : null);
                        checkedOk++;
                        break;

                    case ExportedOpaque op:
                        tc.AddDeclaration(ConstantKind.Opaque, op.Name, op.LevelParams, op.Type, op.Value,
                            ReducibilityKind.Opaque);
                        checkedOk++;
                        break;

                    case ExportedQuot q:
                        // Quot is primitive: its computation rule is built in rather than
                        // derived from constructors. The kernel admits each of the four
                        // constants only at the one type that rule is sound for, so these are
                        // checked declarations and not assumptions.
                        tc.AddQuot(quotNames, (QuotConstant)(int)q.Kind, q.Name, q.LevelParams, q.Type);
                        checkedOk++;
                        break;

                    case ExportedInductive ind:
                    {
                        // A family the driver rejects below, after the kernel admitted it, is
                        // withdrawn again, as Lean keeps nothing of a declaration that fails.
                        using InductiveAdmission admission = tc.OpenAdmission();

                        // What the record says about itself is checked before anything in it is
                        // used: who owns which constructor, that every member lists the same
                        // family, and that the recursors are the family's own and no others.
                        ValidateFamilyRecord(ind);
                        GeneratedFamilyPlan plan = BuildFamilyPlan(ind, file.Names);
                        InductiveDecl[] declarations = plan.Declarations;

                        // If Lean's recursor carries one more universe parameter than the
                        // inductive, that extra one is the motive's, and matching its name is
                        // what makes the generated type comparable to the exported one.
                        tc.MotiveUniverse =
                            plan.Recursors[0] is { } firstStated
                            && firstStated.LevelParams.Length > declarations[0].LevelParams.Length
                            ? firstStated.LevelParams[0]
                            : file.Names.FromParts("u");

                        // A family that occurs inside another inductive, as `Tree` does in
                        // `List Tree`, has further recursors, one for each such occurrence. The
                        // kernel finds the occurrences; only the names are supplied here.
                        NameId firstMember = declarations[0].Name;
                        RecursorMeta[] derivedRecursors = tc.AddInductiveFamily(
                            declarations,
                            plan.RecursorNames,
                            k => file.Names.Str(firstMember, "rec_" + k.ToString(CultureInfo.InvariantCulture)));

                        // The family is valid. Now the record must state its recursors, all of
                        // them and nothing else, and the right number of nested occurrences.
                        int nestedCount = derivedRecursors.Length - declarations.Length;
                        foreach (InductiveType type in ind.Types)
                            if (type.NumNested != (uint)nestedCount)
                                throw new InductiveException(InductiveErrorCode.MalformedRecord,
                                    $"the record states {type.NumNested} nested occurrence(s) and the family has {nestedCount}");

                        var statedByName = new Dictionary<int, RecursorInfo>();
                        foreach (RecursorInfo stated in ind.Recs) statedByName[stated.Name.Value] = stated;
                        var exportedRecursors = new RecursorInfo[derivedRecursors.Length];
                        for (int i = 0; i < exportedRecursors.Length; i++)
                            exportedRecursors[i] = statedByName.TryGetValue(derivedRecursors[i].Name.Value, out RecursorInfo? found)
                                ? found
                                : throw new InductiveException(InductiveErrorCode.RecursorMismatch,
                                    $"the record states no recursor named {file.Names.Format(derivedRecursors[i].Name)}");
                        if (ind.Recs.Length != exportedRecursors.Length)
                            throw new InductiveException(InductiveErrorCode.RecursorMismatch,
                                $"this family has {exportedRecursors.Length} recursor(s) and the record states {ind.Recs.Length}");
                        if (nestedCount > 0) nestedFamilies++;

                        inductivesChecked += declarations.Length;

                        // Lean exports the family-level recursion bit used by its structure-eta
                        // gate. The checked paths derive the same fact while validating recursive
                        // fields, so compare the independent results rather than assuming they
                        // agree. Trusted paths consume the exported bit directly.
                        foreach (InductiveType type in ind.Types)
                        {
                            bool projectionCapable = type.Ctors.Length == 1 && type.NumIndices == 0;
                            bool etaCapable = tc.TryEtaStructureConstructor(type.Name, out _);
                            if (etaCapable != (projectionCapable && !type.IsRec))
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
                        string? firstRecursorMismatch = null;
                        foreach (RecursorInfo exported in exportedRecursors)
                        {
                            RecursorMeta mine = tc.FindRecursor(exported.Name)
                                ?? throw new InvalidOperationException("the kernel did not register a recursor it generated");
                            ConstantInfo generated = env.Get(exported.Name);

                            if (mine.IsK != exported.K)
                            {
                                kFlagMismatches++;
                                if (kMismatchNames.Count < reportTop)
                                    kMismatchNames.Add($"{file.Names.Format(exported.Name)} (lean={exported.K}, ours={mine.IsK})");
                            }

                            string? difference = DescribeRecursorDifference(exported, mine, generated);

                            // The rules' right-hand sides must be the family's own as well, though
                            // reduction never uses the stated ones.
                            for (int r = 0; difference is null && r < exported.Rules.Length; r++)
                            {
                                bool sameRule;
                                try { sameRule = tc.RuleMatches(mine, r, exported.Rules[r].Rhs); }
                                catch (TypeCheckException) { sameRule = false; }
                                if (!sameRule)
                                    difference = $"its rule for {file.Names.Format(exported.Rules[r].Ctor)} " +
                                                 "is not the one the kernel derives";
                            }

                            // Hash-consing makes structural identity an integer compare, and
                            // binder names are excluded from node identity, so this *is* the
                            // alpha-equality test.
                            if (generated.Type == exported.Type) recursorsMatched++;
                            else
                            {
                                recursorsMismatched++;

                                // Syntactic identity is the strong question. Whether the two types
                                // are nonetheless DEFINITIONALLY equal is the one that matters: it
                                // separates "this kernel generates a different recursor" from "the
                                // same recursor written differently". Only the first is a
                                // disagreement; the second is presentation, and the export does not
                                // preserve enough to reproduce Lean's spelling (F-001). Running out
                                // of budget here leaves the question open and is reported as such.
                                bool sameUpToDefEq = false;
                                if (difference is null)
                                {
                                    try { sameUpToDefEq = tc.IsDefEq(generated.Type, exported.Type); }
                                    catch (TypeCheckException) { }
                                }

                                if (sameUpToDefEq) recursorsDefEq++;
                                else difference ??= "its type is not the one the kernel derives";

                                string? where = FirstDifference(file.Exprs, generated.Type, exported.Type);

                                // Keyed on the SHAPE of the difference, not on where it was found.
                                // The path is a property of the recursor — `/body/body/dom/...` is
                                // as good as unique — so keying on the whole string produces one
                                // bucket per recursor and says nothing. What repeats, and therefore
                                // what can be characterized, is the kind pair after the colon.
                                string shape = ShapeOf(where);
                                _recDiffs[shape] = _recDiffs.TryGetValue(shape, out int rn) ? rn + 1 : 1;
                                if (!_recDiffExamples.TryGetValue(shape, out List<string>? ex))
                                    _recDiffExamples[shape] = ex = [];
                                if (ex.Count < 4) ex.Add(file.Names.Format(exported.Name));

                                if (mismatches.Count < reportTop)
                                    mismatches.Add($"{file.Names.Format(exported.Name)} [{where}]");
                            }

                            if (difference is not null)
                                firstRecursorMismatch ??= $"{file.Names.Format(exported.Name)}: {difference}";
                        }

                        if (firstRecursorMismatch is not null)
                            throw new InductiveException(InductiveErrorCode.RecursorMismatch,
                                "the export states a recursor that is not the one this family has (" +
                                firstRecursorMismatch + ")");

                        admission.Commit();
                        break;
                    }
                }
            }
            catch (BudgetExceededException ex)
            {
                budget++;
                declarationVerdict = DeclarationVerdict.Budgeted;

                // Named, not just counted. "Ran out of fuel" is a distinct verdict from
                // "rejected" — it is the EXHAUSTED of the four-valued answer — and a verdict
                // nobody can attribute to a declaration is not a result anyone can act on.
                // These also do not enter the environment, so they head their own cascades.
                firstProblems.ReportBudget(
                    declarationName,
                    ex.Message,
                    seen + 1,
                    file.Declarations.Count);
                budgetNames.Add(declarationName);
            }
            catch (InductiveException ex)
            {
                failed++;
                if (everythingBeforeWasChecked) rejected++;
                declarationVerdict = DeclarationVerdict.Failed;
                firstProblems.ReportFailure(
                    declarationName,
                    ex.Message,
                    seen + 1,
                    file.Declarations.Count);
                Categorize(declarationName, ex.Message);
                if (failures.Count < reportTop)
                    failures.Add((declarationName, Truncate(ex.Message) + "  <- " + TopFrame(ex)));
            }
            catch (TypeCheckException ex)
            {
                failed++;
                if (everythingBeforeWasChecked) rejected++;
                declarationVerdict = DeclarationVerdict.Failed;
                firstProblems.ReportFailure(
                    declarationName,
                    ex.Message,
                    seen + 1,
                    file.Declarations.Count);

                // When a named declaration is being traced, print the two types that failed
                // to match. The message alone never says enough to act on.
                if (MatchesTarget(traced, declarationName))
                {
                    var pp = new Printer(file.Exprs, file.Names);
                    Console.WriteLine($"TRACE {traced}: {ex.Message}");
                    Console.WriteLine($"  at       {TopFrame(ex)}");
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

                        Console.WriteLine($"  naive kernel {verdict}");
                    }

                    Console.WriteLine();
                }

                Categorize(declarationName, ex.Message);
                if (failures.Count < reportTop)
                    failures.Add((declarationName, Truncate(ex.Message) + "  <- " + TopFrame(ex)));
            }
            catch (Exception ex) when (ex is not (ResourceLimitException or OutOfMemoryException))
            {
                // The kernel answers with the three exceptions above and nothing else. Anything
                // else — an index out of range, a null reference, a broken invariant — says
                // the checker is wrong, and counting it as a rejection would let a bug in the
                // checker pass for a verdict on the file.
                throw new CheckerFaultException(declarationName, seen + 1, file.Declarations.Count, ex);
            }

            tc.RollbackScratchPerDeclaration = previousRollback;

            long declDelta = GC.GetAllocatedBytesForCurrentThread() - declA0;
            if (isInductive) allocInductives += declDelta; else allocDriver += declDelta;

            // Name the declarations that are actually costing the time, as they happen.
            //
            // This is the other half of the heartbeat and the more useful half. The heartbeat
            // says the run is moving; this says WHAT is slow, while there is still a chance to
            // act on it. The Mathlib run that motivated both spent twelve hours in silence, and
            // the whole diagnosis afterwards — that a handful of declarations were each burning
            // the full traversal budget — is something these two lines would have said in the
            // first ten minutes.
            //
            // It costs one clock read and one subtraction per DECLARATION. The kernel's per-node
            // path is untouched: everything printed here comes from counters the kernel already
            // maintains for its own budgeting, so observability rides along on work that was
            // being done anyway rather than adding any.
            long declMs = sw.ElapsedMilliseconds - declStartMs;
            if (declMs >= slowMs)
            {
                slowDeclarations.Report(
                    declMs,
                    tc.TraverseStepsThisDeclaration,
                    declarationName,
                    seen + 1,
                    file.Declarations.Count);
            }

            sharingProbe.CompleteTarget(
                declarationName,
                measuringTargetSharing,
                Subst.TraverseSteps - sharingTraverseStart,
                Subst.RevisitedSteps - sharingRevisitedStart);

            if (stopper.TryStop(
                declarationName,
                declarationVerdict,
                seen + 1,
                file.Declarations.Count,
                tc.FuelBurned - fuelStart,
                Subst.TraverseSteps - sharingTraverseStart,
                declMs))
                break;

            // Nothing after the traced declaration can inform it, and at library scale the
            // rest is the difference between a ten-second loop and a thirteen-minute one.
            if (MatchesTarget(traced, declarationName)) break;

            if (++seen >= limit) break;
        }

        sw.Stop();

        int total = assumed + checkedOk + failed + budget;
        Console.WriteLine($"Checked   {checkedOk,7:N0}   definitions, theorems and opaques verified");
        Console.WriteLine($"Assumed   {assumed,7:N0}   axioms, and the constants of nested inductive families");
        Console.WriteLine($"Failed    {failed,7:N0}");
        Console.WriteLine($"Budget    {budget,7:N0}   declined: stack, numeral size, or a ceiling set for the run");
        Console.WriteLine($"Depth     {tc.MaxDefEqDepthSeen,7:N0}   deepest IsDefEq nesting");
        // Reported next to it because the two are unrelated and only one of them has ever been
        // the thing that ran out. Whnf nests through iota, projection and literal folding, none
        // of which the fuel budget can see, and on the full `Lean` environment that reached
        // 179,316 frames and killed the process outright.
        Console.WriteLine($"Whnf      {tc.MaxWhnfDepthSeen,7:N0}   deepest Whnf nesting");
        // How much of the run was the tail. On `Lean` one declaration is 37% of all traversal
        // work, so an average over the corpus is mostly a statement about that declaration —
        // this line is what makes that visible without reading a profile.
        if (slowDeclarations.Count > 0)
            Console.WriteLine($"Slow      {slowDeclarations.Count,7:N0}   declarations over {slowMs:N0} ms, " +
                              $"{slowDeclarations.TotalMilliseconds / 1000.0:N1}s of " +
                              $"{sw.Elapsed.TotalSeconds:N1}s total " +
                              $"({100.0 * slowDeclarations.TotalMilliseconds / Math.Max(sw.ElapsedMilliseconds, 1):F1}%)");
        // How much of the arena is the library, and how much is reduction debris that outlived
        // the declaration that made it. The arena is append-only and globally hash-consed, so
        // every intermediate term from every whnf survives to the end of the run; this is the
        // number that decides whether per-declaration rollback is worth building.
        long grown = file.Exprs.Count - loadedNodes;
        Console.WriteLine($"Arena     {file.Exprs.Count,7:N0}   nodes ({loadedNodes:N0} loaded, " +
                          $"{grown:N0} created while checking, {(double)grown / Math.Max(loadedNodes, 1):F1}x)");
        ArenaRetention retained = file.Exprs.RetainedBytes;
        Console.WriteLine($"ArenaMem  {retained.TrackedBytes / (1024.0 * 1024),7:N1}   MB tracked retained " +
                          $"(nodes {retained.NodeBlockBytes / (1024.0 * 1024):N1}, " +
                          $"maxFVar {retained.MaxFVarBlockBytes / (1024.0 * 1024):N1}, " +
                          $"intern {retained.InternSlotBytes / (1024.0 * 1024):N1})");
        Console.WriteLine($"  retained side tables {retained.LevelSideTableBytes / (1024.0 * 1024):N1} MB, " +
                          $"literals {retained.LiteralSideTableBytes / (1024.0 * 1024):N1} MB, " +
                          $"binder estimate {retained.BinderNameDictionaryBytes / (1024.0 * 1024):N1} MB, " +
                          $"spare {retained.SpareBlockBytes / (1024.0 * 1024):N1} MB");
        Console.WriteLine(FormatSubstMemory(Subst.RetainedBytes));
        Console.WriteLine(FormatCacheMemory(tc.RetainedBytes));
        GCMemoryInfo gc = GC.GetGCMemoryInfo();
        Console.WriteLine($"GC        {gc.HeapSizeBytes / (1024.0 * 1024):N1}   MB heap, " +
                          $"{gc.FragmentedBytes / (1024.0 * 1024):N1} MB fragmented");
        Console.WriteLine($"Memory    {System.Environment.WorkingSet / (1024 * 1024),7:N0}   MB working set" +
                          $"  (server GC: {System.Runtime.GCSettings.IsServerGC})");

        // Allocation rate, because a 1.5 GB peak over an arena holding ~130 MB of nodes is not
        // the arena — it is transient garbage, and the hot paths allocate a List per call.
        Console.WriteLine($"Alloc     {GC.GetTotalAllocatedBytes(false) / (1024.0 * 1024 * 1024),7:F1}   GB allocated in total, " +
                          $"gen0/1/2 collections {GC.CollectionCount(0):N0}/{GC.CollectionCount(1):N0}/{GC.CollectionCount(2):N0}");

        // Sibling steps inside AddDeclaration, so these partition rather than nest. Anything the
        // four do not account for is the driver, the reader, or inductives.
        double gb = 1024.0 * 1024 * 1024;
        Console.WriteLine($"  by phase: EnsureSort {tc.AllocEnsureSort / gb:F1} GB, " +
                          $"Infer {tc.AllocInfer / gb:F1} GB, " +
                          $"IsDefEq {tc.AllocIsDefEq / gb:F1} GB, " +
                          $"HeightOf {tc.AllocHeight / gb:F1} GB, " +
                          $"rollback {tc.AllocRollback / gb:F1} GB, " +
                          $"tail {tc.AllocTail / gb:F1} GB");
        Console.WriteLine($"  inductives {allocInductives / gb:F1} GB, " +
                          $"all other declarations {allocDriver / gb:F1} GB (includes the phases above)");
        Console.WriteLine($"  AddDeclaration total {tc.AllocAddDeclaration / gb:F1} GB");
        Console.WriteLine($"  calls: WhnfCore {tc.WhnfCoreCalls:N0}, InferCore {tc.InferCoreCalls:N0}, " +
                          $"IsDefEqCore {tc.IsDefEqCoreCalls:N0}, SpineOf {tc.SpineOfCalls:N0} " +
                          $"(avg {(tc.SpineOfCalls == 0 ? 0 : (double)tc.SpineOfArgs / tc.SpineOfCalls):F1} args)");
        Console.WriteLine($"  calls: Traverse {Subst.TraverseCalls:N0} (pool miss {Subst.TraverseFallbackCalls:N0}), " +
                          $"Instantiate1 {Subst.Instantiate1Calls:N0}, " +
                          $"InternLevelList {file.Exprs.InternLevelListCalls:N0}, " +
                          $"arena blocks {file.Exprs.BlocksAllocated:N0} " +
                          $"(reused {file.Exprs.BlocksReused:N0}, intern resizes {file.Exprs.InternResizes:N0})");
        Console.WriteLine($"  memo: Traverse hits {Subst.TraverseMemoHits:N0}, " +
                          $"instantiate hits {Subst.InstantiateMemoHits:N0}, " +
                          $"Instantiate1 hits {Subst.Instantiate1MemoHits:N0}, " +
                          $"Lift hits {Subst.LiftMemoHits:N0}, " +
                          $"Abstract hits {Subst.AbstractMemoHits:N0}");
        Console.WriteLine($"  WORK: Traverse steps {Subst.TraverseSteps:N0} " +
                          $"({(Subst.TraverseCalls == 0 ? 0 : (double)Subst.TraverseSteps / Subst.TraverseCalls):F1}/call), " +
                          $"intern probe steps {file.Exprs.ProbeSteps:N0} " +
                          $"({(file.Exprs.ProbeCalls == 0 ? 0 : (double)file.Exprs.ProbeSteps / file.Exprs.ProbeCalls):F2}/call)");
        Console.WriteLine($"  WORK: worst ACCEPTED declaration {tc.MaxTraverseStepsAccepted:N0} steps " +
                          $"({file.Names.Format(tc.MaxTraverseStepsAcceptedName)})");
        Console.WriteLine($"  WORK: second worst {tc.SecondTraverseStepsAccepted:N0} steps " +
                          $"({file.Names.Format(tc.SecondTraverseStepsAcceptedName)})");
        Console.WriteLine($"  WORK by kind: Instantiate {Subst.StepsInstantiate:N0}, " +
                          $"Instantiate1 {Subst.StepsInstantiate1:N0}, " +
                          $"Lift {Subst.StepsLift:N0}, Abstract {Subst.StepsAbstract:N0}");
        Console.WriteLine($"  Abstract: {Subst.AbstractCalls:N0} calls, {Subst.AbstractVars:N0} vars, " +
                          $"{(Subst.AbstractCalls == 0 ? 0 : (double)Subst.StepsAbstract / Subst.AbstractCalls):F0} steps/call, " +
                          $"{(Subst.AbstractCalls == 0 ? 0 : (double)Subst.AbstractVars / Subst.AbstractCalls):F1} vars/call");
        Console.WriteLine($"  Abstract: {Subst.AbstractHits:N0} rewrites from " +
                          $"{Subst.AbstractFVarsSeen:N0} free variables seen over " +
                          $"{Subst.StepsAbstract:N0} nodes walked " +
                          $"({(Subst.StepsAbstract == 0 ? 0 : 100.0 * Subst.AbstractHits / Subst.StepsAbstract):F4}% productive)");
        if (Subst.MeasureSharing)
        {
            long ts = Subst.TraverseSteps;
            Console.WriteLine($"  SHARING: {Subst.RevisitedSteps:N0} of {ts:N0} steps revisited a " +
                              $"(node, depth) already seen in the same traversal " +
                              $"({(ts == 0 ? 0 : 100.0 * Subst.RevisitedSteps / ts):F1}%)");
        }

        Console.WriteLine($"  WORK: fuel burned {tc.FuelBurned:N0}");
        Console.WriteLine($"  WORK: level instantiation {tc.LevelInstantiationSteps:N0} steps over " +
                          $"{tc.LevelInstantiationCalls:N0} calls " +
                          $"({(tc.LevelInstantiationCalls == 0 ? 0 : (double)tc.LevelInstantiationSteps / tc.LevelInstantiationCalls):F0}/call)");

        long instSteps = Subst.StepsInstantiate + Subst.StepsInstantiate1;
        long instWork = Subst.InstantiateSubstituted + Subst.InstantiateRenumbered;
        Console.WriteLine($"  Instantiate: {Subst.InstantiateSubstituted:N0} substituted, " +
                          $"{Subst.InstantiateRenumbered:N0} renumbered, {Subst.InstantiateInert:N0} inert, " +
                          $"over {instSteps:N0} nodes " +
                          $"({(instSteps == 0 ? 0 : 100.0 * instWork / instSteps):F2}% productive)");
        long wT = tc.WhnfCacheHits + tc.WhnfCacheMisses, dT = tc.DefEqCacheHits + tc.DefEqCacheMisses;
        Console.WriteLine($"  CACHE: whnf {tc.WhnfCacheHits:N0}/{wT:N0} " +
                          $"({(wT == 0 ? 0 : 100.0 * tc.WhnfCacheHits / wT):F1}% hit), " +
                          $"defeq {tc.DefEqCacheHits:N0}/{dT:N0} " +
                          $"({(dT == 0 ? 0 : 100.0 * tc.DefEqCacheHits / dT):F1}% hit)");
        long iT = tc.InferCacheHits + tc.InferCacheMisses;
        Console.WriteLine($"  CACHE: infer {tc.InferCacheHits:N0}/{iT:N0} " +
                          $"({(iT == 0 ? 0 : 100.0 * tc.InferCacheHits / iT):F1}% hit), " +
                          $"proof-irrelevance checks {tc.ProofIrrelevanceChecks:N0}");
        long oT = tc.InferOnlyCacheHits + tc.InferOnlyCacheMisses;
        Console.WriteLine($"  CACHE: infer-only {tc.InferOnlyCacheHits:N0}/{oT:N0} " +
                          $"({(oT == 0 ? 0 : 100.0 * tc.InferOnlyCacheHits / oT):F1}% hit)");
        long cT = tc.WhnfCoreCacheHits + tc.WhnfCoreCacheMisses;
        Console.WriteLine($"  CACHE: whnf-core {tc.WhnfCoreCacheHits:N0}/{cT:N0} " +
                          $"({(cT == 0 ? 0 : 100.0 * tc.WhnfCoreCacheHits / cT):F1}% hit)");
        Console.WriteLine($"  reader {readerAlloc / gb:F1} GB, " +
                          $"unattributed {(GC.GetTotalAllocatedBytes(false) - readerAlloc - tc.AllocEnsureSort
                              - tc.AllocInfer - tc.AllocIsDefEq - tc.AllocHeight - tc.AllocRollback) / gb:F1} GB");

        if (budgetNames.Count > 0)
            Console.WriteLine($"  {string.Join(", ", budgetNames)}");
        // CPU time alongside wall clock. Wall clock on a machine running other work has been
        // swinging 403-957s across identical runs, which is too noisy to judge a change by; CPU
        // time is far less sensitive to contention and is the number to compare.
        TimeSpan cpu = Process.GetCurrentProcess().TotalProcessorTime;
        Console.WriteLine($"Total     {total,7:N0}   in {sw.Elapsed.TotalSeconds:F1}s wall " +
                          $"({total / Math.Max(sw.Elapsed.TotalSeconds, 1e-9):N0}/s), " +
                          $"{cpu.TotalSeconds:F1}s CPU");
        Console.WriteLine();

        Console.WriteLine($"Inductives checked   {inductivesChecked,6:N0}   " +
                           $"(mutual or nested, still assumed: {unsupportedInductives:N0})");
        Console.WriteLine($"Certified nested iota {certifiedNestedIota,5:N0}   " +
                          "algorithmic virtual-mutual reduction; derivation still trusted");
        foreach ((string why, int n) in _trustedReasons.OrderByDescending(kv => kv.Value))
        {
            Console.WriteLine($"  {n,4:N0}  {why}");
            if (_trustedExamples.TryGetValue(why, out List<string>? tex))
                Console.WriteLine($"        {string.Join(", ", tex)}");
        }
        Console.WriteLine($"Recursors matched    {recursorsMatched,6:N0}   " +
                          $"generated type identical to Lean's own");
        Console.WriteLine($"Recursors differing  {recursorsMismatched,6:N0}   " +
                          $"syntactically; {recursorsDefEq:N0} of them definitionally equal, " +
                          $"{recursorsMismatched - recursorsDefEq:N0} not");
        Console.WriteLine($"Recursor rules       {tc.RulesIdentical + tc.RulesEqualUpToBinderTypes,6:N0}   " +
                          $"as derived; {tc.RulesEqualUpToBinderTypes:N0} of them with binder types " +
                          "written differently");
        Console.WriteLine($"K flag disagreements {kFlagMismatches,5:N0}");
        Console.WriteLine($"Eta flag disagreements {etaFlagMismatches,3:N0}   checked paths only; " +
                          $"{unsupportedInductives:N0} trusted family blocks consumed Lean's isRec");
        Console.WriteLine($"Structures {tc.StructureCount,7:N0}   projection-capable; " +
                          $"{tc.EtaStructureCount:N0} eta-capable, " +
                          $"{tc.StructureCount - tc.EtaStructureCount:N0} recursive eta-disabled");
        if (kMismatchNames.Count > 0)
            Console.WriteLine($"  {string.Join(", ", kMismatchNames)}");
        if (etaMismatchNames.Count > 0)
            Console.WriteLine($"  {string.Join(", ", etaMismatchNames)}");
        if (mismatches.Count > 0)
            Console.WriteLine($"  e.g. {string.Join(", ", mismatches)}");

        // The shape breakdown. This histogram was being collected and never printed, so 106
        // differences read as one undifferentiated number when they are a handful of causes —
        // and which causes they are is the whole conformance-map question.
        if (_recDiffs.Count > 0)
        {
            Console.WriteLine();
            Console.WriteLine("Recursor differences by shape:");
            foreach ((string shape, int n) in _recDiffs.OrderByDescending(kv => kv.Value))
            {
                Console.WriteLine($"  {n,7:N0}  {shape}");
                if (_recDiffExamples.TryGetValue(shape, out List<string>? ex))
                    Console.WriteLine($"           {string.Join(", ", ex)}");
            }
        }
        Console.WriteLine();

        if (_categories.Count > 0)
        {
            // Grouped rather than listed. With no iota reduction the failures cascade --
            // one unchecked declaration makes every dependent report an unknown constant --
            // so a raw list is mostly noise and the shape is what carries information.
            Console.WriteLine("Failures by cause:");
            var ordered = new List<KeyValuePair<string, int>>(_categories);
            ordered.Sort((x, y) => y.Value.CompareTo(x.Value));
            foreach ((string cause, int n) in ordered)
            {
                Console.WriteLine($"  {n,7:N0}  {cause}");
                if (_examplesByCause.TryGetValue(cause, out List<string>? names))
                    Console.WriteLine($"           {string.Join(", ", names)}");
            }
            Console.WriteLine();

            Console.WriteLine($"Examples:");
            foreach ((string name, string reason) in failures)
                Console.WriteLine($"  {name,-38} {reason}");
            Console.WriteLine();
        }

        // Cross-check every admitted declaration with the naive kernel. Its only job is to
        // disagree; a disagreement is a bug in the fast kernel's optimizations, which a
        // library run cannot find on its own because it exercises the fast paths by
        // definition.
        if (Environment.GetEnvironmentVariable("DIESIS_CROSSCHECK") is not null)
        {
            var referee = new Diesis.Ref.RefChecker(env, file.Exprs, tc);
            int agreed = 0, disagreed = 0, refBudget = 0;
            var disagreements = new List<string>();

            var swRef = Stopwatch.StartNew();
            foreach (ConstantInfo info in env.Constants)
            {
                try { referee.Recheck(info); agreed++; }
                catch (BudgetExceededException) { refBudget++; }
                catch (TypeCheckException ex)
                {
                    disagreed++;
                    if (disagreements.Count < reportTop)
                        disagreements.Add($"{file.Names.Format(info.Name)} [{Truncate(ex.Message)}]");
                }
            }
            swRef.Stop();

            Console.WriteLine($"Cross-check agreed   {agreed,6:N0}");
            Console.WriteLine($"Cross-check differed {disagreed,6:N0}");
            Console.WriteLine($"Cross-check budget   {refBudget,6:N0}   stopped by the naive kernel's stack or the step ceiling");
            Console.WriteLine($"  in {swRef.Elapsed.TotalSeconds:F1}s");
            if (disagreements.Count > 0)
                Console.WriteLine($"  e.g. {string.Join(", ", disagreements)}");
            Console.WriteLine();
        }

        // Probe a specific reduction against the real environment. Building the term from
        // library constants and an opaque variable isolates one question — does this compute,
        // and to what — from the three thousand declarations around it.
        if (Environment.GetEnvironmentVariable("DIESIS_PROBE") is { } probe && probe.Length > 0)
            Probe(tc, file, probe);

        // A concrete end-to-end result: one real theorem, with what it rests on.
        if (checkedTheorems.Count > 0)
        {
            NameId sample = checkedTheorems[checkedTheorems.Count / 2];
            NameId[] closure = env.AxiomClosure(file.Exprs, sample);
            Console.WriteLine($"Sample verified theorem: {file.Names.Format(sample)}");
            Console.WriteLine($"  axiom closure: {closure.Length} constants");
            int shown = 0;
            foreach (NameId n in closure)
            {
                if (shown++ >= 8) { Console.WriteLine("    ..."); break; }
                Console.WriteLine($"    {file.Names.Format(n)}");
            }
        }

        int unprocessed = file.Declarations.Count - processed;
        int undecided = budget + unsupportedInductives + (failed - rejected) + unprocessed;
        int exitCode = ExitCodeFor(rejected, undecided);
        Console.WriteLine();
        Console.WriteLine(exitCode switch
        {
            ExitAccepted => "VERDICT   accepted: every declaration was checked",
            ExitRejected => $"VERDICT   rejected: {rejected:N0} declaration(s) are not valid",
            _ => "VERDICT   declined: " + string.Join(", ", new[]
                {
                    budget > 0 ? $"{budget:N0} could not be finished (stack, numeral size, or a ceiling set for the run)" : null,
                    unsupportedInductives > 0
                        ? $"{unsupportedInductives:N0} nested inductive families were not checked" : null,
                    failed - rejected > 0
                        ? $"{failed - rejected:N0} failed after an unchecked declaration" : null,
                    unprocessed > 0 ? $"{unprocessed:N0} were not reached" : null,
                }.Where(static part => part is not null)),
        });
        return exitCode;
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

    /// <summary>
    /// Reports the first structural difference between two terms, as a path.
    /// </summary>
    /// <remarks>
    /// More useful than printing both terms: recursor types are large, and what is wanted is
    /// the position and nature of the first divergence, not a wall of syntax to eyeball.
    /// </remarks>
    private sealed class GeneratedFamilyPlan(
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
    private static void ValidateFamilyRecord(ExportedInductive family)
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
    /// Turns a validated record of a family without nested occurrences into what the kernel
    /// checks, and pairs every member with the recursor the record states for it.
    /// </summary>
    /// <remarks>
    /// The recursors of such a family are exactly one per member, named <c>Member.rec</c>.
    /// The names are the kernel's to choose, not the record's: a record that offers any other
    /// recursor, or one more, or one fewer, is describing eliminators the family does not have.
    /// That is judged after the family itself has been checked, so a family that is invalid is
    /// reported as that and not as a record with the wrong recursors.
    /// </remarks>
    private static GeneratedFamilyPlan BuildFamilyPlan(ExportedInductive family, NameTable names)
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
                type.NumParams, type.NumIndices, ctorDecls);
        }

        return new GeneratedFamilyPlan(declarations, recursorNames, recursors);
    }

    /// <summary>
    /// What, if anything, a stated recursor gets wrong about the one the kernel derived, apart
    /// from its type.
    /// </summary>
    private static string? DescribeRecursorDifference(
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
        if (stated.Rules.Length != derived.CtorNames.Length) return "its rule count differs";
        for (int i = 0; i < stated.Rules.Length; i++)
        {
            if (stated.Rules[i].Ctor != derived.CtorNames[i]) return "its rules name other constructors";
            if (stated.Rules[i].NFields != derived.CtorFieldCounts[i]) return "a rule's field count differs";
        }

        return null;
    }

    /// <summary>
    /// Builds the first fail-closed nested lane: direct zero-index List/Array occurrences with a
    /// structurally decoded virtual-mutual graph.
    /// </summary>
    private static NestedRecursorPlan? TryBuildCertifiedNestedPlan(
        ExportedInductive family,
        ExportFile file)
    {
        MotiveShapeExtraction layout =
            NestedTypeFormerExtractor.ExtractFamily(family, file.Exprs);
        if (!layout.IsValid || layout.NestedTypeFormers.Length == 0) return null;

        var certificates = new Dictionary<int, NestedContainerCertificate>();
        foreach (NestedTypeFormerSpec nested in layout.NestedTypeFormers)
        {
            NameId container = HeadConstant(file.Exprs, nested.MajorType);
            if (container.IsAnonymous) return null;

            ExportedInductive? containerFamily = null;
            foreach (ExportedDeclaration declaration in file.Declarations)
            {
                if (declaration is not ExportedInductive candidate) continue;
                foreach (InductiveType type in candidate.Types)
                    if (type.Name == container) { containerFamily = candidate; break; }
                if (containerFamily is not null) break;
            }
            if (containerFamily is null) return null;

            NestedContainerCertification certification =
                NestedContainerCertificateExtractor.Certify(
                    nested, containerFamily, file.Exprs, file.Names);
            if (!certification.IsCertified) return null;
            certificates[nested.Ordinal] = certification.Certificate!;
        }

        NestedRecursorPlanning planning =
            NestedRecursorPlanner.Build(family, layout, certificates, file.Exprs, file.Names);
        return planning.IsValid ? planning.Plan : null;
    }

    private static NameId HeadConstant(ExprArena arena, ExprId expression)
    {
        while (arena.Kind(expression) == ExprKind.App)
            expression = arena.AppFn(expression);
        return arena.Kind(expression) == ExprKind.Const
            ? arena.ConstName(expression)
            : NameId.Anonymous;
    }

    public static string? FirstDifference(ExprArena a, ExprId x, ExprId y, string path = "")
    {
        if (x == y) return null;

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
        if (x == y) return null;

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

    private static readonly Dictionary<string, int> _recDiffs = [];

    private static readonly Dictionary<string, List<string>> _recDiffExamples = [];

    private static readonly Dictionary<string, int> _trustedReasons = [];

    private static readonly Dictionary<string, List<string>> _trustedExamples = [];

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

    private static readonly Dictionary<string, int> _categories = [];

    /// <summary>Up to a handful of named examples per cause, rather than the first few overall.</summary>
    /// <remarks>
    /// Collecting examples globally is close to useless once one cause dominates: the list
    /// fills with cascade failures and the interesting minority never appears. Keeping
    /// examples per cause is what makes the tail diagnosable.
    /// </remarks>
    private static readonly Dictionary<string, List<string>> _examplesByCause = [];

    private const string CascadeCause = "depends on a declaration that failed earlier (cascade)";

    private static void Categorize(string name, string message)
    {
        string cause = CauseOf(message);
        _categories[cause] = _categories.TryGetValue(cause, out int n) ? n + 1 : 1;

        if (!_examplesByCause.TryGetValue(cause, out List<string>? list))
            _examplesByCause[cause] = list = [];
        if (list.Count < 12) list.Add(name);
    }

    private static string CauseOf(string message)
    {
        return message switch
        {
            _ when message.Contains("projections require", StringComparison.Ordinal)
                => "structure projection (needs inductives, M2)",
            _ when message.Contains("Unknown constant", StringComparison.Ordinal)
                => CascadeCause,
            _ when message.Contains("wrong type", StringComparison.Ordinal)
                => "argument type mismatch (usually a missing iota reduction, M2)",
            _ when message.Contains("non-function type", StringComparison.Ordinal)
                => "applied a non-function (usually a missing iota reduction, M2)",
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
    public static string TopFrame(Exception ex)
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

    /// <summary>
    /// Explains why a term is in weak head normal form, following the chain of blocked
    /// reductions inward.
    /// </summary>
    /// <remarks>
    /// A stuck recursor is blocked by its major premise; a stuck projection by its target.
    /// Each of those is usually stuck for the same reason one level down, so the useful
    /// answer is the innermost blocker, not the outermost.
    /// </remarks>
    private static void WhyStuck(TypeChecker tc, ExportFile file, Printer pp, ExprId e, int depth)
    {
        if (depth > 8) { Console.WriteLine($"{Pad(depth)}(deeper)"); return; }

        ExprArena a = file.Exprs;
        (ExprId head, List<ExprId> args) = Spine(a, e);
        string pad = Pad(depth);

        if (a.Kind(head) == ExprKind.Proj)
        {
            ExprId target = tc.Whnf(a.ProjExpr(head));
            Console.WriteLine($"{pad}projection .{a.ProjIndex(head)} of {file.Names.Format(a.ProjStruct(head))} " +
                              $"is blocked by its target");
            WhyStuck(tc, file, pp, target, depth + 1);
            return;
        }

        if (a.Kind(head) != ExprKind.Const)
        {
            Console.WriteLine($"{pad}head is {a.Kind(head)}, which cannot reduce further");
            return;
        }

        NameId name = a.ConstName(head);

        if (tc.FindRecursor(name) is { } rec)
        {
            if (args.Count < rec.Arity)
            {
                Console.WriteLine($"{pad}{file.Names.Format(name)} is under-applied " +
                                  $"({args.Count} of {rec.Arity}); no major premise");
                return;
            }

            Console.WriteLine($"{pad}{file.Names.Format(name)} is blocked by its major premise");
            WhyStuck(tc, file, pp, tc.Whnf(args[rec.MajorPosition]), depth + 1);
            return;
        }

        if (tc.FindConstructor(name) is { } ctor)
        {
            Console.WriteLine($"{pad}{file.Names.Format(name)} is a constructor of " +
                              $"{file.Names.Format(ctor.InductiveName)} with {args.Count} arguments " +
                              $"(expects {ctor.NumParams} + {ctor.NumFields}) — this should have reduced");
            return;
        }

        ConstantInfo? info = tc.Environment.Find(name);
        string what = info is null ? "not in the environment"
            : info.Value is null ? $"{info.Kind} with no value, so delta cannot unfold it"
            : $"{info.Kind}, reducibility {info.Reducibility}";

        Console.WriteLine($"{pad}{file.Names.Format(name)}: {what}");
    }

    private static string Pad(int depth) => new(' ', 4 + depth * 2);

    /// <summary>
    /// Reduces <c>f a (Nat.succ b)</c> for a named binary Nat function and two opaque
    /// variables, and reports what it becomes.
    /// </summary>
    /// <remarks>
    /// The failing comparisons all have the same shape: a recursive Nat function applied to
    /// a successor, which should step once and expose the recursive call. Asking that
    /// directly says whether the machinery computes at all, which is a different question
    /// from whether two large types happen to match.
    /// </remarks>
    private static void Probe(TypeChecker tc, ExportFile file, string fnName)
    {
        var pp = new Printer(file.Exprs, file.Names);
        ExprArena a = file.Exprs;

        NameId fn = file.Names.FromParts(fnName.Split('.'));
        if (!tc.Environment.Contains(fn))
        {
            Console.WriteLine($"PROBE {fnName}: not in the environment");
            return;
        }

        NameId nat = file.Names.FromParts("Nat");
        NameId succ = file.Names.FromParts("Nat", "succ");
        ExprId natC = a.Const(nat, ReadOnlySpan<LevelId>.Empty);

        // Two opaque inhabitants, so nothing can be decided by computing on numerals.
        NameId x = file.Names.FromParts("probeX");
        NameId y = file.Names.FromParts("probeY");
        if (!tc.Environment.Contains(x)) tc.AddDeclaration(ConstantKind.Axiom, x, [], natC, null);
        if (!tc.Environment.Contains(y)) tc.AddDeclaration(ConstantKind.Axiom, y, [], natC, null);

        ExprId xc = a.Const(x, ReadOnlySpan<LevelId>.Empty);
        ExprId yc = a.Const(y, ReadOnlySpan<LevelId>.Empty);
        ExprId succY = a.App(a.Const(succ, ReadOnlySpan<LevelId>.Empty), yc);

        ExprId term = a.App(a.App(a.Const(fn, ReadOnlySpan<LevelId>.Empty), xc), succY);

        Console.WriteLine($"PROBE {fnName} probeX (Nat.succ probeY)");
        tc.ResetFuel();

        try
        {
            List<(TypeChecker.ReductionRule Rule, ExprId Term)> steps = tc.ExplainWhnf(term, 100000);
            Console.WriteLine($"  {steps.Count} reduction steps");
            if (steps.Count > 0)
            {
                ExprId end = steps[^1].Term;
                Console.WriteLine($"  ends at: {Shorten(pp.Print(end))}");

                // Why it is stuck matters more than what it looks like. For a recursor the
                // answer is nearly always the arity or the shape of the major premise.
                WhyStuck(tc, file, pp, end, 0);

            }

            // The invariant that must hold no matter what: a term is definitionally equal to
            // its own reduct. If this fails, the defect is in the comparison rather than in
            // any rule, and every downstream failure is a symptom.
            if (steps.Count > 0)
            {
                tc.ResetFuel();
                bool selfEq;
                try { selfEq = tc.IsDefEq(term, steps[^1].Term); }
                catch (ResourceLimitException) { throw; }
                catch (Exception ex) { selfEq = false; Console.WriteLine($"  self-defeq threw {ex.GetType().Name}"); }
                Console.WriteLine($"  term is defeq to its own reduct: {selfEq}");
            }

            // Compare against the shape the library expects: `g (f x y)` for a unary g.
            // For subtraction that is exactly `Nat.pred (Nat.sub x y)` against
            // `Nat.sub x (Nat.succ y)`, which is the comparison Nat.sub_le fails on.
            if (Environment.GetEnvironmentVariable("DIESIS_PROBE_RHS") is { } rhsName && rhsName.Length > 0)
            {
                NameId g = file.Names.FromParts(rhsName.Split('.'));
                if (!tc.Environment.Contains(g))
                {
                    Console.WriteLine($"  rhs {rhsName}: not in the environment");
                }
                else
                {
                    ExprId rhs = a.App(a.Const(g, ReadOnlySpan<LevelId>.Empty),
                        a.App(a.App(a.Const(fn, ReadOnlySpan<LevelId>.Empty), xc), yc));

                    tc.ResetFuel();
                    bool eq;
                    try { eq = tc.IsDefEq(term, rhs); }
                    catch (ResourceLimitException) { throw; }
                    catch (Exception ex) { eq = false; Console.WriteLine($"  rhs comparison threw {ex.GetType().Name}"); }

                    Console.WriteLine($"  {fnName} x (succ y)  ==  {rhsName} ({fnName} x y)  :  {eq}");

                    if (!eq)
                    {
                        List<(TypeChecker.ReductionRule Rule, ExprId Term)> rsteps = tc.ExplainWhnf(rhs, 100000);
                        Console.WriteLine($"  rhs reduces in {rsteps.Count} steps");
                        if (rsteps.Count > 0)
                        {
                            Console.WriteLine($"  rhs ends at: {Shorten(pp.Print(rsteps[^1].Term))}");
                            Console.WriteLine($"  reducts identical: {rsteps[^1].Term == steps[^1].Term}");
                            Console.WriteLine("  drilling the two reducts:");
                            Drill(tc, pp, a, steps[^1].Term, rsteps[^1].Term, depth: 0);

                            // The crux: the folded recursive call against its own expansion.
                            ExprId plain = a.App(a.App(a.Const(fn, ReadOnlySpan<LevelId>.Empty), xc), yc);
                            tc.ResetFuel();
                            ExprId plainWhnf = tc.Whnf(plain);
                            Console.WriteLine($"  {fnName} x y  whnf changes it: {plainWhnf != plain}");
                            tc.ResetFuel();
                            Console.WriteLine($"  {fnName} x y  ==  its own whnf : {tc.IsDefEq(plain, plainWhnf)}");

                            (ExprId lh, List<ExprId> la) = Spine(a, steps[^1].Term);
                            (ExprId rh, List<ExprId> ra) = Spine(a, rsteps[^1].Term);
                            if (lh == rh && la.Count == ra.Count && la.Count == 4)
                            {
                                tc.ResetFuel();
                                Console.WriteLine($"  majors defeq   : {tc.IsDefEq(la[3], ra[3])}");
                                tc.ResetFuel();
                                ExprId rhsMajor = tc.Whnf(ra[3]);
                                Console.WriteLine($"  whnf(rhs major) == lhs major : {rhsMajor == la[3]}");
                                Console.WriteLine($"  first difference between the two majors:");
                                Console.WriteLine($"    {FirstDifference(a, la[3], rhsMajor) ?? "(none)"}");
                                Console.WriteLine($"    lhs major: {Shorten(pp.Print(la[3]))}");
                                Console.WriteLine($"    rhs major: {Shorten(pp.Print(rhsMajor))}");
                            }
                        }
                    }
                }
            }

            var counts = new Dictionary<TypeChecker.ReductionRule, int>();
            foreach ((TypeChecker.ReductionRule rule, ExprId _) in steps)
                counts[rule] = counts.TryGetValue(rule, out int n) ? n + 1 : 1;

            foreach (KeyValuePair<TypeChecker.ReductionRule, int> kv in counts)
                Console.WriteLine($"    {kv.Value,6:N0}  {kv.Key}");
        }
        catch (ResourceLimitException)
        {
            throw;
        }
        catch (Exception ex)
        {
            Console.WriteLine($"  threw {ex.GetType().Name}: {Truncate(ex.Message)}");
        }

        Console.WriteLine();
    }

    private static string Truncate(string s)
        => s.Length <= 76 ? s : s[..76] + "...";
}
