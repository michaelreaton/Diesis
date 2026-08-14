using System;
using System.Collections.Generic;
using System.Diagnostics;
using System.Globalization;
using System.IO;
using System.Linq;
using LeanSharp;
using LeanSharp.Load;

namespace LeanSharp.Cli;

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

    /// <summary>Returns success only when every checked declaration received a verdict.</summary>
    public static int ExitCodeFor(int failed, int budget)
        => failed == 0 && budget == 0 ? 0 : 1;

    /// <summary>Stops a run immediately after one exact declaration name has been processed.</summary>
    public sealed class DeclarationStopper(
        string target,
        TextWriter output,
        string? targetWorkText = null,
        string? targetFuelText = null)
    {
        private readonly long? _targetWork = ParseTargetWork(targetWorkText);
        private readonly int? _targetFuel = ParseTargetFuel(targetFuelText);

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
            Func<int> getFuelLimit,
            Action<int> setFuelLimit)
        {
            if (_targetFuel is not int targetFuel
                || !Matches(declaration))
            {
                return NoopScope.Instance;
            }

            int previous = getFuelLimit();
            setFuelLimit(targetFuel);
            return new RestoreScope<int>(previous, setFuelLimit);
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

        private static int? ParseTargetFuel(string? text)
            => int.TryParse(text, NumberStyles.None, CultureInfo.InvariantCulture, out int value)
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
    /// Inference still recurses over term structure, and .NET's default one-megabyte stack is
    /// not enough for real Lean terms — a StackOverflowException is uncatchable and takes the
    /// process down with it. The kernel's own substitution is already iterative; making
    /// inference iterative too is its own change, and until then this is the documented
    /// mitigation rather than an accident waiting to happen.
    /// </remarks>
    public static int Run(string path, int reportTop, IResourceBudget? resourceBudget = null)
    {
        int exit = 1;
        ResourceLimitException? resourceFailure = null;
        var worker = new System.Threading.Thread(
            () =>
            {
                try
                {
                    exit = RunCore(path, reportTop, resourceBudget);
                }
                catch (ResourceLimitException ex)
                {
                    resourceFailure = ex;
                }
            },
            maxStackSize: 512 * 1024 * 1024);

        worker.Start();
        worker.Join();
        if (resourceFailure is not null)
            throw resourceFailure;

        return exit;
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
               $"infer {retained.InferBytes / MiB:N1}, " +
               $"defeq {retained.DefEqBytes / MiB:N1}, " +
               $"const-level {retained.ConstLevelBytes / MiB:N1}, " +
               $"local-context {retained.LocalContextBytes / MiB:N1}, " +
               $"entries {retained.TotalEntries:N0}, " +
               $"high-water {retained.MaxEntries:N0}, " +
               $"evictions {retained.Evictions:N0})";
    }

    private static int RunCore(string path, int reportTop, IResourceBudget? resourceBudget)
    {
        string traced = Environment.GetEnvironmentVariable("LEANSHARP_TRACE") ?? "";

        Console.WriteLine($"Reading {path} ...");
        var swRead = Stopwatch.StartNew();
        long readerAlloc0 = GC.GetTotalAllocatedBytes(false);
        ExportFile file = ExportReader.ReadFile(
            path,
            new ExportReaderOptions { ResourceBudget = resourceBudget });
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
            BoolTrue = file.Names.FromParts("Bool", "true"),
            BoolFalse = file.Names.FromParts("Bool", "false"),
        });

        tc.SetStringOps(new StringOps
        {
            StringOfList = file.Names.FromParts("String", "ofList"),
            CharType = file.Names.FromParts("Char"),
            CharOfNat = file.Names.FromParts("Char", "ofNat"),
            ListNil = file.Names.FromParts("List", "nil"),
            ListCons = file.Names.FromParts("List", "cons"),
        });

        if (Environment.GetEnvironmentVariable("LEANSHARP_FUEL") is { } fuelText
            && int.TryParse(fuelText, out int fuelValue))
        {
            tc.FuelPerDeclaration = fuelValue;
            Console.WriteLine($"  fuel per declaration set to {fuelValue:N0}");
        }

        // A deterministic memo ceiling keeps one pathological declaration from committing an
        // unobserved dictionary resize. It is deliberately independent of host pressure so a
        // cache miss cannot change a logical verdict merely because the machine is different.
        if (Environment.GetEnvironmentVariable("LEANSHARP_CACHE") is { } cacheText
            && int.TryParse(cacheText, out int cacheValue) && cacheValue > 0)
        {
            tc.CacheEntryLimit = cacheValue;
            Console.WriteLine($"  term memo cache entry limit set to {cacheValue:N0}");
        }

        // The traversal cap is a separate budget from fuel, and the two are easy to confuse: a
        // declaration stopped by either is reported as "exceeded their fuel". Exposing it makes
        // the difference testable without a rebuild, which is how the last one got attributed.
        if (Environment.GetEnvironmentVariable("LEANSHARP_WORK") is { } workText
            && long.TryParse(workText, out long workValue))
        {
            tc.MaxTraverseStepsPerDeclaration = workValue;
            Console.WriteLine($"  traversal steps per declaration set to {workValue:N0}");
        }

        // The two numeral guards, tunable for the same reason the traversal cap is: their right
        // values are a property of the corpus, and finding them by rebuilding is how a ten-minute
        // question becomes an hour.
        if (Environment.GetEnvironmentVariable("LEANSHARP_EXPAND") is { } expText
            && long.TryParse(expText, out long expValue) && expValue > 0)
        {
            tc.MaxNatExpansions = expValue;
            Console.WriteLine($"  numeral expansions per declaration set to {expValue:N0}");
        }

        if (Environment.GetEnvironmentVariable("LEANSHARP_CHAIN") is { } chText
            && long.TryParse(chText, out long chValue) && chValue > 0)
        {
            tc.MaxNatChain = chValue;
            Console.WriteLine($"  successor run limit set to {chValue:N0}");
        }

        if (Environment.GetEnvironmentVariable("LEANSHARP_FALLBACK") is { } fbText
            && int.TryParse(fbText, out int fbValue))
        {
            tc.MaxFallbackDepth = fbValue;
            Console.WriteLine($"  normalize-both-sides fallback depth set to {fbValue}");
        }

        // Tracing drills into the two terms a failure reported, and rollback discards exactly
        // those. Retain scratch only for the named declaration: disabling rollback for the
        // whole prefix turns a targeted diagnostic into tens of gigabytes of unrelated debris.
        if (traced.Length > 0)
        {
            Console.WriteLine($"  keeping reduction debris only for trace target {traced}");
        }
        else if (Environment.GetEnvironmentVariable("LEANSHARP_ROLLBACK") == "0")
        {
            tc.RollbackScratchPerDeclaration = false;
            Console.WriteLine("  keeping reduction debris (LEANSHARP_ROLLBACK=0)");
        }

        if (Environment.GetEnvironmentVariable("LEANSHARP_NOPOOL") is not null)
        {
            Subst.PoolStacks = false;
            Console.WriteLine("  substitution stacks not pooled");
        }

        if (Environment.GetEnvironmentVariable("LEANSHARP_CLCACHE") is not null)
        {
            tc.UseConstLevelCache = true;
            Console.WriteLine("  level-substitution cache enabled (off by default)");
        }

        var sharingProbe = new DeclarationSharingProbe(
            Environment.GetEnvironmentVariable("LEANSHARP_SHARING") ?? "",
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
        var budgetNames = new List<string>();
        long worstChain = 0;
        string worstChainDecl = "";
        int inductivesChecked = 0, unsupportedInductives = 0, certifiedNestedIota = 0;
        int recursorsMatched = 0, recursorsMismatched = 0;
        int recursorsDefEq = 0;
        int kFlagMismatches = 0;
        var kMismatchNames = new List<string>();
        int etaFlagMismatches = 0;
        var etaMismatchNames = new List<string>();
        var quotNames = new NameId[4];
        var mismatches = new List<string>();
        var failures = new List<(string Name, string Reason)>();
        var checkedTheorems = new List<NameId>();
        var firstProblems = new FirstProblemReporter(Console.Out);
        var stopper = new DeclarationStopper(
            Environment.GetEnvironmentVariable("LEANSHARP_STOP") ?? "",
            Console.Out,
            Environment.GetEnvironmentVariable("LEANSHARP_TARGET_WORK"),
            Environment.GetEnvironmentVariable("LEANSHARP_TARGET_FUEL"));

        var sw = Stopwatch.StartNew();

        // A declaration limit, so that an experiment about the hot path costs a minute instead of
        // ten. Everything that has worked on this project came from making diagnosis cheap.
        int limit = int.MaxValue;
        if (Environment.GetEnvironmentVariable("LEANSHARP_LIMIT") is { } limitText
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
        if (Environment.GetEnvironmentVariable("LEANSHARP_SLOW") is { } slowText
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
                            });
                        checkedOk++;
                        break;

                    case ExportedOpaque op:
                        tc.AddDeclaration(ConstantKind.Opaque, op.Name, op.LevelParams, op.Type, op.Value,
                            ReducibilityKind.Opaque);
                        checkedOk++;
                        break;

                    case ExportedQuot q:
                        tc.AddDeclaration(ConstantKind.Quot, q.Name, q.LevelParams, q.Type, null);
                        // Quot is primitive: its computation rule is built in rather than
                        // derived from constructors, so the kernel needs to be told which
                        // constants carry it. Kinds are type / ctor / lift / ind.
                        quotNames[(int)q.Kind] = q.Name;
                        if (!quotNames[1].IsAnonymous && !quotNames[2].IsAnonymous && !quotNames[3].IsAnonymous)
                            tc.SetQuotNames(quotNames[1], quotNames[2], quotNames[3]);
                        assumed++;
                        break;

                    case ExportedInductive ind:
                    {
                        bool nested = ind.Types.Any(t => t.NumNested > 0);
                        NestedRecursorPlan? certifiedNested =
                            nested ? TryBuildCertifiedNestedPlan(ind, file) : null;
                        bool singleton = ind.Types.Length == 1
                                      && ind.Recs.Length == 1
                                      && !nested;
                        GeneratedFamilyPlan? mutual = !nested && ind.Types.Length > 1
                            ? TryBuildMutualPlan(ind, file.Names)
                            : null;
                        bool supported = singleton || mutual is not null;

                        if (!supported)
                        {
                            // Why this family is not generated. Three independent reasons were
                            // being reported as one count, and they are not the same work:
                            // a purely mutual block needs the recursor generator taught about
                            // several motives, while a nested one needs the nesting compiled to
                            // auxiliary types first. Knowing the split is what decides which to
                            // build.
                            string why = certifiedNested is not null
                                ? "nested with certified iota"
                                : nested
                                ? (ind.Types.Length > 1 ? "nested and mutual" : "nested")
                                : ind.Types.Length > 1 ? "mutual recursor mapping"
                                : "one type, several recursors";
                            _trustedReasons[why] = _trustedReasons.TryGetValue(why, out int tn) ? tn + 1 : 1;
                            if (!_trustedExamples.TryGetValue(why, out List<string>? tex))
                                _trustedExamples[why] = tex = [];
                            if (tex.Count < 4)
                                tex.Add($"{file.Names.Format(ind.Types[0].Name)} ({ind.Types.Length} types)");

                            // Nested and mutual families: everything checkable is checked and
                            // the recursors are taken from the export, marked trusted so they
                            // show up in axiom closures.
                            var tspecs = new TrustedTypeSpec[ind.Types.Length];
                            for (int i = 0; i < ind.Types.Length; i++)
                                tspecs[i] = new TrustedTypeSpec(ind.Types[i].Name, ind.Types[i].LevelParams,
                                    ind.Types[i].Type, ind.Types[i].NumParams, ind.Types[i].NumIndices,
                                    ind.Types[i].IsRec);

                            var cspecs = new TrustedCtorSpec[ind.Ctors.Length];
                            for (int i = 0; i < ind.Ctors.Length; i++)
                                cspecs[i] = new TrustedCtorSpec(ind.Ctors[i].Name, ind.Ctors[i].LevelParams,
                                    ind.Ctors[i].Type, ind.Ctors[i].Induct, ind.Ctors[i].Cidx,
                                    ind.Ctors[i].NumParams, ind.Ctors[i].NumFields);

                            var rspecs = new TrustedRecSpec[ind.Recs.Length];
                            CertifiedRecursorCaseSpec[]? certifiedCases = null;
                            if (certifiedNested is not null)
                            {
                                certifiedCases = new CertifiedRecursorCaseSpec[
                                    certifiedNested.GlobalCases.Length];
                                foreach (NestedCasePlan c in certifiedNested.GlobalCases)
                                {
                                    var fields = new int[c.RecursiveEdges.Length];
                                    var targets = new NameId[c.RecursiveEdges.Length];
                                    for (int edge = 0; edge < c.RecursiveEdges.Length; edge++)
                                    {
                                        fields[edge] = c.RecursiveEdges[edge].FieldIndex;
                                        targets[edge] = certifiedNested.Members[
                                            c.RecursiveEdges[edge].TargetMotiveOrdinal].Recursor;
                                    }
                                    certifiedCases[c.MinorOrdinal] = new CertifiedRecursorCaseSpec(
                                        c.Constructor, (uint)c.MinorOrdinal, fields, targets);
                                }
                            }

                            for (int i = 0; i < ind.Recs.Length; i++)
                            {
                                RecursorInfo rc = ind.Recs[i];
                                var rules = new (NameId, uint, ExprId)[rc.Rules.Length];
                                for (int j = 0; j < rc.Rules.Length; j++)
                                    rules[j] = (rc.Rules[j].Ctor, rc.Rules[j].NFields, rc.Rules[j].Rhs);

                                var rspec = new TrustedRecSpec(rc.Name, rc.LevelParams, rc.Type,
                                    ind.Types[0].Name, rc.NumParams, rc.NumIndices, rc.NumMotives,
                                    rc.NumMinors, rules, rc.K);
                                if (certifiedNested is not null)
                                {
                                    NestedVirtualMemberPlan? target = null;
                                    foreach (NestedVirtualMemberPlan member in certifiedNested.Members)
                                        if (member.Recursor == rc.Name) { target = member; break; }
                                    if (target is null)
                                        throw new InvalidOperationException(
                                            "certified nested plan omitted an exported recursor");
                                    rspec = new TrustedRecSpec(rc.Name, rc.LevelParams, rc.Type,
                                        ind.Types[0].Name, rc.NumParams, rc.NumIndices, rc.NumMotives,
                                        rc.NumMinors, rules, rc.K)
                                    {
                                        CertifiedCases = certifiedCases,
                                        MajorTypeParameterCount = target.MajorTypeParameterCount,
                                    };
                                }
                                rspecs[i] = rspec;
                            }

                            tc.AddTrustedFamily(tspecs, cspecs, rspecs);
                            if (certifiedNested is not null) certifiedNestedIota++;
                            assumed += tspecs.Length + cspecs.Length + rspecs.Length;
                            unsupportedInductives++;
                            break;
                        }

                        InductiveDecl[] declarations;
                        RecursorInfo[] exportedRecursors;
                        if (mutual is not null)
                        {
                            declarations = mutual.Declarations;
                            exportedRecursors = mutual.Recursors;
                        }
                        else
                        {
                            InductiveType type = ind.Types[0];
                            var ctorDecls = new ConstructorDecl[ind.Ctors.Length];
                            for (int i = 0; i < ind.Ctors.Length; i++)
                                ctorDecls[i] = new ConstructorDecl(ind.Ctors[i].Name, ind.Ctors[i].Type);
                            declarations =
                            [
                                new InductiveDecl(type.Name, type.LevelParams, type.Type,
                                    type.NumParams, type.NumIndices, ctorDecls),
                            ];
                            exportedRecursors = [ind.Recs[0]];
                        }

                        // If Lean's recursor carries one more universe parameter than the
                        // inductive, that extra one is the motive's, and matching its name is
                        // what makes the generated type comparable to the exported one.
                        tc.MotiveUniverse =
                            exportedRecursors[0].LevelParams.Length > declarations[0].LevelParams.Length
                            ? exportedRecursors[0].LevelParams[0]
                            : file.Names.FromParts("u");

                        var recursorNames = new NameId[exportedRecursors.Length];
                        for (int i = 0; i < recursorNames.Length; i++)
                            recursorNames[i] = exportedRecursors[i].Name;
                        tc.AddInductiveFamily(declarations, recursorNames);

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

                        // The export states each recursor's K flag, so our derivation of it
                        // is checkable rather than merely plausible. Getting it wrong in the
                        // permissive direction is unsound; getting it wrong the other way
                        // silently stops most real proofs from computing.
                        foreach (RecursorInfo exported in exportedRecursors)
                        {
                            RecursorMeta? mine = tc.FindRecursor(exported.Name);
                            if (mine is not null && mine.IsK != exported.K)
                            {
                                kFlagMismatches++;
                                if (kMismatchNames.Count < reportTop)
                                    kMismatchNames.Add($"{file.Names.Format(exported.Name)} (lean={exported.K}, ours={mine.IsK})");
                            }

                            // Hash-consing makes structural identity an integer compare, and
                            // binder names are excluded from node identity, so this *is* the
                            // alpha-equality test.
                            if (env.Get(exported.Name).Type == exported.Type) recursorsMatched++;
                            else
                            {
                                recursorsMismatched++;

                                // Syntactic identity is what the line above tests, and it is the
                                // strong question. The useful follow-up is whether the two types are
                                // nonetheless DEFINITIONALLY equal, because that is the difference
                                // between "this kernel generates a different recursor" and "this
                                // kernel generates the same recursor written differently". Only the
                                // first is a disagreement; the second is presentation, and the export
                                // does not preserve enough to reproduce Lean's spelling (F-001).
                                try
                                {
                                    if (tc.IsDefEq(env.Get(exported.Name).Type, exported.Type))
                                        recursorsDefEq++;
                                }
                                catch (TypeCheckException) { }
                                catch (BudgetExceededException) { }

                                string? where = FirstDifference(file.Exprs, env.Get(exported.Name).Type, exported.Type);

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
                        }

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
                        var referee = new LeanSharp.Ref.RefChecker(env, file.Exprs, tc);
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
            catch (InvalidOperationException ex)
            {
                failed++;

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

            tc.RollbackScratchPerDeclaration = previousRollback;

            long declDelta = GC.GetAllocatedBytesForCurrentThread() - declA0;
            if (isInductive) allocInductives += declDelta; else allocDriver += declDelta;

            // Attribute the worst unary chain to the declaration that provoked it. The kernel
            // can name the constant producing successors but not the proof that asked, and it
            // is the latter that says whether the pathology is confined to the four already
            // reported or is lurking under declarations that merely happened to stay cheap.
            if (tc.LongestNatChain > worstChain)
            {
                worstChain = tc.LongestNatChain;
                worstChainDecl = declarationName;
            }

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
        Console.WriteLine($"Assumed   {assumed,7:N0}   axioms, quotients, and inductive machinery (M2)");
        Console.WriteLine($"Failed    {failed,7:N0}");
        Console.WriteLine($"Budget    {budget,7:N0}   exceeded their fuel");
        Console.WriteLine($"Depth     {tc.MaxDefEqDepthSeen,7:N0}   deepest IsDefEq nesting " +
                          $"(limit {tc.MaxDefEqDepth:N0})");
        // Reported next to it because the two are unrelated and only one of them has ever been
        // the thing that ran out. Whnf nests through iota, projection and literal folding, none
        // of which the fuel budget can see, and on the full `Lean` environment that reached
        // 179,316 frames and killed the process outright.
        Console.WriteLine($"Whnf      {tc.MaxWhnfDepthSeen,7:N0}   deepest Whnf nesting " +
                          $"(limit {tc.MaxWhnfDepth:N0})");
        // The number a cap on unary expansion has to clear. Expanding a numeral used as a
        // recursor's major premise is linear in its VALUE, and the fuel budget cannot see the
        // difference between walking 3 and walking two billion — both are one step at a time.
        Console.WriteLine($"Expand    {tc.NatExpansionsAccepted,7:N0}   numeral expansions any " +
                          $"ACCEPTED declaration needed" +
                          (tc.NatExpansionsAcceptedName.IsAnonymous
                              ? ""
                              : $" ({file.Names.Format(tc.NatExpansionsAcceptedName)})"));
        // How much of the run was the tail. On `Lean` one declaration is 37% of all traversal
        // work, so an average over the corpus is mostly a statement about that declaration —
        // this line is what makes that visible without reading a profile.
        if (slowDeclarations.Count > 0)
            Console.WriteLine($"Slow      {slowDeclarations.Count,7:N0}   declarations over {slowMs:N0} ms, " +
                              $"{slowDeclarations.TotalMilliseconds / 1000.0:N1}s of " +
                              $"{sw.Elapsed.TotalSeconds:N1}s total " +
                              $"({100.0 * slowDeclarations.TotalMilliseconds / Math.Max(sw.ElapsedMilliseconds, 1):F1}%)");
        Console.WriteLine($"Chain     {tc.LongestNatChainAccepted,7:N0}   longest successor run any " +
                          $"ACCEPTED declaration walked" +
                          (tc.LongestNatChainAcceptedName.IsAnonymous
                              ? ""
                              : $" ({file.Names.Format(tc.LongestNatChainAcceptedName)})"));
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
        Console.WriteLine($"  reader {readerAlloc / gb:F1} GB, " +
                          $"unattributed {(GC.GetTotalAllocatedBytes(false) - readerAlloc - tc.AllocEnsureSort
                              - tc.AllocInfer - tc.AllocIsDefEq - tc.AllocHeight - tc.AllocRollback) / gb:F1} GB");

        Console.WriteLine($"Unary     {tc.LongestNatChain,7:N0}   longest Nat.succ chain folded" +
                          (tc.LongestNatChainUnder.IsAnonymous
                              ? ""
                              : $", producer {file.Names.Format(tc.LongestNatChainUnder)}") +
                          (tc.LongestNatChain > 0 && tc.LongestNatChainUnder.IsAnonymous
                              ? $", producer is a {tc.LongestNatChainKind}"
                              : ""));
        if (worstChainDecl.Length > 0)
            Console.WriteLine($"  while checking {worstChainDecl}");
        if (tc.LongestNatChainTerm.TryResolve(file.Exprs, out ExprId chainTerm))
        {
            var chainPp = new Printer(file.Exprs, file.Names);
            Console.WriteLine($"  producer: {chainPp.Print(chainTerm)}");
        }
        else if (tc.LongestNatChain > 0)
        {
            Console.WriteLine("  producer: discarded with its declaration's scratch");
        }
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
        if (Environment.GetEnvironmentVariable("LEANSHARP_CROSSCHECK") is not null)
        {
            var referee = new LeanSharp.Ref.RefChecker(env, file.Exprs, tc);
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
            Console.WriteLine($"Cross-check budget   {refBudget,6:N0}   exceeded the naive kernel's fuel");
            Console.WriteLine($"  in {swRef.Elapsed.TotalSeconds:F1}s");
            if (disagreements.Count > 0)
                Console.WriteLine($"  e.g. {string.Join(", ", disagreements)}");
            Console.WriteLine();
        }

        // Probe a specific reduction against the real environment. Building the term from
        // library constants and an opaque variable isolates one question — does this compute,
        // and to what — from the three thousand declarations around it.
        if (Environment.GetEnvironmentVariable("LEANSHARP_PROBE") is { } probe && probe.Length > 0)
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

        return ExitCodeFor(failed, budget);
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
        RecursorInfo[] recursors)
    {
        public InductiveDecl[] Declarations { get; } = declarations;
        public RecursorInfo[] Recursors { get; } = recursors;
    }

    /// <summary>
    /// Resolves a pure mutual export into member order without trusting recursor array order.
    /// </summary>
    /// <remarks>
    /// Lean exports mutual recursors in a permutation of the member list. A non-empty
    /// recursor identifies its target through the owner shared by all of its rules; an empty
    /// member has no rules, so its conventional <c>Member.rec</c> prefix is the remaining
    /// identity witness. Any ambiguity keeps the family on the explicit trusted path.
    /// </remarks>
    private static GeneratedFamilyPlan? TryBuildMutualPlan(
        ExportedInductive family,
        NameTable names)
    {
        if (family.Types.Length < 2 || family.Recs.Length != family.Types.Length)
            return null;

        var memberIndex = new Dictionary<int, int>();
        for (int i = 0; i < family.Types.Length; i++)
            if (!memberIndex.TryAdd(family.Types[i].Name.Value, i))
                return null;

        var ctorOwner = new Dictionary<int, NameId>();
        var ctorGroups = new List<ConstructorInfo>[family.Types.Length];
        for (int i = 0; i < ctorGroups.Length; i++) ctorGroups[i] = [];

        foreach (ConstructorInfo ctor in family.Ctors)
        {
            if (!memberIndex.TryGetValue(ctor.Induct.Value, out int owner)
                || !ctorOwner.TryAdd(ctor.Name.Value, ctor.Induct))
                return null;
            ctorGroups[owner].Add(ctor);
        }

        var recursors = new RecursorInfo?[family.Types.Length];
        foreach (RecursorInfo recursor in family.Recs)
        {
            if (recursor.All.Length != family.Types.Length) return null;
            for (int i = 0; i < family.Types.Length; i++)
                if (recursor.All[i] != family.Types[i].Name)
                    return null;

            NameId owner = NameId.Anonymous;
            foreach (RecursorRule rule in recursor.Rules)
            {
                if (!ctorOwner.TryGetValue(rule.Ctor.Value, out NameId ruleOwner))
                    return null;
                if (owner.IsAnonymous) owner = ruleOwner;
                else if (owner != ruleOwner) return null;
            }

            if (owner.IsAnonymous) owner = names.PrefixOf(recursor.Name);
            if (!memberIndex.TryGetValue(owner.Value, out int target)
                || recursors[target] is not null)
                return null;
            recursors[target] = recursor;
        }

        var declarations = new InductiveDecl[family.Types.Length];
        var orderedRecursors = new RecursorInfo[family.Types.Length];
        for (int i = 0; i < family.Types.Length; i++)
        {
            if (recursors[i] is not RecursorInfo recursor) return null;
            orderedRecursors[i] = recursor;

            List<ConstructorInfo> group = ctorGroups[i];
            group.Sort(static (left, right) => left.Cidx.CompareTo(right.Cidx));
            var constructors = new ConstructorDecl[group.Count];
            for (int cidx = 0; cidx < group.Count; cidx++)
            {
                if (group[cidx].Cidx != (uint)cidx) return null;
                constructors[cidx] = new ConstructorDecl(group[cidx].Name, group[cidx].Type);
            }

            InductiveType type = family.Types[i];
            declarations[i] = new InductiveDecl(type.Name, type.LevelParams, type.Type,
                type.NumParams, type.NumIndices, constructors);
        }

        return new GeneratedFamilyPlan(declarations, orderedRecursors);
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
            if (!t.Contains("LeanSharp.", StringComparison.Ordinal)) continue;
            if (t.Contains(".Infer", StringComparison.Ordinal)) continue;
            if (t.Contains(".IsDefEq", StringComparison.Ordinal)) continue;
            if (t.Contains(".Whnf", StringComparison.Ordinal)) continue;
            if (t.Contains(".EnsureSort", StringComparison.Ordinal)) continue;

            int at = t.IndexOf(" in ", StringComparison.Ordinal);
            string frame = at > 0 ? t[..at] : t;
            return frame.Replace("at LeanSharp.TypeChecker.", "", StringComparison.Ordinal)
                        .Replace("at LeanSharp.Bench.", "", StringComparison.Ordinal);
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

        if (hx != hy || ax.Count != ay.Count || ax.Count == 0) return;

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
            if (Environment.GetEnvironmentVariable("LEANSHARP_PROBE_RHS") is { } rhsName && rhsName.Length > 0)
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
