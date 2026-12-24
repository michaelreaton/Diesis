// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Runtime.CompilerServices;
using System.Collections.Generic;
using System.Numerics;
using System.Runtime.InteropServices;

namespace Diesis;

/// <summary>Raised when a term fails to typecheck.</summary>
/// <remarks>
/// Carries the two types that failed to match when there are any. A message saying an
/// argument had the wrong type is nearly useless on its own; what is needed is the pair,
/// so a diagnostic can print them side by side.
/// </remarks>
public sealed class TypeCheckException : Exception
{
    public TypeCheckException(string message) : base(message) { }

    public TypeCheckException(string message, ExprArena arena, ExprId expected, ExprId actual)
        : base(message)
    {
        ArgumentNullException.ThrowIfNull(arena);
        Expected = TermRef.Capture(arena, expected);
        Actual = TermRef.Capture(arena, actual);
    }

    /// <summary>The two terms that failed to match.</summary>
    /// <remarks>
    /// Held as <see cref="TermRef"/>s because an exception outlives the declaration that raised
    /// it, and that declaration's scratch is rolled back on the way out — including on the
    /// failure path, which is where the debris is concentrated. Ids alone would survive the
    /// rollback and go on naming whatever terms inherited their indices, so a caller printing
    /// "expected X, got Y" would print two unrelated terms with complete confidence.
    ///
    /// This was previously handled by an explicit <c>ForgetTerms</c> call from the rollback
    /// site. Correct, and one edit away from not being: the call and the retention are in
    /// different files, and nothing connected them but a comment.
    /// </remarks>
    public TermRef Expected { get; }

    /// <inheritdoc cref="Expected"/>
    public TermRef Actual { get; }
}

/// <summary>Raised when checking a declaration cannot go on, so it gets no verdict.</summary>
/// <remarks>
/// Raised when the thread's stack runs out, when a numeral would break one of Lean's own size
/// rules, and when a declaration reaches a step or traversal ceiling the caller asked for. There
/// is no ceiling unless one is asked for: like Lean's kernel, the checker otherwise runs until it
/// finishes or is stopped. Reporting exhaustion is a distinct answer from reporting inequality,
/// and conflating them would manufacture disagreements against other kernels.
/// </remarks>
public class BudgetExceededException(string message) : Exception(message);

/// <summary>Deterministic accounting for the type checker's memo and local-context storage.</summary>
/// <remarks>
/// <para>
/// Dictionary entry layouts are private runtime details, so the byte fields are documented
/// estimates based on the key/value sizes plus one four-byte bucket per capacity slot. Counts
/// and capacities remain available separately; neither is presented as a process working-set
/// measurement.
/// </para>
/// <para>
/// High-water counts record the largest dictionary population before an eviction or boundary
/// clear, which shows how close a run came to <see cref="TypeChecker.CacheEntryLimit"/>.
/// </para>
/// </remarks>
public readonly record struct CacheRetention(
    long WhnfEntries,
    long WhnfCapacity,
    long InferEntries,
    long InferCapacity,
    long DefEqEntries,
    long DefEqCapacity,
    long ConstLevelEntries,
    long ConstLevelCapacity,
    long MaxWhnfEntries,
    long MaxInferEntries,
    long MaxDefEqEntries,
    long MaxConstLevelEntries,
    long Evictions,
    long LocalContextCapacity = 0,
    long InferOnlyEntries = 0,
    long InferOnlyCapacity = 0,
    long WhnfCoreEntries = 0,
    long WhnfCoreCapacity = 0)
{
    private const int SimpleEntryBytes = 20;
    private const int PairEntryBytes = 24;
    private const int BucketBytes = 4;
    private const int ExprIdBytes = 4;

    public long WhnfBytes => Estimate(WhnfCapacity, SimpleEntryBytes);
    public long InferBytes => Estimate(InferCapacity, SimpleEntryBytes);
    public long DefEqBytes => Estimate(DefEqCapacity, PairEntryBytes);
    public long ConstLevelBytes => Estimate(ConstLevelCapacity, SimpleEntryBytes);
    public long InferOnlyBytes => Estimate(InferOnlyCapacity, SimpleEntryBytes);
    public long WhnfCoreBytes => Estimate(WhnfCoreCapacity, SimpleEntryBytes);
    public long LocalContextBytes => checked(LocalContextCapacity * ExprIdBytes);

    public long TrackedBytes => checked(
        WhnfBytes + WhnfCoreBytes + InferBytes + InferOnlyBytes + DefEqBytes + ConstLevelBytes
        + LocalContextBytes);

    public long TotalEntries => checked(
        WhnfEntries + WhnfCoreEntries + InferEntries + InferOnlyEntries + DefEqEntries
        + ConstLevelEntries);

    public long MaxEntries => Math.Max(
        Math.Max(MaxWhnfEntries, MaxInferEntries),
        Math.Max(MaxDefEqEntries, MaxConstLevelEntries));

    private static long Estimate(long capacity, int entryBytes)
        => checked(capacity * (entryBytes + BucketBytes));
}

/// <summary>
/// The kernel proper: weak head normal form, definitional equality, type inference, and the
/// admission of declarations to an environment.
/// </summary>
/// <remarks>
/// Free variables are used for anything the checker has entered the binder of — the term
/// representation is locally nameless — so inference under a binder instantiates the body
/// with a free variable, infers, and abstracts the result back. The variable is the one the
/// binder had the last time it was entered in the same place with the same type
/// (<see cref="PushScoped"/>).
/// </remarks>
public sealed partial class TypeChecker
{
    /// <summary>
    /// Owns the argument storage for one application-spine walk.
    /// </summary>
    /// <remarks>
    /// <para>
    /// The arguments live in a stack owned by the checker (<see cref="_spineStack"/>): a walk
    /// takes the next <see cref="Count"/> slots and gives them back when disposed. Spines are
    /// only ever held in <c>using</c> locals, so they are released in the reverse order of
    /// creation, including when a type error unwinds the caller, and the stack needs no other
    /// bookkeeping. A release out of that order would let a later walk overwrite arguments
    /// still being read, so it is refused with an exception rather than trusted.
    /// </para>
    /// <para>
    /// This replaced a shared <see cref="System.Buffers.ArrayPool{T}"/>, whose locked renting
    /// and returning were 3.8% of the checker's time on a 100,000-declaration Mathlib prefix.
    /// When the stack grows, the walks already open keep the array they were given; only new
    /// walks use the larger one.
    /// </para>
    /// </remarks>
    private ref struct Spine
    {
        private readonly TypeChecker? _owner;
        private readonly Span<ExprId> _args;
        private readonly int _start;

        public Spine(TypeChecker owner, ExprId head, int count)
        {
            Head = head;
            _owner = owner;
            _args = owner.TakeSpineSlots(count, out _start);
        }

        public ExprId Head { get; }

        public readonly int Count => _args.Length;

        public readonly ReadOnlySpan<ExprId> Slice(int start, int length) => _args.Slice(start, length);

        public ExprId this[int index]
        {
            readonly get => _args[index];
            set => _args[index] = value;
        }

        public void Dispose() => _owner?.ReleaseSpineSlots(_start, _start + _args.Length);
    }

    private ExprId[] _spineStack = new ExprId[SpineStackRetainedSlots];
    private int _spineTop;

    // The stack keeps its high-water size within a declaration; past this it is given back to
    // the collector between declarations, so one unusually wide application does not hold
    // memory for the rest of the run.
    private const int SpineStackRetainedSlots = 4_096;

    private Span<ExprId> TakeSpineSlots(int count, out int start)
    {
        start = _spineTop;
        int top = checked(start + count);
        if (top > _spineStack.Length)
            _spineStack = LargePages.NewArray<ExprId>(Math.Max(top, (int)Math.Min(Array.MaxLength, _spineStack.Length * 2L)));
        _spineTop = top;
        return _spineStack.AsSpan(start, count);
    }

    private void ReleaseSpineSlots(int start, int end)
    {
        if (_spineTop != end)
            throw new InvalidOperationException(
                "Application spines must be released in the reverse order of their creation.");
        _spineTop = start;
    }

    /// <summary>Default maximum population of any one term memo dictionary.</summary>
    public const int DefaultCacheEntryLimit = 4_000_000;

    // A declaration-local context normally stays well below this. Retain a small warm buffer,
    // but do not let one pathological telescope keep a large managed array for the process life.
    private const int LocalContextRetentionLimit = 4_096;
    private const int LocalContextTrimThreshold = LocalContextRetentionLimit * 4;

    private readonly Env _env;
    private readonly ExprArena _a;
    private readonly LevelArena _lv;
    private readonly IResourceBudget? _resourceBudget;

    private List<ExprId> _fvarTypes = [];

    private Dictionary<uint, ExprId> _inferCache = [];
    private Dictionary<uint, ExprId> _whnfCache = [];

    /// <summary>
    /// The answers of <see cref="IsDefEq"/>: zero for "equal", and for "not equal" the number
    /// of the declaration it was found in (<see cref="_declaration"/>), which is the only one
    /// it answers in.
    /// </summary>
    private Dictionary<(uint, uint), int> _defEqCache = [];

    /// <summary>
    /// Counts the times the environment has grown, from one: the stamp of a "not equal".
    /// </summary>
    private int _declaration = 1;

    private int _cacheEntryLimit = DefaultCacheEntryLimit;

    /// <summary>
    /// Maximum entries retained by one term memo before it is replaced on the next miss.
    /// </summary>
    /// <remarks>
    /// The limit is deterministic rather than host-pressure-driven so recomputation cannot make
    /// a logical verdict depend on the machine running the checker.
    /// </remarks>
    public int CacheEntryLimit
    {
        get => _cacheEntryLimit;
        set => _cacheEntryLimit = value > 0
            ? value
            : throw new ArgumentOutOfRangeException(nameof(value), "CacheEntryLimit must be positive.");
    }

    /// <summary>
    /// Empties a cache, keeping its table unless clearing oversized tables has come to cost
    /// more than a fixed multiple of everything the caches have held.
    /// </summary>
    /// <remarks>
    /// <para>
    /// <c>Dictionary.Clear</c> zeroes the whole bucket array, however few entries there are. So
    /// a table that one huge declaration grew to millions of entries must not be cleared for
    /// each small declaration after it: that is work proportional to the largest declaration
    /// seen, paid by every later one, and it once made a cache measure 40% <i>slower</i> while
    /// cutting the work it targeted by 91%. Such a table has to be replaced by an empty one.
    /// </para>
    /// <para>
    /// But replacing every table that has grown is as wrong the other way. The caches are
    /// emptied at the end of each run of declarations and the next run fills them to about
    /// the same size; a replaced table is regrown doubling by doubling, each step a new array
    /// that is garbage a moment later. Over Mathlib that was 6.5 GB of large arrays, most of
    /// what the checking allocated, and at any moment a gigabyte or more of it was waiting for
    /// a full collection. Nor can the entries a table has just held decide it: runs alternate
    /// with single declarations (an inductive type, say) that use the caches a little, and a
    /// table given up after each of those is regrown by the run that follows.
    /// </para>
    /// <para>
    /// So the cost is counted instead. Every entry emptied out of any of this checker's caches
    /// pays for sixteen bucket slots cleared; a table with more slots than
    /// <see cref="CacheRetainedSlots"/> is cleared in place while that account covers it and
    /// replaced when it does not, and a smaller one is always cleared in place. The slots
    /// cleared in large tables are therefore never more than sixteen for each entry the caches
    /// have held (a few nanoseconds against the tens an entry cost to make), whatever
    /// the declarations are; in a library of similar runs no table is ever replaced; and after
    /// a declaration far larger than the rest, the tables it grew are cleared a few times and
    /// then given up. A cache that is already empty is left alone: it costs nothing to keep,
    /// and that it is emptied twice in a row, at the end of one run and the start of the next,
    /// says nothing about its size.
    /// </para>
    /// <para>
    /// Whichever is done, the cache holds nothing afterwards; only its capacity differs, and
    /// no answer depends on a capacity.
    /// </para>
    /// </remarks>
    private bool MayClearInPlace(int count, int capacity)
    {
        _cacheEntriesEmptied += count;
        if (capacity <= CacheRetainedSlots) return true;
        if (_cacheSlotsCleared + capacity > 16 * _cacheEntriesEmptied) return false;
        _cacheSlotsCleared += capacity;
        return true;
    }

    private long _cacheEntriesEmptied;
    private long _cacheSlotsCleared;

    private int CacheRetainedSlots => _isFork && ForkRunTerms > 0 ? 131_072 : 16_384;

    private void EmptyCache<TKey, TValue>(ref Dictionary<TKey, TValue> cache)
        where TKey : notnull
    {
        int count = cache.Count;
        if (count == 0) return;
        if (MayClearInPlace(count, cache.EnsureCapacity(0))) cache.Clear();
        else cache = new Dictionary<TKey, TValue>();
    }

    private void EmptySet<T>(ref HashSet<T> set)
    {
        int count = set.Count;
        if (count == 0) return;
        if (MayClearInPlace(count, set.EnsureCapacity(0))) set.Clear();
        else set = [];
    }

    private long _maxWhnfCacheEntries;
    private long _maxInferCacheEntries;
    private long _maxDefEqCacheEntries;
    private long _maxConstLevelCacheEntries;

    /// <summary>Total whole-cache evictions caused by <see cref="CacheEntryLimit"/>.</summary>
    public long CacheEvictions { get; private set; }

    public long MaxWhnfCacheEntries => _maxWhnfCacheEntries;
    public long MaxInferCacheEntries => _maxInferCacheEntries;
    public long MaxDefEqCacheEntries => _maxDefEqCacheEntries;
    public long MaxConstLevelCacheEntries => _maxConstLevelCacheEntries;

    /// <summary>Returns the current cache capacities and deterministic retained-byte estimates.</summary>
    public CacheRetention RetainedBytes => new(
        _whnfCache.Count,
        _whnfCache.EnsureCapacity(0),
        _inferCache.Count,
        _inferCache.EnsureCapacity(0),
        _defEqCache.Count,
        _defEqCache.EnsureCapacity(0),
        _constLevelCache.Count,
        _constLevelCache.EnsureCapacity(0),
        _maxWhnfCacheEntries,
        _maxInferCacheEntries,
        _maxDefEqCacheEntries,
        _maxConstLevelCacheEntries,
        CacheEvictions,
        _fvarTypes.Capacity,
        _inferOnlyCache.Count,
        _inferOnlyCache.EnsureCapacity(0),
        _whnfCoreCache.Count,
        _whnfCoreCache.EnsureCapacity(0));

    /// <summary>
    /// Prepares one memo insertion without allowing a dictionary to grow beyond its deterministic
    /// entry ceiling. The check is on the miss path only; cache hits remain unchanged.
    /// </summary>
    private void PrepareCacheInsert<TKey, TValue>(
        ref Dictionary<TKey, TValue> cache,
        ref long highWater)
        where TKey : notnull
    {
        int count = cache.Count;
        if (count >= CacheEntryLimit)
        {
            if (count > highWater) highWater = count;
            EmptyCache(ref cache);
            CacheEvictions++;
            _resourceBudget?.Check("cache", CacheEvictions);
            return;
        }

        long next = (long)count + 1;
        if (next > highWater) highWater = next;
    }

    private long _fuel;

    /// <summary>
    /// The value of <see cref="FuelPerDeclaration"/> and <see cref="MaxTraverseStepsPerDeclaration"/>
    /// that sets no ceiling, and their default.
    /// </summary>
    /// <remarks>
    /// Lean's kernel has neither ceiling: it runs until it finishes, the stack or the memory runs
    /// out, or the caller interrupts it. Until 10 December 2026 the defaults here were 350,000,000
    /// steps and 32,000,000,000 node visits, values taken from the largest need seen so far rather
    /// than from any rule. At a billion steps a second this value would take 292 years to reach,
    /// so the counters are compared against it as against any other ceiling, at no extra cost.
    /// </remarks>
    public const long NoLimit = long.MaxValue;

    public TypeChecker(Env env, ExprArena arena, IResourceBudget? resourceBudget = null)
    {
        _env = env ?? throw new ArgumentNullException(nameof(env));
        _a = arena ?? throw new ArgumentNullException(nameof(arena));
        _lv = arena.Levels;
        _resourceBudget = resourceBudget;
        Subst.ResourceBudget = resourceBudget;
        _fuel = FuelPerDeclaration;
        _levelStep = BurnLevel;
    }

    public Env Environment => _env;
    public ExprArena Arena => _a;

    /// <summary>
    /// Starts a declaration's step count afresh against <see cref="FuelPerDeclaration"/>. Call
    /// once per declaration, not per query.
    /// </summary>
    public void ResetFuel() => ResetFuel(FuelPerDeclaration);

    /// <summary>Starts the step count afresh against an explicit ceiling.</summary>
    public void ResetFuel(long fuel)
    {
        _fuel = fuel;
        _traverseBase = Subst.TraverseSteps;
        _valueTraverseSteps = 0;
        _lastUsedValueChecker = false;
    }

    private long _traverseBase;
    private long _valueTraverseSteps;
    private bool _lastUsedValueChecker;

    /// <summary>Traversal node-visits attributable to the declaration being checked.</summary>
    /// <remarks>
    /// The fuel budget counts weak-head and definitional-equality steps, but one of those can
    /// drive a traversal over hundreds of nodes, so it under-measures real work by roughly two
    /// orders of magnitude. This exposes the true figure so a work-aware limit can be set from
    /// the measured distribution rather than guessed at.
    /// </remarks>
    public long TraverseStepsThisDeclaration => _lastUsedValueChecker ? _valueTraverseSteps : Subst.TraverseSteps - _traverseBase;

    /// <summary>The most traversal work any single <i>accepted</i> declaration needed.</summary>
    public long MaxTraverseStepsAccepted { get; private set; }

    /// <inheritdoc cref="MaxTraverseStepsAccepted"/>
    /// <remarks>The caller formats it; the kernel has no name table.</remarks>
    public NameId MaxTraverseStepsAcceptedName { get; private set; }

    /// <summary>Second-worst accepted declaration, to show whether the load is one outlier.</summary>
    public long SecondTraverseStepsAccepted { get; private set; }

    /// <inheritdoc cref="SecondTraverseStepsAccepted"/>
    public NameId SecondTraverseStepsAcceptedName { get; private set; }

    internal void RecordAcceptedWork(NameId name) => NoteAcceptedWork(TraverseStepsThisDeclaration, name);

    private void NoteAcceptedWork(long used, NameId name)
    {
        if (used > MaxTraverseStepsAccepted)
        {
            SecondTraverseStepsAccepted = MaxTraverseStepsAccepted;
            SecondTraverseStepsAcceptedName = MaxTraverseStepsAcceptedName;
            MaxTraverseStepsAccepted = used;
            MaxTraverseStepsAcceptedName = name;
        }
        else if (used > SecondTraverseStepsAccepted)
        {
            SecondTraverseStepsAccepted = used;
            SecondTraverseStepsAcceptedName = name;
        }
    }

    /// <summary>
    /// The most reduction and inference steps one declaration may take before it is declined.
    /// </summary>
    /// <remarks>
    /// <see cref="NoLimit"/> unless the caller sets a ceiling (<c>DIESIS_FUEL</c> in the driver).
    /// A ceiling makes a run that would not end, or would end too late to be useful, finish with
    /// "declined" instead; it is the caller's choice, because no value follows from the type
    /// theory or from Lean's kernel. Every step is counted whether or not a ceiling is set: the
    /// count is what the report and the SLOW lines show.
    /// </remarks>
    public long FuelPerDeclaration { get; set; } = NoLimit;

    /// <summary>
    /// Discards reduction and equality caches after the environment has grown.
    /// </summary>
    /// <remarks>
    /// Both caches are only valid relative to a fixed environment. Admitting a definition
    /// enables delta unfoldings that were not available before, so a <c>Whnf</c> result
    /// computed earlier may no longer be in normal form — and, worse, an <c>IsDefEq</c> that
    /// answered <em>false</em> because it could not unfold something may now be true. A
    /// cached negative answer of that kind is not merely stale, it is contagious: every later
    /// check that consults it inherits a wrong answer, and the failures surface far from the
    /// declaration that caused them.
    ///
    /// Inferred types are not discarded: a term's type does not change when the environment
    /// grows, it only becomes inferrable where it previously was not, and failures are never
    /// cached.
    /// </remarks>
    private void InvalidateEnvironmentCaches()
    {
        // No "not equal" found so far answers again, whatever else is kept.
        _declaration++;
        if (_argumentFailures.Count != 0) EmptySet(ref _argumentFailures);
        _earlyStepsSpent = 0;

        // A declaration in a run of declarations (see OpenRun) has read no absent constant if
        // its terms are kept, so its reducts and its equalities do not depend on what the
        // environment lacked. If they are not kept, everything is discarded with them.
        if (_inRun) return;

        if (_whnfCache.Count != 0) EmptyCache(ref _whnfCache);
        if (_whnfCoreCache.Count != 0) EmptyCache(ref _whnfCoreCache);
        if (_defEqCache.Count != 0) EmptyCache(ref _defEqCache);
    }

    private void Burn()
    {
        // Whnf, IsDefEq and Infer recurse on the thread's stack, and a stack overflow cannot be
        // caught: it ends the process, and with it every verdict not yet reached. So the
        // recursion is bounded by the stack there actually is. Each of the three comes through
        // here once per call, and the runtime answers from the thread's own bounds.
        if (!RuntimeHelpers.TryEnsureSufficientExecutionStack())
        {
            // An early comparison of arguments that runs out of stack is given up, as one that
            // runs out of steps is: the rules in their usual order may not go as deep.
            if (_earlyDeadline != long.MaxValue)
                throw EarlyComparisonAbandoned.Instance;

            throw new BudgetExceededException(
                "The type checker ran out of stack space: the recursion is too deep for this thread.");
        }

        FuelBurned++;
        _resourceBudget?.Check("type-check", FuelBurned);
        if (--_fuel < 0)
            throw new BudgetExceededException("The type checker reached the step ceiling set for this run.");

        // Another thread found that the run cannot be accepted; this check's answer is no
        // longer wanted. Only a fork has a cancellation to read.
        if (_cancellation is { Requested: true })
            throw new OperationCanceledException("The check was stopped: the run is being checked again single-threaded.");

        if (FuelBurned > _earlyDeadline)
            throw EarlyComparisonAbandoned.Instance;

#if DIESIS_V5
        // No long exceeds NoLimit, so without a ceiling the comparison is
        // always false. Skip the thread-local counter read it needs. The
        // message is formatted out of line: inline, its handler was a local
        // with references zeroed in this method's prolog on every step.
        long ceiling = MaxTraverseStepsPerDeclaration;
        if (ceiling != NoLimit && Subst.TraverseSteps - _traverseBase > ceiling)
            ThrowTraverseCeiling(ceiling);
    }

    [System.Diagnostics.CodeAnalysis.DoesNotReturn]
    private static void ThrowTraverseCeiling(long ceiling)
        => throw new BudgetExceededException(
            $"The type checker reached the traversal ceiling set for this run, " +
            $"{ceiling:N0} nodes.");
#else
        if (Subst.TraverseSteps - _traverseBase > MaxTraverseStepsPerDeclaration)
            throw new BudgetExceededException(
                $"The type checker reached the traversal ceiling set for this run, " +
                $"{MaxTraverseStepsPerDeclaration:N0} nodes.");
    }
#endif

    /// <summary>
    /// Traversal nodes one declaration may visit before it is declined.
    /// </summary>
    /// <remarks>
    /// <para>
    /// <see cref="NoLimit"/> unless the caller sets a ceiling (<c>DIESIS_WORK</c> in the driver).
    /// The step count of <see cref="FuelPerDeclaration"/> counts calls to <see cref="Burn"/>, and
    /// one of those can drive a substitution over millions of nodes, so a ceiling on steps alone
    /// does not bound the time a declaration takes; this one does. The two are reported with
    /// different messages so that a declined declaration says which ceiling it reached.
    /// </para>
    /// <para>
    /// Until 10 December 2026 the default was 32,000,000,000, chosen from the largest need seen
    /// (3,298,101,166 nodes for one bit-blasting declaration in the <c>Lean</c> package) and not
    /// from any rule.
    /// </para>
    /// </remarks>
    public long MaxTraverseStepsPerDeclaration { get; set; } = NoLimit;

    /// <summary>Total budget consumed across the run.</summary>
    /// <remarks>
    /// A declaration that exhausts its budget consumes exactly the budget, whatever the work is
    /// spent on. So making one kind of step cheaper does not make such a declaration cheaper — it
    /// lets it do more of the other kinds before stopping, and if those are more expensive per
    /// step the run gets slower while the targeted work goes down. This counter is how that shows
    /// itself: total fuel roughly unchanged, its composition shifted.
    /// </remarks>
    public long FuelBurned { get; private set; }

    /// <summary>
    /// Steps of universe level normalisation, substitution and comparison, over the whole run.
    /// </summary>
    /// <remarks>
    /// Counted apart from <see cref="FuelBurned"/>, which counts reduction and inference, and
    /// charged against the same ceiling, <see cref="FuelPerDeclaration"/>: one comparison of two
    /// sorts is one step of definitional equality and can be exponentially many level steps.
    /// </remarks>
    public long LevelSteps { get; private set; }

    /// <summary><see cref="BurnLevel"/>, allocated once and handed to every level operation.</summary>
    private readonly Action _levelStep;

    private void BurnLevel()
    {
        LevelSteps++;
        _resourceBudget?.Check("level", LevelSteps);
        if (--_fuel < 0)
            throw new BudgetExceededException(
                "The type checker reached the step ceiling set for this run in universe level work.");
    }

    // ---- local context ---------------------------------------------------

    /// <summary>Allocates a free variable standing for a binder the checker has entered.</summary>
    /// <remarks>
    /// Always a variable no term has named before. Inference and the comparison of binders,
    /// which leave a binder before they return, use <see cref="PushScoped"/> instead.
    /// </remarks>
    private ExprId PushLocal(ExprId type)
    {
        var id = (uint)_fvarTypes.Count;
        _fvarTypes.Add(type);
        return _a.FVar(id);
    }

    /// <summary>
    /// One past the id of the variable of the innermost binder that inference or a comparison
    /// of binders is inside of at this moment, or zero when it is inside none.
    /// </summary>
    private uint _scopeTop;

    /// <summary>
    /// The variable that stands for a binder, by the binder it was entered under and its type:
    /// <c>(_scopeTop at entry, type) → variable id</c>.
    /// </summary>
    private Dictionary<ulong, uint> _scopedLocals = [];

    /// <summary>Binders entered that were given the variable of an earlier entry.</summary>
    public long ScopedLocalReuses { get; private set; }

    /// <summary>
    /// Whether a binder entered again under the same binders and with the same type is given
    /// the variable it had before (<see cref="PushScoped"/>). On by default; off
    /// (<c>DIESIS_SCOPEDLOCALS=0</c>) gives every entry a new variable, which is what Diesis did
    /// before, so the two can be compared inside one binary.
    /// </summary>
    public bool UseScopedLocals { get; set; } = true;

    /// <summary>
    /// The free variable for a binder that is entered now and left before the caller returns.
    /// </summary>
    /// <remarks>
    /// <para>
    /// The variable is found by where the binder sits and what it binds: the variable of the
    /// binder entered just outside it (<see cref="_scopeTop"/>) and its own type, which is a
    /// term over the variables outside it. A binder entered a second time in the same place
    /// with the same type gets the same variable, so the body opened with it is the same term
    /// as the first time, and what was found about that term and its subterms (types, weak
    /// head normal forms, equalities) is found in the caches. With a new variable for every
    /// entry, as before, each entry made new terms and every cache missed. The caller restores
    /// <see cref="_scopeTop"/> when it leaves the binder.
    /// </para>
    /// <para>
    /// Why two binders that are open at the same time never share a variable: the binders
    /// open at one moment are nested, each entered under the one before, and a variable's key
    /// holds the variable of the binder outside it. Ids are given in the order of first entry,
    /// so along the chain of open binders they strictly increase (a key can only be entered
    /// after the variable in it exists), and two positions of one chain have different ids.
    /// A variable made by <see cref="PushLocal"/> is in no key's result and so is no binder's
    /// variable here.
    /// </para>
    /// <para>
    /// Why giving the same variable to a later entry cannot mislead a cache. Every cached
    /// answer is a statement about terms: a type, a reduct, an equality. What such a statement
    /// rests on, besides the environment, is the type of each free variable in its terms, the
    /// types of the variables in those types, and so on; and a variable's id fixes all of
    /// that, because its key holds its type and, through the outer variable, the same for
    /// every variable its type can mention. So a statement found during one entry holds
    /// during any other entry that yields the same ids. Nothing but the type is read from a
    /// variable (binder names and annotations are not part of a local), and the terms a check
    /// has in hand mention only variables of binders that are open, since a result that
    /// leaves a binder has had the binder's variable abstracted (a function type, a sort, a
    /// truth value).
    /// </para>
    /// </remarks>
    private ExprId PushScoped(ExprId type)
    {
        if (!UseScopedLocals) return PushLocal(type);

        ulong key = ((ulong)_scopeTop << 32) | type.Value;
        if (_scopedLocals.TryGetValue(key, out uint id))
        {
            ScopedLocalReuses++;
        }
        else
        {
            id = (uint)_fvarTypes.Count;
            _fvarTypes.Add(type);
            _scopedLocals.Add(key, id);
        }

        _scopeTop = id + 1;
        return _a.FVar(id);
    }

    private ExprId LocalType(uint fvar)
    {
        if (fvar >= (uint)_fvarTypes.Count)
            throw new TypeCheckException($"Free variable {fvar} is not in the local context.");
        return _fvarTypes[(int)fvar];
    }

    /// <summary>
    /// The type of a free variable this checker allocated, for a second kernel comparing
    /// terms this one produced.
    /// </summary>
    /// <remarks>
    /// Free variables are only meaningful relative to the context that created them. A
    /// cross-checking kernel handed a term containing them has no way to type them on its
    /// own, so it needs to read them from here — otherwise every differential comparison of
    /// an open term fails for a reason that has nothing to do with either kernel.
    /// </remarks>
    public bool TryLocalType(uint fvar, out ExprId type)
    {
        if (fvar < (uint)_fvarTypes.Count)
        {
            type = _fvarTypes[(int)fvar];
            return true;
        }

        type = default;
        return false;
    }

    internal int LocalCount => _fvarTypes.Count;

    [ThreadStatic]
    private static long _threadValueCheckerOps;

    internal static long ThreadValueCheckerOperations => _threadValueCheckerOps;

    internal static void RecordThreadValueCheckerOperations(long delta) => _threadValueCheckerOps += delta;

    internal long EarlyStepsSpent
    {
        get => _earlyStepsSpent;
        set => _earlyStepsSpent = value;
    }

    private int _classicDepth;

    /// <summary>Declarations checked by <see cref="ValueChecker"/> on this checker.</summary>
    public long ValueCheckerDeclarationsChecked { get; private set; }

    /// <summary>Direct term-level <see cref="Whnf"/>, <see cref="Infer"/>, and <see cref="IsDefEq"/> calls handled by <see cref="ValueChecker"/>.</summary>
    public long ValueCheckerDirectCalls { get; private set; }

    /// <summary>Total operations executed by <see cref="ValueChecker"/> (declarations plus direct term calls).</summary>
    public long ValueCheckerOperations => ValueCheckerDeclarationsChecked + ValueCheckerDirectCalls;

    // ---- weak head normal form -------------------------------------------

    /// <summary>Reduces to weak head normal form under beta, zeta and delta.</summary>
    public ExprId Whnf(ExprId e)
    {
        if (_runIdle) EndRun();
        if (UseValueChecker && _classicDepth == 0)
        {
            ValueChecker vc = GetDirectValueChecker();
            long prevFuel = vc.FuelBurned;
            long prevPi = vc.ProofIrrelevanceChecks;
            long prevShc = vc.SameHeadArgumentChecks;
            long prevShe = vc.SameHeadArgumentsEqual;
            long prevSha = vc.SameHeadArgumentsAbandoned;
            long prevPnc = vc.ProofArgumentsNotCompared;
            ValueCheckerDirectCalls++;
            if (!_isFork) _threadValueCheckerOps++;
            try
            {
                return vc.DirectWhnf(
                    e,
                    visibleBelow: _visibleBelow,
                    builtinsMask: BuiltinsMaskAsOf(_visibleBelow),
                    checkState: _checkState,
                    readableState: _readableState,
                    cancellation: _cancellation,
                    resourceBudget: _resourceBudget,
                    nat: _nat,
                    str: _str,
                    natName: NatName,
                    stringName: StringName,
                    ref _fuel);
            }
            finally
            {
                _valueTraverseSteps = vc.TraverseStepsThisDeclaration;
                _lastUsedValueChecker = true;
                FuelBurned += vc.FuelBurned - prevFuel;
                ProofIrrelevanceChecks += vc.ProofIrrelevanceChecks - prevPi;
                SameHeadArgumentChecks += vc.SameHeadArgumentChecks - prevShc;
                SameHeadArgumentsEqual += vc.SameHeadArgumentsEqual - prevShe;
                SameHeadArgumentsAbandoned += vc.SameHeadArgumentsAbandoned - prevSha;
                ProofArgumentsNotCompared += vc.ProofArgumentsNotCompared - prevPnc;
            }
        }

        if (_whnfCache.TryGetValue(e.Value, out ExprId cached))
        {
            WhnfCacheHits++;
            return cached;
        }

        // Whnf's own loop is iterative, but the rules it applies are not: TryIota reduces the
        // major premise, TryProj reduces the structure, TryNatOp reduces the operands, and each
        // calls back in here. The nesting is bounded by the stack (see Burn), and counted only
        // to be reported.
        _classicDepth++;
        _whnfDepth++;
        if (_whnfDepth > MaxWhnfDepthSeen) MaxWhnfDepthSeen = _whnfDepth;

        try
        {
            WhnfCacheMisses++;
            ExprId start = e;
            if (MayReduceWithoutDelta(start))
                e = WhnfCore(start, cheapProj: false);

            ExprId result = WhnfMachineRun(e, delta: true, cheapProj: false, checkCacheInitially: e != start);
            PrepareCacheInsert(ref _whnfCache, ref _maxWhnfCacheEntries);
            _whnfCache[start.Value] = result;
            return result;
        }
        finally
        {
            _whnfDepth--;
            _classicDepth--;
        }
    }

    private int _whnfDepth;

    /// <summary>The deepest <see cref="Whnf"/> nesting reached so far, for reporting.</summary>
    public int MaxWhnfDepthSeen { get; private set; }

    /// <summary>
    /// Every reduction except delta.
    /// </summary>
    /// <remarks>
    /// <para>
    /// Beta, zeta, iota, projection and quotient, as Lean's <c>whnf_core</c>. Delta is left
    /// out because it is the one that has to be applied lazily — which is what the outer
    /// <see cref="Whnf"/> loop does — and so is numeral arithmetic, which normalises its
    /// operands in full.
    /// </para>
    /// <para>
    /// That split is load-bearing, and getting it wrong is invisible from the outside. When
    /// iota lived in <c>Whnf</c> instead, <c>Whnf</c> itself behaved correctly while
    /// <see cref="IsDefEq"/> — which normalizes with this function so it can control delta
    /// itself — silently could not compute with any recursor at all. A term and its own
    /// reduct compared as unequal, and every proof that casts along an equation failed.
    /// </para>
    /// <para>
    /// Fully iterative: the application spine is collected with a loop rather than by
    /// recursing down the function position.
    /// </para>
    /// </remarks>
    /// <param name="cheapProj">
    /// Reduce what a projection projects without delta as well, so that <c>a.i</c> stays as
    /// it is unless <c>a</c> is already a constructor application up to the other rules.
    /// </param>
    private ExprId WhnfCore(ExprId e, bool cheapProj = false)
    {
        WhnfCoreCalls++;

        if (!MayReduceWithoutDelta(e))
        {
            Burn();
            return e;
        }

        // Lean's m_whnf_core: consulted in either mode, filled only by the full one. A full
        // result reduces at least as far as a cheap one would, and both are reducts of the
        // same term, so answering a cheap call with it is as sound as any other reduction;
        // a cheap result is not stored, because a full call must not stop where it stopped.
        bool cacheable = UseWhnfCoreCache;
        if (cacheable && _whnfCoreCache.TryGetValue(e.Value, out ExprId known))
        {
            WhnfCoreCacheHits++;
            return known;
        }

        if (cacheable) WhnfCoreCacheMisses++;

        ExprId result = WhnfMachineRun(e, delta: false, cheapProj: cheapProj, checkCacheInitially: false);
        if (cacheable && !cheapProj && result != e)
        {
            PrepareCacheInsert(ref _whnfCoreCache, ref _maxWhnfCoreCacheEntries);
            _whnfCoreCache[e.Value] = result;
        }
        return result;
    }

    /// <summary>
    /// Whether <see cref="WhnfCore"/> remembers its full results within a declaration, as
    /// Lean's <c>m_whnf_core</c> does. Off only to measure what the cache saves.
    /// </summary>
    public bool UseWhnfCoreCache { get; set; } = true;

    private Dictionary<uint, ExprId> _whnfCoreCache = [];
    private long _maxWhnfCoreCacheEntries;

    /// <summary>Reductions without delta answered from the cache.</summary>
    public long WhnfCoreCacheHits { get; private set; }

    /// <summary>Reductions without delta that were looked up and not found.</summary>
    public long WhnfCoreCacheMisses { get; private set; }

    private ExprId Rebuild(ExprId head, in Spine args, int from)
    {
        for (int i = from; i < args.Count; i++)
            head = _a.App(head, args[i]);
        return head;
    }

    /// <summary>Unfolds the constant at the head of an application spine, if delta permits.</summary>
    /// <remarks>
    /// Only with as many universe levels as the definition declares, as in Lean's
    /// <c>unfold_definition_core</c>. Any other number leaves the term as it is, for inference to
    /// reject; substituting would either throw or quietly drop the levels that do not fit.
    /// </remarks>
    private bool TryUnfoldHead(ExprId e, out ExprId result)
    {
        result = default;

        ExprId head = _a.AppHead(e);
        if (_a.Kind(head) != ExprKind.Const) return false;

        ConstantInfo? c = FindConstant(_a.ConstName(head));
        if (c is null || !c.IsDeltaCandidate || _a.ConstLevels(head).Length != c.LevelParams.Length)
            return false;

        using Spine spine = SpineOf(e);
        ExprId value = InstantiateConstLevels(c, head);
        result = Rebuild(value, in spine, 0);
        return true;
    }

    /// <summary>
    /// The head of an application spine and how many arguments it has, without allocating.
    /// </summary>
    /// <remarks>
    /// Most callers of <see cref="SpineOf"/> reject on the head alone — iota wants a recursor,
    /// projection wants a constructor, eta wants a specific one — and only a small minority go on
    /// to read the arguments. Building the list first meant 264 million allocations per library
    /// for a question answered by walking the spine and looking at what is underneath.
    /// </remarks>
    private ExprId SpineHead(ExprId e, out int argCount)
    {
        int n = 0;
        while (_a.Kind(e) == ExprKind.App)
        {
            n++;
            e = _a.AppFn(e);
        }
        argCount = n;
        return e;
    }

    private Spine SpineOf(ExprId e)
    {
        // Measured first, then filled backwards. The old list representation grew a backing
        // array and then Reverse walked it again, and this is called on the order of 10^8 times
        // per library — the run allocated 156 GB in total against an arena retaining 130 MB.
        int n = 0;
        ExprId walk = e;
        while (_a.Kind(walk) == ExprKind.App)
        {
            n++;
            walk = _a.AppFn(walk);
        }

        // Exact counts, not sampled bytes. GC.GetAllocatedBytesForCurrentThread is quantised to
        // the thread's allocation context, so short spans read low and the arithmetic does not
        // close; a call count is exact and the bytes per call are arithmetic.
        SpineOfCalls++;
        SpineOfArgs += n;

        ExprId head = walk;
        Spine spine = new(this, head, n);
        try
        {
            walk = e;
            for (int i = n - 1; i >= 0; i--)
            {
                spine[i] = _a.AppArg(walk);
                walk = _a.AppFn(walk);
            }

            return spine;
        }
        catch
        {
            spine.Dispose();
            throw;
        }
    }

    /// <summary>
    /// A constant's value with its universe parameters substituted, remembered per instance.
    /// </summary>
    /// <remarks>
    /// <para>
    /// This is Lean's <c>m_unfold</c> (<c>type_checker::unfold_definition_core</c>): the
    /// instantiated value is cached per constant term, and constant terms are hash-consed, so
    /// the key stands for the name and the universe arguments together. Without it every unfold
    /// rebuilt the definition's body. On `Init` at 185c0ca that was 166,881,858 rebuilt nodes
    /// over 6,755,987 unfolds, 72% of all fuel burned.
    /// </para>
    /// <para>
    /// Sound because the result is a function of the key alone: the environment only grows and
    /// a constant's value and universe parameters never change once admitted, and the value is
    /// closed, so neither the local context nor eager mode enters into it. The key and the
    /// cached term are arena ids, which a rollback hands out again, so the cache is emptied with
    /// the other term caches before every rollback (see <see cref="DiscardAllTermCaches"/>).
    /// An earlier version of this cache measured slower only because it was emptied with
    /// <c>Dictionary.Clear</c>, which is O(capacity); see <see cref="EmptyCache"/>.
    /// </para>
    /// </remarks>
    private ExprId InstantiateConstLevels(ConstantInfo c, ExprId constNode)
    {
        ExprId value = c.Value ?? throw new InvalidOperationException("Constant has no value.");
        if (c.LevelParams.Length == 0) return value;

        if (!UseConstLevelCache)
            return InstantiateLevelsIn(value, c.LevelParams, _a.ConstLevels(constNode));

        if (_constLevelCache.TryGetValue(constNode.Value, out ExprId hit))
        {
            LevelInstantiationHits++;
            return hit;
        }

        ExprId built = InstantiateLevelsIn(value, c.LevelParams, _a.ConstLevels(constNode));
        PrepareCacheInsert(ref _constLevelCache, ref _maxConstLevelCacheEntries);
        _constLevelCache[constNode.Value] = built;
        return built;
    }

    private Dictionary<uint, ExprId> _constLevelCache = [];

    /// <summary>
    /// Whether instantiated constant values are cached per instance. On by default.
    /// </summary>
    /// <remarks>
    /// Switchable so that the cache can be measured against its absence inside one binary
    /// (<c>DIESIS_CLCACHE=0</c>). It changes no answer, only how often a value is rebuilt.
    /// </remarks>
    public bool UseConstLevelCache { get; set; } = true;

    /// <summary>
    /// Number of lazy polymorphic uses of a constant instance before populating
    /// <see cref="_constLevelCache"/> or <see cref="_constTypeCache"/>/<see cref="_scratchConstTypes"/>.
    /// Zero caches on the first use; 3 keeps 1-, 2- and 3-off instances lazy and caches on the 4th.
    /// </summary>
    public int PolyCacheThreshold { get; set; } = 7;

    /// <inheritdoc cref="LevelInstantiationCalls"/>
    public long LevelInstantiationHits { get; private set; }

    /// <summary>
    /// Replaces universe parameters throughout a term.
    /// </summary>
    /// <remarks>
    /// <para>
    /// Skips subterms flagged as containing no level parameter, which is the common case for
    /// monomorphic constants.
    /// </para>
    /// <para>
    /// Also returns the term itself when every parameter is given as itself, as when a
    /// declaration with universe parameters <c>u v</c> uses a constant declared with the same
    /// names at <c>.{u, v}</c>. On the first 100,000 declarations of Mathlib that was 366,344
    /// substitutions and 11% of the nodes rebuilt for universes. The rebuild would give back
    /// the same id: each parameter maps to itself, and every node is rebuilt from the same
    /// children by the constructor that made it, which hash-conses. The universe constructors
    /// simplify (<c>max a a</c> to <c>a</c>, and the like), but only on shapes no existing node
    /// has, since each was either made by the same constructor or, for a normalised maximum,
    /// from distinct non-zero parts; <c>Level_substitution_by_the_parameters_themselves_is_the_identity</c>
    /// in the tests rebuilds such terms the long way and compares.
    /// </para>
    /// </remarks>
    internal ExprId InstantiateLevelsIn(ExprId e, NameId[] ps, ReadOnlySpan<LevelId> args)
    {
        if (ps.Length == 0) return e;
        if ((_a.Flags(e) & ExprTraits.HasLevelParam) == 0) return e;
        if (IsIdentityLevelSubstitution(ps, args))
        {
            LevelInstantiationIdentities++;
            return e;
        }

        LevelInstantiationCalls++;
        bool outermost = _levelSubstDepth++ == 0;
        try
        {
            return InstantiateLevelsCore(e, ps, args);
        }
        finally
        {
            _levelSubstDepth--;
            if (outermost) _levelSubstMemo.Clear();
        }
    }

    /// <summary>Work done rebuilding terms to substitute universe parameters.</summary>
    /// <remarks>
    /// A blind spot until now. Every unfold of a universe-polymorphic constant rebuilds its
    /// entire body to substitute the levels, and because that happens in its own recursive
    /// function rather than in <c>Subst.Traverse</c> it contributed nothing to the traversal
    /// counters that drove all the other work here.
    /// </remarks>
    public long LevelInstantiationCalls { get; private set; }

    /// <inheritdoc cref="LevelInstantiationCalls"/>
    public long LevelInstantiationSteps { get; private set; }

    /// <summary>Substitutions that gave every universe parameter as itself, and so did nothing.</summary>
    public long LevelInstantiationIdentities { get; private set; }

    private bool IsIdentityLevelSubstitution(NameId[] ps, ReadOnlySpan<LevelId> args)
    {
        if (args.Length != ps.Length) return false;
        for (int i = 0; i < ps.Length; i++)
            if (_lv.Kind(args[i]) != LevelKind.Param || _lv.ParamName(args[i]) != ps[i])
                return false;
        return true;
    }

    /// <summary>
    /// Results for subterms already rebuilt in the current level substitution.
    /// </summary>
    /// <remarks>
    /// Terms are hash-consed, so a subterm that occurs many times in a value is one id, and
    /// rebuilding it once per occurrence walks the value as a tree instead of a graph. Lean's
    /// <c>instantiate_lparams</c> goes through <c>replace_rec_fn</c>, which caches every shared
    /// subterm in the same way. Valid only for one parameter list and one argument list, so it
    /// is emptied when the outermost substitution returns; no substitution starts another.
    /// Emptied in constant time (see <see cref="TraversalMemo"/>): it is emptied once per
    /// substitution, and a <c>Dictionary</c> zeroes its whole bucket array each time, which
    /// came to 4.5 billion slots over a 17,974-declaration Mathlib closure.
    /// </remarks>
    private TraversalMemo _levelSubstMemo = new();

    // A substitution into a very large value grows the memo. At the end of a run of declarations
    // a table that the run did not fill a sixteenth of is given up, rather than kept for the life
    // of the process (TraversalMemo.EmptyAndTrim); a smaller one than this is kept regardless.
    private const int LevelSubstMemoRetainedSlots = 1 << 15;
    private int _levelSubstDepth;

    private ExprId InstantiateLevelsCore(ExprId e, NameId[] ps, ReadOnlySpan<LevelId> args)
    {
        if ((_a.Flags(e) & ExprTraits.HasLevelParam) == 0) return e;
        if (_levelSubstMemo.TryGetValue(e, 0, out ExprId done)) return done;

        // Counted separately because this is a second term rebuilder, entirely outside
        // Subst.Traverse, so none of its work appears in the traversal figures.
        LevelInstantiationSteps++;
        Burn();

        ExprId result;
        switch (_a.Kind(e))
        {
            case ExprKind.Sort:
                result = _a.Sort(_lv.InstantiateParams(_a.SortLevel(e), ps, args));
                break;

            case ExprKind.Const:
            {
                ReadOnlySpan<LevelId> us = _a.ConstLevels(e);
                Inline16<LevelId> mappedFrame = default;
                Span<LevelId> mapped = us.Length <= 16 ? mappedFrame[..us.Length] : new LevelId[us.Length];
                for (int i = 0; i < us.Length; i++)
                    mapped[i] = _lv.InstantiateParams(us[i], ps, args);
                result = _a.Const(_a.ConstName(e), mapped);
                break;
            }

            case ExprKind.App:
                result = _a.App(
                    InstantiateLevelsCore(_a.AppFn(e), ps, args),
                    InstantiateLevelsCore(_a.AppArg(e), ps, args));
                break;

            case ExprKind.Lam:
                result = _a.Lam(_a.BinderName(e),
                    InstantiateLevelsCore(_a.BindingDomain(e), ps, args),
                    InstantiateLevelsCore(_a.BindingBody(e), ps, args), _a.Binder(e));
                break;

            case ExprKind.ForallE:
                result = _a.Forall(_a.BinderName(e),
                    InstantiateLevelsCore(_a.BindingDomain(e), ps, args),
                    InstantiateLevelsCore(_a.BindingBody(e), ps, args), _a.Binder(e));
                break;

            case ExprKind.LetE:
                result = _a.Let(_a.BinderName(e),
                    InstantiateLevelsCore(_a.LetType(e), ps, args),
                    InstantiateLevelsCore(_a.LetValue(e), ps, args),
                    InstantiateLevelsCore(_a.LetBody(e), ps, args));
                break;

            case ExprKind.Proj:
                result = _a.Proj(_a.ProjStruct(e), _a.ProjIndex(e),
                    InstantiateLevelsCore(_a.ProjExpr(e), ps, args));
                break;

            default:
                return e;
        }

        _levelSubstMemo.Set(e, 0, result);
        return result;
    }

    /// <summary>
    /// The types of universe-polymorphic constant instances, kept from one declaration to the
    /// next.
    /// </summary>
    /// <remarks>
    /// <para>
    /// Inferring a constant instantiates its type's universe parameters, and the other term
    /// caches are emptied at every declaration, so each declaration rebuilt the types of the
    /// same instances again: on the first 100,000 declarations of Mathlib, 4.0 million such
    /// instantiations for 0.5 million distinct instances, with the result already among the
    /// loaded terms more than half of the time.
    /// </para>
    /// <para>
    /// Sound because the type of an instance is a function of the instance alone: the
    /// constant term names the constant and its universe arguments, and a constant's type and
    /// universe parameters never change once it is admitted. The environment lookup and the
    /// universe-arity check still run before the cache is consulted, as they did. What must
    /// hold besides is that both ids still name the terms they named when they were stored,
    /// since a rollback hands discarded ids out again. Only pairs of terms older than the open
    /// mark are stored, which the per-declaration rollback never discards; and should any
    /// rollback ever cut below an entry, the whole cache is dropped before the next lookup
    /// (<see cref="ExprArena.IsLive"/> over the rollbacks since the last check). Lean has no
    /// such cache — its <c>infer_constant</c> instantiates every time within a declaration's
    /// checker and the checker is new for each declaration — so this is a pure saving.
    /// </para>
    /// </remarks>
    private Dictionary<uint, ExprId> _constTypeCache = [];
    private long _maxConstTypeCacheEntries;

    /// <summary>Constant types answered from <see cref="_constTypeCache"/>.</summary>
    public long ConstTypeCacheHits { get; private set; }

    /// <summary>
    /// The checked types of closed terms older than the open mark, kept from one declaration to
    /// the next.
    /// </summary>
    /// <remarks>
    /// <para>
    /// The term caches are emptied at every declaration, as Lean's are (its checker is new for
    /// each declaration), and the same loaded subterms (instance arguments, the statements of
    /// lemmas applied, the certificates of generated proofs) were inferred again in declaration
    /// after declaration: on <c>Init</c>, 1.9 million of 2.1 million inferences of such terms
    /// repeated one made in an earlier declaration, and those repeats were about 15% of the
    /// time spent checking.
    /// </para>
    /// <para>
    /// Sound because what <see cref="Infer"/> finds for a term with no free variable is a
    /// function of the term and the environment alone: the local context is not consulted, the
    /// declaration's universe parameters are checked once over its whole type and value before
    /// any inference (<see cref="CheckLevelParamsDeclared"/>) and not by inference, and the
    /// environment only grows, which leaves a type found in it a type. Only types found by
    /// checking are kept (one found by <see cref="InferOnly"/> certifies nothing), only once
    /// found, never a failure, and only when the term and its type are both older than the open
    /// mark, so that the per-declaration rollback never hands their ids out again; a rollback
    /// that cuts below an entry drops the kept caches (<see cref="ValidateKeptCaches"/>).
    /// </para>
    /// </remarks>
    private Dictionary<uint, ExprId> _keptTypes = [];
    private long _maxKeptTypeEntries;

    /// <summary>Inferences answered from <see cref="_keptTypes"/>.</summary>
    public long KeptTypeHits { get; private set; }

    /// <summary>
    /// The pairs of closed terms older than the open mark found definitionally equal, kept
    /// from one declaration to the next.
    /// </summary>
    /// <remarks>
    /// Only positive answers: a definitional equality that held in an environment holds in any
    /// larger one, since every rule that established it still applies, and two terms without
    /// free variables do not depend on the local context. A negative answer can become false
    /// when the environment grows and is never kept. The ids are protected as for
    /// <see cref="_keptTypes"/>. Keyed by both ids in their order, as the per-declaration
    /// cache is.
    /// </remarks>
    private Dictionary<ulong, bool> _keptEqualities = [];
    private long _maxKeptEqualityEntries;

    /// <summary>Equalities answered from <see cref="_keptEqualities"/>.</summary>
    public long KeptEqualityHits { get; private set; }

    /// <summary>
    /// The arena epoch at which the kept caches were last validated, and one past the largest
    /// id any of their entries holds.
    /// </summary>
    private int _keptEpoch;
    private uint _keptTop;

    /// <summary>
    /// Drops <see cref="_constTypeCache"/>, <see cref="_keptTypes"/> and
    /// <see cref="_keptEqualities"/> if a rollback since the last call discarded an id one of
    /// their entries holds (<see cref="ExprArena.IsLive"/>). The per-declaration rollback never
    /// does, since only terms older than the open mark are entered.
    /// </summary>
    private void ValidateKeptCaches()
    {
        if (_a.Epoch == _keptEpoch) return;
        if (_keptTop > 0 && !_a.IsLive(new ExprId(_keptTop - 1), _keptEpoch))
            DropKeptCaches();

        _keptEpoch = _a.Epoch;
    }

    /// <summary>
    /// Empties the caches kept from one declaration to the next. Called when a rollback takes
    /// an id they hold, and when a constant is withdrawn from the environment: what they hold
    /// is true of an environment that only grows.
    /// </summary>
    private void DropKeptCaches()
    {
        EmptyCache(ref _constTypeCache);
        EmptyCache(ref _keptTypes);
        EmptyCache(ref _keptEqualities);
        _keptTop = 0;
    }

    private void NoteKept(uint first, uint second)
    {
        if (_constTypeCache.Count + _keptTypes.Count + _keptEqualities.Count == 1) _keptTop = 0;
        _keptTop = Math.Max(_keptTop, Math.Max(first, second) + 1);
    }

    /// <summary>Whether a term can key a kept cache: older than the open mark and closed
    /// under the local context.</summary>
    private bool IsKeepable(ExprId e) => !_a.IsScratch(e) && !_a.HasFVar(e);

    private bool TryConstType(ExprId constant, out ExprId type)
    {
        ValidateKeptCaches();
        if (_constTypeCache.TryGetValue(constant.Value, out type))
        {
            ConstTypeCacheHits++;
            return true;
        }

        return false;
    }

    private bool RememberConstType(ExprId constant, ExprId type)
    {
        if (_a.IsScratch(constant) || _a.IsScratch(type)) return false;

        PrepareCacheInsert(ref _constTypeCache, ref _maxConstTypeCacheEntries);
        _constTypeCache[constant.Value] = type;
        NoteKept(constant.Value, type.Value);
        return true;
    }

    /// <summary>
    /// Whether the type of a term is worth keeping: a compound term older than the open mark
    /// and closed under the local context. The type of a constant, a sort or a literal is
    /// found at once, from the environment or the term itself, and keeping it would only cost
    /// memory and lookups.
    /// </summary>
    private bool IsKeepableForType(ExprId e)
        => _a.Kind(e) is ExprKind.App or ExprKind.Lam or ExprKind.ForallE or ExprKind.LetE or ExprKind.Proj
           && IsKeepable(e);

    private bool TryKeptType(ExprId e, out ExprId type)
    {
        type = default;
        if (!IsKeepableForType(e)) return false;
        ValidateKeptCaches();
        if (!_keptTypes.TryGetValue(e.Value, out type)) return false;
        KeptTypeHits++;
        return true;
    }

    private void RememberKeptType(ExprId e, ExprId type)
    {
        if (!IsKeepableForType(e) || _a.IsScratch(type)) return;
        ValidateKeptCaches();
        PrepareCacheInsert(ref _keptTypes, ref _maxKeptTypeEntries);
        _keptTypes[e.Value] = type;
        NoteKept(e.Value, type.Value);
    }

    private static ulong EqualityKey(ExprId x, ExprId y) => ((ulong)x.Value << 32) | y.Value;

    private bool IsKeptEquality(ExprId x, ExprId y)
    {
        if (!IsKeepable(x) || !IsKeepable(y)) return false;
        ValidateKeptCaches();
        if (!_keptEqualities.ContainsKey(EqualityKey(x, y))) return false;
        KeptEqualityHits++;
        return true;
    }

    private void RememberKeptEquality(ExprId x, ExprId y)
    {
        if (!IsKeepable(x) || !IsKeepable(y)) return;
        ValidateKeptCaches();
        PrepareCacheInsert(ref _keptEqualities, ref _maxKeptEqualityEntries);
        _keptEqualities[EqualityKey(x, y)] = true;
        NoteKept(x.Value, y.Value);
    }

    /// <summary>
    /// The type of a constant instance <c>c.{us}</c>: <paramref name="c"/>'s type with its
    /// universe parameters replaced by the instance's universe arguments.
    /// </summary>
    /// <remarks>
    /// <para>
    /// Answered from <see cref="_constTypeCache"/> when the instance and its type are older than
    /// the open mark, and otherwise from <see cref="_scratchConstTypes"/>, which holds the rest
    /// for the declaration being checked and is emptied with the other term caches before the
    /// rollback that hands their ids out again (<see cref="DiscardAllTermCaches"/>). Both are
    /// sound for the reason given on <see cref="_constTypeCache"/>: the type of an instance is a
    /// function of the instance alone.
    /// </para>
    /// <para>
    /// Projection from a proof uses this for the whole constructor type to check dependencies.
    /// Other projections instantiate just the selected field's domain in <see cref="InferProj"/>.
    /// </para>
    /// </remarks>
    private ExprId ConstInstanceType(ConstantInfo c, ExprId constant)
    {
        if (c.LevelParams.Length == 0) return c.Type;
        if (TryConstType(constant, out ExprId known)) return known;
        if (_scratchConstTypes.TryGetValue(constant.Value, out known))
        {
            ConstTypeCacheHits++;
            return known;
        }

        ExprId instantiated = InstantiateLevelsIn(c.Type, c.LevelParams, _a.ConstLevels(constant));
        if (!RememberConstType(constant, instantiated))
        {
            PrepareCacheInsert(ref _scratchConstTypes, ref _maxConstTypeCacheEntries);
            _scratchConstTypes[constant.Value] = instantiated;
        }

        return instantiated;
    }

    /// <summary>
    /// The instance types of <see cref="ConstInstanceType"/> that involve a term made since the
    /// open mark. Emptied with the other term caches.
    /// </summary>
    private Dictionary<uint, ExprId> _scratchConstTypes = [];

    // ---- inference -------------------------------------------------------

    /// <summary>Infers the type of a term, checking that the term is well typed.</summary>
    public ExprId Infer(ExprId e)
    {
        if (_runIdle) EndRun();
        if (UseValueChecker && _classicDepth == 0)
        {
            ValueChecker vc = GetDirectValueChecker();
            long prevFuel = vc.FuelBurned;
            long prevPi = vc.ProofIrrelevanceChecks;
            long prevShc = vc.SameHeadArgumentChecks;
            long prevShe = vc.SameHeadArgumentsEqual;
            long prevSha = vc.SameHeadArgumentsAbandoned;
            long prevPnc = vc.ProofArgumentsNotCompared;
            ValueCheckerDirectCalls++;
            if (!_isFork) _threadValueCheckerOps++;
            try
            {
                return vc.DirectInfer(
                    e,
                    visibleBelow: _visibleBelow,
                    builtinsMask: BuiltinsMaskAsOf(_visibleBelow),
                    checkState: _checkState,
                    readableState: _readableState,
                    cancellation: _cancellation,
                    resourceBudget: _resourceBudget,
                    nat: _nat,
                    str: _str,
                    natName: NatName,
                    stringName: StringName,
                    ref _fuel);
            }
            finally
            {
                _valueTraverseSteps = vc.TraverseStepsThisDeclaration;
                _lastUsedValueChecker = true;
                FuelBurned += vc.FuelBurned - prevFuel;
                ProofIrrelevanceChecks += vc.ProofIrrelevanceChecks - prevPi;
                SameHeadArgumentChecks += vc.SameHeadArgumentChecks - prevShc;
                SameHeadArgumentsEqual += vc.SameHeadArgumentsEqual - prevShe;
                SameHeadArgumentsAbandoned += vc.SameHeadArgumentsAbandoned - prevSha;
                ProofArgumentsNotCompared += vc.ProofArgumentsNotCompared - prevPnc;
            }
        }

        if (_inferCache.TryGetValue(e.Value, out ExprId cached))
        {
            InferCacheHits++;
            return cached;
        }

        if (TryKeptType(e, out ExprId kept)) return kept;

        _classicDepth++;
        try
        {
            if (UseInferOnly && _verifiedTerms.Contains(e.Value))
            {
                ExprId verified = InferOnly(e);
                PrepareCacheInsert(ref _inferCache, ref _maxInferCacheEntries);
                _inferCache[e.Value] = verified;
                RememberKeptType(e, verified);
                return verified;
            }

            InferCacheMisses++;
            ExprId result = InferCore(e, inferOnly: false);
            PrepareCacheInsert(ref _inferCache, ref _maxInferCacheEntries);
            _inferCache[e.Value] = result;
            RememberKeptType(e, result);
            return result;
        }
        finally { _classicDepth--; }
    }

    /// <summary>
    /// Infers the type of a term without checking it: Lean's <c>infer_type</c>, that is
    /// <c>infer_type_core(e, infer_only = true)</c>.
    /// </summary>
    /// <remarks>
    /// <para>
    /// Arguments are not compared with the domains they are passed to, the domains of lambdas
    /// and the type and value of a <c>let</c> are not checked. The contract is Lean's: if the
    /// term is well typed, the type returned is its type. It is used where Lean uses it, inside
    /// reduction and definitional equality (proof irrelevance, eta, structure eta, unit-like
    /// types, <see cref="IsProp"/>, the K rule and structure eta on a major premise), whose
    /// terms come from terms already checked. The type and value of every declaration are
    /// still checked in full with <see cref="Infer"/>.
    /// </para>
    /// <para>
    /// Both modes run <see cref="InferCore"/>, which builds the same type in both and differs
    /// only in the checks it makes, so a type found by checking is also the answer here and is
    /// taken from the checking cache. The converse does not hold: a type found here certifies
    /// nothing, so it has its own cache, as in Lean (<c>m_infer_type[2]</c>), and checking never
    /// reads it.
    /// </para>
    /// </remarks>
    private ExprId InferOnly(ExprId e)
    {
        if (!UseInferOnly) return Infer(e);

        if (_inferCache.TryGetValue(e.Value, out ExprId cached)
            || _inferOnlyCache.TryGetValue(e.Value, out cached))
        {
            InferOnlyCacheHits++;
            return cached;
        }

        if (TryKeptType(e, out cached)) return cached;

        InferOnlyCacheMisses++;
        ExprId result = InferCore(e, inferOnly: true);
        PrepareCacheInsert(ref _inferOnlyCache, ref _maxInferOnlyCacheEntries);
        _inferOnlyCache[e.Value] = result;
        return result;
    }

    private ExprId Infer(ExprId e, bool inferOnly) => inferOnly ? InferOnly(e) : Infer(e);

    /// <summary>
    /// Whether inference inside reduction and definitional equality skips the checks, as
    /// Lean's does. On by default; off (<c>DIESIS_INFERONLY=0</c>) checks there too, which is
    /// what Diesis did before, so the two can be compared inside one binary.
    /// </summary>
    public bool UseInferOnly { get; set; } = true;

    private Dictionary<uint, ExprId> _inferOnlyCache = [];
    private long _maxInferOnlyCacheEntries;

    /// <inheritdoc cref="WhnfCacheHits"/>
    public long InferOnlyCacheHits { get; private set; }

    /// <inheritdoc cref="WhnfCacheHits"/>
    public long InferOnlyCacheMisses { get; private set; }

    /// <summary>
    /// Compares an argument's type with the domain it is passed to. An argument of the form
    /// <c>eagerReduce _ _</c> switches on eager arithmetic for the duration.
    /// </summary>
    private bool ArgumentTypeMatches(ExprId argument, ExprId actual, ExprId expected)
    {
        if (EagerReduce.IsAnonymous || _eagerReduce
            || !IsConstant(SpineHead(argument, out int argCount), EagerReduce) || argCount != 2)
            return IsDefEq(actual, expected);

        _eagerReduce = true;
        try { return IsDefEq(actual, expected); }
        finally { _eagerReduce = false; }
    }

    private ExprId InferCore(ExprId e, bool inferOnly)
    {
        InferCoreCalls++;
        Burn();

        switch (_a.Kind(e))
        {
            case ExprKind.BVar:
                throw new TypeCheckException(
                    $"Loose bound variable #{_a.BVarIndex(e)} reached inference; the term is not closed.");

            case ExprKind.MVar:
                throw new TypeCheckException("A metavariable reached the kernel.");

            case ExprKind.FVar:
                return LocalType(_a.FVarId(e));

            case ExprKind.Sort:
                return _a.Sort(_lv.Succ(_a.SortLevel(e)));

            case ExprKind.Const:
            {
                NameId name = _a.ConstName(e);
                ConstantInfo c = FindConstant(name)
                    ?? throw new TypeCheckException($"Unknown constant #{name.Value}.");

                ReadOnlySpan<LevelId> us = _a.ConstLevels(e);
                if (us.Length != c.LevelParams.Length)
                    throw new TypeCheckException(
                        $"Constant #{name.Value} takes {c.LevelParams.Length} universe parameters, given {us.Length}.");

                return ConstInstanceType(c, e);
            }

            case ExprKind.App:
                return InferApp(e, inferOnly);

            case ExprKind.Lam:
            {
                // The whole lambda telescope at once. Taken one binder at a time — infer the
                // body, abstract the free variable, wrap a forall, and recurse outwards — the
                // accumulated body type is re-traversed once per binder, which is quadratic in
                // the nesting depth. Measured over the corpus, abstraction was 27.4 billion of
                // the 30 billion traversal steps, and 92% of that sat in a single deeply nested
                // proof.
                var names = new List<NameId>();
                var rawDomains = new List<ExprId>();
                var domains = new List<ExprId>();
                var infos = new List<BinderInfo>();
                var fvars = new List<uint>();

                // Each domain is instantiated with the variables collected so far, and the body
                // exactly once at the end. Instantiating the whole remaining body at every
                // binder — which is what one-at-a-time does — re-traverses it once per binder
                // and is quadratic in depth, the same defect as abstracting one at a time.
                var locals = new List<ExprId>();

                // The binders are left when the body's type has been abstracted, on every way
                // out: a variable must not stay the innermost one after its binder is closed.
                uint outerScope = _scopeTop;
                ExprId result;
                Span<uint> ids;
                bool strictlyIncreasing = true;
                try
                {
                    ExprId cur = e;
                    while (_a.Kind(cur) == ExprKind.Lam)
                    {
                        ExprId rawDom = _a.BindingDomain(cur);
                        ExprId dom = InstantiateRev(rawDom, locals);
                        if (!inferOnly) EnsureSort(dom);

                        ExprId local = PushScoped(dom);
                        uint fvarId = _a.FVarId(local);
                        if (fvars.Count > 0 && fvarId <= fvars[^1]) strictlyIncreasing = false;
                        names.Add(_a.BinderName(cur));
                        rawDomains.Add(rawDom);
                        domains.Add(dom);
                        infos.Add(_a.Binder(cur));
                        fvars.Add(fvarId);
                        locals.Add(local);

                        cur = _a.BindingBody(cur);
                    }

                    ids = CollectionsMarshal.AsSpan(fvars);
                    result = Subst.Abstract(_a, Infer(InstantiateRev(cur, locals), inferOnly), ids);
                }
                finally { _scopeTop = outerScope; }

                // Each domain was instantiated with the free variables of the binders outside
                // it, so it is abstracted against exactly that prefix. When the allocated ids
                // strictly increase and the raw domain neither shifts any loose bvar past `i`
                // nor already mentions any id in `ids[..i]`, Abstract(InstantiateRev(rawDom))
                // is identically `rawDom`, avoiding the abstraction traversal altogether.
                uint minId = ids.Length > 0 ? ids[0] : 0;
                for (int i = names.Count - 1; i >= 0; i--)
                {
                    ExprId dom;
                    if (i == 0)
                    {
                        dom = domains[0];
                    }
                    else
                    {
                        ExprId rawDom = rawDomains[i];
                        dom = strictlyIncreasing
                              && _a.LooseBVars(rawDom) <= (uint)i
                              && (!_a.HasFVar(rawDom) || _a.MaxFVarPlus1(rawDom) <= minId)
                            ? rawDom
                            : Subst.Abstract(_a, domains[i], ids[..i]);
                    }
                    result = _a.Forall(names[i], dom, result, infos[i]);
                }

                return result;
            }

            case ExprKind.ForallE:
            {
                // The whole pi telescope, for the same reason as the lambda case: instantiating
                // the remaining body at every binder re-traverses it once per binder. Domains
                // are instantiated individually — they are small — and the body once at the end.
                var levels = new List<LevelId>();
                var locals = new List<ExprId>();

                uint outerScope = _scopeTop;
                LevelId level;
                try
                {
                    ExprId cur = e;
                    while (_a.Kind(cur) == ExprKind.ForallE)
                    {
                        ExprId dom = InstantiateRev(_a.BindingDomain(cur), locals);
                        levels.Add(EnsureSort(dom, inferOnly));
                        locals.Add(PushScoped(dom));
                        cur = _a.BindingBody(cur);
                    }

                    level = EnsureSort(InstantiateRev(cur, locals), inferOnly);
                }
                finally { _scopeTop = outerScope; }

                // imax is what makes Prop impredicative: a forall landing in Prop stays in
                // Prop no matter how large its domain. Folded outwards so the nesting matches
                // the one-at-a-time version exactly.
                for (int i = levels.Count - 1; i >= 0; i--)
                    level = _lv.IMax(levels[i], level);

                return _a.Sort(level);
            }

            case ExprKind.LetE:
            {
                if (_a.Kind(_a.LetBody(e)) != ExprKind.LetE)
                {
                    ExprId val = _a.LetValue(e);
                    if (!inferOnly)
                    {
                        ExprId type = _a.LetType(e);
                        EnsureSort(type);
                        CheckTermAgainstBareType(val, type, "A let binding's value does not match its declared type.");
                    }

                    return Infer(Subst.Instantiate1(_a, _a.LetBody(e), val), inferOnly);
                }

                var vals = new List<ExprId>();
                ExprId cur = e;
                while (_a.Kind(cur) == ExprKind.LetE)
                {
                    ExprId val = InstantiateRev(_a.LetValue(cur), vals);
                    if (!inferOnly)
                    {
                        ExprId type = InstantiateRev(_a.LetType(cur), vals);
                        EnsureSort(type);
                        CheckTermAgainstBareType(val, type, "A let binding's value does not match its declared type.");
                    }
                    vals.Add(val);
                    cur = _a.LetBody(cur);
                }

                return Infer(InstantiateRev(cur, vals), inferOnly);
            }

            case ExprKind.Lit:
            {
                LiteralValue lit = _a.Literal(e);
                NameId name = lit.Kind == LiteralKind.Nat ? NatName : StringName;
                if (name.IsAnonymous || !_env.Contains(name))
                    throw new TypeCheckException(lit.Kind == LiteralKind.Nat
                        ? "A numeral has a type only once Nat has been admitted as the built-in."
                        : "A string literal has a type only once Nat, Char.ofNat and String.ofList have been admitted as the built-ins.");
                return _a.Const(name, ReadOnlySpan<LevelId>.Empty);
            }

            case ExprKind.Proj:
                return InferProj(e, inferOnly);

            default:
                throw new TypeCheckException($"Cannot infer the type of kind {_a.Kind(e)}.");
        }
    }

    /// <summary>The types of literals, anonymous until they have been admitted as the built-ins.</summary>
    private NameId NatName { get; set; } = NameId.Anonymous;
    private NameId StringName { get; set; } = NameId.Anonymous;

    /// <summary>Infers a term's type and requires it to be a universe, returning that universe.</summary>
    private LevelId EnsureSort(ExprId e, bool inferOnly = false)
    {
        ExprId type = Whnf(Infer(e, inferOnly));
        if (_a.Kind(type) != ExprKind.Sort)
            throw new TypeCheckException("Expected a type.");
        return _a.SortLevel(type);
    }

    // ---- definitional equality -------------------------------------------

#if DIESIS_V5
    /// <summary>
    /// Whether two terms asked about from outside a declaration are one term up to the names and
    /// annotations of their binders, which neither typing nor reduction reads.
    /// </summary>
    /// <remarks>
    /// The driver asks this of a recursor type that an export annotates differently. Evaluating
    /// both terms would need the checker kept for outside questions, whose tables cost more to
    /// set up than every such comparison of a library. The walk counts no steps, so a caller
    /// that bounds or watches the steps gets the evaluation it always got.
    /// </remarks>
    private bool SameButForAnnotations(ExprId x, ExprId y)
        => _resourceBudget is null && (_cancellation is null || AdmitsAhead) && FuelPerDeclaration == NoLimit
           && MaxTraverseStepsPerDeclaration == NoLimit
           && _a.StructurallyEqualMatch(x, y) != ExprArena.StructuralMatch.Different;

#endif
    /// <summary>Decides definitional equality, as far as the algorithm is able.</summary>
    /// <remarks>
    /// Sound but incomplete, and not transitive. This is not a shortcoming of the
    /// implementation: typechecking in Lean is undecidable, reduction is not Church-Rosser,
    /// and strong normalization is false. The conformance target is behavioural.
    /// </remarks>
    public bool IsDefEq(ExprId x, ExprId y)
    {
        if (_runIdle) EndRun();
        if (UseValueChecker && _classicDepth == 0)
        {
#if DIESIS_V5
            if (SameButForAnnotations(x, y)) return true;
#endif
            ValueChecker vc = GetDirectValueChecker();
            long prevFuel = vc.FuelBurned;
            long prevPi = vc.ProofIrrelevanceChecks;
            long prevShc = vc.SameHeadArgumentChecks;
            long prevShe = vc.SameHeadArgumentsEqual;
            long prevSha = vc.SameHeadArgumentsAbandoned;
            long prevPnc = vc.ProofArgumentsNotCompared;
            ValueCheckerDirectCalls++;
            if (!_isFork) _threadValueCheckerOps++;
            try
            {
                return vc.DirectIsDefEq(
                    x,
                    y,
                    visibleBelow: _visibleBelow,
                    builtinsMask: BuiltinsMaskAsOf(_visibleBelow),
                    checkState: _checkState,
                    readableState: _readableState,
                    cancellation: _cancellation,
                    resourceBudget: _resourceBudget,
                    nat: _nat,
                    str: _str,
                    natName: NatName,
                    stringName: StringName,
                    ref _fuel);
            }
            finally
            {
                _valueTraverseSteps = vc.TraverseStepsThisDeclaration;
                _lastUsedValueChecker = true;
                FuelBurned += vc.FuelBurned - prevFuel;
                ProofIrrelevanceChecks += vc.ProofIrrelevanceChecks - prevPi;
                SameHeadArgumentChecks += vc.SameHeadArgumentChecks - prevShc;
                SameHeadArgumentsEqual += vc.SameHeadArgumentsEqual - prevShe;
                SameHeadArgumentsAbandoned += vc.SameHeadArgumentsAbandoned - prevSha;
                ProofArgumentsNotCompared += vc.ProofArgumentsNotCompared - prevPnc;
            }
        }

        // Hash-consing makes this a complete test for structural alpha-equality, and it fires
        // constantly on real terms.
        if (x == y) return true;

        // Both answers are cached. A negative is as final as a positive here, because
        // IsDefEqCore applies every rule it has before returning, and a negative answers only
        // until the environment grows. Lean's kernel caches only positive answers here;
        // a cached negative can only repeat an answer this kernel has already given. Caching only positives was measured and changed nothing while costing about
        // a sixth of throughput.
        var key = (x.Value, y.Value);
        // A negative answer is kept only for the mode it was found in: eager arithmetic
        // decides some comparisons differently, so a negative from one mode says nothing
        // about the other. Negatives found in eager mode, which is rare, are not kept.
        if (_defEqCache.TryGetValue(key, out int found)
            && (found == 0 || (found == _declaration && !_eagerReduce)))
        {
            DefEqCacheHits++;
            return found == 0;
        }

        if (IsKeptEquality(x, y)) return true;

        DefEqCacheMisses++;

        _classicDepth++;
        bool result;
        try
        {
            result = IsDefEqCore(x, y);
        }
        finally { _classicDepth--; }
        if (result || !_eagerReduce)
        {
            PrepareCacheInsert(ref _defEqCache, ref _maxDefEqCacheEntries);
            _defEqCache[key] = result ? 0 : _declaration;
        }

        if (result) RememberKeptEquality(x, y);
        return result;
    }

    private bool IsDefEqCore(ExprId x, ExprId y)
    {
        IsDefEqCoreCalls++;
        Burn();

        _defEqDepth++;
        if (_defEqDepth > MaxDefEqDepthSeen) MaxDefEqDepthSeen = _defEqDepth;

        try
        {
            return IsDefEqBody(x, y);
        }
        finally { _defEqDepth--; }
    }

    private int _defEqDepth;

    /// <summary>The deepest <see cref="IsDefEq"/> nesting reached so far, for reporting.</summary>
    public int MaxDefEqDepthSeen { get; private set; }

    /// <summary>
    /// Bytes allocated inside each top-level step of <see cref="AddDeclaration"/>.
    /// </summary>
    /// <remarks>
    /// These four are siblings, not nested, so they partition a declaration's allocation without
    /// double counting. Measured because the run allocates 156 GB against an arena that retains
    /// 130 MB, and four separate guesses about the cause were each implemented and each measured
    /// as no change. Reading a thread-local counter twice per declaration is free at this scale.
    /// </remarks>
    public long AllocEnsureSort { get; private set; }

    /// <inheritdoc cref="AllocEnsureSort"/>
    public long AllocInfer { get; private set; }

    /// <inheritdoc cref="AllocEnsureSort"/>
    public long AllocIsDefEq { get; private set; }

    /// <inheritdoc cref="AllocEnsureSort"/>
    public long AllocHeight { get; private set; }

    /// <summary>
    /// Instantiates a term's outermost bound variables with the given locals, innermost last.
    /// </summary>
    /// <remarks>
    /// Reversed on the way in: under <c>n</c> binders the innermost is bound variable 0, and it
    /// was introduced by the last local collected. Returns the term untouched when there is
    /// nothing to instantiate, which is the common case at the head of a telescope.
    /// </remarks>
    private ExprId InstantiateRev(ExprId e, List<ExprId> locals)
    {
        if (locals.Count == 0) return e;

        // Closed: no variable is replaced, so the order of the arguments is immaterial and they
        // are not copied into reverse order first. Across a telescope that copy is quadratic.
        if (_a.LooseBVars(e) == 0) return Subst.Instantiate(_a, e, CollectionsMarshal.AsSpan(locals));

        _revArgs.Clear();
        for (int i = locals.Count - 1; i >= 0; i--) _revArgs.Add(locals[i]);
        return Subst.Instantiate(_a, e, CollectionsMarshal.AsSpan(_revArgs));
    }

    private List<ExprId> _revArgs = [];
    /// <summary>
    /// Two lambdas or two foralls: the whole telescope of binders of that kind at once, as
    /// Lean's <c>is_def_eq_binding</c>.
    /// </summary>
    /// <remarks>
    /// Each pair of domains is compared under the variables of the binders outside it, and the
    /// bodies once at the end. Until December 2026 this took one binder at a time and
    /// instantiated both whole remaining bodies at each, which walks a telescope of depth
    /// <i>n</i> about <i>n</i> times. The questions asked are the same: a domain that is the
    /// same term on both sides is equal under any instantiation, which is why it is skipped,
    /// and once the remaining terms are the same term so are their instantiations.
    /// </remarks>
    private bool IsDefEqBinder(ExprId x, ExprId y)
    {
        ExprKind kind = _a.Kind(x);
        var locals = new List<ExprId>();
        uint outerScope = _scopeTop;
        try
        {
            do
            {
                if (x == y) return true;

                ExprId dx = _a.BindingDomain(x), dy = _a.BindingDomain(y);
                ExprId local = InstantiateRev(dx, locals);
                if (dx != dy && !IsDefEq(local, InstantiateRev(dy, locals))) return false;

                locals.Add(PushScoped(local));
                x = _a.BindingBody(x);
                y = _a.BindingBody(y);
            }
            while (_a.Kind(x) == kind && _a.Kind(y) == kind);

            return x == y || IsDefEq(InstantiateRev(x, locals), InstantiateRev(y, locals));
        }
        finally { _scopeTop = outerScope; }
    }

    private bool TryEtaExpand(ExprId e, out ExprId result)
    {
        result = default;

        ExprId type;
        try { type = Whnf(InferOnly(e)); }
        catch (TypeCheckException) { return false; }

        if (_a.Kind(type) != ExprKind.ForallE) return false;

        // fun x => e x
        ExprId lifted = Subst.Lift(_a, e, 1);
        result = _a.Lam(_a.BinderName(type), _a.BindingDomain(type),
            _a.App(lifted, _a.BVar(0)), _a.Binder(type));
        return true;
    }

    private static bool LiteralsEqual(LiteralValue a, LiteralValue b)
    {
        if (a.Kind != b.Kind) return false;
        return a.Kind == LiteralKind.Str
            ? string.Equals(a.Str, b.Str, StringComparison.Ordinal)
            : a.AsBigInteger() == b.AsBigInteger();
    }

    private bool IsProp(ExprId type)
    {
        if (UseInferOnly && TryIsVisiblyProp(type, out bool visibleProp))
            return visibleProp;

        try
        {
            ExprId sort = Whnf(InferOnly(type));
            return _a.Kind(sort) == ExprKind.Sort && _lv.IsZero(_lv.Normalize(_a.SortLevel(sort), _levelStep));
        }
        catch (TypeCheckException) { return false; }
    }

    private bool LevelsEquiv(ReadOnlySpan<LevelId> a, ReadOnlySpan<LevelId> b)
    {
        if (a.Length != b.Length) return false;
        for (int i = 0; i < a.Length; i++)
            if (!_lv.Equiv(a[i], b[i], _levelStep)) return false;
        return true;
    }

    // ---- admission -------------------------------------------------------

    /// <summary>
    /// Checks a declaration and admits it to the environment.
    /// </summary>
    /// <remarks>
    /// The only way anything enters the environment. It re-checks from scratch and never
    /// trusts its caller, including the export reader.
    /// </remarks>
    private ValueChecker? _valueChecker;

    /// <summary>
    /// Whether ordinary declarations (axioms, definitions, theorems, opaques) and registered
    /// parallel checks run through the interned value kernel (<see cref="ValueChecker"/>).
    /// </summary>
    public bool UseValueChecker { get; set; } = true;

    /// <summary>
    /// Session retention budget (in interned values) for <see cref="ValueChecker"/> before
    /// resetting its session in O(1). A cache sizing policy, not a checking ceiling.
    /// </summary>
    public int ValueSessionBudget { get; set; } = ValueChecker.DefaultSessionValueBudget;

    /// <summary>
    /// Optional value-store capacity bound for tests exercising out-of-budget store exhaustion.
    /// Zero means <see cref="ValueStore.DefaultMaxValues"/>.
    /// </summary>
    internal int ValueStoreMaxValuesForTesting { get; set; }

    /// <summary>
    /// Whether closed ground Boolean comparisons (<c>t = Bool.true</c> / <c>Bool.false</c>)
    /// dispatch to the call-by-name Krivine closure stack machine. Exposed internally so every
    /// reflection test exercises both this path and the pure value-store scratch-compaction path.
    /// </summary>
    internal bool UseClosedBoolMachine { get; set; } = true;

    internal ValueChecker? ValueCheckerForTesting => _valueChecker;

#if DIESIS_V5
    // A file of more terms than this keeps each of its forks busy for whole sessions of values.
    // Their tables start at the size of one, where those of a short round start small and grow.
    internal const int TermsOfLongRounds = 1 << 20;

    /// <summary>
    /// How many values the store of a fork over a large file makes room for at its start. Zero is
    /// the size of its session, up to a million. A matter of cost and no limit: a store grows.
    /// </summary>
    public int ValueRoom { get; set; }

    /// <summary>The most values a store makes room for at once.</summary>
    /// <remarks>
    /// On all of Mathlib with eight threads, room for twice as many saves 0.8% of the instructions,
    /// but takes 2.5 GB more, and the time for touching that is more than the instructions give back.
    /// </remarks>
    public const int MostValueRoom = 1 << 22;

    /// <summary>What a store reserves for each value of its room, in bytes.</summary>
    public const int BytesReservedForValue = ValueStore.BytesReservedForValue;

    /// <summary>The terms a fork's run may keep unless its session lasts longer (<see cref="ForkRunTerms"/>).</summary>
    public const int DefaultForkRunTerms = 7 << 20;

    /// <summary>
    /// Whether the rounds to come are the short ones before the last. A worker clears its table of
    /// values after each round, all of it, so the tables stay small until the last round begins.
    /// </summary>
    public bool ShortRounds { get; set; }

    private int ValuesToMakeRoomFor
        => _isFork && !ShortRounds && _a.LoadedNodes.Length > TermsOfLongRounds ? ValueSessionBudget : 0;
#endif

#if DIESIS_V5
    // Called with the room before it is made, to test what follows when there is not enough memory.
    internal Action<int>? MakingRoomForTesting { get; set; }

    private ValueChecker NewValueChecker()
    {
        if (ValueRoom != 0 && ValuesToMakeRoomFor != 0)
        {
            try
            {
                MakingRoomForTesting?.Invoke(ValueRoom);
                return Make(ValueRoom);
            }
            catch (OutOfMemoryException)
            {
                // Sessions of the default length need no such room, and nothing was checked yet.
                ValueRoom = 0;
                ForkRunTerms = Math.Min(ForkRunTerms, DefaultForkRunTerms);
                ValueSessionBudget = Math.Min(ValueSessionBudget, DefaultForkRunTerms / 8);
            }
        }
        return Make(0);

        ValueChecker Make(int room) => new(this, _env, _a, _lv, maxValues: ValueStoreMaxValuesForTesting,
            sessionValues: ValuesToMakeRoomFor, valueRoom: room);
    }
#endif

    private ValueChecker GetValueChecker()
    {
#if DIESIS_V5
        // The budget is read after the checker is made, which may have to lower it.
        ValueChecker checker = _valueChecker ??= NewValueChecker();
#else
        ValueChecker checker = _valueChecker ??= new ValueChecker(this, _env, _a, _lv, maxValues: ValueStoreMaxValuesForTesting);
#endif
        checker.SessionValueBudget = ValueSessionBudget;
        checker.UseClosedBoolMachine = UseClosedBoolMachine;
        return checker;
    }

#if DIESIS_V5
    // Whnf, Infer and IsDefEq asked of this checker from outside a declaration evaluate with
    // the caller's local context, so they cannot share values with the declarations checked
    // in order. Their sessions live in a checker of their own: the run of declarations is
    // then not discarded each time the admission of a family, or its caller, asks one such
    // question. A fork keeps the one checker whose store the next round inherits.
    private ValueChecker? _directChecker;

    private ValueChecker GetDirectValueChecker()
    {
        if (_isFork || ValueSessionBudget <= 0) return GetValueChecker();
        if (_directChecker is null)
            // Its sessions are short, so its store starts as small as a fork's.
            _directChecker = new ValueChecker(this, _env, _a, _lv, maxValues: ValueStoreMaxValuesForTesting, compact: true)
            {
                SessionValueBudget = ValueSessionBudget,
                UseClosedBoolMachine = UseClosedBoolMachine,
            };
        else
        {
            _directChecker.SessionValueBudget = ValueSessionBudget;
            _directChecker.UseClosedBoolMachine = UseClosedBoolMachine;
        }
        return _directChecker;
    }
#else
    private ValueChecker GetDirectValueChecker() => GetValueChecker();
#endif

    /// <summary>
    /// Evaluates a closed arena expression <paramref name="expr"/> to weak head normal form using
    /// the call-by-name Krivine closure stack machine (<see cref="Whnf"/>) and reports whether its
    /// WHNF is <paramref name="targetConst"/>. Discards all classic term caches before returning;
    /// the caller owns the surrounding <see cref="ExprArena.ArenaMark"/> rollback.
    /// </summary>
    internal bool TryWhnfClosedIsConst(
        ExprId expr,
        NameId targetConst,
        int visibleBelow,
        ref long fuel,
        ref long fuelBurned,
        ref long traverseSteps,
        long earlyDeadline,
        ref long earlyStepsSpent,
        bool eagerReduce,
        out bool absentRead,
        out bool earlyAbandoned)
    {
        long prevFuel = _fuel;
        long prevFuelBurned = FuelBurned;
        long prevTraverseBase = _traverseBase;
        long prevEarlyDeadline = _earlyDeadline;
        long prevEarlyStepsSpent = _earlyStepsSpent;
        bool prevEagerReduce = _eagerReduce;
        bool prevAbsentRead = _absentRead;
        int prevVisibleBelow = _visibleBelow;
        int localsAtEntry = _fvarTypes.Count;
        uint scopeAtEntry = _scopeTop;
        long substBefore = Subst.TraverseSteps;

        _fuel = fuel;
        _traverseBase = substBefore - traverseSteps;
        _earlyDeadline = earlyDeadline == long.MaxValue
            ? long.MaxValue
            : prevFuelBurned + Math.Max(0, earlyDeadline - fuelBurned);
        _earlyStepsSpent = earlyStepsSpent;
        _eagerReduce = eagerReduce;
        _absentRead = false;
        _visibleBelow = visibleBelow;
        earlyAbandoned = false;
        _classicDepth++;

        try
        {
            ExprId result = Whnf(expr);
            return IsConstant(result, targetConst);
        }
        catch (EarlyComparisonAbandoned)
        {
            earlyAbandoned = true;
            return false;
        }
        finally
        {
            _classicDepth--;
            long deltaBurned = FuelBurned - prevFuelBurned;
            long deltaSubst = Subst.TraverseSteps - substBefore;
            fuel = _fuel;
            fuelBurned += deltaBurned;
            traverseSteps += deltaSubst + deltaBurned;
            earlyStepsSpent = _earlyStepsSpent;
            absentRead = _absentRead;

            // The caller rolls the arena back to its mark, so every memo that can name a term
            // made here goes. The local context does not: this call is made in the middle of
            // work that holds terms over the variables already in it (the comparison of a
            // stated recursor rule opens binders and compares their types through here), and
            // emptying it would hand their ids to the next binders opened, making two
            // different variables one. Only what this call added is taken back.
            DiscardTermCachesKeepingLocals();
            RestoreLocalContext(localsAtEntry, scopeAtEntry);

            _fuel = prevFuel;
            FuelBurned = prevFuelBurned;
            _traverseBase = prevTraverseBase;
            _earlyDeadline = prevEarlyDeadline;
            _earlyStepsSpent = prevEarlyStepsSpent;
            _eagerReduce = prevEagerReduce;
            _absentRead = prevAbsentRead;
            _visibleBelow = prevVisibleBelow;
        }
    }

    internal ExprId InstantiateLevelsForValueChecker(ExprId e, NameId[] ps, ReadOnlySpan<LevelId> args, ref long fuel)
    {
        long prevFuel = _fuel;
        _fuel = fuel;
        try
        {
            return InstantiateLevelsIn(e, ps, args);
        }
        finally
        {
            fuel = _fuel;
            _fuel = prevFuel;
        }
    }

    /// <summary>Checks a definition, a theorem, an opaque constant or an axiom and admits it.</summary>
    /// <remarks>
    /// No other kind is declared this way. An inductive type, a constructor and a recursor
    /// exist only as parts of a family that <see cref="AddInductiveFamily"/> has checked, and
    /// a quotient constant only at the type <see cref="AddQuot"/> requires of it: a bare
    /// constant of one of those kinds would be an assumption that no report of axioms names.
    /// </remarks>
    public ConstantInfo AddDeclaration(
        ConstantKind kind,
        NameId name,
        NameId[] levelParams,
        ExprId type,
        ExprId? value,
        ReducibilityKind reducibility = ReducibilityKind.Regular,
        uint? hintHeight = null)
    {
        if (kind is not (ConstantKind.Definition or ConstantKind.Theorem or ConstantKind.Opaque or ConstantKind.Axiom))
            throw new ArgumentOutOfRangeException(nameof(kind), kind,
                "Only definitions, theorems, opaque constants and axioms are declared this way.");
        return AddChecked(kind, name, levelParams, type, value, reducibility, hintHeight);
    }

#if DIESIS_V5
    // The definitions, theorems and opaque constants this checker has checked, by their type
    // and value. Auxiliary declarations often repeat an earlier one in all but the name, and
    // an export writes equal terms once, so the repeat states the very same two terms.
    //
    // What a check establishes is a judgment about the type, the value, the kind and the
    // universe parameters, in an environment that has only grown since. It does not depend on
    // the name being declared. So the earlier declaration's check is the check of the later
    // one. A withdrawal empties the table, so a name in it is still the constant that was
    // checked, and so is every constant that check read. Only a check that this checker has
    // finished enters a name. A constant admitted on a caller's word, registered for a later
    // check, or checked by another fork does not.
    //
    // A registered declaration is checked as of its place in the file. The later one's place
    // must come after the earlier one's: then it sees all the earlier check saw, with every
    // built-in that was trusted there. A repeat that is earlier in the file makes its own check.
    // Like any other check on a fork, the earlier one may have read constants another thread
    // was still checking. If one of them fails, the round fails, and with it both.
    //
    // Each entry is a name plus one, and zero where there is none. Beside it is which list of
    // universe parameters was checked, as an index into copies made then: the array a constant
    // holds is its caller's, who may change it later.
    private int[] _checkedNames = [];
    private int[] _checkedParams = [];
    private readonly List<NameId[]> _checkedLists = [[]];
    private readonly int[] _checkedListSlots = new int[64];
    private int _checkedNamesCount;
    // The largest id of a term behind an entry, and the arena's epoch up to which all are live.
    private uint _checkedTermsTop;
    private int _checkedTermsEpoch;
    private long _checkedTermsWithdrawals;
    private const int CheckedNamesAtFirst = 1024, CheckedNamesProbes = 16;

    // Where the forks of this checker, and it itself for registered declarations, keep what
    // they have checked for one another. Null when each keeps its own (see SharedChecks).
    private SharedChecks? _sharedChecks;

    /// <summary>
    /// Lets the forks made from here on answer a repeat by any fork's finished check of the
    /// same terms. The caller must check every scheduled declaration and confirm them together,
    /// or give up the whole check, as it must for what a fork reads.
    /// </summary>
    public void ShareFinishedChecks()
    {
        if (_isFork) throw new InvalidOperationException("A fork shares what its checker shares.");
        _sharedChecks ??= new SharedChecks();
    }

    /// <summary>Declarations admitted on the check of an earlier one with the same terms.</summary>
    internal long RepeatedDeclarations { get; private set; }

    /// <summary>
    /// The constant whose check is also the check of this declaration, if there is one.
    /// Otherwise <paramref name="place"/> is where the declaration goes once it is checked, or
    /// negative when it must not be entered. Under any limit each declaration makes its own
    /// check, and so it does once a stop was requested, which that check then finds.
    /// <paramref name="order"/> is the declaration's place in the file.
    /// </summary>
    [MethodImpl(NativeCode.Inline)]
    private ConstantInfo? FindCheckedTerms(
        ConstantKind kind, NameId[] levelParams, ExprId type, ExprId value, int order, out int place)
    {
        place = -1;
        if (!MayAnswerRepeats) return null;
        if (_checkedTermsEpoch != _a.Epoch || _checkedTermsWithdrawals != _env.Withdrawals || _checkedNames.Length == 0)
            KeepLiveCheckedTerms();

        // Most declarations are new, and most of those find their place empty.
        int at = CheckedTermsHome(type, value, _checkedNames.Length);
        if (_checkedNames[at] == 0)
        {
            place = at;
            return null;
        }
        at = CheckedTermsPlace(type, value, out ConstantInfo? known);
        // A different kind asks other questions, and other parameters declare other universes.
        if (known is not null && known.Order < order && known.Kind == kind
            && _checkedLists[_checkedParams[at]].AsSpan().SequenceEqual(levelParams))
            return known;
        place = at;
        return null;
    }

    private bool MayAnswerRepeats
        => _resourceBudget is null && _cancellation is not { Requested: true }
            && FuelPerDeclaration == NoLimit && MaxTraverseStepsPerDeclaration == NoLimit && _a.HasInternRoom;

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static int CheckedTermsHome(ExprId type, ExprId value, int length)
        => (int)(((((ulong)type.Value << 32) | value.Value) * 0x9E3779B97F4A7C15UL) >> 32) & (length - 1);

    /// <summary>
    /// The entry for these two terms, or else the empty place where one would go. Where many
    /// entries meet it is the place of another, and entering this one there forgets that one,
    /// which can only cost a check.
    /// </summary>
    private int CheckedTermsPlace(ExprId type, ExprId value, out ConstantInfo? known)
    {
        int[] names = _checkedNames;
        int mask = names.Length - 1;
        int at = CheckedTermsHome(type, value, names.Length);
        for (int probes = 1; ; probes++)
        {
            int entry = names[at];
            if (entry == 0) break;
            if (_env.Find(new NameId(entry - 1)) is { } found && found.Type == type && found.Value == value)
            {
                known = found;
                return at;
            }
            if (probes == CheckedNamesProbes) break;
            at = (at + 1) & mask;
        }
        known = null;
        return at;
    }

    /// <summary>
    /// Forgets the entries if a constant has been withdrawn, or if a rollback has discarded one
    /// of their terms, whose id may name another term now. The terms of an export are older
    /// than any mark the checker makes, so a rollback after a declaration usually leaves all.
    /// </summary>
    private void KeepLiveCheckedTerms()
    {
        if (_checkedNamesCount != 0 && (_checkedTermsWithdrawals != _env.Withdrawals
            || _checkedTermsTop >= (uint)_a.LiveBelow(_checkedTermsEpoch)))
            ForgetCheckedTerms();
        if (_checkedNames.Length == 0)
        {
            _checkedNames = new int[CheckedNamesAtFirst];
            _checkedParams = new int[CheckedNamesAtFirst];
        }
        _checkedTermsEpoch = _a.Epoch;
        _checkedTermsWithdrawals = _env.Withdrawals;
    }

    /// <summary>
    /// Forgets every entry. A check that threw does this too, whatever it threw: as with the
    /// value session, nothing found before it is carried past it.
    /// </summary>
    [MethodImpl(MethodImplOptions.NoInlining)]
    private void ForgetCheckedTerms()
    {
        if (_checkedNamesCount == 0) return;
        if (_checkedNames.Length == CheckedNamesAtFirst) Array.Clear(_checkedNames);
        else _checkedNames = [];
        _checkedNamesCount = 0;
        _checkedTermsTop = 0;
        _checkedLists.RemoveRange(1, _checkedLists.Count - 1);
        Array.Clear(_checkedListSlots);
    }

    // The copy of this list, which is an earlier one if that is where the last such list went.
    private int CheckedListOf(NameId[] levelParams)
    {
        if (levelParams.Length == 0) return 0;
        ref int slot = ref _checkedListSlots[(levelParams[0].Value + levelParams.Length) & 63];
        if (!_checkedLists[slot].AsSpan().SequenceEqual(levelParams))
        {
            slot = _checkedLists.Count;
            _checkedLists.Add([.. levelParams]);
        }
        return slot;
    }

    private void EnterCheckedTerms(int place, NameId name, NameId[] levelParams, ExprId type, ExprId value)
    {
        if ((uint)name.Value >= int.MaxValue) return;
        _checkedTermsTop = Math.Max(_checkedTermsTop, Math.Max(type.Value, value.Value));
        ref int entry = ref _checkedNames[place];
        bool added = entry == 0;
        entry = name.Value + 1;
        _checkedParams[place] = CheckedListOf(levelParams);
        if (added && ++_checkedNamesCount * 2 > _checkedNames.Length) GrowCheckedNames();
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private void GrowCheckedNames()
    {
        int[] old = _checkedNames, oldParams = _checkedParams;
        if (old.Length > Array.MaxLength / 4) return;
        // By four, since entering the names again costs more than the room.
        _checkedNames = LargePages.NewArray<int>(old.Length * 4);
        _checkedParams = LargePages.NewArray<int>(old.Length * 4);
        _checkedNamesCount = 0;
        for (int i = 0; i < old.Length; i++)
        {
            int entry = old[i];
            if (entry == 0 || _env.Find(new NameId(entry - 1)) is not { Value: { } value } info) continue;
            int place = CheckedTermsPlace(info.Type, value, out _);
            if (_checkedNames[place] == 0) _checkedNamesCount++;
            _checkedNames[place] = entry;
            _checkedParams[place] = oldParams[i];
        }
    }

#endif
    /// <summary>
    /// What <see cref="AddDeclaration"/> does, for the kinds it takes and for a quotient
    /// constant whose type <see cref="AddQuot"/> has compared with the one it must have.
    /// </summary>
    private ConstantInfo AddChecked(
        ConstantKind kind,
        NameId name,
        NameId[] levelParams,
        ExprId type,
        ExprId? value,
        ReducibilityKind reducibility = ReducibilityKind.Regular,
        uint? hintHeight = null)
    {
        ArgumentNullException.ThrowIfNull(levelParams);
        ResetFuel(FuelPerDeclaration);

        if (_env.Contains(name))
            throw new TypeCheckException($"Constant #{name.Value} is already declared.");
        RefuseFreeVariables(type, value);

        if (UseValueChecker
            && kind is ConstantKind.Axiom or ConstantKind.Definition or ConstantKind.Theorem or ConstantKind.Opaque
            && !IsReservedName(name)
            && RollbackScratchPerDeclaration)
        {
            if (_runIdle) EndRun();
#if DIESIS_V5
            int place = -1;
            if (value is { } stated && kind != ConstantKind.Axiom
                && FindCheckedTerms(kind, levelParams, type, stated, int.MaxValue, out place) is not null)
            {
                RepeatedDeclarations++;
                var repeated = new ConstantInfo(kind, name, levelParams, type, value, reducibility,
                    HeightFor(kind, reducibility, type, value, hintHeight));
                AdmitOrdinary(repeated);
                return repeated;
            }
#endif
            ValueChecker vc = GetValueChecker();
            long prevFuel = vc.FuelBurned;
            long prevPi = vc.ProofIrrelevanceChecks;
            long prevShc = vc.SameHeadArgumentChecks;
            long prevShe = vc.SameHeadArgumentsEqual;
            long prevSha = vc.SameHeadArgumentsAbandoned;
            long prevPnc = vc.ProofArgumentsNotCompared;
            long prevRuns = vc.RunsOfDeclarations;
            long prevCont = vc.DeclarationsContinuingARun;
            ValueCheckerDeclarationsChecked++;
            if (!_isFork) _threadValueCheckerOps++;
            try
            {
                vc.CheckDeclaration(
                    kind, name, levelParams, type, value,
                    order: _env.NextOrder,
                    visibleBelow: int.MaxValue,
                    builtinsMask: BuiltinsMaskAsOf(int.MaxValue),
                    checkState: _checkState,
                    readableState: _readableState,
                    cancellation: _cancellation,
                    resourceBudget: _resourceBudget,
                    nat: _nat,
                    str: _str,
                    natName: NatName,
                    stringName: StringName);
            }
#if DIESIS_V5
            catch
            {
                ForgetCheckedTerms();
                throw;
            }
#endif
            finally
            {
                _earlyStepsSpent = 0;
                if (_argumentFailures.Count != 0) EmptySet(ref _argumentFailures);
                _valueTraverseSteps = vc.TraverseStepsThisDeclaration;
                _lastUsedValueChecker = true;
                FuelBurned += vc.FuelBurned - prevFuel;
                ProofIrrelevanceChecks += vc.ProofIrrelevanceChecks - prevPi;
                SameHeadArgumentChecks += vc.SameHeadArgumentChecks - prevShc;
                SameHeadArgumentsEqual += vc.SameHeadArgumentsEqual - prevShe;
                SameHeadArgumentsAbandoned += vc.SameHeadArgumentsAbandoned - prevSha;
                ProofArgumentsNotCompared += vc.ProofArgumentsNotCompared - prevPnc;
                RunsOfDeclarations += vc.RunsOfDeclarations - prevRuns;
                DeclarationsContinuingARun += vc.DeclarationsContinuingARun - prevCont;
            }

            uint vcHeight = HeightFor(kind, reducibility, type, value, hintHeight);
            var vcInfo = new ConstantInfo(kind, name, levelParams, type, value, reducibility, vcHeight);
            AdmitOrdinary(vcInfo);
#if DIESIS_V5
            if (place >= 0) EnterCheckedTerms(place, name, levelParams, type, value.GetValueOrDefault());
#endif
            RecordAcceptedWork(name);
            return vcInfo;
        }

        CheckNoDuplicateLevelParams(levelParams);
        CheckLevelParamsDeclared(levelParams, type);
        if (value is { } declaredValue)
            CheckLevelParamsDeclared(levelParams, declaredValue);

        // Everything built from here to the end of the check is scratch: the declaration's own
        // type and value were built by the reader and sit below this mark, and nothing else
        // created while checking outlives the answer. In a run of declarations the mark is the
        // one the run opened with, and the scratch and the memos of the declarations before
        // are still there (see OpenRun).
        ExprArena.ArenaMark mark = OpenRun(name);
        bool keep = false;
        long aTotal = GC.GetAllocatedBytesForCurrentThread();
        _classicDepth++;
        try
        {
            CheckTypeAndValue(kind, name, type, value);

            // A reserved name is admitted only as the built-in it is reserved for.
            Builtin? builtin = _reservedNames.Count == 0
                ? null
                : CheckReservedDeclaration(kind, name, levelParams, type, value);

            long a3 = GC.GetAllocatedBytesForCurrentThread();
            // The height only orders unfolding, so the one the declaration came with is used
            // as it is: a wrong one can cost time, or leave a true equation undecided, and
            // cannot make a false one hold. It is read only for a regular definition (see
            // CompareHints), so it is computed only for one that came without it. A theorem
            // or opaque constant used to have it computed too, by a walk over its whole value
            // that was 12 GB of the 66 GB allocated over Mathlib, for a number never read.
            uint height = HeightFor(kind, reducibility, type, value, hintHeight);
            AllocHeight += GC.GetAllocatedBytesForCurrentThread() - a3;
            long a4 = GC.GetAllocatedBytesForCurrentThread();
            var info = new ConstantInfo(kind, name, levelParams, type, value, reducibility, height);
            AdmitOrdinary(info);
            if (builtin is { } admitted) MarkValidated(admitted);
            RecordAcceptedWork(name);
            AllocTail += GC.GetAllocatedBytesForCurrentThread() - a4;
            keep = _inRun && !_absentRead && _a.Count - mark.Nodes <= RunTerms;
            return info;
        }
        finally
        {
            _classicDepth--;
            _inRun = false;
            // On every exit, including failure. Debris is not spread evenly across a library —
            // it is concentrated in the declarations that do not finish. Exempting failures to
            // protect their diagnostics was measured on `Init` and cost almost the entire
            // saving: four declarations that exhaust their fuel had produced 231 million of the
            // 237 million surviving nodes between them.
            long aR = GC.GetAllocatedBytesForCurrentThread();
            if (keep)
            {
                LeaveRunIdle(mark);
            }
            else if (RollbackScratchPerDeclaration)
            {
                DiscardAllTermCaches();
                _a.RollbackTo(mark);
                AllocRollback += GC.GetAllocatedBytesForCurrentThread() - aR;
            }

            AllocAddDeclaration += GC.GetAllocatedBytesForCurrentThread() - aTotal;
        }
    }

    /// <summary>
    /// How many terms made while checking a run of consecutive declarations may stay, with the
    /// memos about them, for the next declaration of the run. Zero, the default, keeps nothing:
    /// every declaration starts with an arena holding only what was loaded and with empty memos.
    /// The driver sets it (<c>DIESIS_RUN_TERMS</c>).
    /// </summary>
    /// <remarks>
    /// <para>
    /// <b>What a run is.</b> Declarations admitted by <see cref="AddDeclaration"/> one after
    /// another, each accepted, with nothing else done to the checker or to the arena in
    /// between. The first opens a mark; the ones after it are checked above the same mark, so
    /// the terms the earlier ones made are still in the arena and the types, weak head normal
    /// forms, equalities, unfolded values and binder variables found for them are still in the
    /// memos. Proofs that follow one another in a file are about the same objects, and the
    /// second finds much of its work done. When the run ends, the memos are emptied and the
    /// arena is rolled back to the mark, as it was after every declaration before.
    /// </para>
    /// <para>
    /// <b>Why an answer found in one declaration holds in a later one.</b> The environment
    /// only gains constants between them, and a constant's record never changes. An answer
    /// about terms depends on the environment through the records of the constants that were
    /// looked up while it was found, and through nothing else. If all of those were present,
    /// the answer is the same in every larger environment. If one was absent (a constant
    /// named before it is declared), the answer could change when it is declared. That does
    /// not happen in an accepted declaration: every term it reduces or compares has been
    /// inferred first, and inference fails on a constant that is not declared; what the
    /// checker knows about a declared name besides its record (that it is a recursor, a
    /// constructor, a structure) is fixed when the name is declared, and names are declared
    /// once. As a second line, a declaration during which any lookup found a constant absent
    /// keeps nothing (<c>FindConstant</c> records it), and a run starts with empty memos. A
    /// "not equal" is left out of this altogether: it answers only in the declaration that
    /// found it (<see cref="_declaration"/>), as before.
    /// </para>
    /// <para>
    /// <b>What ends a run</b>, each with the memos emptied and the rollback made before
    /// anything else happens: a declaration that fails or is declined, for whatever reason;
    /// one whose name is reserved for a built-in, since admitting it changes which rules the
    /// checker applies; one checked with <see cref="RollbackScratchPerDeclaration"/> off; the
    /// run's terms outnumbering this value; and every other way into the checker (an
    /// inductive family, a quotient constant, an admission, a registration or a check for
    /// several threads, a fork, the built-ins being reserved, and <see cref="Infer"/>,
    /// <see cref="Whnf"/> and <see cref="IsDefEq"/> called from outside).
    /// </para>
    /// <para>
    /// <b>Terms made by someone else.</b> Between two declarations of a run the mark is
    /// open, so a term the caller makes then would be scratch and would go with the run. The
    /// checker notices: it continues a run only if the arena is exactly as the run left it
    /// (the same number of terms, no call that made or looked up a term, no rollback, the
    /// same open mark, not frozen). If it is not, the run ends without the rollback, and the next mark
    /// makes its terms permanent, which is what the caller's terms would have been without a
    /// run. Its memos are emptied all the same.
    /// </para>
    /// </remarks>
    public int RunTerms { get; set; }

    /// <summary>
    /// How many terms made while checking a run of consecutive strictly-ordered declarations on a
    /// parallel worker fork may stay, with the memos about them, for the next declaration on that
    /// fork. Zero disables fork runs.
    /// </summary>
    public int ForkRunTerms { get; set; }

    /// <summary>Runs of declarations opened (<see cref="RunTerms"/>).</summary>
    public long RunsOfDeclarations { get; private set; }

    /// <summary>Declarations checked with the terms and memos of the ones before them.</summary>
    public long DeclarationsContinuingARun { get; private set; }

    /// <summary>A run is open and no declaration is being checked.</summary>
    private bool _runIdle;

    /// <summary>The declaration being checked may leave its terms and memos to the next.</summary>
    private bool _inRun;

    /// <summary>
    /// A constant was looked up and found absent since the declaration being checked began.
    /// </summary>
    private bool _absentRead;

    private ExprArena.ArenaMark _runMark;
    private int _runLeftCount;
    private long _runLeftProbes;
    private int _runLeftEpoch;

    /// <summary>
    /// The mark the declaration is checked above: the open run's, if there is one and this
    /// declaration can continue it, and a new one otherwise.
    /// </summary>
    private ExprArena.ArenaMark OpenRun(NameId name)
    {
        bool mayKeep = RunTerms > 0 && RollbackScratchPerDeclaration && !IsReservedName(name);
        _absentRead = false;

        if (_runIdle)
        {
            if (mayKeep && ArenaIsAsTheRunLeftIt())
            {
                _runIdle = false;
                _inRun = true;
                DeclarationsContinuingARun++;
                return _runMark;
            }

            EndRun();
        }

        // A run starts with empty memos: what an inductive admission or a caller left in them
        // was not found under the conditions a run keeps things under.
        if (mayKeep) DiscardAllTermCaches();

        ExprArena.ArenaMark mark = _a.Mark();
        _inRun = mayKeep;
        if (mayKeep) RunsOfDeclarations++;
        return mark;
    }

    /// <summary>Leaves the run open, above <paramref name="mark"/>, for the next declaration.</summary>
    private void LeaveRunIdle(ExprArena.ArenaMark mark)
    {
        _runMark = mark;
        _runLeftCount = _a.Count;
        _runLeftProbes = _a.ProbeCalls;
        _runLeftEpoch = _a.Epoch;
        _runIdle = true;
    }

    private bool ArenaIsAsTheRunLeftIt()
        => _a.Count == _runLeftCount && _a.ProbeCalls == _runLeftProbes && _a.Epoch == _runLeftEpoch
           && _a.ScratchStart == _runMark.Nodes && !_a.IsFrozen;

    /// <summary>
    /// Ends the open run: empties the memos and, if no one else has used the arena since the
    /// run's last declaration, rolls it back to the run's mark.
    /// </summary>
    private void EndRun()
    {
        _runIdle = false;
        bool untouched = ArenaIsAsTheRunLeftIt();
        DiscardAllTermCaches();
        if (untouched) _a.RollbackTo(_runMark);
    }

    private uint HeightFor(
        ConstantKind kind, ReducibilityKind reducibility, ExprId type, ExprId? value, uint? hintHeight)
        => hintHeight
           ?? (kind != ConstantKind.Definition || reducibility != ReducibilityKind.Regular ? 0u
               : value is { } hv ? _env.HeightOf(_a, type, hv) : _env.HeightOf(_a, type));

    /// <summary>
    /// The check of a declaration's own terms: its type is a type (a proposition, for a
    /// theorem), and its value, when it has one, has that type. The one place this is done,
    /// for a declaration checked as it is admitted (<see cref="AddDeclaration"/>) and for one
    /// checked after it was registered (<see cref="CheckRegistered"/>).
    /// </summary>
    private void CheckTypeAndValue(ConstantKind kind, NameId name, ExprId type, ExprId? value)
    {
        // Here every term that is compared has been inferred with all checks first, which is
        // what leaving proofs uncompared rests on (see ProofArgumentMask).
        bool outer = _proofArgumentsMasked;
        _proofArgumentsMasked = MaskProofArguments;
        try
        {
            // The declared type must itself be a type.
            long a0 = GC.GetAllocatedBytesForCurrentThread();
            LevelId typeLevel = EnsureSort(type);
            // A theorem states a proposition. Without this a "theorem" could be data, and
            // everything that treats theorems as irrelevant would be treating data that way.
            if (kind == ConstantKind.Theorem && !_lv.IsZero(_lv.Normalize(typeLevel, _levelStep)))
                throw new TypeCheckException($"The type of theorem #{name.Value} is not a proposition.");
            long a1 = GC.GetAllocatedBytesForCurrentThread();
            AllocEnsureSort += a1 - a0;

            if (value is { } v)
            {
                if (kind == ConstantKind.Axiom)
                    throw new TypeCheckException($"Axiom #{name.Value} has a value.");
                CheckTermAgainstBareType(v, type, $"The value of #{name.Value} does not have its declared type.");
                AllocInfer += GC.GetAllocatedBytesForCurrentThread() - a1;
            }
            else if (kind is ConstantKind.Definition or ConstantKind.Theorem or ConstantKind.Opaque)
            {
                throw new TypeCheckException($"#{name.Value} is a {kind} but has no value.");
            }
        }
        finally { _proofArgumentsMasked = outer; }
    }

    /// <inheritdoc cref="AllocEnsureSort"/>
    public long AllocRollback { get; private set; }

    /// <summary>
    /// Bytes allocated after the last phase: building the ConstantInfo, adding it to the
    /// environment, and invalidating the reduction caches.
    /// </summary>
    public long AllocTail { get; private set; }

    /// <summary>Exact call counts and argument counts for application-spine walks.</summary>
    /// <remarks>
    /// Counts rather than byte deltas. The counters preserve the workload evidence that led to
    /// the scoped buffer: the old implementation cost a List object plus its backing array on
    /// each walk, while the current bounded pool path returns normal-sized storage at scope exit.
    /// </remarks>
    public long SpineOfCalls { get; private set; }

    /// <inheritdoc cref="SpineOfCalls"/>
    public long SpineOfArgs { get; private set; }

    /// <inheritdoc cref="SpineOfCalls"/>
    public long InferCoreCalls { get; private set; }

    /// <inheritdoc cref="SpineOfCalls"/>
    public long WhnfCoreCalls { get; private set; }

    /// <inheritdoc cref="SpineOfCalls"/>
    public long IsDefEqCoreCalls { get; private set; }

    /// <summary>
    /// Reduction and equality cache effectiveness.
    /// </summary>
    /// <remarks>
    /// A low hit rate here would explain a term being reduced over and over. The whnf cache
    /// records only the term a caller asked about and its normal form — the intermediate steps
    /// of the delta loop are not recorded, and lazy delta in <see cref="IsDefEq"/> calls
    /// <c>WhnfCore</c> directly and so never consults it at all.
    /// </remarks>
    public long WhnfCacheHits { get; private set; }

    /// <inheritdoc cref="WhnfCacheHits"/>
    public long WhnfCacheMisses { get; private set; }

    /// <inheritdoc cref="WhnfCacheHits"/>
    public long DefEqCacheHits { get; private set; }

    /// <inheritdoc cref="WhnfCacheHits"/>
    public long DefEqCacheMisses { get; private set; }

    /// <inheritdoc cref="WhnfCacheHits"/>
    public long InferCacheHits { get; private set; }

    /// <inheritdoc cref="WhnfCacheHits"/>
    public long InferCacheMisses { get; private set; }

    /// <summary>
    /// How often definitional equality reached the proof-irrelevance test.
    /// </summary>
    /// <remarks>
    /// It infers the type of both sides, which is the most expensive thing in the comparison,
    /// and it is tried on every pair that survives the cheaper rules. If abstraction work is
    /// concentrated in inference, this is the likeliest caller.
    /// </remarks>
    public long ProofIrrelevanceChecks { get; private set; }

    /// <summary>
    /// How often the arguments of two applications of the same definition were compared
    /// before any other rule was tried.
    /// </summary>
    public long SameHeadArgumentChecks { get; private set; }

    /// <summary>How many of those comparisons found the arguments equal and so the terms.</summary>
    public long SameHeadArgumentsEqual { get; private set; }

    /// <summary>
    /// How many of those comparisons were given up, for the steps they took or the stack they
    /// needed.
    /// </summary>
    public long SameHeadArgumentsAbandoned { get; private set; }

    /// <summary>
    /// Total bytes allocated inside <see cref="AddDeclaration"/>, phases included.
    /// </summary>
    /// <remarks>
    /// The difference between this and the sum of the phases says whether allocation the phases
    /// do not see is inside this method or in the caller's loop. Bisecting beats guessing.
    /// </remarks>
    public long AllocAddDeclaration { get; private set; }

    /// <summary>
    /// Whether to discard each declaration's reduction debris once its verdict is known.
    /// </summary>
    /// <remarks>
    /// On `Init` the arena grows 55x past what was loaded — 337 million of 344 million nodes are
    /// intermediate terms from reductions whose declaration has already been accepted — and peak
    /// memory is 10.7 GB. Rolling back holds it near the loaded size.
    ///
    /// Only <see cref="AddDeclaration"/> participates. Inductives generate recursor types that
    /// are stored in the environment and must outlive the declaration, so they keep their
    /// scratch; they are a few hundred declarations against fifty-seven thousand.
    ///
    /// On by default. Measured over all of `Init` against the same run without it, every verdict
    /// identical: 343,663,556 nodes and 10,697 MB become 6,372,343 nodes and 1,514 MB, for 9%
    /// more wall clock. Callers that hold an <see cref="ExprId"/> across a declaration must turn
    /// it off — see the warning on <see cref="ExprArena.RollbackTo"/>.
    /// </remarks>
    public bool RollbackScratchPerDeclaration { get; set; } = true;

    /// <summary>
    /// Drops every cache that stores or is keyed by an <see cref="ExprId"/>.
    /// </summary>
    /// <remarks>
    /// Mandatory before a rollback and not merely hygienic. Rolled-back ids are handed out
    /// again, so a surviving cache entry does not point at nothing — it points at a different
    /// term, and the kernel would answer from it without any way to notice.
    /// </remarks>
    private void DiscardAllTermCaches()
    {
        DiscardTermCachesKeepingLocals();
        if (_fvarTypes.Count > 0) LocalContextGeneration++;
        _fvarTypes.Clear();
        EmptyCache(ref _scopedLocals);
        _scopeTop = 0;
        if (_fvarTypes.Capacity > LocalContextTrimThreshold)
            _fvarTypes.Capacity = LocalContextRetentionLimit;
    }

    /// <summary>
    /// How many times a local context that held variables has been emptied. Between two
    /// moments with the same number, a free variable's id names the same variable with the
    /// same type; across a change it may name another.
    /// </summary>
    internal long LocalContextGeneration { get; private set; }

    /// <summary>
    /// Takes the local context back to <paramref name="count"/> variables and the scope it had
    /// then, forgetting the variables entered since and nothing older.
    /// </summary>
    /// <remarks>
    /// For a call that ran inside someone else's open binders and whose own terms are about to
    /// be rolled back: the variables it entered have types among those terms, so they cannot
    /// stay, and the ones that were there before are still in use, so they cannot go. The ids
    /// given back were known only to the terms and memos of that call, which are gone too.
    /// </remarks>
    private void RestoreLocalContext(int count, uint scopeTop)
    {
        if (_fvarTypes.Count > count)
        {
            _fvarTypes.RemoveRange(count, _fvarTypes.Count - count);
            if (count == 0)
            {
                EmptyCache(ref _scopedLocals);
            }
            else
            {
                List<ulong>? dropped = null;
                foreach (KeyValuePair<ulong, uint> entry in _scopedLocals)
                    if (entry.Value >= (uint)count) (dropped ??= []).Add(entry.Key);
                if (dropped is not null)
                    foreach (ulong key in dropped) _scopedLocals.Remove(key);
            }
        }

        _scopeTop = scopeTop;
    }

    /// <summary>
    /// Empties every memo keyed by a term and leaves the local context as it is.
    /// </summary>
    private void DiscardTermCachesKeepingLocals()
    {
        EmptyCache(ref _whnfCache);
        EmptyCache(ref _whnfCoreCache);
        EmptyCache(ref _defEqCache);
        EmptySet(ref _argumentFailures);
        _earlyStepsSpent = 0;
        EmptyCache(ref _inferCache);
        EmptyCache(ref _inferOnlyCache);
        EmptyCache(ref _constLevelCache);
        EmptyCache(ref _scratchConstTypes);
        _levelSubstMemo.EmptyAndTrim(LevelSubstMemoRetainedSlots);
        Subst.TrimRetainedPools();
        TrimMachineStacks();
        TrimLazyInferState();
        InvalidateLevelCheckCache();
        if (_spineTop == 0 && _spineStack.Length > SpineStackRetainedSlots)
            _spineStack = new ExprId[SpineStackRetainedSlots];
    }

    /// <summary>
    /// Requires every universe parameter occurring in a term to be one the declaration lists.
    /// </summary>
    /// <remarks>
    /// <para>
    /// A level parameter that is not declared is not a parameter of anything: a later
    /// declaration that happens to declare the same name would silently capture it, and the
    /// constant would have no fixed universe. Walks the term once as a DAG.
    /// </para>
    /// <para>
    /// Only the subterms flagged as holding a universe parameter, a universe metavariable or a
    /// metavariable are entered: nothing else can hold what this looks for, and the flags are
    /// derived from the children when each node is made. The subterms entered are visited in
    /// the same order as before, so the first fault found, and its message, are the same. The
    /// visited set and the stacks are kept from one declaration to the next and the set is
    /// emptied by stamp: allocating them for every declaration was most of this walk's cost,
    /// 1.2% of the samples on the first 100,000 declarations of Mathlib and 1.8% on cedar.
    /// </para>
    /// <para>
    /// What has been visited is remembered for the last few lists of declared parameters, while
    /// the arena has not rolled back: a subterm found clean under a list is clean under the
    /// same list wherever it turns up again, and declarations share most of their subterms.
    /// Each list remembered has a number of its own, issued when it takes a slot and never
    /// issued twice, and all of them keep their visited subterms in one table under that
    /// number (<see cref="_levelCheckSeen"/>). A list that loses its slot, or whose walk found
    /// a fault, simply has no slot holding its number any more, so nothing recorded under it
    /// can be found again; the table itself is emptied with the other memos, at which point
    /// no slot is left valid and the numbers start again. One table for all the lists, where
    /// each slot had its own before, because a slot's use varies from a handful of subterms to
    /// most of a run's from one time to the next, and a table sized by one was wrong for the
    /// next: regrowing them was 1.4 GB of large arrays over Mathlib. The sum over the lists is
    /// the subterms the run's declarations hold, which is steady.
    /// </para>
    /// </remarks>
    private const int LevelCheckCacheSlots = 8;

    private struct LevelCheckSlot
    {
        public NameId[]? Params;
        public int Epoch;

        /// <summary>The number under which this slot's list keeps its visited subterms.</summary>
        public int Generation;
        public HashSet<int> SeenLevels;
    }

    /// <summary>Subterms visited, keyed by the term and the number of the list they were
    /// visited under.</summary>
    private TraversalMemo _levelCheckSeen = new();

    /// <summary>The last number issued to a list since <see cref="_levelCheckSeen"/> was emptied.</summary>
    private int _levelCheckGeneration;

    private static LevelCheckSlot[] NewLevelCheckCache()
    {
        var slots = new LevelCheckSlot[LevelCheckCacheSlots];
        for (int i = 0; i < slots.Length; i++)
        {
            slots[i].Epoch = -1;
            slots[i].SeenLevels = [];
        }
        return slots;
    }

    private void InvalidateLevelCheckCache()
    {
        for (int i = 0; i < _levelCheckCache.Length; i++)
        {
            _levelCheckCache[i].Params = null;
            _levelCheckCache[i].Epoch = -1;
        }

        // No slot is valid now, so no number issued so far can be looked up again, and the
        // table can be emptied and the numbers started over.
        _levelCheckSeen.EmptyAndTrim(LevelSubstMemoRetainedSlots);
        _levelCheckGeneration = 0;
    }

    internal void CheckLevelParamsDeclared(NameId[] declared, ExprId root)
    {
        const ExprTraits relevant = ExprTraits.HasLevelParam | ExprTraits.HasLevelMVar | ExprTraits.HasMVar;
        if ((_a.Flags(root) & relevant) == 0) return;

        int epoch = _a.Epoch;
        int slotIdx = -1;
        for (int i = 0; i < _levelCheckCache.Length; i++)
        {
            if (_levelCheckCache[i].Epoch == epoch
                && _levelCheckCache[i].Params is { } prev
                && declared.AsSpan().SequenceEqual(prev))
            {
                slotIdx = i;
                break;
            }
        }

        bool reuse = slotIdx >= 0;
        TraversalMemo seen = _levelCheckSeen;
        if (reuse)
        {
            if (seen.TryGetValue(root, _levelCheckCache[slotIdx].Generation, out _))
                return;
        }
        else
        {
            // Every number issued since the table was last emptied is in use or retired; when
            // they run out the table is emptied, which retires them all.
            if (_levelCheckGeneration == int.MaxValue) InvalidateLevelCheckCache();

            slotIdx = _levelCheckNextSlot;
            _levelCheckNextSlot = (slotIdx + 1) & (LevelCheckCacheSlots - 1);
            ref LevelCheckSlot slot = ref _levelCheckCache[slotIdx];
            slot.Generation = ++_levelCheckGeneration;
            if (slot.SeenLevels.Count > LevelSubstMemoRetainedSlots) slot.SeenLevels = [];
            else slot.SeenLevels.Clear();
            slot.Params = null;
            slot.Epoch = -1;
        }

        int generation = _levelCheckCache[slotIdx].Generation;
        HashSet<int> seenLevels = _levelCheckCache[slotIdx].SeenLevels;

        if (_levelCheckStack.EnsureCapacity(0) > LevelSubstMemoRetainedSlots) _levelCheckStack = new Stack<ExprId>();
        Stack<ExprId> stack = _levelCheckStack;
        stack.Clear();

        try
        {
            stack.Push(root);
            while (stack.Count > 0)
            {
                ExprId e = stack.Pop();
                ref readonly Node node = ref _a[e];
                if ((node.Flags & relevant) == 0) continue;
                if (seen.TryGetValue(e, generation, out _)) continue;
                seen.Set(e, generation, e);

                switch (node.Tag)
                {
                    case ExprKind.Sort:
                        CheckLevelDeclared(declared, new LevelId((int)node.A), seenLevels);
                        break;
                    case ExprKind.Const:
                        foreach (LevelId level in _a.ConstLevels(e))
                            CheckLevelDeclared(declared, level, seenLevels);
                        break;
                    case ExprKind.App:
                        PushRelevant(stack, node.A, relevant);
                        PushRelevant(stack, node.B, relevant);
                        break;
                    case ExprKind.Lam:
                    case ExprKind.ForallE:
                        PushRelevant(stack, node.A, relevant);
                        PushRelevant(stack, node.B, relevant);
                        break;
                    case ExprKind.LetE:
                        PushRelevant(stack, node.A, relevant);
                        PushRelevant(stack, node.B, relevant);
                        PushRelevant(stack, node.C, relevant);
                        break;
                    case ExprKind.Proj:
                        PushRelevant(stack, node.C, relevant);
                        break;
                    case ExprKind.MVar:
                        throw new TypeCheckException("A metavariable reached the kernel.");
                }
            }
        }
        catch
        {
            // Never retain partially checked subtrees from a failing declaration: the slot is
            // made invalid, so the number they were recorded under is never looked up again.
            seenLevels.Clear();
            _levelCheckCache[slotIdx].Params = null;
            _levelCheckCache[slotIdx].Epoch = -1;
            throw;
        }

        if (!reuse)
        {
            _levelCheckCache[slotIdx].Params = declared.Length == 0 ? [] : (NameId[])declared.Clone();
            _levelCheckCache[slotIdx].Epoch = epoch;
        }
    }

    /// <summary>Queues a subterm that holds something the walk must look at.</summary>
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private void PushRelevant(Stack<ExprId> stack, uint child, ExprTraits relevant)
    {
        ExprId e = new(child);
        if ((_a[e].Flags & relevant) != 0) stack.Push(e);
    }

    private LevelCheckSlot[] _levelCheckCache = NewLevelCheckCache();
    private int _levelCheckNextSlot;
    private Stack<ExprId> _levelCheckStack = new();
    private Stack<LevelId> _levelCheckLevelStack = new();

    private void CheckLevelDeclared(NameId[] declared, LevelId root, HashSet<int> seen)
    {
        if (!_lv.HasParam(root) && !_lv.HasMVar(root)) return;

        Stack<LevelId> stack = _levelCheckLevelStack;
        stack.Clear();
        stack.Push(root);
        while (stack.Count > 0)
        {
            LevelId level = stack.Pop();
            if (!seen.Add(level.Value)) continue;

            switch (_lv.Kind(level))
            {
                case LevelKind.Succ:
                    stack.Push(_lv.ChildA(level));
                    break;
                case LevelKind.Max:
                case LevelKind.IMax:
                    stack.Push(_lv.ChildA(level));
                    stack.Push(_lv.ChildB(level));
                    break;
                case LevelKind.Param:
                    if (Array.IndexOf(declared, _lv.ParamName(level)) < 0)
                        throw new TypeCheckException(
                            $"Reference to undeclared universe parameter #{_lv.ParamName(level).Value}.");
                    break;
                case LevelKind.MVar:
                    throw new TypeCheckException("A universe metavariable reached the kernel.");
            }
        }
    }

    /// <summary>Refuses a declaration whose type or value names a free variable.</summary>
    /// <remarks>
    /// A free variable is a local of some check in progress, and means nothing in a constant:
    /// the checker would type it from whatever its local context holds at that moment, which
    /// the checks before left there, and a later unfolding would carry it into a term it was
    /// never bound in. The reader cannot produce one, so this stops a caller of the library.
    /// The flag asked is derived from the children when each node is made, so the test is one
    /// read whatever the size of the term. A metavariable needs no test here: the walk for
    /// undeclared universe parameters and inference each refuse one.
    /// </remarks>
    private void RefuseFreeVariables(ExprId type, ExprId? value)
    {
        if (_a.HasFVar(type) || (value is { } v && _a.HasFVar(v)))
            throw new TypeCheckException("A free variable reached the kernel in a declaration.");
    }

    private static void CheckNoDuplicateLevelParams(NameId[] levelParams)
    {
        for (int i = 0; i < levelParams.Length; i++)
            for (int j = i + 1; j < levelParams.Length; j++)
                if (levelParams[i] == levelParams[j])
                    throw new TypeCheckException("Duplicate universe parameter.");
    }
}
