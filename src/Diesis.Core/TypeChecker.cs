using System;
using System.Buffers;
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

/// <summary>Raised when checking exceeds its budget.</summary>
/// <remarks>
/// Definitional equality in Lean is not decidable and reduction is not normalizing, so a
/// budget is part of the interface rather than a safety net. Reporting exhaustion is a
/// distinct answer from reporting inequality, and conflating them would manufacture
/// disagreements against other kernels.
/// </remarks>
public sealed class BudgetExceededException(string message) : Exception(message);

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
/// clear. They are useful for choosing a tighter ceiling from a real corpus without guessing.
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
    long LocalContextCapacity = 0)
{
    private const int SimpleEntryBytes = 20;
    private const int PairEntryBytes = 24;
    private const int BucketBytes = 4;
    private const int ExprIdBytes = 4;

    public long WhnfBytes => Estimate(WhnfCapacity, SimpleEntryBytes);
    public long InferBytes => Estimate(InferCapacity, SimpleEntryBytes);
    public long DefEqBytes => Estimate(DefEqCapacity, PairEntryBytes);
    public long ConstLevelBytes => Estimate(ConstLevelCapacity, PairEntryBytes);
    public long LocalContextBytes => checked(LocalContextCapacity * ExprIdBytes);

    public long TrackedBytes => checked(
        WhnfBytes + InferBytes + DefEqBytes + ConstLevelBytes + LocalContextBytes);

    public long TotalEntries => checked(
        WhnfEntries + InferEntries + DefEqEntries + ConstLevelEntries);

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
/// with a fresh free variable, infers, and abstracts the result back.
/// </remarks>
public sealed partial class TypeChecker
{
    private const int MaxPooledSpineArguments = 4_096;
    private const int MaxPooledSpineArraysPerBucket = 8;
    private static readonly ArrayPool<ExprId> SpinePool =
        ArrayPool<ExprId>.Create(MaxPooledSpineArguments, MaxPooledSpineArraysPerBucket);

    /// <summary>
    /// Owns the argument storage for one application-spine walk.
    /// </summary>
    /// <remarks>
    /// The old representation allocated a <see cref="List{T}"/> and backing array on every
    /// walk. This scoped value keeps the hot path to a bounded pool rent, and returns the array
    /// even when a nested inference or a type error unwinds the caller. Arrays larger than the
    /// pool's retention bound are deliberately dropped on disposal rather than retained in a
    /// process-global pool; a deep application is still accepted, but cannot turn one unusual
    /// term into permanent scratch memory.
    /// </remarks>
    private ref struct Spine
    {
        private ExprId[]? _buffer;
        private readonly bool _pooled;

        public Spine(ExprId head, int count)
        {
            Head = head;
            Count = count;
            if (count == 0)
            {
                _buffer = null;
                _pooled = false;
            }
            else if (count <= MaxPooledSpineArguments)
            {
                _buffer = SpinePool.Rent(count);
                _pooled = true;
            }
            else
            {
                _buffer = new ExprId[count];
                _pooled = false;
            }
        }

        public ExprId Head { get; }

        public int Count { get; }

        public ExprId this[int index]
        {
            get => _buffer![index];
            set => _buffer![index] = value;
        }

        public void Dispose()
        {
            ExprId[]? buffer = _buffer;
            _buffer = null;
            if (_pooled && buffer is not null)
                SpinePool.Return(buffer, clearArray: false);
        }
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

    private readonly List<ExprId> _fvarTypes = [];

    private Dictionary<uint, ExprId> _inferCache = [];
    private Dictionary<uint, ExprId> _whnfCache = [];
    private Dictionary<(uint, uint), bool> _defEqCache = [];

    private int _cacheEntryLimit = DefaultCacheEntryLimit;

    /// <summary>
    /// Maximum entries retained by one term memo before it is replaced on the next miss.
    /// </summary>
    /// <remarks>
    /// The default is intentionally generous until an external corpus reports its high-water.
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
    /// Empties a cache without inheriting the capacity a single huge declaration gave it.
    /// </summary>
    /// <remarks>
    /// <c>Dictionary.Clear</c> is O(capacity), not O(count): it zeroes the entire bucket and
    /// entry arrays and keeps them. These caches are emptied once per declaration, so one proof
    /// that grows a cache to millions of entries taxes every one of the remaining fifty-seven
    /// thousand declarations with a multi-megabyte memset — work proportional to the largest
    /// declaration seen, paid by every declaration after it.
    ///
    /// Above a threshold the dictionary is replaced instead, which drops the oversized arrays.
    /// Below it, clearing is cheaper than allocating.
    ///
    /// This is what made a level-substitution cache measure 40% <i>slower</i> while cutting the
    /// work it targeted by 91%: the saving was real and the per-declaration clear cost more.
    /// </remarks>
    private static void EmptyCache<TKey, TValue>(ref Dictionary<TKey, TValue> cache)
        where TKey : notnull
    {
        if (cache.Count > 8192) cache = new Dictionary<TKey, TValue>();
        else cache.Clear();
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
        _fvarTypes.Capacity);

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

    private int _fuel;

    /// <summary>
    /// Default logical-step budget per declaration.
    /// </summary>
    /// <remarks>
    /// Mathlib's measured maximum through declaration 229,405 is 305,949,336 steps at
    /// <c>CategoryTheory.Localization.Monoidal.instBraidedCategoryLocalizedMonoidal._proof_1</c>;
    /// 350M retains 1.14x headroom while preserving a finite kernel verdict.
    /// </remarks>
    public const int DefaultFuel = 350_000_000;

    public TypeChecker(Env env, ExprArena arena, IResourceBudget? resourceBudget = null)
    {
        _env = env ?? throw new ArgumentNullException(nameof(env));
        _a = arena ?? throw new ArgumentNullException(nameof(arena));
        _lv = arena.Levels;
        _resourceBudget = resourceBudget;
        Subst.ResourceBudget = resourceBudget;
        _fuel = DefaultFuel;
    }

    public Env Environment => _env;
    public ExprArena Arena => _a;

    /// <summary>Resets the budget. Call once per declaration, not per query.</summary>
    public void ResetFuel(int fuel = DefaultFuel)
    {
        _fuel = fuel;
        _traverseBase = Subst.TraverseSteps;
        LongestNatChainThisDeclaration = 0;
        NatExpansionsThisDeclaration = 0;
        ReductionsDeclinedThisDeclaration = 0;
    }

    /// <summary>
    /// How many times, in this declaration, a guard left a numeral unreduced or a comparison
    /// unfinished.
    /// </summary>
    /// <remarks>
    /// Declining to reduce is sound for an acceptance: it can only make two terms look
    /// different, never the same. It is not sound for a rejection. A declaration that fails
    /// after one of these guards has fired has not been shown to be wrong, only not shown to
    /// be right, and whoever reports the verdict has to say so. This count is how they know.
    /// </remarks>
    public long ReductionsDeclinedThisDeclaration { get; internal set; }

    /// <summary>How many times this declaration has rewritten a numeral one constructor deep.</summary>
    /// <remarks>
    /// The opposite direction from <see cref="LongestNatChainThisDeclaration"/>, and the one that
    /// drives the four declarations that never finish: iota expands a numeral major premise to
    /// <c>succ (n-1)</c>, reduces, and meets the next numeral. Counted per declaration because
    /// "consecutive" has no meaning across a recursion that reduces other things in between.
    /// </remarks>
    public long NatExpansionsThisDeclaration { get; internal set; }

    /// <summary>The most such rewrites any <i>accepted</i> declaration needed.</summary>
    public long NatExpansionsAccepted { get; private set; }

    /// <inheritdoc cref="NatExpansionsAccepted"/>
    public NameId NatExpansionsAcceptedName { get; private set; }

    /// <summary>The longest run of successors this declaration has walked one at a time.</summary>
    /// <remarks>
    /// <para>
    /// The quantity a guard on unary expansion has to bound, and it is <b>not</b> the size of the
    /// numeral. Expanding a numeral one constructor deep is a single cheap step whatever its
    /// value; what costs is doing it again and again on the result. `Int64.toBitVec_maxValue` is
    /// an accepted declaration that expands 27,670,116,110,564,327,423 — larger than 2^64 — and
    /// then resolves immediately, so a cap on the value would reject it for no reason.
    /// </para>
    /// <para>
    /// That is why the cap guessed at ten million broke 4,031 declarations: it bounded the value,
    /// which is uncorrelated with the work. The chain length is the work.
    /// </para>
    /// </remarks>
    public long LongestNatChainThisDeclaration { get; internal set; }

    /// <summary>The longest such run in any <i>accepted</i> declaration.</summary>
    /// <remarks>
    /// The number a cap must clear. Without it the only evidence available is the longest chain
    /// overall, which is dominated by the declarations that never finish and therefore says
    /// nothing about what real proofs need.
    /// </remarks>
    public long LongestNatChainAccepted { get; private set; }

    /// <inheritdoc cref="LongestNatChainAccepted"/>
    public NameId LongestNatChainAcceptedName { get; private set; }

    private long _traverseBase;

    /// <summary>Traversal node-visits attributable to the declaration being checked.</summary>
    /// <remarks>
    /// The fuel budget counts weak-head and definitional-equality steps, but one of those can
    /// drive a traversal over hundreds of nodes, so it under-measures real work by roughly two
    /// orders of magnitude. This exposes the true figure so a work-aware limit can be set from
    /// the measured distribution rather than guessed at.
    /// </remarks>
    public long TraverseStepsThisDeclaration => Subst.TraverseSteps - _traverseBase;

    /// <summary>The most traversal work any single <i>accepted</i> declaration needed.</summary>
    public long MaxTraverseStepsAccepted { get; private set; }

    /// <inheritdoc cref="MaxTraverseStepsAccepted"/>
    /// <remarks>The caller formats it; the kernel has no name table.</remarks>
    public NameId MaxTraverseStepsAcceptedName { get; private set; }

    /// <summary>Second-worst accepted declaration, to show whether the load is one outlier.</summary>
    public long SecondTraverseStepsAccepted { get; private set; }

    /// <inheritdoc cref="SecondTraverseStepsAccepted"/>
    public NameId SecondTraverseStepsAcceptedName { get; private set; }

    internal void RecordAcceptedWork(NameId name)
    {
        long used = TraverseStepsThisDeclaration;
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

        if (LongestNatChainThisDeclaration > LongestNatChainAccepted)
        {
            LongestNatChainAccepted = LongestNatChainThisDeclaration;
            LongestNatChainAcceptedName = name;
        }

        if (NatExpansionsThisDeclaration > NatExpansionsAccepted)
        {
            NatExpansionsAccepted = NatExpansionsThisDeclaration;
            NatExpansionsAcceptedName = name;
        }
    }

    /// <summary>
    /// The budget each declaration starts with.
    /// </summary>
    /// <remarks>
    /// Settable so that exhaustion can be diagnosed rather than guessed at. A declaration that
    /// passes at a higher budget was merely expensive; one that does not is reducing something
    /// it should not be reducing, and raising the limit would only convert a reported
    /// exhaustion into a longer run with the same outcome.
    ///
    /// The default is calibrated by <see cref="DefaultFuel"/> from the largest accepted
    /// declaration in the authoritative Mathlib prefix rather than from an exhausted run.
    /// </remarks>
    public int FuelPerDeclaration { get; set; } = DefaultFuel;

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
        EmptyCache(ref _whnfCache);
        EmptyCache(ref _defEqCache);
    }

    private void Burn()
    {
        FuelBurned++;
        _resourceBudget?.Check("type-check", FuelBurned);
        if (--_fuel < 0)
            throw new BudgetExceededException("The type checker exceeded its budget.");

        if (Subst.TraverseSteps - _traverseBase > MaxTraverseStepsPerDeclaration)
            throw new BudgetExceededException(
                $"The type checker exceeded its traversal budget of " +
                $"{MaxTraverseStepsPerDeclaration:N0} nodes.");
    }

    /// <summary>
    /// Traversal nodes one declaration may visit before it is reported exhausted.
    /// </summary>
    /// <remarks>
    /// <para>
    /// The step budget counts calls to <see cref="Burn"/>, and one of those can drive a traversal
    /// over hundreds of nodes. That makes it a poor measure of work, and worse, it neutralises
    /// optimisation: a declaration that exhausts its budget spends exactly its budget, so making
    /// one kind of step cheaper lets it do more of another rather than finishing sooner. A cache
    /// that removed 39% of this kernel's <c>Burn</c> calls made the corpus <i>slower</i> for
    /// exactly that reason.
    /// </para>
    /// <para>
    /// The threshold is set from measurement, not taste. The most traversal any <b>accepted</b>
    /// declaration in `Init` needs is 132,448,138 nodes and the runner-up needs 56,872,173, so a
    /// billion leaves better than seven times the headroom. An earlier attempt at a work-aware
    /// cap had to be abandoned because the worst accepted declaration then needed 27.5 billion —
    /// the optimisations in this branch are what made this safe.
    /// </para>
    /// <para>
    /// A billion was measured against `Init`, and the full `Lean` environment does not fit in it.
    /// <c>Std.Tactic.BVDecide.BVExpr.bitblast.blastUdiv.denote_blastDivSubtractShift_q</c> needs
    /// <b>3,298,101,166</b> steps — it bitblasts a division circuit, so it is enormous rather
    /// than divergent, and it was the last declaration on either corpus that did not check. Its
    /// cascade was another twenty.
    /// </para>
    /// <para>
    /// 8 billion is 2.4x that. The headroom is deliberately tighter than elsewhere because this
    /// limit costs time rather than memory when it is wrong in the generous direction: traversal
    /// runs at roughly 17 million steps a second, so a genuinely divergent declaration spends
    /// about eight minutes here before being stopped. That is the trade being made, and it is
    /// the reason not to simply raise it further.
    /// </para>
    /// <para>
    /// This limit and the fuel budget are both reported as "exceeded their fuel", which cost two
    /// wrong attributions before the last one was found — 12x the fuel changed nothing, twice.
    /// <c>DIESIS_WORK</c> exists so the two can be told apart without a rebuild.
    /// </para>
    /// </remarks>
    public long MaxTraverseStepsPerDeclaration { get; set; } = 32_000_000_000;

    /// <summary>Total budget consumed across the run.</summary>
    /// <remarks>
    /// A declaration that exhausts its budget consumes exactly the budget, whatever the work is
    /// spent on. So making one kind of step cheaper does not make such a declaration cheaper — it
    /// lets it do more of the other kinds before stopping, and if those are more expensive per
    /// step the run gets slower while the targeted work goes down. This counter is how that shows
    /// itself: total fuel roughly unchanged, its composition shifted.
    /// </remarks>
    public long FuelBurned { get; private set; }

    // ---- local context ---------------------------------------------------

    /// <summary>Allocates a free variable standing for a binder the checker has entered.</summary>
    private ExprId PushLocal(ExprId type)
    {
        var id = (uint)_fvarTypes.Count;
        _fvarTypes.Add(type);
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

    // ---- weak head normal form -------------------------------------------

    /// <summary>Reduces to weak head normal form under beta, zeta and delta.</summary>
    public ExprId Whnf(ExprId e)
    {
        if (_whnfCache.TryGetValue(e.Value, out ExprId cached))
        {
            WhnfCacheHits++;
            return cached;
        }

        // Whnf's own loop is iterative, but the rules it applies are not: TryIota reduces the
        // major premise, TryProj reduces the structure, TryNatOp reduces the operands, and each
        // calls back in here. So the nesting is bounded by the term, not by this method, and on
        // the full `Lean` environment it reached 179,316 frames and took the process out with a
        // stack overflow — 12.1 million terms found a shape that 6.1 million did not.
        //
        // The limit is on DEPTH and is separate from the fuel budget, which counts steps and
        // cannot see the stack: a hundred thousand shallow reductions are cheap and one deep one
        // is fatal. Exceeding it raises BudgetExceededException, so the declaration is reported
        // EXHAUSTED rather than FALSE — declining to reduce is an underapproximation and stays
        // sound, whereas a crash is not a verdict at all and takes the other 163,395 declarations
        // down with it.
        if (++_whnfDepth > MaxWhnfDepth)
        {
            _whnfDepth--;
            throw new BudgetExceededException(
                $"Weak head normalization exceeded its depth limit of {MaxWhnfDepth}.");
        }

        if (_whnfDepth > MaxWhnfDepthSeen) MaxWhnfDepthSeen = _whnfDepth;

        try
        {
            WhnfCacheMisses++;
            ExprId start = e;
            while (true)
            {
                Burn();
                // WhnfCore applies every rule but delta; this loop adds delta and repeats,
                // since unfolding a definition can expose a redex for the others.
                ExprId core = WhnfCore(e);

                if (!TryUnfoldHead(core, out ExprId unfolded))
                {
                    PrepareCacheInsert(ref _whnfCache, ref _maxWhnfCacheEntries);
                    _whnfCache[start.Value] = core;
                    return core;
                }
                e = unfolded;
            }
        }
        finally { _whnfDepth--; }
    }

    private int _whnfDepth;

    /// <summary>The deepest <see cref="Whnf"/> nesting reached so far, for reporting.</summary>
    public int MaxWhnfDepthSeen { get; private set; }

    /// <summary>
    /// How deep <see cref="Whnf"/> may nest inside itself before reporting exhaustion.
    /// </summary>
    /// <remarks>
    /// Set from measurement, and the first guess was wrong in the dangerous direction. It was
    /// 4,096, on the assumption that real proofs nest shallowly — then `Init` reported a deepest
    /// nesting of <b>2,052</b>, which is half the limit, not the small fraction assumed. A bound
    /// with 2x headroom over the largest thing ever observed is a spurious EXHAUSTED waiting for
    /// a slightly deeper proof, and a spurious EXHAUSTED is a real declaration silently going
    /// unchecked.
    ///
    /// 65,536 was above `Init`'s 2,052 by 32x and below the 179,316 frames that actually
    /// overflowed. It is only meaningful together with the large stack the driver runs the check
    /// on: the point of the limit is that the kernel decides the verdict, and a limit the stack
    /// cannot reach hands that decision back to the operating system.
    ///
    /// It is 262,144 now, because 65,536 turned out to <b>bind</b> on the full `Lean` environment
    /// — the reported depth sat exactly on the limit, which is the tell that a limit is choosing
    /// the answer rather than guarding it. Raising it took `Lean` from 284 failures and 30
    /// exhausted to <b>20 and 1</b>, and the deepest nesting then settled at 131,077, comfortably
    /// inside. `Init` is unmoved at 2,052: nothing there needs the room, so this costs nothing
    /// where it is not needed.
    ///
    /// The general lesson is worth more than the number. A limit reporting a maximum exactly
    /// equal to itself has told you nothing about the workload — only about itself — and every
    /// declaration it stopped is a verdict the kernel did not actually reach.
    /// </remarks>
    public int MaxWhnfDepth { get; set; } = 262_144;

    /// <summary>
    /// Every reduction except delta.
    /// </summary>
    /// <remarks>
    /// <para>
    /// Beta, zeta, iota, projection, quotient and literal computation. Delta is deliberately
    /// the only rule left out, because it is the one that has to be applied lazily — which is
    /// what the outer <see cref="Whnf"/> loop does.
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
    private ExprId WhnfCore(ExprId e)
    {
        WhnfCoreCalls++;

        while (true)
        {
            Burn();
            bool progressed = false;

            switch (_a.Kind(e))
            {
                case ExprKind.LetE:
                    e = Subst.Instantiate1(_a, _a.LetBody(e), _a.LetValue(e));
                    continue;

                case ExprKind.App:
                {
                    using Spine spine = SpineOf(e);
                    ExprId head = spine.Head;

                    if (_a.Kind(head) == ExprKind.LetE)
                    {
                        head = Subst.Instantiate1(_a, _a.LetBody(head), _a.LetValue(head));
                        e = Rebuild(head, in spine, 0);
                        continue;
                    }

                    if (_a.Kind(head) == ExprKind.Lam && spine.Count > 0)
                    {
                        // All the arguments at once, not one at a time. Substituting singly walks
                        // the body once per argument, and each walk rebuilds what the previous one
                        // just produced — for a four-argument application that is four traversals
                        // of nearly the same term. Traversal is the kernel's dominant cost at
                        // roughly 32 billion node visits over the corpus, so this is the loop to
                        // collapse.
                        int i = 0;
                        ExprId body = head;
                        while (i < spine.Count && _a.Kind(body) == ExprKind.Lam)
                        {
                            body = _a.BindingBody(body);
                            i++;
                        }

                        // Reversed: under `i` binders the innermost is bound variable 0, and it
                        // was bound by the *last* lambda consumed, so the last argument is the
                        // one that replaces index 0.
                        _betaArgs.Clear();
                        for (int j = i - 1; j >= 0; j--) _betaArgs.Add(spine[j]);

                        head = Subst.Instantiate(_a, body, CollectionsMarshal.AsSpan(_betaArgs));

                        e = Rebuild(head, in spine, i);
                        progressed = true;
                        break;
                    }

                    // A projection can sit at the head of a spine rather than standing alone.
                    // Class methods are exactly this shape: unfolding `LE.le Nat inst a b`
                    // gives `inst.1 a b`, and reducing only whole-term projections leaves that
                    // stuck forever — so every instance method stayed opaque.
                    if (_a.Kind(head) == ExprKind.Proj && TryProj(head, out ExprId field))
                    {
                        e = Rebuild(field, in spine, 0);
                        progressed = true;
                    }

                    break;
                }
            }

            if (progressed) continue;

            // The remaining non-delta rules. Each inspects the head of the spine, so they run
            // after beta rather than instead of it.
            if (TryIota(e, out ExprId reduced)) { e = reduced; continue; }
            if (TryProj(e, out ExprId projected)) { e = projected; continue; }
            if (TryQuot(e, out ExprId quotient)) { e = quotient; continue; }
            if (TryNatOp(e, out ExprId computed)) { e = computed; continue; }

            return e;
        }
    }

    private ExprId Rebuild(ExprId head, in Spine args, int from)
    {
        for (int i = from; i < args.Count; i++)
            head = _a.App(head, args[i]);
        return head;
    }

    /// <summary>Unfolds the constant at the head of an application spine, if delta permits.</summary>
    private bool TryUnfoldHead(ExprId e, out ExprId result)
    {
        result = default;

        using Spine spine = SpineOf(e);
        ExprId head = spine.Head;
        if (_a.Kind(head) != ExprKind.Const) return false;

        ConstantInfo? c = _env.Find(_a.ConstName(head));
        if (c is null || !c.IsDeltaCandidate) return false;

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
        Spine spine = new(head, n);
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

    /// <summary>Substitutes a constant's universe parameters into its value.</summary>
    /// <summary>
    /// A constant's value with its universe parameters substituted, remembered per instance.
    /// </summary>
    /// <remarks>
    /// The result depends only on the constant and which universe arguments it was given, and
    /// level lists are interned so the second is a single integer. Every unfold of the same
    /// instance would otherwise rebuild the entire definition body again: measured at 83,955,505
    /// nodes over 4,259,850 unfolds, work that appears in none of the traversal counters because
    /// it happens in its own rebuilder.
    ///
    /// Cleared with the other caches on rollback — the values it holds are scratch ids, and
    /// rolled-back ids are handed out again.
    /// </remarks>
    private ExprId InstantiateConstLevels(ConstantInfo c, ExprId constNode)
    {
        ExprId value = c.Value ?? throw new InvalidOperationException("Constant has no value.");
        if (c.LevelParams.Length == 0) return value;

        // Every unfold of the same instance would otherwise rebuild the whole definition body:
        // 83,955,505 nodes over 4,259,850 unfolds, work that appears in no traversal counter
        // because it has its own rebuilder.
        //
        // This cache was built once, measured 40% SLOWER, and removed — because it was emptied
        // with Dictionary.Clear, which is O(capacity) rather than O(count). One huge declaration
        // inflated it and every later declaration paid to zero the oversized arrays. The saving
        // was always real; the clear cost more. See EmptyCache.
        if (!UseConstLevelCache)
            return InstantiateLevelsIn(value, c.LevelParams, _a.ConstLevels(constNode));

        var key = (c.Name.Value, _a.ConstLevelsId(constNode));
        if (_constLevelCache.TryGetValue(key, out ExprId hit))
        {
            LevelInstantiationHits++;
            return hit;
        }

        ExprId built = InstantiateLevelsIn(value, c.LevelParams, _a.ConstLevels(constNode));
        PrepareCacheInsert(ref _constLevelCache, ref _maxConstLevelCacheEntries);
        _constLevelCache[key] = built;
        return built;
    }

    private Dictionary<(int Name, uint Levels), ExprId> _constLevelCache = [];

    /// <summary>
    /// Whether the per-instance level-substitution cache is consulted. Off by default.
    /// </summary>
    /// <remarks>
    /// Kept, and disabled, because the finding is worth more than the feature. It does strictly
    /// less work — on a subset with no exhausted declaration, traversal steps are identical at
    /// 254,321,696 while intern probes fall 18% and fuel 39% — and it buys no measurable time.
    /// On the full corpus it is confounded by the exhausted declarations, and a same-binary A/B
    /// there was inconclusive: wall favoured it, CPU favoured its absence, on a machine that had
    /// drifted from 118s to 190s for an unchanged binary.
    ///
    /// A cache that must be invalidated on rollback is a correctness surface, and this branch has
    /// already had two bugs from exactly that. Unproven complexity in a trusted computing base is
    /// not worth carrying, so it stays off until something makes it demonstrably pay.
    /// </remarks>
    public bool UseConstLevelCache { get; set; }

    /// <inheritdoc cref="LevelInstantiationCalls"/>
    public long LevelInstantiationHits { get; private set; }

    private ExprId InstantiateConstLevels(ConstantInfo c, ReadOnlySpan<LevelId> levels)
    {
        ExprId value = c.Value ?? throw new InvalidOperationException("Constant has no value.");
        return InstantiateLevelsIn(value, c.LevelParams, levels);
    }

    /// <summary>
    /// Replaces universe parameters throughout a term.
    /// </summary>
    /// <remarks>
    /// Skips subterms flagged as containing no level parameter, which is the common case for
    /// monomorphic constants.
    /// </remarks>
    private ExprId InstantiateLevelsIn(ExprId e, NameId[] ps, ReadOnlySpan<LevelId> args)
    {
        if (ps.Length == 0) return e;
        if ((_a.Flags(e) & ExprTraits.HasLevelParam) == 0) return e;

        LevelInstantiationCalls++;
        return InstantiateLevelsCore(e, ps, args);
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

    private ExprId InstantiateLevelsCore(ExprId e, NameId[] ps, ReadOnlySpan<LevelId> args)
    {
        if ((_a.Flags(e) & ExprTraits.HasLevelParam) == 0) return e;

        // Counted separately because this is a second term rebuilder, entirely outside
        // Subst.Traverse, so none of its work appears in the traversal figures. Every delta
        // unfold of a universe-polymorphic constant rebuilds its whole body here.
        LevelInstantiationSteps++;
        Burn();

        switch (_a.Kind(e))
        {
            case ExprKind.Sort:
                return _a.Sort(_lv.InstantiateParams(_a.SortLevel(e), ps, args));

            case ExprKind.Const:
            {
                ReadOnlySpan<LevelId> us = _a.ConstLevels(e);
                var mapped = new LevelId[us.Length];
                for (int i = 0; i < us.Length; i++)
                    mapped[i] = _lv.InstantiateParams(us[i], ps, args);
                return _a.Const(_a.ConstName(e), mapped);
            }

            case ExprKind.App:
                return _a.App(
                    InstantiateLevelsCore(_a.AppFn(e), ps, args),
                    InstantiateLevelsCore(_a.AppArg(e), ps, args));

            case ExprKind.Lam:
                return _a.Lam(_a.BinderName(e),
                    InstantiateLevelsCore(_a.BindingDomain(e), ps, args),
                    InstantiateLevelsCore(_a.BindingBody(e), ps, args), _a.Binder(e));

            case ExprKind.ForallE:
                return _a.Forall(_a.BinderName(e),
                    InstantiateLevelsCore(_a.BindingDomain(e), ps, args),
                    InstantiateLevelsCore(_a.BindingBody(e), ps, args), _a.Binder(e));

            case ExprKind.LetE:
                return _a.Let(_a.BinderName(e),
                    InstantiateLevelsCore(_a.LetType(e), ps, args),
                    InstantiateLevelsCore(_a.LetValue(e), ps, args),
                    InstantiateLevelsCore(_a.LetBody(e), ps, args));

            case ExprKind.Proj:
                return _a.Proj(_a.ProjStruct(e), _a.ProjIndex(e),
                    InstantiateLevelsCore(_a.ProjExpr(e), ps, args));

            default:
                return e;
        }
    }

    // ---- inference -------------------------------------------------------

    /// <summary>Infers the type of a term.</summary>
    public ExprId Infer(ExprId e)
    {
        if (_inferCache.TryGetValue(e.Value, out ExprId cached))
        {
            InferCacheHits++;
            return cached;
        }

        InferCacheMisses++;
        ExprId result = InferCore(e);
        PrepareCacheInsert(ref _inferCache, ref _maxInferCacheEntries);
        _inferCache[e.Value] = result;
        return result;
    }

    private ExprId InferCore(ExprId e)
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
                ConstantInfo c = _env.Find(name)
                    ?? throw new TypeCheckException($"Unknown constant #{name.Value}.");

                ReadOnlySpan<LevelId> us = _a.ConstLevels(e);
                if (us.Length != c.LevelParams.Length)
                    throw new TypeCheckException(
                        $"Constant #{name.Value} takes {c.LevelParams.Length} universe parameters, given {us.Length}.");

                return InstantiateLevelsIn(c.Type, c.LevelParams, us);
            }

            case ExprKind.App:
            {
                // The spine is walked iteratively: a long application would otherwise recurse
                // once per argument, and real proof terms apply constants to many arguments.
                using Spine spine = SpineOf(e);
                ExprId type = Infer(spine.Head);
                int i = 0;
                while (i < spine.Count)
                {
                    ExprId fnType = Whnf(type);
                    if (_a.Kind(fnType) != ExprKind.ForallE)
                        throw new TypeCheckException(
                            $"Applied a term of non-function type at argument {i}.");

                    // Consume the visible forall telescope without substituting every argument
                    // through the whole remaining type. The old one-binder loop made a wide
                    // dependent application quadratic: each argument re-traversed every later
                    // domain and the result. Instantiate each domain from the accumulated
                    // arguments, then instantiate the residual type once.
                    var applied = new List<ExprId>();
                    ExprId cur = fnType;
                    while (i < spine.Count && _a.Kind(cur) == ExprKind.ForallE)
                    {
                        ExprId expected = InstantiateRev(_a.BindingDomain(cur), applied);
                        ExprId actual = Infer(spine[i]);
                        if (!IsDefEq(actual, expected))
                            throw new TypeCheckException(
                                $"Argument {i} has the wrong type.", _a, expected, actual);

                        applied.Add(spine[i]);
                        cur = _a.BindingBody(cur);
                        i++;
                    }

                    type = InstantiateRev(cur, applied);
                }

                return type;
            }

            case ExprKind.Lam:
            {
                // The whole lambda telescope at once. Taken one binder at a time — infer the
                // body, abstract the free variable, wrap a forall, and recurse outwards — the
                // accumulated body type is re-traversed once per binder, which is quadratic in
                // the nesting depth. Measured over the corpus, abstraction was 27.4 billion of
                // the 30 billion traversal steps, and 92% of that sat in a single deeply nested
                // proof.
                var names = new List<NameId>();
                var domains = new List<ExprId>();
                var infos = new List<BinderInfo>();
                var fvars = new List<uint>();

                // Each domain is instantiated with the variables collected so far, and the body
                // exactly once at the end. Instantiating the whole remaining body at every
                // binder — which is what one-at-a-time does — re-traverses it once per binder
                // and is quadratic in depth, the same defect as abstracting one at a time.
                var locals = new List<ExprId>();

                ExprId cur = e;
                while (_a.Kind(cur) == ExprKind.Lam)
                {
                    ExprId dom = InstantiateRev(_a.BindingDomain(cur), locals);
                    EnsureSort(dom);

                    ExprId local = PushLocal(dom);
                    names.Add(_a.BinderName(cur));
                    domains.Add(dom);
                    infos.Add(_a.Binder(cur));
                    fvars.Add(_a.FVarId(local));
                    locals.Add(local);

                    cur = _a.BindingBody(cur);
                }

                Span<uint> ids = CollectionsMarshal.AsSpan(fvars);
                ExprId result = Subst.Abstract(_a, Infer(InstantiateRev(cur, locals)), ids);

                // Each domain was instantiated with the free variables of the binders outside
                // it, so it is abstracted against exactly that prefix — which is what the
                // one-at-a-time version did implicitly by abstracting the growing term.
                for (int i = names.Count - 1; i >= 0; i--)
                {
                    ExprId dom = i > 0 ? Subst.Abstract(_a, domains[i], ids[..i]) : domains[i];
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

                ExprId cur = e;
                while (_a.Kind(cur) == ExprKind.ForallE)
                {
                    ExprId dom = InstantiateRev(_a.BindingDomain(cur), locals);
                    levels.Add(EnsureSort(dom));
                    locals.Add(PushLocal(dom));
                    cur = _a.BindingBody(cur);
                }

                LevelId level = EnsureSort(InstantiateRev(cur, locals));

                // imax is what makes Prop impredicative: a forall landing in Prop stays in
                // Prop no matter how large its domain. Folded outwards so the nesting matches
                // the one-at-a-time version exactly.
                for (int i = levels.Count - 1; i >= 0; i--)
                    level = _lv.IMax(levels[i], level);

                return _a.Sort(level);
            }

            case ExprKind.LetE:
            {
                ExprId type = _a.LetType(e);
                EnsureSort(type);

                ExprId valueType = Infer(_a.LetValue(e));
                if (!IsDefEq(valueType, type))
                    throw new TypeCheckException("A let binding's value does not match its declared type.");

                return Infer(Subst.Instantiate1(_a, _a.LetBody(e), _a.LetValue(e)));
            }

            case ExprKind.Lit:
            {
                LiteralValue lit = _a.Literal(e);
                NameId name = lit.Kind == LiteralKind.Nat ? NatName : StringName;
                if (name.IsAnonymous || !_env.Contains(name))
                    throw new TypeCheckException(
                        "Literals require Nat and String in the environment; register them with SetLiteralTypes.");
                return _a.Const(name, ReadOnlySpan<LevelId>.Empty);
            }

            case ExprKind.Proj:
                return InferProj(e);

            default:
                throw new TypeCheckException($"Cannot infer the type of kind {_a.Kind(e)}.");
        }
    }

    private NameId NatName { get; set; } = NameId.Anonymous;
    private NameId StringName { get; set; } = NameId.Anonymous;

    /// <summary>Names the constants literals are typed at, once they exist in the environment.</summary>
    public void SetLiteralTypes(NameId nat, NameId str)
    {
        NatName = nat;
        StringName = str;
    }

    /// <summary>Infers a term's type and requires it to be a universe, returning that universe.</summary>
    private LevelId EnsureSort(ExprId e)
    {
        ExprId type = Whnf(Infer(e));
        if (_a.Kind(type) != ExprKind.Sort)
            throw new TypeCheckException("Expected a type.");
        return _a.SortLevel(type);
    }

    // ---- definitional equality -------------------------------------------

    /// <summary>Decides definitional equality, as far as the algorithm is able.</summary>
    /// <remarks>
    /// Sound but incomplete, and not transitive. This is not a shortcoming of the
    /// implementation: typechecking in Lean is undecidable, reduction is not Church-Rosser,
    /// and strong normalization is false. The conformance target is behavioural.
    /// </remarks>
    public bool IsDefEq(ExprId x, ExprId y)
    {
        // Hash-consing makes this a complete test for structural alpha-equality, and it fires
        // constantly on real terms.
        if (x == y) return true;

        // Both answers are cached. A negative is as final as a positive here, because
        // IsDefEqCore does the whole job — congruence, unfolding and the normalization
        // fallback — before returning, and the cache is discarded whenever the environment
        // grows. Caching only positives was measured and changed nothing while costing about
        // a sixth of throughput.
        var key = (x.Value, y.Value);
        if (_defEqCache.TryGetValue(key, out bool cached))
        {
            DefEqCacheHits++;
            return cached;
        }

        DefEqCacheMisses++;

        bool result = IsDefEqCore(x, y);
        PrepareCacheInsert(ref _defEqCache, ref _maxDefEqCacheEntries);
        _defEqCache[key] = result;
        return result;
    }

    private bool IsDefEqCore(ExprId x, ExprId y)
    {
        IsDefEqCoreCalls++;
        Burn();

        if (++_defEqDepth > MaxDefEqDepth)
        {
            _defEqDepth--;
            throw new BudgetExceededException(
                $"Definitional equality exceeded its depth limit of {MaxDefEqDepth}.");
        }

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
    /// How deep definitional equality may nest before reporting exhaustion.
    /// </summary>
    /// <remarks>
    /// This recursion runs on the CLR stack, so without an explicit limit the real bound is the
    /// thread's stack size — and exceeding <i>that</i> raises StackOverflowException, which .NET
    /// cannot catch and which takes the process down with it.
    ///
    /// The step budget was accidentally standing in for this guard: it happened to run out
    /// first. Raising the budget twentyfold on the `Init` corpus proved the point by crashing
    /// with a 3.3-million-frame stack trace instead of reporting anything. A verdict of
    /// EXHAUSTED that in truth means "the step limit was reached before the stack limit" is not
    /// the answer it claims to be, and the two limits have to be separate for it to become one.
    /// </remarks>
    public int MaxDefEqDepth { get; set; } = 100_000;

    private bool IsDefEqBody(ExprId x, ExprId y)
    {
        x = WhnfCore(x);
        y = WhnfCore(y);
        if (x == y) return true;

        if (TryDefEqNatAddLiteralTails(x, y))
            return true;

        ExprKind kx = _a.Kind(x), ky = _a.Kind(y);

        if (kx == ExprKind.Sort && ky == ExprKind.Sort)
            return _lv.Equiv(_a.SortLevel(x), _a.SortLevel(y));

        if (kx == ExprKind.ForallE && ky == ExprKind.ForallE)
            return IsDefEqBinder(x, y);

        if (kx == ExprKind.Lam && ky == ExprKind.Lam)
            return IsDefEqBinder(x, y);

        // Eta: `fun x => f x` and `f` are the same function.
        if (kx == ExprKind.Lam && ky != ExprKind.Lam && TryEtaExpand(y, out ExprId etaY))
            return IsDefEq(x, etaY);
        if (ky == ExprKind.Lam && kx != ExprKind.Lam && TryEtaExpand(x, out ExprId etaX))
            return IsDefEq(etaX, y);

        if (kx == ExprKind.Lit && ky == ExprKind.Lit)
            return LiteralsEqual(_a.Literal(x), _a.Literal(y));

        // A literal and a constructor application denote the same number, so one side is
        // rewritten a single constructor deep to let the comparison proceed.
        if (kx == ExprKind.Lit && ky != ExprKind.Lit && TryExpandNatLit(x, out ExprId expandedX))
            return IsDefEq(expandedX, y);
        if (ky == ExprKind.Lit && kx != ExprKind.Lit && TryExpandNatLit(y, out ExprId expandedY))
            return IsDefEq(x, expandedY);

        // The same, for string literals, which denote `String.mk` applied to a list of chars.
        if (kx == ExprKind.Lit && ky != ExprKind.Lit && TryExpandStrLit(x, out ExprId strX))
            return IsDefEq(strX, y);
        if (ky == ExprKind.Lit && kx != ExprKind.Lit && TryExpandStrLit(y, out ExprId strY))
            return IsDefEq(x, strY);

        // Two projections of the same field are equal when their targets are.
        //
        // Necessary because a stuck projection is a normal form: `(t).0 a` cannot reduce
        // until `t` becomes a constructor application, and if `t` recurses on an opaque
        // variable it never will. Two such terms then meet with projections at the head,
        // where the only remaining question is whether the targets agree — and the atom
        // comparison, which handles sorts, constants and literals, reported them unequal.
        //
        // Recursing on the target is safe: it is a strict subterm, so this terminates.
        if (kx == ExprKind.Proj && ky == ExprKind.Proj
            && _a.ProjStruct(x) == _a.ProjStruct(y)
            && _a.ProjIndex(x) == _a.ProjIndex(y)
            && IsDefEq(_a.ProjExpr(x), _a.ProjExpr(y)))
            return true;

        // Structure eta, in whichever direction has the constructor application.
        if (TryStructEta(x, y, out ExprId etaStructY)) return IsDefEq(x, etaStructY);
        if (TryStructEta(y, x, out ExprId etaStructX)) return IsDefEq(etaStructX, y);

        // Structure eta in the degenerate case, where there is no constructor application to
        // trigger the rule above because the structure has no fields to build one from.
        if (IsDefEqUnitLike(x, y)) return true;

        // Any two proofs of the same proposition are equal. Checked late because it needs
        // inference, which is not free.
        if (IsProofIrrelevantlyEqual(x, y)) return true;

        if (IsDefEqSpine(x, y)) return true;

        // Last resort: normalize both sides fully and compare.
        //
        // Lazy delta chooses which side to unfold, by definition height. That heuristic is
        // what keeps ordinary comparisons cheap, but it is a heuristic: on a long chain of
        // class projections and instances it can walk one side past the point where the two
        // would have met. Falling back to plain weak head normalization costs nothing when
        // the fast path already succeeded, and it is sound because whnf preserves
        // definitional equality.
        //
        // Bounded, because the fallback re-enters the comparison it is backing up.
        if (_fallbackDepth >= MaxFallbackDepth)
        {
            ReductionsDeclinedThisDeclaration++;
        }
        else
        {
            _fallbackDepth++;
            try
            {
                ExprId fx = Whnf(x);
                ExprId fy = Whnf(y);
                if (fx != x || fy != y)
                    return IsDefEq(fx, fy);
            }
            finally { _fallbackDepth--; }
        }

        return false;
    }

    private int _fallbackDepth;

    /// <summary>Reusable buffer for the reversed beta-reduction argument window.</summary>
    private readonly List<ExprId> _betaArgs = [];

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

        _revArgs.Clear();
        for (int i = locals.Count - 1; i >= 0; i--) _revArgs.Add(locals[i]);
        return Subst.Instantiate(_a, e, CollectionsMarshal.AsSpan(_revArgs));
    }

    private readonly List<ExprId> _revArgs = [];
    /// <summary>
    /// How deep the normalize-both-sides fallback may nest. Settable so it can be switched
    /// off and the difference measured.
    /// </summary>
    /// <remarks>
    /// The fallback is bounded in <i>depth</i>, but one invocation is unbounded in <i>cost</i>:
    /// normalizing `Nat.add 2^31 x` for opaque `x` cannot use the literal acceleration, so it
    /// unfolds into structural recursion and walks 2^31 successors. Whether that is what the
    /// four exhausted declarations are paying for is a question this setting answers.
    /// </remarks>
    public int MaxFallbackDepth { get; set; } = 4;

    private bool IsDefEqBinder(ExprId x, ExprId y)
    {
        ExprId dx = _a.BindingDomain(x), dy = _a.BindingDomain(y);
        if (!IsDefEq(dx, dy)) return false;

        ExprId fv = PushLocal(dx);
        return IsDefEq(
            Subst.Instantiate1(_a, _a.BindingBody(x), fv),
            Subst.Instantiate1(_a, _a.BindingBody(y), fv));
    }

    private bool TryEtaExpand(ExprId e, out ExprId result)
    {
        result = default;

        ExprId type;
        try { type = Whnf(Infer(e)); }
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

    private bool IsProofIrrelevantlyEqual(ExprId x, ExprId y)
    {
        ProofIrrelevanceChecks++;

        ExprId tx, ty;
        try
        {
            tx = Infer(x);
            ty = Infer(y);
        }
        catch (TypeCheckException) { return false; }

        if (!IsProp(tx)) return false;
        return IsDefEq(tx, ty);
    }

    private bool IsProp(ExprId type)
    {
        try
        {
            ExprId sort = Whnf(Infer(type));
            return _a.Kind(sort) == ExprKind.Sort && _lv.IsZero(_lv.Normalize(_a.SortLevel(sort)));
        }
        catch (TypeCheckException) { return false; }
    }

    /// <summary>
    /// Compares two application spines, unfolding definitions only when it must.
    /// </summary>
    /// <remarks>
    /// Lazy delta: when both heads are constants, unfold the taller one first. Unfolding both
    /// eagerly is the classic performance cliff, and when the heads are the same constant it
    /// is usually cheaper to compare arguments than to unfold at all.
    /// </remarks>
    private bool IsDefEqSpine(ExprId x, ExprId y)
    {
        bool unfolded = false;

        while (true)
        {
            Burn();

            using Spine ax = SpineOf(x);
            using Spine ay = SpineOf(y);
            ExprId hx = ax.Head;
            ExprId hy = ay.Head;

            bool cx = _a.Kind(hx) == ExprKind.Const;
            bool cy = _a.Kind(hy) == ExprKind.Const;

            if (cx && cy && _a.ConstName(hx) == _a.ConstName(hy) && ax.Count == ay.Count)
            {
                // Same head: try congruence before unfolding anything.
                if (LevelsEquiv(_a.ConstLevels(hx), _a.ConstLevels(hy)) && ArgsDefEq(ax, ay))
                    return true;
            }

            ConstantInfo? dx = cx ? _env.Find(_a.ConstName(hx)) : null;
            ConstantInfo? dy = cy ? _env.Find(_a.ConstName(hy)) : null;

            bool canX = dx is not null && dx.IsDeltaCandidate;
            bool canY = dy is not null && dy.IsDeltaCandidate;

            if (!canX && !canY)
            {
                // A numeral can still meet a constructor here. Delta unfolding routinely
                // produces one — `OfNat.ofNat Nat 0 (instOfNatNat 0)` reduces to the literal
                // 0, which then has to meet `Nat.zero`. The expansion in IsDefEqCore does not
                // help, because once lazy delta has entered this loop it never returns there.
                if (_a.Kind(hx) == ExprKind.Lit && _a.Kind(hy) != ExprKind.Lit
                    && TryExpandNatLit(hx, out ExprId litX))
                    return IsDefEq(Rebuild(litX, in ax, 0), y);

                if (_a.Kind(hy) == ExprKind.Lit && _a.Kind(hx) != ExprKind.Lit
                    && TryExpandNatLit(hy, out ExprId litY))
                    return IsDefEq(x, Rebuild(litY, in ay, 0));

                // Unfolding can turn a constant into a binder — `Not p` becomes `p -> False`
                // — and a binder is not an atom. Hand those back to the general comparison,
                // which knows how to descend under them. Only after progress, so that a pair
                // which never unfolded cannot bounce between the two functions forever; and
                // the general comparison routes binders to IsDefEqBinder rather than back
                // here, so the return trip is bounded.
                if (unfolded && (IsCompound(hx) || IsCompound(hy)))
                    return IsDefEqCore(x, y);

                // Nothing left to unfold, so the heads decide it.
                //
                // The heads must be compared *directly* rather than by calling back into
                // IsDefEq. Two distinct atoms — say two different free variables — would
                // otherwise re-enter this same function with the same arguments and recur
                // until the stack died, which is exactly what happened the first time.
                if (ax.Count != ay.Count) return false;
                if (!IsDefEqAtom(hx, hy)) return false;
                return ArgsDefEq(ax, ay);
            }

            unfolded = true;

            // Unfold the taller definition, so that the shorter one is not walked past.
            bool unfoldX = !canY || (canX && dx!.Height >= dy!.Height);
            if (unfoldX)
                x = WhnfCore(Rebuild(InstantiateConstLevels(dx!, hx), in ax, 0));
            else
                y = WhnfCore(Rebuild(InstantiateConstLevels(dy!, hy), in ay, 0));

            if (x == y) return true;
        }
    }

    /// <summary>
    /// Compares two irreducible heads without re-entering the spine comparison.
    /// </summary>
    /// <remarks>
    /// Terminating by construction: every case either answers directly or reports inequality.
    /// Nothing here recurses.
    /// </remarks>
    /// <summary>True when a head is a binder or projection rather than an atom.</summary>
    private bool IsCompound(ExprId e)
        => _a.Kind(e) is ExprKind.Lam or ExprKind.ForallE or ExprKind.LetE or ExprKind.Proj;

    private bool IsDefEqAtom(ExprId x, ExprId y)
    {
        if (x == y) return true;

        ExprKind k = _a.Kind(x);
        if (k != _a.Kind(y)) return false;

        return k switch
        {
            ExprKind.Sort => _lv.Equiv(_a.SortLevel(x), _a.SortLevel(y)),
            ExprKind.Const => _a.ConstName(x) == _a.ConstName(y)
                              && LevelsEquiv(_a.ConstLevels(x), _a.ConstLevels(y)),
            ExprKind.Lit => LiteralsEqual(_a.Literal(x), _a.Literal(y)),

            // A stuck projection is a normal form, and two of them are equal when they take
            // the same field of equal targets. The target is a strict subterm, so this
            // terminates.
            ExprKind.Proj => _a.ProjStruct(x) == _a.ProjStruct(y)
                             && _a.ProjIndex(x) == _a.ProjIndex(y)
                             && IsDefEq(_a.ProjExpr(x), _a.ProjExpr(y)),

            // Free and bound variables are interned, so distinct ids are distinct variables.
            _ => false,
        };
    }

    private bool LevelsEquiv(ReadOnlySpan<LevelId> a, ReadOnlySpan<LevelId> b)
    {
        if (a.Length != b.Length) return false;
        for (int i = 0; i < a.Length; i++)
            if (!_lv.Equiv(a[i], b[i])) return false;
        return true;
    }

    private bool ArgsDefEq(in Spine a, in Spine b)
    {
        if (a.Count != b.Count) return false;
        for (int i = 0; i < a.Count; i++)
            if (!IsDefEq(a[i], b[i])) return false;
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
    public ConstantInfo AddDeclaration(
        ConstantKind kind,
        NameId name,
        NameId[] levelParams,
        ExprId type,
        ExprId? value,
        ReducibilityKind reducibility = ReducibilityKind.Regular)
    {
        ArgumentNullException.ThrowIfNull(levelParams);
        ResetFuel(FuelPerDeclaration);

        if (_env.Contains(name))
            throw new TypeCheckException($"Constant #{name.Value} is already declared.");

        CheckNoDuplicateLevelParams(levelParams);
        CheckLevelParamsDeclared(levelParams, type);
        if (value is { } declaredValue)
            CheckLevelParamsDeclared(levelParams, declaredValue);

        // Everything built from here to the end of the check is scratch: the declaration's own
        // type and value were built by the reader and sit below this mark, and nothing else
        // created while checking outlives the answer.
        ExprArena.ArenaMark mark = _a.Mark();
        long aTotal = GC.GetAllocatedBytesForCurrentThread();
        try
        {
            // The declared type must itself be a type.
            long a0 = GC.GetAllocatedBytesForCurrentThread();
            LevelId typeLevel = EnsureSort(type);
            // A theorem states a proposition. Without this a "theorem" could be data, and
            // everything that treats theorems as irrelevant would be treating data that way.
            if (kind == ConstantKind.Theorem && !_lv.IsZero(_lv.Normalize(typeLevel)))
                throw new TypeCheckException($"The type of theorem #{name.Value} is not a proposition.");
            long a1 = GC.GetAllocatedBytesForCurrentThread();
            AllocEnsureSort += a1 - a0;

            if (value is { } v)
            {
                ExprId inferred = Infer(v);
                long a2 = GC.GetAllocatedBytesForCurrentThread();
                AllocInfer += a2 - a1;

                bool ok = IsDefEq(inferred, type);
                AllocIsDefEq += GC.GetAllocatedBytesForCurrentThread() - a2;

                if (!ok)
                    throw new TypeCheckException(
                        $"The value of #{name.Value} does not have its declared type.",
                        _a, type, inferred);
            }
            else if (kind is ConstantKind.Definition or ConstantKind.Theorem)
            {
                throw new TypeCheckException($"#{name.Value} is a {kind} but has no value.");
            }

            long a3 = GC.GetAllocatedBytesForCurrentThread();
            uint height = value is { } hv ? _env.HeightOf(_a, type, hv) : _env.HeightOf(_a, type);
            AllocHeight += GC.GetAllocatedBytesForCurrentThread() - a3;
            long a4 = GC.GetAllocatedBytesForCurrentThread();
            var info = new ConstantInfo(kind, name, levelParams, type, value, reducibility, height);
            _env.Add(info);
            InvalidateEnvironmentCaches();
            RecordAcceptedWork(name);
            AllocTail += GC.GetAllocatedBytesForCurrentThread() - a4;
            return info;
        }
        finally
        {
            // On every exit, including failure. Debris is not spread evenly across a library —
            // it is concentrated in the declarations that do not finish. Exempting failures to
            // protect their diagnostics was measured on `Init` and cost almost the entire
            // saving: four declarations that exhaust their fuel had produced 231 million of the
            // 237 million surviving nodes between them.
            long aR = GC.GetAllocatedBytesForCurrentThread();
            if (RollbackScratchPerDeclaration)
            {
                DiscardAllTermCaches();
                _a.RollbackTo(mark);
                AllocRollback += GC.GetAllocatedBytesForCurrentThread() - aR;
            }

            AllocAddDeclaration += GC.GetAllocatedBytesForCurrentThread() - aTotal;
        }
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
    /// of the delta loop are not recorded, and <c>IsDefEqSpine</c> calls <c>WhnfCore</c> directly
    /// and so never consults it at all.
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
        EmptyCache(ref _whnfCache);
        EmptyCache(ref _defEqCache);
        EmptyCache(ref _inferCache);
        EmptyCache(ref _constLevelCache);
        _fvarTypes.Clear();
        if (_fvarTypes.Capacity > LocalContextTrimThreshold)
            _fvarTypes.Capacity = LocalContextRetentionLimit;
        Subst.TrimRetainedPools();
    }

    /// <summary>
    /// Requires every universe parameter occurring in a term to be one the declaration lists.
    /// </summary>
    /// <remarks>
    /// A level parameter that is not declared is not a parameter of anything: a later
    /// declaration that happens to declare the same name would silently capture it, and the
    /// constant would have no fixed universe. Walks the term once as a DAG.
    /// </remarks>
    internal void CheckLevelParamsDeclared(NameId[] declared, ExprId root)
    {
        var seen = new HashSet<uint>();
        var seenLevels = new HashSet<int>();
        var stack = new Stack<ExprId>();
        stack.Push(root);
        while (stack.Count > 0)
        {
            ExprId e = stack.Pop();
            if (!seen.Add(e.Value)) continue;

            switch (_a.Kind(e))
            {
                case ExprKind.Sort:
                    CheckLevelDeclared(declared, _a.SortLevel(e), seenLevels);
                    break;
                case ExprKind.Const:
                    foreach (LevelId level in _a.ConstLevels(e))
                        CheckLevelDeclared(declared, level, seenLevels);
                    break;
                case ExprKind.App:
                    stack.Push(_a.AppFn(e));
                    stack.Push(_a.AppArg(e));
                    break;
                case ExprKind.Lam:
                case ExprKind.ForallE:
                    stack.Push(_a.BindingDomain(e));
                    stack.Push(_a.BindingBody(e));
                    break;
                case ExprKind.LetE:
                    stack.Push(_a.LetType(e));
                    stack.Push(_a.LetValue(e));
                    stack.Push(_a.LetBody(e));
                    break;
                case ExprKind.Proj:
                    stack.Push(_a.ProjExpr(e));
                    break;
                case ExprKind.MVar:
                    throw new TypeCheckException("A metavariable reached the kernel.");
            }
        }
    }

    private void CheckLevelDeclared(NameId[] declared, LevelId root, HashSet<int> seen)
    {
        if (!_lv.HasParam(root) && !_lv.HasMVar(root)) return;

        var stack = new Stack<LevelId>();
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

    private static void CheckNoDuplicateLevelParams(NameId[] levelParams)
    {
        for (int i = 0; i < levelParams.Length; i++)
            for (int j = i + 1; j < levelParams.Length; j++)
                if (levelParams[i] == levelParams[j])
                    throw new TypeCheckException("Duplicate universe parameter.");
    }
}
