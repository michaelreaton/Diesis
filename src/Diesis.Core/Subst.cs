using System;
using System.Collections.Generic;

namespace Diesis;

/// <summary>Deterministic accounting for substitution traversal state retained by one thread.</summary>
/// <remarks>
/// Stack bytes are exact for the value-type backing arrays. Dictionary bytes are an estimate:
/// the runtime keeps its private entry layout, so the reported value uses the dictionary's
/// public capacity and the current key/value layout rather than reflection or runtime-specific
/// implementation details.
/// </remarks>
public readonly record struct SubstRetention(
    long TrackedBytes,
    long WorkStackBytes,
    long ResultStackBytes,
    long MemoBytes,
    int PooledSlots,
    long PoolReleases,
    long PoolTrims = 0);

/// <summary>
/// Substitution over terms: instantiation of bound variables, lifting, and abstraction of
/// free variables.
/// </summary>
/// <remarks>
/// <para>
/// Every traversal here uses an explicit worklist stack. This is not a preference. C# has
/// no tail-call elimination and the default thread stack on Windows is 1 MB — eight times
/// smaller than a typical native default — while real Mathlib terms nest deeply enough to
/// exhaust it. A <see cref="StackOverflowException"/> in .NET is uncatchable and kills the
/// process, so recursion here is not a risk to be monitored, it is a defect.
/// </para>
/// <para>
/// The dominant optimization is the cached loose-bvar range: a subterm with no loose bound
/// variables cannot be affected by instantiation, so the traversal returns it untouched
/// without descending. On real terms this prunes the overwhelming majority of the walk.
/// </para>
/// </remarks>
public static class Subst
{
    // Small beta reductions dominate call count and do not justify a dictionary. A traversal
    // that reaches this many visits is already expensive enough to pay for lazy DAG collapse.
    private const long AdaptiveMemoVisitThreshold = 4_096;
    private const long NeverMemoize = long.MaxValue;

    /// <summary>
    /// Traversal work at which a pooled slot is considered a one-off high-water allocation.
    /// </summary>
    /// <remarks>
    /// The normal path remains allocation-free after its first use. A traversal this large is
    /// exceptional relative to beta reduction, and releasing its backing arrays prevents one
    /// declaration from setting the process's permanent substitution footprint.
    /// </remarks>
    public const long LargeTraversalSteps = 1_000_000;

    // Keep the ordinary path warm, but do not let a declaration-local high-water traversal leave
    // tens of megabytes in the thread-static pools after the declaration cleanup boundary.
    // The four-times capacity hysteresis avoids reallocating when a workload hovers near a limit.
    private const int StackRetentionLimit = 16_384;
    private const int StackTrimThreshold = StackRetentionLimit * 4;
    private const int MemoRetentionLimit = 4_096;
    private const int MemoTrimThreshold = MemoRetentionLimit * 4;

    private const int WorkItemBytes = 12;
    private const int ResultItemBytes = 4;
    private const long ResourceCheckInterval = 256;

    /// <summary>Decides which subtrees a traversal can skip and how it rewrites leaves.</summary>
    private interface INodeMap
    {
        /// <summary>True when the subtree is provably unchanged and need not be entered.</summary>
        /// <remarks>
        /// Takes the traversal depth, which is what makes it worth asking. A subterm whose loose
        /// bound variables all sit below the current depth is bound by binders the traversal has
        /// already entered — substitution and lifting both leave it exactly as it is — so the
        /// whole subtree can be returned untouched. Without the depth the test can only recognise
        /// closed terms, which is a far smaller set.
        /// </remarks>
        bool Skip(ExprArena a, ExprId e, int depth);

        /// <summary>Rewrites a leaf. Returns false to fall through to structural traversal.</summary>
        bool TryMapLeaf(ExprArena a, ExprId e, int depth, out ExprId result);
    }

    /// <summary>Replaces loose bvars 0..n-1 with the given arguments.</summary>
    /// <remarks>
    /// Reads the caller's arguments in place. It used to copy them into an array rented from a
    /// shared <see cref="System.Buffers.ArrayPool{T}"/>, whose renting and returning were 2.2% of
    /// the samples on the first 100,000 declarations of Mathlib.
    /// </remarks>
    private readonly ref struct Instantiator(ReadOnlySpan<ExprId> args, Counters counters) : INodeMap
    {
        private readonly ReadOnlySpan<ExprId> _args = args;

        // LooseBVars is one past the largest loose index, so `<= depth` means every loose
        // variable in the subtree has index < depth — the `index < depth` branch below, which
        // returns the node unchanged. Nothing in the subtree can move.
        public bool Skip(ExprArena a, ExprId e, int depth) => a.LooseBVars(e) <= (uint)depth;

        public bool TryMapLeaf(ExprArena a, ExprId e, int depth, out ExprId result)
        {
            if (a.Kind(e) != ExprKind.BVar) { result = default; return false; }

            uint index = a.BVarIndex(e);
            if (index < (uint)depth)
            {
                // Bound by a binder the traversal has entered; untouched.
                counters.InstantiateInert++;
                result = e;
            }
            else if (index - (uint)depth < (uint)_args.Length)
            {
                // The argument moves under `depth` binders, so its own loose variables lift.
                counters.InstantiateSubstituted++;
                result = Lift(a, _args[(int)(index - (uint)depth)], depth);
            }
            else
            {
                // Points past the substituted window; close the gap the arguments left.
                counters.InstantiateRenumbered++;
                result = a.BVar(index - (uint)_args.Length);
            }

            return true;
        }
    }

    /// <summary>Replaces one loose bound variable without allocating an argument array.</summary>
    private readonly struct SingleInstantiator(ExprId arg, Counters counters) : INodeMap
    {
        public bool Skip(ExprArena a, ExprId e, int depth)
            => a.LooseBVars(e) <= (uint)depth;

        public bool TryMapLeaf(ExprArena a, ExprId e, int depth, out ExprId result)
        {
            if (a.Kind(e) != ExprKind.BVar) { result = default; return false; }

            uint index = a.BVarIndex(e);
            if (index < (uint)depth)
            {
                counters.InstantiateInert++;
                result = e;
            }
            else if (index == (uint)depth)
            {
                counters.InstantiateSubstituted++;
                result = Lift(a, arg, depth);
            }
            else
            {
                counters.InstantiateRenumbered++;
                result = a.BVar(index - 1);
            }

            return true;
        }
    }

    /// <summary>Replaces the two outermost bound variables without scratch storage.</summary>
    private readonly struct PairInstantiator(ExprId first, ExprId second, Counters counters) : INodeMap
    {
        public bool Skip(ExprArena a, ExprId e, int depth)
            => a.LooseBVars(e) <= (uint)depth;

        public bool TryMapLeaf(ExprArena a, ExprId e, int depth, out ExprId result)
        {
            if (a.Kind(e) != ExprKind.BVar) { result = default; return false; }

            uint index = a.BVarIndex(e);
            if (index < (uint)depth)
            {
                counters.InstantiateInert++;
                result = e;
                return true;
            }

            uint relative = index - (uint)depth;
            if (relative < 2)
            {
                counters.InstantiateSubstituted++;
                result = Lift(a, relative == 0 ? first : second, depth);
            }
            else
            {
                counters.InstantiateRenumbered++;
                result = a.BVar(index - 2);
            }

            return true;
        }
    }

    /// <summary>Shifts loose bvars up by a fixed amount.</summary>
    private readonly struct Lifter(int amount) : INodeMap
    {
        // Same reasoning as Instantiator: a loose index below depth takes the `index < depth`
        // branch and is returned as-is, so a subtree with no index at or above depth is inert.
        public bool Skip(ExprArena a, ExprId e, int depth) => amount == 0 || a.LooseBVars(e) <= (uint)depth;

        public bool TryMapLeaf(ExprArena a, ExprId e, int depth, out ExprId result)
        {
            if (a.Kind(e) != ExprKind.BVar) { result = default; return false; }
            uint index = a.BVarIndex(e);
            result = index < (uint)depth ? e : a.BVar(index + (uint)amount);
            return true;
        }
    }

    /// <summary>Replaces the given free variables with bound variables.</summary>
    private readonly ref struct Abstractor(ReadOnlySpan<uint> fvars, uint minFVar, Counters counters) : INodeMap
    {
        private readonly ReadOnlySpan<uint> _fvars = fvars;

        // Note the different skip condition: abstraction targets free variables, which can
        // occur inside terms that are closed with respect to bound variables.
        //
        // The second half is what makes it cheap. `!HasFVar` cannot tell which variables a
        // subterm holds, so a term mentioning any free variable was entered even when it
        // mentioned none of the targets — measured at 0.03% productive over the corpus, 6.9
        // billion nodes walked for 2 million rewrites. A subtree whose largest id is below the
        // smallest target cannot contain a target and is rejected without being entered; and
        // free variables are numbered in the order binders are first entered, a binder after
        // the ones around it, so that is what the terms from outside the targets' binders are.
        public bool Skip(ExprArena a, ExprId e, int depth)
            => !a.HasFVar(e) || a.MaxFVarPlus1(e) <= minFVar;

        public bool TryMapLeaf(ExprArena a, ExprId e, int depth, out ExprId result)
        {
            if (a.Kind(e) != ExprKind.FVar) { result = default; return false; }

            uint id = a.FVarId(e);
            counters.AbstractFVarsSeen++;
            for (int i = 0; i < _fvars.Length; i++)
            {
                if (_fvars[i] == id)
                {
                    counters.AbstractHits++;
                    // Last listed variable becomes index 0, matching the order binders are
                    // reintroduced by the caller.
                    result = a.BVar((uint)(depth + _fvars.Length - 1 - i));
                    return true;
                }
            }

            result = e;
            return true;
        }
    }

    /// <summary>
    /// Instantiates the outermost bound variables of <paramref name="body"/>, so that
    /// <c>args[0]</c> replaces de Bruijn index 0.
    /// </summary>
    public static ExprId Instantiate(ExprArena a, ExprId body, ReadOnlySpan<ExprId> args)
    {
        ArgumentNullException.ThrowIfNull(a);
        if (args.Length == 0) return body;

        Counters c = Current;
        long before = c.TraverseSteps;
        long memoBefore = c.TraverseMemoHits;
        ExprId r;
        if (args.Length == 1)
        {
            r = Traverse(
                a,
                c,
                body,
                new SingleInstantiator(args[0], c),
                memoizeAfterVisits: AdaptiveMemoVisitThreshold);
        }
        else if (args.Length == 2)
        {
            r = Traverse(
                a,
                c,
                body,
                new PairInstantiator(args[0], args[1], c),
                memoizeAfterVisits: 0);
        }
        else
        {
            r = Traverse(
                a,
                c,
                body,
                new Instantiator(args, c),
                memoizeAfterVisits: 0);
        }

        c.StepsInstantiate += c.TraverseSteps - before;
        c.InstantiateMemoHits += c.TraverseMemoHits - memoBefore;
        return r;
    }

    /// <summary>Instantiates a single bound variable — the beta-reduction case.</summary>
    public static ExprId Instantiate1(ExprArena a, ExprId body, ExprId arg)
    {
        ArgumentNullException.ThrowIfNull(a);
        Counters c = Current;
        c.Instantiate1Calls++;

        long before = c.TraverseSteps;
        long memoBefore = c.TraverseMemoHits;
        ExprId r = Traverse(
            a,
            c,
            body,
            new SingleInstantiator(arg, c),
            memoizeAfterVisits: AdaptiveMemoVisitThreshold);
        c.StepsInstantiate1 += c.TraverseSteps - before;
        c.Instantiate1MemoHits += c.TraverseMemoHits - memoBefore;
        return r;
    }

    /// <summary>
    /// Traversal work split by entry point.
    /// </summary>
    /// <remarks>
    /// One accepted declaration accounts for 92% of the corpus's traversal steps, and knowing
    /// <i>which kind</i> of substitution burns them decides the fix: beta reduction, recursor
    /// instantiation, lifting under binders and abstraction have nothing in common.
    /// </remarks>
    public static long StepsInstantiate => Current.StepsInstantiate;

    /// <inheritdoc cref="StepsInstantiate"/>
    public static long StepsInstantiate1 => Current.StepsInstantiate1;

    /// <inheritdoc cref="StepsInstantiate"/>
    public static long StepsLift => Current.StepsLift;

    /// <inheritdoc cref="StepsInstantiate"/>
    public static long StepsAbstract => Current.StepsAbstract;

    /// <summary>
    /// Abstraction calls and the total variables abstracted, to read steps-per-call.
    /// </summary>
    /// <remarks>
    /// Distinguishes the two shapes that a large step count can have: many small abstractions,
    /// which points at a caller invoking it in a loop, or few enormous ones, which points at the
    /// terms themselves. They need opposite fixes.
    /// </remarks>
    public static long AbstractCalls => Current.AbstractCalls;

    /// <inheritdoc cref="AbstractCalls"/>
    public static long AbstractVars => Current.AbstractVars;

    /// <summary>
    /// Free variables abstraction actually rewrote, against the nodes it walked to find them.
    /// </summary>
    /// <remarks>
    /// The skip test is <c>!HasFVar</c>, which is blind to <i>which</i> variables: a subterm
    /// holding any free variable at all is entered, even when it holds none of the targets. If
    /// the hits are negligible against the steps, almost the whole traversal is wasted and the
    /// fix is a sharper skip test rather than a faster walk.
    /// </remarks>
    public static long AbstractHits => Current.AbstractHits;

    /// <inheritdoc cref="AbstractHits"/>
    public static long AbstractFVarsSeen => Current.AbstractFVarsSeen;

    /// <summary>
    /// What instantiation did at each bound variable it reached.
    /// </summary>
    /// <remarks>
    /// Substituted and renumbered are both real work — the second is why a subterm must be
    /// rebuilt even when it contains none of the arguments. Inert means the variable was bound
    /// inside the traversal and nothing happened. A large inert share would mean the skip test
    /// is letting the walk into subtrees it need not enter; a small one means the remaining
    /// traversal is necessary and only a different representation could remove it.
    /// </remarks>
    public static long InstantiateSubstituted => Current.InstantiateSubstituted;

    /// <inheritdoc cref="InstantiateSubstituted"/>
    public static long InstantiateRenumbered => Current.InstantiateRenumbered;

    /// <inheritdoc cref="InstantiateSubstituted"/>
    public static long InstantiateInert => Current.InstantiateInert;

    /// <summary>
    /// Results reused by per-traversal memoization, counted at the generic traversal and
    /// instantiation entry points.
    /// </summary>
    /// <remarks>
    /// Multi-argument instantiation memoizes immediately. Single-argument instantiation activates
    /// its memo only after <see cref="AdaptiveMemoVisitThreshold"/> visits, so ordinary beta
    /// reductions retain the lower-overhead path while pathological shared DAGs stop expanding
    /// as trees. Lifting and abstraction use the same adaptive threshold.
    /// </remarks>
    public static long TraverseMemoHits => Current.TraverseMemoHits;

    /// <inheritdoc cref="TraverseMemoHits"/>
    public static long InstantiateMemoHits => Current.InstantiateMemoHits;

    /// <inheritdoc cref="TraverseMemoHits"/>
    public static long Instantiate1MemoHits => Current.Instantiate1MemoHits;

    /// <inheritdoc cref="TraverseMemoHits"/>
    public static long LiftMemoHits => Current.LiftMemoHits;

    /// <inheritdoc cref="TraverseMemoHits"/>
    public static long AbstractMemoHits => Current.AbstractMemoHits;

    /// <summary>
    /// Whether to count revisits of the same (node, depth) inside one traversal.
    /// </summary>
    /// <remarks>
    /// Off by default: it costs a hash-set insert per step, which is far more than the step. It
    /// exists to answer one question — hash-consing makes terms DAGs, and this traversal walks
    /// them as trees, so a subterm shared <i>n</i> ways is processed <i>n</i> times. If revisits
    /// dominate, a per-traversal memo keyed on (node, depth) collapses the tree back to the DAG.
    /// </remarks>
    public static bool MeasureSharing { get; set; }

    /// <inheritdoc cref="MeasureSharing"/>
    public static long RevisitedSteps => Current.RevisitedSteps;

    private static readonly HashSet<(uint Node, int Depth)> _seen = new();

    /// <summary>
    /// Whether the traversal stacks are reused. On by default; off makes the before-and-after
    /// comparison possible inside one binary, which matters because wall clock on a busy machine
    /// swings far more than the effect being measured.
    /// </summary>
    public static bool PoolStacks { get; set; } = true;

    /// <summary>Budget polled by substitution traversals on the current thread.</summary>
    /// <remarks>
    /// The checker sets this ambient seam when it is constructed. It is thread-local because the
    /// traversal pools are thread-local; parallel checking will need an explicit per-checker
    /// context before it can safely share this state.
    /// </remarks>
    [ThreadStatic] private static IResourceBudget? _resourceBudget;

    public static IResourceBudget? ResourceBudget
    {
        get => _resourceBudget;
        set => _resourceBudget = value;
    }

    /// <summary>Number of high-water pool slots released after large traversals.</summary>
    public static long PoolReleases => Current.PoolReleases;

    /// <summary>Number of medium high-water pool slots trimmed to warm capacities.</summary>
    public static long PoolTrims => Current.PoolTrims;

    /// <summary>Current deterministic estimate of retained substitution pool storage.</summary>
    public static SubstRetention RetainedBytes => MeasureRetention();

    /// <summary>Exact call counts, for attributing allocation without sampling.</summary>
    public static long Instantiate1Calls => Current.Instantiate1Calls;

    /// <inheritdoc cref="Instantiate1Calls"/>
    public static long TraverseCalls => Current.TraverseCalls;

    /// <summary>Nodes popped across all traversals — the actual work, not the call count.</summary>
    public static long TraverseSteps => Current.TraverseSteps;

    /// <inheritdoc cref="Instantiate1Calls"/>
    public static long TraverseFallbackCalls => Current.TraverseFallbackCalls;

    /// <summary>Shifts every loose bound variable up by <paramref name="amount"/>.</summary>
    public static ExprId Lift(ExprArena a, ExprId e, int amount)
    {
        ArgumentNullException.ThrowIfNull(a);
        ArgumentOutOfRangeException.ThrowIfNegative(amount);
        if (amount == 0) return e;

        Counters c = Current;
        long before = c.TraverseSteps;
        long memoBefore = c.TraverseMemoHits;
        ExprId r = Traverse(
            a,
            c,
            e,
            new Lifter(amount),
            memoizeAfterVisits: AdaptiveMemoVisitThreshold);
        c.StepsLift += c.TraverseSteps - before;
        c.LiftMemoHits += c.TraverseMemoHits - memoBefore;
        return r;
    }

    /// <summary>
    /// Replaces the listed free variables with bound variables, innermost last, ready for
    /// binders to be wrapped around the result.
    /// </summary>
    public static ExprId Abstract(ExprArena a, ExprId e, ReadOnlySpan<uint> fvarIds)
    {
        ArgumentNullException.ThrowIfNull(a);
        if (fvarIds.Length == 0) return e;

        Counters c = Current;
        c.AbstractCalls++;
        c.AbstractVars += fvarIds.Length;

        uint minFVar = uint.MaxValue;
        for (int i = 0; i < fvarIds.Length; i++)
            if (fvarIds[i] < minFVar) minFVar = fvarIds[i];

        long before = c.TraverseSteps;
        long memoBefore = c.TraverseMemoHits;
        ExprId r = Traverse(
            a,
            c,
            e,
            new Abstractor(fvarIds, minFVar, c),
            memoizeAfterVisits: AdaptiveMemoVisitThreshold);
        c.StepsAbstract += c.TraverseSteps - before;
        c.AbstractMemoHits += c.TraverseMemoHits - memoBefore;
        return r;
    }

    private enum Stage : byte
    {
        Visit = 0,
        Rebuild = 1,
    }

    /// <summary>
    /// Rebuilds a term under a node map, iteratively.
    /// </summary>
    /// <remarks>
    /// Children are pushed so that they pop in source order, which puts their results on the
    /// result stack in the same order; the rebuild step therefore pops them in reverse.
    /// </remarks>
    private const int PoolDepth = 8;

    [ThreadStatic] private static Stack<(ExprId Node, int Depth, Stage Stage)>?[]? _workPool;
    [ThreadStatic] private static Stack<ExprId>?[]? _resultPool;
    [ThreadStatic] private static TraversalMemo?[]? _memoPool;
    [ThreadStatic] private static int _nesting;

    private static ExprId Traverse<TMap>(
        ExprArena a,
        Counters c,
        ExprId root,
        TMap map,
        long memoizeAfterVisits = NeverMemoize)
        where TMap : struct, INodeMap, allows ref struct
    {
        // The two stacks are reused rather than allocated per call. This runs on every beta
        // reduction and every instantiation, and for a term of N nodes the work stack grows to
        // O(N) — reallocating its backing array on the way — so a single traversal of a large
        // term costs tens of kilobytes. Measured at roughly 10 KB per inference step, which is
        // where the bulk of the run's 49 GB was going.
        //
        // Indexed by nesting depth, because Traverse re-enters itself: `Instantiator` lifts the
        // argument it substitutes, and `Lift` is another traversal. A single shared pair of
        // stacks would be corrupted by the inner call. Beyond the pooled depth it falls back to
        // allocating, so correctness does not depend on the bound being generous enough.
        // A root the map skips is its own result, as the first visit below would find; taking
        // that answer here spares the setup, which for a closed term is all of the cost. It is
        // still one call and one node visited, so every count and ceiling reads as before.
        if (map.Skip(a, root, 0))
        {
            c.TraverseCalls++;
            c.TraverseSteps++;
            return root;
        }

        c.TraverseCalls++;
        long before = c.TraverseSteps;
        if (MeasureSharing && _nesting == 0) _seen.Clear();

        int slot = PoolStacks ? _nesting : PoolDepth;
        Stack<(ExprId Node, int Depth, Stage Stage)> work;
        Stack<ExprId> results;
        TraversalMemo? memo = null;

        if (slot >= PoolDepth) c.TraverseFallbackCalls++;

        if (slot < PoolDepth)
        {
            _workPool ??= new Stack<(ExprId Node, int Depth, Stage Stage)>[PoolDepth];
            _resultPool ??= new Stack<ExprId>[PoolDepth];
            work = _workPool[slot] ??= new Stack<(ExprId Node, int Depth, Stage Stage)>();
            results = _resultPool[slot] ??= new Stack<ExprId>();
            work.Clear();
            results.Clear();
        }
        else
        {
            work = new Stack<(ExprId Node, int Depth, Stage Stage)>();
            results = new Stack<ExprId>();
        }

        if (memoizeAfterVisits == 0)
            memo = AcquireMemo(slot);

        _nesting++;
        try
        {
            return TraverseCore(
                a,
                c,
                root,
                map,
                work,
                results,
                memo,
                memoizeAfterVisits,
                slot);
        }
        finally
        {
            _nesting--;
            long steps = c.TraverseSteps - before;
            if (steps > LargeTraversalSteps)
                ReleasePoolSlot(slot);
        }
    }

    private static ExprId TraverseCore<TMap>(
        ExprArena a,
        Counters c,
        ExprId root,
        TMap map,
        Stack<(ExprId Node, int Depth, Stage Stage)> work,
        Stack<ExprId> results,
        TraversalMemo? memo,
        long memoizeAfterVisits,
        int poolSlot)
        where TMap : struct, INodeMap, allows ref struct
    {
        work.Push((root, 0, Stage.Visit));
        long visits = 0;
        IResourceBudget? resourceBudget = ResourceBudget;
        long resourceCountdown = ResourceCheckInterval;

        while (work.Count > 0)
        {
            // Nodes visited, not traversals started. 123 million calls says nothing about cost
            // if the average call visits two nodes, and everything if it visits two hundred.
            c.TraverseSteps++;

            (ExprId n, int depth, Stage stage) = work.Pop();

            if (stage == Stage.Rebuild)
            {
                ExprId rebuilt;
                switch (a.Kind(n))
                {
                    case ExprKind.App:
                    {
                        ExprId arg = results.Pop();
                        ExprId fn = results.Pop();
                        rebuilt = a.App(fn, arg);
                        break;
                    }
                    case ExprKind.Lam:
                    {
                        ExprId body = results.Pop();
                        ExprId dom = results.Pop();
                        rebuilt = a.Lam(a.BinderName(n), dom, body, a.Binder(n));
                        break;
                    }
                    case ExprKind.ForallE:
                    {
                        ExprId body = results.Pop();
                        ExprId dom = results.Pop();
                        rebuilt = a.Forall(a.BinderName(n), dom, body, a.Binder(n));
                        break;
                    }
                    case ExprKind.LetE:
                    {
                        ExprId body = results.Pop();
                        ExprId value = results.Pop();
                        ExprId type = results.Pop();
                        rebuilt = a.Let(a.BinderName(n), type, value, body);
                        break;
                    }
                    case ExprKind.Proj:
                    {
                        ExprId inner = results.Pop();
                        rebuilt = a.Proj(a.ProjStruct(n), a.ProjIndex(n), inner);
                        break;
                    }
                    default:
                        throw new InvalidOperationException($"Cannot rebuild kind {a.Kind(n)}.");
                }

                results.Push(rebuilt);
                if (memo is not null)
                    memo.Set(n, depth, rebuilt);
                continue;
            }

            visits++;
            if ((memo is null && visits >= memoizeAfterVisits)
                || (resourceBudget is not null && --resourceCountdown <= 0))
            {
                if (memo is null && visits >= memoizeAfterVisits)
                    memo = AcquireMemo(poolSlot);

                if (resourceBudget is not null && resourceCountdown <= 0)
                {
                    resourceCountdown = ResourceCheckInterval;
                    resourceBudget.Check("subst", c.TraverseSteps);
                }
            }

            if (memo is not null && memo.TryGetValue(n, depth, out ExprId cached))
            {
                c.TraverseMemoHits++;
                results.Push(cached);
                continue;
            }

            // Sharing probe. Hash-consing makes terms DAGs, so a subterm referenced from several
            // places has one id; pushing children unconditionally walks it once per reference and
            // expands the DAG back into a tree. Counting revisits of the same (node, depth) says
            // whether a per-traversal memo would pay, and by how much.
            if (MeasureSharing && !_seen.Add((n.Value, depth))) c.RevisitedSteps++;

            if (map.Skip(a, n, depth))
            {
                results.Push(n);
                if (memo is not null)
                    memo.Set(n, depth, n);
                continue;
            }

            if (map.TryMapLeaf(a, n, depth, out ExprId mapped))
            {
                results.Push(mapped);
                if (memo is not null)
                    memo.Set(n, depth, mapped);
                continue;
            }

            switch (a.Kind(n))
            {
                case ExprKind.App:
                    work.Push((n, depth, Stage.Rebuild));
                    work.Push((a.AppArg(n), depth, Stage.Visit));
                    work.Push((a.AppFn(n), depth, Stage.Visit));
                    break;

                case ExprKind.Lam:
                case ExprKind.ForallE:
                    work.Push((n, depth, Stage.Rebuild));
                    work.Push((a.BindingBody(n), depth + 1, Stage.Visit));
                    work.Push((a.BindingDomain(n), depth, Stage.Visit));
                    break;

                case ExprKind.LetE:
                    work.Push((n, depth, Stage.Rebuild));
                    work.Push((a.LetBody(n), depth + 1, Stage.Visit));
                    work.Push((a.LetValue(n), depth, Stage.Visit));
                    work.Push((a.LetType(n), depth, Stage.Visit));
                    break;

                case ExprKind.Proj:
                    work.Push((n, depth, Stage.Rebuild));
                    work.Push((a.ProjExpr(n), depth, Stage.Visit));
                    break;

                default:
                    // Atoms the map declined to rewrite are unchanged.
                    results.Push(n);
                    if (memo is not null)
                        memo.Set(n, depth, n);
                    break;
            }
        }

        return results.Pop();
    }

    private static TraversalMemo AcquireMemo(int slot)
    {
        if (slot >= PoolDepth)
            return new TraversalMemo();

        _memoPool ??= new TraversalMemo[PoolDepth];
        TraversalMemo memo = _memoPool[slot] ??= new TraversalMemo();
        memo.Clear();
        return memo;
    }

    private static void ReleasePoolSlot(int slot)
    {
        if (slot >= PoolDepth)
            return;

        bool hadState = (_workPool is not null && _workPool[slot] is not null)
            || (_resultPool is not null && _resultPool[slot] is not null)
            || (_memoPool is not null && _memoPool[slot] is not null);
        if (!hadState)
            return;

        if (_workPool is not null)
            _workPool[slot] = null;
        if (_resultPool is not null)
            _resultPool[slot] = null;
        if (_memoPool is not null)
            _memoPool[slot] = null;
        Current.PoolReleases++;
    }

    /// <summary>
    /// Replaces only oversized medium-work arrays with bounded warm buffers.
    /// </summary>
    /// <remarks>
    /// A full release remains reserved for traversals above <see cref="LargeTraversalSteps"/>.
    /// This middle tier handles the otherwise-retained high-water between the benchmark-sized
    /// path and that boundary without making ordinary calls pay for a trim or a reallocation.
    /// </remarks>
    private static void TrimPoolSlot(int slot)
    {
        if (slot >= PoolDepth)
            return;

        bool trimmed = false;

        if (_workPool?[slot] is { Capacity: > StackTrimThreshold })
        {
            _workPool[slot] = new Stack<(ExprId Node, int Depth, Stage Stage)>(StackRetentionLimit);
            trimmed = true;
        }

        if (_resultPool?[slot] is { Capacity: > StackTrimThreshold })
        {
            _resultPool[slot] = new Stack<ExprId>(StackRetentionLimit);
            trimmed = true;
        }

        if (_memoPool?[slot] is { } memo && memo.Slots > MemoTrimThreshold * 2)
        {
            _memoPool[slot] = new TraversalMemo(MemoRetentionLimit);
            trimmed = true;
        }

        if (trimmed)
            Current.PoolTrims++;
    }

    /// <summary>
    /// Trims medium high-water pool capacity at an owning lifecycle boundary.
    /// </summary>
    /// <remarks>
    /// This is intentionally not called after every traversal. A declaration may perform many
    /// medium-sized traversals, and trimming each one would force the next traversal to rebuild
    /// its memo dictionary, trading a one-off retention fix for repeated CPU and allocation cost.
    /// The type checker calls this after declaration scratch is discarded; direct users that own
    /// a similar batch boundary may call it explicitly.
    /// </remarks>
    public static void TrimRetainedPools()
    {
        if (_nesting != 0)
            return;

        for (int slot = 0; slot < PoolDepth; slot++)
            TrimPoolSlot(slot);
    }

    /// <summary>
    /// The calling thread's counters, in a fixed order, for a caller that sums the work of
    /// several checking threads (<see cref="AddCounters"/>).
    /// </summary>
    /// <remarks>
    /// Every counter of this class belongs to one thread: a checker runs on one thread, and
    /// counters shared between threads would be written without synchronisation and would
    /// make the threads contend for one cache line on the hottest loop in the kernel.
    /// </remarks>
    public static long[] CaptureCounters()
    {
        Counters c = Current;
        return
        [
            c.StepsInstantiate,
            c.StepsInstantiate1,
            c.StepsLift,
            c.StepsAbstract,
            c.AbstractCalls,
            c.AbstractVars,
            c.AbstractHits,
            c.AbstractFVarsSeen,
            c.InstantiateSubstituted,
            c.InstantiateRenumbered,
            c.InstantiateInert,
            c.TraverseMemoHits,
            c.InstantiateMemoHits,
            c.Instantiate1MemoHits,
            c.LiftMemoHits,
            c.AbstractMemoHits,
            c.RevisitedSteps,
            c.PoolReleases,
            c.PoolTrims,
            c.Instantiate1Calls,
            c.TraverseCalls,
            c.TraverseSteps,
            c.TraverseFallbackCalls,
        ];
    }

    /// <summary>Adds counters captured on another thread to the calling thread's.</summary>
    public static void AddCounters(ReadOnlySpan<long> captured)
    {
        if (captured.Length != CounterCount)
            throw new ArgumentException("Not a capture of this class's counters.", nameof(captured));
        Counters c = Current;
        c.StepsInstantiate += captured[0];
        c.StepsInstantiate1 += captured[1];
        c.StepsLift += captured[2];
        c.StepsAbstract += captured[3];
        c.AbstractCalls += captured[4];
        c.AbstractVars += captured[5];
        c.AbstractHits += captured[6];
        c.AbstractFVarsSeen += captured[7];
        c.InstantiateSubstituted += captured[8];
        c.InstantiateRenumbered += captured[9];
        c.InstantiateInert += captured[10];
        c.TraverseMemoHits += captured[11];
        c.InstantiateMemoHits += captured[12];
        c.Instantiate1MemoHits += captured[13];
        c.LiftMemoHits += captured[14];
        c.AbstractMemoHits += captured[15];
        c.RevisitedSteps += captured[16];
        c.PoolReleases += captured[17];
        c.PoolTrims += captured[18];
        c.Instantiate1Calls += captured[19];
        c.TraverseCalls += captured[20];
        c.TraverseSteps += captured[21];
        c.TraverseFallbackCalls += captured[22];
    }

    private const int CounterCount = 23;

    /// <summary>One thread's counters.</summary>
    /// <remarks>
    /// An object reached through one per-thread reference, read once where a substitution
    /// starts and handed down, rather than twenty-three per-thread fields: the count of nodes
    /// visited is written once a node in the hottest loop of the kernel, and a per-thread field
    /// written there costs a lookup of the thread's storage every time. Measured on Lean's core
    /// library, per-thread fields made the whole check 5 to 10% slower than the shared fields
    /// they replaced; a field of an object already in a register costs what a shared one did.
    /// </remarks>
    private sealed class Counters
    {
        public long StepsInstantiate;
        public long StepsInstantiate1;
        public long StepsLift;
        public long StepsAbstract;
        public long AbstractCalls;
        public long AbstractVars;
        public long AbstractHits;
        public long AbstractFVarsSeen;
        public long InstantiateSubstituted;
        public long InstantiateRenumbered;
        public long InstantiateInert;
        public long TraverseMemoHits;
        public long InstantiateMemoHits;
        public long Instantiate1MemoHits;
        public long LiftMemoHits;
        public long AbstractMemoHits;
        public long RevisitedSteps;
        public long PoolReleases;
        public long PoolTrims;
        public long Instantiate1Calls;
        public long TraverseCalls;
        public long TraverseSteps;
        public long TraverseFallbackCalls;
    }

    [ThreadStatic] private static Counters? _counters;

    private static Counters Current => _counters ??= new Counters();

    private static SubstRetention MeasureRetention()
    {
        long workBytes = 0;
        long resultBytes = 0;
        long memoBytes = 0;
        int pooledSlots = 0;

        for (int slot = 0; slot < PoolDepth; slot++)
        {
            Stack<(ExprId Node, int Depth, Stage Stage)>? work =
                _workPool is null ? null : _workPool[slot];
            Stack<ExprId>? results = _resultPool is null ? null : _resultPool[slot];
            TraversalMemo? memo = _memoPool is null ? null : _memoPool[slot];

            if (work is not null || results is not null || memo is not null)
                pooledSlots++;
            if (work is not null)
                workBytes += (long)work.Capacity * WorkItemBytes;
            if (results is not null)
                resultBytes += (long)results.Capacity * ResultItemBytes;
            if (memo is not null)
                memoBytes += memo.Bytes;
        }

        return new SubstRetention(
            workBytes + resultBytes + memoBytes,
            workBytes,
            resultBytes,
            memoBytes,
            pooledSlots,
            PoolReleases,
            PoolTrims);
    }
}
