// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;

namespace Diesis;

/// <summary>Deterministic accounting for substitution traversal state retained by one thread.</summary>
/// <remarks>
/// The work and result counts cover the two parts of each frame in the same backing array.
/// The traversal memo reports the sizes of its own arrays.
/// </remarks>
internal readonly record struct SubstRetention(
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
internal static class Subst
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

    // The two work words and two result words share each frame.
    private const int WorkItemBytes = 2 * sizeof(uint);
    private const int ResultItemBytes = 2 * sizeof(uint);
    private const long ResourceCheckInterval = 256;

    /// <summary>Decides which subtrees a traversal can skip and how it rewrites leaves.</summary>
    internal interface INodeMap
    {
        /// <summary>True when the subtree is provably unchanged and need not be entered.</summary>
        /// <remarks>
        /// Takes the traversal depth, which is what makes it worth asking. A subterm whose loose
        /// bound variables all sit below the current depth is bound by binders the traversal has
        /// already entered — substitution and lifting both leave it exactly as it is — so the
        /// whole subtree can be returned untouched. Without the depth the test can only recognise
        /// closed terms, which is a far smaller set.
        /// </remarks>
        bool Skip(ExprArena a, ExprId e, in Node node, int depth);

        /// <summary>Rewrites a leaf. Returns false to fall through to structural traversal.</summary>
        bool TryMapLeaf(ExprArena a, ExprId e, in Node node, int depth, out ExprId result);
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
        public bool Skip(ExprArena a, ExprId e, in Node node, int depth) => node.LooseBVars <= (uint)depth;

        public bool TryMapLeaf(ExprArena a, ExprId e, in Node node, int depth, out ExprId result)
        {
            if (node.Tag != ExprKind.BVar) { result = default; return false; }

            uint index = node.A;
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
        public bool Skip(ExprArena a, ExprId e, in Node node, int depth)
            => node.LooseBVars <= (uint)depth;

        public bool TryMapLeaf(ExprArena a, ExprId e, in Node node, int depth, out ExprId result)
        {
            if (node.Tag != ExprKind.BVar) { result = default; return false; }

            uint index = node.A;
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

    /// <summary>
    /// Puts a term in the place of the loose variable 0 and keeps the binder, so that every other
    /// variable stays as it is. Only the paths that lead to the variable are walked.
    /// </summary>
    private readonly struct VariableReplacer(ExprId to) : INodeMap
    {
        public bool Skip(ExprArena a, ExprId e, in Node node, int depth)
        {
            if (node.LooseBVars <= (uint)depth) return true;
            // The wide bit says that a variable from 31 up occurs. Leaving a binder keeps it without
            // naming the variable, so no bit of such a mask rules a variable out.
            if (depth >= 31) return false;
            uint support = a.SupportMask(e);
            return (support & (ExprArena.SupportWideBit | 1u << depth)) == 0;
        }

        public bool TryMapLeaf(ExprArena a, ExprId e, in Node node, int depth, out ExprId result)
        {
            result = e;
            if (node.Tag != ExprKind.BVar) return false;
            if (node.A == (uint)depth) result = Lift(a, to, depth);
            return true;
        }
    }

    /// <summary>Replaces the two outermost bound variables without scratch storage.</summary>
    private readonly struct PairInstantiator(ExprId first, ExprId second, Counters counters) : INodeMap
    {
        public bool Skip(ExprArena a, ExprId e, in Node node, int depth)
            => node.LooseBVars <= (uint)depth;

        public bool TryMapLeaf(ExprArena a, ExprId e, in Node node, int depth, out ExprId result)
        {
            if (node.Tag != ExprKind.BVar) { result = default; return false; }

            uint index = node.A;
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
        public bool Skip(ExprArena a, ExprId e, in Node node, int depth) => amount == 0 || node.LooseBVars <= (uint)depth;

        public bool TryMapLeaf(ExprArena a, ExprId e, in Node node, int depth, out ExprId result)
        {
            if (node.Tag != ExprKind.BVar) { result = default; return false; }
            uint index = node.A;
            result = index < (uint)depth ? e : a.BVar(checked(index + (uint)amount));
            return true;
        }
    }

    /// <summary>Shifts loose bvars at or above <paramref name="cutoff"/> up by <paramref name="amount"/>.</summary>
    private readonly struct CutoffLifter(int cutoff, int amount) : INodeMap
    {
        public bool Skip(ExprArena a, ExprId e, in Node node, int depth)
            => amount == 0 || node.LooseBVars <= (ulong)(uint)cutoff + (uint)depth;

        public bool TryMapLeaf(ExprArena a, ExprId e, in Node node, int depth, out ExprId result)
        {
            if (node.Tag != ExprKind.BVar) { result = default; return false; }
            uint index = node.A;
            result = index < (ulong)(uint)cutoff + (uint)depth ? e : a.BVar(checked(index + (uint)amount));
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
        public bool Skip(ExprArena a, ExprId e, in Node node, int depth)
            => (node.Flags & ExprTraits.HasFVar) == 0 || a.MaxFVarPlus1(e) <= minFVar;

        public bool TryMapLeaf(ExprArena a, ExprId e, in Node node, int depth, out ExprId result)
        {
            if (node.Tag != ExprKind.FVar) { result = default; return false; }

            uint id = node.A;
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

    /// <summary>Visits and rebuilds across all traversals.</summary>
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

    /// <summary>Shifts loose bound variables at or above <paramref name="cutoff"/> up by <paramref name="amount"/>.</summary>
    internal static ExprId LiftAt(ExprArena a, ExprId e, int cutoff, int amount)
    {
        ArgumentNullException.ThrowIfNull(a);
        ArgumentOutOfRangeException.ThrowIfNegative(cutoff);
        ArgumentOutOfRangeException.ThrowIfNegative(amount);
        if (amount == 0 || a.LooseBVars(e) <= (uint)cutoff) return e;

        Counters c = Current;
        long before = c.TraverseSteps;
        long memoBefore = c.TraverseMemoHits;
        ExprId r = Traverse(
            a,
            c,
            e,
            new CutoffLifter(cutoff, amount),
            memoizeAfterVisits: 32);
        c.StepsLift += c.TraverseSteps - before;
        c.LiftMemoHits += c.TraverseMemoHits - memoBefore;
        return r;
    }

    /// <summary>
    /// Replaces the loose variable 0 of <paramref name="body"/> with <paramref name="to"/>, a term under the
    /// same binders, which can name that variable again.
    /// </summary>
    internal static ExprId ReplaceVariable(ExprArena a, ExprId body, ExprId to)
        => TraverseMap(a, body, new VariableReplacer(to), memoizeImmediately: false);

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
            memoizeAfterVisits: fvarIds.Length >= 2 ? 32 : AdaptiveMemoVisitThreshold);
        c.StepsAbstract += c.TraverseSteps - before;
        c.AbstractMemoHits += c.TraverseMemoHits - memoBefore;
        return r;
    }

    // One pending rebuild. Parent and Depth are the work part of the frame. First and
    // Second are its result slots, each zero until filled, then one plus the child id.
    // Every valid id is below the arena's int-sized count, so even term zero is distinct
    // from an empty slot. The last child is always in the running result.
    // Formatted out of line so the traversal loops carry no interpolation
    // handler local, which the JIT would zero on every call.
    [System.Diagnostics.CodeAnalysis.DoesNotReturn]
    private static ExprId CannotRebuild(ExprKind tag)
        => throw new InvalidOperationException($"Cannot rebuild kind {tag}.");

    private struct Frame
    {
        public ExprId Parent;
        public int Depth;
        public uint First;
        public uint Second;
    }

    private sealed class FrameStack
    {
        public Frame[] Frames = new Frame[4];
    }

    private const int PoolDepth = 8;
    [ThreadStatic] private static FrameStack?[]? _workPool;
    [ThreadStatic] private static TraversalMemo?[]? _memoPool;
    [ThreadStatic] private static int _nesting;

    /// <summary>
    /// Runs the shared iterative DAG traversal with a caller-provided node map, accounting its
    /// visits and memo hits into this thread's instantiation counters.
    /// </summary>
    internal static ExprId TraverseMap<TMap>(
        ExprArena a,
        ExprId root,
        TMap map,
        bool memoizeImmediately)
        where TMap : struct, INodeMap, allows ref struct
    {
        Counters c = Current;
        long before = c.TraverseSteps;
        long memoBefore = c.TraverseMemoHits;
        ExprId r = Traverse(
            a,
            c,
            root,
            map,
            memoizeAfterVisits: memoizeImmediately ? 0 : AdaptiveMemoVisitThreshold);
        c.StepsInstantiate += c.TraverseSteps - before;
        c.InstantiateMemoHits += c.TraverseMemoHits - memoBefore;
        return r;
    }

    private static ExprId Traverse<TMap>(
        ExprArena a,
        Counters c,
        ExprId root,
        TMap map,
        long memoizeAfterVisits = NeverMemoize)
        where TMap : struct, INodeMap, allows ref struct
    {
        // Reuse the frame stack across calls. This runs on every beta
        // reduction and every instantiation, and for a term of N nodes the work stack grows to
        // O(N) — reallocating its backing array on the way — so a single traversal of a large
        // term costs tens of kilobytes. Measured at roughly 10 KB per inference step, which is
        // where the bulk of the run's 49 GB was going.
        //
        // Indexed by nesting depth, because Traverse re-enters itself: `Instantiator` lifts the
        // argument it substitutes, and `Lift` is another traversal. A single shared
        // stack would be corrupted by the inner call. Beyond the pooled depth it falls back to
        // allocating, so correctness does not depend on the bound being generous enough.
        // A root the map skips is its own result, as the first visit below would find; taking
        // that answer here spares the setup, which for a closed term is all of the cost. It is
        // still one call and one node visited, so every count and ceiling reads as before.
        ref readonly Node rootNode = ref a[root];
        if (map.Skip(a, root, in rootNode, 0))
        {
            c.TraverseCalls++;
            c.TraverseSteps++;
            return root;
        }

        c.TraverseCalls++;
        long before = c.TraverseSteps;
        if (MeasureSharing && _nesting == 0) _seen.Clear();

        int slot = PoolStacks ? _nesting : PoolDepth;
        FrameStack stack;
        if (slot >= PoolDepth)
        {
            c.TraverseFallbackCalls++;
            stack = new FrameStack();
        }
        else
        {
            _workPool ??= new FrameStack[PoolDepth];
            stack = _workPool[slot] ??= new FrameStack();
        }
        TraversalMemo? memo = null;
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
                stack,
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
        FrameStack stack,
        TraversalMemo? memo,
        long memoizeAfterVisits,
        int poolSlot)
        where TMap : struct, INodeMap, allows ref struct
    {
        ExprId n = root;
        int depth = 0;
        int top = 0;
        Frame[] frames = stack.Frames;
        long visits = 0;
        IResourceBudget? resourceBudget = ResourceBudget;
        long resourceCountdown = ResourceCheckInterval;
        bool measure = MeasureSharing;

        // Descend to the first child that still needs rewriting. A skipped node already
        // has its answer in hand. Cache rewritten leaves too, since inserting an open
        // argument under a binder can itself take a whole traversal to lift it.
        while (true)
        {
            c.TraverseSteps++;
            if (memo is null && ++visits >= memoizeAfterVisits)
                memo = AcquireMemo(poolSlot);
            if (resourceBudget is not null && --resourceCountdown <= 0)
            {
                resourceCountdown = ResourceCheckInterval;
                resourceBudget.Check("subst", c.TraverseSteps);
            }
            if (measure && !_seen.Add((n.Value, depth))) c.RevisitedSteps++;

            ExprId result;
            ref readonly Node node = ref a[n];
            if (map.Skip(a, n, in node, depth))
            {
                result = n;
            }
            else if (memo is not null && memo.TryGetValue(n, depth, out result))
            {
                c.TraverseMemoHits++;
            }
            else if (map.TryMapLeaf(a, n, in node, depth, out result))
            {
                memo?.Set(n, depth, result);
            }
            else
            {
                ExprKind tag = node.Tag;
                if (tag is ExprKind.App or ExprKind.Lam or ExprKind.ForallE
                    or ExprKind.LetE or ExprKind.Proj)
                {
                    if (top == frames.Length)
                    {
                        Array.Resize(ref frames, checked(top * 2));
                        stack.Frames = frames;
                    }

                    // Initialise both result slots even on reuse after an exception.
                    frames[top++] = new Frame { Parent = n, Depth = depth };
                    n = new ExprId(tag == ExprKind.Proj ? node.C : node.A);
                    continue;
                }

                result = n;
            }

            // Deliver the result up the stack until another child needs visiting.
            // The parent fixes the depth, even after returning from under a binder.
            while (true)
            {
                if (top == 0) return result;
                ref Frame f = ref frames[top - 1];
                ExprId parent = f.Parent;
                ref readonly Node p = ref a[parent];
                ExprKind pTag = p.Tag;
                if (f.First == 0 && pTag != ExprKind.Proj)
                {
                    f.First = checked(result.Value + 1);
                    n = new ExprId(p.B);
                    depth = pTag is ExprKind.Lam or ExprKind.ForallE ? f.Depth + 1 : f.Depth;
                    break;
                }
                if (pTag == ExprKind.LetE && f.Second == 0)
                {
                    f.Second = checked(result.Value + 1);
                    n = new ExprId(p.C);
                    depth = f.Depth + 1;
                    break;
                }

                c.TraverseSteps++;
                top--;
                uint firstVal = f.First - 1;
                result = pTag switch
                {
                    ExprKind.App => firstVal == p.A && result.Value == p.B
                        ? parent
                        : a.App(new(firstVal), result),
                    ExprKind.Lam => firstVal == p.A && result.Value == p.B
                        ? parent
                        : a.Lam(new NameId((int)p.C), new(firstVal), result, p.Binder),
                    ExprKind.ForallE => firstVal == p.A && result.Value == p.B
                        ? parent
                        : a.Forall(new NameId((int)p.C), new(firstVal), result, p.Binder),
                    ExprKind.LetE => firstVal == p.A && f.Second - 1 == p.B && result.Value == p.C
                        ? parent
                        : a.Let(a.BinderName(parent), new(firstVal), new(f.Second - 1), result),
                    ExprKind.Proj => result.Value == p.C
                        ? parent
                        : a.Proj(new NameId((int)p.A), p.B, result),
                    _ => CannotRebuild(pTag)
                };
                memo?.Set(parent, f.Depth, result);
            }
        }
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
            || (_memoPool is not null && _memoPool[slot] is not null);
        if (!hadState)
            return;

        if (_workPool is not null)
            _workPool[slot] = null;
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

        if (_workPool?[slot] is { Frames.Length: > StackTrimThreshold } stack)
        {
            stack.Frames = new Frame[StackRetentionLimit];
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
            FrameStack? work = _workPool?[slot];
            TraversalMemo? memo = _memoPool?[slot];

            if (work is not null || memo is not null)
                pooledSlots++;
            if (work is not null)
            {
                workBytes += (long)work.Frames.Length * WorkItemBytes;
                resultBytes += (long)work.Frames.Length * ResultItemBytes;
            }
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
