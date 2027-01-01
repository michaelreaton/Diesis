// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Runtime.InteropServices;
using System.Text;

namespace Diesis;

public enum LevelKind : byte
{
    Zero = 0,
    Succ = 1,   // A = operand
    Max = 2,    // A, B
    IMax = 3,   // A, B — equals Zero if B is Zero, else Max A B
    Param = 4,  // A = NameId value
    MVar = 5,   // A = metavariable id; must never reach AddDeclaration
}

/// <summary>Index into a <see cref="LevelArena"/>.</summary>
public readonly record struct LevelId
{
    internal LevelId(int value) => Value = value;

    public int Value { get; }
}

/// <summary>Cached properties of a level, computed once at construction.</summary>
[Flags]
internal enum LevelTraits : byte
{
    None = 0,
    HasParam = 1 << 0,
    HasMVar = 1 << 1,
}

/// <summary>
/// Hash-consed universe levels, with normalization and the decidable <c>&lt;=</c>.
/// </summary>
/// <remarks>
/// This is the single most bug-prone corner of any Lean kernel, and the one place where
/// independent checkers are known to diverge *theoretically* rather than accidentally:
/// trepplein performs complete <c>imax</c> case-splitting while Lean's normalization is
/// deliberately incomplete, so the two can return different verdicts on the same input.
///
/// Diesis implements the complete algorithm, so it can accept a universe constraint that
/// Lean's kernel rejects. How often that happens has not been measured, and nothing here
/// reproduces Lean's incomplete comparison.
/// </remarks>
public sealed partial class LevelArena
{
    private readonly struct LNode(LevelKind kind, LevelTraits flags, int a, int b, LevelId split, bool positive)
    {
        public readonly LevelKind Kind = kind;
        public readonly LevelTraits Flags = flags;
        // True for levels strictly above zero under every substitution.
        public readonly bool Positive = positive;
        public readonly int A = a;
        public readonly int B = b;
        // Second argument of the first imax in preorder, and zero for none. Read only on
        // normalized levels: they have no imax with zero on the right, though a file may.
        public readonly LevelId Split = split;
    }

    private const int ForkBit = 1 << 30;
    internal const int MaxLevelsPerSpace = ForkBit;

    private readonly int _maxLevels;

    /// <summary>
    /// For a fork, how many levels the parent arena held when this fork was made. Parent ids
    /// are below this (<c>&lt; _forkBase</c>). A single-round <see cref="Fork()"/> numbers its
    /// own levels sequentially from <c>_forkBase</c>; a cross-round <see cref="ForkReusable"/>
    /// tags fork-owned ids with <see cref="ForkBit"/> so they stay disjoint from parent levels
    /// added between parallel rounds.
    /// </summary>
    private readonly int _forkBase;
    private readonly bool _useForkBit;
    private LevelArena? _reusedFrom;
    private bool _spent;

    private bool _frozen;

    /// <summary>
    /// Charged once per step of normalisation, substitution and comparison, for the duration of
    /// the outermost call that was given one. The type checker passes its own, so that a
    /// step ceiling a caller sets bounds level work as well.
    /// </summary>
    private Action? _step;

    internal static readonly LevelId Zero = new(0);

    public LevelArena() : this(MaxLevelsPerSpace) { }

    /// <summary>
    /// A copy that shares nothing with this arena: every level here has the same id there, and
    /// levels made in either afterwards are unknown to the other.
    /// </summary>
    /// <remarks>
    /// The caller must not be adding levels to this arena while it is copied.
    /// </remarks>
    internal LevelArena Clone()
    {
        if (IsFork)
            throw new InvalidOperationException("A forked level arena is not copied.");
        return new(this, fork: false);
    }

    /// <summary>
    /// Forbids making a level in this arena, and remembering a normal form, until
    /// <see cref="Thaw"/>: its tables are then read by the forks of several threads and
    /// written by none. Looking up a level that exists still works.
    /// </summary>
    internal void Freeze() => _frozen = true;

    /// <summary>Allows changes again. The caller must have stopped using every fork.</summary>
    internal void Thaw() => _frozen = false;

    /// <summary>Whether <see cref="Freeze"/> is in force.</summary>
    internal bool IsFrozen => _frozen;

    /// <summary>
    /// An arena for one more checking thread (<see cref="ExprArena.Fork"/>): every level of
    /// this arena has the same id there, and the levels made in the fork are its own.
    /// </summary>
    internal LevelArena Fork()
    {
        if (!_frozen)
            throw new InvalidOperationException("Only a frozen level arena can be forked.");
        if (IsFork)
            throw new InvalidOperationException("A forked level arena cannot be forked again.");
        return new(this, fork: true, useForkBit: false);
    }

    /// <summary>
    /// A fork whose own levels carry <see cref="ForkBit"/> so that a subsequent round can take
    /// over <paramref name="spent"/>'s fork-local levels whenever none of the levels the parent
    /// added between rounds duplicates a fork-local key. Preserves strict structural hash-consing
    /// uniqueness across parent and fork ids so <c>ValueStore</c> can survive across rounds.
    /// </summary>
    internal LevelArena ForkReusable(LevelArena? spent = null)
        => ForkReusableCore(spent, _maxLevels);

    internal LevelArena ForkReusable(LevelArena? spent, int maxForkLevels)
    {
        if (maxForkLevels is < 1 or > MaxLevelsPerSpace)
            throw new ArgumentOutOfRangeException(nameof(maxForkLevels), maxForkLevels,
                $"Fork level capacity must be in 1..{MaxLevelsPerSpace}.");
        return ForkReusableCore(spent, maxForkLevels);
    }

    private LevelArena ForkReusableCore(LevelArena? spent, int maxForkLevels)
    {
        if (!_frozen)
            throw new InvalidOperationException("Only a frozen level arena can be forked.");
        if (IsFork)
            throw new InvalidOperationException("A forked level arena cannot be forked again.");
        if (spent is not null)
        {
            if (!ReferenceEquals(spent._base, this) || !spent._useForkBit || spent._spent)
            {
                throw new ArgumentException("Only an unspent reusable fork of this level arena can be reused.", nameof(spent));
            }
            if (spent._nodeCount >= maxForkLevels || HasParentOverlap(spent))
            {
                spent._spent = true;
                return new(this, fork: true, useForkBit: true, maxLevels: maxForkLevels);
            }
            return new(this, spent, maxLevels: maxForkLevels);
        }
        return new(this, fork: true, useForkBit: true, maxLevels: maxForkLevels);
    }

    internal bool ReusedForkLevelsFrom(LevelArena spent) => ReferenceEquals(_reusedFrom, spent);

    /// <summary>Whether this arena was made by <see cref="Fork"/>.</summary>
    internal bool IsFork => _base is not null;

    private void RequireWritable()
    {
        if (_frozen)
            throw new InvalidOperationException(
                "The level arena is frozen while other threads read it; nothing can be added.");
    }


    internal LevelId Param(NameId name) => Mk(LevelKind.Param, name.Value, 0);

    internal LevelId MVar(int id) => Mk(LevelKind.MVar, id, 0);

    /// <summary>Builds <c>max a b</c> with only the cheap syntactic simplifications.</summary>
    internal LevelId Max(LevelId a, LevelId b)
    {
        Check(a);
        Check(b);
        if (a == b) return a;
        if (IsZero(a)) return b;
        if (IsZero(b)) return a;
        return Mk(LevelKind.Max, a.Value, b.Value);
    }

    /// <summary>Builds <c>imax a b</c>: zero when <paramref name="b"/> is zero, else <c>max a b</c>.</summary>
    internal LevelId IMax(LevelId a, LevelId b)
    {
        // Check, whose call for any other level would have both outlive it, stands at the end.
        if ((uint)a.Value >= (uint)_lowCount || (uint)b.Value >= (uint)_lowCount) goto Other;
        if (b == Zero) return Zero;                       // imax a 0 = 0
        if (a == b) return a;                             // imax a a = a
        if (a == Zero) return b;                          // imax 0 b = b
        return IMaxOther(a, b);
    Other:
        return IMaxChecked(a, b);
    }

    [System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)]
    private LevelId IMaxChecked(LevelId a, LevelId b)
    {
        Check(a);
        Check(b);
        if (b == Zero) return Zero;
        if (a == b) return a;
        if (a == Zero) return b;
        return IMaxOther(a, b);
    }

    [System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)]
    private LevelId IMaxOther(LevelId a, LevelId b)
        => Kind(b) == LevelKind.Succ ? Mk(LevelKind.Max, a.Value, b.Value) : Mk(LevelKind.IMax, a.Value, b.Value);

    /// <summary>
    /// <c>max a b</c> exactly as a file writes it, <c>max u u</c> included. Lean keeps such a level
    /// as it is and compares the terms a file states with <c>==</c>, which tells it from <c>u</c>.
    /// </summary>
    internal LevelId MaxAsWritten(LevelId a, LevelId b) => Mk(LevelKind.Max, Check(a), Check(b));

    /// <summary><c>imax a b</c> exactly as a file writes it.</summary>
    internal LevelId IMaxAsWritten(LevelId a, LevelId b) => Mk(LevelKind.IMax, Check(a), Check(b));

    /// <summary>
    /// The maximum that replaces one whose parameters have been filled in: <c>mk_max</c> of Lean's
    /// <c>level.cpp</c>, with every simplification it makes and no other. A derived recursor can
    /// hold such a level, and is compared with the one a file states.
    /// </summary>
    internal LevelId MaxInstantiated(LevelId a, LevelId b)
    {
        if (a == b) return a;
        LevelId baseA = StripSucc(a, out int offsetA), baseB = StripSucc(b, out int offsetB);
        // Two numerals, or the same level under two numbers of successors.
        if (baseA == baseB) return offsetA > offsetB ? a : b;
        if (IsZero(a)) return b;
        if (IsZero(b)) return a;
        if (Kind(b) == LevelKind.Max && (ChildA(b) == a || ChildB(b) == a)) return b;
        if (Kind(a) == LevelKind.Max && (ChildA(a) == b || ChildB(a) == b)) return a;
        return Mk(LevelKind.Max, a.Value, b.Value);
    }

    /// <summary><c>mk_imax</c> of Lean's <c>level.cpp</c>, as <see cref="MaxInstantiated"/>.</summary>
    internal LevelId IMaxInstantiated(LevelId a, LevelId b)
    {
        if (IsNotZero(b)) return MaxInstantiated(a, b);
        if (IsZero(b)) return b;
        if (IsZero(a) || (Kind(a) == LevelKind.Succ && IsZero(ChildA(a)))) return b;
        return a == b ? a : Mk(LevelKind.IMax, a.Value, b.Value);
    }

    private LevelId StripSucc(LevelId l, out int offset)
    {
        offset = 0;
        while (Kind(l) == LevelKind.Succ)
        {
            offset++;
            l = ChildA(l);
        }

        return l;
    }

    /// <summary>Lean's <c>is_not_zero</c>: a successor, a maximum of which one side is, or an <c>imax</c> whose right side is.</summary>
    private bool IsNotZero(LevelId l) => IsAlwaysPositive(l);

    /// <summary>Builds the literal level <paramref name="n"/>, i.e. <c>Succ^n Zero</c>.</summary>
    public LevelId Literal(int n)
    {
        ArgumentOutOfRangeException.ThrowIfNegative(n);
        LevelId l = Zero;
        for (int i = 0; i < n; i++) l = Succ(l);
        return l;
    }

    // ---- normalization ---------------------------------------------------

    /// <summary>
    /// Canonical form. After normalization the second argument of every surviving
    /// <c>IMax</c> is a <c>Param</c> or <c>MVar</c> — every other case is rewritten away,
    /// which is what keeps <see cref="Leq"/>'s case analysis tractable.
    /// </summary>
    /// <param name="l">The level.</param>
    /// <param name="step">Charged once per step, when given.</param>
    internal LevelId Normalize(LevelId l, Action? step = null)
    {
        if (_base is null)
        {
            int v = l.Value;
            if ((uint)v < (uint)_nodeCount)
            {
                int cached = _normalOwn[v];
                if (cached != 0) return new LevelId(unchecked(cached - 1));
            }
        }
        else
        {
            int[] known = _normalParent;
            if ((uint)l.Value < (uint)known.Length && known[l.Value] is var found && found != 0)
                return new LevelId(unchecked(found - 1));
        }
        Action? outer = _step;
        _step = outer ?? step;
        try { return NormalizeCached(l); }
        finally { _step = outer; }
    }

    /// <summary>
    /// Every recursion over a level's structure comes through here, as <c>Burn</c> does in the
    /// type checker: the stack bounds the depth, and running out of it declines.
    /// </summary>
    [System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.AggressiveInlining)]
    private void Step()
    {
        RequireStack();
        _step?.Invoke();
    }

    [System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.AggressiveInlining)]
    private static void RequireStack()
    {
        if (!System.Runtime.CompilerServices.RuntimeHelpers.TryEnsureSufficientExecutionStack())
            throw new BudgetExceededException(
                "Universe level work ran out of stack space: the levels are too deeply nested for this thread.");
    }

    private LevelId NormalizeCore(LevelId l)
    {
        Step();
        switch (Kind(l))
        {
            case LevelKind.Zero:
            case LevelKind.Param:
            case LevelKind.MVar:
                return l;

            case LevelKind.Succ:
            {
                LevelId inner = NormalizeCached(ChildA(l));
                // succ (max a b) = max (succ a) (succ b). A maximum already keeps
                // its offsets on the operands, so spell the successor of one the
                // same way and equal sorts intern as one value.
                if (Kind(inner) == LevelKind.Max)
                {
                    LevelId raised = Succ(inner);
                    return MaxNormalized(raised, raised);
                }
                return Succ(inner);
            }

            case LevelKind.Max:
                return MaxNormalized(NormalizeCached(ChildA(l)), NormalizeCached(ChildB(l)));

            case LevelKind.IMax:
            {
                LevelId a = ChildA(l);
                LevelId b = NormalizeCached(ChildB(l));

                // imax a 0 = 0
                if (IsZero(b)) return Zero;

                // b is definitely non-zero, so imax degenerates to max
                if (Kind(b) == LevelKind.Succ) return MaxNormalized(NormalizeCached(a), b);

                // imax a (max c d) = max (imax a c) (imax a d)
                if (Kind(b) == LevelKind.Max)
                {
                    LevelId c = ChildA(b), d = ChildB(b);
                    return MaxNormalized(NormalizeCached(IMax(a, c)), NormalizeCached(IMax(a, d)));
                }

                // imax a (imax c d) = imax (max a c) d
                if (Kind(b) == LevelKind.IMax)
                {
                    LevelId c = ChildA(b), d = ChildB(b);
                    return NormalizeCached(IMax(Max(a, c), d));
                }

                // b is Param or MVar: nothing more to do without a case split.
                LevelId na = NormalizeCached(a);
                // imax 1 b = b: zero when b is zero, and otherwise b is at least one.
                if (Kind(na) == LevelKind.Succ && IsZero(ChildA(na))) return b;
                return IMax(na, b);
            }

            default:
                throw new InvalidOperationException($"Unhandled level kind {Kind(l)}.");
        }
    }

    // max(S, imax a p + k) = max(S, p + k) when S already bounds a + k.
    // With p zero the operand is k, and p + k is k. Otherwise it is
    // max(a + k, p + k), whose first part S absorbs. Each rewrite removes
    // one imax operand, so the scan ends.
    private void AbsorbBoundedIMax(Dictionary<int, int> best)
    {
        List<int>? imaxKeys = null;
        foreach (int key in best.Keys)
        {
            if (Kind(new LevelId(key)) == LevelKind.IMax)
            {
                imaxKeys ??= new List<int>();
                imaxKeys.Add(key);
            }
        }
        if (imaxKeys is null) return;

        bool changed = true;
        while (changed)
        {
            changed = false;
            for (int i = imaxKeys.Count - 1; i >= 0; i--)
            {
                int key = imaxKeys[i];
                if (!best.TryGetValue(key, out int shift))
                {
                    imaxKeys.RemoveAt(i);
                    continue;
                }
                LevelId lv = new(key);
                if (!BoundedByBest(ChildA(lv).Value, shift, best, key)) continue;
                int second = ChildB(lv).Value;
                best.Remove(key);
                imaxKeys.RemoveAt(i);
                if (!best.TryGetValue(second, out int cur) || shift > cur)
                    best[second] = shift;
                changed = true;
            }
        }
    }

    private bool BoundedByBest(int level, int extra, Dictionary<int, int> best, int skipKey)
    {
        Step();
        int cur = level;
        int off = extra;
        while (Kind(new LevelId(cur)) == LevelKind.Succ)
        {
            off++;
            cur = ChildA(new LevelId(cur)).Value;
        }
        LevelKind k = Kind(new LevelId(cur));
        if (k == LevelKind.Max)
        {
            LevelId lv = new(cur);
            return BoundedByBest(ChildA(lv).Value, off, best, skipKey)
                && BoundedByBest(ChildB(lv).Value, off, best, skipKey);
        }
        if (k == LevelKind.Zero)
        {
            foreach (KeyValuePair<int, int> kv in best)
                if (kv.Key != skipKey && kv.Value >= off) return true;
            return false;
        }
        return cur != skipKey && best.TryGetValue(cur, out int bestOff) && bestOff >= off;
    }

    private LevelId AddOffset(LevelId l, int off)
    {
        for (int i = 0; i < off; i++) l = Succ(l);
        return l;
    }

    // ---- substitution ----------------------------------------------------

    /// <summary>Replaces every occurrence of <paramref name="target"/> with <paramref name="replacement"/>.</summary>
    internal LevelId Substitute(LevelId l, LevelId target, LevelId replacement)
        => SubstituteCore(l, target, replacement, 4);

    internal LevelId SubstituteWithStep(LevelId l, LevelId target, LevelId replacement, Action? step)
    {
        Action? outer = _step;
        _step = outer ?? step;
        try { return Substitute(l, target, replacement); }
        finally { _step = outer; }
    }

    private LevelId SubstituteCore(LevelId l, LevelId target, LevelId replacement, int depth)
    {
        Check(l);
        Step();
        if (l == target) return replacement;

        switch (Kind(l))
        {
            case LevelKind.Zero:
            case LevelKind.Param:
            case LevelKind.MVar:
                return l;
            case LevelKind.Succ:
                return Succ(SubstituteCore(ChildA(l), target, replacement, depth));
            case LevelKind.Max:
            case LevelKind.IMax:
            {
                if (depth == 0)
                    return SubstituteMemo(l, target, replacement, new Dictionary<int, LevelId>());
                LevelId a = ChildA(l), b = ChildB(l);
                int nextDepth = depth - 1;
                LevelId na = SubstituteCore(a, target, replacement, nextDepth);
                LevelId nb = b == a ? na : SubstituteCore(b, target, replacement, nextDepth);
                return Kind(l) == LevelKind.Max ? Max(na, nb) : IMax(na, nb);
            }
            default:
                throw new InvalidOperationException($"Unhandled level kind {Kind(l)}.");
        }
    }

    [System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)]
    private LevelId SubstituteMemo(
        LevelId l, LevelId target, LevelId replacement, Dictionary<int, LevelId> memo)
    {
        if (memo.TryGetValue(l.Value, out LevelId cached)) return cached;
        Check(l);
        Step();
        if (l == target) return replacement;

        switch (Kind(l))
        {
            case LevelKind.Zero:
            case LevelKind.Param:
            case LevelKind.MVar:
                return l;
            case LevelKind.Succ:
            {
                LevelId res = Succ(SubstituteMemo(ChildA(l), target, replacement, memo));
                memo[l.Value] = res;
                return res;
            }
            case LevelKind.Max:
            case LevelKind.IMax:
            {
                LevelId a = ChildA(l), b = ChildB(l);
                LevelId na = SubstituteMemo(a, target, replacement, memo);
                LevelId nb = b == a ? na : SubstituteMemo(b, target, replacement, memo);
                LevelId res = Kind(l) == LevelKind.Max ? Max(na, nb) : IMax(na, nb);
                memo[l.Value] = res;
                return res;
            }
            default:
                throw new InvalidOperationException($"Unhandled level kind {Kind(l)}.");
        }
    }

    internal LevelId InstantiateParamsWithStep(LevelId l, ReadOnlySpan<NameId> ps, ReadOnlySpan<LevelId> args, Action? step)
    {
        Action? outer = _step;
        _step = outer ?? step;
        try { return InstantiateParams(l, ps, args); }
        finally { _step = outer; }
    }

    /// <summary>Instantiates universe parameters by position, as for a polymorphic constant.</summary>
    internal LevelId InstantiateParams(LevelId l, ReadOnlySpan<NameId> ps, ReadOnlySpan<LevelId> args)
    {
        if (ps.Length != args.Length)
            throw new ArgumentException("Parameter and argument counts differ.", nameof(args));

        var by = new ParamArguments { Params = ps, Args = args };
        return InstantiateNode(l, in by);
    }

    private ref struct ParamArguments
    {
        internal ReadOnlySpan<NameId> Params;

        /// <summary>As many as <see cref="Params"/>.</summary>
        internal ReadOnlySpan<LevelId> Args;
    }

    // Every level id is checked before its node is read. A parameter or a closed level, most of
    // the calls, goes no deeper, so it is answered without a look at the stack. So is the
    // outermost compound level: only the walk that goes on from there to another one looks.
    // The step is counted for every node.
    private LevelId InstantiateNode(LevelId l, scoped in ParamArguments by)
    {
        if (_step is not null) return InstantiateCompound(l, in by);
        ref readonly LNode node = ref CheckedNodeRef(l);
        if ((node.Flags & LevelTraits.HasParam) == 0) return l;
        if (node.Kind != LevelKind.Param) return InstantiateCompound(l, in by);
        return ArgumentOf(l, node.A, in by);
    }

    [System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.AggressiveInlining)]
    private LevelId InstantiateChildSucc(LevelId l, scoped in ParamArguments by)
    {
        if (_step is null)
        {
            ref readonly LNode node = ref CheckedNodeRef(l);
            if ((node.Flags & LevelTraits.HasParam) == 0) return l;
            if (node.Kind == LevelKind.Param) return ArgumentOf(l, node.A, in by);
        }
        RequireStack();
        return InstantiateCompound(l, in by);
    }

    [System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.AggressiveInlining)]
    private LevelId InstantiateChild(LevelId l, scoped in ParamArguments by)
    {
        if (_step is null)
        {
            ref readonly LNode node = ref CheckedNodeRef(l);
            if ((node.Flags & LevelTraits.HasParam) == 0) return l;
            if (node.Kind == LevelKind.Param) return ArgumentOf(l, node.A, in by);
        }
        RequireStack();
        return InstantiateNested(l, in by, 3);
    }

    // The levels below the outermost one. A level that shares its parts would be walked once for every
    // path, so from the fourth compound level on, each part is worked out once. Nothing is kept in the
    // arena between two calls: several threads may read one frozen arena.
    [System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)]
    private LevelId InstantiateNested(LevelId l, scoped in ParamArguments by, int depth)
    {
        if (depth == 0) return InstantiateMemoNode(l, in by, new Dictionary<int, LevelId>());
        LevelKind kind = Inspect(l, out LevelTraits flags, out int a, out int b);
        _step?.Invoke();
        if ((flags & LevelTraits.HasParam) == 0) return l;
        if (kind == LevelKind.Param) return ArgumentOf(l, a, in by);
        LevelId ca = new(a);
        if (kind == LevelKind.Succ)
        {
            RequireStack();
            LevelId next = InstantiateNested(ca, in by, depth);
            return next == ca ? l : Succ(next);
        }
        if (kind is not (LevelKind.Max or LevelKind.IMax))
        {
            if (kind is LevelKind.Zero or LevelKind.MVar) return l;
            throw new InvalidOperationException($"Unhandled level kind {kind}.");
        }

        LevelId cb = new(b);
        LevelId na = InstantiateNested(ca, in by, depth - 1);
        LevelId nb = cb == ca ? na : InstantiateNested(cb, in by, depth - 1);
        if (na == ca && nb == cb) return l;
        return kind == LevelKind.Max ? MaxInstantiated(na, nb) : IMaxInstantiated(na, nb);
    }

    [System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.AggressiveInlining)]
    private static LevelId ArgumentOf(LevelId l, int name, scoped in ParamArguments by)
    {
        ReadOnlySpan<NameId> ps = by.Params;
        for (int i = 0; i < ps.Length; i++)
            if (ps[i].Value == name) return by.Args[i];
        return l;
    }

    [System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)]
    private LevelId InstantiateCompound(LevelId l, scoped in ParamArguments by)
    {
        LevelKind kind = Inspect(l, out LevelTraits flags, out int a, out int b);
        _step?.Invoke();
        if ((flags & LevelTraits.HasParam) == 0) return l;
        LevelId ca = new(a);
        if (kind == LevelKind.Succ)
        {
            LevelId next = InstantiateChildSucc(ca, in by);
            return next == ca ? l : Succ(next);
        }
        if (kind == LevelKind.Param) return ArgumentOf(l, a, in by);
        if (kind is not (LevelKind.Max or LevelKind.IMax))
        {
            if (kind is LevelKind.Zero or LevelKind.MVar) return l;
            throw new InvalidOperationException($"Unhandled level kind {kind}.");
        }

        LevelId cb = new(b);
        LevelId na = InstantiateChild(ca, in by);
        LevelId nb = InstantiateChild(cb, in by);
        if (na == ca && nb == cb) return l;
        return kind == LevelKind.Max ? MaxInstantiated(na, nb) : IMaxInstantiated(na, nb);
    }

    private LevelId InstantiateMemoNode(LevelId l, scoped in ParamArguments by, Dictionary<int, LevelId> memo)
    {
        if (memo.TryGetValue(l.Value, out LevelId cached)) return cached;
        LevelKind kind = Inspect(l, out LevelTraits flags, out int a, out int b);
        _step?.Invoke();
        if ((flags & LevelTraits.HasParam) == 0) return l;
        if (kind == LevelKind.Param) return ArgumentOf(l, a, in by);
        LevelId ca = new(a);
        if (kind == LevelKind.Succ)
        {
            RequireStack();
            LevelId next = InstantiateMemoNode(ca, in by, memo);
            LevelId succRes = next == ca ? l : Succ(next);
            memo[l.Value] = succRes;
            return succRes;
        }
        if (kind is not (LevelKind.Max or LevelKind.IMax))
        {
            if (kind is LevelKind.Zero or LevelKind.MVar) return l;
            throw new InvalidOperationException($"Unhandled level kind {kind}.");
        }

        RequireStack();
        LevelId cb = new(b);
        LevelId na = InstantiateMemoNode(ca, in by, memo);
        LevelId nb = cb == ca ? na : InstantiateMemoNode(cb, in by, memo);
        LevelId result = na == ca && nb == cb
            ? l
            : kind == LevelKind.Max ? MaxInstantiated(na, nb) : IMaxInstantiated(na, nb);
        memo[l.Value] = result;
        return result;
    }

    // ---- comparison ------------------------------------------------------

    /// <summary>Decides <c>a &lt;= b</c> for all assignments of the universe parameters.</summary>
    /// <remarks>
    /// Complete <c>imax</c> case-splitting branches two ways per distinct parameter in an
    /// <c>imax</c> position, so the search is exponential in that number in the worst case. It
    /// always ends (each split removes an <c>imax</c> and adds none), and it is not cut off: a
    /// step limit of 1,048,576 per comparison, which no rule called for, was removed on
    /// 10 December 2026. The recursion is bounded by the thread's stack, and running out of it
    /// declines the declaration, as everywhere else in the kernel. A caller that bounds its own
    /// steps passes <paramref name="step"/>, which is charged for every step of the comparison.
    /// </remarks>
    internal bool Leq(LevelId a, LevelId b, Action? step = null)
    {
        Action? outer = _step;
        _step = outer ?? step;
        try { return LeqCore(NormalizeCached(a), NormalizeCached(b), 0); }
        finally { _step = outer; }
    }

    /// <summary>Decides <c>a = b</c> for all assignments, i.e. <c>a &lt;= b</c> and <c>b &lt;= a</c>.</summary>
    internal bool Equiv(LevelId a, LevelId b, Action? step = null)
    {
        if (a == b)
        {
            Check(a);
            return true;
        }
        Action? outer = _step;
        _step = outer ?? step;
        try
        {
            LevelId na = NormalizeCached(a);
            LevelId nb = NormalizeCached(b);
            if (na == nb) return true;
            return LeqCore(na, nb, 0) && LeqCore(nb, na, 0);
        }
        finally { _step = outer; }
    }

    /// <summary>Decides <c>l &lt;= r + diff</c>. Both arguments must already be normalized.</summary>
    private bool LeqCore(LevelId l, LevelId r, int diff)
    {
        Step();

        if (l == r && diff >= 0)
            return true;

        LevelKind kl = Kind(l), kr = Kind(r);

        // 0 <= anything + diff, when diff is not negative.
        if (kl == LevelKind.Zero && diff >= 0)
            return true;

        // l <= 0 + diff with diff < 0 is impossible: every level is at least zero.
        if (kr == LevelKind.Zero && diff < 0)
            return false;

        // Strip successors into the offset.
        if (kl == LevelKind.Succ)
            return LeqCore(ChildA(l), r, diff - 1);
        if (kr == LevelKind.Succ)
            return LeqCore(l, ChildA(r), diff + 1);

        // max a b <= r  iff  a <= r and b <= r.
        if (kl == LevelKind.Max)
            return LeqCore(ChildA(l), r, diff)
                && LeqCore(ChildB(l), r, diff);

        // Any surviving imax must be resolved by a case split on its second argument
        // before splitting max on the right, and the split must be global — applied to
        // both sides at once — because the same parameter can occur in both.
        //
        // A direct syntactic bound is sufficient to return true without splitting; when it
        // does not hold, fall through to complete case-splitting.
        if (TryFindSplitParam(l, out LevelId param) || TryFindSplitParam(r, out param))
        {
            if (IsDirectlyBounded(l, r, diff))
                return true;
            return SplitOn(param, l, r, diff);
        }

        // From here neither side contains an imax at all, and l is atomic or Zero.
        // l <= max a b  is implied by  l <= a  or  l <= b.
        if (kr == LevelKind.Max)
            return LeqCore(l, ChildA(r), diff)
                || LeqCore(l, ChildB(r), diff);

        // Atoms.
        if (kl is LevelKind.Param or LevelKind.MVar && kr is LevelKind.Param or LevelKind.MVar)
            return l == r && diff >= 0;

        // A parameter is unbounded, so it is never below a constant.
        if (kl is LevelKind.Param or LevelKind.MVar && kr == LevelKind.Zero)
            return false;

        // Zero on the left with a negative offset needs the right side to be provably large,
        // and at this point it is atomic, so it may be zero.
        if (kl == LevelKind.Zero)
            return false;

        throw new InvalidOperationException(
            $"Unhandled level comparison: {kl} vs {kr}. Normalization should have removed this case.");
    }

    // Sufficient non-splitting check for l <= r + diff when an imax is present.
    // Returning true is always sound; returning false falls through to complete splitting.
    private bool IsDirectlyBounded(LevelId l, LevelId r, int diff)
    {
        Step();
        if (IsBoundedByOperand(l, r, diff))
            return true;

        LevelKind kl = Kind(l);
        if (kl == LevelKind.Succ)
            return IsDirectlyBounded(ChildA(l), r, diff - 1);
        if (kl == LevelKind.Max)
            return IsDirectlyBounded(ChildA(l), r, diff)
                && IsDirectlyBounded(ChildB(l), r, diff);
        if (kl == LevelKind.IMax)
            return IsDirectlyBounded(ChildA(l), r, diff)
                && IsDirectlyBounded(ChildB(l), r, diff);
        return false;
    }

    private bool IsBoundedByOperand(LevelId l, LevelId r, int diff)
    {
        Step();
        LevelId cur = r;
        int off = diff;
        while (Kind(cur) == LevelKind.Succ)
        {
            off++;
            cur = ChildA(cur);
        }

        if (l == cur && off >= 0)
            return true;
        if (Kind(l) == LevelKind.Zero && off >= 0)
            return true;
        if (Kind(cur) == LevelKind.Max)
            return IsBoundedByOperand(l, ChildA(cur), off)
                || IsBoundedByOperand(l, ChildB(cur), off);
        return false;
    }

    /// <summary>
    /// Finds the second argument of some <c>imax</c> anywhere in <paramref name="l"/>, which
    /// is the parameter a case split must branch on.
    /// </summary>
    /// <remarks>
    /// Each split eliminates at least one imax — substituting the parameter with zero
    /// collapses the imax to zero, and substituting a successor collapses it to a max — and
    /// creates none, so the recursion terminates.
    /// </remarks>
    private bool TryFindSplitParam(LevelId l, out LevelId param)
    {
        param = Node(Check(l)).Split;
        if (param == Zero) return false;
        if (!IsAtomicNonZero(param))
            throw new InvalidOperationException(
                "Normalized imax must have a Param or MVar second argument; " +
                $"found {Kind(param)}. The level was not normalized.");
        return true;
    }

    private bool SplitOn(LevelId param, LevelId l, LevelId r, int diff)
    {
        // Case 1: the parameter is zero.
        LevelId l0 = NormalizeCached(Substitute(l, param, Zero));
        LevelId r0 = NormalizeCached(Substitute(r, param, Zero));
        if (!LeqCore(l0, r0, diff))
            return false;

        // Case 2: the parameter is a successor, hence non-zero.
        LevelId s = Succ(param);
        LevelId l1 = NormalizeCached(Substitute(l, param, s));
        LevelId r1 = NormalizeCached(Substitute(r, param, s));
        return LeqCore(l1, r1, diff);
    }

    // ---- diagnostics -----------------------------------------------------

    /// <summary>Renders a level. For diagnostics only — never for identity.</summary>
    public string Format(LevelId l, NameTable names)
    {
        ArgumentNullException.ThrowIfNull(names);
        var sb = new StringBuilder();
        Render(l, names, sb);
        return sb.ToString();
    }

    private void Render(LevelId l, NameTable names, StringBuilder sb)
    {
        switch (Kind(l))
        {
            case LevelKind.Zero:
                sb.Append('0');
                break;
            case LevelKind.Succ:
                Render(ChildA(l), names, sb);
                sb.Append("+1");
                break;
            case LevelKind.Max:
                sb.Append("max(");
                Render(ChildA(l), names, sb);
                sb.Append(", ");
                Render(ChildB(l), names, sb);
                sb.Append(')');
                break;
            case LevelKind.IMax:
                sb.Append("imax(");
                Render(ChildA(l), names, sb);
                sb.Append(", ");
                Render(ChildB(l), names, sb);
                sb.Append(')');
                break;
            case LevelKind.Param:
                sb.Append(names.Format(ParamName(l)));
                break;
            case LevelKind.MVar:
                sb.Append("?u").Append(MVarId(l));
                break;
            default:
                sb.Append("<bad>");
                break;
        }
    }
}
