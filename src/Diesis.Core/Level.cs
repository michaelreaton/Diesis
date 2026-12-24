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
public readonly record struct LevelId(int Value);

/// <summary>Cached properties of a level, computed once at construction.</summary>
[Flags]
public enum LevelTraits : byte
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
#if DIESIS_V5
    private readonly struct LNode(LevelKind kind, LevelTraits flags, int a, int b, LevelId split, bool positive)
#else
    private readonly struct LNode(LevelKind kind, LevelTraits flags, int a, int b, LevelId split)
#endif
    {
        public readonly LevelKind Kind = kind;
        public readonly LevelTraits Flags = flags;
#if DIESIS_V5
        // True for levels strictly above zero under every substitution.
        public readonly bool Positive = positive;
#endif
        public readonly int A = a;
        public readonly int B = b;
        // Second argument of the first imax in preorder. Zero means none,
        // since IMax(_, Zero) simplifies to Zero before interning.
        public readonly LevelId Split = split;
    }

    private const int ForkBit = 1 << 30;
    internal const int MaxLevelsPerSpace = ForkBit;

    private readonly int _maxLevels;
#if !DIESIS_V5
    private readonly record struct Key(LevelKind Kind, int A, int B);

    private readonly List<LNode> _nodes = new();
    private readonly Dictionary<Key, LevelId> _intern = new();
    private readonly Dictionary<int, LevelId> _normalCache = new();

    /// <summary>
    /// For an arena made by <see cref="Fork"/>: the list and the two tables of the arena it
    /// was made from, which hold every level the fork started with. They are read here and
    /// never written; this arena's own hold only what it has made since. Null otherwise.
    /// </summary>
    private readonly List<LNode>? _baseNodes;
    private readonly Dictionary<Key, LevelId>? _baseIntern;
    private readonly Dictionary<int, LevelId>? _baseNormalCache;
#endif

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

#if !DIESIS_V5
    private LNode Node(int id)
    {
        if (_baseNodes is not null)
        {
            if (_useForkBit)
                return (id & ForkBit) != 0 ? _nodes[id & ~ForkBit] : _baseNodes[id];
            return id < _forkBase ? _baseNodes[id] : _nodes[id - _forkBase];
        }
        return _nodes[id];
    }

#endif
    private bool _frozen;

    /// <summary>
    /// Charged once per step of normalisation, substitution and comparison, for the duration of
    /// the outermost public call that was given one. The type checker passes its own, so that a
    /// step ceiling a caller sets bounds level work as well.
    /// </summary>
    private Action? _step;

    public static readonly LevelId Zero = new(0);

    public LevelArena() : this(MaxLevelsPerSpace) { }

#if !DIESIS_V5
    internal LevelArena(int maxLevels)
    {
        if (maxLevels is < 2 or > MaxLevelsPerSpace)
            throw new ArgumentOutOfRangeException(nameof(maxLevels), maxLevels,
                $"Level capacity must be in 2..{MaxLevelsPerSpace}.");
        _maxLevels = maxLevels;
        _nodes.Add(new LNode(LevelKind.Zero, LevelTraits.None, 0, 0, Zero));
        _intern.Add(new Key(LevelKind.Zero, 0, 0), Zero);
    }

    private LevelArena(LevelArena source, bool fork, bool useForkBit = false, int? maxLevels = null)
    {
        _maxLevels = maxLevels ?? source._maxLevels;
        if (fork)
        {
            _baseNodes = source._nodes;
            _forkBase = source._nodes.Count;
            _useForkBit = useForkBit;
            _baseIntern = source._intern;
            _baseNormalCache = source._normalCache;
        }
        else
        {
            _nodes = new List<LNode>(source._nodes);
            _intern = new Dictionary<Key, LevelId>(source._intern);
            _normalCache = new Dictionary<int, LevelId>(source._normalCache);
        }
    }

    private LevelArena(LevelArena source, LevelArena spent, int? maxLevels = null)
    {
        _maxLevels = maxLevels ?? source._maxLevels;
        _baseNodes = source._nodes;
        _forkBase = source._nodes.Count;
        _useForkBit = true;
        _baseIntern = source._intern;
        _baseNormalCache = source._normalCache;
        _nodes = spent._nodes;
        _intern = spent._intern;
        _normalCache = spent._normalCache;
        spent._spent = true;
        _reusedFrom = spent;
    }

#endif
    /// <summary>
    /// A copy that shares nothing with this arena: every level here has the same id there, and
    /// levels made in either afterwards are unknown to the other.
    /// </summary>
    /// <remarks>
    /// The caller must not be adding levels to this arena while it is copied.
    /// </remarks>
    public LevelArena Clone()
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
    public void Freeze() => _frozen = true;

    /// <summary>Allows changes again. The caller must have stopped using every fork.</summary>
    public void Thaw() => _frozen = false;

    /// <summary>Whether <see cref="Freeze"/> is in force.</summary>
    public bool IsFrozen => _frozen;

    /// <summary>
    /// An arena for one more checking thread (<see cref="ExprArena.Fork"/>): every level of
    /// this arena has the same id there, and the levels made in the fork are its own.
    /// </summary>
    public LevelArena Fork()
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
    public LevelArena ForkReusable(LevelArena? spent = null)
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
#if DIESIS_V5
            if (!ReferenceEquals(spent._base, this) || !spent._useForkBit || spent._spent)
#else
            if (spent._baseIntern is null || !spent._useForkBit || spent._spent
                || !ReferenceEquals(spent._baseNodes, _nodes))
#endif
            {
                throw new ArgumentException("Only an unspent reusable fork of this level arena can be reused.", nameof(spent));
            }
#if DIESIS_V5
            if (spent._nodeCount >= maxForkLevels || HasParentOverlap(spent))
#else
            if (spent._nodes.Count >= maxForkLevels || HasParentOverlap(spent))
#endif
            {
                spent._spent = true;
                return new(this, fork: true, useForkBit: true, maxLevels: maxForkLevels);
            }
            return new(this, spent, maxLevels: maxForkLevels);
        }
        return new(this, fork: true, useForkBit: true, maxLevels: maxForkLevels);
    }

#if !DIESIS_V5
    /// <summary>
    /// Returns true if any level added to the parent since <paramref name="spent"/> was forked
    /// has the same structural key as a fork-local level in <paramref name="spent"/>. When false,
    /// parent and fork-local trees are strictly disjoint by induction on index, so hash-consing
    /// uniqueness holds across the combined arena.
    /// </summary>
    private bool HasParentOverlap(LevelArena spent)
    {
        for (int i = spent._forkBase; i < _nodes.Count; i++)
        {
            LNode n = _nodes[i];
            if (spent._intern.ContainsKey(new Key(n.Kind, n.A, n.B)))
                return true;
        }
        return false;
    }

    internal bool IsCompatibleForkOf(LevelArena parent)
    {
        if (ReferenceEquals(this, parent)) return false;
        if (_baseNodes is not null)
            return ReferenceEquals(_baseNodes, parent._nodes) && _forkBase == parent._nodes.Count;
        return Count == parent.Count;
    }

#endif
    internal bool ReusedForkLevelsFrom(LevelArena spent) => ReferenceEquals(_reusedFrom, spent);

    /// <summary>Whether this arena was made by <see cref="Fork"/>.</summary>
#if DIESIS_V5
    public bool IsFork => _base is not null;
#else
    public bool IsFork => _baseIntern is not null;
#endif

    private void RequireWritable()
    {
        if (_frozen)
            throw new InvalidOperationException(
                "The level arena is frozen while other threads read it; nothing can be added.");
    }

#if !DIESIS_V5
    /// <summary>Cached properties of a level, computed once at construction.</summary>
    public LevelTraits Flags(LevelId l)
    {
        // Same bounds as Check followed by Node for the two common layouts, read in place.
        int v = l.Value;
        List<LNode>? baseNodes = _baseNodes;
        if (baseNodes is null)
        {
            Span<LNode> own = CollectionsMarshal.AsSpan(_nodes);
            if ((uint)v < (uint)own.Length) return own[v].Flags;
        }
        else if ((uint)v < (uint)_forkBase)
        {
            Span<LNode> shared = CollectionsMarshal.AsSpan(baseNodes);
            if ((uint)v < (uint)shared.Length) return shared[v].Flags;
        }
        return Node(Check(l)).Flags;
    }

    public bool HasParam(LevelId l) => (Flags(l) & LevelTraits.HasParam) != 0;

    public bool HasMVar(LevelId l) => (Flags(l) & LevelTraits.HasMVar) != 0;

    public int Count => _forkBase + _nodes.Count;

    // ---- accessors -------------------------------------------------------

    public LevelKind Kind(LevelId l) => Node(Check(l)).Kind;

    /// <summary>First child of <c>Succ</c>/<c>Max</c>/<c>IMax</c>.</summary>
    public LevelId ChildA(LevelId l)
    {
        LNode n = Node(Check(l));
        if (n.Kind is not (LevelKind.Succ or LevelKind.Max or LevelKind.IMax))
            throw new InvalidOperationException($"Level of kind {n.Kind} has no child A.");
        return new LevelId(n.A);
    }

    /// <summary>Second child of <c>Max</c>/<c>IMax</c>.</summary>
    public LevelId ChildB(LevelId l)
    {
        LNode n = Node(Check(l));
        if (n.Kind is not (LevelKind.Max or LevelKind.IMax))
            throw new InvalidOperationException($"Level of kind {n.Kind} has no child B.");
        return new LevelId(n.B);
    }

    public NameId ParamName(LevelId l)
    {
        LNode n = Node(Check(l));
        if (n.Kind != LevelKind.Param)
            throw new InvalidOperationException($"Level of kind {n.Kind} is not a parameter.");
        return new NameId(n.A);
    }

    public int MVarId(LevelId l)
    {
        LNode n = Node(Check(l));
        if (n.Kind != LevelKind.MVar)
            throw new InvalidOperationException($"Level of kind {n.Kind} is not a metavariable.");
        return n.A;
    }

    public bool IsZero(LevelId l) => Kind(l) == LevelKind.Zero;

    /// <summary>True for <c>Param</c> and <c>MVar</c> — the levels an imax must case-split on.</summary>
    public bool IsAtomicNonZero(LevelId l) => Kind(l) is LevelKind.Param or LevelKind.MVar;

    // ---- constructors ----------------------------------------------------
#endif

#if !DIESIS_V5
    public LevelId Succ(LevelId a) => Mk(LevelKind.Succ, Check(a), 0);

#endif
    public LevelId Param(NameId name) => Mk(LevelKind.Param, name.Value, 0);

    public LevelId MVar(int id) => Mk(LevelKind.MVar, id, 0);

    /// <summary>Builds <c>max a b</c> with only the cheap syntactic simplifications.</summary>
    public LevelId Max(LevelId a, LevelId b)
    {
        Check(a);
        Check(b);
        if (a == b) return a;
        if (IsZero(a)) return b;
        if (IsZero(b)) return a;
        return Mk(LevelKind.Max, a.Value, b.Value);
    }

    /// <summary>Builds <c>imax a b</c>: zero when <paramref name="b"/> is zero, else <c>max a b</c>.</summary>
    public LevelId IMax(LevelId a, LevelId b)
    {
        Check(a);
        Check(b);
        if (IsZero(b)) return Zero;                       // imax a 0 = 0
        if (a == b) return a;                             // imax a a = a
        if (IsZero(a)) return b;                          // imax 0 b = b  (b known non-zero here only if...)
        if (Kind(b) == LevelKind.Succ) return Max(a, b);  // b definitely non-zero
        return Mk(LevelKind.IMax, a.Value, b.Value);
    }

    /// <summary>Builds the literal level <paramref name="n"/>, i.e. <c>Succ^n Zero</c>.</summary>
    public LevelId Literal(int n)
    {
        ArgumentOutOfRangeException.ThrowIfNegative(n);
        LevelId l = Zero;
        for (int i = 0; i < n; i++) l = Succ(l);
        return l;
    }

#if !DIESIS_V5
    private LevelId Mk(LevelKind kind, int a, int b)
    {
        var key = new Key(kind, a, b);
        if (_intern.TryGetValue(key, out LevelId existing))
            return existing;
        if (_baseIntern is not null && _baseIntern.TryGetValue(key, out LevelId shared))
            return shared;

        RequireWritable();
        if (_spent)
            throw new InvalidOperationException("A spent forked level arena cannot be written to.");

        if (_baseIntern is not null)
        {
            if (_useForkBit)
            {
                if (_nodes.Count >= _maxLevels)
                    throw new BudgetExceededException(
                        $"The forked level arena reached its capacity of {_maxLevels:N0} fork-local levels.");
            }
            else if (_nodes.Count >= _maxLevels || (long)_forkBase + _nodes.Count >= int.MaxValue)
            {
                throw new BudgetExceededException(
                    $"The forked level arena reached its capacity of {_maxLevels:N0} levels.");
            }
        }
        else if (_nodes.Count >= _maxLevels)
        {
            throw new BudgetExceededException(
                $"The level arena reached its capacity of {_maxLevels:N0} levels.");
        }

        // Read the children once. A split in the left branch takes precedence
        // over one in the right, and an imax takes precedence over its children.
        LevelTraits flags;
        LevelId split = Zero;
        switch (kind)
        {
            case LevelKind.Param:
                flags = LevelTraits.HasParam;
                break;
            case LevelKind.MVar:
                flags = LevelTraits.HasMVar;
                break;
            case LevelKind.Succ:
                LNode child = Node(a);
                flags = child.Flags;
                split = child.Split;
                break;
            case LevelKind.Max:
            case LevelKind.IMax:
                LNode left = Node(a), right = Node(b);
                flags = left.Flags | right.Flags;
                split = kind == LevelKind.IMax ? new LevelId(b)
                    : left.Split != Zero ? left.Split : right.Split;
                break;
            default:
                throw new InvalidOperationException($"Unhandled level kind {kind}.");
        }

        var id = _baseIntern is not null
            ? (_useForkBit ? new LevelId(ForkBit | _nodes.Count) : new LevelId(_forkBase + _nodes.Count))
            : new LevelId(_nodes.Count);
        _nodes.Add(new LNode(kind, flags, a, b, split));
        _intern.Add(key, id);
        return id;
    }

    private int Check(LevelId l)
    {
        int v = l.Value;
        if (_baseNodes is not null)
        {
            if (_useForkBit)
            {
                if ((v & ForkBit) != 0)
                {
                    if ((uint)(v & ~ForkBit) >= (uint)_nodes.Count)
                        throw new ArgumentOutOfRangeException(nameof(l), v, "LevelId is not in this arena.");
                    return v;
                }
                if ((uint)v >= (uint)_forkBase)
                    throw new ArgumentOutOfRangeException(nameof(l), v, "LevelId is not in this arena.");
                return v;
            }
            if ((uint)v >= (uint)(_forkBase + _nodes.Count))
                throw new ArgumentOutOfRangeException(nameof(l), v, "LevelId is not in this arena.");
            return v;
        }
        if ((uint)v >= (uint)_nodes.Count)
            throw new ArgumentOutOfRangeException(nameof(l), v, "LevelId is not in this arena.");
        return v;
    }

#endif
    // ---- normalization ---------------------------------------------------

    /// <summary>
    /// Canonical form. After normalization the second argument of every surviving
    /// <c>IMax</c> is a <c>Param</c> or <c>MVar</c> — every other case is rewritten away,
    /// which is what keeps <see cref="Leq"/>'s case analysis tractable.
    /// </summary>
    /// <param name="l">The level.</param>
    /// <param name="step">Charged once per step, when given.</param>
    public LevelId Normalize(LevelId l, Action? step = null)
    {
#if DIESIS_V5
        if (_base is null)
        {
            int v = l.Value;
            if ((uint)v < (uint)_nodeCount)
            {
                int cached = _normalOwn[v];
                if (cached != 0) return new LevelId(unchecked(cached - 1));
            }
        }
#endif
        Action? outer = _step;
        _step = outer ?? step;
        try { return NormalizeCached(l); }
        finally { _step = outer; }
    }

#if !DIESIS_V5
    private LevelId NormalizeCached(LevelId l)
    {
        Check(l);
        if (_baseNormalCache is not null && _baseNormalCache.TryGetValue(l.Value, out LevelId shared))
            return shared;
        if (_normalCache.TryGetValue(l.Value, out LevelId cached))
            return cached;

        LevelId result = NormalizeCore(l);
        RequireWritable();
        _normalCache[l.Value] = result;
        return result;
    }

#endif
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
#if DIESIS_V5
                // succ (max a b) = max (succ a) (succ b). A maximum already keeps
                // its offsets on the operands, so spell the successor of one the
                // same way and equal sorts intern as one value.
                if (Kind(inner) == LevelKind.Max)
                {
                    LevelId raised = Succ(inner);
                    return MaxNormalized(raised, raised);
                }
#endif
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
#if DIESIS_V5
                LevelId na = NormalizeCached(a);
                // imax 1 b = b: zero when b is zero, and otherwise b is at least one.
                if (Kind(na) == LevelKind.Succ && IsZero(ChildA(na))) return b;
                return IMax(na, b);
#else
                return IMax(NormalizeCached(a), b);
#endif
            }

            default:
                throw new InvalidOperationException($"Unhandled level kind {Kind(l)}.");
        }
    }

#if !DIESIS_V5
    /// <summary>
    /// Normalizing <c>max</c>: flatten, decompose each operand into base + offset, keep the
    /// largest offset per base, drop numerals dominated by another operand's offset, and
    /// rebuild in a canonical order.
    /// </summary>
    private LevelId MaxNormalized(LevelId a, LevelId b)
    {
        var parts = new List<(LevelId Base, int Off)>();
        Flatten(a, 0, parts);
        Flatten(b, 0, parts);

        // Largest offset wins per distinct base.
        var best = new Dictionary<int, int>();
        foreach ((LevelId bas, int off) in parts)
        {
            if (!best.TryGetValue(bas.Value, out int cur) || off > cur)
                best[bas.Value] = off;
        }

        // A numeral k is subsumed by any non-zero base with offset >= k, since every level
        // is at least zero and so base+off >= off >= k.
        if (best.TryGetValue(Zero.Value, out int numeral))
        {
            foreach (KeyValuePair<int, int> kv in best)
            {
                if (kv.Key != Zero.Value && kv.Value >= numeral)
                {
                    best.Remove(Zero.Value);
                    break;
                }
            }
        }

        if (best.Count == 0)
            return Zero;

        // Canonical order so that structurally equal maxima intern to one node.
        var keys = new List<int>(best.Keys);
        keys.Sort();

        LevelId result = default;
        bool first = true;
        foreach (int baseVal in keys)
        {
            LevelId term = AddOffset(new LevelId(baseVal), best[baseVal]);
            result = first ? term : Mk(LevelKind.Max, result.Value, term.Value);
            first = false;
        }

        return result;
    }

    private void Flatten(LevelId l, int extra, List<(LevelId Base, int Off)> acc)
    {
        Step();
        LevelId cur = l;
        int off = extra;

        while (Kind(cur) == LevelKind.Succ)
        {
            off++;
            cur = ChildA(cur);
        }

        if (Kind(cur) == LevelKind.Max)
        {
            // (max x y) + off = max (x + off) (y + off)
            Flatten(ChildA(cur), off, acc);
            Flatten(ChildB(cur), off, acc);
        }
        else
        {
            acc.Add((cur, off));
        }
    }

#endif
    private LevelId AddOffset(LevelId l, int off)
    {
        for (int i = 0; i < off; i++) l = Succ(l);
        return l;
    }

    // ---- substitution ----------------------------------------------------

    /// <summary>Replaces every occurrence of <paramref name="target"/> with <paramref name="replacement"/>.</summary>
    public LevelId Substitute(LevelId l, LevelId target, LevelId replacement)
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
                return Succ(Substitute(ChildA(l), target, replacement));
            case LevelKind.Max:
                return Max(Substitute(ChildA(l), target, replacement),
                           Substitute(ChildB(l), target, replacement));
            case LevelKind.IMax:
                return IMax(Substitute(ChildA(l), target, replacement),
                            Substitute(ChildB(l), target, replacement));
            default:
                throw new InvalidOperationException($"Unhandled level kind {Kind(l)}.");
        }
    }

    /// <summary>Instantiates universe parameters by position, as for a polymorphic constant.</summary>
    public LevelId InstantiateParams(LevelId l, ReadOnlySpan<NameId> ps, ReadOnlySpan<LevelId> args)
    {
        if (ps.Length != args.Length)
            throw new ArgumentException("Parameter and argument counts differ.", nameof(args));

#if DIESIS_V5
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
    private LevelId InstantiateChild(LevelId l, scoped in ParamArguments by)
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
            LevelId next = InstantiateChild(ca, in by);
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
        return kind == LevelKind.Max ? Max(na, nb) : IMax(na, nb);
#else
        Check(l);
        Step();
        switch (Kind(l))
        {
            case LevelKind.Zero:
            case LevelKind.MVar:
                return l;
            case LevelKind.Param:
            {
                NameId n = ParamName(l);
                for (int i = 0; i < ps.Length; i++)
                    if (ps[i] == n) return args[i];
                return l;
            }
            case LevelKind.Succ:
                return Succ(InstantiateParams(ChildA(l), ps, args));
            case LevelKind.Max:
                return Max(InstantiateParams(ChildA(l), ps, args),
                           InstantiateParams(ChildB(l), ps, args));
            case LevelKind.IMax:
                return IMax(InstantiateParams(ChildA(l), ps, args),
                            InstantiateParams(ChildB(l), ps, args));
            default:
                throw new InvalidOperationException($"Unhandled level kind {Kind(l)}.");
        }
#endif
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
    public bool Leq(LevelId a, LevelId b, Action? step = null)
    {
        Action? outer = _step;
        _step = outer ?? step;
        try { return LeqCore(NormalizeCached(a), NormalizeCached(b), 0); }
        finally { _step = outer; }
    }

    /// <summary>Decides <c>a = b</c> for all assignments, i.e. <c>a &lt;= b</c> and <c>b &lt;= a</c>.</summary>
#if DIESIS_V5
    public bool Equiv(LevelId a, LevelId b, Action? step = null)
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
#else
    public bool Equiv(LevelId a, LevelId b, Action? step = null) => Leq(a, b, step) && Leq(b, a, step);
#endif

    /// <summary>Decides <c>l &lt;= r + diff</c>. Both arguments must already be normalized.</summary>
    private bool LeqCore(LevelId l, LevelId r, int diff)
    {
        Step();

        if (l == r && diff >= 0)
            return true;

        // Any surviving imax must be resolved by a case split on its second argument
        // BEFORE any structural rule runs, and the split must be global — applied to both
        // sides at once — because the same parameter can occur in both.
        //
        // Splitting only when an imax sits at the head is unsound in the incompleteness
        // direction: for `u+1 <= max(imax(u+1, u), v+1)` the head of the right side is a
        // max, so the max rule distributes into two independent branches, and neither
        // branch alone holds. It only holds once you know whether u is zero, which is
        // exactly what the split establishes. Found by the semantic-model property test.
        if (TryFindSplitParam(l, out LevelId param) || TryFindSplitParam(r, out param))
            return SplitOn(param, l, r, diff);

        // From here neither side contains an imax at all.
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

        // l <= max a b  is implied by  l <= a  or  l <= b.  Sound here because the left
        // side is atomic at this point: max on the left and imax on either side are both
        // already handled above.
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
