// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Numerics;
using System.Runtime.CompilerServices;

namespace Diesis;

// Dense level ids index the nodes and their normal forms. Only a fork can
// normalize a shared, frozen level into a new local id, so those results
// live in a separate cache owned by the fork.
public sealed partial class LevelArena
{
    private LNode[] _nodes;
    private int _nodeCount;
    // Open-addressed table storing (ownNodeIndex + 1); 0 means empty.
    private int[] _internSlots;
    // Direct-indexed normal-form cache for own nodes: stores (normalId.Value + 1); 0 means uncached.
    private int[] _normalOwn;
    // The successor of a level, by its id, once it has been asked for. A node is never changed
    // or removed, so what is here stays right. Zero, which is no successor, means none is
    // known. A fork keeps its own, for the levels of its parent only.
    private int[] _successorOwn;
    // On a fork, the normal forms it found for its parent's levels, stored as in _normalOwn.
    private int[] _normalParent = [];

    private readonly LevelArena? _base;

    // The nodes of the ids below _lowCount: all of them on an arena that is no fork, and on a
    // fork those of its parent, which is frozen while the fork is in use. Nodes are never
    // changed and growing copies them, so an array taken here stays right for these ids.
    private LNode[] _low;
    private int _lowCount;

    internal LevelArena(int maxLevels)
    {
        if (maxLevels is < 2 or > MaxLevelsPerSpace)
            throw new ArgumentOutOfRangeException(nameof(maxLevels), maxLevels,
                $"Level capacity must be in 2..{MaxLevelsPerSpace}.");
        _maxLevels = maxLevels;
        _nodes = new LNode[32];
        _normalOwn = new int[32];
        _successorOwn = new int[32];
        _internSlots = new int[64];
        _nodes[0] = new LNode(LevelKind.Zero, LevelTraits.None, 0, 0, Zero, false);
        _nodeCount = 1;
        _low = _nodes;
        _lowCount = 1;
        InsertInternOwn(0, LevelKind.Zero, 0, 0);
    }

    private LevelArena(LevelArena source, bool fork, bool useForkBit = false, int? maxLevels = null)
    {
        _maxLevels = maxLevels ?? source._maxLevels;
        if (fork)
        {
            _base = source;
            _forkBase = source._nodeCount;
            _useForkBit = useForkBit;
            _nodes = new LNode[16];
            _normalOwn = new int[16];
            _successorOwn = [];
            _internSlots = new int[32];
            _low = source._nodes;
            _lowCount = _forkBase;
        }
        else
        {
            _nodeCount = source._nodeCount;
            _nodes = new LNode[source._nodes.Length];
            Array.Copy(source._nodes, _nodes, _nodeCount);
            _normalOwn = new int[source._normalOwn.Length];
            Array.Copy(source._normalOwn, _normalOwn, _nodeCount);
            _successorOwn = new int[source._nodes.Length];
            _internSlots = (int[])source._internSlots.Clone();
            _low = _nodes;
            _lowCount = _nodeCount;
        }
    }

    private LevelArena(LevelArena source, LevelArena spent, int? maxLevels = null)
    {
        _maxLevels = maxLevels ?? source._maxLevels;
        _base = source;
        _forkBase = source._nodeCount;
        _useForkBit = true;
        _nodes = spent._nodes;
        _nodeCount = spent._nodeCount;
        _low = source._nodes;
        _lowCount = _forkBase;
        _internSlots = spent._internSlots;
        _normalOwn = spent._normalOwn;
        // Its levels keep their ids here, and the parent has made none of them since.
        _successorOwn = spent._successorOwn;
        spent._successorOwn = [];
        _normalParent = spent._normalParent;
        spent._normalParent = [];
        _operands = spent._operands;
        _merged = spent._merged;
        spent._operands = [];
        spent._merged = [];
        spent._spent = true;
        _reusedFrom = spent;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static uint HashKey(LevelKind kind, int a, int b)
    {
        uint h = BitOperations.Crc32C(unchecked((uint)kind * 0x9E3779B1u), unchecked((uint)a));
        return BitOperations.Crc32C(h, unchecked((uint)b));
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static int Bucket(uint hash, int length)
        => (int)(((ulong)hash * (uint)length) >> 32);

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private LevelId OwnId(int idx)
        => _base is null
            ? new LevelId(idx)
            : (_useForkBit ? new LevelId(ForkBit | idx) : new LevelId(_forkBase + idx));

    private void InsertInternOwn(int idx, LevelKind kind, int a, int b)
    {
        int[] slots = _internSlots;
        int len = slots.Length;
        int bucket = Bucket(HashKey(kind, a, b), len);
        while (slots[bucket] != 0)
            if (++bucket == len) bucket = 0;
        slots[bucket] = idx + 1;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private void GrowIntern()
    {
        int newLen = (int)Math.Min(Array.MaxLength, 2L * _internSlots.Length);
        var next = new int[newLen];
        LNode[] nodes = _nodes;
        int count = _nodeCount;
        for (int i = 0; i < count; i++)
        {
            ref readonly LNode n = ref nodes[i];
            int bucket = Bucket(HashKey(n.Kind, n.A, n.B), newLen);
            while (next[bucket] != 0)
                if (++bucket == newLen) bucket = 0;
            next[bucket] = i + 1;
        }
        _internSlots = next;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private void GrowNodes()
    {
        int newLen = (int)Math.Min(_maxLevels, 2L * _nodes.Length);
        if (newLen <= _nodes.Length) newLen = _nodes.Length + 1;
        Array.Resize(ref _nodes, newLen);
        Array.Resize(ref _normalOwn, newLen);
        if (_base is not null) return;
        _low = _nodes;
        Array.Resize(ref _successorOwn, newLen);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private bool TryFindOwn(LevelKind kind, int a, int b, uint hash, out int ownIdx, out int freeBucket)
    {
        int[] slots = _internSlots;
        int len = slots.Length;
        LNode[] nodes = _nodes;
        int bucket = Bucket(hash, len);
        while (true)
        {
            int entry = slots[bucket];
            if (entry == 0)
            {
                ownIdx = -1;
                freeBucket = bucket;
                return false;
            }
            int idx = entry - 1;
            ref readonly LNode n = ref nodes[idx];
            if (n.Kind == kind && n.A == a && n.B == b)
            {
                ownIdx = idx;
                freeBucket = bucket;
                return true;
            }
            if (++bucket == len) bucket = 0;
        }
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private ref readonly LNode NodeRef(int id)
    {
        if ((uint)id < (uint)_lowCount) return ref Table.AtField(in _low, (nint)(uint)id);
        return ref _nodes[_useForkBit ? id & ~ForkBit : id - _forkBase];
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private ref readonly LNode CheckedNodeRef(LevelId l)
    {
        int v = l.Value;
        if ((uint)v < (uint)_lowCount) return ref Table.AtField(in _low, (nint)(uint)v);
        return ref CheckedNodeRefFork(l);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private ref readonly LNode CheckedNodeRefFork(LevelId l)
    {
        int v = Check(l);
        return ref NodeRef(v);
    }

    [System.Diagnostics.CodeAnalysis.DoesNotReturn]
    [MethodImpl(MethodImplOptions.NoInlining)]
    private static void ThrowOutOfRange(LevelId l)
        => throw new ArgumentOutOfRangeException(nameof(l), l.Value, "LevelId is not in this arena.");

    /// <summary>
    /// Returns true if any level added to the parent since <paramref name="spent"/> was forked
    /// has the same structural key as a fork-local level in <paramref name="spent"/>. When false,
    /// parent and fork-local trees are strictly disjoint by induction on index, so hash-consing
    /// uniqueness holds across the combined arena.
    /// </summary>
    private bool HasParentOverlap(LevelArena spent)
    {
        LNode[] nodes = _nodes;
        int count = _nodeCount;
        for (int i = spent._forkBase; i < count; i++)
        {
            ref readonly LNode n = ref nodes[i];
            uint h = HashKey(n.Kind, n.A, n.B);
            if (spent.TryFindOwn(n.Kind, n.A, n.B, h, out _, out _))
                return true;
        }
        return false;
    }

    internal bool IsCompatibleForkOf(LevelArena parent)
    {
        if (ReferenceEquals(this, parent)) return false;
        if (_base is not null)
            return ReferenceEquals(_base, parent) && _forkBase == parent._nodeCount;
        return Count == parent.Count;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private LNode Node(int id) => NodeRef(id);

    // A declaration walk consumes the flags and the appropriate payload
    // from the same checked node, including on a fork.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal LevelKind Inspect(LevelId level, out LevelTraits flags, out int a, out int b)
    {
        ref readonly LNode node = ref CheckedNodeRef(level);
        flags = node.Flags;
        a = node.A;
        b = node.B;
        return node.Kind;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal LevelTraits Flags(LevelId l) => CheckedNodeRef(l).Flags;

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal bool HasParam(LevelId l) => (CheckedNodeRef(l).Flags & LevelTraits.HasParam) != 0;

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal bool TryGetParamName(LevelId l, out int nameValue)
    {
        ref readonly LNode n = ref CheckedNodeRef(l);
        nameValue = n.A;
        return n.Kind == LevelKind.Param;
    }

    // The same for a level of the shared part, with one test for the level and its operand,
    // whose id is smaller. False says nothing about any other level.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal bool TryGetEarlyParam(LevelId l, out int nameValue, out bool isSucc)
    {
        isSucc = false;
        nameValue = 0;
        if ((uint)l.Value >= (uint)_lowCount) return false;
        ref LNode low = ref Table.AtField(in _low, 0);
        ref readonly LNode n = ref System.Runtime.CompilerServices.Unsafe.Add(ref low, (nint)(uint)l.Value);
        if (n.Kind == LevelKind.Succ)
        {
            isSucc = true;
            n = ref System.Runtime.CompilerServices.Unsafe.Add(ref low, (nint)(uint)n.A);
        }
        nameValue = n.A;
        return n.Kind == LevelKind.Param;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal bool TryGetParamOrSuccParam(LevelId l, out int nameValue, out bool isSucc)
    {
        ref readonly LNode n = ref CheckedNodeRef(l);
        if (n.Kind == LevelKind.Param)
        {
            nameValue = n.A;
            isSucc = false;
            return true;
        }
        if (n.Kind == LevelKind.Succ)
        {
            ref readonly LNode inner = ref NodeRef(n.A);
            if (inner.Kind == LevelKind.Param)
            {
                nameValue = inner.A;
                isSucc = true;
                return true;
            }
        }
        nameValue = 0;
        isSucc = false;
        return false;
    }

    // Yes only for a level of the first block. No says nothing.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal bool IsEarlySuccOf(LevelId l, LevelId inner)
    {
        if ((uint)l.Value >= (uint)_lowCount) return false;
        ref readonly LNode n = ref Table.AtField(in _low, (nint)(uint)l.Value);
        return n.Kind == LevelKind.Succ && n.A == inner.Value;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal bool IsSuccOf(LevelId l, LevelId inner)
    {
        int v = l.Value;
        if ((uint)v < (uint)_lowCount)
        {
            ref readonly LNode n = ref System.Runtime.CompilerServices.Unsafe.Add(
                ref Table.First(in _low), (nint)(uint)v);
            return n.Kind == LevelKind.Succ && n.A == inner.Value;
        }
        ref readonly LNode nf = ref CheckedNodeRef(l);
        return nf.Kind == LevelKind.Succ && nf.A == inner.Value;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal bool HasMVar(LevelId l) => (CheckedNodeRef(l).Flags & LevelTraits.HasMVar) != 0;

    internal int Count => _forkBase + _nodeCount;

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public LevelKind Kind(LevelId l) => CheckedNodeRef(l).Kind;

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public LevelId ChildA(LevelId l)
    {
        ref readonly LNode n = ref CheckedNodeRef(l);
        if (n.Kind is not (LevelKind.Succ or LevelKind.Max or LevelKind.IMax))
            ThrowNoChildA(n.Kind);
        return new LevelId(n.A);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal LevelId ChildB(LevelId l)
    {
        ref readonly LNode n = ref CheckedNodeRef(l);
        if (n.Kind is not (LevelKind.Max or LevelKind.IMax))
            ThrowNoChildB(n.Kind);
        return new LevelId(n.B);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal NameId ParamName(LevelId l)
    {
        ref readonly LNode n = ref CheckedNodeRef(l);
        if (n.Kind != LevelKind.Param)
            ThrowNotParam(n.Kind);
        return new NameId(n.A);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal int MVarId(LevelId l)
    {
        ref readonly LNode n = ref CheckedNodeRef(l);
        if (n.Kind != LevelKind.MVar)
            ThrowNotMVar(n.Kind);
        return n.A;
    }

    [System.Diagnostics.CodeAnalysis.DoesNotReturn]
    [MethodImpl(MethodImplOptions.NoInlining)]
    private static void ThrowNoChildA(LevelKind k) => throw new InvalidOperationException($"Level of kind {k} has no child A.");
    [System.Diagnostics.CodeAnalysis.DoesNotReturn]
    [MethodImpl(MethodImplOptions.NoInlining)]
    private static void ThrowNoChildB(LevelKind k) => throw new InvalidOperationException($"Level of kind {k} has no child B.");
    [System.Diagnostics.CodeAnalysis.DoesNotReturn]
    [MethodImpl(MethodImplOptions.NoInlining)]
    private static void ThrowNotParam(LevelKind k) => throw new InvalidOperationException($"Level of kind {k} is not a parameter.");
    [System.Diagnostics.CodeAnalysis.DoesNotReturn]
    [MethodImpl(MethodImplOptions.NoInlining)]
    private static void ThrowNotMVar(LevelKind k) => throw new InvalidOperationException($"Level of kind {k} is not a metavariable.");

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public bool IsZero(LevelId l) => CheckedNodeRef(l).Kind == LevelKind.Zero;

    internal bool IsAlwaysPositive(LevelId l) => CheckedNodeRef(l).Positive;

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal bool IsAtomicNonZero(LevelId l) => CheckedNodeRef(l).Kind is LevelKind.Param or LevelKind.MVar;

    internal LevelId Succ(LevelId a)
    {
        int[] known = _successorOwn;
        int v = a.Value;
        if ((uint)v < (uint)known.Length && known[v] is var next && next != 0) return new LevelId(next);
        return SuccSlow(a);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private LevelId SuccSlow(LevelId a)
    {
        LevelId next = Mk(LevelKind.Succ, Check(a), 0);
        if (_base is null)
        {
            if (!_frozen) _successorOwn[a.Value] = next.Value;
        }
        else if (a.Value < _forkBase && !_spent)
        {
            if (_successorOwn.Length < _forkBase) Array.Resize(ref _successorOwn, _forkBase);
            _successorOwn[a.Value] = next.Value;
        }
        return next;
    }

    private LevelId Mk(LevelKind kind, int a, int b)
    {
        uint hash = HashKey(kind, a, b);
        if (TryFindOwn(kind, a, b, hash, out int ownIdx, out int freeBucket))
            return OwnId(ownIdx);

        LevelArena? parent = _base;
        if (parent is not null && parent.TryFindOwn(kind, a, b, hash, out int parentIdx, out _))
            return new LevelId(parentIdx);

        return MkSlow(kind, a, b, freeBucket);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private LevelId MkSlow(LevelKind kind, int a, int b, int freeBucket)
    {
        RequireWritable();
        if (_spent)
            throw new InvalidOperationException("A spent forked level arena cannot be written to.");

        if (_base is not null)
        {
            if (_useForkBit)
            {
                if (_nodeCount >= _maxLevels)
                    throw new BudgetExceededException(
                        $"The forked level arena reached its capacity of {_maxLevels:N0} fork-local levels.");
            }
            else if (_nodeCount >= _maxLevels || (long)_forkBase + _nodeCount >= int.MaxValue)
            {
                throw new BudgetExceededException(
                    $"The forked level arena reached its capacity of {_maxLevels:N0} levels.");
            }
        }
        else if (_nodeCount >= _maxLevels)
        {
            throw new BudgetExceededException(
                $"The level arena reached its capacity of {_maxLevels:N0} levels.");
        }

        LevelTraits flags;
        LevelId split = Zero;
        bool positive = false;
        switch (kind)
        {
            case LevelKind.Param:
                flags = LevelTraits.HasParam;
                break;
            case LevelKind.MVar:
                flags = LevelTraits.HasMVar;
                break;
            case LevelKind.Succ:
                ref readonly LNode child = ref NodeRef(a);
                flags = child.Flags;
                split = child.Split;
                positive = true;
                break;
            case LevelKind.Max:
            case LevelKind.IMax:
                ref readonly LNode left = ref NodeRef(a);
                ref readonly LNode right = ref NodeRef(b);
                flags = left.Flags | right.Flags;
                // imax a b is zero whenever b is zero, regardless of a.
                positive = right.Positive || (kind == LevelKind.Max && left.Positive);
                split = kind == LevelKind.IMax ? new LevelId(b)
                    : left.Split != Zero ? left.Split : right.Split;
                break;
            default:
                throw new InvalidOperationException($"Unhandled level kind {kind}.");
        }

        int fresh = _nodeCount;
        if (fresh == _nodes.Length) GrowNodes();
        _nodes[fresh] = new LNode(kind, flags, a, b, split, positive);
        _nodeCount = fresh + 1;
        if (_base is null) _lowCount = fresh + 1;

        _internSlots[freeBucket] = fresh + 1;
        if ((long)_nodeCount * 2 >= _internSlots.Length && _internSlots.Length < Array.MaxLength)
            GrowIntern();

        return OwnId(fresh);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private int Check(LevelId l)
    {
        int v = l.Value;
        return (uint)v < (uint)_lowCount ? v : CheckFork(l);
    }

    /// <summary>Throws if this is no level of this arena.</summary>
    /// <remarks>
    /// The number alone does not say it: a level that a fork made itself can have a mark in its number, which is then
    /// larger than <see cref="Count"/>.
    /// </remarks>
    internal void Require(LevelId l) => Check(l);

    [MethodImpl(MethodImplOptions.NoInlining)]
    private int CheckFork(LevelId l)
    {
        int v = l.Value;
        if (_base is null) ThrowOutOfRange(l);
        if (_useForkBit)
        {
            if ((v & ForkBit) != 0)
            {
                if ((uint)(v & ~ForkBit) >= (uint)_nodeCount) ThrowOutOfRange(l);
                return v;
            }
            if ((uint)v >= (uint)_forkBase) ThrowOutOfRange(l);
            return v;
        }
        if ((uint)v >= (uint)(_forkBase + _nodeCount)) ThrowOutOfRange(l);
        return v;
    }

    private LevelId NormalizeCached(LevelId l)
    {
        // Only a level of this arena was ever entered, and none is removed. The table is empty
        // on an arena that is no fork.
        int[] known = _normalParent;
        if ((uint)l.Value < (uint)known.Length && known[l.Value] is var found && found != 0)
            return new LevelId(unchecked(found - 1));

        int v = Check(l);
        LevelArena? parent = _base;
        if (parent is null)
        {
            int cached = _normalOwn[v];
            if (cached != 0) return new LevelId(unchecked(cached - 1));
            LevelId result = NormalizeCore(l);
            RequireWritable();
            _normalOwn[v] = unchecked(result.Value + 1);
            return result;
        }
        return NormalizeCachedFork(l, v, parent);
    }

    private LevelId NormalizeCachedFork(LevelId l, int v, LevelArena parent)
    {
        bool isOwn = _useForkBit ? (v & ForkBit) != 0 : v >= _forkBase;
        if (isOwn)
        {
            int idx = _useForkBit ? (v & ~ForkBit) : (v - _forkBase);
            int cached = _normalOwn[idx];
            if (cached != 0) return new LevelId(unchecked(cached - 1));
            LevelId result = NormalizeCore(l);
            RequireWritable();
            _normalOwn[idx] = unchecked(result.Value + 1);
            return result;
        }
        else
        {
            // What the parent knows is copied, so that the next question ends before the call.
            int parentCached = parent._normalOwn[v];
            LevelId result = parentCached != 0 ? new LevelId(unchecked(parentCached - 1)) : NormalizeCore(l);
            if (parentCached != 0 && _frozen) return result;
            RequireWritable();
            if (_normalParent.Length < _forkBase) Array.Resize(ref _normalParent, _forkBase);
            _normalParent[v] = unchecked(result.Value + 1);
            return result;
        }
    }

    // One operand of a maximum: a level that is no successor, how many successors stand above
    // it, and the level that the two make together, or -1 while nobody has asked for it.
    private readonly struct Operand(int @base, int off, int term)
    {
        internal readonly int Base = @base, Off = off, Term = term;
    }

    // A maximum of more operands than this is put together the general way.
    private const int MostMerged = 48;

    // Room for the operands of both sides and of the result. Nothing is read from it that the
    // same call has not written.
    private Operand[] _operands = [];

    /// <summary>
    /// The normal form of a maximum of two normal forms. Both have their operands in the
    /// canonical order already, so one pass over the two merges them, and a side that has every
    /// operand of the result is the result. Whatever does not look like that is left to
    /// <see cref="MaxOfAny"/>, which finds the same level.
    /// </summary>
    private LevelId MaxNormalized(LevelId a, LevelId b)
    {
        MergedPair[] known = _merged;
        if (known.Length == 0)
        {
            _merged = known = new MergedPair[MergedPairs];
            _operands = new Operand[4 * MostMerged];
        }
        ref MergedPair last = ref known[(int)(HashKey(LevelKind.Max, a.Value, b.Value) % MergedPairs)];
        if (last.Left == a.Value && last.Right == b.Value) return new LevelId(last.Result);
        LevelId result = Merge(a, b);
        last = new MergedPair(a.Value, b.Value, result.Value);
        return result;
    }

    // The last maxima that were put together, each with its result. Levels are never taken back
    // or changed, so an entry stays right. An empty one says that the maximum of 0 and 0 is 0.
    private readonly record struct MergedPair(int Left, int Right, int Result);

    private const int MergedPairs = 512;

    private MergedPair[] _merged = [];

    private LevelId Merge(LevelId a, LevelId b)
    {
        Span<Operand> left = _operands.AsSpan(0, MostMerged), right = default;
        int i = Gather(a.Value, left, out bool leftAsWritten, out bool imax);
        if (i < 0) return MaxOfAny(a, b);
        left = left[i..];
        bool rightAsWritten = false;
        if (a.Value != b.Value)
        {
            right = _operands.AsSpan(MostMerged, MostMerged);
            i = Gather(b.Value, right, out rightAsWritten, out bool other);
            if (i < 0) return MaxOfAny(a, b);
            right = right[i..];
            imax |= other;
        }

        Span<Operand> all = _operands.AsSpan(2 * MostMerged);
        int count = 0, ofLeft = 0, ofRight = 0;
        i = 0;
        int j = 0;
        while (i < left.Length && j < right.Length)
        {
            ref readonly Operand x = ref left[i];
            ref readonly Operand y = ref right[j];
            bool takeLeft = x.Base < y.Base || (x.Base == y.Base && x.Off >= y.Off);
            bool takeRight = y.Base < x.Base || (x.Base == y.Base && y.Off >= x.Off);
            all[count++] = takeLeft ? x : y;
            if (x.Base <= y.Base) i++;
            if (y.Base <= x.Base) j++;
            if (takeLeft) ofLeft++;
            if (takeRight) ofRight++;
        }
        for (; i < left.Length; i++, ofLeft++) all[count++] = left[i];
        for (; j < right.Length; j++, ofRight++) all[count++] = right[j];
        all = all[..count];

        if (imax && AnyBoundedIMax(all)) return MaxOfAny(a, b);

        // Zero has the smallest id. So a numeral stands first, and it goes if another operand
        // is at least as large for certain.
        if (all[0].Base == 0 && Dominated(all))
        {
            if (left[0].Base == 0 && left[0].Off == all[0].Off) ofLeft--;
            if (right.Length != 0 && right[0].Base == 0 && right[0].Off == all[0].Off) ofRight--;
            all = all[1..];
        }
        if (leftAsWritten && ofLeft == all.Length && left.Length == all.Length) return a;
        if (rightAsWritten && ofRight == all.Length && right.Length == all.Length) return b;

        int result = Term(in all[0]);
        for (i = 1; i < all.Length; i++) result = Mk(LevelKind.Max, result, Term(in all[i])).Value;
        return new LevelId(result);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private int Term(in Operand operand)
        => operand.Term >= 0 ? operand.Term : AddOffset(new LevelId(operand.Base), operand.Off).Value;

    private static bool Dominated(ReadOnlySpan<Operand> operands)
    {
        int numeral = operands[0].Off;
        for (int i = 1; i < operands.Length; i++)
            if (operands[i].Off >= numeral) return true;
        return false;
    }

    // Reads the operands of a maximum that nests to the left only, from the last one on, and
    // fills the room from its end. Returns where the first one lies, or -1 if they are not in
    // strictly ascending order, a right side is a maximum itself, or the room is too small.
    // As written means that no successor stands above a maximum: then these operands, each
    // with its term, make this very level again.
    private int Gather(int level, Span<Operand> room, out bool asWritten, out bool imax)
    {
        asWritten = true;
        imax = false;
        int at = room.Length, above = 0, next = int.MaxValue;
        while (true)
        {
            // Every operand is a step.
            _step?.Invoke();
            int @base = level, off = above;
            ref readonly LNode node = ref NodeRef(@base);
            while (node.Kind == LevelKind.Succ)
            {
                off++;
                @base = node.A;
                node = ref NodeRef(@base);
            }
            bool last = node.Kind != LevelKind.Max;
            if (!last)
            {
                if (off != above)
                {
                    above = off;
                    asWritten = false;
                }
                level = node.A;
                int operand = node.B;
                _step?.Invoke();
                @base = operand;
                node = ref NodeRef(@base);
                while (node.Kind == LevelKind.Succ)
                {
                    off++;
                    @base = node.A;
                    node = ref NodeRef(@base);
                }
                if (node.Kind == LevelKind.Max) return -1;
                if (@base >= next || (uint)--at >= (uint)room.Length) return -1;
                room[at] = new Operand(@base, off, above == 0 ? operand : -1);
            }
            else
            {
                if (@base >= next || (uint)--at >= (uint)room.Length) return -1;
                room[at] = new Operand(@base, off, above == 0 ? level : -1);
            }
            if (node.Kind == LevelKind.IMax) imax = true;
            if (last) return at;
            next = @base;
        }
    }

    // Whether MaxOfAny would replace an imax. If it would replace none of these, it replaces none.
    private bool AnyBoundedIMax(ReadOnlySpan<Operand> operands)
    {
        for (int i = 0; i < operands.Length; i++)
        {
            ref readonly LNode operand = ref NodeRef(operands[i].Base);
            if (operand.Kind == LevelKind.IMax && BoundedByOperands(operand.A, operands[i].Off, operands, i)) return true;
        }
        return false;
    }

    private bool BoundedByOperands(int level, int extra, ReadOnlySpan<Operand> operands, int skip)
    {
        Step();
        int cur = level;
        int off = extra;
        while (true)
        {
            ref readonly LNode n = ref NodeRef(cur);
            if (n.Kind != LevelKind.Succ) break;
            off++;
            cur = n.A;
        }
        ref readonly LNode end = ref NodeRef(cur);
        if (end.Kind == LevelKind.Max)
        {
            int left = end.A, right = end.B;
            return BoundedByOperands(left, off, operands, skip) && BoundedByOperands(right, off, operands, skip);
        }
        bool numeral = end.Kind == LevelKind.Zero;
        for (int j = 0; j < operands.Length; j++)
            if (j != skip && operands[j].Off >= off && (numeral || operands[j].Base == cur)) return true;
        return false;
    }

    /// <summary>
    /// The same for operands in any order: flatten, decompose each operand into base + offset, keep the
    /// largest offset per base, drop numerals dominated by another operand's offset, and
    /// rebuild in a canonical order.
    /// </summary>
    private LevelId MaxOfAny(LevelId a, LevelId b)
    {
        Unsafe.SkipInit(out Inline16<int> basesFrame);
        Span<int> bases = basesFrame;
        Unsafe.SkipInit(out Inline16<int> offsFrame);
        Span<int> offs = offsFrame;
        int count = 0;
        List<(int Base, int Off)>? overflow = null;

        FlattenInline(a, 0, bases, offs, ref count, ref overflow);
        FlattenInline(b, 0, bases, offs, ref count, ref overflow);

        if (overflow is not null)
            return MaxNormalizedSlow(bases, offs, count, overflow);

        // Deduplicate: keep largest offset per distinct base.
        int unique = 0;
        for (int i = 0; i < count; i++)
        {
            int bv = bases[i];
            int ov = offs[i];
            bool found = false;
            for (int j = 0; j < unique; j++)
            {
                if (bases[j] == bv)
                {
                    if (ov > offs[j]) offs[j] = ov;
                    found = true;
                    break;
                }
            }
            if (!found)
            {
                bases[unique] = bv;
                offs[unique] = ov;
                unique++;
            }
        }

        // max(S, imax a p + k) = max(S, p + k) when S already bounds a + k.
        // With p zero the operand is k, and p + k is k. Otherwise it is
        // max(a + k, p + k), whose first part S absorbs. Each rewrite removes
        // one imax operand, so the scan ends.
        for (int i = 0; i < unique; i++)
        {
            ref readonly LNode operand = ref NodeRef(bases[i]);
            if (operand.Kind != LevelKind.IMax) continue;
            int first = operand.A, second = operand.B, shift = offs[i];
            if (!BoundedByOperands(first, shift, bases[..unique], offs[..unique], i)) continue;
            unique--;
            bases[i] = bases[unique];
            offs[i] = offs[unique];
            int at = 0;
            while (at < unique && bases[at] != second) at++;
            if (at == unique)
            {
                bases[unique] = second;
                offs[unique] = shift;
                unique++;
            }
            else if (shift > offs[at]) offs[at] = shift;
            i = -1;
        }

        // Drop the numeral (base 0) if dominated by any non-zero base with offset >= numeral.
        int zeroIdx = -1;
        for (int i = 0; i < unique; i++)
        {
            if (bases[i] == 0) { zeroIdx = i; break; }
        }
        if (zeroIdx >= 0)
        {
            int numeral = offs[zeroIdx];
            for (int i = 0; i < unique; i++)
            {
                if (i != zeroIdx && offs[i] >= numeral)
                {
                    unique--;
                    bases[zeroIdx] = bases[unique];
                    offs[zeroIdx] = offs[unique];
                    break;
                }
            }
        }

        if (unique == 0) return Zero;

        // Insertion sort by base id ascending (identical canonical order to List<int>.Sort).
        for (int i = 1; i < unique; i++)
        {
            int kb = bases[i];
            int ko = offs[i];
            int j = i - 1;
            while (j >= 0 && bases[j] > kb)
            {
                bases[j + 1] = bases[j];
                offs[j + 1] = offs[j];
                j--;
            }
            bases[j + 1] = kb;
            offs[j + 1] = ko;
        }

        LevelId result = AddOffset(new LevelId(bases[0]), offs[0]);
        for (int i = 1; i < unique; i++)
        {
            LevelId term = AddOffset(new LevelId(bases[i]), offs[i]);
            result = Mk(LevelKind.Max, result.Value, term.Value);
        }
        return result;
    }

    // True when every operand of the normalized level, raised by extra, is at
    // most some operand of the maximum other than the one at skip. A numeral
    // is at most any operand with that offset, as every level is at least zero.
    private bool BoundedByOperands(int level, int extra, ReadOnlySpan<int> bases, ReadOnlySpan<int> offs, int skip)
    {
        Step();
        int cur = level;
        int off = extra;
        while (true)
        {
            ref readonly LNode n = ref NodeRef(cur);
            if (n.Kind != LevelKind.Succ) break;
            off++;
            cur = n.A;
        }
        ref readonly LNode end = ref NodeRef(cur);
        if (end.Kind == LevelKind.Max)
        {
            int left = end.A, right = end.B;
            return BoundedByOperands(left, off, bases, offs, skip)
                && BoundedByOperands(right, off, bases, offs, skip);
        }
        bool numeral = end.Kind == LevelKind.Zero;
        for (int j = 0; j < bases.Length; j++)
        {
            if (j != skip && offs[j] >= off && (numeral || bases[j] == cur)) return true;
        }
        return false;
    }

    private void FlattenInline(
        LevelId l, int extra, Span<int> bases, Span<int> offs,
        ref int count, ref List<(int Base, int Off)>? overflow)
    {
        // Every operand is a step. Only a maximum goes deeper, so only it looks at the stack.
        _step?.Invoke();
        int cur = l.Value;
        int off = extra;
        while (true)
        {
            ref readonly LNode n = ref NodeRef(cur);
            if (n.Kind != LevelKind.Succ) break;
            off++;
            cur = n.A;
        }
        ref readonly LNode end = ref NodeRef(cur);
        if (end.Kind == LevelKind.Max)
        {
            RequireStack();
            int left = end.A, right = end.B;
            FlattenInline(new LevelId(left), off, bases, offs, ref count, ref overflow);
            FlattenInline(new LevelId(right), off, bases, offs, ref count, ref overflow);
        }
        else if (overflow is null && count < bases.Length)
        {
            bases[count] = cur;
            offs[count] = off;
            count++;
        }
        else
        {
            overflow ??= new List<(int, int)>();
            overflow.Add((cur, off));
        }
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private LevelId MaxNormalizedSlow(ReadOnlySpan<int> bases, ReadOnlySpan<int> offs, int count, List<(int Base, int Off)> overflow)
    {
        var best = new Dictionary<int, int>(count + overflow.Count);
        for (int i = 0; i < count; i++)
        {
            int bv = bases[i], ov = offs[i];
            if (!best.TryGetValue(bv, out int cur) || ov > cur) best[bv] = ov;
        }
        foreach ((int bv, int ov) in overflow)
        {
            if (!best.TryGetValue(bv, out int cur) || ov > cur) best[bv] = ov;
        }
        AbsorbBoundedIMax(best);
        if (best.TryGetValue(0, out int numeral))
        {
            foreach (KeyValuePair<int, int> kv in best)
            {
                if (kv.Key != 0 && kv.Value >= numeral)
                {
                    best.Remove(0);
                    break;
                }
            }
        }
        if (best.Count == 0) return Zero;
        var keys = new List<int>(best.Keys);
        keys.Sort();
        LevelId result = AddOffset(new LevelId(keys[0]), best[keys[0]]);
        for (int i = 1; i < keys.Count; i++)
        {
            LevelId term = AddOffset(new LevelId(keys[i]), best[keys[i]]);
            result = Mk(LevelKind.Max, result.Value, term.Value);
        }
        return result;
    }
}
