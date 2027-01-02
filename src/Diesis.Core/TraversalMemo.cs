// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Runtime.CompilerServices;
using System.Runtime.InteropServices;

namespace Diesis;

/// <summary>
/// The per-traversal memo of substitution: results keyed by (node, binder depth).
/// </summary>
/// <remarks>
/// <para>
/// Open addressing with linear probing, and a stamp per slot instead of an empty marker, so that
/// emptying the table is one increment however large it has grown. The memo is pooled and
/// emptied at the start of every traversal, and the pool slot keeps the capacity the largest
/// traversal gave it. A <c>Dictionary</c> was used before, and its <c>Clear</c> zeroes the whole
/// bucket array whenever it holds anything: on <c>perf/magma-list-deep-n21</c> at commit
/// c46906e that memset was 87% of the run, a few hundred thousand buckets cleared for each of
/// millions of traversals of about a dozen nodes.
/// </para>
/// <para>
/// Lean's <c>replace_rec_fn</c> keeps the same map, keyed by object and offset, for one call.
/// </para>
/// </remarks>
internal sealed class TraversalMemo
{
    private const int MinSlots = 16;

    private ulong[] _keys;
    private uint[] _values;
    private uint[] _stamps;
    private uint _stamp = 1;
    private int _count;
    private int _mask;

    /// <summary>The most entries held at once since <see cref="EmptyAndTrim"/> was last called.</summary>
    private int _peak;

    /// <summary>The entries emptied out since <see cref="EmptyAndTrim"/> was last called.</summary>
    private long _used;

    /// <summary>The entries recorded in periods that did not need a table of this size, since
    /// the last period that did.</summary>
    private long _usedOversized;

    /// <param name="expectedEntries">Entries the table holds before it first grows.</param>
    public TraversalMemo(int expectedEntries = 0)
    {
        int slots = MinSlots;
        while (slots < (long)expectedEntries * 2) slots <<= 1;
        _keys = new ulong[slots];
        _values = new uint[slots];
        _stamps = new uint[slots];
        _mask = slots - 1;
    }

    /// <summary>Slots allocated; the table grows before half of them are used.</summary>
    public int Slots => _keys.Length;

    /// <summary>Bytes held by the three slot arrays.</summary>
    public long Bytes => (long)_keys.Length * (sizeof(ulong) + sizeof(uint) + sizeof(uint));

    public int Count => _count;

    /// <summary>Forgets every entry, in constant time.</summary>
    public void Clear()
    {
        if (_count > _peak) _peak = _count;
        _used += _count;
        _count = 0;
        if (++_stamp == 0)
        {
            // After 2^32 - 1 clears a stamp would repeat; start the stamps again from scratch.
            Array.Clear(_stamps);
            _stamp = 1;
        }
    }

    /// <summary>
    /// Forgets every entry, and gives the table up for the smallest one when it has been used
    /// long enough without its size being needed.
    /// </summary>
    /// <remarks>
    /// <para>
    /// For the boundaries at which an owner lets go of what one unusually large traversal left
    /// behind: emptying is constant time whatever the size, but a small traversal probing a
    /// table of millions of slots touches memory no cache holds, and the table is memory held
    /// for nothing.
    /// </para>
    /// <para>
    /// A period, between two calls, in which the table at its fullest held a thirty-second of
    /// its slots (a sixteenth of what it holds before growing) needed a table of this size,
    /// and so does a table of no more than <paramref name="retainedSlots"/> slots whatever
    /// its use. The entries recorded in the other periods are counted, and the table is given
    /// up when they come to as many as it has slots: until then, keeping a table that is too
    /// large has cost less than making it again would. So a table that runs of declarations
    /// fill is kept through any number of single declarations between them, which hardly use
    /// it; a table one declaration unlike the rest has grown goes after about as much use
    /// again as it took to grow; and a boundary that follows another with no use between
    /// changes nothing. Replacing a grown table at every boundary, to be regrown doubling by
    /// doubling, was 1.4 GB of large arrays over Mathlib.
    /// </para>
    /// </remarks>
    public void EmptyAndTrim(int retainedSlots)
    {
        Clear();
        int peak = _peak;
        long used = _used;
        _peak = 0;
        _used = 0;

        if (_keys.Length <= retainedSlots || 32L * peak >= _keys.Length)
        {
            _usedOversized = 0;
            return;
        }

        _usedOversized += used;
        if (_usedOversized < _keys.Length) return;

        _keys = new ulong[MinSlots];
        _values = new uint[MinSlots];
        _stamps = new uint[MinSlots];
        _mask = MinSlots - 1;
        _stamp = 1;
        _usedOversized = 0;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public bool TryGetValue(ExprId node, int depth, out ExprId value)
    {
        ulong key = ((ulong)(uint)depth << 32) | node.Value;
        uint mask = (uint)_mask;
        uint stamp = _stamp;
        uint i = (uint)((key * 0x9E3779B97F4A7C15UL) >> 32) & mask;
        ref uint stampsBase = ref MemoryMarshal.GetArrayDataReference(_stamps);
        ref ulong keysBase = ref MemoryMarshal.GetArrayDataReference(_keys);
        while (Unsafe.Add(ref stampsBase, (nint)i) == stamp)
        {
            if (Unsafe.Add(ref keysBase, (nint)i) == key)
            {
                value = new ExprId(Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(_values), (nint)i));
                return true;
            }

            i = (i + 1u) & mask;
        }

        value = default;
        return false;
    }

    /// <summary>Records a result, replacing any earlier one for the same key.</summary>
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public void Set(ExprId node, int depth, ExprId value)
    {
        if ((_count + 1) * 2 > _keys.Length) Grow();

        ulong key = ((ulong)(uint)depth << 32) | node.Value;
        uint mask = (uint)_mask;
        uint stamp = _stamp;
        uint i = (uint)((key * 0x9E3779B97F4A7C15UL) >> 32) & mask;
        ref uint stampsBase = ref MemoryMarshal.GetArrayDataReference(_stamps);
        ref ulong keysBase = ref MemoryMarshal.GetArrayDataReference(_keys);
        while (Unsafe.Add(ref stampsBase, (nint)i) == stamp)
        {
            if (Unsafe.Add(ref keysBase, (nint)i) == key)
            {
                Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(_values), (nint)i) = value.Value;
                return;
            }

            i = (i + 1u) & mask;
        }

        Unsafe.Add(ref stampsBase, (nint)i) = stamp;
        Unsafe.Add(ref keysBase, (nint)i) = key;
        Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(_values), (nint)i) = value.Value;
        _count++;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private int Slot(ulong key)
    {
        // A 64-bit multiplicative hash; the high bits are the well-mixed ones.
        ulong h = key * 0x9E3779B97F4A7C15UL;
        return (int)(h >> 32) & _mask;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private void Grow()
    {
        ulong[] keys = _keys;
        uint[] values = _values;
        uint[] stamps = _stamps;
        uint live = _stamp;

        int slots = keys.Length * 2;
        _keys = new ulong[slots];
        _values = new uint[slots];
        _stamps = new uint[slots];
        _mask = slots - 1;
        _stamp = 1;

        for (int j = 0; j < keys.Length; j++)
        {
            if (stamps[j] != live) continue;
            int i = Slot(keys[j]);
            while (_stamps[i] == _stamp) i = (i + 1) & _mask;
            _stamps[i] = _stamp;
            _keys[i] = keys[j];
            _values[i] = values[j];
        }
    }
}
