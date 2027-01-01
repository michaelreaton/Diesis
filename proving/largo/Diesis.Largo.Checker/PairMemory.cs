// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System.Runtime.CompilerServices;

namespace Diesis.Largo;

/// <summary>Numbers that are remembered for pairs of numbers. It forgets all at once, however many there are, and is small again.</summary>
internal sealed class PairMemory
{
    /// <summary>An entry counts if it has the number of now. So nothing needs to be cleared.</summary>
    private struct Entry
    {
        public long Key;
        public int Since;
        public int One;
        public int Other;
    }

    // A size that was needed once is kept, for the next time.
    private readonly Entry[]?[] _sizes = new Entry[]?[32];
    private int _size;
    private Entry[] _entries = new Entry[1 << 9];
    private int _count;
    private int _now = 1;

    public void Clear()
    {
        _now++;
        _count = 0;
        if (_size == 0) return;
        _sizes[_size] = _entries;
        _size = 0;
        _entries = _sizes[0]!;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static uint Mark(long key) => (uint)((ulong)(key * unchecked((long)0x9E3779B97F4A7C15UL)) >> 32);

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static long Key(int left, int right) => ((long)left << 32) | (uint)right;

    /// <summary>What is remembered for this pair, or zero. The second number is only there if the first one is.</summary>
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public int Find(int left, int right, out int other)
    {
        long key = Key(left, right);
        Entry[] entries = _entries;
        for (uint at = Mark(key); ; at++)
        {
            ref Entry entry = ref entries[(int)(at & (uint)(entries.Length - 1))];
            if (entry.Since != _now) break;
            if (entry.Key != key) continue;
            other = entry.Other;
            return entry.One;
        }
        other = 0;
        return 0;
    }

    /// <summary>Remembers these numbers, in the place of others for the same pair.</summary>
    public void Set(int left, int right, int one, int other = 0)
    {
        if (++_count * 2 > _entries.Length) Grow();
        Put(new Entry { Key = Key(left, right), Since = _now, One = one, Other = other });
    }

    private void Grow()
    {
        Entry[] old = _entries;
        _sizes[_size++] = old;
        _entries = _sizes[_size] ?? new Entry[old.Length * 2];
        foreach (Entry entry in old)
        {
            if (entry.Since == _now) Put(entry);
        }
    }

    private void Put(in Entry entry)
    {
        int last = _entries.Length - 1;
        int at = (int)(Mark(entry.Key) & (uint)last);
        while (_entries[at].Since == _now && _entries[at].Key != entry.Key) at = (at + 1) & last;
        _entries[at] = entry;
    }
}
