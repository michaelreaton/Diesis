// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;

namespace Diesis.Largo;

/// <summary>Finds numbers again by a mark. What the marks mean is for the classes that are made of it.</summary>
internal abstract class NumberTable
{
    private const int Smallest = 1 << 10;

    /// <summary>From here on a table gets twice as large when it is full, and not four times: it takes much memory.</summary>
    private const int Large = 1 << 22;

    // Each slot has a mark above its number, and zero is a free one. A size that was needed once is kept, for the next time.
    private readonly ulong[]?[] _sizes = new ulong[]?[32];
    private int _size;
    private int _count;

    /// <summary>The first slot for a mark is at its last bits, and the others follow. At least one is free.</summary>
    protected ulong[] Slots { get; private set; } = new ulong[Smallest];

    protected void Add(ulong slot)
    {
        if (++_count > Slots.Length - (Slots.Length >> 2)) Grow();
        Put(Slots, slot);
    }

    private static void Put(ulong[] slots, ulong slot)
    {
        int last = slots.Length - 1;
        int at = (int)(slot >> 32) & last;
        while (slots[at] != 0) at = (at + 1) & last;
        slots[at] = slot;
    }

    private void Grow()
    {
        ulong[] old = Slots;
        _sizes[_size++] = old;
        Slots = _sizes[_size] ?? new ulong[old.Length * (old.Length < Large ? 4 : 2)];
        foreach (ulong slot in old)
        {
            if (slot != 0) Put(Slots, slot);
        }
        Array.Clear(old);
    }

    /// <summary>Forgets all numbers, and is small again.</summary>
    public void Clear()
    {
        if (_count == 0) return;
        _count = 0;
        Array.Clear(Slots);
        if (_size == 0) return;
        _sizes[_size] = Slots;
        _size = 0;
        Slots = _sizes[0]!;
    }

    /// <summary>All numbers go into the other table, and none stays here.</summary>
    public void MoveTo(NumberTable other)
    {
        if (_count == 0) return;
        Span<ulong> group = stackalloc ulong[16];
        int waiting = 0;
        foreach (ulong slot in Slots)
        {
            if (slot == 0) continue;
            group[waiting++] = slot;
            if (waiting < group.Length) continue;
            other.Add(group);
            waiting = 0;
        }
        other.Add(group[..waiting]);
        Clear();
    }

    private ulong _seen;

    /// <summary>The other table is large, and most slots are far from the processor. So a look at all of them comes first, and the processor gets them at the same time.</summary>
    private void Add(ReadOnlySpan<ulong> group)
    {
        ulong[] slots = Slots;
        ulong seen = 0;
        foreach (ulong slot in group) seen |= slots[(int)(slot >> 32) & (slots.Length - 1)];
        _seen = seen;
        foreach (ulong slot in group) Add(slot);
    }
}
