// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Runtime.CompilerServices;
using Diesis.Rules;

namespace Diesis.Largo;

/// <summary>Finds terms again by their parts.</summary>
internal sealed class TermTable(Rules.Rules rules)
{
    private const int Smallest = 1 << 10;

    // Each slot has the mark of a term above its number. A size that was needed once is kept, for the next time.
    private readonly ulong[]?[] _sizes = new ulong[]?[32];
    private int _size;
    private ulong[] _slots = new ulong[Smallest];
    private int _count;

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static uint Mark(int kind, int first, int second, int third)
    {
        ulong hash = ((ulong)(uint)first * 0x9E3779B97F4A7C15UL) ^ ((ulong)(uint)second * 0xC2B2AE3D27D4EB4FUL) ^ (((ulong)(uint)third * 0x165667B19E3779F9UL) + ((ulong)kind * 0x27D4EB2F165667C5UL));
        hash ^= hash >> 32;
        hash *= 0xD6E8FEB86659FD93UL;
        return (uint)(hash >> 32);
    }

    /// <summary>The term with this mark and these parts, or zero.</summary>
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public int Find(uint mark, int kind, int first, int second, int third)
    {
        ulong[] slots = _slots;
        for (uint at = mark; ; at++)
        {
            ulong slot = slots[(int)(at & (uint)(slots.Length - 1))];
            if (slot == 0) return 0;
            if ((uint)(slot >> 32) != mark) continue;
            Node node = rules.Term((int)slot);
            if (node.First == first && node.Second == second && node.Third == third && node.Kind == kind) return (int)slot;
        }
    }

    public void Add(uint mark, int term)
    {
        if (++_count > _slots.Length - (_slots.Length >> 2)) Grow();
        Put(_slots, ((ulong)mark << 32) | (uint)term);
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
        ulong[] old = _slots;
        _sizes[_size++] = old;
        _slots = _sizes[_size] ?? new ulong[old.Length * 2];
        foreach (ulong slot in old)
        {
            if (slot != 0) Put(_slots, slot);
        }
        Array.Clear(old);
    }

    /// <summary>Forgets all terms, and is small again.</summary>
    public void Clear()
    {
        if (_count == 0) return;
        _count = 0;
        Array.Clear(_slots);
        if (_size == 0) return;
        _sizes[_size] = _slots;
        _size = 0;
        _slots = _sizes[0]!;
    }

    /// <summary>All terms go into the other table, and none stays here.</summary>
    public void MoveTo(TermTable other)
    {
        if (_count == 0) return;
        foreach (ulong slot in _slots)
        {
            if (slot != 0) other.Add((uint)(slot >> 32), (int)slot);
        }
        Clear();
    }
}
