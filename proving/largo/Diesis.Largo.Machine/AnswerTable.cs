// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Runtime.CompilerServices;

namespace Diesis.Largo;

/// <summary>What functions of the program have given.</summary>
internal sealed class AnswerTable
{
    /// <summary>No value has this number.</summary>
    public const int None = int.MinValue;
    private const int SizeLimit = 1 << 30;

    /// <summary>One after the other: the function, how many values it was given, these values, and what it gave.</summary>
    private int[] _cells = new int[1 << 20];
    private int _end = 1;
    private ulong[] _slots = new ulong[1 << 20];
    private int _count;

    public int Count() => _count;

    /// <summary>What the function gives for these values, or <see cref="None"/> if that is not known.</summary>
    public int Known(int function, int[] from, int start, int count)
    {
        int last = _slots.Length - 1;
        uint hash = Hash(function, from, start, count);
        int slot = (int)hash & last;
        for (int tries = 0; tries <= last; tries++)
        {
            ulong hint = _slots[slot];
            if (hint == 0) return None;
            int place = (int)(hint & 0xFFFFFFFF);
            if ((uint)(hint >> 32) == hash && _cells[place] == function && _cells[place + 1] == count && Same(place + 2, from, start, count)) return _cells[place + 2 + count];
            slot = (slot + 1) & last;
        }
        return None;
    }

    private bool Same(int place, int[] from, int start, int count)
    {
        for (int i = 0; i < count; i++)
        {
            if (_cells[place + i] != from[start + i]) return false;
        }
        return true;
    }

    public void Learn(int function, int[] from, int start, int count, int value)
    {
        int made = _end;
        if (made > SizeLimit) throw new InvalidOperationException("There are too many answers.");
        if (made + count + 3 > _cells.Length)
        {
            int[] cells = new int[_cells.Length * 2];
            Array.Copy(_cells, cells, _cells.Length);
            _cells = cells;
        }
        _cells[made] = function;
        _cells[made + 1] = count;
        for (int i = 0; i < count; i++) _cells[made + 2 + i] = from[start + i];
        _cells[made + 2 + count] = value;
        _end = made + count + 3;
        _count++;
        Remember(Hash(function, from, start, count), made);
        if (_count * 2 > _slots.Length) MakeRoom();
    }

    private void Remember(uint hash, int made)
    {
        int last = _slots.Length - 1;
        int slot = (int)hash & last;
        for (int tries = 0; tries <= last && _slots[slot] != 0; tries++) slot = (slot + 1) & last;
        _slots[slot] = (ulong)hash << 32 | (uint)made;
    }

    private void MakeRoom()
    {
        ulong[] slots = new ulong[_slots.Length * 2];
        int last = slots.Length - 1;
        for (int i = 0; i < _slots.Length; i++)
        {
            ulong hint = _slots[i];
            if (hint == 0) continue;
            int slot = (int)(uint)(hint >> 32) & last;
            for (int tries = 0; tries <= last && slots[slot] != 0; tries++) slot = (slot + 1) & last;
            slots[slot] = hint;
        }
        _slots = slots;
    }

    // Some functions of three values are only remembered for a while: a new answer takes the place of another one.

    private const int RecentLimit = 1 << 22;
    private readonly int[] _recent = new int[RecentLimit * 5];

    /// <summary>What this function gives for these three values, or <see cref="None"/>.</summary>
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public int Recent(int function, int one, int two, int three)
    {
        int place = PlaceOf(function, one, two, three);
        if (_recent[place] == function + 1 && _recent[place + 1] == one && _recent[place + 2] == two && _recent[place + 3] == three) return _recent[place + 4];
        return None;
    }

    public void LearnRecent(int function, int one, int two, int three, int value)
    {
        int place = PlaceOf(function, one, two, three);
        _recent[place] = function + 1;
        _recent[place + 1] = one;
        _recent[place + 2] = two;
        _recent[place + 3] = three;
        _recent[place + 4] = value;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static int PlaceOf(int function, int one, int two, int three)
    {
        uint hash = Mix(Mix(Mix((uint)function, one), two), three);
        return (int)((hash ^ hash >> 15) & RecentLimit - 1) * 5;
    }

    private static uint Mix(uint hash, int cell)
    {
        uint mixed = hash ^ (uint)cell * 0x9E3779B1u;
        return (mixed << 13 | mixed >> 19) * 0x85EBCA77u;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static uint Hash(int function, int[] from, int start, int count)
    {
        uint hash = (uint)function;
        for (int i = 0; i < count; i++)
        {
            uint mixed = hash ^ (uint)from[start + i] * 0x9E3779B1u;
            hash = (mixed << 13 | mixed >> 19) * 0x85EBCA77u;
        }
        return hash ^ hash >> 15;
    }
}
