// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Numerics;
using System.Runtime.CompilerServices;

namespace Diesis.Largo;

/// <summary>Values as numbers. A number n below 2^30 is ~n. Every other value is the place of its cells: one that says what it is, one with what is known of it, and its branches.</summary>
/// <remarks>What does not fit is refused with an exception. Do not use a table any more in which a call has thrown.</remarks>
internal sealed class TreeTable
{
    public const int SmallLimit = 1 << 30;
    private const int SizeLimit = 1 << 30;
    private const int TagLimit = 1 << 22;
    private const int BranchLimit = 256;

    private int[] _cells = new int[1 << 20];
    private int _end = 1;

    /// <summary>Where a value is found again, with its hash above the place. What stands here is only a hint: whoever uses it looks at the cells.</summary>
    private ulong[] _slots = new ulong[1 << 20];
    private int _count;
    private readonly List<BigInteger> _large = [];

    public int Cell(int place) => _cells[place];
    public int End() => _end;
    public int Count() => _count;

    public int Tag(int value) => _cells[value] >> 8;
    public int Branches(int value) => _cells[value] & 255;
    public int Branch(int value, int branch) => _cells[value + 2 + branch];

    /// <summary>The tree with this tag whose branches stand in these places.</summary>
    public int Tree(int tag, int[] from, int start, int count)
    {
        if ((uint)tag >= TagLimit || (uint)count >= BranchLimit) throw new ArgumentOutOfRangeException(nameof(tag));
        if (count == 1) return Tree1(tag, from[start]);
        if (count == 2) return Tree2(tag, from[start], from[start + 1]);
        int head = tag << 8 | count;
        uint hash = Hash(head, from, start, count);
        int found = Find(head, hash, from, start, count);
        if (found != 0) return found;
        int made = Reserve(count);
        _cells[made] = head;
        _cells[made + 1] = count == 3 ? (int)Of3(tag, from[start], from[start + 1], from[start + 2]) : 0;
        for (int i = 0; i < count; i++) _cells[made + 2 + i] = from[start + i];
        Remember(hash, made);
        return made;
    }

    private static uint Hash(int head, int[] from, int start, int count)
    {
        uint hash = (uint)head;
        for (int i = 0; i < count; i++) hash = Mix(hash, from[start + i]);
        return End(hash);
    }

    /// <summary>The place of a value that is there already, or zero.</summary>
    private int Find(int head, uint hash, int[] from, int start, int count)
    {
        int last = _slots.Length - 1;
        int slot = (int)hash & last;
        for (int tries = 0; tries <= last; tries++)
        {
            ulong hint = _slots[slot];
            if (hint == 0) return 0;
            int place = (int)(hint & 0xFFFFFFFF);
            if ((uint)(hint >> 32) == hash && _cells[place] == head && Same(place + 2, from, start, count)) return place;
            slot = (slot + 1) & last;
        }
        return 0;
    }

    private bool Same(int place, int[] from, int start, int count)
    {
        for (int i = 0; i < count; i++)
        {
            if (_cells[place + i] != from[start + i]) return false;
        }
        return true;
    }

    /// <summary>The same for one branch.</summary>
    public int Tree1(int tag, int first)
    {
        if ((uint)tag >= TagLimit) throw new ArgumentOutOfRangeException(nameof(tag));
        int head = tag << 8 | 1;
        uint hash = End(Mix((uint)head, first));
        int found = Find1(head, hash, first);
        if (found != 0) return found;
        int made = Reserve(1);
        _cells[made] = head;
        _cells[made + 1] = (int)Of1(tag, first);
        _cells[made + 2] = first;
        Remember(hash, made);
        return made;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private int Find1(int head, uint hash, int first)
    {
        int last = _slots.Length - 1;
        int slot = (int)hash & last;
        for (int tries = 0; tries <= last; tries++)
        {
            ulong hint = _slots[slot];
            if (hint == 0) return 0;
            int place = (int)(hint & 0xFFFFFFFF);
            if ((uint)(hint >> 32) == hash && _cells[place] == head && _cells[place + 2] == first) return place;
            slot = (slot + 1) & last;
        }
        return 0;
    }

    /// <summary>The same for two branches.</summary>
    public int Tree2(int tag, int first, int second)
    {
        if ((uint)tag >= TagLimit) throw new ArgumentOutOfRangeException(nameof(tag));
        int head = tag << 8 | 2;
        uint hash = End(Mix(Mix((uint)head, first), second));
        int found = Find2(head, hash, first, second);
        if (found != 0) return found;
        int made = Reserve(2);
        _cells[made] = head;
        _cells[made + 1] = (int)Of2(tag, first, second);
        _cells[made + 2] = first;
        _cells[made + 3] = second;
        Remember(hash, made);
        return made;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private int Find2(int head, uint hash, int first, int second)
    {
        int last = _slots.Length - 1;
        int slot = (int)hash & last;
        for (int tries = 0; tries <= last; tries++)
        {
            ulong hint = _slots[slot];
            if (hint == 0) return 0;
            int place = (int)(hint & 0xFFFFFFFF);
            if ((uint)(hint >> 32) == hash && _cells[place] == head && _cells[place + 2] == first && _cells[place + 3] == second) return place;
            slot = (slot + 1) & last;
        }
        return 0;
    }

    /// <summary>A place for a value with so many branches.</summary>
    private int Reserve(int count)
    {
        int made = _end;
        if (made > SizeLimit) throw new InvalidOperationException("There are too many values.");
        if (made + count + 2 > _cells.Length)
        {
            int[] cells = new int[_cells.Length * 2];
            Array.Copy(_cells, cells, _cells.Length);
            _cells = cells;
        }
        _end = made + count + 2;
        return made;
    }

    private void Remember(uint hash, int made)
    {
        int last = _slots.Length - 1;
        int slot = (int)hash & last;
        for (int tries = 0; tries <= last && _slots[slot] != 0; tries++) slot = (slot + 1) & last;
        _slots[slot] = (ulong)hash << 32 | (uint)made;
        _count++;
        // Three quarters may be full. At one half, the values of a large library would need a table of 8 GB.
        if (_count > _slots.Length - (_slots.Length >> 2)) MakeRoom();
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

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static uint Mix(uint hash, int cell)
    {
        uint mixed = hash ^ (uint)cell * 0x9E3779B1u;
        return (mixed << 13 | mixed >> 19) * 0x85EBCA77u;
    }

    private static uint End(uint hash) => hash ^ hash >> 15;

    // What is known of a value: 16 bits for loose variables, 13 for free ones, 3 for the parameters of levels.

    private const uint MostLoose = 0xFFFF;
    private const uint MostFree = 0x1FFF;
    private const uint InLevel = 1u << 29;
    private const uint InLevels = 1u << 30;
    private const uint InTerm = 1u << 31;

    public int Known(int value) => value < 0 ? 0 : _cells[value + 1];
    public int LooseBound(int value) => Known(value) & (int)MostLoose;
    public int FreeBound(int value) => (int)((uint)Known(value) >> 16 & MostFree);
    public bool HasParameter(int value) => Known(value) < 0;

    private static uint Larger(uint one, uint other) => one < other ? other : one;
    private static uint Under(uint known)
    {
        uint loose = known & MostLoose;
        return loose == 0 || loose == MostLoose ? known : known - 1;
    }
    private static uint Both(uint one, uint other) => Larger(one & MostLoose, other & MostLoose) | Larger(one & MostFree << 16, other & MostFree << 16) | (one | other) & (InLevel | InTerm);

    private static uint Of0(int first) => first < 0 && ~first < (int)MostLoose ? (uint)~first + 1 : MostLoose;
    private uint Of1(int tag, int first)
    {
        if (tag == 0) return Of0(first);
        uint known = (uint)Known(first);
        if (tag == 1) return known & InLevel;
        if (tag == 4) return InLevel;
        if (tag == 2) return (known & InLevel) != 0 ? InTerm : 0;
        return 0;
    }
    private uint Of2(int tag, int first, int second)
    {
        uint one = (uint)Known(first);
        uint other = (uint)Known(second);
        if (tag == 4) return Both(one, other) & ~InLevel;
        if (tag == 5 || tag == 6) return Both(one, Under(other)) & ~InLevel;
        if (tag == 1) return (first < 0 && ~first < (int)MostFree ? (uint)~first + 1 : MostFree) << 16 | other & InTerm | ((one & InLevel) != 0 || (other & InLevels) != 0 ? InLevels : 0);
        if (tag == 2) return (one | other) & InLevel;
        if (tag == 3) return (one | other) & InLevel | ((other & InLevels) != 0 ? InTerm : 0);
        return 0;
    }
    private uint Of3(int tag, int first, int second, int third)
    {
        if (tag == 7) return Both(Both((uint)Known(first), (uint)Known(second)), Under((uint)Known(third))) & ~InLevel;
        if (tag == 9) return (uint)Known(third) & ~(InLevel | InLevels);
        return 0;
    }

    // Numbers.

    public bool IsNumber(int value) => value < 0 || _cells[value] < 0;

    public BigInteger GetNumber(int value)
    {
        if (value < 0) return ~value;
        int head = _cells[value];
        if (head >= 0) throw new InvalidOperationException("This is no number.");
        return _large[~head];
    }

    public int Number(BigInteger number)
    {
        if (number.Sign < 0) throw new ArgumentOutOfRangeException(nameof(number));
        if (number < SmallLimit) return ~(int)number;
        uint hash = End((uint)(number & 0xFFFFFFFFu));
        int found = FindLarge(hash, number);
        if (found != 0) return found;
        int made = Reserve(0);
        _cells[made] = ~_large.Count;
        _cells[made + 1] = 0;
        _large.Add(number);
        Remember(hash, made);
        return made;
    }

    private int FindLarge(uint hash, BigInteger number)
    {
        int last = _slots.Length - 1;
        int slot = (int)hash & last;
        for (int tries = 0; tries <= last; tries++)
        {
            ulong hint = _slots[slot];
            if (hint == 0) return 0;
            int place = (int)(hint & 0xFFFFFFFF);
            int head = _cells[place];
            if (head < 0 && _large[~head] == number) return place;
            slot = (slot + 1) & last;
        }
        return 0;
    }

    /// <summary>A mark of a name. It depends on nothing but the value, so equal values have equal marks even if one of them is there twice.</summary>
    public uint MarkOfName(int value)
    {
        uint mark = 0;
        int rest = value;
        while (!IsNumber(rest) && Branches(rest) == 2)
        {
            mark = MarkOfText(mark, Branch(rest, 1));
            rest = Branch(rest, 0);
        }
        return End(mark);
    }

    /// <summary>Goes on with the mark over the characters of a text, or over a number.</summary>
    private uint MarkOfText(uint mark, int value)
    {
        uint now = mark;
        int rest = value;
        while (!IsNumber(rest) && Branches(rest) == 2)
        {
            now = Mix(now, SmallInside(Branch(rest, 0)));
            rest = Branch(rest, 1);
        }
        return Mix(now, SmallInside(rest));
    }

    /// <summary>The number inside of trees with one branch each, as the machine writes it, or zero if there is no small one.</summary>
    private int SmallInside(int value)
    {
        int rest = value;
        while (!IsNumber(rest) && Branches(rest) == 1) rest = Branch(rest, 0);
        return rest < 0 ? rest : 0;
    }

    /// <summary>Whether two values are the same. Two that are not are followed to the first place in which they differ.</summary>
    public bool AreSame(int one, int other)
    {
        if (one == other) return true;
        int a = one;
        int b = other;
        while (a >= 0 && b >= 0)
        {
            int head = _cells[a];
            int second = _cells[b];
            if (head < 0 && second < 0)
            {
                if (_large[~head] == _large[~second]) throw new InvalidOperationException("One value is there twice.");
                return false;
            }
            if (head != second) return false;
            int branch = 0;
            while (branch < (head & 255) && _cells[a + 2 + branch] == _cells[b + 2 + branch]) branch++;
            if (branch >= (head & 255)) throw new InvalidOperationException("One value is there twice.");
            a = _cells[a + 2 + branch];
            b = _cells[b + 2 + branch];
        }
        return false;
    }
}
