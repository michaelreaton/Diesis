// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

#if DIESIS_V5
using System;
using System.Numerics;
using System.Runtime.CompilerServices;

namespace Diesis;

/// <summary>
/// The exact sets of loose variables of terms that read one past the 63rd, for one session of a
/// value checker: a table over a single pool of words instead of an array for each term.
/// </summary>
/// <remarks>
/// An entry is found only under its whole term id and in the session that made it, and only once
/// all its words are written. A span stays readable while the pool grows: the array it points into
/// is only noted as replaced, and given back between declarations.
/// </remarks>
internal sealed class WideSupports(RetiredArrays retired)
{
    private struct Slot
    {
        internal uint Epoch;
        internal uint Expr;
        internal int Start;
        internal int Length;
    }

    private const int FirstSlots = 256;
    private const int FirstWords = 1024;
    // What a session leaves to the next one, in elements. A larger array goes back.
    private const int KeptSlots = 1 << 14;
    private const int KeptWords = 1 << 15;

    private Slot[] _slots = new Slot[FirstSlots];
    private ulong[] _words = new ulong[FirstWords];
    private uint _epoch = 1;
    private int _count;
    private int _used;

    internal int Count => _count;

    private static uint SlotOf(uint expr, int slots) => (expr * 0x9E3779B1u) >> (32 - BitOperations.Log2((uint)slots));

    internal bool TryGet(uint expr, out ReadOnlySpan<ulong> bits)
    {
        Slot[] slots = _slots;
        for (uint at = SlotOf(expr, slots.Length); ; at = (at + 1) & (uint)(slots.Length - 1))
        {
            ref readonly Slot slot = ref slots[at];
            if (slot.Epoch != _epoch)
            {
                bits = default;
                return false;
            }
            if (slot.Expr != expr) continue;
            bits = _words.AsSpan(slot.Start, slot.Length);
            return true;
        }
    }

    /// <summary>Zeroed room for one set. Nobody finds it before <see cref="Publish"/>.</summary>
    internal int Reserve(int length)
    {
        int start = _used;
        if (length > _words.Length - start) GrowWords(length);
        _words.AsSpan(start, length).Clear();
        _used = start + length;
        return start;
    }

    /// <summary>The room given by <see cref="Reserve"/>. Ask again after anything that may reserve more.</summary>
    internal Span<ulong> Room(int start, int length) => _words.AsSpan(start, length);

    internal ReadOnlySpan<ulong> Publish(uint expr, int start, int length)
    {
        if (2 * (_count + 1) > _slots.Length) GrowSlots();
        Enter(_slots, new Slot { Epoch = _epoch, Expr = expr, Start = start, Length = length });
        _count++;
        return _words.AsSpan(start, length);
    }

    /// <summary>Forgets every set. Only between declarations, when no span is in use.</summary>
    internal void Reset()
    {
        if (_count == 0 && _used == 0) return;
        _count = 0;
        _used = 0;
        if (_slots.Length > KeptSlots)
        {
            retired.Add(_slots);
            _slots = new Slot[FirstSlots];
        }
        if (_words.Length > KeptWords)
        {
            retired.Add(_words);
            _words = new ulong[FirstWords];
        }
        if (++_epoch != 0) return;
        Array.Clear(_slots);
        _epoch = 1;
    }

    private static void Enter(Slot[] slots, in Slot entry)
    {
        uint at = SlotOf(entry.Expr, slots.Length);
        while (slots[at].Epoch == entry.Epoch) at = (at + 1) & (uint)(slots.Length - 1);
        slots[at] = entry;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private void GrowSlots()
    {
        Slot[] old = _slots;
        Slot[] next = LargePages.NewArray<Slot>(checked(old.Length * 4));
        foreach (ref readonly Slot slot in old.AsSpan())
            if (slot.Epoch == _epoch) Enter(next, in slot);
        retired.Add(old);
        _slots = next;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private void GrowWords(int length)
    {
        ulong[] old = _words;
        long wanted = Math.Min(Array.MaxLength, Math.Max(old.Length * 4L, (long)_used + length));
        if (wanted < (long)_used + length)
            throw new BudgetExceededException($"The sets of loose variables reached their capacity of {Array.MaxLength:N0} words.");
        ulong[] next = LargePages.NewUninitializedArray<ulong>((int)wanted);
        old.AsSpan(0, _used).CopyTo(next);
        retired.Add(old);
        _words = next;
    }
}
#endif
