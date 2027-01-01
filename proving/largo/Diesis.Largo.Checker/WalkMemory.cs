// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Runtime.CompilerServices;

namespace Diesis.Largo;

/// <summary>What a walk through terms has found: for a term under so many binders a result, and the line that says it. It forgets all at once, however much there is.</summary>
internal sealed class WalkMemory
{
    private struct Entry
    {
        public int Term;
        public int Binders;
        public int Result;
        public int Line;
        /// <summary>The entry that had this place before, or one that does not count.</summary>
        public int Next;
    }

    // For each place the last entry that came to it. An entry counts if it is one of this walk and belongs to the place, so nothing needs to be cleared.
    // Terms that were made together stand near each other, and so do their places.
    private int[] _places = new int[1 << 14];
    private Entry[] _entries = new Entry[1 << 10];
    private int _count;

    public void Clear() => _count = 0;

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static int PlaceOf(int term, int binders, int places) => (term + binders * 0x2F35) & (places - 1);

    /// <summary>The result for this term under so many binders, or zero.</summary>
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public int Find(int term, int binders, out int line)
    {
        int[] places = _places;
        Entry[] entries = _entries;
        int at = places[PlaceOf(term, binders, places.Length)];
        while ((uint)(at - 1) < (uint)_count)
        {
            ref Entry entry = ref entries[at - 1];
            if (entry.Term == term && entry.Binders == binders)
            {
                line = entry.Line;
                return entry.Result;
            }
            at = entry.Next;
        }
        line = 0;
        return 0;
    }

    /// <summary>Remembers a result. There must be none for this term under so many binders yet.</summary>
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public void Add(int term, int binders, int result, int line)
    {
        if (_count == _entries.Length) Grow();
        int place = PlaceOf(term, binders, _places.Length);
        _entries[_count] = new Entry { Term = term, Binders = binders, Result = result, Line = line, Next = Before(place, _count) };
        _places[place] = ++_count;
    }

    /// <summary>The entry that has this place now, if it is one of the first so many and belongs there. Otherwise zero.</summary>
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private int Before(int place, int count)
    {
        int at = _places[place];
        if ((uint)(at - 1) >= (uint)count) return 0;
        ref Entry entry = ref _entries[at - 1];
        return PlaceOf(entry.Term, entry.Binders, _places.Length) == place ? at : 0;
    }

    private void Grow()
    {
        Array.Resize(ref _entries, _entries.Length * 2);
        if (_places.Length >= _entries.Length) return;
        _places = new int[_places.Length * 2];
        for (int i = 0; i < _count; i++)
        {
            ref Entry entry = ref _entries[i];
            int place = PlaceOf(entry.Term, entry.Binders, _places.Length);
            entry.Next = Before(place, i);
            _places[place] = i + 1;
        }
    }
}
