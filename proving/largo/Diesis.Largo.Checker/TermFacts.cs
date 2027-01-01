// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Runtime.CompilerServices;

namespace Diesis.Largo;

/// <summary>What the search has found out about the terms of one declaration.</summary>
internal sealed class TermFacts
{
    /// <summary>What can be known of a term.</summary>
    public const int Reduced = 1, ReducedCheaply = 2, ReducedFully = 3, Checked = 4, Typed = 5;

    private const int Width = 6;

    // For each term the place of its entry. It counts only if the entry there is about this term, so nothing needs to be cleared.
    private int[] _places = new int[1 << 16];
    // The entries: the term, and then what is known of it.
    private int[] _entries = new int[Width << 10];
    private int _end;

    public void Clear() => _end = 0;

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private int PlaceOf(int term)
    {
        int[] places = _places;
        if ((uint)term >= (uint)places.Length) return -1;
        int place = places[term];
        return place < _end && _entries[place] == term ? place : -1;
    }

    /// <summary>What is known, or zero.</summary>
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public int Get(int what, int term)
    {
        int place = PlaceOf(term);
        return place < 0 ? 0 : _entries[place + what];
    }

    public void Set(int what, int term, int fact)
    {
        int place = PlaceOf(term);
        if (place < 0) place = Add(term);
        _entries[place + what] = fact;
    }

    private int Add(int term)
    {
        if (term >= _places.Length) Array.Resize(ref _places, Math.Max(term + 1, _places.Length * 2));
        if (_end == _entries.Length) Array.Resize(ref _entries, _entries.Length * 2);
        int place = _end;
        _end += Width;
        _entries.AsSpan(place, Width).Clear();
        _entries[place] = term;
        return _places[term] = place;
    }
}
