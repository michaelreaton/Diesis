// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Runtime.InteropServices;
using Diesis.Rules;

namespace Diesis.Largo;

/// <summary>What the levels of constants make of terms that stay, such as the types of these constants. Most declarations ask what others have asked before, so an answer stays from the second time on.</summary>
/// <remarks>Nothing is proved about this class. A fact that it finds for another term or another constant is refused by <see cref="Rules.Rules"/>.</remarks>
internal sealed class LevelFacts(Rules.Rules rules)
{
    /// <summary>A constant with longer levels is not noted.</summary>
    private const int MostNumbers = 64;

    // The numbers of the facts, which are negative, by the term and the constant. Zero is none.
    private int[] _slots = new int[1 << 12];

    // What was asked once, and what this declaration asks: how many numbers follow, the term, the name of the constant and its levels.
    private readonly HashSet<UInt128> _asked = [];
    private readonly List<int> _notes = [];

    /// <summary>For how many questions there is an answer that stays.</summary>
    public int Count { get; private set; }

    private static int Place(int term, int constant, int slots) => (int)((((ulong)(uint)term << 32) | (uint)constant) * 0x9E3779B97F4A7C15UL >> 32) & (slots - 1);

    /// <summary>The fact that says what the levels of the constant make of the term, or zero.</summary>
    public int Find(int term, int constant)
    {
        int[] slots = _slots;
        for (int at = Place(term, constant, slots.Length); ; at = (at + 1) & (slots.Length - 1))
        {
            int number = slots[at];
            if (number == 0) return 0;
            Fact fact = rules.LevelFact(number);
            if (fact.Left == term && fact.Subject == constant) return number;
        }
    }

    private void Keep(int fact)
    {
        int number = rules.KeepLevelFact(fact);
        if (number == 0) return;
        if (++Count > _slots.Length >> 1)
        {
            int[] old = _slots;
            _slots = new int[old.Length * 2];
            foreach (int other in old) if (other != 0) Put(other);
        }
        Put(number);
    }

    private void Put(int number)
    {
        Fact fact = rules.LevelFact(number);
        int at = Place(fact.Left, fact.Subject, _slots.Length);
        while (_slots[at] != 0) at = (at + 1) & (_slots.Length - 1);
        _slots[at] = number;
    }

    // ---- what a search asks

    /// <summary>Notes the question of a search: what the levels of this constant make of a term that stays.</summary>
    public void Note(int term, int constant)
    {
        Node node = rules.Term(constant);
        int start = _notes.Count;
        _notes.Add(0);
        _notes.Add(term);
        _notes.Add(node.First);
        for (Node levels = rules.Term(node.Second); levels.Kind == Kinds.Levels; levels = rules.Term(levels.Second))
        {
            if (NoteLevel(levels.First, start + MostNumbers)) continue;
            CollectionsMarshal.SetCount(_notes, start);
            return;
        }
        _notes[start] = _notes.Count - start - 1;
    }

    private bool NoteLevel(int level, int end)
    {
        if (_notes.Count > end) return false;
        Node node = rules.Term(level);
        _notes.Add(node.Kind);
        if (node.Kind == Kinds.Parameter) _notes.Add(node.First);
        return node.Kind is Kinds.Zero or Kinds.Parameter
            || (NoteLevel(node.First, end) && (node.Kind == Kinds.Successor || NoteLevel(node.Second, end)));
    }

    /// <summary>Makes the facts that were asked for a second time. The rules must have no terms that do not stay.</summary>
    public void KeepAsked(Steps steps)
    {
        if (_notes.Count == 0) return;
        List<int> made = [];
        for (ReadOnlySpan<int> all = CollectionsMarshal.AsSpan(_notes); all.Length > 0; all = all[(1 + all[0])..])
        {
            ReadOnlySpan<int> question = all.Slice(1, all[0]);
            if (_asked.Add(Hash(question))) continue;
            int constant = steps.Constant(question[1], LevelsOf(steps, question[2..]));
            if (Find(question[0], constant) == 0) made.Add(steps.PutAllLevels(question[0], constant));
        }
        _notes.Clear();
        if (made.Count == 0) return;
        steps.Keep();
        foreach (int fact in made) Keep(fact);
    }

    private static UInt128 Hash(ReadOnlySpan<int> numbers)
    {
        ulong one = 0x9E3779B97F4A7C15UL, other = 0xC2B2AE3D27D4EB4FUL;
        foreach (int number in numbers)
        {
            one = (one ^ (uint)number) * 0xD6E8FEB86659FD93UL;
            one ^= one >> 32;
            other = (other + (uint)number) * 0x165667B19E3779F9UL;
            other ^= other >> 29;
        }
        return new UInt128(one, other);
    }

    private static int LevelsOf(Steps steps, ReadOnlySpan<int> numbers)
    {
        if (numbers.Length == 0) return steps.NoLevels;
        int at = 0, first = LevelOf(steps, numbers, ref at);
        return steps.Levels(first, LevelsOf(steps, numbers[at..]));
    }

    private static int LevelOf(Steps steps, ReadOnlySpan<int> numbers, ref int at)
    {
        int kind = numbers[at++];
        if (kind == Kinds.Zero) return steps.Zero;
        if (kind == Kinds.Parameter) return steps.Parameter(numbers[at++]);
        int first = LevelOf(steps, numbers, ref at);
        return kind == Kinds.Successor ? steps.Successor(first) : steps.Maximum(kind, first, LevelOf(steps, numbers, ref at));
    }
}
