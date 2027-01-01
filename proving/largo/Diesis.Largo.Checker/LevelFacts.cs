// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Runtime.InteropServices;
using Diesis.Rules;

namespace Diesis.Largo;

/// <summary>What the levels of constants make of terms that stay, such as the types of these constants. Most declarations ask what others have asked before, so an answer stays from the second time on.</summary>
/// <remarks>Nothing is proved about this class. A fact that it finds for another term or another constant is refused by <see cref="Rules.Rules"/>.</remarks>
internal sealed class LevelFacts(Rules.Rules rules) : NumberTable
{
    /// <summary>A constant with longer levels is not noted.</summary>
    private const int MostNumbers = 64;

    /// <summary>So many terms may be made for these facts. They take 0.7 GB, and a check of the whole of Mathlib leaves more than 3 of 16.</summary>
    public int MostTerms { get; init; } = 24 << 20;

    private int _termsMade;

    // Marks of what was asked once. A new one takes the place of an older one, so this does not grow. If two questions have the same mark, a fact stays too early, and nothing else happens.
    private readonly ulong[] _asked = new ulong[1 << 21];

    // What this declaration asks: how many numbers follow, the term, the name of the constant and its levels.
    private readonly List<int> _notes = [];

    /// <summary>For how many questions there is an answer that stays.</summary>
    public int Count { get; private set; }

    /// <summary>The fact that says what the levels of the constant make of the term, or zero. Its number is negative.</summary>
    public int Find(int term, int constant)
    {
        ulong[] slots = Slots;
        uint mark = Mark(term, constant);
        for (uint at = mark; ; at++)
        {
            ulong slot = slots[(int)(at & (uint)(slots.Length - 1))];
            if (slot == 0) return 0;
            if ((uint)(slot >> 32) != mark) continue;
            Fact fact = rules.LevelFact((int)slot);
            if (fact.Left == term && fact.Subject == constant) return (int)slot;
        }
    }

    private static uint Mark(int term, int constant) => (uint)((((ulong)(uint)term << 32) | (uint)constant) * 0x9E3779B97F4A7C15UL >> 32);

    private void Keep(int fact)
    {
        int number = rules.KeepLevelFact(fact);
        if (number == 0) return;
        Fact kept = rules.LevelFact(number);
        Add(((ulong)Mark(kept.Left, kept.Subject) << 32) | (uint)number);
        Count++;
    }

    // ---- what a search asks

    /// <summary>Notes the question of a search: what the levels of this constant make of a term that stays.</summary>
    public void Note(int term, int constant)
    {
        if (_termsMade >= MostTerms) return;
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

    /// <summary>What was noted for a declaration goes with it, if the search has given it up.</summary>
    public void ForgetNotes() => _notes.Clear();

    /// <summary>Makes the facts that were asked for a second time. The rules must have no terms that do not stay.</summary>
    public void KeepAsked(Steps steps)
    {
        if (_notes.Count == 0) return;
        int before = steps.TermCount;
        List<int> made = [];
        try
        {
            MakeAsked(steps, before, made);
        }
        finally
        {
            // Also if this has stopped in the middle. Otherwise each declaration from now on would stop at the same question.
            _notes.Clear();
        }
        if (made.Count == 0) return;
        _termsMade += steps.TermCount - before;
        steps.Keep();
        foreach (int fact in made) Keep(fact);
    }

    /// <summary>Goes through the notes of a declaration, and stops at a question that has no answer.</summary>
    /// <param name="before">How many terms there were before all of them.</param>
    private void MakeAsked(Steps steps, int before, List<int> made)
    {
        for (ReadOnlySpan<int> all = CollectionsMarshal.AsSpan(_notes); all.Length > 0; all = all[(1 + all[0])..])
        {
            ReadOnlySpan<int> question = all.Slice(1, all[0]);
            ulong mark = Mark(question);
            ref ulong asked = ref _asked[(int)(mark & (ulong)(_asked.Length - 1))];
            if (asked != mark || _termsMade + (steps.TermCount - before) >= MostTerms)
            {
                asked = mark;
                continue;
            }
            int constant = steps.Constant(question[1], LevelsOf(steps, question[2..]));
            if (Find(question[0], constant) == 0) made.Add(steps.PutAllLevels(question[0], constant));
        }
    }

    private static ulong Mark(ReadOnlySpan<int> numbers)
    {
        ulong mark = 0x9E3779B97F4A7C15UL;
        foreach (int number in numbers)
        {
            mark = (mark ^ (uint)number) * 0xD6E8FEB86659FD93UL;
            mark ^= mark >> 32;
        }
        return mark;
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
