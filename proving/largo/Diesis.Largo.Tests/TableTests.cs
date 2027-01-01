// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Numerics;
using Diesis.Rules;
using Xunit;
using Core = Diesis.Rules.Rules;

namespace Diesis.Largo.Tests;

/// <summary>The tables in which the search finds pairs, terms and facts again.</summary>
public sealed class TableTests
{
    [Fact]
    public void APairIsFoundByItsValueAndByNoOther()
    {
        var table = new PairTable();
        // A small number stands for itself as a value below zero.
        int[] values = [.. Enumerable.Range(1, 20_000).SelectMany(i => new[] { i * 3, ~i }), int.MaxValue, int.MinValue];
        for (int i = 0; i < values.Length; i++) table.Add(values[i], i + 1);
        for (int i = 0; i < values.Length; i++) Assert.Equal(i + 1, table.Find(values[i]));
        for (int i = 0; i < 20_000; i++) Assert.Equal(0, table.Find(i * 3 + 1));
    }

    [Fact]
    public void ATableForgetsAllAtOnceAndCanBeUsedAgain()
    {
        var table = new PairTable();
        foreach (int count in new[] { 10, 30_000, 5, 0, 3_000 })
        {
            for (int i = 1; i <= count; i++) table.Add(i, count + i);
            for (int i = 1; i <= count; i++) Assert.Equal(count + i, table.Find(i));
            table.Clear();
            for (int i = 1; i <= count; i++) Assert.Equal(0, table.Find(i));
        }
    }

    [Fact]
    public void WhatStaysMovesToTheOtherTable()
    {
        var (large, small) = (new PairTable(), new PairTable());
        int next = 1;
        foreach (int count in new[] { 0, 1, 15, 16, 17, 40_000, 100 })
        {
            int first = next;
            for (; next < first + count; next++) small.Add(next, next + 7);
            small.MoveTo(large);
            for (int i = first; i < next; i++) Assert.Equal((0, i + 7), (small.Find(i), large.Find(i)));
        }
        for (int i = 1; i < next; i++) Assert.Equal(i + 7, large.Find(i));
    }

    [Fact]
    public void ATermIsThereOnceAlsoAfterItStays()
    {
        var steps = new Steps(new Core());
        List<int> All()
        {
            List<int> terms = [];
            int level = steps.Zero;
            for (int i = 0; i < 300; i++)
            {
                int sort = steps.Sort(level), bound = steps.Bound(i), free = steps.Free(i, sort);
                int apply = steps.Apply(bound, sort), more = steps.Apply(apply, bound);
                terms.AddRange([level, sort, bound, free, apply, more, steps.Binder(Kinds.Lambda, sort, bound), steps.Binder(Kinds.ForAll, sort, bound), steps.Let(sort, sort, bound), steps.Let(sort, sort, apply),
                    steps.Projection(1, i, bound), steps.Projection(1, i, apply), steps.Number(i), steps.Values(sort, steps.NoValues), steps.Levels(level, steps.NoLevels), steps.Constant(i + 1, steps.NoLevels), steps.Parameter(i + 1)]);
                level = steps.Successor(level);
            }
            return terms;
        }
        List<int> first = All();
        // Zero and the list of nothing are there from the beginning, and nothing else is there twice.
        Assert.Equal(first.Count, first.Distinct().Count());
        Assert.Equal(first, All());
        steps.Keep();
        int count = steps.TermCount;
        Assert.Equal(first, All());
        Assert.Equal(count, steps.TermCount);
        steps.Forget(0);
        Assert.Equal(first, All());
    }

    /// <summary>However many pairs there are, and however often all are forgotten, the memory says what a dictionary would say.</summary>
    [Fact]
    public void PairsAreRememberedAsInADictionary()
    {
        var (memory, expected, random) = (new PairMemory(), new Dictionary<(int, int), (int, int)>(), new Random(1));
        const int Span = 70;
        int Number() => random.Next(-Span, Span);
        // From 256 pairs on it needs a larger place, and in some rounds one that was used before.
        foreach (int count in new[] { 10, 300, 3_000, 250, 30_000, 5, 300, 30_000, 0 })
        {
            for (int i = 0; i < count; i++)
            {
                (int left, int right) = (Number(), Number());
                (int one, int other) = (random.Next(2) == 0 ? -1 : random.Next(1, int.MaxValue), random.Next(-5, 5));
                memory.Set(left, right, one, other);
                expected[(left, right)] = (one, other);
            }
            for (int left = -Span; left <= Span; left++)
            {
                for (int right = -Span; right <= Span; right++) Assert.Equal(expected.GetValueOrDefault((left, right)), (memory.Find(left, right, out int other), other));
            }
            memory.Clear();
            expected.Clear();
            Assert.Equal((0, 0), (memory.Find(Number(), Number(), out int none), none));
        }
    }

    [Fact]
    public void WhatIsKnownOfTermsIsRememberedAsInADictionary()
    {
        var (facts, expected, random) = (new TermFacts(), new Dictionary<(int, int), int>(), new Random(1));
        // It begins with places for 65,536 terms, and for what is known of 1,024.
        foreach ((int count, int terms) in new[] { (10, 100), (3_000, 100), (2_000, 5_000), (50, 100), (30_000, 200_000), (3_000, 5_000), (100, 200_000), (0, 100) })
        {
            for (int i = 0; i < count; i++)
            {
                (int what, int term, int fact) = (random.Next(TermFacts.Reduced, TermFacts.Typed + 1), random.Next(1, terms), random.Next(-1, int.MaxValue));
                facts.Set(what, term, fact);
                expected[(what, term)] = fact;
            }
            for (int term = 0; term < 200_100; term++)
            {
                for (int what = TermFacts.Reduced; what <= TermFacts.Typed; what++) if (facts.Get(what, term) != expected.GetValueOrDefault((what, term))) Assert.Fail($"{what} of {term} after {count}");
            }
            facts.Clear();
            expected.Clear();
        }
    }

    [Fact]
    public void WhatAWalkHasFoundIsRememberedAsInADictionary()
    {
        var (memory, expected, random) = (new WalkMemory(), new Dictionary<(int, int), (int, int)>(), new Random(1));
        // It begins with 1,024 entries and 16,384 places. A term under one binder more has a place far away, so many entries come to the same one.
        foreach ((int count, int terms) in new[] { (10, 50), (900, 50), (5_000, 1_000), (50, 50), (60_000, 10_000), (900, 50), (60_000, 10_000), (0, 50) })
        {
            for (int i = 0; i < count; i++)
            {
                (int term, int binders) = (random.Next(1, terms), random.Next(12));
                (int Result, int Line) known = (memory.Find(term, binders, out int line), line);
                Assert.Equal(expected.GetValueOrDefault((term, binders)), known);
                if (known.Result != 0) continue;
                expected[(term, binders)] = known = (random.Next(1, int.MaxValue), random.Next(int.MaxValue));
                memory.Add(term, binders, known.Result, known.Line);
            }
            for (int term = 0; term < 10_000; term++)
            {
                for (int binders = 0; binders <= 12; binders++) if ((memory.Find(term, binders, out int line), line) != expected.GetValueOrDefault((term, binders))) Assert.Fail($"{term} under {binders} after {count}");
            }
            memory.Clear();
            expected.Clear();
        }
    }

    /// <summary>There are 16,384 places for the facts of substitutions. Each loop asks more questions, so some of them have to share a place.</summary>
    [Fact]
    public void ASubstitutionIsMadeOnceAndNeverTakenForAnother()
    {
        const int Count = 17_000;
        var rules = new Core();
        var steps = new Steps(rules);
        int[] constants = [.. Enumerable.Range(1, Count).Select(i => steps.Constant(i, steps.NoLevels))];
        int[] bodies = [.. constants.Select(c => steps.Apply(c, steps.Bound(0)))];
        int[] lists = new int[Count];
        for (int i = 0, list = steps.NoValues; i < Count; i++) lists[i] = list = steps.Values(constants[i], list);
        steps.Keep();

        void Ask(int body, int list, int count)
        {
            int fact = steps.Substitute(bodies[body], lists[list], count), before = rules.FactCount;
            Assert.Equal(new Fact(Says.WithValues | count << 5, bodies[body], steps.Apply(constants[body], constants[list]), lists[list]), rules.Fact(fact));
            Assert.Equal((fact, before), (steps.Substitute(bodies[body], lists[list], count), rules.FactCount));
        }
        // Each time the facts have gone, their numbers belong to others.
        for (int round = 0; round < 3; round++)
        {
            for (int i = 0; i < Count; i++) Ask(round == 1 ? Count - 1 - i : i, 7, 1);
            for (int i = 0; i < Count; i++) Ask(7, i, 1);
            // This one goes through long lists, so once is enough.
            for (int i = 1; round == 0 && i <= Count; i++) Ask(7, Count - 1, i);
            steps.Forget(0);
            rules.Release();
        }
    }

    /// <summary>They stand in no table of terms, but the rules make a term for each.</summary>
    [Fact]
    public void LargeNumbersCountAsTerms()
    {
        var steps = new Steps(new Core(), 2);
        steps.Keep();
        BigInteger large = BigInteger.One << 40;
        int first = steps.Number(large);
        steps.Number(large + 1);
        Assert.Equal("too many terms", Assert.Throws<NoAnswerException>(() => steps.Number(large + 2)).Message);
        Assert.Equal(first, steps.Number(large));
    }

    /// <summary>A substitution that is asked for only once takes no place away from the others.</summary>
    [Fact]
    public void ASubstitutionForOnceIsNotRemembered()
    {
        var steps = new Steps(new Core());
        int constant = steps.Constant(1, steps.NoLevels), body = steps.Apply(constant, steps.Bound(0)), values = steps.Values(constant, steps.NoValues);
        int remembered = steps.Substitute(body, values, 1), once = steps.Substitute(body, values, 1, false);
        Assert.NotEqual(remembered, once);
        Assert.Equal(steps.Fact(remembered), steps.Fact(once));
        Assert.Equal(remembered, steps.Substitute(body, values, 1));
    }
}
