// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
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
}
