// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;

namespace Diesis.Proving.Tests;

/// <summary>Calculations with LINQ. <see cref="ProposedQueriesAgain"/> has the same ones as loops or in other words, and <see cref="ProposedQueriesAlmost"/> has a mistake in each.</summary>
internal static class ProposedQueries
{
    public static int Added(int[] values) => values.Sum(x => x);
    public static int AddedPositive(int[] values) => values.Where(x => x > 0).Sum();
    public static bool HasNegative(int[] values) => values.Any(x => x < 0);
    public static bool AllBelow(int[] values, int limit) => values.All(x => x < limit);
    public static int CountAbove(List<int> values, int limit) => values.Count(x => x > limit);
    public static int Largest(int[] values) => values.Max();
    public static double Mean(int[] values) => values.Average();
    public static long SumOfSome(int[] values, int n) => values.Take(n).Sum(x => (long)x);
    public static int HowManyAfter(int[] values, int n) => values.Skip(n).Count();
    public static int UntilNegative(int[] values) => values.TakeWhile(x => x >= 0).Count();
    public static int LastOne(int[] values) => values.Last();
    public static int LastAbove(int[] values, int limit) => values.LastOrDefault(x => x > limit);
    public static int OnlyOne(List<int> values) => values.Single();
    public static int Different(int[] values) => values.Distinct().Count();
    public static int[] InOrder(int[] values) => values.Order().ToArray();
    public static int SomeInOrder(int[] values, int n) => values.OrderDescending().Take(n).Count();
    public static int LastFirst(int[] values) => values.Reverse().First();
}

internal static class ProposedQueriesAgain
{
    public static int[] InOrder(int[] values)
    {
        var sorted = new int[values.Length];
        Array.Copy(values, sorted, values.Length);
        Array.Sort(sorted);
        return sorted;
    }

    public static int SomeInOrder(int[] values, int n) => n <= 0 ? 0 : Math.Min(n, values.Length);
    public static int LastFirst(int[] values) => values.Last();

    public static int Added(int[] values)
    {
        int sum = 0;
        foreach (int value in values) sum = checked(sum + value);
        return sum;
    }

    public static int AddedPositive(int[] values)
    {
        int sum = 0;
        for (int i = 0; i < values.Length; i++)
        {
            if (values[i] > 0) sum = checked(sum + values[i]);
        }
        return sum;
    }

    public static bool HasNegative(int[] values) => !values.All(x => x >= 0);
    public static bool AllBelow(int[] values, int limit) => !values.Any(x => x >= limit);
    public static int CountAbove(List<int> values, int limit) => values.Where(x => x > limit).Count();
    public static int Largest(int[] values) => values.Select(x => x).Max();

    public static double Mean(int[] values)
    {
        if (values.Length == 0) throw new InvalidOperationException();
        long sum = 0;
        foreach (int value in values) sum += value;
        return (double)sum / values.Length;
    }

    public static long SumOfSome(int[] values, int n)
    {
        long sum = 0;
        for (int i = 0; i < values.Length && i < n; i++) sum = checked(sum + values[i]);
        return sum;
    }

    public static int HowManyAfter(int[] values, int n) => n <= 0 ? values.Length : n >= values.Length ? 0 : values.Length - n;

    public static int UntilNegative(int[] values)
    {
        int count = 0;
        while (count < values.Length && values[count] >= 0) count++;
        return count;
    }

    public static int LastOne(int[] values) => values.Length == 0 ? throw new InvalidOperationException() : values[^1];

    public static int LastAbove(int[] values, int limit)
    {
        int last = 0;
        foreach (int value in values)
        {
            if (value > limit) last = value;
        }
        return last;
    }

    public static int OnlyOne(List<int> values) => values.Count == 1 ? values[0] : throw new InvalidOperationException();

    public static int Different(int[] values)
    {
        var seen = new List<int>();
        foreach (int value in values)
        {
            if (!seen.Contains(value)) seen.Add(value);
        }
        return seen.Count;
    }
}

internal static class ProposedQueriesAlmost
{
    public static int[] InOrder(int[] values) => values.Distinct().Order().ToArray();
    public static int SomeInOrder(int[] values, int n) => Math.Min(n, values.Length);
    public static int LastFirst(int[] values) => values.LastOrDefault();

    /// <summary>It goes on where the sum is too large, and LINQ throws.</summary>
    public static int Added(int[] values)
    {
        int sum = 0;
        foreach (int value in values) sum += value;
        return sum;
    }

    public static int AddedPositive(int[] values) => values.Where(x => x > 1).Sum();
    public static bool HasNegative(int[] values) => values.All(x => x < 0);
    public static bool AllBelow(int[] values, int limit) => !values.Any(x => x > limit);
    public static int CountAbove(List<int> values, int limit) => values.Count(x => x >= limit);

    /// <summary>It has an answer for no numbers, and LINQ throws.</summary>
    public static int Largest(int[] values) => values.Length == 0 ? 0 : values.Max();

    /// <summary>It divides whole numbers.</summary>
    public static double Mean(int[] values) => values.Length == 0 ? throw new InvalidOperationException() : values.Sum(x => (long)x) / values.Length;
    public static long SumOfSome(int[] values, int n) => values.Take(n + 1).Sum(x => (long)x);

    /// <summary>It counts too many for a number below zero.</summary>
    public static int HowManyAfter(int[] values, int n) => n >= values.Length ? 0 : values.Length - n;

    public static int UntilNegative(int[] values) => values.Count(x => x >= 0);

    /// <summary>It has an answer for no numbers, and LINQ throws.</summary>
    public static int LastOne(int[] values) => values.LastOrDefault();

    public static int LastAbove(int[] values, int limit) => values.FirstOrDefault(x => x > limit);

    /// <summary>It does not ask whether there is a second one.</summary>
    public static int OnlyOne(List<int> values) => values.First();

    /// <summary>It counts a value again when another one stands between.</summary>
    public static int Different(int[] values)
    {
        int count = 0;
        for (int i = 0; i < values.Length; i++)
        {
            if (i == 0 || values[i] != values[i - 1]) count++;
        }
        return count;
    }
}
