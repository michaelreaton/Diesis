// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;

namespace Diesis.Samples;

/// <summary>Methods that are given a span or make one. A test can only hand over an array, so there is one with an array for each that is given a span.</summary>
internal static class Spans
{
    public static int Sum(ReadOnlySpan<int> values) { int sum = 0; foreach (int value in values) sum += value; return sum; }
    public static int SumOfArray(int[] values) => Sum(values);
    public static int SumOfRest(int[] values, int start) => Sum(values.AsSpan(start));
    public static int SumOfPart(int[] values, int start, int length) => Sum(values.AsSpan(start, length));
    public static int SumOfHalves(int[] values) { ReadOnlySpan<int> all = values; int half = all.Length / 2; return Sum(all.Slice(0, half)) * 3 + Sum(all.Slice(half)); }
    public static int SumOfRange(int[] values) => Sum(values.AsSpan()[1..3]);
    public static int SumOfMiddle(int[] values, int start, int length) { ReadOnlySpan<int> all = values; ReadOnlySpan<int> part = all.Slice(start, length); return part.Length > 1 ? Sum(part.Slice(1)) : -1; }
    public static int SumOfNew(int[] values, int start, int length) => Sum(new ReadOnlySpan<int>(values, start, length)) + new Span<int>(values).Length;

    public static int Largest(ReadOnlySpan<int> values)
    {
        if (values.IsEmpty) throw new ArgumentException("nothing");
        int most = values[0];
        for (int i = 1; i < values.Length; i++) if (values[i] > most) most = values[i];
        return most;
    }

    public static int LargestOfArray(int[] values) => Largest(values);
    public static string? OfTexts(string?[] texts, int index) { ReadOnlySpan<string?> all = texts; return all[index]; }
    public static string? PartOfTexts(string?[] texts, int start, int index) { ReadOnlySpan<string?> part = texts.AsSpan(start); return part[index]; }
    public static string?[] ClearedTexts(string?[] texts) { Span<string?> all = texts; if (all.Length > 2) all.Clear(); return texts.AsSpan().ToArray(); }
    public static int At(int[] values, int index) { ReadOnlySpan<int> all = values; return all[index]; }
    public static int AtEnd(int[] values) { Span<int> all = values; return all[^1]; }
    public static decimal Total(ReadOnlySpan<decimal> prices) { decimal total = 0; foreach (decimal price in prices) total += price; return total; }
    public static decimal TotalOfArray(decimal[] prices) => Total(prices);
    public static bool AnyTrue(bool[] values) { foreach (bool value in values.AsSpan()) if (value) return true; return false; }
    public static int Weight(char letter) { ReadOnlySpan<char> all = ['a', 'b', 'z']; for (int i = 0; i < all.Length; i++) if (all[i] == letter) return i; return -1; }

    public static int Constant(int i) { ReadOnlySpan<int> table = [3, 5, 7]; return table[i & 1]; }
    public static int ConstantOutside(int i) { ReadOnlySpan<int> table = [3, -5, 7, int.MaxValue]; return table[i]; }
    public static int Days(int month) { ReadOnlySpan<byte> days = [31, 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31]; return days[month - 1]; }
    public static long Longs(int i) { ReadOnlySpan<long> table = [1, -1L << 40]; return table[i]; }

    // A span is a view: what is written through it is in the array.
    public static int WriteThrough(int[] values, int index, int value) { Span<int> all = values; all[index] = value; return values[0] + all.Length; }
    public static int SeeAWrite(int[] values, int index, int value) { ReadOnlySpan<int> all = values; values[index] = value; return all[0]; }
    public static void AddTo(Span<int> values, int more) { for (int i = 0; i < values.Length; i++) values[i] += more; }
    public static void AddToArray(int[] values, int more) => AddTo(values, more);
    public static int[] Copied(int[] values, int more) { Span<int> all = values; int[] copy = all.ToArray(); AddTo(copy, more); return copy; }
    public static void Clear(int[] values) => values.AsSpan().Clear();
    // New memory of the method, which begins with zeros.
    public static int OnTheStack(int i) { Span<int> few = stackalloc int[4]; few[1] = 2; return few[i]; }
    public static int BytesOnTheStack(byte value, int at, int i) { Span<byte> few = stackalloc byte[5]; few[at] = value; return few[i] * 10 + few.Length; }
    public static long ZerosOnTheStack(long value) { Span<long> few = stackalloc long[3]; long before = few[0] + few[1] + few[2]; few[2] = value; return before * 7 + few[2]; }
    public static int SumOnTheStack(int a, int b) { Span<int> two = stackalloc int[2]; two[0] = a; two[1] = b; AddTo(two, 1); return Sum(two); }
    public static int TwoOnTheStack(int a) { Span<int> one = stackalloc int[2], two = stackalloc int[2]; one[0] = a; two[1] = one[1] + 1; return one[0] * 3 + two[0] * 5 + two[1]; }
    public static bool QuestionsOnTheStack(int i) { Span<bool> asked = stackalloc bool[3]; asked[1] = true; return asked[i]; }
    public static int Digits(uint number) { Span<char> text = stackalloc char[10]; int count = 0; do { text[count++] = (char)('0' + number % 10); number /= 10; } while (number != 0); return count * 100 + text[count - 1]; }
    public static long Swap(long[] values) { Span<long> all = values; if (all.Length < 2) return 0; (all[0], all[1]) = (all[1], all[0]); return values[0]; }
}

/// <summary>The same with numbers that the kernel does not calculate with.</summary>
internal static class SpansOfReals
{
    public static double Mean(ReadOnlySpan<double> values) { double sum = 0; foreach (double value in values) sum += value; return sum / values.Length; }
    public static double MeanOfArray(double[] values) => Mean(values);
    public static double Doubles(int i) { ReadOnlySpan<double> table = [0.5, -2.25, 1e300]; return table[i]; }
}

/// <summary>A span with arrays in it. Another array may be one of them.</summary>
internal static class SpansOfArrays
{
    public static int Unread(ReadOnlySpan<int[]> rows, int more) => more + 1;
    public static void WriteToARow(int[] row, ReadOnlySpan<int[]> rows) => row[0] = 1;
}

/// <summary>What a model would get wrong, or does not know.</summary>
internal static class RefusedSpans
{
    public static ReadOnlySpan<int> Rest(int[] values) => values.AsSpan(1);
    public static int KeptInAList(int[] values) { var parts = new System.Collections.Generic.List<Memory<int>> { values.AsMemory(1) }; values[1] = 7; return parts[0].Span[0]; }
    public static int TwoPartsOfOne(int[] values) => TwoSpans(values.AsSpan(0, 2), values.AsSpan(1));
    public static int OfTwoArrays(int[] a, int[] b, int n) { ReadOnlySpan<int> part = a; for (int i = 0; i < n; i++) part = b; return part.Length; }
    public static int WriteBehindAResult(int[] values) { ReadOnlySpan<int> rest = Rest(values); values[1] = 7; return rest[0]; }
    public static int TwoSpans(Span<int> to, ReadOnlySpan<int> from) { to[0] = 1; return from[0]; }
    public static int ByReference(ref Span<int> values) => values.Length;
    public static object OfObjects(object[] things) { ReadOnlySpan<object> all = things; return all[0]; }
    public static int OnTheStackOfAnySize(int size) { Span<int> some = stackalloc int[size & 7]; return some.Length; }
    public static int NumbersOnTheStack(int i) { Span<int> few = stackalloc int[] { 3, 5, 7 }; return few[i]; }
    public static decimal PricesOnTheStack(decimal price) { Span<decimal> few = stackalloc decimal[2]; few[0] = price; return few[1]; }
    public static int OfAText(string text) { ReadOnlySpan<char> letters = text; return letters.Length; }
    public static int Find(int[] values, int wanted) => values.AsSpan().IndexOf(wanted);
}
