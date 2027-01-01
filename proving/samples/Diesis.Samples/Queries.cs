// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;

namespace Diesis.Samples;

internal readonly struct Line(int price, int count)
{
    public int Price { get; } = price;
    public int Count { get; } = count;
}

/// <summary>An object that never changes.</summary>
internal sealed class Deal(int price, bool isOpen)
{
    public int Price { get; } = price;
    public bool IsOpen { get; } = isOpen;
}

internal sealed class Cart
{
    private readonly List<Line> _lines = [];
    private int _limit;

    public int Total() => _lines.Sum(l => l.Price * l.Count);
    public int Large() => _lines.Count(l => l.Price > _limit);
    public void Raise(int by) { if (_lines.Any(l => l.Count < 0)) throw new InvalidOperationException(); _limit += by; }
}

/// <summary>LINQ over arrays and lists, as people write it in calculations.</summary>
internal static class Queries
{
    // ---- one method ----
    public static int Added(int[] values) => values.Sum(x => x);
    public static int AddedOfAList(List<int> values) => values.Sum(x => x);
    public static long AddedLong(int[] values) => values.Sum(x => (long)x);
    public static int HowMany(int[] values) { IEnumerable<int> all = values; return all.Count() + values.Count(x => x > 0); }
    public static bool HasSome(List<int> values) { IEnumerable<int> all = values; return all.Any(); }
    public static bool HasNegative(int[] values) => values.Any(x => x < 0);
    public static bool AllPositive(List<int> values) => values.All(x => x > 0);
    public static int Largest(int[] values) => values.Max();
    public static long LargestLong(List<long> values) => values.Max();
    public static int Smallest(List<int> values) => values.Min();
    public static int LargestOf(int[] values, int with) => values.Max(x => x ^ with);
    public static int FirstOne(int[] values) => values.First();
    public static int FirstAbove(int[] values, int limit) => values.First(x => x > limit);
    public static int FirstAboveOrZero(List<int> values, int limit) => values.FirstOrDefault(x => x > limit);
    public static int[] Copied(List<int> values) => values.ToArray();
    public static int ThreeAdded(int a, int b, int c) => new[] { a, b, c }.Sum();

    // ---- several, one after the other ----
    public static int PositiveSum(int[] values) => values.Where(x => x > 0).Sum();
    public static int PositiveSumOfAList(List<int> values) => values.Where(x => x > 0).Sum();
    public static int LargestSquareBelow(int[] values, int limit) => values.Where(x => x < limit).Select(x => x * x).Max();
    public static int SmallestLeft(List<int> values, int limit) => values.Select(x => x % 100).Where(x => x > limit).Min();
    public static int WorthOf(List<Line> lines) => lines.Select(l => l.Price * l.Count).Sum();
    public static int WorthOfLarge(Line[] lines, int least) => lines.Where(l => l.Count >= least).Select(l => l.Price * l.Count).Where(w => w != 0).Sum();
    public static int OpenOffers(List<Deal> offers) => offers.Where(o => o.IsOpen).Sum(o => o.Price);
    public static int CountTwice(int[] values) => values.Where(x => x > 0).Where(x => x < 1000).Count();
    public static int CountSelected(int[] values) => values.Select(x => 100 / x).Count();
    public static int[] Doubled(int[] values) => values.Select(x => x * 2).ToArray();
    public static List<int> Odd(int[] values) => values.Where(x => (x & 1) != 0).ToList();
    public static int[] OddOfAList(List<int> values) => values.Where(x => (x & 1) != 0).Select(x => x >> 1).ToArray();
    public static bool AnyLeft(int[] values, int by) => values.Where(x => x > 0).Select(x => x / by).Any();
    public static bool AllSmall(int[] values, int by) => values.Select(x => x % by).All(x => x < 10);
    public static int ThroughAList(int[] values) => values.Where(x => x > 1).ToList().Count;
    public static bool IsNoneAsAQuery(int[]? values) => values!.AsEnumerable() is null;
    public static int AsAQuery(List<int> values) => values.AsEnumerable().Where(x => x > 1).AsEnumerable().Select(x => x & 7).Sum();

    // ---- which lambda fails first ----
    public static int FailsInOrder(int[] values) => values.Where(x => 100 / x >= 0).Select(x => checked(x * 100_000_000)).Sum();
    public static int CountsCalls(int[] values) { int calls = 0; int sum = values.Where(x => { calls++; return x > calls; }).Sum(x => { calls += 2; return x & 0xff; }); return sum ^ calls; }
    public static int StopsEarly(int[] values) { int calls = 0; bool any = values.Any(x => { calls++; return x > 9; }); return any ? calls : -calls; }

    // ---- when it is walked ----
    public static int Later(int[] values, int limit) { IEnumerable<int> large = values.Where(x => x > limit); limit = 5; return large.Sum(); }
    public static int Twice(int[] values) { IEnumerable<int> large = values.Where(x => x > 0); return large.Count() + large.Max(); }
    public static int AfterAChange(int[] values) { IEnumerable<int> positive = values.Where(x => x > 0); if (values.Length > 0) values[0] = 7; return positive.Count(); }
    public static int AfterAnotherOne(List<int> values) { IEnumerable<int> positive = values.Where(x => x > 0); values.Add(3); return positive.Count(); }
    public static int InEachRound(int[] values, int n) { int sum = 0; for (int i = 0; i < (n & 3); i++) sum += values.Count(x => x > i); return sum; }

    public static int AfterAnotherArray(int[] values, int[] others) { int[] some = values; IEnumerable<int> positive = some.Where(x => x > 0); some = others; return positive.Count() * 100 + some.Length; }

    // ---- what comes out belongs to nobody else ----
    public static int ChangesItsCopy(int[] values) { int[] copy = values.ToArray(); if (copy.Length > 0) copy[0] = 77; return copy.Sum(x => x & 0xff) - values.Sum(x => x & 0xff); }
    public static int AddsToTheResult(List<int> values) { List<int> some = values.Where(x => x > 2).ToList(); some.Add(9); return some.Count * 100 + values.Count; }

    // ---- other elements and other delegates ----
    private static bool IsEven(int x) => (x & 1) == 0;
    public static int WithAMethod(int[] values) => values.Where(IsEven).Count() + values.Count(IsEven);
    public static int WithAVariable(int[] values, int by) { Func<int, int> part = x => x % by; return values.Select(part).Select(part).Max(); }
    public static int OfBytes(byte[] values) => values.Where(b => b >= 'a').Select(b => b - 'a').Sum();
    public static byte[] SmallBytes(byte[] values) => values.Where(b => b < 128).Select(b => (byte)(b * 3)).ToArray();
    public static int OfBools(List<bool> values) => values.Count(b => b) + (values.All(b => b) ? 1000 : 0);
    public static char[] Letters(char[] values) => values.Where(c => c is >= 'a' and <= 'z').Select(c => (char)(c - 32)).ToArray();
    public static long InBothSizes(int[] values) => values.Select(x => (long)x * x).Where(x => x > 10).Sum();
    public static Line HeaviestOrNone(Line[] lines, int least) => lines.Where(l => l.Count > least).FirstOrDefault();

    // ---- through an interface ----
    public static int OfReadOnly(IReadOnlyList<int> values) => values.Where(x => x > 0).Sum();
    public static int OfAny(IEnumerable<int> values) => values.Where(x => x != 0).Select(x => 100 / x).Sum();
    public static bool SameLength(int[] values) { IEnumerable<int> all = values; return all.Count() == values.Length; }

    // ---- the largest and the smallest of the other types ----
    public static byte Loudest(byte[] samples) => samples.Max();
    public static sbyte Quietest(List<sbyte> samples) => samples.Min();
    public static uint LargestWithoutASign(uint[] values) => values.Max();
    public static ulong SmallestThatIsSet(ulong[] masks) => masks.Where(m => m != 0).Min();
    public static short Highest(short[] values, int n) => values.Skip(n).Max();
    public static ushort Lowest(List<ushort> values) => values.Min();
    public static uint LargestAsBits(int[] values) => values.Max(x => (uint)x);
    public static byte SmallestLowByte(int[] values) => values.Select(x => (byte)x).Distinct().Min();

    // ---- fewer than .NET adds side by side ----
    public static int SumOfWritten(int n) { int[] weights = [1, 2, 3, 4]; return weights.Sum() * n; }
    public static int SumWithAnother(int n) { int[] weights = [1, 2, 3, 4]; weights[2] = n; return weights.Sum(); }
    public static int SumOfNone(int n) => Array.Empty<int>().Sum() + n;

    // ---- each value once, of other types ----
    public static int DifferentWide(Int128[] values) => values.Distinct().Count();
}

/// <summary>Queries that need a part of the elements, or one of them.</summary>
internal static class QueriesOfAPart
{
    // ---- from the front ----
    public static int FirstThree(int[] values) => values.Take(3).Sum();
    public static int HowManyAfter(List<int> values, int n) => values.Skip(n).Count();
    public static bool HasMoreThan(int[] values, int n) => values.Skip(n).Any();
    public static int[] Page(int[] values, int page, int size) => values.Skip(page * size).Take(size).ToArray();
    public static List<int> InTheOtherOrder(List<int> values, int most, int n) => values.Take(most).Skip(n).ToList();
    public static int LargestSquareOfSome(int[] values, int n) => values.Select(x => x * x).Take(n).Max();
    public static int FirstAfter(int[] values, int n) => values.Skip(n).First();
    public static int FirstAfterOrZero(List<int> values, int n) => values.Skip(n).FirstOrDefault();
    public static double MeanOfSome(int[] values, int n) => values.Take(n).Average();

    // ---- behind a filter ----
    public static int SomePositive(int[] values, int n) => values.Where(x => x > 0).Take(n).Sum();
    public static int PositiveAfter(List<int> values, int n) => values.Where(x => x > 0).Skip(n).Count();
    public static int StopsWhereItHasEnough(int[] values, int n) { int calls = 0; int sum = values.Where(x => { calls++; return x > 0; }).Take(n).Sum(x => x & 0xff); return sum ^ (calls << 16); }
    public static int PageOfPositive(int[] values, int page) => values.Where(x => x > 0).Skip(page * 2).Take(2).Count();
    public static int[] FilterOfSome(int[] values, int n) => values.Take(n).Where(x => x > 0).Select(x => x * 2).ToArray();
    public static int FailsBeforeItHasEnough(int[] values, int n) => values.Where(x => 100 / x > 0).Take(n).Count();

    // ---- as long as something holds ----
    public static int UntilNegative(int[] values) => values.TakeWhile(x => x >= 0).Count();
    public static int[] AfterZeros(List<int> values) => values.SkipWhile(x => x == 0).ToArray();
    public static int Between(int[] values, int from, int to) => values.SkipWhile(x => x < from).TakeWhile(x => x < to).Count();
    public static bool FailsInTheMiddle(int[] values) => values.TakeWhile(x => 10 / x > 0).Any(x => x > 5);

    // ---- each value once ----
    public static int Different(int[] values) => values.Distinct().Count();
    public static int[] DifferentDigits(List<int> values) => values.Select(x => x % 10).Distinct().ToArray();
    public static bool HasTwice(int[] values) => values.Distinct().Count() < values.Length;
    public static int DifferentWords(string[] words) => words.Distinct().Count();
    public static int SomeDifferent(int[] values, int n) => values.Distinct().Select(x => x ^ 1).Skip(n).Count();

    // ---- the last one, and the only one ----
    public static int LastOne(int[] values) => values.Last();
    public static int LastOfAList(List<int> values) => values.LastOrDefault();
    public static int LastPositive(int[] values) => values.Where(x => x > 0).Last();
    public static int LastAbove(List<int> values, int limit) => values.LastOrDefault(x => x > limit);
    public static int LastDoubled(int[] values) => values.Select(x => x * 2).Last();
    public static int LastOfSome(int[] values, int n) => values.Take(n).Last();
    public static int OnlyOne(int[] values) => values.Single();
    public static int OnlyOneOrZero(List<int> values) => values.SingleOrDefault();
    public static int OnlyPositive(int[] values) => values.Single(x => x > 0);
    public static int OnlyAboveOrZero(List<int> values, int limit) => values.Where(x => x > limit).SingleOrDefault();
    public static bool AnyDoubled(int[] values) => values.Select(x => x * 2).Any();
    public static int LastPrice(List<Deal> offers) => offers.Last().Price;
    public static int LastOpenPrice(List<Deal> offers) => offers.Last(o => o.IsOpen).Price;
    public static int OnlyOpenPrice(Deal[] offers) => offers.Single(o => o.IsOpen).Price;
    public static Line LastLine(Line[] lines, int least) => lines.LastOrDefault(l => l.Count > least);
}

internal enum Rank : byte { None, Low, Middle, High = 200 }

/// <summary>Something to sort, by more than one key.</summary>
internal readonly record struct Entry(int Number, Rank Rank, long Time, bool IsDone);

/// <summary>Queries that put the elements in order.</summary>
internal static class QueriesInOrder
{
    // ---- by themselves ----
    public static int[] Smallest(int[] values) => values.OrderBy(x => x).ToArray();
    public static int[] SmallestOfAList(List<int> values) => values.Order().ToArray();
    public static List<int> Largest(int[] values) => values.OrderDescending().ToList();
    public static uint[] WithoutASign(uint[] values) => values.Order().ToArray();
    public static char[] Letters(char[] values) => values.OrderDescending().ToArray();
    public static int Middle(int[] values) { if (values.Length == 0) return 0; int[] sorted = values.Order().ToArray(); return sorted[sorted.Length / 2]; }
    public static int HowMany(int[] values) => values.Order().Count() + values.OrderBy(x => -x).Count();
    public static bool Any(List<int> values) => values.Order().Any();
    public static int Total(int[] values) => values.Order().Sum();
    public static int LargestOfThem(int[] values) => values.OrderBy(x => x & 7).Max();

    // ---- by a key, where equal ones stay as they stand ----
    public static int[] ByLastDigit(int[] values) => values.OrderBy(x => x % 10).ToArray();
    public static int[] ByLastDigitDown(List<int> values) => values.OrderByDescending(x => x % 10).ToArray();
    public static int[] ByAByte(int[] values) => values.OrderBy(x => (byte)x).ToArray();
    public static int[] ByASignedByte(int[] values) => values.OrderBy(x => (sbyte)x).ToArray();
    public static int[] BadOnesLast(int[] values) => values.OrderBy(x => x < 0).ToArray();
    public static int[] ByAnArgument(int[] values, int by) => values.OrderBy(x => x ^ by).ToArray();
    public static Line[] ByPrice(Line[] lines) => lines.OrderBy(l => l.Price).ToArray();
    public static List<Entry> ByTime(List<Entry> entries) => entries.OrderByDescending(e => e.Time).ToList();
    public static int[] ByRank(Entry[] entries) => entries.OrderByDescending(e => e.Rank).Select(e => e.Number).ToArray();

    // ---- by several ----
    public static Line[] Dearest(Line[] lines, int n) => lines.OrderByDescending(l => l.Price).ThenBy(l => l.Count).Take(n).ToArray();
    public static int[] ByThree(int[] values) => values.OrderBy(x => x & 1).ThenByDescending(x => x & 6).ThenBy(x => x).ToArray();
    public static Entry[] OpenFirst(List<Entry> entries) => entries.OrderBy(e => e.IsDone).ThenByDescending(e => e.Rank).ThenBy(e => e.Time).ToArray();
    public static int[] Twice(int[] values) => values.OrderBy(x => x & 12).OrderByDescending(x => x & 3).ToArray();

    // ---- before and behind other steps ----
    public static int[] BestPositive(int[] values, int n) => values.Where(x => x > 0).OrderByDescending(x => x).Take(n).ToArray();
    public static int Second(int[] values) => values.Distinct().OrderDescending().Skip(1).FirstOrDefault();
    public static int FirstByKey(List<int> values, int by) => values.OrderBy(x => x ^ by).First();
    public static int LastByKey(int[] values) => values.OrderBy(x => x & 7).Last();
    public static int LastOrNone(int[] values) => values.OrderBy(x => x & 7).LastOrDefault(x => x > 2);
    public static int OnlyOne(int[] values) => values.OrderBy(x => x).Single();
    public static int[] Squares(int[] values) => values.Select(x => (long)x * x).OrderBy(x => x).Select(x => (int)(x >> 3)).ToArray();
    public static int SmallOnes(int[] values, int limit) => values.Order().TakeWhile(x => x < limit).Count();
    public static int SumOfThree(int[] values) => values.OrderDescending().Take(3).Sum();
    public static bool AllAbove(int[] values, int limit) => values.Order().All(x => x > limit);
    public static double Mean(int[] values) => values.Order().Skip(1).Average();

    // ---- objects ----
    public static int Cheapest(List<Deal> offers) => offers.OrderBy(o => o.Price).First().Price;
    public static int DearestOpen(Deal[] offers) => offers.Where(o => o.IsOpen).OrderByDescending(o => o.Price).ThenBy(o => o.IsOpen).Select(o => o.Price).FirstOrDefault();
    public static int[] Levels(Meter[] meters) => meters.OrderBy(m => m.Level).Select(m => m.Level).ToArray();
    public static int LowestLevel(List<Meter> meters) => meters.OrderBy(m => m.Level).Min(m => m.Level);

    // ---- when it is walked ----
    public static int Later(List<int> values) { IOrderedEnumerable<int> sorted = values.OrderBy(x => x); values.Add(-5); return sorted.First() + sorted.ThenBy(x => -x).Count(); }
    public static int InEachRound(int[] values, int n) { int sum = 0; for (int i = 0; i < (n & 3); i++) sum += values.OrderBy(x => x ^ i).FirstOrDefault(); return sum; }
    public static int[] ChangesItsCopy(int[] values) { int[] sorted = values.Order().ToArray(); if (sorted.Length > 0) sorted[0] = 7; return values.Order().ToArray(); }

    // ---- the other way round ----
    public static int[] Turned(List<int> values) => values.Where(x => x != 0).Reverse().ToArray();
    public static int[] TurnedTwice(int[] values) => values.Order().Reverse().Skip(1).Reverse().ToArray();
    public static int LastFirst(int[] values) => values.Select(x => x + 1).Reverse().First();

    // ---- without any ----
    public static int[] OfNone() => Array.Empty<int>().Order().ToArray();
    public static bool[] OfNoneDown() => Array.Empty<bool>().OrderByDescending(x => x).ToArray();
    public static int[] OfNoneInPlace() { int[] none = []; Array.Sort(none); return none; }

    // ---- each value once, by a key that is an enum ----
    public static Rank[] Ranks(Entry[] entries) => entries.Select(e => e.Rank).Distinct().OrderDescending().ToArray();
}

/// <summary>The same with keys for which .NET has rules of its own.</summary>
internal static class QueriesInOrderOfReals
{
    public static double[] Numbers(double[] values) => values.Order().ToArray();
    public static double[] NumbersDown(List<double> values) => values.OrderDescending().ToArray();
    public static float[] Short(float[] values) => values.OrderBy(x => x).ToArray();
    public static decimal[] Exact(decimal[] values) => values.OrderBy(x => x).ToArray();
    public static decimal[] ExactDown(List<decimal> values) => values.OrderDescending().ToArray();
    public static double[] ByABit(double[] values) => values.OrderBy(x => x > 1).ThenByDescending(x => x).ToArray();
    public static int[] ByAPart(int[] values) => values.OrderBy(x => x / 7.0).ThenBy(x => x).ToArray();
    public static int[] ByAnExactPart(int[] values) => values.OrderByDescending(x => (decimal)(x % 9)).ToArray();
    public static double Best(double[] values) => values.OrderByDescending(x => x).FirstOrDefault();
    public static double Mean(double[] values) => values.Order().Average();
    public static double MeanOfTurned(List<double> values) => values.Where(x => x < 1).Reverse().Average();
    public static double Total(double[] values) => values.Order().Sum();
    public static decimal MeanOfExact(decimal[] values) => values.OrderDescending().Average();
}

/// <summary>Queries over the characters of a text, and texts that a query makes.</summary>
internal static class QueriesOfTexts
{
    public static bool AllDigits(string s) => s.All(char.IsAsciiDigit);
    public static bool HasLetter(string s) => s.Any(char.IsAsciiLetter);
    public static int HowMany(string s, char c) => s.Count(x => x == c);
    public static int Length(string s) => s.AsEnumerable().Count();
    public static bool HasSome(string s) => s.AsEnumerable().Any();
    public static bool IsNoneAsAQuery(string? s) => s!.AsEnumerable() is null;
    public static int LengthOrNone(string? s) => s?.AsEnumerable().Count() ?? -1;
    public static char FirstOne(string s) => s.First();
    public static char LastOrNone(string s) => s.LastOrDefault();
    public static char OnlyOne(string s) => s.Single(c => c != ' ');
    public static int SumOfDigits(string s) => s.Where(char.IsAsciiDigit).Sum(c => c - '0');
    public static int Largest(string s) => s.Max(c => (int)c);
    public static char LargestLetter(string s) => s.Max();
    public static char SmallestLetter(string s) => s.Where(char.IsAsciiLetter).Min();
    public static bool AllDifferent(string s) => s.Distinct().Count() == s.Length;
    public static char[] Characters(string s) => s.ToArray();
    public static List<char> InAList(string s) => s.ToList();
    public static char[] Sorted(string s) => s.OrderBy(c => c).ToArray();
    public static bool HasPrefix(string s, int n) => s.Take(n).All(c => c == '0');
    public static int After(string s) => s.SkipWhile(c => c == ' ').TakeWhile(c => c != ' ').Count();

    // ---- texts that come out ----
    public static string Digits(string s) => new(s.Where(char.IsAsciiDigit).ToArray());
    public static string Letters(string s) => string.Concat(s.Where(char.IsAsciiLetter));
    public static string Turned(string s) => string.Concat(s.Reverse());
    public static string TurnedArray(string s) => new(s.Reverse().ToArray());
    public static string InOrder(string s) => string.Concat(s.Order());
    public static bool SameLetters(string a, string b) => string.Concat(a.Order()) == string.Concat(b.Order());
    public static bool ReadsTheSame(string s) => s == string.Concat(s.Reverse());
    public static string Without(char[] letters, int n) => string.Concat(letters.Skip(n));
    public static string Raised(string s, int by) => string.Concat(s.Select(c => (char)(c + 100 / by)));

    // ---- without a text ----
    public static int OfPerhapsNone(string? s) => s!.Count(c => c == 'a');
    public static int NoneIsFound(string? s) { try { return s!.Where(c => c > 'a').Count(); } catch (ArgumentNullException) { return -1; } }
    public static int OfNone() { string? none = null; return none!.Count(c => c == 'a'); }
    public static int OfAConstant(int n) => "a1b22".Count(char.IsAsciiDigit) + n;

    // ---- the lambda sees one character after the other ----
    public static int CountsCalls(string s) { int calls = 0; bool all = s.All(c => { calls++; return c != 'b'; }); return all ? calls : -calls; }
    public static int FailsAt(string s) => s.Select(c => 100 / (c - 'a')).Count();
    public static int LaterOn(string s) { IEnumerable<char> some = s.Where(c => c != 'a'); s = "aab"; return some.Count() * 100 + s.Length; }
    public static int InEachRound(string s, int n) { int sum = 0; for (int i = 0; i < (n & 3); i++) sum += s.Count(c => c % 4 == i); return sum; }
    public static int WalkedTwice(string s) { IEnumerable<char> some = s.Where(char.IsAsciiLetterOrDigit); return some.Any() ? some.Count() : -1; }
}

/// <summary>The same with <c>double</c> and <c>decimal</c>, of which the kernel knows only which calculations are made.</summary>
internal static class QueriesOfReals
{
    public static double Added(double[] values) => values.Sum();
    public static double AddedOfAList(List<double> values) => values.Where(x => x > 0).Sum();
    public static decimal AddedExactly(List<decimal> values) => values.Sum();
    public static decimal Largest(decimal[] values) => values.Max();
    public static decimal SmallestLeft(List<decimal> values) => values.Where(x => x > 1).Min();
    public static decimal Worth(List<Line> lines, decimal rate) => lines.Select(l => l.Price * rate).Sum();
    public static double MeanOf(int[] values) => values.Average();
    public static double MeanOfReals(List<double> values) => values.Average();
    public static double MeanOfPositive(double[] values) => values.Where(x => x > 0).Average();
    public static double MeanPrice(List<Line> lines) => lines.Average(l => l.Price);
    public static double MeanOfLongs(int[] values) => values.Select(x => (long)x << 31).Where(x => x > 3).Average();
    public static decimal ExactMean(decimal[] values) => values.Average();
    public static decimal ExactMeanOfHalves(List<decimal> values) => values.Average(x => x / 2);
    public static double Mean(int[] values) => values.Length == 0 ? 0 : values.Sum(x => (double)x) / values.Length;
}

/// <summary>An object with a list that it walks itself, while a lambda may change it.</summary>
internal sealed class Busy
{
    private readonly List<int> _values = [];
    private int[] _table = [1, 2, 3];
    private int _calls;

    public void Add(int value) => _values.Add(value);
    public int Calls => _calls;
    public int CountsItsCalls() => _values.Count(x => { _calls++; return x > _calls; });
    public int ChangesItsOwnList() => _values.Count(x => { _values.Add(x); return x > 0; });
    public int ChangesItsOwnArray() => _table.Count(x => { _table[2] = 9; return x > 3; });
    public int TakesAnotherArray() => _table.Count(x => { _table = [5]; return x > 3; });
    public int ReadsItsOwnList() => _values.Count(x => x == _values.Count);
}

internal sealed class Meter
{
    public int Level { get; private set; }
    public void Up() => Level++;
}

internal static class RefusedQueries
{
    public static int ChangesAnElement(Meter[] meters) { Meter first = meters.First(); first.Up(); return meters[0].Level; }
    public static int ChangesAnElementOfTheCopy(List<Meter> meters) { Meter[] copy = meters.ToArray(); if (copy.Length > 0) copy[0].Up(); return meters.Count(m => m.Level > 0); }
    public static int ChangesEachElement(Meter[] meters) => meters.Count(m => { m.Up(); return m.Level > 3; });
    public static int AfterAnotherParameter(int[] values, int[] others) { IEnumerable<int> positive = values.Where(x => x > 0); values = others; return positive.Count() * 100 + values.Length; }
    public static int? OfMaybe(List<int?> values) => values.Sum();
    private static int Taken(IEnumerable<int> values) => values.Count();
    public static int PlainSum(int[] values) => values.Sum();
    public static long PlainSumOfAList(List<long> values) => values.Sum();
    public static double MeanOfLongs(long[] values) => values.Average();
    public static bool AnySelected(int[] values) => values.Select(x => 1 / x).Any();
    public static int LastLetterThatCanFail(string s) => s.Last(c => 100 / (c - 'a') > 1);
    public static string JoinedWords(List<string> words) => string.Concat(words.Where(w => w != "a"));
    public static int DifferentPrices(decimal[] prices) => prices.Distinct().Count();
    public static bool LargestAnswer(bool[] answers) => answers.Max();
    public static IEnumerable<int> Given(int[] values) => values.Where(x => x > 0);
    public static int HandedOn(int[] values) => Taken(values.Where(x => x > 0));
    public static int WalkedByHand(int[] values) { int sum = 0; foreach (int x in values.Where(x => x > 0)) sum += x; return sum; }
    public static int WithIndex(int[] values) => values.Where((x, i) => x > i).Count();
    public static int CapturesAnArray(int[] values, int[] table) { int n = values.Select(x => table[x & 3]).Count(); table[0] = n; return n; }
    public static double LargestRealOfAList(List<double> values) => values.Max();
    public static int LastThatCanFail(int[] values) => values.Where(x => 100 / x > 3).Last();
    public static int LastThatCounts(int[] values) { int calls = 0; int last = values.Last(x => { calls++; return x > 0; }); return last + calls; }
    public static int PartOfWhatFails(int[] values) => values.Select(x => 100 / x).Skip(1).Sum();
    public static int TwiceAPart(int[] values, int n) => values.Where(x => 100 / x > 3).Skip(n).Take(n).Count();
    public static int DifferentDeals(Deal[] offers) => offers.Distinct().Count();
    public static string[] OrderedTexts(string[] words) => words.OrderBy(w => w).ToArray();
    public static int[] OrderedByWhatFails(int[] values) => values.OrderBy(x => 100 / x).ToArray();
    public static int[] FailsBehindAnOrder(int[] values) => values.OrderBy(x => x).Select(x => 100 / x).ToArray();
    public static int CountsKeys(int[] values) { int calls = 0; int first = values.OrderBy(x => { calls++; return x; }).First(); return first + calls; }
    public static int[] OrderedByAComparer(int[] values, IComparer<int> comparer) => values.OrderBy(x => x, comparer).ToArray();
    public static Line[] OrderedByAStruct((int Id, Line Line)[] lines) => lines.OrderBy(l => l.Id).ThenBy(l => (l.Line.Price, l.Line.Count)).Select(l => l.Line).ToArray();
    public static IEnumerable<int> OrderedAndGiven(int[] values) => values.Order();
    public static int OrderOfAnother(IOrderedEnumerable<int> values) => values.ThenBy(x => -x).First();
    public static int ChangesAfterAnOrder(Meter[] meters) { Meter[] sorted = meters.OrderBy(m => m.Level).ToArray(); if (sorted.Length > 0) sorted[0].Up(); return meters.Length > 0 ? meters[0].Level : 0; }
    public static int ChangesTheLowest(Meter[] meters) { Meter first = meters.OrderBy(m => m.Level).First(); first.Up(); return meters[0].Level; }
    public static double LargestReal(double[] values) => values.Max();
    public static int MadeOutsideOfTheLoop(int[] values, int n) { IEnumerable<int> some = values.Where(x => x > 0); int sum = 0; for (int i = 0; i < n; i++) sum += some.Count(); return sum; }
    public static int EitherOne(int[] values, bool up) { IEnumerable<int> some = up ? values.Where(x => x > 0) : values.Where(x => x < 0); return some.Count(); }
    public static int ChangesItsList(List<int> values) => values.Count(x => { values.Add(x); return x > 0; });
    public static int ChangesItsArray(int[] values) => values.Count(x => { values[0] = 1; return x > 0; });
    public static int Unknown(int[] values, Func<int, bool> test) => values.Count(test);
    // Each lambda gives back what it is given, or nobody needs what it gives. It is called all the same.
    public static int[] OrderedWhileAFieldIsAsked(int[] values) { Caption caption = default; return values.OrderBy(x => { if (caption.Tag is null) throw new InvalidOperationException(); return x; }).ToArray(); }
    public static int[] OrderedAgainWhileAFieldIsAsked(int[] values) { Caption caption = default; return values.OrderBy(x => -x).ThenByDescending(x => { if (caption.Tag is null) throw new InvalidOperationException(); return x; }).ToArray(); }
    public static int[] OrderedWhileAFieldIsRead(int[] values) { Caption caption = default; return values.OrderBy(x => { _ = caption.Tag!.Number; return x; }).ToArray(); }
    public static bool AnyThatIsAsked(Tag[] tags) => tags.Select(Ask).Any();
    private static int Ask(Tag tag) => tag is null ? throw new InvalidOperationException() : 1;
}

internal struct Caption
{
    public Tag Tag;
}

internal sealed record Tag(int Number);

internal sealed class OrderedBeforeItIsWhole
{
    public readonly Tag First;
    public readonly int[] Sorted;

    public OrderedBeforeItIsWhole(int[] values)
    {
        Sorted = values.OrderBy(x => { if (First is null) throw new InvalidOperationException(); return x; }).ToArray();
        First = new Tag(1);
    }
}
