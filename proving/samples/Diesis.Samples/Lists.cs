// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;

namespace Diesis.Samples;

/// <summary>A place on a map. Nothing can change it once it is made.</summary>
internal sealed record Spot(int Across, int Down)
{
    public short Height { get; init; }

    public int Steps => Math.Abs(Across % 1000) + Math.Abs(Down % 1000);
    public Spot Higher(short by) => this with { Height = (short)(Height + by) };
    public Spot Itself() => this;
}

/// <summary>Two of these, and a number that may not be there.</summary>
internal sealed class Way(Spot from, Spot to, int? toll)
{
    public Spot From { get; } = from;
    public Spot To { get; } = to;
    public int? Toll { get; } = toll;

    public bool IsLevel() => From.Height == To.Height;
    public int Cost() => (Toll ?? 1) + To.Steps - From.Steps;
    public Way Back() => new(To, From, Toll);
}

/// <summary>Methods that read lists, and that make them.</summary>
internal static class Lists
{
    public static int Sum(IReadOnlyList<int> values) { int sum = 0; foreach (int value in values) sum += value; return sum; }
    public static int SumByIndex(IReadOnlyList<int> values) { int sum = 0; for (int i = 0; i < values.Count; i++) sum += values[i]; return sum; }
    public static int SumOfList(List<int> values) { int sum = 0; foreach (int value in values) { if (value == 7) continue; sum += value; } return sum; }
    public static long SumOfAny(IEnumerable<short> values) { long sum = 0; foreach (short value in values) sum -= value; return sum; }
    public static int CountOnly(IReadOnlyCollection<byte> values) => values.Count;
    public static int At(IReadOnlyList<int> values, int index) => values[index];
    public static int AtInList(List<int> values, int index) => values[index];
    public static int FirstLarge(IReadOnlyList<int> values) { foreach (int value in values) if (value > 100) return value; return -1; }
    public static int FirstLargeOrBreak(IReadOnlyList<int> values) { int found = -1; foreach (int value in values) { if (value > 100) { found = value; break; } } return found; }
    public static int Pairs(IReadOnlyList<int> values) { int pairs = 0; foreach (int a in values) foreach (int b in values) if (a < b) pairs++; return pairs; }
    public static int Twice(List<int> values) { int sum = 0; foreach (int a in values) sum += a; foreach (int a in values) sum ^= a; return sum; }
    public static int WithIndex(IReadOnlyList<int> values) { int last = -1; int i = 0; foreach (int a in values) { if (a == 0) last = i; i++; } return last; }
    public static void Append(List<int> values, int value) => values.Add(value);
    public static void AppendTwice(List<int> values, int value) { values.Add(value); values.Add(values.Count); }
    public static void Put(List<int> values, int index, int value) => values[index] = value;
    public static void Empty(List<long> values) { if (values.Count > 1) values.Clear(); }
    public static List<int> UpTo(int count) { var made = new List<int>(); for (int i = 0; i < (count & 7); i++) made.Add(i * i); return made; }
    public static List<short> Room(int capacity) => new(Math.Min(capacity, 100));
    public static int[] Doubled(IReadOnlyList<int> values) { var made = new List<int>(values.Count); foreach (int value in values) made.Add(value * 2); return made.ToArray(); }
    public static List<int> Copy(IReadOnlyList<int> values) { var made = new List<int>(values); made.Add(1); return made; }
    public static void AddAll(int[] from, List<int> into) { foreach (int value in from) into.Add(value); }
    public static int AddBoth(List<int> into, List<uint> other, int[] from) { into.Add(1); other.Add(2); from[0]++; return into.Count + other.Count; }
    public static int SumOfRow(int[][] rows, int row) { int[] one = rows[row]; int sum = 0; foreach (int value in one) sum += value; return sum; }
    public static bool IsSubset(List<int[]> sets, uint part, uint whole)
    {
        if (part == whole) return true;
        int[] some = sets[(int)part], all = sets[(int)whole];
        for (int i = 0; i < some.Length; i++)
        {
            bool found = false;
            for (int j = 0; j < all.Length; j++) if (all[j] == some[i]) { found = true; break; }
            if (!found) return false;
        }
        return true;
    }
    public static int SumOfRows(IReadOnlyList<int[]> rows) { int sum = 0; foreach (int[] row in rows) foreach (int value in row) sum += value; return sum; }
    public static int Balance(IReadOnlyList<int> values) { int depth = 0; foreach (int value in values) { depth += checked(value + 1); if (depth < 0) throw new InvalidOperationException("below"); } return depth; }

    public static int Highest(IReadOnlyList<Spot> spots) { int highest = short.MinValue; foreach (Spot spot in spots) if (spot.Height > highest) highest = spot.Height; return highest; }
    public static int WayLength(Spot[] spots) { int length = 0; for (int i = 1; i < spots.Length; i++) length += Math.Abs(spots[i].Across - spots[i - 1].Across); return length; }
    public static List<Spot> Higher(List<Spot> spots, short by) { var made = new List<Spot>(); foreach (Spot spot in spots) { if (spot.Height > 0) made.Add(spot.Higher(by)); else made.Add(new Spot(spot.Down, spot.Across)); } return made; }
    public static Spot Pick(bool first, Spot a, Spot b) => first ? a : b;
    public static Spot New(int x, bool high) => high ? new Spot(x, 1) { Height = 5 } : new Spot(1, x);
    public static int Same(Spot spot) { Spot other = spot; other = other.Itself().Higher(1); return other.Height - spot.Height; }
    public static int Cheapest(IReadOnlyList<Way> ways) { int least = int.MaxValue; foreach (Way way in ways) { int cost = way.Cost(); if (cost < least) least = cost; } return least; }
    public static int NoSpot(int x) { Spot? spot = x > 0 ? new Spot(x, 2) : null; return spot is null ? 0 : spot.Across; }
    public static bool Known(Spot spot) { ArgumentNullException.ThrowIfNull(spot); return spot.Height != 0; }
}

/// <summary>A number of things of one type, of which the last is known.</summary>
internal struct Tally<T>
{
    public int Count;
    public T Last;

    public void Add(T value) { Count++; Last = value; }
    public readonly T LastOr(T other) => Count > 0 ? Last : other;
}

/// <summary>A few things in an array.</summary>
internal sealed class Stack<T>(int room) where T : struct
{
    private readonly T[] _items = new T[room & 15];
    private int _count;

    public int Count => _count;
    public bool TryPush(T item) { if (_count >= _items.Length) return false; _items[_count++] = item; return true; }
    public T Pop() { if (_count == 0) throw new InvalidOperationException("empty"); return _items[--_count]; }
}

internal static class Either
{
    public static T Of<T>(bool first, T a, T b) => first ? a : b;
}

/// <summary>Generic code with type arguments, <c>int?</c> and pairs.</summary>
internal static class Generics
{
    public static int EitherOf(int x, short y) => Either.Of(x > 3, x, y) + Either.Of(y > 3, y, (short)4);
    public static long Tallied(long x, int n) { Tally<long> tally = default; for (int i = 0; i < (n & 3); i++) tally.Add(x + i); return tally.LastOr(-1); }
    public static bool TalliedBool(bool x) { Tally<bool> tally = default; tally.Add(!x); return tally.LastOr(true); }
    public static int PushAndPop(int x, int room) { var stack = new Stack<int>(room); stack.TryPush(x); return stack.TryPush(x + 1) ? stack.Pop() - stack.Count : stack.Pop(); }
    public static long PopOf(Stack<long> stack) => stack.Pop();
    public static int? Half(int x) => x % 2 == 0 ? x / 2 : null;
    public static int HalfOr(int x, int other) => Half(x) ?? other;
    public static int Value(int? x) => x!.Value;
    public static bool Less(int? a, int? b) => a < b;
    public static int? Sum(int? a, int? b) => a + b;
    public static (int Low, int High) Sorted(int a, int b) => a <= b ? (a, b) : (b, a);
    public static int Spread(int a, int b) { (int low, int high) = Sorted(a, b); return high - low; }
    public static long Later(DayOfWeek? day, (byte, long) other) => day is DayOfWeek.Friday or null ? other.Item2 : other.Item1;
}

/// <summary>An object that can change, as many of them stand in a list.</summary>
internal sealed class Account(int number)
{
    public int Number { get; } = number;
    public long Balance { get; set; }
    public int[] Last { get; } = new int[2];

    public long Double() => Balance * 2;
    public void Pay(int amount) { Balance += amount; Last[0] = Last[1]; Last[1] = amount; }
}

/// <summary>Two numbers that are compared as one value.</summary>
internal readonly record struct Cell(int Row, byte Column, bool IsOpen);

/// <summary>Methods that read objects in arrays and lists, and compare.</summary>
internal static class Accounts
{
    public static long Total(IReadOnlyList<Account> accounts) { long total = 0; foreach (Account account in accounts) total += account.Balance; return total; }
    public static long TotalOfArray(Account[] accounts) { long total = 0; for (int i = accounts.Length - 1; i >= 0; i--) total = total * 3 + accounts[i].Double(); return total; }
    public static int Find(List<Account> accounts, int number) { for (int i = 0; i < accounts.Count; i++) if (accounts[i].Number == number) return i; return -1; }
    public static long LastOf(Account[] accounts, int index) { Account account = accounts[index]; return account.Last[1] + account.Balance; }
    public static int Longest(List<int[]> rows) { int longest = 0; foreach (int[] row in rows) longest = Math.Max(longest, row.Length); return longest; }
    public static int Deep(int[][] rows, int i, int j) => rows[i][j] + rows[0].Length;
    public static long PayAll(Account into, short[] amounts) { foreach (short amount in amounts) into.Pay(amount); return into.Double(); }

    public static Account First(Account[] accounts) => accounts[0];
    public static int[] LastRow(Account account) => account.Last;
    public static int AfterPaying(Account account) { int[] last = account.Last; account.Pay(5); last[0]++; return account.Last[0] + account.Last[1]; }

    public static bool SameCell(Cell a, Cell b) => a == b;
    public static bool Moved(Cell a, int row) => a != a with { Row = row };
    public static int Larger(int a, int b) => Ordered.Larger(a, b);
    public static long LargerLong(long a, long b) => Ordered.Larger(a, b) - 1;
    public static bool IsOneOf(short a, short b, short c) => Ordered.IsOneOf(a, b, c);
}

internal static class Ordered
{
    public static T Larger<T>(T a, T b) where T : IComparable<T> => a.CompareTo(b) >= 0 ? a : b;
    public static bool IsOneOf<T>(T a, T b, T c) where T : struct, IEquatable<T> => a.Equals(b) || a.Equals(c);
}

/// <summary>What is refused although each part of it has a model.</summary>
internal static class RefusedLists
{
    public static void PayOne(Account[] accounts, int index) => accounts[index].Pay(1);
    public static void SetOne(IReadOnlyList<Account> accounts) { foreach (Account account in accounts) account.Balance = 0; }
    public static long OneOfThem(IReadOnlyList<Account> accounts, Account into) { long total = 0; foreach (Account account in accounts) total += into.Balance = account.Balance + 1; return total; }
    public static void Keep(List<Account> accounts, Account account) => accounts.Add(account);
    public static List<int>.Enumerator GivesEnumerator(List<int> values) => values.GetEnumerator();
    public static void ReplacesARow(List<int[]> rows) => rows[0] = new int[1];
    public static bool IsFirstThere(Account[] accounts) => accounts[0] != null;
    public static int WhileGoing(List<int> values) { int sum = 0; foreach (int value in values) { sum += value; if (sum > 3) values.Add(1); } return sum; }
    public static void Twins(List<int> from, List<int> into) { foreach (int value in from) into.Add(value); }
    public static void TwinOfRows(List<int[]> rows, int[] into) => into[0] = rows.Count;
    public static void TwinOfArray(IReadOnlyList<int> from, int[] into) { for (int i = 0; i < from.Count; i++) into[i] = from[i]; }
    public static void Sorted(List<decimal> values) => values.Sort();
    public static bool SameSpot(Spot a, Spot b) => ReferenceEquals(a, b);
    public static Spot[] Room(int count) => new Spot[count];
    public static int Caught(int[] values) { try { return Last(values); } finally { values[0] = 1; } }
    private static int Last(int[] values) => values[^1];
}
