// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;

namespace Diesis.Samples;

/// <summary>Methods of <c>System.Array</c> and <c>List</c> that are loops with a known meaning.</summary>
internal static class ArrayMethods
{
    public static int[] Filled(int n, int value) { var made = new int[n & 15]; Array.Fill(made, value); return made; }
    public static void FillsThat(byte[] values, byte value) { values[0]++; Array.Fill(values, value); }
    public static void FillsAPart(int[] values, int value, int start, int count) => Array.Fill(values, value, start, count);
    public static void FillsNothing(int[] values, int behind) => Array.Fill(values, 1, values.Length + (behind & 1), 0);
    public static void Clears(long[] values) => Array.Clear(values);
    public static int CopiesAPart(int[] from, int start, int place, int count) { var into = new int[5]; into[1] = 7; Array.Copy(from, start, into, place, count); return into[0] ^ into[1] ^ (into[4] << 3); }
    public static int[] CopiesTheBeginning(int[] from, int count) { var into = new int[4]; Array.Copy(from, into, count); return into; }
    public static int[] Window(int[] from, int start, int count) { var into = new int[count & 7]; Array.Copy(from, start, into, 0, count & 7); return into; }
    public static void MovesInside(int[] values, int start, int place, int count) => Array.Copy(values, start, values, place, count);
    public static short[] CopiesTo(short[] values, int place) { var into = new short[6]; values.CopyTo(into, place); return into; }
    public static Money[] OfStructs(Money[] values, int count) { var into = new Money[3]; Array.Copy(values, 0, into, 1, count); return into; }
    public static bool[] FilledTwice(bool[] values, bool last) { Array.Fill(values, true); Array.Fill(values, last); return values.Length == 0 ? [] : [last, !last]; }
    public static void AddsAnArray(List<int> values, int[] more) => values.AddRange(more);
    public static List<int> AddsItself(int n) { var values = new List<int> { n, n + 1 }; values.AddRange(values); return values; }
    public static void AddsNew(List<long> values, int n) { values.AddRange(new long[n & 3]); values.Add(n); }
    public static List<int> AddsToNew(IReadOnlyList<int> values) { var all = new List<int>(); all.AddRange(values); all.AddRange(new List<int>()); return all; }
}

/// <summary>The searches of <c>System.Array</c> and <c>List</c>, elements in the other order, and a part that is cleared. .NET runs them with vector instructions.</summary>
internal static class SearchedArrays
{
    public enum Colour : byte { Red, Green, Blue }

    public static int Finds(int[] values, int x) => Array.IndexOf(values, x);
    public static int FindsTheLast(sbyte[] values, sbyte x) => Array.LastIndexOf(values, x);
    public static int FindsBehind(short[] values, short x, int start) => Array.IndexOf(values, x, start);
    public static int FindsInAPart(byte[] values, byte x, int start, int count) => Array.IndexOf(values, x, start, count);
    public static int FindsAName(string?[] names, string? name) => Array.IndexOf(names, name);
    public static int FindsNull(string?[] names) => Array.IndexOf(names, null);
    public static int FindsAColour(Colour[] colours, Colour colour) => Array.IndexOf(colours, colour);
    public static bool FindsOneOfMany(ulong[] values, ulong x) { values[0]++; return Array.IndexOf(values, x) >= 0 && Array.IndexOf(values, x, 1) < 0; }
    public static int FindsOr(char[] letters, char letter, int start) { try { return Array.IndexOf(letters, letter, start); } catch (ArgumentOutOfRangeException) { return -2; } }
    public static int InAList(List<int> values, int x) => values.IndexOf(x) - values.LastIndexOf(x);
    public static bool IsInAList(List<string?> names, string? name) => names.Contains(name);
    public static void AddsIfNew(List<long> values, long x) { if (!values.Contains(x)) values.Add(x); }
    public static bool IsFlag(List<bool> flags, bool flag) => flags.Contains(flag);

    public static void Turns(int[] values) => Array.Reverse(values);
    public static void TurnsAPart(short[] values, int start, int count) => Array.Reverse(values, start, count);
    public static void TurnsTwice(byte[] values) { Array.Reverse(values); Array.Reverse(values); }
    public static void TurnsNames(string?[] names) => Array.Reverse(names);
    public static void TurnsStructs(Money[] values) => Array.Reverse(values);
    public static void TurnsASpan(Span<int> values) { values.Reverse(); if (values.Length > 0) values[0]++; }
    public static List<int> TurnsAList(List<int> values) { values.Reverse(); values.Add(values.Count); return values; }
    public static int[] Turned(int[] values) { var turned = new int[values.Length]; Array.Copy(values, turned, values.Length); Array.Reverse(turned); return turned; }

    public static void Sorts(int[] values) => Array.Sort(values);
    public static uint[] SortsWithoutASign(uint[] values) { Array.Sort(values); return values; }
    public static List<short> SortsAList(List<short> values) { values.Sort(); values.Add(1); return values; }
    public static int MiddleOf(int[] values) { if (values.Length == 0) return 0; var copy = new int[values.Length]; Array.Copy(values, copy, values.Length); Array.Sort(copy); return copy[copy.Length / 2]; }
    public static void SortsLetters(char[] values) => values.AsSpan().Sort();
    public static void SortsAnswers(bool[] values) => Array.Sort(values);
    public static void SortsWide(Int128[] values) => Array.Sort(values);
    public static void SortsWideWithoutASign(UInt128[] values) => values.AsSpan().Sort();

    public static void ClearsAPart(int[] values, int start, int count) => Array.Clear(values, start, count);
    public static void ClearsAll(long[] values) => Array.Clear(values, 0, values.Length);
    public static void ClearsTheEnd(byte[] values, int start) { if ((uint)start < (uint)values.Length) Array.Clear(values, start, values.Length - start); }
    public static int ClearsOr(bool[] values, int start, int count) { try { Array.Clear(values, start, count); return 0; } catch (IndexOutOfRangeException) { return -1; } }
    public static void ClearsStructs(Money[] values, int start) => Array.Clear(values, start, 1);
}

/// <summary>The same with <c>double</c>, and the calculations of which a model only says that they are made.</summary>
internal static class SortedNumbers
{
    public static double Median(double[] values) { if (values.Length == 0) return double.NaN; var copy = new double[values.Length]; Array.Copy(values, copy, values.Length); Array.Sort(copy); return copy[copy.Length / 2]; }
    public static void InPlace(double[] values) => Array.Sort(values);
    public static void InASpan(double[] values) => values.AsSpan().Sort();
    public static float SmallestOfASpan(float[] values) { if (values.Length == 0) return 0; values.AsSpan().Sort(); return values[0]; }
    public static double SmallestOf(List<double> values, double other) { values.Add(other); values.Sort(); return values[0]; }
    public static double[] NoNumbers(int n) { var made = new double[n & 7]; Array.Fill(made, double.NaN); return made; }
    public static double Waves(double a, double b) => Math.Sin(a) + Math.Cos(b) * Math.Tan(a) - Math.Atan2(a, b);
    public static double Back(double a, double b) => Math.Asin(a) + Math.Acos(b) + Math.Atan(a) + Math.Cbrt(b);
    public static double Curves(double a, double b) => Math.Sinh(a) - Math.Cosh(b) + Math.Tanh(a) * Math.Log2(b) + double.Sin(a);
}

internal static class RefusedArrayMethods
{
    public static long[] ToLonger(int[] values) { var into = new long[values.Length]; Array.Copy(values, into, values.Length); return into; }
    public static uint[] ToOtherSign(int[] values) { var into = new uint[values.Length]; Array.Copy(values, into, values.Length); return into; }
    public static void OfRows(int[][] rows, int[][] into) => Array.Copy(rows, into, rows.Length);
    public static void ByAName(string[] values) => Array.Sort(values);
    public static void WithLongNumbers(int[] values, long count) { var into = new int[5]; Array.Copy(values, into, count); }
    public static void SortsDecimals(decimal[] values) => Array.Sort(values);
    public static void SortsDecimalsInASpan(decimal[] values) => values.AsSpan().Sort();
    public static void IntoTheCallers(int[] from, int[] into) => Array.Copy(from, into, from.Length);
    public static void AddsRows(List<int[]> rows, List<int[]> more) => rows.AddRange(more);
    public static void AddsSacks(List<Sack> sacks, List<Sack> more) => sacks.AddRange(more);
    public static int FindsARow(int[][] rows, int[] row) => Array.IndexOf(rows, row);
    public static int FindsMoney(Money[] values, Money x) => Array.IndexOf(values, x);
    public static int FindsANumber(double[] values, double x) => Array.IndexOf(values, x);
    public static int FindsAnObject(int[] values, object x) => Array.IndexOf(values, x);
    public static int FindsTheLastBefore(int[] values, int x, int start) => Array.LastIndexOf(values, x, start);
    public static void TurnsRows(int[][] rows) => Array.Reverse(rows);
    public static void TurnsAListOfRows(List<int[]> rows) => rows.Reverse();
    public static void ClearsRows(int[][] rows) => Array.Clear(rows, 0, 1);
    public static void TurnsASlice(Span<int> values) => values[1..].Reverse();
    public static bool HasASack(List<Sack> sacks, Sack sack) => sacks.Contains(sack);
    public static int WhileWalking(List<int> values) { int sum = 0; foreach (int x in values) { sum += x; values.Reverse(); } return sum; }
}
