// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Globalization;
using System.IO;
using System.Linq;
using System.Numerics;
using System.Runtime.CompilerServices;

namespace Diesis.Samples;

/// <summary>An exception whose message is made of a text.</summary>
public class NoNameException(string name) : Exception("no name " + name);

/// <summary>An exception whose message is made of a number.</summary>
public class NoRowException(int row) : Exception($"no row {row}");

/// <summary>An exception that only keeps a text.</summary>
public class NoPlaceException(string place) : Exception("no place")
{
    /// <summary>The place.</summary>
    public string Place { get; } = place;
}

/// <summary>An exception whose message has the text 32 times. Those that are made of it have it 32 times more each.</summary>
public class RepeatsOnceException(string text) : Exception($"{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}");

/// <inheritdoc />
public class RepeatsTwiceException(string text) : RepeatsOnceException($"{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}");

/// <inheritdoc />
public class RepeatsThreeTimesException(string text) : RepeatsTwiceException($"{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}");

/// <inheritdoc />
public class RepeatsFourTimesException(string text) : RepeatsThreeTimesException($"{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}");

/// <inheritdoc />
public class RepeatsFiveTimesException(string text) : RepeatsFourTimesException($"{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}");

/// <inheritdoc />
public class RepeatsSixTimesException(string text) : RepeatsFiveTimesException($"{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}{text}");

/// <summary>Texts of 2,048 characters that stand in the code.</summary>
internal static class LongLines
{
    private const string Of256 = "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef";
    public const string Small = Of256 + Of256 + Of256 + Of256 + Of256 + Of256 + Of256 + Of256;
    public const string Other = "x" + Small;
    public static readonly string Kept = Small;
    public static readonly string Short = "few";
}

/// <summary>Three that can be set together, with about 1,100 characters in all.</summary>
[Flags]
internal enum LongNames
{
    OneAndSomeMoreWordsThatNobodyReadsSomeMoreWordsThatNobodyReadsSomeMoreWordsThatNobodyReadsSomeMoreWordsThatNobodyReadsSomeMoreWordsThatNobodyReadsSomeMoreWordsThatNobodyReadsSomeMoreWordsThatNobodyReadsSomeMoreWordsThatNobodyReadsSomeMoreWordsThatNobodyReadsSomeMoreWordsThatNobodyReadsSomeMoreWordsThatNobodyReadsSomeMoreWordsThatNobodyReadsSomeMoreWordsThatNobodyReads = 1,
    TwoAndSomeMoreWordsThatNobodyReadsSomeMoreWordsThatNobodyReadsSomeMoreWordsThatNobodyReadsSomeMoreWordsThatNobodyReadsSomeMoreWordsThatNobodyReadsSomeMoreWordsThatNobodyReadsSomeMoreWordsThatNobodyReadsSomeMoreWordsThatNobodyReadsSomeMoreWordsThatNobodyReadsSomeMoreWordsThatNobodyReadsSomeMoreWordsThatNobodyReadsSomeMoreWordsThatNobodyReadsSomeMoreWordsThatNobodyReads = 2,
    FourAndSomeMoreWordsThatNobodyReadsSomeMoreWordsThatNobodyReadsSomeMoreWordsThatNobodyReadsSomeMoreWordsThatNobodyReadsSomeMoreWordsThatNobodyReadsSomeMoreWordsThatNobodyReadsSomeMoreWordsThatNobodyReadsSomeMoreWordsThatNobodyReadsSomeMoreWordsThatNobodyReadsSomeMoreWordsThatNobodyReadsSomeMoreWordsThatNobodyReadsSomeMoreWordsThatNobodyReadsSomeMoreWordsThatNobodyReads = 4,
}

/// <summary>An exception that repeats a text 1,024 times, which a static field has.</summary>
public class RepeatsAKeptTextException : Exception
{
    /// <summary>Makes one.</summary>
    public RepeatsAKeptTextException() : base("x")
    {
        string line = LongLines.Kept;
        line = line + line + line + line;
        line = line + line + line + line;
        line = line + line + line + line;
        line = line + line + line + line;
        Line = line + line + line + line;
    }

    /// <summary>The text.</summary>
    public string Line { get; }
}

/// <summary>The same with a text out of a field that it has just written.</summary>
public class RepeatsItsFieldException : Exception
{
    private readonly string line;

    /// <summary>Makes one.</summary>
    public RepeatsItsFieldException() : base("x")
    {
        line = LongLines.Small;
        string all = line;
        all = all + all + all + all;
        all = all + all + all + all;
        all = all + all + all + all;
        all = all + all + all + all;
        line = all + all + all + all;
    }

    /// <summary>The text.</summary>
    public string Line => line;
}

/// <summary>The same with one of two texts.</summary>
public class RepeatsOneOfTwoException : Exception
{
    /// <summary>Makes one.</summary>
    public RepeatsOneOfTwoException(bool isSmall) : base("x")
    {
        string line = isSmall ? LongLines.Small : LongLines.Other;
        line = line + line + line + line;
        line = line + line + line + line;
        line = line + line + line + line;
        line = line + line + line + line;
        Line = line + line + line + line;
    }

    /// <summary>The text.</summary>
    public string Line { get; }
}

/// <summary>The same with a text that one constructor gives to another.</summary>
public class RepeatsWhatItIsGivenException : Exception
{
    /// <summary>Makes one.</summary>
    public RepeatsWhatItIsGivenException() : this(LongLines.Small) { }

    private RepeatsWhatItIsGivenException(string line) : base("x")
    {
        string all = line + line + line + line;
        all = all + all + all + all;
        all = all + all + all + all;
        all = all + all + all + all;
        Line = all + all + all + all;
    }

    /// <summary>The text.</summary>
    public string Line { get; }
}

/// <summary>An exception that puts half a million characters into an interpolated text three times, and never asks for it.</summary>
public class NeverFinishesException : Exception
{
    /// <summary>Makes one.</summary>
    public NeverFinishesException() : base("x")
    {
        string line = LongLines.Small;
        line = line + line + line + line;
        line = line + line + line + line;
        line = line + line + line + line;
        line = line + line + line + line;
        var text = new DefaultInterpolatedStringHandler(0, 0);
        text.AppendFormatted(line);
        text.AppendFormatted(line);
        text.AppendFormatted(line);
    }
}

/// <summary>An exception that writes a number as the names of an enum 512 times. As a number it would be short.</summary>
public class RepeatsLongNamesException : Exception
{
    /// <summary>Makes one.</summary>
    public RepeatsLongNamesException(int which) : base("x")
    {
        string all = $"{(LongNames)which}";
        all = all + all + all + all;
        all = all + all + all + all;
        all = all + all + all + all;
        all = all + all + all + all;
        Names = all + all;
    }

    /// <summary>The names.</summary>
    public string Names { get; }
}

/// <summary>A text and a number.</summary>
internal struct NamedRow
{
    public string Name;
    public int Row;
}

/// <summary>An object with a memory in it. What the memory shows can be anywhere.</summary>
internal sealed class KeepsAMemory(ReadOnlyMemory<byte> bytes)
{
    public readonly ReadOnlyMemory<byte> Bytes = bytes;
}

/// <summary>An object with an array in it.</summary>
internal sealed class KeepsRows(int[] rows)
{
    public readonly int[] Rows = rows;
}

/// <summary>Two numbers.</summary>
internal struct RowAndPart
{
    public int First;
    public int Second;
}

/// <summary>An exception with short texts from everywhere: a static field, one of two, and one that is given to another constructor.</summary>
public class SaysShortThingsException : Exception
{
    /// <summary>Makes one.</summary>
    public SaysShortThingsException(bool isOpen) : this(isOpen ? "open" : "closed", 5) { }

    private SaysShortThingsException(string state, int row) : base(LongLines.Short + state + $" in {row}" + string.Format(CultureInfo.InvariantCulture, " of {0}", row)) { }
}

/// <summary>A method whose result has no model of its own, since it says something else in each culture.</summary>
internal static class ShortTexts
{
    public static string Numbered(int row) => $"row {row}";
}

/// <summary>Methods that make texts, arrays and lists in a <c>try</c>. .NET has a limit for the length of each, and a method that catches the end of the memory goes on when it is reached. A model knows nothing of that.</summary>
internal static class EndsOfMemory
{
    private static string Both(string a, string b) => a + b;
    private static string Tail(string a) => a.Substring(1);
    private static int Three() => new int[3].Length;

    // ---- a catch for another exception, or none -------------------------------------------

    public static int JoinsWhereAnotherIsCaught(string a, string b, int by)
    {
        try { return (a + b).Length / by; }
        catch (DivideByZeroException) { return -1; }
    }

    public static int JoinsPathsWhereAnotherIsCaught(string a, string b, int by)
    {
        try { return Path.Combine(a, b).Length / by; }
        catch (DivideByZeroException) { return -1; }
    }

    public static int CallsWhereAnotherIsCaught(string a, string b, int by)
    {
        try { return Both(a, b).Length / by; }
        catch (DivideByZeroException) { return -1; }
    }

    public static int JoinsBeforeTheEnd(string a, string b, int by)
    {
        int length = 1;
        try { length = (a + b).Length / by; }
        finally { length++; }
        return length;
    }

    public static int JoinsInTheHandler(string a, string b, int by)
    {
        try { return 10 / by; }
        catch (Exception) { return (a + b).Length; }
    }

    public static int JoinsBeforeIt(string a, string b, int by)
    {
        string both = a + b;
        try { return both.Length / by; }
        catch (Exception) { return -1; }
    }

    // ---- what is no longer than something that is there, or short -------------------------

    public static int TakesAPart(string a, int from)
    {
        try { return a.Substring(from).Length; }
        catch (Exception) { return -1; }
    }

    public static int TakesAPartOfASum(string a, string b, int from)
    {
        string both = a + b;
        try { return both.Substring(from).Length; }
        catch (Exception) { return -1; }
    }

    public static int TakesMorePartsOfASum(string a, string b)
    {
        string both = a + b + "x";
        try { return both.Remove(0, 1).Length + both.ToCharArray().Length + both.AsSpan(1).ToArray().Length + both.Order().ToArray().Length; }
        catch (Exception) { return -1; }
    }

    public static int CopiesAndSortsAList(int a, int by)
    {
        var list = new List<int>();
        for (int i = 0; i < (a & 15); i++) list.Add(a - i);
        list.Add(3);
        try
        {
            list.Sort();
            list.Reverse();
            return list.ToArray().Length / by;
        }
        catch (Exception) { return -1; }
    }

    public static int TakesTheBytesOf(int a, int by)
    {
        BigInteger number = a;
        number *= number;
        try { return number.ToByteArray().Length / by; }
        catch (Exception) { return -1; }
    }

    public static int TakesASpanOfIt(string a, int by)
    {
        try { return a.AsSpan().ToString().Length / by; }
        catch (Exception) { return -1; }
    }

    public static int CallsForAPart(string a, int by)
    {
        try { return Tail(a + "x").Length / by; }
        catch (DivideByZeroException) { return -1; }
    }

    public static int CallsForAPartOfIt(string a, int by)
    {
        if (a is null || a.Length == 0) return 0;
        try { return 10 / by; }
        catch (DivideByZeroException) { return Tail(a).Length; }
    }

    public static int TakesShortOnes(bool first, int by)
    {
        try { return ((first ? "a" : "bcd") + "e").Length / by; }
        catch (Exception) { return -1; }
    }

    public static int MakesAShortOne(char c, int by)
    {
        try { return new string(c, 5).Length / by; }
        catch (Exception) { return -1; }
    }

    public static int CallsForAShortArray(int by)
    {
        try { return Three() / by; }
        catch (Exception) { return -1; }
    }

    public static int FillsAShortList(int a, int by)
    {
        try
        {
            var list = new List<int> { a, 5 };
            list.Add(by);
            return list[0] / list[2];
        }
        catch (Exception) { return -1; }
    }

    public static int MakesSmallDictionaries(int key, int by)
    {
        try
        {
            var names = new Dictionary<string, int>(4, StringComparer.Ordinal);
            var numbers = new Dictionary<int, int>(4, null) { [key] = by };
            return (names.ContainsKey("a") ? 1 : 2) / numbers[key];
        }
        catch (Exception) { return -1; }
    }

    public static int MakesAListOfASize(int a, int by)
    {
        try { return new List<int>(8) { a }[0] / by; }
        catch (Exception) { return -1; }
    }

    public static int MakesAListOfAnySize(int size, int by)
    {
        try { return new List<int>(size).Count / by; }
        catch (DivideByZeroException) { return -1; }
    }

    public static int SortsAndTurns(int a, int by)
    {
        try
        {
            var list = new List<int> { a, by, 3 };
            list.Sort();
            list.Reverse();
            list[0] = 7;
            list.Clear();
            return list.Count / by;
        }
        catch (Exception) { return -1; }
    }

    public static int TakesTheArrayOfAnArray(int[] rows, int from)
    {
        try { return rows.AsSpan().ToArray().Length + rows.AsSpan(from).ToArray().Length + rows.AsMemory(1).ToArray().Length + rows.AsMemory().Span.ToArray().Length; }
        catch (Exception) { return -1; }
    }

    public static int TakesTheArrayOfAText(string a, int from)
    {
        try { return a.AsSpan(from).ToArray().Length + a.AsSpan()[from..].ToArray().Length; }
        catch (Exception) { return -1; }
    }

    public static int TakesTheArrayOfAMemory(int[] rows, int from)
    {
        ReadOnlyMemory<int> memory = rows;
        try { return memory[from..].ToArray().Length + memory.Span[from..].ToArray().Length; }
        catch (Exception) { return -1; }
    }

    public static int TakesTheArrayOfAField(KeepsRows kept, int from)
    {
        try { return kept.Rows.AsSpan(from).ToArray().Length + kept.Rows.AsMemory().ToArray().Length; }
        catch (Exception) { return -1; }
    }

    public static int TakesTheArrayOfAnElement(int[][] all, int at)
    {
        try { return all[at].AsSpan(1).ToArray().Length + all[at].AsMemory().ToArray().Length; }
        catch (Exception) { return -1; }
    }

    // ---- messages that are made of short texts and numbers --------------------------------

    public static int SaysANumber(int row)
    {
        try { throw new ArgumentException($"row {row} of " + row); }
        catch (ArgumentException) { return 1; }
        catch (Exception) { return 2; }
    }

    public static int SaysOneOfTwo(int row)
    {
        string what = row > 5 ? "many" : $"{row}";
        try { throw new ArgumentException("row " + what); }
        catch (ArgumentException) { return 1; }
        catch (Exception) { return 2; }
    }

    public static int SaysWhatIsGivenBack(int row)
    {
        try { throw new ArgumentException(ShortTexts.Numbered(row) + ShortTexts.Numbered(row + 1)); }
        catch (ArgumentException) { return 1; }
        catch (Exception) { return 2; }
    }

    public static int ThrowsWithANumber(int row)
    {
        try { throw new NoRowException(row); }
        catch (NoRowException) { return 1; }
        catch (Exception) { return 2; }
    }

    public static int ThrowsWithAShortText(int row)
    {
        try { throw new NoNameException(row > 5 ? "many" : "few"); }
        catch (NoNameException) { return 1; }
        catch (Exception) { return 2; }
    }

    public static int ThrowsWithAPlace(string place)
    {
        try { throw new NoPlaceException(place); }
        catch (NoPlaceException) { return 1; }
        catch (Exception) { return 2; }
    }

    public static int SaysItTwice(int row)
    {
        string text = $"row {row}";
        try { throw new ArgumentException(text + text + $" {text}"); }
        catch (ArgumentException) { return 1; }
        catch (Exception) { return 2; }
    }

    public static int SaysManyNumbers(int row)
    {
        try { throw new ArgumentException($"rows {row} {row + 1} {row + 2} {row + 3} {row + 4} {row + 5} {row + 6} {row + 7} {row + 8} {row + 9} {row + 10}" + row.ToString(CultureInfo.InvariantCulture)); }
        catch (ArgumentException) { return 1; }
        catch (Exception) { return 2; }
    }

    public static int SaysOneInRounds(int rows)
    {
        try
        {
            for (int i = 0; i < (rows & 15); i++)
                if (i * 3 > 20) throw new ArgumentException($"row {i} of {rows}");
            return 0;
        }
        catch (ArgumentException) { return 1; }
        catch (Exception) { return 2; }
    }

    public static int ThrowsWithATextManyTimes(int row)
    {
        try { throw new RepeatsOnceException(row > 5 ? "many" : "few"); }
        catch (RepeatsOnceException) { return 1; }
        catch (Exception) { return 2; }
    }

    public static int SaysADay(int row)
    {
        var day = (DayOfWeek)row;
        DayOfWeek? perhaps = row > 3 ? day : null;
        try { throw new ArgumentException($"closed on {day}, {day,12} and " + day + " or " + perhaps); }
        catch (ArgumentException) { return 1; }
        catch (Exception) { return 2; }
    }

    public static int SaysAPrice(int cents)
    {
        double price = cents / 100.0;
        decimal exact = cents;
        try { throw new ArgumentException($"{price:N2} or {exact:C}, " + price.ToString("E5", CultureInfo.InvariantCulture)); }
        catch (ArgumentException) { return 1; }
        catch (Exception) { return 2; }
    }

    public static int SaysItInAFormat(int row)
    {
        try { throw new ArgumentException(string.Format(CultureInfo.InvariantCulture, "row {0} of {1}, {0,8}", row, row > 5)); }
        catch (ArgumentException) { return 1; }
        catch (Exception) { return 2; }
    }

    public static int SaysWhatIsInAFile(int row)
    {
        try { if (row < 0) throw new ArgumentException(InternalThrowResources.NegativeValue); return 0; }
        catch (ArgumentException) { return 1; }
        catch (Exception) { return 2; }
    }

    public static int ThrowsWithShortTexts(bool isOpen)
    {
        try { throw new SaysShortThingsException(isOpen); }
        catch (SaysShortThingsException) { return 1; }
        catch (Exception) { return 2; }
    }

    // ---- beside structs that are filled field by field, and parts of arrays ---------------

    private static void Split(out RowAndPart rows, int a, int by)
    {
        rows.First = a;
        rows.Second = a ^ by;
    }

    public static int FillsAStruct(int a, int by)
    {
        try
        {
            Split(out RowAndPart rows, a, by);
            return 10 / (rows.First - rows.Second);
        }
        catch (Exception) { return -1; }
    }

    public static int FillsAStructWithAText(string name, int by)
    {
        try
        {
            NamedRow row = default;
            row.Name = name;
            row.Row = 10 / by;
            return row.Name.Length + row.Row;
        }
        catch (Exception) { return -1; }
    }

    public static int SaysAShortNameOfAStruct(int row)
    {
        NamedRow named = default;
        named.Name = row > 5 ? "many" : "few";
        named.Row = row;
        try { throw new ArgumentException($"{named.Name} {named.Row}"); }
        catch (ArgumentException) { return 1; }
        catch (Exception) { return 2; }
    }

    public static int WritesThroughAPart(int[] rows, int from, int by)
    {
        try
        {
            Span<int> rest = rows.AsSpan(from);
            rest[0] = 7;
            return 10 / by;
        }
        catch (Exception) { return -1; }
    }

    public static int TakesAnArrayOfAPart(int[] rows, int from)
    {
        try
        {
            Span<int> rest = rows.AsSpan(from);
            rest[0] = 7;
            return rest.ToArray().Length;
        }
        catch (Exception) { return -1; }
    }

    public static int AddsUpTheRest(int[] rows, int by)
    {
        try
        {
            int sum = 0;
            for (ReadOnlySpan<int> rest = rows; rest.Length > 0; rest = rest[1..]) sum += rest[0];
            return sum / by;
        }
        catch (Exception) { return -1; }
    }

    /// <summary>Here .NET can reach a limit, and the method goes on.</summary>
    public static class Refused
    {
        private static string Deep(string a, string b) => Both(a, b);
        private static int LengthOfBoth(string a, string b) => (a + b).Length;
        private static string? OnlySome(string a, string b) => a.Length > 5 ? Both(a, b) : null;
        private static string Repeated(string a, int times) { string all = ""; for (int i = 0; i < times; i++) all += a; return all; }
        private static string Named(string name) => $"row {name}";
        private static ArgumentException Made(string name) => new ArgumentException("row " + name);
        private static void Check(string name) { if (name.Length > 3) throw new ArgumentException("long " + name); }
        private static int[] Zeros(int count) => new int[count];
        private static int LengthOfZeros(int count) => new int[count].Length;
        private static void AddTo(List<int> list) => list.Add(1);
        private static Dictionary<string, int> OfASize(int count) => new(count, StringComparer.Ordinal);
        private static int LongerOnes(string[] names, string more) => names.Select(n => n + more).Count();

        // Each of these has the text of the one before five times. The last one is longer than .NET allows.
        private static string T0(int row) => $"row {row}";
        private static string T1(int row) { string t = T0(row); return t + t + t + t + t; }
        private static string T2(int row) { string t = T1(row); return t + t + t + t + t; }
        private static string T3(int row) { string t = T2(row); return t + t + t + t + t; }
        private static string T4(int row) { string t = T3(row); return t + t + t + t + t; }
        private static string T5(int row) { string t = T4(row); return t + t + t + t + t; }
        private static string T6(int row) { string t = T5(row); return t + t + t + t + t; }
        private static string T7(int row) { string t = T6(row); return t + t + t + t + t; }
        private static string T8(int row) { string t = T7(row); return t + t + t + t + t; }
        private static string T9(int row) { string t = T8(row); return t + t + t + t + t; }
        private static string T10(int row) { string t = T9(row); return t + t + t + t + t; }
        private static string T11(int row) { string t = T10(row); return t + t + t + t + t; }
        private static string T12(int row) { string t = T11(row); return t + t + t + t + t; }
        private static string T13(int row) { string t = T12(row); return t + t + t + t + t; }

        // It makes only short ones, and what it gives back can be long.
        private static string NameOrRow(string name, int row) => row > 5 ? name : $"{row}";
        private static string RowOrName(string name, int row) => row > 5 ? $"{row}" : name;

        private static void CheckWithAFormat(string name) { if (name.Length > 3) throw new ArgumentException(string.Format(CultureInfo.InvariantCulture, "long {0}", name)); }

        // In the method itself.
        public static int Joins(string a, string b) { try { return (a + b).Length; } catch (OutOfMemoryException) { return -1; } }
        public static int JoinsAndCatchesAll(string a, string b) { try { return (a + b).Length; } catch { return -1; } }
        public static int JoinsAndCatchesExceptions(string a, string b) { try { return (a + b).Length; } catch (Exception) { return -1; } }
        public static int JoinsAndCatchesThoseOfTheSystem(string a, string b) { try { return (a + b).Length; } catch (SystemException) { return -1; } }
        public static int JoinsAndAsks(string a, string b, bool asked) { try { return (a + b).Length; } catch (Exception) when (asked) { return -1; } }
        public static int JoinsInTwo(string a, string b) { try { try { return (a + b).Length; } catch (ArgumentException) { return -2; } } catch (Exception) { return -1; } }
        public static int JoinsInAHandler(string a, string b, int by) { try { try { return 1 / by; } catch (DivideByZeroException) { return (a + b).Length; } } catch (Exception) { return -1; } }
        public static int JoinsInACondition(string a, string b, int by) { try { return 1 / by; } catch (Exception) when ((a + b).Length > 5) { return -1; } }
        public static int JoinsForNobody(string a, string b) { try { _ = a + b; return 1; } catch (Exception) { return -1; } }
        public static int JoinsOnOneWay(string a, string b, bool both) { try { return (both ? a + b : a).Length; } catch (Exception) { return -1; } }
        public static int JoinsInRounds(string a, int times) { string all = ""; try { for (int i = 0; i < times; i++) all += a; return all.Length; } catch (Exception) { return -1; } }
        public static int JoinsFive(string a, string b) { try { return (a + "," + b + "," + a).Length; } catch (Exception) { return -1; } }
        public static int PutsIn(string a, string b) { try { return a.Insert(0, b).Length; } catch (OutOfMemoryException) { return -1; } }
        public static int Replaces(string a) { try { return a.Replace("a", "bb", StringComparison.Ordinal).Length; } catch (Exception) { return -1; } }
        public static int OfAnArray(char[] a) { try { return new string(a).Length; } catch (OutOfMemoryException) { return -1; } }
        public static int OfASpan(char[] a) { try { return a.AsSpan().ToString().Length; } catch (OutOfMemoryException) { return -1; } }

        // In a method that is called.
        public static int JoinsPaths(string a, string b) { try { return Path.Combine(a, b).Length; } catch (OutOfMemoryException) { return -1; } }
        public static int JoinsPathsToo(string a, string b) { try { return Path.Join(a, b).Length; } catch (Exception) { return -1; } }
        public static int Calls(string a, string b) { try { return Both(a, b).Length; } catch (OutOfMemoryException) { return -1; } }
        public static int CallsDeep(string a, string b) { try { return Deep(a, b).Length; } catch (OutOfMemoryException) { return -1; } }
        public static int CallsForTheLength(string a, string b) { try { return LengthOfBoth(a, b); } catch (OutOfMemoryException) { return -1; } }
        public static bool CallsForSome(string a, string b) { try { return OnlySome(a, b) is null; } catch (OutOfMemoryException) { return true; } }
        public static int CallsForMany(string a, int times) { try { return Repeated(a, times).Length; } catch (OutOfMemoryException) { return -1; } }
        public static int CallsALambda(string a, string b) { Func<string, string> join = x => x + b; try { return join(a).Length; } catch (OutOfMemoryException) { return -1; } }
        public static int CallsInAQuery(string[] names, string more) { try { return LongerOnes(names, more); } catch (OutOfMemoryException) { return -1; } }

        // In a message, of which a model knows nothing.
        public static int Says(string name) { try { throw new ArgumentException($"row {name}"); } catch (ArgumentException) { return 1; } catch (Exception) { return 2; } }
        public static int SaysWhatWasMade(string name, int row) { string text = $"{name}{row}"; try { throw new ArgumentException(text + text); } catch (ArgumentException) { return 1; } catch (Exception) { return 2; } }
        public static int SaysOneOfTwo(string name, int row) { string text = row > 5 ? name : $"{row}"; try { throw new ArgumentException("row " + text); } catch (ArgumentException) { return 1; } catch (Exception) { return 2; } }
        public static int SaysAllRounds(int rows) { string text = $"{rows}"; for (int i = 0; i < rows; i++) text += i; try { throw new ArgumentException("rows " + text); } catch (ArgumentException) { return 1; } catch (Exception) { return 2; } }
        public static int SaysFive(string name, int row) { try { throw new ArgumentException("row " + name + " of " + row + " here"); } catch (ArgumentException) { return 1; } catch (Exception) { return 2; } }
        public static int SaysWhatIsGivenBack(string name) { try { throw new ArgumentException(Named(name)); } catch (ArgumentException) { return 1; } catch (Exception) { return 2; } }
        public static int SaysWhatItWasGiven(string name, int row) { try { throw new ArgumentException("row " + NameOrRow(name, row)); } catch (ArgumentException) { return 1; } catch (Exception) { return 2; } }
        public static int SaysWhatItWasGivenToo(string name, int row) { try { throw new ArgumentException("row " + RowOrName(name, row)); } catch (ArgumentException) { return 1; } catch (Exception) { return 2; } }
        public static int ThrowsWhatIsGivenBack(string name) { try { throw Made(name); } catch (ArgumentException) { return 1; } catch (Exception) { return 2; } }
        public static int ThrowsWithAName(string name) { try { throw new NoNameException(name); } catch (NoNameException) { return 1; } catch (Exception) { return 2; } }
        public static int ChecksWithAFormat(string name) { try { CheckWithAFormat(name); return 0; } catch (OutOfMemoryException) { return 2; } }
        public static int Checks(string name) { try { Check(name); return 0; } catch (OutOfMemoryException) { return 2; } }

        public static int SaysMoreThanIsInAFile(int row) { try { if (row < 0) throw new ArgumentException(InternalThrowResources.NegativeValue + "!"); return 0; } catch (ArgumentException) { return 1; } catch (Exception) { return 2; } }

        public static int SaysWhatBeganBefore(int rows)
        {
            var text = new DefaultInterpolatedStringHandler(5, 1);
            for (int i = 0; i < rows; i++) text.AppendFormatted(i);
            string all = text.ToStringAndClear();
            try { throw new ArgumentException("rows " + all); }
            catch (ArgumentException) { return 1; }
            catch (Exception) { return 2; }
        }

        public static int SaysItAgainAndAgain(int row)
        {
            string text = $"row {row}";
            try
            {
                text = text + text + text + text + text;
                text = text + text + text + text + text;
                text = text + text + text + text + text;
                text = text + text + text + text + text;
                text = text + text + text + text + text;
                text = text + text + text + text + text;
                text = text + text + text + text + text;
                text = text + text + text + text + text;
                text = text + text + text + text + text;
                text = text + text + text + text + text;
                text = text + text + text + text + text;
                text = text + text + text + text + text;
                text = text + text + text + text + text;
                throw new ArgumentException(text);
            }
            catch (ArgumentException) { return 1; }
            catch (Exception) { return 2; }
        }

        public static int SaysItInItselfAgainAndAgain(int row)
        {
            string text = $"row {row}";
            try
            {
                text = $"{text}{text}{text}{text}{text}";
                text = $"{text}{text}{text}{text}{text}";
                text = $"{text}{text}{text}{text}{text}";
                text = $"{text}{text}{text}{text}{text}";
                text = $"{text}{text}{text}{text}{text}";
                text = $"{text}{text}{text}{text}{text}";
                text = $"{text}{text}{text}{text}{text}";
                text = $"{text}{text}{text}{text}{text}";
                text = $"{text}{text}{text}{text}{text}";
                text = $"{text}{text}{text}{text}{text}";
                text = $"{text}{text}{text}{text}{text}";
                text = $"{text}{text}{text}{text}{text}";
                text = $"{text}{text}{text}{text}{text}";
                throw new ArgumentException(text);
            }
            catch (ArgumentException) { return 1; }
            catch (Exception) { return 2; }
        }

        public static int SaysItBesideOneOfTwo(int row)
        {
            string text = $"row {row}";
            try
            {
                text = $"{text}{text}{text}{text}{(row > 5 ? "many" : "few")}";
                text = $"{text}{text}{text}{text}{(row > 5 ? "many" : "few")}";
                text = $"{text}{text}{text}{text}{(row > 5 ? "many" : "few")}";
                text = $"{text}{text}{text}{text}{(row > 5 ? "many" : "few")}";
                text = $"{text}{text}{text}{text}{(row > 5 ? "many" : "few")}";
                text = $"{text}{text}{text}{text}{(row > 5 ? "many" : "few")}";
                text = $"{text}{text}{text}{text}{(row > 5 ? "many" : "few")}";
                text = $"{text}{text}{text}{text}{(row > 5 ? "many" : "few")}";
                text = $"{text}{text}{text}{text}{(row > 5 ? "many" : "few")}";
                text = $"{text}{text}{text}{text}{(row > 5 ? "many" : "few")}";
                text = $"{text}{text}{text}{text}{(row > 5 ? "many" : "few")}";
                text = $"{text}{text}{text}{text}{(row > 5 ? "many" : "few")}";
                text = $"{text}{text}{text}{text}{(row > 5 ? "many" : "few")}";
                text = $"{text}{text}{text}{text}{(row > 5 ? "many" : "few")}";
                text = $"{text}{text}{text}{text}{(row > 5 ? "many" : "few")}";
                throw new ArgumentException(text);
            }
            catch (ArgumentException) { return 1; }
            catch (Exception) { return 2; }
        }

        public static int SaysWhatOthersRepeat(int row) { try { throw new ArgumentException(T13(row)); } catch (ArgumentException) { return 1; } catch (Exception) { return 2; } }
        public static int ThrowsWhatRepeats(int row) { try { throw new RepeatsSixTimesException(row > 5 ? "many" : "few"); } catch (RepeatsOnceException) { return 1; } catch (Exception) { return 2; } }

        // .NET allows a text of two million characters. Diesis does not count so far: what is not short has no model here.
        public static int ThrowsWithAKeptText() { try { throw new RepeatsAKeptTextException(); } catch (RepeatsAKeptTextException) { return 1; } catch (Exception) { return 2; } }
        public static int ThrowsWithItsField() { try { throw new RepeatsItsFieldException(); } catch (RepeatsItsFieldException) { return 1; } catch (Exception) { return 2; } }
        public static int ThrowsWithOneOfTwo(bool isSmall) { try { throw new RepeatsOneOfTwoException(isSmall); } catch (RepeatsOneOfTwoException) { return 1; } catch (Exception) { return 2; } }
        public static int ThrowsWithWhatItIsGiven() { try { throw new RepeatsWhatItIsGivenException(); } catch (RepeatsWhatItIsGivenException) { return 1; } catch (Exception) { return 2; } }
        public static int ThrowsWithoutAnEnd() { try { throw new NeverFinishesException(); } catch (NeverFinishesException) { return 1; } catch (Exception) { return 2; } }
        public static int SaysLongNames(int which) { string text = $"{(LongNames)which}"; try { text = text + text + text + text; text = text + text + text + text; text = text + text + text + text; text = text + text + text + text; throw new ArgumentException(text + text); } catch (ArgumentException) { return 1; } catch (Exception) { return 2; } }
        public static int SaysAFormatAgainAndAgain(int row) { try { string text = string.Format(CultureInfo.InvariantCulture, "{0}{0}{0}{0}", row); text = text + text + text + text; text = text + text + text + text; text = text + text + text + text; text = text + text + text + text; throw new ArgumentException(text); } catch (ArgumentException) { return 1; } catch (Exception) { return 2; } }
        public static int SaysTheLongerFirst(int row) { string text = $"{row}", many = string.Concat(text, text, text, text) + text + text + text; try { text = row > 5 ? many : text; text = text + text + text + text; text = text + text + text + text; text = text + text + text + text; text = text + text + text + text; throw new ArgumentException(text + text); } catch (ArgumentException) { return 1; } catch (Exception) { return 2; } }
        public static int SaysTheLongerLast(int row) { string text = $"{row}", many = string.Concat(text, text, text, text) + text + text + text; try { text = row > 5 ? text : many; text = text + text + text + text; text = text + text + text + text; text = text + text + text + text; text = text + text + text + text; throw new ArgumentException(text + text); } catch (ArgumentException) { return 1; } catch (Exception) { return 2; } }

        public static int ThrowsWithLongNames(int which) { try { throw new RepeatsLongNamesException(which); } catch (RepeatsLongNamesException) { return 1; } catch (Exception) { return 2; } }

        // What was added is there, whether somebody asks for the text or not.
        public static int WritesForNobody(string name)
        {
            try
            {
                var text = new DefaultInterpolatedStringHandler(0, 0);
                text.AppendFormatted(name);
                text.AppendFormatted(name);
                return 1;
            }
            catch (OutOfMemoryException) { return 2; }
        }

        // Beside a struct with a text in it, and a part of an array.
        public static int JoinsInAStruct(string a, string b) { try { NamedRow row = default; row.Name = a + b; row.Row = 1; return row.Name.Length + row.Row; } catch (Exception) { return -1; } }
        public static int SaysANameOfAStruct(string name, int row) { NamedRow named = default; named.Name = name; named.Row = row; try { throw new ArgumentException("no " + named.Name); } catch (ArgumentException) { return 1; } catch (Exception) { return 2; } }
        public static int JoinsBesideAPart(int[] rows, string a, string b) { try { rows.AsSpan(1)[0] = 7; return (a + b).Length; } catch (Exception) { return -1; } }
        public static int SaysAPart(char[] a, int from) { Span<char> rest = a.AsSpan(from); rest[0] = 'x'; try { throw new ArgumentException("no " + rest.ToString()); } catch (ArgumentException) { return 1; } catch (Exception) { return 2; } }

        // Each way divides, so that they meet in a step of their own.
        public static int DividesWithTheLongerFirst(int row)
        {
            string text = $"{row}", many = string.Concat(text, text, text, text) + text + text + text;
            try
            {
                int parts;
                if (row > 5)
                {
                    text = many;
                    parts = 100 / row;
                }
                else
                {
                    parts = 100 / (row - 6);
                }
                text = text + text + text + text;
                text = text + text + text + text;
                text = text + text + text + text;
                if (parts > 7) throw new ArgumentException(text + text);
                return parts;
            }
            catch (ArgumentException) { return 1; }
            catch (Exception) { return 2; }
        }

        public static int DividesWithTheLongerLast(int row)
        {
            string text = $"{row}", many = string.Concat(text, text, text, text) + text + text + text;
            try
            {
                int parts;
                if (row > 5)
                {
                    parts = 100 / row;
                }
                else
                {
                    text = many;
                    parts = 100 / (row - 6);
                }
                text = text + text + text + text;
                text = text + text + text + text;
                text = text + text + text + text;
                if (parts > 7) throw new ArgumentException(text + text);
                return parts;
            }
            catch (ArgumentException) { return 1; }
            catch (Exception) { return 2; }
        }

        // A span can show memory that is no array, and have more elements than an array can have.
        private static int LengthOfTheArray(ReadOnlySpan<byte> bytes) => bytes.ToArray().Length;
        private static ReadOnlySpan<byte> Same(ReadOnlySpan<byte> bytes) => bytes;
        private static void Mark(Span<int> rows) => rows[0] = 7;
        public static int TakesTheArrayOfASpan(ReadOnlySpan<byte> bytes) { try { return bytes.ToArray().Length; } catch (OutOfMemoryException) { return -1; } }
        public static int TakesTheArrayOfASpanOfNumbers(ReadOnlySpan<int> rows) { try { return rows.ToArray().Length; } catch (Exception) { return -1; } }
        public static int TakesTheArrayOfAPartOfASpan(ReadOnlySpan<byte> bytes, int from) { try { return bytes[from..].ToArray().Length; } catch (OutOfMemoryException) { return -1; } }
        public static int TakesTheArrayOfAChangedSpan(Span<int> rows) { try { rows[0] = 7; return rows.ToArray().Length; } catch (OutOfMemoryException) { return -1; } }
        public static int TakesTheArrayOfAChangedPart(Span<int> rows, int from) { try { Span<int> rest = rows[from..]; rest[0] = 7; return rest.ToArray().Length; } catch (OutOfMemoryException) { return -1; } }
        public static int TakesTheArrayOfWhatOthersChanged(Span<int> rows) { try { Mark(rows); return rows.ToArray().Length; } catch (OutOfMemoryException) { return -1; } }
        public static int TakesTheArrayOfWhatIsGivenBack(ReadOnlySpan<byte> bytes) { try { return Same(bytes).ToArray().Length; } catch (OutOfMemoryException) { return -1; } }
        public static int TakesTheArrayOfOneOfTwo(ReadOnlySpan<byte> bytes, byte[] others, bool isFirst) { try { return (isFirst ? bytes : others).ToArray().Length; } catch (OutOfMemoryException) { return -1; } }
        public static int TakesTheArrayInRounds(ReadOnlySpan<byte> bytes, int rounds) { int sum = 0; try { for (int i = 0; i < (rounds & 7); i++) sum += bytes.ToArray().Length; return sum; } catch (OutOfMemoryException) { return -1; } }
        public static int CallsForTheArrayOfASpan(ReadOnlySpan<byte> bytes) { try { return LengthOfTheArray(bytes); } catch (OutOfMemoryException) { return -1; } }

        // So can a memory, wherever it comes from. Whoever derives a class from MemoryManager says what its memory shows.
        private static int LengthOfTheArrayOf(ReadOnlyMemory<byte> bytes) => bytes.ToArray().Length;
        public static int TakesTheArrayOfAGivenMemory(ReadOnlyMemory<byte> bytes) { try { return bytes.ToArray().Length; } catch (OutOfMemoryException) { return -1; } }
        public static int TakesTheArrayOfAGivenMemoryOfNumbers(Memory<int> rows) { try { rows.Span[0] = 7; return rows.ToArray().Length; } catch (Exception) { return -1; } }
        public static int TakesTheArrayOfAPartOfAMemory(ReadOnlyMemory<byte> bytes, int from) { try { return bytes[from..].ToArray().Length; } catch (OutOfMemoryException) { return -1; } }
        public static int TakesTheArrayOfTheSpanOfAMemory(ReadOnlyMemory<byte> bytes) { try { return bytes.Span.ToArray().Length; } catch (OutOfMemoryException) { return -1; } }
        public static int TakesTheArrayOfAMemoryInAField(KeepsAMemory kept) { try { return kept.Bytes.ToArray().Length; } catch (OutOfMemoryException) { return -1; } }
        public static int TakesTheArrayOfAMemoryInAnArray(ReadOnlyMemory<byte>[] all, int at) { try { ReadOnlyMemory<byte> one = all[at]; return one.ToArray().Length; } catch (OutOfMemoryException) { return -1; } }
        public static int TakesTheTextOfAMemory(ReadOnlyMemory<char> letters) { try { return letters.ToString().Length; } catch (OutOfMemoryException) { return -1; } }
        public static int CallsForTheArrayOfAMemory(ReadOnlyMemory<byte> bytes) { try { return LengthOfTheArrayOf(bytes); } catch (OutOfMemoryException) { return -1; } }

        // Arrays and lists have such a limit, too.
        public static int MakesZeros(int count) { try { return new int[count].Length; } catch (OutOfMemoryException) { return -1; } }
        public static int MakesAList(int count) { try { return new List<int>(count).Count; } catch (OutOfMemoryException) { return -1; } }
        public static int MakesADictionary(int count) { try { return new Dictionary<int, int>(count).ContainsKey(0) ? 1 : 0; } catch (OutOfMemoryException) { return -1; } }
        public static int MakesADictionaryOfTexts(int count) { try { return new Dictionary<string, int>(count, StringComparer.Ordinal).ContainsKey("a") ? 1 : 0; } catch (Exception) { return -1; } }
        public static int MakesADictionaryWithNull(int count) { try { return new Dictionary<int, int>(count, null).ContainsKey(0) ? 1 : 0; } catch (OutOfMemoryException) { return -1; } }
        public static int CallsForADictionary(int count) { try { return OfASize(count).ContainsKey("a") ? 1 : 0; } catch (OutOfMemoryException) { return -1; } }
        public static int CallsForZeros(int count) { try { return Zeros(count).Length; } catch (OutOfMemoryException) { return -1; } }
        public static int CallsForTheLengthOfZeros(int count) { try { return LengthOfZeros(count); } catch (OutOfMemoryException) { return -1; } }
        public static int Adds(List<int> list) { try { list.Add(1); return 0; } catch (OutOfMemoryException) { return -1; } }
        public static int AddsMany(List<int> list, List<int> others) { try { list.AddRange(others); return 0; } catch (OutOfMemoryException) { return -1; } }
        public static int CallsAndAdds(List<int> list) { try { AddTo(list); return 0; } catch (OutOfMemoryException) { return -1; } }
        public static int PutsInADictionary(Dictionary<int, int> known, int key) { try { known[key] = 1; return 0; } catch (OutOfMemoryException) { return -1; } }
    }
}
