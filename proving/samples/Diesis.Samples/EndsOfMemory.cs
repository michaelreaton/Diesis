// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Globalization;
using System.IO;
using System.Linq;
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
        public static int ThrowsWhatIsGivenBack(string name) { try { throw Made(name); } catch (ArgumentException) { return 1; } catch (Exception) { return 2; } }
        public static int ThrowsWithAName(string name) { try { throw new NoNameException(name); } catch (NoNameException) { return 1; } catch (Exception) { return 2; } }
        public static int ChecksWithAFormat(string name) { try { CheckWithAFormat(name); return 0; } catch (OutOfMemoryException) { return 2; } }
        public static int Checks(string name) { try { Check(name); return 0; } catch (OutOfMemoryException) { return 2; } }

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

        // Arrays and lists have such a limit, too.
        public static int CallsForZeros(int count) { try { return Zeros(count).Length; } catch (OutOfMemoryException) { return -1; } }
        public static int CallsForTheLengthOfZeros(int count) { try { return LengthOfZeros(count); } catch (OutOfMemoryException) { return -1; } }
        public static int Adds(List<int> list) { try { list.Add(1); return 0; } catch (OutOfMemoryException) { return -1; } }
        public static int AddsMany(List<int> list, List<int> others) { try { list.AddRange(others); return 0; } catch (OutOfMemoryException) { return -1; } }
        public static int CallsAndAdds(List<int> list) { try { AddTo(list); return 0; } catch (OutOfMemoryException) { return -1; } }
        public static int PutsInADictionary(Dictionary<int, int> known, int key) { try { known[key] = 1; return 0; } catch (OutOfMemoryException) { return -1; } }
    }
}
