// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Runtime.CompilerServices;

namespace Diesis.Samples;

/// <summary>Comparers in fields for what they can be asked.</summary>
public static class KeptComparers
{
    /// <summary>Whether two texts are equal.</summary>
    public static readonly IEqualityComparer<string> Same = StringComparer.Ordinal;

    /// <summary>Which of two texts comes first.</summary>
    public static readonly IComparer<string> Order = StringComparer.Ordinal;

    /// <summary>The same without regard to case.</summary>
    public static readonly IComparer<string> InAnyCase = StringComparer.OrdinalIgnoreCase;
}

/// <summary>Which of two texts comes first by the numbers of their characters, and a comparer that is kept somewhere.</summary>
internal static class TextsInOrder
{
    private const StringComparison AnyCase = StringComparison.OrdinalIgnoreCase;
    private const StringComparison ByNumber = StringComparison.Ordinal;
    private static readonly StringComparer InCapitals = StringComparer.OrdinalIgnoreCase;

    // ---- the order ------------------------------------------------------------------------

    public static int InOrder(string? a, string? b) => string.Compare(a, b, ByNumber);
    public static int InOrderToo(string? a, string? b) => string.CompareOrdinal(a, b);
    public static int InOrderForTheComparer(string? a, string? b) => StringComparer.Ordinal.Compare(a, b);
    public static int SpansInOrder(string? a, string? b) => a.AsSpan().CompareTo(b.AsSpan(), ByNumber);
    public static bool IsNotAfter(string? a, string? b) => string.CompareOrdinal(a, b) <= 0;
    public static bool IsBeforeIt(string? a) => string.CompareOrdinal(a, "it") < 0;
    public static int InOrderOfBoth(string? a, string? b, int x, int y) => string.Compare(a, b, ByNumber) is var c && c != 0 ? c : x < y ? -1 : x > y ? 1 : 0;
    public static bool AreInOrder(List<string> names)
    {
        for (int i = 1; i < names.Count; i++) if (string.CompareOrdinal(names[i - 1], names[i]) > 0) return false;
        return true;
    }
    public static string? TheFirst(List<string> names)
    {
        string? first = null;
        foreach (string name in names) if (first is null || string.CompareOrdinal(name, first) < 0) first = name;
        return first;
    }

#if NET11_0_OR_GREATER
    // ---- one character at an edge ---------------------------------------------------------

    public static bool BeginsWith(string? s, char c) => s!.StartsWith(c, ByNumber);
    public static bool EndsWith(string? s, char c) => s!.EndsWith(c, ByNumber);
    public static bool BeginsInAnyCase(string? s, char c) => s!.StartsWith(c, AnyCase);
    public static bool EndsInAnyCase(string? s, char c) => s!.EndsWith(c, AnyCase);
    public static int BeginsWithK(string? s, int[] a) => Bump(a) + (s!.StartsWith('k', AnyCase) ? 1 : 0);
    private static int Bump(int[] a) => ++a[0];
#endif

    // ---- a comparer that is kept ----------------------------------------------------------

    public static int TimesIn(List<string> names, string? name)
    {
        StringComparer same = StringComparer.OrdinalIgnoreCase;
        int count = 0;
        foreach (string one in names) if (same.Equals(one, name)) count++;
        return count;
    }
    public static bool AreEqualBothWays(string? a, string? b)
    {
        IEqualityComparer<string> same = KeptComparers.Same;
        return same.Equals(a, b) && same.Equals(b, a);
    }
    public static int InOrderBothWays(string? a, string? b)
    {
        IComparer<string> order = KeptComparers.InAnyCase;
        return order.Compare(a, b) < 0 ? 1 : order.Compare(b, a) < 0 ? 2 : 3;
    }
    public static bool IsKey(string? a) => InCapitals.Equals(a, "key");
    public static bool AreTheSame(string? a, string? b) => KeptComparers.Same.Equals(a, b);
    public static int InOrderOfTheField(string? a, string? b) => KeptComparers.Order.Compare(a, b);
    public static int PlaceOf(List<string> names, string? name)
    {
        for (int i = 0; i < names.Count; i++) if (InCapitals.Equals(names[i], name)) return i;
        return -1;
    }

    // ---- a dictionary that compares its keys as it does without a comparer ----------------

    public static int SumOf(List<string> words)
    {
        var sums = new Dictionary<string, int>(StringComparer.Ordinal) { ["yes"] = 0 };
        foreach (string one in words)
        {
            if (one == "YES") sums["YES"] = one.Length;
            else sums["yes"] += one.Length;
        }
        return sums.TryGetValue("YES", out int large) ? large + sums["yes"] * 2 : sums["yes"];
    }
    public static int OfSome(int some, bool large) { var all = new Dictionary<string, int>(some, StringComparer.Ordinal) { ["A"] = 1 }; if (!large) all["a"] = some; return all.TryGetValue("a", out int found) ? found : -1; }
    public static int OfTheField(int x) => new Dictionary<string, int>(KeptComparers.Same) { ["a"] = x, ["A"] = 2 }["a"];
    public static int OfNone(int x) => new Dictionary<string, int>((IEqualityComparer<string>?)null) { ["a"] = x, ["A"] = 2 }["a"];
    public static int AddsTwice(string? a)
    {
        var all = new Dictionary<string, int>(StringComparer.Ordinal) { { "A", 1 } };
        if (a is null) all.Add("a", 2);
        else all.Add("A", 2);
        return all["A"];
    }
    public static int SumOfTwo(int a, int b)
    {
        var all = new Dictionary<int, int>((IEqualityComparer<int>?)null) { [a] = b };
        return all.TryGetValue(b, out int found) ? found : 0;
    }
    /// <summary>Here the comparer is another one, or nobody knows which one it is.</summary>
    internal static class Refused
    {
        public static int OrderBySystem(string a, string b) => a.CompareTo(b);
        public static int OrderOfParts(string a, string b) => string.CompareOrdinal(a, 1, b, 1, 2);
        public static int SpansAsToldThen(string a, string b, StringComparison how) => a.AsSpan().CompareTo(b.AsSpan(), how);
        public static bool OneOfTwo(string a, string b, bool anyCase)
        {
            StringComparer same = StringComparer.Ordinal;
            if (anyCase) same = StringComparer.OrdinalIgnoreCase;
            return same.Equals(a, b);
        }
        public static int AnotherInTheNextRound(List<string> names, string name)
        {
            StringComparer same = StringComparer.Ordinal;
            int count = 0;
            foreach (string one in names)
            {
                if (same.Equals(one, name)) count++;
                same = StringComparer.OrdinalIgnoreCase;
            }
            return count;
        }
        public static bool AnotherAfterAFailure(string a, string b, int x)
        {
            StringComparer same = StringComparer.Ordinal;
            try
            {
                x = 10 / x;
                same = StringComparer.OrdinalIgnoreCase;
                x = 10 / (x - 1);
            }
            catch (DivideByZeroException)
            {
            }
            return same.Equals(a, b);
        }
        public static bool Changed(string a, string b)
        {
            StringComparer same = StringComparer.Ordinal;
            Change(ref same);
            return same.Equals(a, b);
        }
        private static void Change(ref StringComparer same) => same = StringComparer.OrdinalIgnoreCase;
        public static bool OfAnybody(StringComparer same, string a, string b) => same.Equals(a, b);
        public static bool OfAFieldThatCanChange(string a, string b) => CanChange.Same.Equals(a, b);
        public static bool OfAFieldThatIsReplaced(string a, string b) => IsReplaced.Same.Equals(a, b);
        public static bool OfAFieldOfTheThread(string a, string b) => OfAThread.Same.Equals(a, b);
        public static bool OfALanguage(string a, string b) => Languages.NoLanguage.Equals(a, b);
        public static bool OfTheComputer(string a, string b) => Files.OfFiles.Equals(a, b);
        public static bool OfAGenericType(string a, string b) => Of<int>.Same.Equals(a, b);
        public static bool ReadEarly() => Early.Asks();
        public static bool InAnObject(string a, string b) => new Names().AreEqual(a, b);
        public static bool InALambda(List<string> names, string name)
        {
            StringComparer same = names.Count > 3 ? StringComparer.OrdinalIgnoreCase : StringComparer.Ordinal;
            return names.Exists(one => same.Equals(one, name));
        }
        public static bool InALambdaAsItIs(List<string> names, string name)
        {
            StringComparer same = StringComparer.Ordinal;
            bool found = names.Exists(one => same.Equals(one, name));
            same = StringComparer.OrdinalIgnoreCase;
            return found || names.Exists(one => same.Equals(one, name));
        }
        public static bool OfAProperty(string a, string b) => Property.Equals(a, b);
        private static StringComparer Property => StringComparer.Ordinal;
        public static bool IsThatOfDotnet() => new Dictionary<string, int>(StringComparer.Ordinal).Comparer == StringComparer.Ordinal;
        public static int OfOtherKeys() => new Dictionary<string, int>(InCapitals) { ["a"] = 1, ["A"] = 2 }.Count;
        public static bool OfASet(string a) => new HashSet<string>(StringComparer.Ordinal) { "a" }.Contains(a);
        public static int OfAKnownDictionary(Dictionary<string, int> other, string key) => new Dictionary<string, int>(other, StringComparer.Ordinal).TryGetValue(key, out int found) ? found : 0;

        // Each in a class of its own: what one field is refused for says nothing about the others then.
        internal static class CanChange { internal static StringComparer Same = StringComparer.Ordinal; }

        private static class IsReplaced
        {
            public static readonly StringComparer Same = StringComparer.Ordinal;
            public static void Replaces() => Unsafe.AsRef(in Same) = StringComparer.OrdinalIgnoreCase;
        }

        private static class OfAThread { [ThreadStatic] public static readonly StringComparer Same; static OfAThread() => Same = StringComparer.Ordinal; }

        private sealed class Names
        {
            private readonly StringComparer _same = StringComparer.Ordinal;
            public bool AreEqual(string a, string b) => _same.Equals(a, b);
        }

        private static class Languages { public static readonly StringComparer NoLanguage = StringComparer.InvariantCultureIgnoreCase; }

        private static class Files
        {
            public static readonly StringComparer OfFiles = Environment.ProcessorCount == 1 ? StringComparer.OrdinalIgnoreCase : StringComparer.Ordinal;
        }

        private static class Of<T>
        {
            public static readonly StringComparer Same = StringComparer.Ordinal;
            public static readonly Type Which = typeof(T);
        }

        /// <summary>While the static constructor runs, the method finds null in the field.</summary>
        private static class Early
        {
            public static readonly bool Before = Asks();
            private static readonly StringComparer? Same = StringComparer.Ordinal;
            public static bool Asks() => Same is not null && Same.Equals("a", "a");
        }
    }
}
