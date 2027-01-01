// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;

namespace Diesis.Samples;

/// <summary>Texts that are compared without regard to case, by the capitals of their characters.</summary>
internal static class TextsInAnyCase
{
    private const StringComparison AnyCase = StringComparison.OrdinalIgnoreCase;

    // ---- whole texts ----------------------------------------------------------------------

    public static bool AreEqual(string? a, string? b) => string.Equals(a, b, AnyCase);
    public static bool IsEqual(string a, string? b) => a.Equals(b, AnyCase);
    public static bool IsYes(string? a) => string.Equals(a, "yes", AnyCase);
    public static bool YesIs(string? a) => "Yes".Equals(a, AnyCase);
    public static int InOrder(string? a, string? b) => string.Compare(a, b, AnyCase);
    public static bool IsNotAfter(string? a, string? b) => string.Compare(a, b, AnyCase) <= 0;
    public static bool AreEqualForTheComparer(string? a, string? b) => StringComparer.OrdinalIgnoreCase.Equals(a, b);
    public static int InOrderForTheComparer(string? a, string? b) => StringComparer.OrdinalIgnoreCase.Compare(a, b);
    public static bool AreEqualByNumber(string? a, string? b) => StringComparer.Ordinal.Equals(a, b);

    // ---- parts ----------------------------------------------------------------------------

    public static bool Begins(string? s, string? part) => s!.StartsWith(part!, AnyCase);
    public static bool Ends(string? s, string? part) => s!.EndsWith(part!, AnyCase);
    public static bool IsPdf(string? s) => s!.EndsWith(".pdf", AnyCase);
    public static bool IsSecure(string? s) => s!.StartsWith("https://", AnyCase);
    public static bool BeginsAConstant(string? part) => "https://".StartsWith(part!, AnyCase);
    public static bool Has(string? s, string? part) => s!.Contains(part!, AnyCase);
    public static bool HasError(string s) => s.Contains("error", AnyCase);
    public static bool HasOne(string s, char c) => s.Contains(c, AnyCase);
    public static int Finds(string? s, string? part) => s!.IndexOf(part!, AnyCase);
    public static int FindsBehind(string s, string? part, int start) => s.IndexOf(part!, start, AnyCase);
    public static int FindsInAPart(string s, string? part, int start, int count) => s.IndexOf(part!, start, count, AnyCase);
    public static int FindsTheLast(string? s, string? part) => s!.LastIndexOf(part!, AnyCase);
    public static int FindsOne(string s, char c) => s.IndexOf(c, AnyCase);
    public static int FindsOr(string? s, string? part, int start)
    {
        try { return s!.IndexOf(part!, start, AnyCase); }
        catch (ArgumentNullException) { return -2; }
        catch (ArgumentOutOfRangeException) { return -3; }
        catch (NullReferenceException) { return -4; }
    }

    // ---- spans ----------------------------------------------------------------------------

    public static bool SpansAreEqual(string? a, string? b) => a.AsSpan().Equals(b.AsSpan(), AnyCase);
    public static bool SpanBegins(string? s, string? part) => s.AsSpan().StartsWith(part.AsSpan(), AnyCase);
    public static bool SpanEnds(string? s, string? part) => s.AsSpan().EndsWith(part.AsSpan(), AnyCase);
    public static bool SpanHas(string? s, string? part) => s.AsSpan().Contains(part.AsSpan(), AnyCase);
    public static int SpanFinds(string? s, string? part) => s.AsSpan().IndexOf(part.AsSpan(), AnyCase);
    public static int SpanFindsTheLast(string? s, string? part) => s.AsSpan().LastIndexOf(part.AsSpan(), AnyCase);
    public static int SpansInOrder(string? a, string? b) => a.AsSpan().CompareTo(b.AsSpan(), AnyCase);

    // ---- in methods -----------------------------------------------------------------------

    public static int Port(string? scheme)
    {
        if (string.Equals(scheme, "https", AnyCase)) return 443;
        if (string.Equals(scheme, "http", AnyCase)) return 80;
        throw new ArgumentException("an unknown scheme");
    }
    public static string? AfterKey(string line, string key) => line.Length > key.Length && line[key.Length] == '=' && line.StartsWith(key, AnyCase) ? line[(key.Length + 1)..] : null;
    public static string WithoutExtension(string name) => name.EndsWith(".txt", AnyCase) ? name[..^4] : name;
    public static int TimesInText(string s, string part)
    {
        int count = 0;
        if (part.Length == 0) return 0;
        for (int at = s.IndexOf(part, AnyCase); at >= 0; at = s.IndexOf(part, at + 1, AnyCase)) count++;
        return count;
    }
    public static int PlaceIn(List<string> names, string name) { for (int i = 0; i < names.Count; i++) if (string.Equals(names[i], name, AnyCase)) return i; return -1; }
    public static bool IsAmong(List<string> names, string name) { foreach (string one in names) if (StringComparer.OrdinalIgnoreCase.Equals(one, name)) return true; return false; }
    public static bool EndsAfterAnEffect(string s, int[] a) => s.Length > 1 && Bump(a) + (s.EndsWith("ab", AnyCase) ? 1 : 0) > 2;
    private static int Bump(int[] a) => ++a[0];

    /// <summary>These go by a language, or by more than the model knows.</summary>
    internal static class Refused
    {
        public static bool ByLanguage(string a, string b) => string.Equals(a, b, StringComparison.CurrentCultureIgnoreCase);
        public static bool ByNoLanguage(string a, string b) => a.StartsWith(b, StringComparison.InvariantCultureIgnoreCase);
        public static int OrderByLanguage(string a, string b) => string.Compare(a, b, StringComparison.CurrentCultureIgnoreCase);
        public static int OrderByLanguageToo(string a, string b) => string.Compare(a, b, ignoreCase: true);
        public static bool AsToldThen(string a, string b, StringComparison how) => a.EndsWith(b, how);
        public static int OrderAsToldThen(string a, string b, StringComparison how) => string.Compare(a, b, how);
        public static bool SpansAsToldThen(string a, string b, StringComparison how) => a.AsSpan().Equals(b.AsSpan(), how);
        public static int SpansInOrderByNumber(string a, string b) => a.AsSpan().CompareTo(b.AsSpan(), StringComparison.Ordinal);
        public static int SpansInOrderByLanguage(string a, string b) => a.AsSpan().CompareTo(b.AsSpan(), StringComparison.CurrentCultureIgnoreCase);
        public static string Replaces(string s, string a) => s.Replace(a, "", AnyCase);
        public static int HashOf(string s) => StringComparer.OrdinalIgnoreCase.GetHashCode(s);
        public static int HashOfText(string s) => s.GetHashCode(AnyCase);
        public static bool ByOneOfTwo(string a, string b, bool anyCase) => (anyCase ? StringComparer.OrdinalIgnoreCase : StringComparer.Ordinal).Equals(a, b);
        public static bool ByTheLanguageOfTheThread(string a, string b) => StringComparer.CurrentCultureIgnoreCase.Equals(a, b);
        public static bool OfObjects(object a, object b) => StringComparer.OrdinalIgnoreCase.Equals(a, b);
        public static int OrderByNumber(string a, string b) => StringComparer.Ordinal.Compare(a, b);
        public static bool HandedOn(string a, string b) => Asks(StringComparer.OrdinalIgnoreCase, a, b);
        public static int InADictionary() => new Dictionary<string, int>(StringComparer.OrdinalIgnoreCase) { ["a"] = 1, ["A"] = 2 }.Count;
        public static bool InAnArray(string[] all, string a) => MemoryExtensions.Contains(all, a, StringComparer.OrdinalIgnoreCase);
        public static bool GivesItAway() => StringComparer.OrdinalIgnoreCase == StringComparer.Ordinal;
        public static bool BehindAnEffect(string? s, int[] a) => Bump(a) + (s!.EndsWith("ab", AnyCase) ? 1 : 0) > 2;
        public static bool BehindAnEffectAtTheStart(string? s, int[] a) => Bump(a) + (s!.StartsWith("ab", AnyCase) ? 1 : 0) > 2;
        public static bool EqualBehindAnEffect(string? s, int[] a) => Bump(a) + (s!.Equals("ab", AnyCase) ? 1 : 0) > 2;
        private static bool Asks(StringComparer comparer, string a, string b) => comparer.Equals(a, b);
    }
}
