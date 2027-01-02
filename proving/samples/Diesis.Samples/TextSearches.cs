// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;

namespace Diesis.Samples;

/// <summary>Looking for something in a text, by the numbers of the characters.</summary>
internal static class TextSearches
{
    // ---- one character --------------------------------------------------------------------

    public static int Finds(string s, char c) => s.IndexOf(c);
    public static int FindsByNumber(string s, char c) => s.IndexOf(c, StringComparison.Ordinal);
    public static int FindsBehind(string s, char c, int start) => s.IndexOf(c, start);
    public static int FindsInAPart(string s, char c, int start, int count) => s.IndexOf(c, start, count);
    public static int FindsBehindOne(string s, char c) => s.IndexOf(c, 1);
    public static int FindsTheLast(string s, char c) => s.LastIndexOf(c);
    public static bool Has(string s, char c) => s.Contains(c);
    public static bool HasByNumber(string s, char c) => s.Contains(c, StringComparison.Ordinal);
    public static int InAConstant(char c) => "0123456789abcdef".IndexOf(c);
    public static bool HasDomain(string address) { int at = address.IndexOf('@'); return at > 0 && at < address.Length - 1; }
    public static int FindsOr(string? s, char c, int start) { try { return s!.IndexOf(c, start); } catch (ArgumentOutOfRangeException) { return -2; } catch (NullReferenceException) { return -3; } }

    // ---- a text ---------------------------------------------------------------------------

    public static int FindsText(string s, string? part) => s.IndexOf(part!, StringComparison.Ordinal);
    public static int FindsTextBehind(string s, string? part, int start) => s.IndexOf(part!, start, StringComparison.Ordinal);
    public static int FindsTextInAPart(string s, string? part, int start, int count) => s.IndexOf(part!, start, count, StringComparison.Ordinal);
    public static int FindsTheLastText(string s, string? part) => s.LastIndexOf(part!, StringComparison.Ordinal);
    public static bool HasText(string s, string? part) => s.Contains(part!);
    public static bool HasTextByNumber(string s, string? part) => s.Contains(part!, StringComparison.Ordinal);
    public static bool HasDots(string s) => s.Contains("..");
    public static bool Begins(string s, string? part) => s.StartsWith(part!, StringComparison.Ordinal);
    public static bool Ends(string s, string? part) => s.EndsWith(part!, StringComparison.Ordinal);
    public static bool IsComment(string? s) => s!.StartsWith("//", StringComparison.Ordinal);
    public static bool IsSource(string? s) => s!.EndsWith(".cs", StringComparison.Ordinal);
    public static bool BeginsAConstant(string? part) => "https://".StartsWith(part!, StringComparison.Ordinal);
    public static string WithoutScheme(string url) { int at = url.IndexOf("://", StringComparison.Ordinal); return at < 0 ? url : url[(at + 3)..]; }

    // ---- new texts ------------------------------------------------------------------------

    public static string Replaces(string s, char a, char b) => s.Replace(a, b);
    public static string WithoutDashes(string s) => s.Replace('-', ' ');
    public static string ReplacesText(string s, string? a, string? b) => s.Replace(a!, b);
    public static string ReplacesByNumber(string s, string? a, string? b) => s.Replace(a!, b, StringComparison.Ordinal);
    public static string WithoutLineEnds(string s) => s.Replace("\r\n", "\n").Replace("a", null);
    public static string Trims(string s) => s.Trim();
    public static string TrimsTheStart(string s) => s.TrimStart();
    public static string TrimsTheEnd(string s) => s.TrimEnd();
    public static string TrimsOne(string s, char c) => s.Trim(c);
    public static string TrimsOneAtTheStart(string s, char c) => s.TrimStart(c);
    public static string TrimsOneAtTheEnd(string s, char c) => s.TrimEnd(c);
    public static string? OrNull(string? s) => s?.Trim() is { Length: > 0 } text ? text : null;
    public static string Repeats(char c, int count) => new(c, count);
    public static string Removes(string s, int start) => s.Remove(start);
    public static string RemovesSome(string s, int start, int count) => s.Remove(start, count);
    public static string Inserts(string s, int start, string? other) => s.Insert(start, other!);
    public static string PadsLeft(string s, int width) => s.PadLeft(width);
    public static string PadsLeftWith(string s, int width, char c) => s.PadLeft(width, c);
    public static string PadsRight(string s, int width) => s.PadRight(width);
    public static string PadsRightWith(string s, int width, char c) => s.PadRight(width, c);

    // ---- in methods -----------------------------------------------------------------------

    public static (string, string) KeyAndValue(string line) { int at = line.IndexOf('='); return at < 0 ? throw new FormatException() : (line[..at].Trim(), line[(at + 1)..].Trim()); }
    public static int Commas(string s) { int count = 0; for (int at = s.IndexOf(','); at >= 0; at = s.IndexOf(',', at + 1)) count++; return count; }
    public static bool IsPlain(string path) => !path.Contains("..") && !path.StartsWith('/') && !path.Contains('\\');
    public static int OfMany(List<string> lines, string part) { int count = 0; foreach (string line in lines) if (line.Contains(part)) count++; return count; }
    public static int WideOrNothing(string? s) { try { return s!.PadLeft(8).Length + new string('-', 3).Length; } catch (Exception) { return -1; } }
    public static bool EndsAfterAnEffect(string s, int[] a) => s.Length > 1 && Bump(a) + (s.EndsWith("ab", StringComparison.Ordinal) ? 1 : 0) > 2;
    private static int Bump(int[] a) => ++a[0];

    /// <summary>These go by the rules of a language, or by more than the model knows.</summary>
    internal static class Refused
    {
        public static bool ByLanguage(string s) => s.StartsWith("ab");
        public static bool AtTheEndByLanguage(string s) => s.EndsWith("ab");
        public static int FindsByLanguage(string s) => s.IndexOf("ab");
        public static int FindsTheLastByLanguage(string s) => s.LastIndexOf("ab");
        public static bool InAnyCase(string s, string t) => s.StartsWith(t, StringComparison.CurrentCultureIgnoreCase);
        public static bool HasInAnyCase(string s, string t) => s.Contains(t, StringComparison.InvariantCultureIgnoreCase);
        public static bool AsToldThen(string s, string t, StringComparison how) => s.Contains(t, how);
        public static string ReplacesInAnyCase(string s, string t) => s.Replace(t, "", StringComparison.OrdinalIgnoreCase);
        public static int TheLastBefore(string s, char c, int start) => s.LastIndexOf(c, start);
        public static string OneOfSome(string s, char[] some) => s.Trim(some);
        public static string InCapitals(string s) => s.ToUpperInvariant();
        public static bool BehindAnEffect(string? s, int[] a) => BumpOf(a) + (s!.EndsWith("ab", StringComparison.Ordinal) ? 1 : 0) > 2;
        public static bool BehindAnEffectAtTheStart(string? s, int[] a) => BumpOf(a) + (s!.StartsWith("ab", StringComparison.Ordinal) ? 1 : 0) > 2;
        public static int BehindOneThatSetsIt(string s) => SetText(ref s) + (s.StartsWith("ab", StringComparison.Ordinal) ? 1 : 0);
        public static int HandedBehindAnEffect(string s, string part, int[] a) => BumpOf(a) + (s.EndsWith(part, StringComparison.Ordinal) ? 1 : 0);
        public static int OfAnyLength(char c, int count) { try { return new string(c, count).Length; } catch (OutOfMemoryException) { return -1; } }
        public static int OfAnyWidth(string s, int width) { try { return s.PadLeft(width).Length; } catch (Exception) { return -1; } }
        public static int OfAnyWidthBehind(string s, int width) { try { return s.PadRight(width, '.').Length; } catch (Exception) { return -1; } }
        private static int BumpOf(int[] a) => ++a[0];
        private static int SetText(ref string text) { text = "ab"; return 1; }
    }
}
