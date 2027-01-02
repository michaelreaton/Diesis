// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.IO;

namespace Diesis.Samples;

/// <summary>Spans of characters that <c>string.Concat</c> puts in a row.</summary>
internal static class JoinedSpans
{
    public static string OfArrays(char[] a, char[] b) => string.Concat(a.AsSpan(), b.AsSpan());
    public static string OfTexts(string? a, string? b) => string.Concat(a.AsSpan(), b.AsSpan());
    public static string OfThree(string? a, char[] b, string? c) => string.Concat(a.AsSpan(), b, c);
    public static string OfFour(string? a, string? b, char[] c, string? d) => string.Concat(a, b.AsSpan(), c, d);
    public static string Without(string s, int at) => string.Concat(s.AsSpan(0, at), s.AsSpan(at + 1));
    public static string WithAPoint(string s, int at) => string.Concat(s.AsSpan(0, at), ".", s.AsSpan(at));
    public static string Twice(char[] a) => string.Concat(a, a.AsSpan());
    public static int LengthOr(char[] a, char[] b) { try { return string.Concat(a.AsSpan(), b).Length; } catch (OverflowException) { return -1; } }
    public static string WrittenBetween(char[] a) { string s = string.Concat(a.AsSpan(), a); if (a.Length > 0) a[0] = '!'; return string.Concat(s, a); }

    /// <summary>A text that is longer than .NET has any ends the memory, and the method would go on.</summary>
    internal static class Refused
    {
        public static string OfAnyLength(char[] a, char[] b) { try { return string.Concat(a.AsSpan(), b); } catch (OutOfMemoryException) { return ""; } }
    }
}

/// <summary>Paths that are put together. On Windows a drive and the other slash count too.</summary>
internal static class JoinedPaths
{
    public static string Combined(string? a, string? b) => Path.Combine(a!, b!);
    public static string CombinedOfThree(string? a, string? b, string? c) => Path.Combine(a!, b!, c!);
    public static string Joined(string? a, string? b) => Path.Join(a, b);
    public static string JoinedOfThree(string? a, string? b, string? c) => Path.Join(a, b, c);
    public static string JoinedSpans(string? a, char[] b) => Path.Join(a.AsSpan(), b);
    public static bool IsRooted(string? a) => Path.IsPathRooted(a);
    public static string FileOf(string? name) => Path.Combine("/srv/shop", name!);
    public static string PageOf(string name) => Path.Combine("pages", name + ".html");

    /// <summary>.NET puts these together with pointers, or in memory that it does not clear.</summary>
    internal static class Refused
    {
        public static string CombinedOfFour(string a, string b, string c, string d) => Path.Combine(a, b, c, d);
        public static string JoinedOfFour(string? a, string? b, string? c, string? d) => Path.Join(a, b, c, d);
        public static string Many(string[] all) => Path.Combine(all);
    }
}
