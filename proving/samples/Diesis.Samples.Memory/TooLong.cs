// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Globalization;
using System.Runtime.CompilerServices;
using System.Runtime.InteropServices;
using System.Text;

namespace Diesis.Samples.Memory;

/// <summary>One number behind the other. What is written behind the first one spoils nothing here.</summary>
internal sealed class TwoNumbers
{
    public long First, Second;
}

/// <summary>Two objects with a number between them. .NET puts them next to each other.</summary>
internal sealed class TwoObjects
{
    public object? First;
    public long Number;
    public object? Second;
}

/// <summary>Spans that say they are longer than what they lie over, as <c>MemoryMarshal</c> makes them for whoever asks. .NET goes on behind it, and a model does not know what stands there.</summary>
internal static class TooLong
{
    private const long Digits = 0x0034_0033_0032_0031, MoreDigits = 0x0038_0037_0036_0035, Letters = 0x0064_0063_0062_0061, MoreLetters = 0x0068_0067_0066_0065;

    private static Span<char> Characters(TwoNumbers it, int n) => MemoryMarshal.CreateSpan(ref Unsafe.As<long, char>(ref it.First), n & 7);
    private static Span<byte> Bytes(TwoNumbers it, int n) => MemoryMarshal.CreateSpan(ref Unsafe.As<long, byte>(ref it.First), n & 15);
    private static ReadOnlySpan<char> OfDigits(TwoNumbers it, int n) { it.First = Digits; it.Second = MoreDigits; return Characters(it, n); }
    private static ReadOnlySpan<char> OfLetters(TwoNumbers it, int n) { it.First = Letters; it.Second = MoreLetters; return Characters(it, n); }

    public static int WritesNumber(TwoNumbers it, int n, int number) => number.TryFormat(Characters(it, n), out int written, default, CultureInfo.InvariantCulture) ? written : -1;
    public static int ReadsNumber(TwoNumbers it, int n) => int.TryParse(OfDigits(it, n), NumberStyles.Integer, CultureInfo.InvariantCulture, out int number) ? number : -1;
    public static DayOfWeek ReadsEnum(TwoNumbers it, int n) => Enum.TryParse(OfDigits(it, n), out DayOfWeek day) ? day : (DayOfWeek)(-1);
    public static int WritesCoded(TwoNumbers it, int n, int count) => Encoding.UTF8.TryGetBytes("abcdefghijklmno".AsSpan(0, count & 15), Bytes(it, n), out int written) ? written : -1;
    public static byte[] Codes(TwoNumbers it, int n) { var into = new byte[32]; Encoding.UTF8.GetBytes(Characters(it, n), into); return into; }
    public static string Decodes(TwoNumbers it, int n) => Encoding.Latin1.GetString(Bytes(it, n));
    public static int WritesDecoded(TwoNumbers it, int n, int count) => Encoding.Latin1.TryGetChars("abcdefg"u8[..(count & 7)], Characters(it, n), out int written) ? written : -1;
    public static string InHex(TwoNumbers it, int n) => Convert.ToHexString(Bytes(it, n));
    public static bool WritesHex(TwoNumbers it, int n, int count) => Convert.TryToHexString("abc"u8[..(count & 3)], Characters(it, n), out _);
    public static byte[] FromHex(TwoNumbers it, int n) => Convert.FromHexString(OfDigits(it, n));
    public static string InBase64(TwoNumbers it, int n) => Convert.ToBase64String(Bytes(it, n));
    public static int Finds(TwoNumbers it, int n) => OfLetters(it, n).IndexOf("E", StringComparison.OrdinalIgnoreCase);
    public static int FindsAsText(TwoNumbers it, int n) => CultureInfo.InvariantCulture.CompareInfo.IndexOf(OfLetters(it, n), "e", CompareOptions.None);
    public static bool EndsWith(TwoNumbers it, int n) => CultureInfo.InvariantCulture.CompareInfo.IsSuffix(OfLetters(it, n), "ef", CompareOptions.IgnoreCase);
    public static bool IsBefore(TwoNumbers it, int n) => CultureInfo.InvariantCulture.CompareInfo.Compare(OfLetters(it, n), "abcdf", CompareOptions.None) < 0;
    public static char[] InCapitals(TwoNumbers it, int n) { var into = new char[8]; OfLetters(it, n).ToUpperInvariant(into); return into; }
    public static string Joins(TwoNumbers it, int n) => $"<{OfLetters(it, n)}>";
    public static string InARoom(TwoNumbers it, int n, int number) => string.Create(CultureInfo.InvariantCulture, Characters(it, n), $"{number}.");
    public static bool AreTogether(TwoNumbers it, int n, int second) => Characters(it, n).Overlaps(MemoryMarshal.CreateSpan(ref Unsafe.As<long, char>(ref it.Second), second & 3));
    public static string Formats(TwoObjects it, int n, bool hasMore)
    {
        (it.First, it.Number, it.Second) = ("a", n, "b");
        return hasMore ? string.Format("{0}{1}", MemoryMarshal.CreateReadOnlySpan(ref it.First, 2)) : string.Format("{0}", MemoryMarshal.CreateReadOnlySpan(ref it.First, 1));
    }
}
