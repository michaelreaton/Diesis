// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Globalization;
using System.Runtime.CompilerServices;

namespace Diesis.Samples.Memory;

/// <summary>Writes nothing into a text, and remembers how much room it was given.</summary>
public struct Ruler : ISpanFormattable
{
    internal static int Seen;
    public readonly bool TryFormat(Span<char> destination, out int charsWritten, ReadOnlySpan<char> format, IFormatProvider? provider) { Seen = destination.Length; charsWritten = 0; return true; }
    public readonly string ToString(string? format, IFormatProvider? formatProvider) => "";
}

/// <summary>Writes each part of a text itself, and fails for a number below zero.</summary>
public sealed class OwnFormatter : IFormatProvider, ICustomFormatter
{
    internal static int Asked;
    public object? GetFormat(Type? formatType) { Asked++; return formatType == typeof(ICustomFormatter) ? this : null; }
    public string Format(string? format, object? arg, IFormatProvider? formatProvider) { if (arg is < 0) throw new InvalidOperationException(); Asked += 100; return ""; }
}

/// <summary>Has nothing to say, and counts how often it is asked.</summary>
public sealed class CountingProvider : IFormatProvider
{
    internal static int Asked;
    public object? GetFormat(Type? formatType) { Asked++; return null; }
}

/// <summary>Texts with values in them. Nobody says what such a text is, but a part that writes itself can see how much room is left, and a provider can be code of the program.</summary>
public static class Written
{
    public static int Plain(int n, string? s) => $"a{n}b{s}" is null ? 1 : 2;
    public static int Formats(int n, double x) { string all = $"{n:N0}{n:X8}{n,5}{n,-7:D3}{x:F2}{DayOfWeek.Friday}"; return all is null ? 1 : 2; }
    public static void Fails(int n, string? s) { if (n < 0) throw new ArgumentException($"the number {n} of {s}"); }
    public static void FailsInOneCulture(int n) { if (n < 0) throw new ArgumentException(string.Create(CultureInfo.InvariantCulture, $"the number {n}")); }

    public static int Room() { _ = $"{new Ruler()}"; return Ruler.Seen; }
    public static int RoomBehindALiteral() { _ = $"abc{new Ruler()}"; return Ruler.Seen; }
    public static int RoomBehindANumber(int n) { _ = $"{n}{new Ruler()}"; return Ruler.Seen; }
    public static int RoomBehindAText(string? s) { _ = $"{s}{new Ruler()}"; return Ruler.Seen; }
    public static bool IsSameRoom(int n) { _ = $"{new Ruler()}{n}"; int first = Ruler.Seen; _ = $"{n}{new Ruler()}"; return first == Ruler.Seen; }
    public static int NumberByAFormatter(int n) { OwnFormatter.Asked = 0; _ = string.Create(new OwnFormatter(), $"a{n}b"); return OwnFormatter.Asked; }
    public static int TextByAFormatter(string? s) { OwnFormatter.Asked = 0; _ = string.Create(new OwnFormatter(), $"{s}"); return OwnFormatter.Asked; }
    public static int NumberByAProvider(int n) { CountingProvider.Asked = 0; _ = string.Create(new CountingProvider(), $"{n}"); return CountingProvider.Asked; }
    public static int NumberByItsSigns(int n) => string.Create(new NumberFormatInfo(), $"{n}") is null ? 1 : 2;
    public static int NumberBySomebody(IFormatProvider? by, int n) => string.Create(by, $"{n}") is null ? 1 : 2;

    // Nobody says how the number is written, but what stands around it is known.
    public static string Between(int n) => $"from {n:N0} on";
    public static string BetweenOthers(int n) => $"From {n:N0} on";
    public static string BeforeAnother(int n) => $"from {n:N0} in";
    public static int LengthOfBetween(int n) => $"from {n:N0} on".Length;
    public static void FailsBetween(int n) { if (n < 0) throw new ArgumentException($"from {n:N0} on"); }

    // On one way nothing is written yet, and the other one has some characters.
    public static int BehindAChoice(bool isFirst, int n)
    {
        DefaultInterpolatedStringHandler made = default;
        if (isFirst) made.AppendLiteral("ab");
        made.AppendFormatted(n);
        return made.ToStringAndClear().Length;
    }

    // A number has no such format, and .NET throws.
    public static int InNoFormat(int n) => $"{n:Q}" is null ? 1 : 2;
    public static int InAnyFormat(int n, string? format)
    {
        var made = new DefaultInterpolatedStringHandler(0, 1);
        made.AppendFormatted(n, format);
        return made.ToStringAndClear() is null ? 1 : 2;
    }
}
