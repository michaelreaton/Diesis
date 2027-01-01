// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Globalization;

namespace Diesis.Samples.Calls;

/// <summary>Enums as texts, and enums and whole numbers out of texts. A model of these has the names itself.</summary>
public static class EnumTextSamples
{
    public static string Name(Paint a) => a.ToString();

    public static string NamesOfFlags(Access a) => a.ToString();

    public static string EachFormat(Paint a, Access b, Level c) => $"{a} {a,8} {b:D} {b:X} {b:F} {c:g} {c:f}" + c.ToString("X") + a.ToString("d") + c.ToString("G");

    public static string NamesOfManyBits(Large a) => a.ToString() + $"/{a:x}/{a:d}";

    public static string HoleThatCanBeEmpty(Paint? a) => $"<{a}>";

    public static string InAFormat(Paint a, Access b) => string.Format("{0} {1:D} {0,-7:X}|{1}", a, b);

    public static string OfAKnownNumber(bool pick) => (pick ? Access.Read | Access.Write : Access.None).ToString();

    public static string OfAFormatThatNoneHas(Paint a) => a.ToString("Z");

    public static string? NameOrNull(Level a) => Enum.GetName(a);

    public static bool HasAName(Paint a) => Enum.IsDefined(a);

    public static bool HasANameByItsType(Access a)
    {
        Type type = typeof(Access);
        return Enum.IsDefined(type, a);
    }

    public static bool HasAllFlags(Access a, Access b) => a.HasFlag(b);

    public static int Order(Level a, Level b) => a.CompareTo(b);

    public static bool AreEqual(Paint a, Paint b, Level c) => a.Equals(b) || a.Equals(c);

    public static int Hashes(Paint a, Level b, Large c) => a.GetHashCode() ^ b.GetHashCode() ^ c.GetHashCode();

    public static object OfANumber(int a) => Enum.ToObject(typeof(Access), a);

    public static Paint ReadPaint(string a) => Enum.Parse<Paint>(a);

    public static object ReadPaintByItsType(string a)
    {
        Type type = typeof(Paint);
        return Enum.Parse(type, a, ignoreCase: true);
    }

    public static bool TryReadAccess(string? a, out Access read) => Enum.TryParse(a, out read);

    public static bool TryReadLevel(string? a, bool isAnyCase, out Level read) => Enum.TryParse(a, isAnyCase, out read);

    public static bool TryReadLarge(ReadOnlySpan<char> a, out Large read) => Enum.TryParse(a, out read);

    public static int ReadInt(string a) => int.Parse(a);

    public static long ReadLongInTheInvariantCulture(string a) => long.Parse(a, CultureInfo.InvariantCulture);

    public static bool TryReadInt(string? a, out int read) => int.TryParse(a, out read);

    public static bool TryReadByte(string? a, out byte read) => byte.TryParse(a, NumberStyles.None, CultureInfo.InvariantCulture, out read);

    public static bool TryReadShort(ReadOnlySpan<char> a, out short read) => short.TryParse(a, out read);

    public static ulong ReadUnsigned(string a) => ulong.Parse(a, NumberStyles.AllowLeadingSign | NumberStyles.AllowTrailingWhite, NumberFormatInfo.CurrentInfo);

    /// <summary>Two names have the number 7, and .NET says only one of them.</summary>
    public enum Paint
    {
        Red,
        Green,
        Blue = 7,
        Azure = Blue,
        None = -1,
    }

    [Flags]
    public enum Access : byte
    {
        None = 0,
        Read = 1,
        Write = 2,
        Both = 3,
        Again = Write,
        Run = 4,
        All = 255,
    }

    public enum Level : sbyte
    {
        Least = -128,
        Low = -5,
        Zero = 0,
        Nothing = Zero,
        High = 5,
        Most = 127,
    }

    [Flags]
    public enum Large : ulong
    {
        First = 1,
        Last = 1UL << 63,
        Middle = 1UL << 40,
        Upper = Last | Middle,
    }
}
