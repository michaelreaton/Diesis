// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Globalization;
using System.Linq;
using System.Runtime.CompilerServices;
using System.Text;

namespace Diesis.Proving;

/// <summary>Dates and lengths of time as texts: what a format of .NET asks for, and what the library writes for it.</summary>
internal static class DateTexts
{
    /// <summary>What a format of several characters asks for.</summary>
    /// <param name="AsksForNames">Whether names, signs or the calendar of a culture are in it.</param>
    /// <param name="HasZone">Whether it writes how far the clock is from UTC.</param>
    /// <param name="CanBeOfThisMoment">Whether <c>z</c> comes before any part of a day. For the first day of all, .NET takes the zone of this moment then. It does not count a part with <c>%</c>.</param>
    public readonly record struct Parts(bool AsksForNames, bool HasZone, bool CanBeOfThisMoment);

    /// <summary>The same formats with one letter, in the invariant culture. Null when there is none with this letter, or one that does more than to write.</summary>
    public static string? Pattern(char letter) => letter switch
    {
        'd' => "MM/dd/yyyy",
        'D' => "dddd, dd MMMM yyyy",
        'f' => "dddd, dd MMMM yyyy HH:mm",
        'F' => "dddd, dd MMMM yyyy HH:mm:ss",
        'g' => "MM/dd/yyyy HH:mm",
        'G' => "MM/dd/yyyy HH:mm:ss",
        'M' or 'm' => "MMMM dd",
        'O' or 'o' => "yyyy'-'MM'-'dd'T'HH':'mm':'ss.fffffffK",
        'R' or 'r' => "ddd, dd MMM yyyy HH':'mm':'ss 'GMT'",
        's' => "yyyy'-'MM'-'dd'T'HH':'mm':'ss",
        't' => "HH:mm",
        'T' => "HH:mm:ss",
        'u' => "yyyy'-'MM'-'dd HH':'mm':'ss'Z'",
        'Y' or 'y' => "yyyy MMMM",
        _ => null,
    };

    /// <summary>Takes a format of several characters apart.</summary>
    /// <param name="format">The format.</param>
    /// <param name="isSpan">Whether it is one for a length of time. Such a one has other letters, and no character that only stands for itself.</param>
    /// <returns>Null when .NET throws for it.</returns>
    public static Parts? PartsOf(string format, bool isSpan)
    {
        bool asks = false, hasZone = false, hasDay = false, isOfThisMoment = false;
        for (int i = 0; i < format.Length;)
        {
            char c = format[i];
            int count = 1;
            while (i + count < format.Length && format[i + count] == c) count++;
            if (c is '\'' or '"')
            {
                for (i++; i < format.Length && format[i] != c; i++)
                {
                    if (format[i] == '\\') i++;
                }
                if (i++ >= format.Length) return null;
                continue;
            }
            if (c is '\\' or '%')
            {
                if (i + 1 >= format.Length || (c == '%' && format[i + 1] == '%')) return null;
                if (c == '%')
                {
                    if (PartsOf(format[i + 1].ToString(), isSpan) is not { } one) return null;
                    asks |= one.AsksForNames;
                    hasZone |= one.HasZone;
                    isOfThisMoment |= one.CanBeOfThisMoment;
                }
                i += 2;
                continue;
            }
            bool isPart = c is 'd' or 'h' or 'm' or 's' or 'f' or 'F' || (!isSpan && c is 'H' or 't' or 'M' or 'y' or 'g' or 'z' or 'K');
            if (isSpan && !isPart) return null;
            if ((c is 'f' or 'F' && count > 7) || (isSpan && count > (c == 'd' ? 8 : c is 'f' or 'F' ? 7 : 2))) return null;
            asks |= c is 'd' or 'M' or 'y' or 'g' or 't' or ':' or '/';
            hasZone |= c is 'z' or 'K';
            hasDay |= c is 'd' or 'M' or 'y';
            isOfThisMoment |= c == 'z' && !hasDay;
            i += isPart && c != 'K' ? count : 1;
        }
        return new Parts(asks && !isSpan, hasZone, isOfThisMoment);
    }

    /// <summary>Whether <c>DateOnly</c> or <c>TimeOnly</c> takes a format of several characters, before it is looked at once more as that of a date. In a quoted text it does not see that a character has a backslash in front of it.</summary>
    public static bool IsForOnly(string format, bool isTime)
    {
        for (int i = 0; i < format.Length; i++)
        {
            char c = format[i];
            if (c == '\\')
            {
                if (++i == format.Length) return false;
            }
            else if (c is '\'' or '"')
            {
                i = format.IndexOf(c, i + 1);
                if (i < 0) return false;
            }
            else if (isTime ? c is '/' or 'M' or 'd' or 'k' or 'y' or 'z' : c is ':' or 'F' or 'H' or 'K' or 'f' or 'h' or 'm' or 's' or 't' or 'z')
            {
                return false;
            }
        }
        return true;
    }

    /// <summary>What the library writes for a point in time in a format of several characters.</summary>
    /// <exception cref="ArgumentOutOfRangeException">The bits are no point in time.</exception>
    public static string Date(string format, ulong time, long zone)
    {
        DateTime date = new((long)(time % (1UL << 62)));
        ulong kind = time >> 62;
        CultureInfo culture = CultureInfo.InvariantCulture;
        return Write(format, isDate: true, (letter, count) => letter switch
        {
            'z' => Zone(count, kind == 1 ? 0 : zone),
            'K' => kind switch { 0 => "", 1 => "Z", _ => Zone(3, zone) },
            'H' => Number(date.Hour, Math.Min(count, 2)),
            'h' => Number(date.Hour % 12 == 0 ? 12 : date.Hour % 12, Math.Min(count, 2)),
            'm' => Number(date.Minute, Math.Min(count, 2)),
            's' => Number(date.Second, Math.Min(count, 2)),
            'f' or 'F' => Fraction(letter == 'F', count, date.Ticks),
            't' => (date.Hour < 12 ? "AM" : "PM")[..Math.Min(count, 2)],
            'd' => count <= 2 ? Number(date.Day, count) : count == 3 ? culture.DateTimeFormat.GetAbbreviatedDayName(date.DayOfWeek) : culture.DateTimeFormat.GetDayName(date.DayOfWeek),
            'M' => count <= 2 ? Number(date.Month, count) : count == 3 ? culture.DateTimeFormat.GetAbbreviatedMonthName(date.Month) : culture.DateTimeFormat.GetMonthName(date.Month),
            'y' => Number(count <= 2 ? date.Year % 100 : date.Year, count),
            'g' => "A.D.",
            _ => null,
        });
    }

    /// <summary>What the library writes for a length of time: 0 for the usual form, 1 for <c>g</c> and 2 for <c>G</c>.</summary>
    public static string Span(uint kind, long time)
    {
        UInt128 ticks = (UInt128)Int128.Abs(time);
        var days = (long)(ticks / TimeSpan.TicksPerDay);
        long rest = (long)(ticks % TimeSpan.TicksPerDay), second = rest % TimeSpan.TicksPerSecond;
        return (time < 0 ? "-" : "") + (days != 0 || kind == 2 ? Number(days, 1) + (kind == 0 ? "." : ":") : "")
            + Number(rest / TimeSpan.TicksPerHour, kind == 1 ? 1 : 2) + ":" + Number(rest / TimeSpan.TicksPerMinute % 60, 2) + ":" + Number(rest / TimeSpan.TicksPerSecond % 60, 2)
            + (second == 0 && kind != 2 ? "" : "." + Fraction(kind == 1, 7, rest));
    }

    /// <summary>The same in a format of several characters.</summary>
    public static string SpanInFormat(string format, long time)
    {
        UInt128 ticks = (UInt128)Int128.Abs(time);
        var rest = (long)(ticks % TimeSpan.TicksPerDay);
        return Write(format, isDate: false, (letter, count) => letter switch
        {
            'd' => Number((long)(ticks / TimeSpan.TicksPerDay), count),
            'h' => Number(rest / TimeSpan.TicksPerHour, count),
            'm' => Number(rest / TimeSpan.TicksPerMinute % 60, count),
            's' => Number(rest / TimeSpan.TicksPerSecond % 60, count),
            'f' or 'F' => Fraction(letter == 'F', count, rest),
            _ => null,
        });
    }

    /// <summary>The point in time that <c>DateTime</c> has as this number.</summary>
    public static DateTime TimeOf(ulong bits) => Unsafe.BitCast<ulong, DateTime>(bits);

    private static string Number(long n, int least) => n.ToString(CultureInfo.InvariantCulture).PadLeft(least, '0');

    private static string Zone(int count, long zone)
    {
        long minutes = Math.Abs(zone / TimeSpan.TicksPerMinute), hours = minutes / 60 % 24;
        return (zone < 0 ? "-" : "+") + (count <= 1 ? Number(hours, 1) : count == 2 ? Number(hours, 2) : $"{Number(hours, 2)}:{Number(minutes % 60, 2)}");
    }

    private static string Fraction(bool isShort, int count, long ticks)
    {
        string all = Number(ticks % TimeSpan.TicksPerSecond, 7)[..count];
        return isShort ? all.TrimEnd('0') : all;
    }

    private static string Write(string format, bool isDate, Func<char, int, string?> piece)
    {
        var text = new StringBuilder();
        Go(format);
        return text.ToString();

        void Go(string format)
        {
            for (int i = 0; i < format.Length;)
            {
                char c = format[i++];
                switch (c)
                {
                    case '\'' or '"':
                        for (; i < format.Length && format[i] != c; i++) text.Append(format[i] == '\\' ? format[++i] : format[i]);
                        i++;
                        continue;
                    case '\\':
                        text.Append(format[i++]);
                        continue;
                    case '%':
                        Go(format[i++].ToString());
                        continue;
                }
                int count = c == 'K' ? 1 : 1 + format.Skip(i).TakeWhile(u => u == c).Count();
                if (piece(c, count) is not { } part)
                {
                    text.Append(c);
                    continue;
                }
                i += count - 1;
                if (isDate && c == 'F' && part.Length == 0 && text.Length > 0 && text[^1] == '.') text.Length--;
                text.Append(part);
            }
        }
    }
}
