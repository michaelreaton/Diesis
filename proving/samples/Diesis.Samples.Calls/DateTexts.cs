// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Globalization;
using System.Text;

namespace Diesis.Samples.Calls;

/// <summary>Dates and lengths of time as texts. A model of these says each character itself, or asks the culture and the clock of the machine.</summary>
public static class DateSamples
{
    public static string WithNames(DateTime a) => a.ToString("dddd, d MMMM yyy hh:mm tt", CultureInfo.InvariantCulture) + a.ToString("ddd MMM y gg", CultureInfo.InvariantCulture);

    public static string WithTheZone(DateTime a) => a.ToString("yyyy-MM-ddTHH:mm:ss.FFFFFFFK", CultureInfo.InvariantCulture);

    public static string WithTheZoneBehindADay(DateTime a) => a.ToString("d.M HH zz", CultureInfo.InvariantCulture);

    public static string InFormatsOfOneLetter(DateTime a) => $"{a:o} {a:s} {a:u} {a:R} {a:d} {a:F} {a:M} {a:y}";

    public static string InFormatsOfOneLetterAlwaysTheSame(DateTime a) => string.Create(CultureInfo.InvariantCulture, $"{a}|{a:D}|{a:f}|{a:F}|{a:g}|{a:G}|{a:M}|{a:t}|{a:T}|{a:Y}");

    public static string ByTheirNames(DateTime a) => a.ToShortDateString() + a.ToLongDateString() + a.ToShortTimeString() + a.ToLongTimeString();

    public static string WithQuotes(DateTime a) => a.ToString("'day' d \"of\" \\d %h yyyyyy'\\''", CultureInfo.InvariantCulture);

    public static string InNoFormat(DateTime a) => a.ToString("fffffffff");

    public static string OfADateWithAnOffset(DateTimeOffset a) => $"{a:o} {a:u} {a:r} {a:s} {a:HHmmss zzz z}";

    public static string OfADateWithAnOffsetInACulture(DateTimeOffset a) => a + a.ToString(CultureInfo.InvariantCulture) + a.ToString("yyyy/MM K", CultureInfo.InvariantCulture);

    public static string OfADay(DateOnly a) => a + a.ToString("o") + a.ToString("yyyy-MM", CultureInfo.InvariantCulture) + a.ToString("R") + a.ToString("D");

    public static string OfAClock(TimeOnly a) => a + a.ToString("r") + a.ToString("HH:mm", CultureInfo.InvariantCulture) + a.ToString("o") + a.ToString("T");

    public static string OfAClockWithADay(TimeOnly a) => a.ToString("dd HH", CultureInfo.InvariantCulture);

    public static string OfALength(TimeSpan a) => a + a.ToString("g", CultureInfo.InvariantCulture) + a.ToString(@"d\.hh\:mm\:ss\.FFF") + a.ToString("G", CultureInfo.InvariantCulture);

    public static string OfALengthInNoFormat(TimeSpan a) => a.ToString("HH:mm");

    public static string OfWhatMayBeThere(DateTime? a, TimeSpan? b) => $"{a:yyyy}|{b}|{a,30:s}";

    public static string OfObjectsOfKnownClasses(object a) => a is DateTime b ? $"{b:T}" : a is TimeSpan c ? c.ToString() : a is DateOnly ? $"{(DateOnly)a:O}" : "";

    public static string InAFormatWithHoles(DateTime a) => string.Format(CultureInfo.InvariantCulture, "{0:d}{0:t}-{1}", a, a - a.Date);
}
