// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Globalization;
using System.Linq;
using System.Reflection;
using System.Runtime.CompilerServices;

namespace Diesis.Proving.Tests;

/// <summary>Cultures that a method can be given. .NET looks up what it keeps of one at the first question, so all of it was asked for before.</summary>
internal static class RealCultures
{
    /// <summary>It stands before the cultures below, which are asked while this class starts.</summary>
    private static readonly ConditionalWeakTable<CultureInfo, object> s_asked = [];

    private static readonly Type[] s_types = [typeof(CultureInfo), typeof(NumberFormatInfo), typeof(DateTimeFormatInfo), typeof(TextInfo), typeof(CompareInfo)];

    /// <summary>A culture in which a number below zero has another sign. It is there without the tables of the system, too.</summary>
    public static CultureInfo WithOtherSign { get; } = Other();

    /// <summary>The invariant one, the one above, and some that the system has: with a comma in a number, with other small letters, with another order.</summary>
    public static IReadOnlyList<CultureInfo> All { get; } = [Asked(CultureInfo.InvariantCulture), WithOtherSign, .. new[] { "de-DE", "tr-TR", "sv-SE", "fa-IR" }.Select(Named).OfType<CultureInfo>()];

    /// <summary>Asks a culture for all that it has, so that .NET has nothing more to look up later.</summary>
    public static CultureInfo Asked(CultureInfo culture)
    {
        if (s_asked.TryGetValue(culture, out _)) return culture;
        foreach (object part in new object[] { culture, culture.NumberFormat, culture.DateTimeFormat, culture.TextInfo, culture.CompareInfo })
            foreach (PropertyInfo property in part.GetType().GetProperties(BindingFlags.Instance | BindingFlags.Public).Where(static p => p.CanRead && p.GetIndexParameters().Length == 0)) property.GetValue(part);
        // The first exception with a message lets .NET look for it in the language of the user.
        _ = culture.TextInfo.ToUpper("i\u00E4") + culture.TextInfo.ToLower("I\u00C4") + (-1.5).ToString(culture) + new ArgumentNullException(culture.Name).Message;
        _ = double.TryParse("x", NumberStyles.Any, culture, out _) || double.TryParse("x"u8, NumberStyles.Any, culture, out _) || double.NaN.TryFormat(new byte[40], out _, "C", culture);
        s_asked.AddOrUpdate(culture, culture);
        return culture;
    }

    /// <summary>A culture, or what one has for numbers, dates, letters and the order of texts. Null for another type.</summary>
    public static object? Make(Type type, Random random)
    {
        if (!s_types.Contains(type)) return null;
        CultureInfo culture = random.Next(3) == 0 ? Asked(CultureInfo.CurrentCulture) : All[random.Next(All.Count)];
        return type == typeof(CultureInfo) ? culture : type == typeof(NumberFormatInfo) ? culture.NumberFormat : type == typeof(DateTimeFormatInfo) ? culture.DateTimeFormat : type == typeof(TextInfo) ? culture.TextInfo : culture.CompareInfo;
    }

    private static CultureInfo Other()
    {
        var culture = (CultureInfo)CultureInfo.InvariantCulture.Clone();
        culture.NumberFormat.NegativeSign = "\u2212";
        return Asked(culture);
    }

    /// <summary>Null where the system has no tables.</summary>
    private static CultureInfo? Named(string name)
    {
        try
        {
            return Asked(CultureInfo.GetCultureInfo(name));
        }
        catch (CultureNotFoundException)
        {
            return null;
        }
    }
}
