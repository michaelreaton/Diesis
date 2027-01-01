// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Frozen;
using System.Collections.Generic;

namespace Diesis.Proving;

/// <summary>The functions of the system behind the cultures: how a language writes numbers and dates, and in which order its words stand.</summary>
/// <remarks>
/// .NET has them in a library of its own, which asks the ICU of the machine. Another version of it answers something else, and what the user has set says which culture is asked for. What stands beside each is explained at the functions for files.
/// One that calls the code of .NET back is not in the list, but the method of .NET that calls it.
/// </remarks>
internal static partial class Surroundings
{
    private static readonly FrozenDictionary<string, Entry> s_cultures = new Dictionary<string, Entry>
    {
        ["GlobalizationNative_GetDefaultLocaleName"] = new(Effect.Number, "the name of the culture of the user", "into:1"),
        ["GlobalizationNative_GetICUVersion"] = new(Effect.Number, "which version of ICU the system has"),
        ["GlobalizationNative_GetLocaleInfoGroupingSizes"] = new(Effect.Number, OfCulture, "reads one one"),
        ["GlobalizationNative_GetLocaleInfoInt"] = new(Effect.Number, OfCulture, "reads one"),
        ["GlobalizationNative_GetLocaleInfoString"] = new(Effect.Number, OfCulture, "reads into:3 reads"),
        ["GlobalizationNative_GetLocaleName"] = new(Effect.Number, "the name that the system has for a culture", "reads into:2"),
        ["GlobalizationNative_GetLocaleTimeFormat"] = new(Effect.Number, OfCulture, "reads into:3"),
        ["GlobalizationNative_GetLocales"] = new(Effect.Number, "which cultures the system has", "into:1"),
        ["GlobalizationNative_IsPredefinedLocale"] = new(Effect.Number, "whether the system has a culture", "reads"),

        // ---- calendars ------------------------------------------------------------------------
        ["GlobalizationNative_GetCalendarInfo"] = new(Effect.Number, OfCalendar, "reads into:4"),
        ["GlobalizationNative_GetCalendars"] = new(Effect.Number, "which calendars a culture has", "reads into:2"),
        ["GlobalizationNative_GetJapaneseEraStartDate"] = new(Effect.Number, "when a Japanese era began", "one one one"),
        ["GlobalizationNative_GetLatestJapaneseEra"] = new(Effect.Number, "the number of the last Japanese era"),

        // ---- the order of words ---------------------------------------------------------------
        ["GlobalizationNative_CloseSortHandle"] = new(Effect.Nothing, OfOrder),
        ["GlobalizationNative_CompareString"] = new(Effect.Number, OfOrder, "reads reads"),
        ["GlobalizationNative_EndsWith"] = new(Effect.Number, OfOrder, "reads reads one"),
        ["GlobalizationNative_GetSortHandle"] = new(Effect.Number, OfOrder, "reads one"),
        ["GlobalizationNative_GetSortKey"] = new(Effect.Number, OfOrder, "reads into:4"),
        ["GlobalizationNative_GetSortVersion"] = new(Effect.Number, "which version of ICU the system has"),
        ["GlobalizationNative_IndexOf"] = new(Effect.Number, OfOrder, "reads reads one"),
        ["GlobalizationNative_LastIndexOf"] = new(Effect.Number, OfOrder, "reads reads one"),
        ["GlobalizationNative_StartsWith"] = new(Effect.Number, OfOrder, "reads reads one"),

        // ---- letters --------------------------------------------------------------------------
        ["GlobalizationNative_ChangeCase"] = new(Effect.Nothing, OfLetters, "reads into:3"),
        ["GlobalizationNative_ChangeCaseInvariant"] = new(Effect.Nothing, OfLetters, "reads into:3"),
        ["GlobalizationNative_ChangeCaseTurkish"] = new(Effect.Nothing, OfLetters, "reads into:3"),
        ["GlobalizationNative_IsNormalized"] = new(Effect.Number, OfLetters, "reads"),
        ["GlobalizationNative_NormalizeString"] = new(Effect.Number, OfLetters, "reads into:4"),
        ["GlobalizationNative_ToAscii"] = new(Effect.Number, "how a name with other letters stands on the network", "reads into:4"),
        ["GlobalizationNative_ToUnicode"] = new(Effect.Number, "how a name with other letters stands on the network", "reads into:4"),

        // ---- time zones -----------------------------------------------------------------------
        ["GlobalizationNative_GetTimeZoneDisplayName"] = new(Effect.Number, NameOfZone, "reads reads into:4"),
        ["GlobalizationNative_IanaIdToWindowsId"] = new(Effect.Number, NameOfZone, "reads into:2"),
        ["GlobalizationNative_WindowsIdToIanaId"] = new(Effect.Number, NameOfZone, "reads into:3"),
    }.ToFrozenDictionary(StringComparer.Ordinal);

    private const string OfCulture = "what the system knows of a culture", OfCalendar = "what the system knows of a calendar", OfOrder = "in which order the words of a language stand", OfLetters = "which letters belong together";
}
