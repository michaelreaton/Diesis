// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Concurrent;
using System.Globalization;
using System.Linq;
using System.Reflection;
using System.Text;

namespace Diesis.Proving.Tests;

/// <content>What .NET and the library of the system say of texts and cultures.</content>
internal sealed partial class RealMemory
{
    public ulong KeptNumber(ulong number) => NumberOf(number.ToString(CultureInfo.InvariantCulture));

    /// <summary>What .NET keeps for a type. A collection lets go of it when nobody else has it, and then the names of an enum are new objects.</summary>
    private static readonly ConcurrentDictionary<Type, object?> s_kept = new();

    public ulong KeptName(string type, string name)
    {
        Type of = TypeNamed(type) ?? throw new NotSupportedException($"the names of {type}");
        s_kept.GetOrAdd(of, static t => t.GetType().GetProperty("Cache", BindingFlags.Instance | BindingFlags.NonPublic)!.GetValue(t));
        return NumberOf(Enum.GetNames(of).First(n => n == name));
    }

    public string? TypeText(ulong type, string question) => question == "ToString" ? _objects[type].ToString() : (string?)typeof(Type).GetProperty(question)!.GetValue(_objects[type]);

    public ulong KeptTypeText(ulong type, string question)
    {
        s_kept.GetOrAdd((Type)_objects[type], static t => t.GetType().GetProperty("Cache", BindingFlags.Instance | BindingFlags.NonPublic)!.GetValue(t));
        return TypeText(type, question) is { } text ? NumberOf(text) : 0;
    }

    public ulong CurrentCulture => NumberOf(RealCultures.Asked(CultureInfo.CurrentCulture));

    public ulong PartOf(ulong culture, string property) => NumberOf(typeof(CultureInfo).GetProperty(property)!.GetValue((CultureInfo)_objects[culture])!);

    public string InCase(ulong? letters, bool isLarge, string text)
    {
        TextInfo of = letters is { } number ? (TextInfo)_objects[number] : CultureInfo.InvariantCulture.TextInfo;
        return isLarge ? of.ToUpper(text) : of.ToLower(text);
    }

    public bool HasPlainLetters(ulong letters) => (bool)typeof(TextInfo).GetProperty("IsAsciiCasingSameAsInvariant", BindingFlags.Instance | BindingFlags.NonPublic)!.GetValue(_objects[letters])!;

    private delegate char OfCharacter(char letter);

    private delegate uint OfLetter(uint letter);

    private static readonly bool s_hasNoTables = (bool)typeof(object).Assembly.GetType("System.Globalization.GlobalizationMode", throwOnError: true)!.GetProperty("Invariant", BindingFlags.Static | BindingFlags.NonPublic)!.GetValue(null)!;

    public bool HasNoCultures => s_hasNoTables;

    /// <summary>Null where this version of .NET has no such method. .NET 10 has none for the small letters of a comparison, and asks for none.</summary>
    private static T? Inside<T>(string type, string method, Type parameter) where T : Delegate
        => typeof(object).Assembly.GetType("System.Globalization." + type, throwOnError: true)!.GetMethod(method, BindingFlags.Static | BindingFlags.Public | BindingFlags.NonPublic, [parameter])?.CreateDelegate<T>();

    private static readonly OfCharacter?[] s_ordinal = [.. new[] { "ToLower", "ToUpper" }.Select(static name => Inside<OfCharacter>(s_hasNoTables ? "InvariantModeCasing" : "OrdinalCasing", name, typeof(char)))];
    private static readonly OfLetter?[] s_unicode = [.. new[] { "ToLower", "ToUpper" }.Select(static name => Inside<OfLetter>("CharUnicodeInfo", name, typeof(uint)))];

    public uint UnicodeLetter(bool isLarge, uint letter) => s_unicode[isLarge ? 1 : 0]!(letter);

    public string OrdinalInCase(bool isLarge, string text)
    {
        var made = new StringBuilder();
        for (int i = 0; i < text.Length; i++)
        {
            if (char.IsSurrogatePair(text, i)) made.Append(char.ConvertFromUtf32((int)UnicodeLetter(isLarge, (uint)char.ConvertToUtf32(text, i++))));
            else made.Append(s_ordinal[isLarge ? 1 : 0]!(text[i]));
        }
        return made.ToString();
    }

    public int CompareTexts(ulong order, uint options, string a, string b) => ((CompareInfo)_objects[order]).Compare(a, b, (CompareOptions)options);

    public (int Index, int Length) IndexInCulture(ulong order, uint options, bool fromEnd, bool isAtEdge, string a, string b)
    {
        var of = (CompareInfo)_objects[order];
        int length;
        if (isAtEdge) return (fromEnd ? of.IsSuffix(a, b, (CompareOptions)options, out length) : of.IsPrefix(a, b, (CompareOptions)options, out length)) ? (0, length) : (-1, length);
        return (fromEnd ? of.LastIndexOf(a, b, (CompareOptions)options, out length) : of.IndexOf(a, b, (CompareOptions)options, out length), length);
    }

    public ulong InvariantFormat(bool isForDates) => NumberOf(isForDates ? DateTimeFormatInfo.InvariantInfo : NumberFormatInfo.InvariantInfo);

    public long LocalZone(ulong time) => TimeZoneInfo.Local.GetUtcOffset(DateTexts.TimeOf(time)).Ticks;

    public (uint Status, string Text) DateInCulture(ulong dates, string format, ulong time, long zone)
    {
        var of = (DateTimeFormatInfo)_objects[dates];
        DateTime at = DateTexts.TimeOf(time);
        try
        {
            return (0, zone == long.MinValue ? at.ToString(format, of) : new DateTimeOffset(at.Ticks, new TimeSpan(zone)).ToString(format, of));
        }
        catch (FormatException)
        {
            return (1, "");
        }
        catch (ArgumentOutOfRangeException)
        {
            return (2, "");
        }
    }
}
