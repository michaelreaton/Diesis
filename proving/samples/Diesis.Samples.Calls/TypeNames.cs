// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Text;

namespace Diesis.Samples.Calls;

/// <summary>Types as texts. Of a type that the code names a model says each character.</summary>
public static class TypeNameSamples
{
    public static string OfTypesInTheCode() => typeof(StringBuilder).Name + typeof(StringBuilder).FullName + typeof(Dictionary<int, string[]>) + typeof(Dictionary<int, string>.Enumerator).Name + typeof(int[]).FullName + typeof(List<>).FullName;

    public static string OfSpaces() => $"{typeof(MadeTextSamples).Namespace}|{typeof(EnumTextSamples.Paint).Namespace}|{typeof(EnumTextSamples.Paint[])}";

    public static string OfAnObject(object a) => a.GetType().Name + "|" + a.GetType().FullName + "|" + a.GetType().Namespace + "|" + a.GetType();

    public static string OfAnObjectOfAKnownClass(object a) => a is string text ? text.GetType().Name + a.GetType().FullName : "";

    public static bool IsTheNameOfAnObject(object a, string b) => a.GetType().Name == b;

    public static string WithTheLibrary() => typeof(List<int>).FullName + typeof(int).AssemblyQualifiedName + typeof(List<>);

    public static bool HasNoFullName(Type a) => a.FullName is null;

    public static string LongestOfTwo(Type a, string b) => a.Namespace is { } space && space.Length >= b.Length ? space : b;

    public static string OfAGivenType(Type a) => (a.FullName ?? "none") + a.Name + (a.Namespace is null);
}

/// <summary>Arrays whose elements are of a type that is given as an object.</summary>
public static class ArrayOfTypeSamples
{
    public static Array OfAGivenType(Type a, sbyte length) => Array.CreateInstance(a, length);

    public static int LengthOf(Type a, byte length) => Array.CreateInstance(a, length).Length;

    public static string[] OfTexts(sbyte length) => (string[])Array.CreateInstance(typeof(string), length);

    public static object?[] OfTheClassOf(object a)
    {
        var made = (object?[])Array.CreateInstance(a.GetType(), 2);
        made[0] = a;
        return made;
    }

    public static Exception?[] OfExceptions(Exception a, Exception b)
    {
        var made = (Exception?[])Array.CreateInstance(a.GetType(), 2);
        made[1] = b;
        return made;
    }

    public static (int, string)[] OfPairs(string a)
    {
        var made = ((int, string)[])Array.CreateInstance(typeof((int, string)), 2);
        made[1] = (a.Length, a);
        return made;
    }

    public static Array OfSpans() => Array.CreateInstance(typeof(Span<int>), 0);

    /// <summary>In the variable for an array of the enum there can be one of <c>int</c>, or of <c>uint</c>. It says so when it is asked.</summary>
    public static int WhichIsAmongDays(object a) => a is not DayOfWeek[] days ? 0 : days.GetType() == typeof(DayOfWeek[]) ? 1 : days.GetType() == typeof(int[]) ? 2 : 3;

    public static bool IsStillOfNumbers(object a) => ((DayOfWeek[])a).GetType() != typeof(DayOfWeek[]);

    public static Array OfADeclaration() => Array.CreateInstance(typeof(List<>), 0);

    public static Array OfNothing() => Array.CreateInstance(typeof(void), 0);

    public static bool IsOfObjects(Type a) => Array.CreateInstance(a, 1) is object[] { Length: 1 } made && made[0] is null;
}
