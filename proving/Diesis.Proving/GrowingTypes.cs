// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;

namespace Diesis.Proving;

/// <summary>Calls that need a longer type each time, as <c>F&lt;T&gt;</c> that calls <c>F&lt;(T, T)&gt;</c>.</summary>
/// <remarks>.NET writes the code of such a method when the program comes there. A model has all that it calls in it, and here that would have no end. So from some point on, nobody knows what the call does.</remarks>
internal static class GrowingTypes
{
    /// <summary>How often a type may stand in itself, as the list in <c>List&lt;List&lt;int&gt;&gt;</c>.</summary>
    private const int MostTimes = 2;

    /// <summary>Whether a method is called with a type that stands in itself more often than is followed, and more often than where the call is.</summary>
    public static bool Grows(CilMethod from, CilMethod to) => TimesIn(to) is > MostTimes and var times && times > TimesIn(from);

    public static bool IsTooLong(CilMethod method) => TimesIn(method) > MostTimes;

    private static int TimesIn(CilMethod method)
    {
        // Most methods have no such type at all.
        if (method.Context.OfType.Concat(method.Context.OfMethod).All(static t => t.Element is null || t.Text.Length < 5)) return 0;
        CilContext context = AnyClass.Shared(method).Method.Context;
        return context.OfType.Concat(context.OfMethod).Select(static t => TimesIn(t, [])).DefaultIfEmpty().Max();
    }

    private static int TimesIn(CilType type, Dictionary<string, int> around)
    {
        if (type.Element is not { } element) return 0;
        string name = type.Kind == CilTypeKind.Generic ? element.Text : type.Text.StartsWith(element.Text, StringComparison.Ordinal) ? type.Text[element.Text.Length..] : type.Text;
        int times = around.GetValueOrDefault(name) + 1;
        around[name] = times;
        foreach (CilType part in type.Kind == CilTypeKind.Generic ? type.Arguments : [element]) times = Math.Max(times, TimesIn(part, around));
        around[name]--;
        return times;
    }
}
