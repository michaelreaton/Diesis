// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Drawing;

namespace Diesis.Samples.Calls;

/// <summary>Methods that end with a message of .NET in which something of the program stands. Nobody knows the words, since they are in the language of the user.</summary>
public static class MessageSamples
{
    public static int WithANumber(int a)
    {
        ArgumentOutOfRangeException.ThrowIfNegative(a);
        return a;
    }

    public static ulong WithNumbersThatHaveNoSign(ulong a, ulong b)
    {
        ArgumentOutOfRangeException.ThrowIfGreaterThan(a, b);
        return b - a;
    }

    public static int WithAText(string a)
    {
        var all = new Dictionary<string, int> { { "a", 1 }, { a, 2 } };
        return all.Count;
    }

    /// <summary>The message names the number and its two limits.</summary>
    public static int WithARow(int a) => Color.FromArgb(a, 1, 2).R;

    public static int WithAnyObject(object a)
    {
        var all = new Dictionary<object, int> { { a, 1 }, { a, 2 } };
        return all.Count;
    }
}
