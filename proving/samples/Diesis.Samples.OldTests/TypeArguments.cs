// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;

namespace Diesis.Samples.OldTests;

/// <summary>What an old test does with an object of a generic type. Each call here names a method of an interface or of .NET, and only the object says with which type argument it is.</summary>
internal static class TypeArguments
{
    public static int KeptNumber() => ((NullWays.IHas<int>)new NullWays.Keeps<int>(5)).Value;
    public static string KeptText() => ((NullWays.IHas<string>)new NullWays.Keeps<string>("5")).Value;

    /// <summary>No structure has a place for an <c>Action</c>.</summary>
    public static Action KeptAction() => ((NullWays.IHas<Action>)new NullWays.Keeps<Action>(static () => { })).Value;

    public static int HashOfANumber() { object line = new Line<int>(1, 2); return line.GetHashCode(); }
    public static int HashOfAText() { object line = new Line<string>("1", 2); return line.GetHashCode(); }

    public static bool AreEqualNumbers() { Sheet<int> one = new(1, 2), other = new(1, 2); return one.Equals(other) && one == other; }
    public static bool AreEqualTexts() { Sheet<string> one = new("1", 2), other = new("1", 2); return one.Equals(other) && one == other; }
    public static bool IsThePageOfANumber() { Page<int> one = new(1), other = new(1); return one.Equals(other) && one == other; }
    public static bool IsThePageOfAText() { Page<string> one = new("1"), other = new("1"); return one.Equals(other) && one == other; }

    /// <summary>The object comes from elsewhere. The one with a text in it, which is made here, has nothing to do with it.</summary>
    public static int OfAnUnknownObject(NullWays.IHas<int> has) => new NullWays.Keeps<string>("5").Get().Length + has.Value;
}
