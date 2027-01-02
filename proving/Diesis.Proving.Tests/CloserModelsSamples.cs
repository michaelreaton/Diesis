// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;

namespace Diesis.Proving.Tests;

/// <summary>Methods that call what they are given. The private classes of others are not known to them.</summary>
internal static class CloserModelsReceivers
{
    public static T? Largest<T>(T[] all, IComparer<T> by)
        where T : class
    {
        T? found = null;
        foreach (T one in all) if (found is null || by.Compare(one, found) > 0) found = one;
        return found;
    }

    public static int Count(int[] all, Func<int, bool> isIt)
    {
        int count = 0;
        foreach (int one in all) if (isIt(one)) count++;
        return count;
    }

    public static int PutEverywhere(IList<object?> list, object? given)
    {
        for (int i = 0; i < list.Count; i++) list[i] = given;
        return list.Count;
    }

    public static int CountOld(System.Collections.ICollection all)
    {
        int count = 0;
        for (int i = 0; i < 2; i++) count += all.Count;
        return count;
    }

    public static int Sum(IEnumerable<int> all)
    {
        int sum = 0;
        foreach (int one in all) sum += one;
        return sum;
    }
}

/// <summary>Methods that hand an object or a lambda of their own to another method, which calls it. In its own model, this other method does not know what it is given, see <see cref="CloserModelsReceivers"/>.</summary>
internal static class CloserModelsSamples
{
    private sealed class ByLength : IComparer<string>
    {
        public int Compare(string? x, string? y) => (x?.Length ?? -1).CompareTo(y?.Length ?? -1);
    }

    /// <summary>Has another one in it, which comes to its own call.</summary>
    private sealed class Backwards(IComparer<string> by) : IComparer<string>
    {
        public int Compare(string? x, string? y) => by.Compare(y, x);
    }

    internal abstract class Sound
    {
        public abstract bool IsHeard(int far);
    }

    private sealed class Bell : Sound
    {
        public override bool IsHeard(int far) => far < 100;
    }

    private sealed class Horn(int most) : Sound
    {
        public override bool IsHeard(int far) => far < most;
    }

    public static string? Longest(string[] all) => CloserModelsReceivers.Largest(all, new ByLength());

    /// <summary>It uses the other method in the same way.</summary>
    public static int LengthOfLongest(string[] all) => CloserModelsReceivers.Largest(all, new ByLength())?.Length ?? 0;

    public static string? Shortest(string[] all) => CloserModelsReceivers.Largest(all, new Backwards(new ByLength()));

    /// <summary>Both are arrays, and only one of them is an <c>int[]</c>.</summary>
    public static int CountOfEither(bool isFlat, int[] flat, int[,] table) => CloserModelsReceivers.CountOld(isFlat ? flat : table);

    public static int Even(int[] all) => CloserModelsReceivers.Count(all, static n => n % 2 == 0);

    public static int Above(int[] all, int least) => CloserModelsReceivers.Count(all, n => n > least);

    /// <summary>A delegate of a virtual method. Which one that is, the class of the object says.</summary>
    public static int Heard(int[] all, bool isBell) => CloserModelsReceivers.Count(all, (isBell ? new Bell() : (Sound)new Horn(all.Length)).IsHeard);

    private static IEnumerable<int> Doubled(int[] all)
    {
        foreach (int one in all) yield return 2 * one;
    }

    public static int SumOfDoubled(int[] all) => CloserModelsReceivers.Sum(Doubled(all));

    /// <summary>A method of .NET calls the lambda.</summary>
    public static int FirstAbove(List<int> all, int least) => all.FindIndex(n => n > least);

    private static int Down(int from, Func<int, int> next) => from <= 0 ? 0 : 1 + Down(next(from), next);

    /// <summary>It calls itself with what it was given.</summary>
    public static int Steps(int from) => Down(from & 15, static n => n - 2);

    /// <summary>It calls itself, and the other way hands over a lambda.</summary>
    public static int Nested(int[] all, int depth) => depth <= 0 ? CloserModelsReceivers.Count(all, static n => n > 2) : Nested(all, (depth & 3) - 1) + 1;

    /// <summary>The list can be an array that takes no other object than a text.</summary>
    public static int PutThere(int which, object? given)
    {
        IList<object?> all = new object?[1];
        if (which == 1) all = new string?[1];
        if (which == 2) all = new Sound?[2];
        if (which == 3) all = new List<object?> { given, which };
        // The one that puts it there asks for no such class by itself.
        if (which == 4) all = new System.Collections.ObjectModel.Collection<object?> { given, which };
        return CloserModelsReceivers.PutEverywhere(all, given);
    }
}
