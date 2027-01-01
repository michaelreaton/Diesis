// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System.Collections;
using System.Collections.Generic;
using System.Runtime.CompilerServices;

namespace Diesis.Proving.Tests;

/// <summary>
/// An array behind an interface of a collection. Behind <c>IList&lt;object&gt;</c> a <c>string[]</c> does what the interface says for <c>object</c>, and not what it says for <c>string</c>. Behind <c>IList</c> it does something else again.
/// </summary>
internal static class ArrayAsListSamples
{
    public class Animal
    {
        public int Legs = 4;
    }

    public sealed class Dog : Animal;

    public static int WritesAnother()
    {
        ((IList<object>)new string[] { "hi" })[0] = new object();
        return 42;
    }

    public static int WritesAnotherAndReads()
    {
        string[] all = ["hi"];
        ((IList<object>)all)[0] = new object();
        return all[0].Length;
    }

    public static int WritesAbove()
    {
        ((IList<object>)new Animal[] { new() })[0] = new object();
        return 42;
    }

    public static int WritesBelow()
    {
        Animal[] all = [new()];
        ((IList<object>)all)[0] = new Dog { Legs = 3 };
        return all[0].Legs;
    }

    public static int WritesTheSame()
    {
        string[] all = ["hi"];
        ((IList<object>)all)[0] = "three";
        return all[0].Length;
    }

    public static int WritesNothing()
    {
        string?[] all = ["hi"];
        ((IList<object?>)all)[0] = null;
        return all[0]?.Length ?? -1;
    }

    public static int WhereIsAnother() => ((IList<object>)new string[] { "" }).IndexOf(new object());

    public static int WhereIsOne() => ((IList<object>)new string[] { "", "a", "b" }).IndexOf("b");

    public static bool HasAnother() => ((ICollection<object>)new string[] { "" }).Contains(new object());

    public static bool CopiesToAbove()
    {
        var to = new object[2];
        ((ICollection<object>)new string[] { "hi" }).CopyTo(to, 1);
        return to[0] is null && to[1] is "hi";
    }

    public static int Each()
    {
        int sum = 0;
        foreach (object one in (IEnumerable<object>)new string[] { "a", "bcd" }) sum = (sum * 10) + ((string)one).Length;
        return sum;
    }

    public static int Counts()
    {
        string[] all = ["a", "bcd"];
        return ((IReadOnlyCollection<object>)all).Count + ((string)((IReadOnlyList<object>)all)[1]).Length;
    }

    /// <summary>A signed number stands in the place of one without a sign.</summary>
    public static int OfOtherSign()
    {
        uint[] all = [uint.MaxValue, 7];
        ((IList<int>)(object)all)[1] = -2;
        return ((IList<int>)(object)all)[0] + (int)(all[1] >> 28);
    }

    public static int SumOfOtherSign() => CloserModelsReceivers.Sum((int[])(object)new uint[] { uint.MaxValue, 7, 1 });

    /// <summary>An array of whole numbers stands for one of the same numbers with a sign or without. To .NET a <c>bool</c> and a <c>char</c> are none, and a <c>nint</c> is no <c>long</c>.</summary>
    public static int StandsForNumbers()
    {
        object numbers = new uint[1], addresses = new nint[1], days = new System.DayOfWeek[1], truths = new bool[1], letters = new char[1];
        return (numbers is int[] ? 1 : 0) + (addresses is long[] ? 2 : 0) + (days is uint[] ? 4 : 0) + (truths is byte[] ? 8 : 0) + (letters is ushort[] ? 16 : 0) + (numbers is float[] ? 32 : 0) + (numbers is long[] ? 64 : 0) + (addresses is nuint[] ? 128 : 0);
    }

    public static int StandsForObjects()
    {
        object dogs = new Dog[1], animals = new Animal[1], rows = new int[1][], words = new string[1][];
        return (dogs is Animal[] ? 1 : 0) + (animals is Dog[] ? 2 : 0) + (rows is uint[][] ? 4 : 0) + (rows is object[] ? 8 : 0) + (words is object[][] ? 16 : 0) + (rows is object[][] ? 32 : 0) + (dogs is object[] ? 64 : 0);
    }

    /// <summary>A list of numbers cannot be written to, as it cannot grow. Behind the older interface an array says something else.</summary>
    public static int SaysWhetherItIsOnlyRead() => (((ICollection<int>)new int[1]).IsReadOnly ? 1 : 0) + (((IList)new int[1]).IsReadOnly ? 2 : 0) + (((IList)new int[1]).IsFixedSize ? 4 : 0);

    public static int Grows()
    {
        ((IList)new int[1]).Add(2);
        return 1;
    }

    public static int CountsAsCollection() => ((ICollection)new string[3]).Count;

    /// <summary>An array with two dimensions has the older interfaces as well.</summary>
    public static int CountsWithTwoSides()
    {
        object all = new int[2, 3];
        return ((ICollection)all).Count;
    }

    public static int IsOfWhatWithTwoSides()
    {
        object all = new int[2, 3];
        return (all is ICollection ? 1 : 0) + (all is IList ? 2 : 0) + (all is System.Array ? 4 : 0) + (all is ICollection<int> ? 8 : 0) + (all is int[] ? 16 : 0) + (all is System.ICloneable ? 32 : 0) + (all is string ? 64 : 0);
    }

    public static int CountsOfOneWithTwoSides(bool isFlat)
    {
        object all = isFlat ? new int[4] : new int[2, 3];
        return all is ICollection some ? some.Count : -1;
    }
}

/// <summary>What an array does behind the older interfaces, and what it says of itself. That is in the runtime and not in code that can be read, so a model can only say that it does not know it.</summary>
internal static class ArrayAsOldListSamples
{
    public static int ByPosition()
    {
        int[] all = [10, 20];
        return (int)((IList)all)[1]!;
    }

    public static int PutByPosition()
    {
        int[] all = [10, 20];
        ((IList)all)[1] = 5;
        return all[1];
    }

    public static int PutAnotherByPosition()
    {
        ((IList)new int[] { 10, 20 })[1] = "5";
        return 1;
    }

    public static int WhereIsAnotherByObject() => ((IList)new string[] { "" }).IndexOf(new object());

    public static int EachAsObject()
    {
        int sum = 0;
        foreach (object one in (IEnumerable)new int[] { 3, 4 }) sum = (sum * 10) + (int)one;
        return sum;
    }

    public static bool HasOwnText() => ((object)new int[1]).ToString() == "System.Int32[]";

    public static int WithTwoSides() => (int)((IList)new int[2, 2])[0]!;
}
