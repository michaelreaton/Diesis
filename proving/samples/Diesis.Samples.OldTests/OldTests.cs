// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Runtime.CompilerServices;
using System.Collections.Generic;
using System.Linq;
using System.Numerics;
using System.Reflection;
using System.Threading.Tasks;

namespace Diesis.Samples.OldTests;

/// <summary>Old tests, one for each way in which a test reaches the code it is about.</summary>
internal sealed class OldTests
{
    private readonly Counter _counter = new();

    public static void Sign() => Require(Integers.Sign(-5) == -1);

    public static void SignThroughHelpers()
    {
        foreach (int x in Inputs(4)) Check(x);

        static void Check(int x) => Require(Integers.Sign(x) == Math.Sign(x));
    }

    /// <summary>The method of the project that an example was copied from has changed, and only this test would notice.</summary>
    public static void SignAndMidpoint()
    {
        Sign();
        Require(Integers.Midpoint(2, 4) == 3);
    }

    public static void SignAndFail()
    {
        Sign();
        Require(false);
    }

    /// <summary>This test keeps only an object of its own class. But it asks the one that is there, and <see cref="KeepAPrice"/> can have run before.</summary>
    public static void SignOfAKeptObject()
    {
        Require(Kept.Item.Cost() < 20);
        Kept.Keep(new SignOfOne());
    }

    public static void KeepAPrice() => Kept.Keep(new Births.Price());

    private static class Kept
    {
        private static Births.IItem s_item = new SignOfOne();

        public static Births.IItem Item => s_item;

        public static void Keep(Births.IItem item) => s_item = item;
    }

    private sealed class SignOfOne : Births.IItem
    {
        public int Cost() => Integers.Sign(-5);
    }

    /// <summary>No instruction names the method that runs: the type is beside the test, and stands for a type parameter.</summary>
    public static void SignThroughATypeParameter()
    {
        Sign();
        Require(Through<Middle>(2) == 3);
    }

    /// <summary>Here the type has the method from the class above it.</summary>
    public static void SignThroughAnInheritedMethod()
    {
        Sign();
        Require(Through<InheritsTheMiddle>(2) == 3);
    }

    /// <summary>And here the type and the interface are of the project.</summary>
    public static void SignThroughATypeOfTheProject()
    {
        Sign();
        Require(Made<InterfaceCalls.MakesStruct>(2) == 7 && Made<InterfaceCalls.MakesOne>(2) == 3);
    }

    /// <summary>The code of one of the types stands in an interface that it has.</summary>
    public static void SignThroughAnInterfaceBelow()
    {
        Sign();
        Require(Gone<ForATypeParameter.GoesOn>(2) == 3 && Gone<ForATypeParameter.Goes>(2) == 3);
    }

    /// <summary>The same with a method of an object.</summary>
    public static void SignThroughAnObjectWithAnInterfaceBelow()
    {
        Sign();
        ForATypeParameter.IGoes[] both = [new ForATypeParameter.GoesOn(), new ForATypeParameter.Goes()];
        Require(both[0].Come(2) == 4 && both[1].Come(2) == 4);
    }

    /// <summary>The compiler has written the method of the property, but not the value that it gives.</summary>
    public static void SignAndAValueOfAType()
    {
        Sign();
        Require(First<ForATypeParameter.StartsInTheMiddle>() == 3);
    }

    /// <summary>And it has written <c>==</c>, which calls what a person has written.</summary>
    public static void SignAndEqualRecords()
    {
        Sign();
        Require(AreEqual(new ForATypeParameter.Parity(3), new ForATypeParameter.Parity(5)));
    }

    public static void SignAndTwoRecords()
    {
        Sign();
        Require(new ForATypeParameter.Parity(3) == new ForATypeParameter.Parity(5));
    }

    public static void SignAndTwoRecordsOfAType()
    {
        Sign();
        Require(new ForATypeParameter.ParityOf<string>("a", 3) == new ForATypeParameter.ParityOf<string>("b", 5));
    }

    public static void SignAndAWrittenProperty()
    {
        Sign();
        ForATypeParameter.Middle.Last = 7;
    }

    /// <summary>It has written all of this, for a type of which the theorem says nothing.</summary>
    public static void SignAndAPropertyOfAnotherType()
    {
        Sign();
        Require(default(Cell).Row == 0);
    }

    public static void SignAndTwoValuesOfAnotherType()
    {
        Sign();
        Cell[] two = new Cell[2];
        Require(two[0] == two[1]);
    }

    /// <summary>The code names no property.</summary>
    public static void SignAndHiddenProperties()
    {
        Sign();
        Type middle = Type.GetType("Diesis.Samples.ForATypeParameter+Middle, Diesis.Samples", throwOnError: true)!, cell = Type.GetType("Diesis.Samples.Cell, Diesis.Samples", throwOnError: true)!;
        PropertyInfo last = middle.GetProperty("Last")!;
        last.SetValue(null, 7);
        Require(last.GetValue(null) is 7);
        Require(cell.GetProperty("Row")!.GetValue(Activator.CreateInstance(cell)) is 0);
    }

    public static void PaymentsAdd()
    {
        Payment one = new(3, "euro"), other = new(5, "euro");
        Require(one.Plus(other) == other.Plus(one) && one.Plus(other).Cents == 8 && one.Currency == other.Currency);
    }

    private static int Gone<T>(int x) where T : ForATypeParameter.IGoes => T.Go(x);

    private static int First<T>() where T : ForATypeParameter.IStarts => T.First;

    private static bool AreEqual<T>(T a, T b) where T : IEqualityOperators<T, T, bool> => a == b;

    private static int Through<T>(int x) where T : IFind => T.Find(x);

    private static int Made<T>(int x) where T : InterfaceCalls.IMakes<T> => T.Make(x);

    public static void Copied() => Require(Copy.Sign(-5) == -1);

    public static void InLambda() => Require(Enumerable.Range(-3, 7).All(static x => Integers.Sign(x) == Math.Sign(x)));

    public static void AsDelegate() => Require(Enumerable.Range(-3, 7).Select(Integers.Sign).Sum() == 0);

    public static async Task Later()
    {
        await Task.Yield();
        Require(Integers.Sign(7) == 1);
    }

    public static void Iterated() => Require(Signs().Sum() == 0);

    private static IEnumerable<int> Signs()
    {
        for (int x = -3; x <= 3; x++) yield return Integers.Sign(x);
    }

    public static void InLocalType()
    {
        IComparer<int> by = new BySign();
        Require(by.Compare(-4, 4) < 0);
    }

    public static void InStaticConstructor() => Require(Expected.Value == 1);

    public static void InGenericType() => Require(new Box<int>(3).Sign(static x => x) == 1);

    public static void ThroughInterface()
    {
        IShelf[] shelves = [new Shelf(5) { Label = 2 }];
        foreach (IShelf shelf in shelves) Require(shelf.Put(3) && shelf.Free == 2 && !shelf.Put(9));
    }

    public static void ThroughUnknownObject(IShelf shelf) => Require(shelf.Put(3));

    public static void ThroughBaseType()
    {
        object shelf = new Shelf(5);
        Require(shelf.ToString() == "0 of 5");
    }

    /// <summary>Its own code names one method of the project. .NET calls the others for it.</summary>
    public static void SignAndHidden()
    {
        Sign();
        Type shelf = Type.GetType("Diesis.Samples.Shelf, Diesis.Samples", throwOnError: true)!, counter = Type.GetType("Diesis.Samples.Counter, Diesis.Samples", throwOnError: true)!;
        Require(string.Concat(Activator.CreateInstance(shelf, 5)) == "0 of 5");
        Require(counter.GetMethod("Next")!.Invoke(Activator.CreateInstance(counter), []) is 1);
    }

    /// <summary>At the same time the process does something else, which the one who asks has left there.</summary>
    public static void SignWhileOthersRun()
    {
        Sign();
        (AppContext.GetData("Diesis.Samples.Others") as Action)?.Invoke();
    }

    /// <summary>What another test may run. .NET makes one method of the four at once, and that takes it a while.</summary>
    [MethodImpl(MethodImplOptions.AggressiveOptimization)]
    public static int Busy(int x) => Takers.Through(x, static y => y + 1) + Takers.Both(x, static y => y * 3, static y => y - 7) + Takers.AtTwoPlaces(x, static y => y ^ 5);

    public static void Fields() => Require(new Counter { Count = 2 }.Count < Shelf.Largest);

    public static void GenericCode()
    {
        var drawer = new Drawer<int>();
        drawer.Add(3);
        Require(drawer.Count == 1);
    }

    public static void OverloadsProved() => Require(Overloads.Of(3) == 4 && Overloads.Of(default(Whole.Range)) == 8);

    /// <summary>C# takes the method for an int here.</summary>
    public static void OverloadOfChar() => Require(Overloads.Of('a') == 98);

    public static void OverloadOfUint() => Require(Overloads.Of(3u) == 5);

    public static void OverloadOfLong() => Require(Overloads.Of(3L) == 6);

    /// <summary>The two types have the same last name.</summary>
    public static void OverloadOfOtherRange() => Require(Overloads.Of(default(Range)) == 9);

    public static void EitherOfInt() => Require(Either.Of(true, 3, 4) == 3 && Either.Of(false, 3, 4) == 4);

    public static void EitherOfLong() => Require(Either.Of(true, 3L, 4L) == 3L && Either.Of(false, 3, 4) == 4);

    public static void EitherThroughHelper() => Require(One(3, 4) == 3);

    private static T One<T>(T a, T b) => Either.Of(true, a, b);

    public static void GivenDelegate(Func<int, int> sign) => Require(sign(-3) == -1);

    public static void SignOfGiven(int x) => Require(Integers.Sign(x) == Math.Sign(x));

    public static void Reflected() => Require(typeof(Integers).GetMethod("Sign", BindingFlags.Public | BindingFlags.Static)!.Invoke(null, [-3]) is -1);

    public void WithObjectOfTheClass() => Require(_counter.Next() == 1);

    public static void Nothing() => Require(Inputs(3).Count() == 3);

    private static IEnumerable<int> Inputs(int count) => Enumerable.Range(-count / 2, count);

    private static void Require(bool holds)
    {
        if (!holds) throw new InvalidOperationException("The old test failed.");
    }

    private sealed class BySign : IComparer<int>
    {
        public int Compare(int x, int y) => Integers.Sign(x).CompareTo(Integers.Sign(y));
    }

    private interface IFind
    {
        static abstract int Find(int x);
    }

    private readonly struct Middle : IFind
    {
        public static int Find(int x) => Integers.Midpoint(x, 4);
    }

    private class HasTheMiddle
    {
        public static int Find(int x) => Integers.Midpoint(x, 4);
    }

    private sealed class InheritsTheMiddle : HasTheMiddle, IFind;

    private static class Expected
    {
        public static readonly int Value = Integers.Sign(12);
    }

    private sealed class Box<T>(T content)
    {
        public int Sign(Func<T, int> number) => Integers.Sign(number(content));
    }
}

/// <summary>An example that somebody has copied from the project.</summary>
internal static class Copy
{
    public static int Sign(int x) => x > 0 ? 1 : x < 0 ? -1 : 0;
}

/// <summary>An old test that needs an object. A class below inherits it.</summary>
internal class SignOfAnObject
{
    public int Sign { get; } = Integers.Sign(-5);

    public void IsBelowZero(string message)
    {
        if (Sign >= 0) throw new InvalidOperationException(message);
    }
}

/// <summary>This class does more before the test that it inherits.</summary>
internal sealed class SignAfterMidpoint : SignOfAnObject
{
    public SignAfterMidpoint()
    {
        if (Integers.Midpoint(2, 4) != 3) throw new InvalidOperationException("Not in the middle.");
    }
}

/// <summary>An old test of a record, one method of which only has the mark of the compiler.</summary>
internal static class MarkedTests
{
    public static void Prices()
    {
        var price = new MarkedPrice(2) { Rate = 3 };
        price.Changed += static () => { };
        price.Tell();
        if (price.Gross(1) != 6 || price.Twice != 6 || price.More()(1) != 3 || price == new MarkedPrice(4)) throw new InvalidOperationException("A price is wrong.");
    }
}
