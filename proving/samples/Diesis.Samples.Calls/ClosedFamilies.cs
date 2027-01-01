// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System.Runtime.InteropServices;

namespace Diesis.Samples.Calls;

/// <summary>Types of which the assembly has every class that there can be, and some that look so and are not.</summary>
internal static class ClosedFamilies
{
    private abstract class Step;

    private sealed class Up : Step;

    private class Down : Step;

    private abstract class Aside : Step;

    private sealed class Left : Aside;

    /// <summary>A struct can be behind an interface as well.</summary>
    private interface IPart;

    private sealed class Wheel : IPart;

    private readonly struct Bolt : IPart;

    private sealed class Alone;

    /// <summary>What this is derived from stands in another assembly.</summary>
    private sealed class OfElsewhere : System.Net.EndPoint;

    /// <summary>Nobody else can call its constructor.</summary>
    public abstract class Shape
    {
        private Shape()
        {
        }

        public sealed class Circle : Shape;

        private sealed class Square : Shape;
    }

    /// <summary>A class of this can be made elsewhere, as the one below it has a constructor for everybody.</summary>
    public abstract class Tree
    {
        private Tree()
        {
        }

        public class Leaf : Tree;
    }

    /// <summary>Nobody else sees the interface. But who derives from the class has it too.</summary>
    private interface IHidden;

    public class Shown : IHidden;

    private interface IHiddenOfAbstract;

    public abstract class ShownAbstract : IHiddenOfAbstract;

    private sealed class Hiding : IHiddenOfAbstract;

    private interface IOnlySealed;

    public sealed class ShownSealed : IOnlySealed;

    private abstract class Chain<T>;

    private sealed class Link<T> : Chain<T>;

    private sealed class NumberLink : Chain<int>;

    private sealed class TextLink : Chain<string>;

    /// <summary>There is a pair for each type that somebody takes for its second part.</summary>
    private abstract class Row<T>;

    private sealed class Pair<T, TOther> : Row<T>;

    /// <summary>What takes any object can stand for what takes texts.</summary>
    private interface ITakes<in T>;

    private sealed class TakesAll : ITakes<object>;

    /// <summary>The tests are a friend of this assembly.</summary>
    internal interface IForFriends;

    private sealed class Friend : IForFriends;

    /// <summary>Who derives from it sees what is protected in it.</summary>
    public class Holder
    {
        protected abstract class ForFamily;

        private sealed class Child : ForFamily;
    }

    /// <summary>The object can be one of another program.</summary>
    [ComImport, Guid("4D3B6A0E-50B1-4B7A-9E0B-0B1D5B8D2A11")]
    private interface IOfAnotherProgram;

    private sealed class Own : IOfAnotherProgram;

    /// <summary>An object of any class can say that it has this interface, and .NET then takes the methods from the one below.</summary>
    private interface ITakenOn;

    [DynamicInterfaceCastableImplementation]
    private interface ITakenOnByOthers : ITakenOn;

    private sealed class Taken : ITakenOn;

    /// <summary>Methods that call such objects.</summary>
    internal static class Calls
    {
        /// <summary>Nobody else can have a class below it. Nothing says what stands in an element of an array, but it can be only these.</summary>
        private abstract class Move
        {
            public abstract int After(int at);

            public virtual int Twice(int at) => After(After(at));
        }

        private sealed class Up(int by) : Move
        {
            public override int After(int at) => at + by;
        }

        private class Turn : Move
        {
            public override int After(int at) => -at;

            public override int Twice(int at) => at;
        }

        private sealed class HalfTurn : Turn
        {
            public override int After(int at) => at / 2;
        }

        public static int AfterMoves(int at, int first)
        {
            Move[] all = [new Up(2), new Turn(), new HalfTurn(), new Up(-7)];
            int place = at;
            for (int i = first & 3; i < all.Length; i++) place = all[i].After(all[i].Twice(place));
            return place;
        }

        private interface IWeighs
        {
            int Weight { get; }
        }

        private sealed class Box(int weight) : IWeighs
        {
            public int Weight => weight;
        }

        private readonly struct Letter(int pages) : IWeighs
        {
            public int Weight => pages * 5;
        }

        public static int WeightOfAll(int number)
        {
            IWeighs[] all = [new Box(number), new Letter(3), new Letter(number)];
            int weight = 0;
            foreach (IWeighs one in all) weight = (weight * 3) + one.Weight;
            return weight;
        }

        private abstract class Cell<T>
        {
            public abstract T? Top { get; }
        }

        private sealed class Full<T>(T top) : Cell<T>
        {
            public override T Top => top;
        }

        private sealed class Empty<T> : Cell<T>
        {
            public override T? Top => default;
        }

        private sealed class Seven : Cell<int>
        {
            public override int Top => 7;
        }

        public static int TopOfAll(int number)
        {
            Cell<int>[] all = [new Full<int>(number), new Empty<int>(), new Seven()];
            int top = 0;
            foreach (Cell<int> one in all) top = (top * 10) + one.Top;
            return top;
        }

        /// <summary>A family of one class: its objects are of that class, as those of a sealed one.</summary>
        private abstract class Single
        {
            public abstract int Number { get; }
        }

        private class TheOnly(int number) : Single
        {
            public override int Number => number + 1;
        }

        public static int NumberOfSingle(int number)
        {
            Single[] all = [new TheOnly(number)];
            return all[0].Number + (all[0].GetType() == typeof(TheOnly) ? 100 : 0);
        }
    }
}
