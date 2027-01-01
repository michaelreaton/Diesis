// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Collections.ObjectModel;
using System.Linq;

namespace Diesis.Samples.Calls;

/// <summary>Objects that anybody can make with a part of their own, and who made the one that is asked.</summary>
internal static partial class WhoDecidesSamples
{
    public sealed class Framed
    {
        private readonly Frame _frame = new(new Triangle());

        public int Corners() => _frame.Corners();
    }

    public sealed class FramedAs(IShape shape)
    {
        private readonly Frame _frame = new(shape);

        public int Corners() => _frame.Corners();
    }

    /// <summary>One is made here when nobody brings one.</summary>
    public sealed class FramedOr(Frame? frame)
    {
        private readonly Frame _frame = frame ?? new(new Triangle());

        public int Corners() => _frame.Corners();
    }

    private static Frame FrameOf(IShape shape) => new(shape);

    /// <summary>The frame is made by a method that others call as well.</summary>
    public sealed class FramedFor
    {
        private readonly Frame _frame = FrameOf(new Triangle());

        public int Corners() => _frame.Corners();
    }

    public sealed class FramedForAs(IShape shape)
    {
        private readonly Frame _frame = FrameOf(shape);

        public int Corners() => _frame.Corners();
    }

    /// <summary>The last frame that was asked for is kept, and another call can have made it.</summary>
    public static class Kept
    {
        private static Frame? s_last;

        public static Frame Of(IShape shape) => s_last ??= new(shape);

        public static int Corners() => Of(new Triangle()).Corners();
    }

    /// <summary>What is in it can be changed by whoever has it.</summary>
    public sealed class Box
    {
        public IShape Shape { get; set; } = new Triangle();

        public Box Same() => this;
    }

    /// <summary>Everybody can ask for the box.</summary>
    public sealed class Boxed
    {
        public Box Own { get; } = new();

        public int Corners() => Own.Shape.Corners();
    }

    public interface ITaker
    {
        void Take(Box box);
    }

    /// <summary>Nobody can ask for the box of one of these, but each of them gives it away in some way.</summary>
    public sealed class Leaks
    {
        private readonly Box _out = new(), _taken = new(), _listed = new(), _caught = new(), _walked = new(), _copied = new(), _paired = new(), _said = new(), _inArray = new();

        private readonly Registered _registered = new();

        private readonly List<Box> _all = [];

        private readonly Box[] _array = new Box[1];

        private (Box, int) _pair;

        public event Action<Box>? Said;

        public void GiveOut(out Box box) => box = _out;

        public void GiveTo(ITaker taker) => taker.Take(_taken);

        public IReadOnlyList<Box> Listed()
        {
            _all.Add(_listed);
            return _all;
        }

        public Func<Box> Caught()
        {
            Box box = _caught;
            return () => box;
        }

        public IEnumerable<Box> Walked()
        {
            yield return _walked;
        }

        public Box Copied() => _copied.Same();

        public (Box, int) Paired()
        {
            _pair = (_paired, 1);
            return _pair;
        }

        public void Say() => Said?.Invoke(_said);

        public Box[] InArray()
        {
            _array[0] = _inArray;
            return _array;
        }

        public int Corners(int which) => (which switch
        {
            0 => _out,
            1 => _taken,
            2 => _listed,
            3 => _caught,
            4 => _walked,
            5 => _copied,
            6 => _paired,
            7 => _said,
            _ => _inArray,
        }).Shape.Corners();

        public int OfOut() => _out.Shape.Corners();

        public int OfTaken() => _taken.Shape.Corners();

        public int OfListed() => _listed.Shape.Corners();

        public int OfCaught() => _caught.Shape.Corners();

        public int OfWalked() => _walked.Shape.Corners();

        public int OfCopied() => _copied.Shape.Corners();

        public int OfPaired() => _paired.Shape.Corners();

        public int OfSaid() => _said.Shape.Corners();

        public int OfInArray() => _inArray.Shape.Corners();

        public int OfRegistered() => _registered.Shape.Corners();
    }

    /// <summary>Each one can be found by everybody as soon as it is made.</summary>
    public sealed class Registered
    {
        public static Registered? Last { get; private set; }

        public Registered() => Last = this;

        public IShape Shape { get; set; } = new Triangle();
    }

    /// <summary>Has a box that nobody else has, and puts a shape in it that is there.</summary>
    public sealed class Holds
    {
        private readonly Box _own = new();

        private Box? _same;

        public void Fill()
        {
            _own.Shape = new Triangle();
            _same = _own.Same();
        }

        public int Corners() => _own.Shape.Corners() + (_same?.Shape.Corners() ?? 0);
    }

    /// <summary>The same, and it puts in it what it is given.</summary>
    public sealed class HoldsAs
    {
        private readonly Box _own = new();

        public void Fill(IShape shape) => Put(_own, shape);

        private static void Put(Box box, IShape shape) => box.Shape = shape;

        public int Corners() => _own.Shape.Corners();
    }

    /// <summary>A list that nobody else has, but what is around it adds what it is given.</summary>
    public sealed class Around
    {
        private readonly List<IShape> _all = [new Triangle()];

        public Around() => Shapes = new Collection<IShape>(_all);

        public Collection<IShape> Shapes { get; }

        public int Corners() => _all[0].Corners();
    }

    public sealed class AroundAny
    {
        private readonly List<object> _all = [new Named("a")];

        public AroundAny() => Parts = new Collection<object>(_all);

        public Collection<object> Parts { get; }

        public string First => string.Concat(_all[0], "!");
    }

    /// <summary>It has a shape of its own, if it is given none.</summary>
    public class Window
    {
        private readonly IShape _shape;

        public Window(IShape shape) => _shape = shape;

        public Window() : this(new Triangle())
        {
        }

        public int Corners() => _shape.Corners();
    }

    public sealed class Windowed
    {
        private readonly Window _window = new();

        public int Corners() => _window.Corners();
    }

    public sealed class WindowedAs(IShape shape)
    {
        private readonly Window _window = new(shape);

        public int Corners() => _window.Corners();
    }

    /// <summary>A window with more, whose constructor calls the one above.</summary>
    private sealed class Door(IShape shape) : Window(shape);

    public sealed class Doored
    {
        private readonly Door _door = new(new Triangle());

        public int Corners() => _door.Corners();
    }

    public sealed class DooredAs(IShape shape)
    {
        private readonly Door _door = new(shape);

        public int Corners() => _door.Corners();
    }

    /// <summary>A table with the usual comparer.</summary>
    public sealed class Counted
    {
        private readonly Dictionary<int, int> _all = new();

        public int Add(int number) => _all[number] = _all.GetValueOrDefault(number) + 1;
    }

    public sealed class CountedBy(IEqualityComparer<int> by)
    {
        private readonly Dictionary<int, int> _all = new(by);

        public int Add(int number) => _all[number] = _all.GetValueOrDefault(number) + 1;
    }

    /// <summary>The class around the list can have one of any class in it, but here it has one of .NET.</summary>
    public sealed class Listed(int count)
    {
        private readonly ReadOnlyCollection<int> _all = new List<int> { count, 2 }.AsReadOnly();

        public int Count => _all.Count;
    }

    public sealed class ListedAs(IList<int> all)
    {
        private readonly ReadOnlyCollection<int> _all = new(all);

        public int Count => _all.Count;
    }

    /// <summary>The list is made by .NET, in one of many ways, and each of them makes the same class.</summary>
    public sealed class Gathered(IEnumerable<int> all)
    {
        private readonly IReadOnlyList<int> _all = all.ToList();

        private readonly IReadOnlyList<IGrouping<int, int>> _groups = all.Where(static n => n > 0).GroupBy(static n => n % 3).ToList();

        public int Count => _all.Count;

        public int Groups => _groups.Count;
    }

    /// <summary>The same for what anybody chooses.</summary>
    public sealed class GatheredOf<T>(IEnumerable<T> all) where T : class
    {
        private readonly IReadOnlyList<T> _all = all.ToList();

        public int Count => _all.Count;
    }

    /// <summary>What is a list already is not copied.</summary>
    public sealed class GatheredOr(IEnumerable<int> all)
    {
        private readonly IReadOnlyList<int> _all = all as IReadOnlyList<int> ?? all.ToList();

        public int Count => _all.Count;
    }

    internal static partial class ByCaller
    {
        public static int OfGatheredOr(GatheredOr one) => one.Count;

        public static int OfFramedAs(FramedAs one) => one.Corners();

        public static int OfFramedOr(FramedOr one) => one.Corners();

        public static int OfFramedForAs(FramedForAs one) => one.Corners();

        public static int OfKept() => Kept.Corners();

        public static int OfBoxed(Boxed one) => one.Corners();

        public static int OfOut(Leaks one) => one.OfOut();

        public static int OfTaken(Leaks one) => one.OfTaken();

        public static int OfListed(Leaks one) => one.OfListed();

        public static int OfCaught(Leaks one) => one.OfCaught();

        public static int OfWalked(Leaks one) => one.OfWalked();

        public static int OfCopied(Leaks one) => one.OfCopied();

        public static int OfPaired(Leaks one) => one.OfPaired();

        public static int OfSaid(Leaks one) => one.OfSaid();

        public static int OfInArray(Leaks one) => one.OfInArray();

        public static int OfAnyOfThem(Leaks one, int which) => one.Corners(which);

        public static int OfRegistered(Leaks one) => one.OfRegistered();

        public static int OfHoldsAs(HoldsAs one) => one.Corners();

        /// <summary>It is .NET that adds to the list, but no class of .NET is a shape.</summary>
        public static int OfAround(Around one) => one.Corners();

        public static int OfWindowedAs(WindowedAs one) => one.Corners();

        public static int OfDooredAs(DooredAs one) => one.Corners();

        public static int OfCountedBy(CountedBy one, int number) => one.Add(number);

        public static int OfListedAs(ListedAs one) => one.Count;
    }

    internal static partial class ByCode
    {
        /// <summary>It is .NET that adds to the list, and nobody looks what.</summary>
        public static string OfAroundAny(AroundAny one) => one.First;
    }

    internal static partial class ByNobody
    {
        public static int OfGathered(Gathered one) => one.Count;

        public static int OfGatheredGroups(Gathered one) => one.Groups;

        public static int OfGatheredOf(GatheredOf<string> one) => one.Count;

        public static int OfHolds(Holds one) => one.Corners();

        public static int OfFramed(Framed one) => one.Corners();

        public static int OfFramedFor(FramedFor one) => one.Corners();

        public static int OfWindowed(Windowed one) => one.Corners();

        public static int OfDoored(Doored one) => one.Corners();

        public static int OfCounted(Counted one, int number) => one.Add(number);

        public static int OfListed(Listed one) => one.Count;
    }
}
