// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq.Expressions;
using System.Runtime.CompilerServices;
using System.Text;

namespace Diesis.Samples.Calls;

/// <summary>Ways on which an object gets to others, or on which something else gets into it, that are easy to overlook.</summary>
internal static partial class WhoDecidesSamples
{
    /// <summary>Whoever has one of these can change what is in it.</summary>
    public class Crate
    {
        public IShape Shape { get; set; } = new Triangle();

        public void Put(IShape shape) => Shape = shape;

        public Crate Copy() => (Crate)MemberwiseClone();
    }

    /// <summary>When nobody has it any more, everybody can have it.</summary>
    public sealed class Reborn
    {
        public static Reborn? Last { get; private set; }

        public IShape Shape { get; set; } = new Triangle();

        ~Reborn() => Last = this;
    }

    public sealed class HasReborn
    {
        private readonly Reborn _own = new();

        public int Corners() => _own.Shape.Corners();
    }

    /// <summary>The type of the field does not say that there is a crate in it.</summary>
    public sealed class CastBack(bool isEmpty)
    {
        private readonly object _own = isEmpty ? "" : new Crate();

        public Crate? Give() => _own as Crate;

        public int Corners() => ((Crate)_own).Shape.Corners();
    }

    /// <summary>Nobody gets the crate, but everybody can call one of its methods.</summary>
    public sealed class Setting
    {
        private readonly Crate _own = new();

        public Action<IShape> Setter() => _own.Put;

        public int Corners() => _own.Shape.Corners();
    }

    public interface IStacks
    {
        void Take(Stacked other);
    }

    /// <summary>One of these does nothing with another one, but there can be other classes with the interface.</summary>
    public sealed class Stacked : IStacks
    {
        public IShape Shape { get; set; } = new Triangle();

        public void Take(Stacked other)
        {
        }
    }

    public sealed class StackedOn
    {
        private readonly Stacked _own = new();

        public void GiveTo(IStacks to) => to.Take(_own);

        public int Corners() => _own.Shape.Corners();
    }

    /// <summary>Nobody gets the first one, but everybody its copy.</summary>
    public sealed class Copying
    {
        private readonly Crate _first = new();

        private readonly Crate _copy;

        public Copying() => _copy = _first.Copy();

        public Crate Give() => _copy;

        public int Corners() => _copy.Shape.Corners();
    }

    /// <summary>Everybody can read the field.</summary>
    public sealed class Showing
    {
        public readonly Crate Own = new();

        public int Corners() => Own.Shape.Corners();
    }

    /// <summary>The field is private, but everybody gets what reads it.</summary>
    public sealed class Reading
    {
        private readonly Crate _own = new();

        private readonly Crate _same;

        public Reading() => _same = _own;

        public static Expression<Func<Reading, Crate>> Reader() => one => one._same;

        public int Corners() => _own.Shape.Corners();
    }

    /// <summary>A frame with a triangle is asked for, but another one can be there already.</summary>
    public sealed class FramedKept
    {
        private readonly Frame _frame = Kept.Of(new Triangle());

        public int Corners() => _frame.Corners();
    }

    /// <summary>A crate that is made without <c>new</c>, and that everybody can have.</summary>
    public sealed class Pane
    {
        public static Pane? Last { get; private set; }

        public IShape Shape { get; set; } = new Triangle();

        public static Pane Made() => Last = Activator.CreateInstance<Pane>();
    }

    public sealed class Paned(bool isOwn)
    {
        private readonly Pane _pane = isOwn ? new Pane() : Pane.Made();

        public int Corners() => _pane.Shape.Corners();
    }

    /// <summary>More places that make a frame than are counted, and one of them gets what comes from outside.</summary>
    public sealed class OneOfMany(int which, IShape shape)
    {
        private readonly Frame _frame = which switch
        {
            0 => new Frame(new Triangle()),
            1 => new Frame(new Triangle()),
            2 => new Frame(new Triangle()),
            3 => new Frame(new Triangle()),
            4 => new Frame(new Triangle()),
            5 => new Frame(new Triangle()),
            6 => new Frame(new Triangle()),
            7 => new Frame(new Triangle()),
            _ => new Frame(shape),
        };

        public int Corners() => _frame.Corners();
    }

    /// <summary>Its constructor calls that of a struct.</summary>
    public sealed class Timed
    {
        private readonly IShape _shape;

        public Timed(IShape shape, long ticks)
        {
            TimeSpan span = new(ticks);
            Seconds = span.Seconds + span.Minutes;
            _shape = shape;
        }

        public int Seconds { get; }

        public int Corners() => _shape.Corners();
    }

    public sealed class TimedOwn
    {
        private readonly Timed _own = new(new Triangle(), 5);

        public int Corners() => _own.Corners();
    }

    /// <summary>Two of them can have one array.</summary>
    public sealed class Row
    {
        private IShape[] _all = [new Triangle()];

        public void Put(IShape shape) => _all[0] = shape;

        public void TakeFrom(Row other) => _all = other._all;

        public int Corners() => _all[0].Corners();
    }

    public sealed class Rows
    {
        private readonly Row _own = new();

        public Rows() => Shown.TakeFrom(_own);

        public Row Shown { get; } = new();

        public int Corners() => _own.Corners();
    }

    /// <summary>One method writes one array to two of them.</summary>
    public sealed class Bench
    {
        private IShape[] _all = [new Triangle()];

        public void Put(IShape shape) => _all[0] = shape;

        public static void Fill(Bench first, Bench second)
        {
            IShape[] all = [new Triangle()];
            first._all = all;
            second._all = all;
        }

        public int Corners() => _all[0].Corners();
    }

    public sealed class Benches
    {
        private readonly Bench _own = new();

        public Benches() => Bench.Fill(_own, Shown);

        public Bench Shown { get; } = new();

        public int Corners() => _own.Corners();
    }

    /// <summary>It has an array of its own, which it fills twice.</summary>
    public sealed class Twofold
    {
        private IShape[] _all = [new Triangle()];

        public void Grow() => _all = [new Triangle(), new Triangle()];

        public void Put(IShape shape) => _all[0] = shape;

        public int Corners() => _all[0].Corners();
    }

    public sealed class TwofoldOwn
    {
        private readonly Twofold _own = new();

        public TwofoldOwn() => _own.Grow();

        public int Corners() => _own.Corners();
    }

    /// <summary>A class of .NET with a field that everybody can write to.</summary>
    public sealed class Strong
    {
        private readonly StrongBox<object> _own = new(new Named("a"));

        public StrongBox<object> Give() => _own;

        public string Text() => string.Concat(_own.Value, "!");
    }

    /// <summary>A class of .NET with a part that everybody can change who has it.</summary>
    public sealed class Encoded
    {
        private readonly UTF8Encoding _own = new();

        public Encoding Give() => _own;

        public int Most() => _own.EncoderFallback.MaxCharCount;
    }

    /// <summary>The same, and nobody knows who made it.</summary>
    public sealed class EncodedAny
    {
        private readonly UTF8Encoding _own = Activator.CreateInstance<UTF8Encoding>();

        public int Most() => _own.EncoderFallback.MaxCharCount;
    }

    /// <summary>What is in one of them is written by a method that is not called on it.</summary>
    public sealed class Slot
    {
        private IShape _shape = new Triangle();

        public static void Fill(Slot to, IShape shape) => to._shape = shape;

        public int Corners() => _shape.Corners();
    }

    public sealed class SlotAs
    {
        private readonly Slot _own = new();

        public void Put(IShape shape) => Slot.Fill(_own, shape);

        public int Corners() => _own.Corners();
    }

    /// <summary>Everybody can add to the list.</summary>
    public static class Shelf
    {
        public static List<Crate> All { get; } = [new()];
    }

    /// <summary>The crate is a new one or one of those that everybody has.</summary>
    public sealed class ShapeOfAny(int which)
    {
        private readonly IShape _shape = (which == 0 ? new Crate() : Shelf.All[0]).Shape;

        public int Corners() => _shape.Corners();
    }

    public sealed class ShapeOfGiven(Crate? given)
    {
        private readonly IShape _shape = (given ?? new Crate()).Shape;

        public int Corners() => _shape.Corners();
    }

    /// <summary>A larger one that is made without <c>new</c>, and that everybody can have.</summary>
    public sealed class LargeCrate : Crate
    {
        public static LargeCrate? Last { get; private set; }

        public static LargeCrate Made() => Last = Activator.CreateInstance<LargeCrate>();
    }

    public sealed class ShapeOfTwo(bool isOwn)
    {
        private readonly IShape _shape = (isOwn ? new Crate() : LargeCrate.Made()).Shape;

        public int Corners() => _shape.Corners();
    }

    /// <summary>It gives its own shape or that of a new one.</summary>
    public sealed class Link(IShape shape)
    {
        private readonly IShape _shape = shape;

        public IShape Either(bool isOwn) => (isOwn ? this : new Link(new Triangle()))._shape;
    }

    public sealed class Linked(Link link)
    {
        private readonly IShape _shape = link.Either(true);

        public int Corners() => _shape.Corners();
    }

    public struct Side
    {
        public IShape Shape;
    }

    /// <summary>The shape is in a struct that is in it.</summary>
    public sealed class Tray
    {
        private Side _side = new() { Shape = new Triangle() };

        public void Put(IShape shape) => _side.Shape = shape;

        public IShape Read() => _side.Shape;
    }

    public sealed class Trayed
    {
        private readonly Tray _own = new();

        private readonly IShape _shape;

        public Trayed() => _shape = _own.Read();

        public Tray Give() => _own;

        public int Corners() => _shape.Corners();
    }

    public struct Edge
    {
        private IShape _shape;

        public void Put(IShape shape) => _shape = shape;

        public readonly IShape Read() => _shape;
    }

    /// <summary>A struct that is written by a method of its own.</summary>
    public sealed class Edged
    {
        private Edge _edge;

        public Edged() => _edge.Put(new Triangle());

        public void Put(IShape shape) => _edge.Put(shape);

        public IShape Read() => _edge.Read();
    }

    /// <summary>Nobody gets what it has, but it hands on to it what it is given.</summary>
    public sealed class Edges
    {
        private readonly Edged _own = new();

        private readonly IShape _shape;

        public Edges() => _shape = _own.Read();

        public void Put(IShape shape) => _own.Put(shape);

        public int Corners() => _shape.Corners();
    }

    /// <summary>The same, and everybody can write to the struct.</summary>
    public sealed class OpenTray
    {
        public Side Side = new() { Shape = new Triangle() };
    }

    public sealed class OpenTrayed
    {
        private readonly OpenTray _own = new();

        private readonly IShape _shape;

        public OpenTrayed() => _shape = _own.Side.Shape;

        public OpenTray Give() => _own;

        public int Corners() => _shape.Corners();
    }

    public interface IMaker
    {
        IShape Make();
    }

    public sealed class MadeByIt(IMaker maker)
    {
        private readonly IShape _shape = maker.Make();

        public int Corners() => _shape.Corners();
    }

    private interface IInner
    {
        IShape Make();
    }

    /// <summary>Nobody else has the interface, but everybody can write a class below this one.</summary>
    public class Maker : IInner
    {
        public virtual IShape Make() => new Triangle();
    }

    private sealed class Steady : IInner
    {
        public IShape Make() => new Triangle();
    }

    public sealed class MadeInside(Maker? maker)
    {
        private readonly IShape _shape = maker is null ? Of(new Steady()) : Of(maker);

        private static IShape Of(IInner inner) => inner.Make();

        public int Corners() => _shape.Corners();
    }

    public interface ISided
    {
        int Sides();
    }

    private sealed class ThreeSided : ISided
    {
        public int Sides() => 3;
    }

    /// <summary>It is for a type, and not each of them has a name where it is made.</summary>
    private sealed class SidedFor<T>(IEqualityComparer<T>? by) : ISided
    {
        public int Sides() => by is null ? 3 : 4;
    }

    /// <summary>Only this code has classes of this kind, and some of them are for types that the one below does not say.</summary>
    private abstract class Source<T>
    {
        public abstract ISided Make();
    }

    private sealed class PlainSource<T> : Source<T>
    {
        public override ISided Make() => new ThreeSided();
    }

    /// <summary>This one is a source of lists only, and gives what it was given.</summary>
    private sealed class ListSource<T>(ISided sided) : Source<List<T>>
    {
        public override ISided Make() => sided;
    }

    private static class SourcesOf<T>
    {
        public static readonly List<Source<T>> All = [new PlainSource<T>()];
    }

    public static void AddSource<T>(ISided sided) => SourcesOf<List<T>>.All.Add(new ListSource<T>(sided));

    /// <summary>It has what one of these sources gives.</summary>
    public sealed class Sourced<T>(int which)
    {
        private readonly ISided _sided = SourcesOf<T>.All[which].Make();

        public int Sides() => _sided.Sides();
    }

    /// <summary>The same with sources that make an object of a type that the one below does not say.</summary>
    private abstract class Hidden<T>
    {
        public abstract ISided Make();
    }

    private sealed class HiddenFor<TFrom, T> : Hidden<T>
    {
        public override ISided Make() => new SidedFor<TFrom>(null);
    }

    private static readonly List<Hidden<string>> s_hidden = [new HiddenFor<int, string>()];

    public sealed class Hiding(int which)
    {
        private readonly ISided _sided = s_hidden[which].Make();

        public int Sides() => _sided.Sides();
    }

    internal static partial class ByCaller
    {
        public static int OfReborn(HasReborn one) => one.Corners();

        public static int OfCastBack(CastBack one) => one.Corners();

        public static int OfSetting(Setting one) => one.Corners();

        public static int OfStackedOn(StackedOn one) => one.Corners();

        public static int OfCopying(Copying one) => one.Corners();

        public static int OfShowing(Showing one) => one.Corners();

        public static int OfReading(Reading one) => one.Corners();

        public static int OfFramedKept(FramedKept one) => one.Corners();

        public static int OfPaned(Paned one) => one.Corners();

        public static int OfOneOfMany(OneOfMany one) => one.Corners();

        public static int OfRows(Rows one) => one.Corners();

        public static int OfBenches(Benches one) => one.Corners();

        public static int OfSlotAs(SlotAs one) => one.Corners();

        public static int OfShapeOfAny(ShapeOfAny one) => one.Corners();

        public static int OfShapeOfGiven(ShapeOfGiven one) => one.Corners();

        public static int OfShapeOfTwo(ShapeOfTwo one) => one.Corners();

        public static int OfLinked(Linked one) => one.Corners();

        public static int OfEdges(Edges one) => one.Corners();

        public static int OfTrayed(Trayed one) => one.Corners();

        public static int OfOpenTrayed(OpenTrayed one) => one.Corners();

        public static int OfMadeByIt(MadeByIt one) => one.Corners();

        public static int OfMadeInside(MadeInside one) => one.Corners();
    }

    internal static partial class ByCode
    {
        /// <summary>Whoever has it can write to it, and that can be code of .NET as well.</summary>
        public static string OfStrong(Strong one) => one.Text();

        /// <summary>The same for a part that a method writes.</summary>
        public static int OfEncoded(Encoded one) => one.Most();

        public static int OfEncodedAny(EncodedAny one) => one.Most();

        /// <summary>The type can be a list, and then it is one that somebody gave.</summary>
        public static int OfSourced<T>(Sourced<T> one) where T : class => one.Sides();

        /// <summary>It is one of a class for a type that has no name there.</summary>
        public static int OfHiding(Hiding one) => one.Sides();
    }

    internal static partial class ByNobody
    {
        public static int OfTimedOwn(TimedOwn one) => one.Corners();

        public static int OfTwofoldOwn(TwofoldOwn one) => one.Corners();
    }
}
