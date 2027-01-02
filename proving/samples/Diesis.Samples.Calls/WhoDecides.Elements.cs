// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;

namespace Diesis.Samples.Calls;

/// <summary>What stands in arrays, and in the lists and tables of .NET, which keep what they have in arrays.</summary>
internal static partial class WhoDecidesSamples
{
    private struct Tile
    {
        public object? Top;

        public int Number;
    }

    private struct Spot
    {
        public object? Top;

        public int Number;
    }

    /// <summary>Its array has structs in it, and one field of them is written where they stand.</summary>
    public sealed class Tiles
    {
        private readonly Tile[] _all = new Tile[2];

        public void Put(object one) => _all[0].Top = one;

        public string Text()
        {
            Tile first = _all[0];
            return string.Concat(first.Top, first.Number == 0 ? "!" : "?");
        }

        public string TextThere() => string.Concat(_all[0].Top, "!");

        public string TextAtPlace(int number)
        {
            ref Tile one = ref _all[number];
            return number > 1 ? "" : string.Concat(one.Top, "!");
        }

        public string TextAtOneOfThem(bool isFirst)
        {
            ref Tile one = ref _all[0];
            if (!isFirst) one = ref _all[1];
            return string.Concat(one.Top, "!");
        }
    }

    public sealed class TilesHandedOn
    {
        private readonly Tiles _own = new();

        public void Put(object one) => _own.Put(one);

        public string Text() => _own.Text();

        public string TextThere() => _own.TextThere();

        public string TextAtPlace(int number) => _own.TextAtPlace(number);

        public string TextAtOneOfThem(bool isFirst) => _own.TextAtOneOfThem(isFirst);
    }

    /// <summary>The place of a field of a struct comes from a method, and whoever reads there does not say which field it is.</summary>
    public sealed class TilesFound
    {
        private readonly Spot[] _all = new Spot[2];

        public void Put(object one)
        {
            _all[0].Top = one;
            _all[0].Number = 1;
        }

        private ref object? Find(int number)
        {
            for (int i = 0; i < _all.Length; i++) if (_all[i].Number == number) return ref _all[i].Top;
            throw new ArgumentOutOfRangeException(nameof(number));
        }

        public string Text(int number)
        {
            ref object? found = ref Find(number);
            return string.Concat(found, "!");
        }
    }

    public sealed class TilesFoundHandedOn
    {
        private readonly TilesFound _own = new();

        public void Put(object one) => _own.Put(one);

        public string Text(int number) => _own.Text(number);
    }

    /// <summary>It copies what it has to another array before it reads.</summary>
    public sealed class TilesCopied
    {
        private readonly Spot[] _all = new Spot[2];

        public void Put(object one) => _all[0].Top = one;

        public string Text()
        {
            var copy = new Spot[2];
            Array.Copy(_all, copy, 2);
            return string.Concat(copy[0].Top, "!");
        }
    }

    public sealed class TilesCopiedHandedOn
    {
        private readonly TilesCopied _own = new();

        public void Put(object one) => _own.Put(one);

        public string Text() => _own.Text();
    }

    /// <summary>A struct gets a box on its way to an array of objects.</summary>
    public sealed class TilesInBoxes
    {
        private readonly object[] _all = new object[2];

        public void Put(Written by)
        {
            Line[] lines = [new Line { By = by }];
            Array.Copy(lines, _all, 1);
        }

        public string Text() => ((Line)_all[0]).By!.Name;
    }

    /// <summary>What it has goes through each method that only reads an array or changes the order in it.</summary>
    public sealed class Turned
    {
        private readonly object[] _all = [new Named("a"), new Named("b")];

        public string Text()
        {
            Array.Reverse(_all);
            Array.Clear(_all, 1, 1);
            return Array.IndexOf(_all, null) == 1 ? string.Concat(_all[0], "!") : "";
        }
    }

    public sealed class FilledWithOne
    {
        private readonly object[] _all = new object[2];

        public void Put(object one) => Array.Fill(_all, one);

        public string Text() => string.Concat(_all[0], "!");
    }

    /// <summary>Another array brings it, or a method that takes an array of any type.</summary>
    public sealed class CopiedIn
    {
        private readonly object[] _all = new object[2];

        private readonly object[] _set = new object[2];

        public void Put(object one)
        {
            object[] copied = [one];
            Array.Copy(copied, _all, 1);
            _set.SetValue(one, 0);
        }

        public string Text() => string.Concat(_all[0], "!");

        public string TextOfSet() => string.Concat(_set[0], "!");
    }

    public sealed class CopiedInAndHandedOn
    {
        private readonly CopiedIn _own = new();

        public void Put(object one) => _own.Put(one);

        public string Text() => _own.Text();

        public string TextOfSet() => _own.TextOfSet();
    }

    public sealed class FilledAndHandedOn
    {
        private readonly FilledWithOne _own = new();

        public void Put(object one) => _own.Put(one);

        public string Text() => _own.Text();
    }

    /// <summary>It says what another object says that it was given.</summary>
    private sealed class Saying(object what)
    {
        public override string ToString() => string.Concat(what, "!");
    }

    /// <summary>Two variables have what the other one had before, and what is written at last came first to the other.</summary>
    public sealed class Swapped
    {
        private readonly object?[] _all = new object?[2];

        public void Fill(int times, object given)
        {
            object?[] all = _all;
            object? one = new Saying(given), other = null;
            for (int i = 0; i < times; i++)
            {
                all[0] = one as Ticket;
                all[1] = other as Saying;
                (one, other) = (other, one);
            }
        }

        public string Text() => string.Concat(_all[1], "!");
    }

    public sealed class Letter(object what)
    {
        public string Text() => string.Concat(what, "!");
    }

    public struct Envelope
    {
        public Letter? Letter;

        public int Number;
    }

    public class Written
    {
        public virtual string Name => "none";
    }

    public struct Line
    {
        public Written? By;

        public int Number;
    }

    private static ref Written? WriterIn(Line[] all, int number)
    {
        for (int i = 0; i < all.Length; i++) if (all[i].Number == number) return ref all[i].By;
        throw new ArgumentOutOfRangeException(nameof(number));
    }

    /// <summary>Nobody else gets the list, and only this writes to it.</summary>
    public sealed class ListOwn
    {
        private readonly List<object> _all = [];

        public void Grow() => _all.Add(new Named("a"));

        public string Text() => string.Concat(_all[0], "!");
    }

    public sealed class ListFilled
    {
        private readonly List<object> _all = [];

        public void Add(object one) => _all.Add(one);

        public string Text() => string.Concat(_all[0], "!");
    }

    public sealed class QueueOwn
    {
        private readonly Queue<object> _all = new();

        public void Grow() => _all.Enqueue(new Named("a"));

        public string Text() => string.Concat(_all.Dequeue(), "!");
    }

    public sealed class QueueFilled
    {
        private readonly Queue<object> _all = new();

        public void Add(object one) => _all.Enqueue(one);

        public string Text() => string.Concat(_all.Dequeue(), "!");
    }

    internal static partial class ByCaller
    {
        public static string OfTiles(Tiles one) => one.Text();

        public static string OfTilesThere(Tiles one) => one.TextThere();

        public static string OfTilesHandedOn(TilesHandedOn one) => one.Text();

        public static string OfTilesHandedOnThere(TilesHandedOn one) => one.TextThere();

        public static string OfTilesHandedOnAtPlace(TilesHandedOn one, int number) => one.TextAtPlace(number);

        public static string OfTilesHandedOnAtOneOfThem(TilesHandedOn one, bool isFirst) => one.TextAtOneOfThem(isFirst);

        public static string OfTilesInBoxes(TilesInBoxes one) => one.Text();

        public static string OfFilledWithOne(FilledWithOne one) => one.Text();

        public static string OfSwapped(Swapped one) => one.Text();

        public static string OfEnvelopesCopied(Envelope[] all)
        {
            var copy = new Envelope[1];
            Array.Copy(all, copy, 1);
            return copy[0].Letter!.Text();
        }

        public static string OfCopiedIn(CopiedInAndHandedOn one) => one.Text();

        public static string OfFilledAndHandedOn(FilledAndHandedOn one) => one.Text();

        public static string OfLines(Line[] all, int number)
        {
            ref Written? by = ref WriterIn(all, number);
            return by!.Name;
        }

        public static string OfLinesCopied(Line[] all)
        {
            var copy = new Line[1];
            Array.Copy(all, copy, 1);
            return copy[0].By!.Name;
        }

        public static string OfWrittenCopied(Written[] all)
        {
            var copy = new Written[1];
            Array.Copy(all, copy, 1);
            return copy[0].Name;
        }

        public static string OfWrittenCloned(Written[] all) => ((Written[])all.Clone())[0].Name;

        public static string OfWrittenGrown(Written[] all)
        {
            Array.Resize(ref all, all.Length + 1);
            return all[0].Name;
        }

        public static string OfWrittenInList(List<Written> all) => all.ToArray()[0].Name;

        public static string OfWrittenInSpan(Written[] all) => all.AsSpan(1).ToArray()[0].Name;

        public static string OfListFilled(ListFilled one) => one.Text();

        public static string OfQueueFilled(QueueFilled one) => one.Text();
    }

    internal static partial class ByCode
    {
        /// <summary>A method returns a place, and who writes there is not followed.</summary>
        public static string OfTilesFound(TilesFound one, int number) => one.Text(number);

        public static string OfTilesFoundHandedOn(TilesFoundHandedOn one, int number) => one.Text(number);

        public static string OfTilesCopied(TilesCopied one) => one.Text();

        public static string OfTilesCopiedHandedOn(TilesCopiedHandedOn one) => one.Text();

        /// <summary>What <c>SetValue</c> writes is not followed.</summary>
        public static string OfSetIn(CopiedInAndHandedOn one) => one.TextOfSet();
    }

    internal static partial class ByNobody
    {
        public static string OfTurned(Turned one) => one.Text();

        public static string OfListOwn(ListOwn one) => one.Text();

        public static string OfQueueOwn(QueueOwn one) => one.Text();
    }
}
