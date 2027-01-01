// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Runtime.CompilerServices;
using System.Runtime.InteropServices;
using System.Threading;
using static Diesis.Proving.Tests.ClassesGivenSamples;

namespace Diesis.Proving.Tests;

/// <summary>The same for objects that stand in the elements of an array, and for those that are written through a reference. Others can write to an array or to a place only when somebody has given it to them.</summary>
internal static class ElementsGivenSamples
{
    // ---- arrays that nobody else has -------------------------------------------------------

    private static Link OfOwn(int number)
    {
        Link[] all = [new One(), new Two()];
        return all[number % 2];
    }

    public static int NumberOfOwn(int number) => OfOwn(number).Number;

    private static Link OfChanged(int number)
    {
        Link[] all = [new One(), new One()];
        ref Link place = ref all[1];
        if (number > 0) place = new Two();
        Interlocked.Exchange(ref all[0], new Three());
        return all[number % 2];
    }

    public static int NumberOfChanged(int number) => OfChanged(number).Number;

    private static Link[] Made() => [new One(), new Two()];

    /// <summary>It is made for whoever calls the method, and they write there as well.</summary>
    private static Link OfMade(int number)
    {
        Link[] all = Made();
        if (number > 2) all[0] = new Three();
        return all[number % 2];
    }

    public static int NumberOfMade(int number) => OfMade(number).Number;

    private static readonly Link[] s_all = [new One(), new Three()];

    private static Link OfField(int number) => s_all[number % 2];

    public static int NumberOfField(int number) => OfField(number).Number;

    public sealed class Row
    {
        private Link?[] _links = new Link?[1];
        private int _count;

        public void Add(int number)
        {
            if (_count == _links.Length) Array.Resize(ref _links, 2 * _count);
            _links[_count++] = number % 2 == 0 ? new Two() : new Three();
        }

        private Link? First() => _links[0];

        public int FirstNumber() => First()!.Number;
    }

    public static int NumberOfFirst(int number)
    {
        var row = new Row();
        for (int i = number; i < number + 3; i++) row.Add(i);
        return row.FirstNumber();
    }

    // ---- arrays that somebody else has -----------------------------------------------------

    private static void Fill(Link[] all) => all[0] = new Two();

    private static Link OfFilled()
    {
        Link[] all = [new One()];
        Fill(all);
        return all[0];
    }

    public static int NumberOfFilled() => OfFilled().Number;

    private static Link OfSpan()
    {
        Link[] all = [new One(), new One()];
        all.AsSpan()[1] = new Two();
        return all[1];
    }

    public static int NumberOfSpan() => OfSpan().Number;

    /// <summary>The reference is to the first element, and the second one is written.</summary>
    private static Link BehindFirst()
    {
        Link[] all = [new One(), new One()];
        Unsafe.Add(ref all[0], 1) = new Two();
        return all[1];
    }

    public static int NumberBehindFirst() => BehindFirst().Number;

    private static Link OfAllFrom()
    {
        Link[] all = [new One(), new One()];
        MemoryMarshal.CreateSpan(ref all[0], 2)[1] = new Two();
        return all[1];
    }

    public static int NumberOfAllFrom() => OfAllFrom().Number;

    private static Link OfCast()
    {
        Link[] all = [new One()];
        object same = all;
        ((Link[])same)[0] = new Two();
        return all[0];
    }

    public static int NumberOfCast() => OfCast().Number;

    /// <summary>The array of the one array stands in the other one.</summary>
    private static Link OfInner()
    {
        Link[] all = [new One()];
        Link[][] rows = [all];
        rows[0][0] = new Two();
        return all[0];
    }

    public static int NumberOfInner() => OfInner().Number;

    public sealed class Open
    {
        private readonly Link[] _shown = [new One()];
        private readonly Link[] _kept;
        private readonly Link[] _same;
        private Link[] _lent = [new One()];

        public Open()
        {
            _kept = [new One()];
            _same = _kept;
        }

        public Link[] Shown() => _shown;

        private Link OfShown() => _shown[0];

        public int NumberOfShown() => OfShown().Number;

        private Link OfKept() => _kept[0];

        public int NumberOfKept()
        {
            _same[0] = new Two();
            return OfKept().Number;
        }

        private Link OfLent() => _lent[0];

        private static void Change(ref Link[] all) => all[0] = new Two();

        public int NumberOfLent()
        {
            Change(ref _lent);
            return OfLent().Number;
        }
    }

    public static int NumberOfShown()
    {
        var open = new Open();
        open.Shown()[0] = new Two();
        return open.NumberOfShown();
    }

    public static int NumberOfKept() => new Open().NumberOfKept();

    public static int NumberOfLent() => new Open().NumberOfLent();

    // ---- places ------------------------------------------------------------------------------

    private static bool Find(int number, out Link one)
    {
        one = new One();
        return Look(number, ref one);
    }

    private static bool Look(int number, ref Link one)
    {
        if (number % 2 == 0) return false;
        one = new Three();
        return true;
    }

    private static Link Found(int number)
    {
        if (!Find(number, out Link one)) one.Itself();
        return one;
    }

    public static int NumberOfFound(int number) => Found(number).Number;

    private static Link OfEither(int number)
    {
        Link one = new One(), other = new One();
        ref Link place = ref number % 2 == 0 ? ref one : ref other;
        place = new Two();
        return one;
    }

    public static int NumberOfEither(int number) => OfEither(number).Number;

    public interface IFinds
    {
        void Find(out Link one);
    }

    public sealed class FindsTwo : IFinds
    {
        void IFinds.Find(out Link one) => one = new Two();
    }

    private static Link FoundBy()
    {
        IFinds by = new FindsTwo();
        by.Find(out Link one);
        return one;
    }

    public static int NumberOfFoundBy() => FoundBy().Number;

    private static ref Link Same(ref Link one) => ref one;

    /// <summary>The method gives back the place that it was given, and it is written there.</summary>
    private static Link OfSame()
    {
        Link one = new One();
        Same(ref one) = new Two();
        return one;
    }

    public static int NumberOfSame() => OfSame().Number;

    private ref struct Kept(ref Link one)
    {
        private readonly ref Link _one = ref one;

        public readonly void Set(Link other) => _one = other;
    }

    private static Link OfKeptPlace()
    {
        Link one = new One();
        new Kept(ref one).Set(new Two());
        return one;
    }

    public static int NumberOfKeptPlace() => OfKeptPlace().Number;

    /// <summary>What is in an element hangs on what is in the array itself.</summary>
    private static Link OfMoved()
    {
        Link[] all = [new One(), new Two()];
        all[0] = all[1];
        return all[0];
    }

    public static int NumberOfMoved() => OfMoved().Number;

    /// <summary>No model speaks of a reference that is taken for one to another class.</summary>
    internal static Link OfOtherType()
    {
        Link one = new One();
        Unsafe.As<Link, object>(ref one) = new Two();
        return one;
    }

    /// <summary>Nobody has written to the place, so there is no object.</summary>
    public static bool IsNothingWritten(int number) => Unwritten(number) is null;

    public static int NumberOfUnwritten(int number) => Unwritten(number).Number;

    [MethodImpl(MethodImplOptions.NoInlining)]
    private static Link Unwritten(int number)
    {
        Link found;
        if (number > 0) found = new Two();
        else Unsafe.SkipInit(out found);
        return found;
    }

    public static bool IsNothingFound(int number) => Tries(number, out Link found) == (found is null);

    [MethodImpl(MethodImplOptions.NoInlining)]
    private static bool Tries(int number, out Link found)
    {
        Unsafe.SkipInit(out found);
        if (number > 0) return false;
        found = new Two();
        return true;
    }
}
