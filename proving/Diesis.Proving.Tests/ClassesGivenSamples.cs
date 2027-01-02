// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq.Expressions;
using System.Runtime.CompilerServices;
using System.Runtime.InteropServices;
using System.Threading;

namespace Diesis.Proving.Tests;

/// <summary>Virtual calls on objects that another method gives or that stand in a field. In some the code says which class the object has. In the others it only looks so, and whoever believes it runs the wrong method.</summary>
internal static class ClassesGivenSamples
{
    public abstract class Link
    {
        public abstract int Number { get; }

        public abstract Link? Next();

        public Link Itself() => this;

        public virtual Link Or(Link other) => other;
    }

    public class One : Link
    {
        public override int Number => 1;

        public override Link? Next() => new Two();
    }

    public class Two : Link
    {
        public override int Number => 2;

        public override Link? Next() => new Three();

        public override Link Or(Link other) => this;

        public override int GetHashCode() => 2;
    }

    public class Three : Link
    {
        public override int Number => 3;

        public override Link? Next() => null;
    }

    /// <summary>There is no class below this one.</summary>
    public sealed class Lone
    {
        public override string ToString() => "lone";
    }

    // ---- what the code says ----------------------------------------------------------------

    private static IEnumerable<int> UpTo(int end)
    {
        for (int i = 0; i < end; i++) yield return i;
    }

    public static int SumOfLoop(byte end)
    {
        int sum = 0;
        foreach (int one in UpTo(end)) sum += one * one;
        return sum;
    }

    private static IEnumerable<T> Twice<T>(T one)
    {
        yield return one;
        yield return one;
    }

    public static int SumOfGenericLoop(int number)
    {
        int sum = 0;
        foreach (int one in Twice(number)) sum += one;
        return sum;
    }

    /// <summary>The types that are declared here do not say which class the object has.</summary>
    public static class Maker
    {
        public static Link Create() => new Two();

        public static Link? Perhaps(int number) => number > 0 ? new One() : null;
    }

    public static int NumberOfCreated() => Maker.Create().Number;

    public static int NumberOfPerhaps(int number) => Maker.Perhaps(number)!.Number;

    public static bool IsThere(int number) => Maker.Perhaps(number) is One;

    public static int NumberOfItself() => Maker.Create().Itself().Number;

    public static int NumberOfOther() => new One().Or(new Three()).Number;

    public static int NumberOfSecond() => new Two().Or(new Three()).Number;

    public sealed class Holder(int number)
    {
        private readonly Link _first = new Three();
        private Link? _later;
        private Link? _once;

        private readonly object _any = new Two();

        public int First => _first.Number;

        public int HashOfAny => _any.GetHashCode();

        public int Later()
        {
            if (number > 3) _later = new Two();
            return _later!.Number;
        }

        public int Once() => (Interlocked.CompareExchange(ref _once, new One(), null) ?? _once).Number;

        public int OnceRead() => Volatile.Read(ref _once)?.Number ?? 0;
    }

    public static int NumberOfFirst(int number) => new Holder(number).First;

    public static int HashOfHeld(int number) => new Holder(number).HashOfAny;

    public static int NumberOfLater(int number) => new Holder(number).Later();

    public static int NumberOfOnce(int number)
    {
        var holder = new Holder(number);
        return (holder.OnceRead() * 10) + holder.Once() + holder.OnceRead();
    }

    private static object Boxed<T>(T one) => one!;

    /// <summary>A number comes into an object of its own. An object stays the one that it is, whatever the type parameter says.</summary>
    public static int HashOfBoxed(int number) => Boxed(number).GetHashCode() + Boxed<object>(new Two()).GetHashCode();

    private static Link Filled(int number)
    {
        Link? one = new One();
        if (number > 0) Interlocked.Exchange(ref one, new Two());
        return one;
    }

    /// <summary>The place of the variable goes to a method that writes there only what it is given.</summary>
    public static int NumberOfFilled(int number) => Filled(number).Number;

    private static object Kept(object one) => one is Two two ? two : new Three();

    /// <summary>What comes through a cast is of the class that it asks for.</summary>
    public static int NumberOfCast(int number) => ((Link)Kept(number > 0 ? new Two() : new One())).Number;

    private static object Anything(int number) => number switch { 0 => new One(), 1 => new Two(), _ => "text" };

    /// <summary>Behind the cast only the text is left out.</summary>
    public static int NumberOfSome(int number) => Anything(number) is Link link ? link.Number : 5;

    private static int KindOf(string? text) => (object?)text is string ? 1 : 2;

    /// <summary>A variable of a type without classes below it has an object of this class, or none.</summary>
    public static int KindOfText(int number) => KindOf(number > 1 ? "text" : null);

    private static Func<int, int> Chosen(int number) => number > 1 ? static n => n + 1 : static n => n * 2;

    /// <summary>It can call one method or another one.</summary>
    public static int NumberByChosen(int number) => Chosen(number)(number + 5);

    private static Func<int, int> GivenOrOwn(Func<int, int> given, int number) => number > 1 ? given : static n => n - 1;

    /// <summary>It is the one that is handed over, or another one.</summary>
    public static int NumberByGiven(int number) => GivenOrOwn(static n => n * 7, number)(number);

    private static Link Handed(Link link) => link;

    private static Func<Link, Link> Hands() => Handed;

    /// <summary>What a delegate gives can be what it is given.</summary>
    public static int NumberOfHanded(int number) => Hands()(number > 1 ? new Two() : new One()).Number;

    /// <summary>A row of links that gets longer.</summary>
    public sealed class Row
    {
        private Link[]? _links;

        public int Longer(int number)
        {
            Array.Resize(ref _links, 1 + (number & 63));
            _links[0] = new Two();
            return ((System.Collections.ICollection)_links).Count;
        }
    }

    public static int CountInRow(int number) => new Row().Longer(number);

    /// <summary>What reads such an object from a file writes to its fields, and no code says so.</summary>
    [Serializable]
    public sealed class Filed
    {
        private readonly Link _link = new Two();

        public int Number => _link.Number;
    }

    /// <summary>Asks the usual comparer, whichever that is for its type.</summary>
    public sealed class Same<T>(IEqualityComparer<T>? given)
    {
        public IEqualityComparer<T> Usual { get; } = EqualityComparer<T>.Default;

        public bool AreOne(T a, T b) => Usual.Equals(a!, b!);

        public bool IsGiven => given is not null;
    }

    public static bool AreOneText(int number) => new Same<string>(null).AreOne("a", number > 0 ? "a" : "b");

    /// <summary>The compiler keeps the delegate in a field of a class that it marks as one that can be written to a file. No file has a static field in it.</summary>
    public static int SumOfDelegate(int number)
    {
        Func<int, int> next = static n => (n * 3) - 1;
        return next(number) + next(1);
    }

    /// <summary>More than is put in the place of a call.</summary>
    private static Func<int, int> Picked(Func<int, int> given, int number)
    {
        int own = 0;
        for (int i = 0; i < number; i++) own ^= i;
        return own > 2 ? static n => n - 50 : given;
    }

    /// <summary>What it gives is a delegate in any case, but it does not call the same method in any case.</summary>
    public static int SumOfPicked(int number)
    {
        int more = number + 2;
        return Picked(n => n * more, number)(number) + number;
    }

    private static bool Is<T>(object? one) => one is T;

    /// <summary>A variable of a class without others below it has an object of that class, or none.</summary>
    public static int CountOfLone(int number)
    {
        Lone?[] all = [null, new Lone(), null];
        return Is<Lone>(all[number % 3]) ? 1 : 0;
    }

    /// <summary>The same where a text is made of it: of none it has no characters.</summary>
    public static int LettersOfLone(int number)
    {
        Lone?[] all = [null, new Lone(), null];
        object? one = all[number % 3];
        return $"{one}!".Length;
    }

    /// <summary>.NET tells such types apart by what a method is given and gives, and by whether it is one of .NET.</summary>
    public static unsafe int KindOfPointers(int number)
    {
        object all = number switch
        {
            0 => new delegate*<int, int>[2],
            1 => new delegate*<int, bool>[3],
            2 => new delegate* unmanaged<int, int>[4],
            3 => new delegate* unmanaged[Cdecl]<int, int>[5],
            4 => new delegate*<long, int>[6],
            _ => new delegate*<ref int, int>[7],
        };
        return all is delegate*<int, int>[] first ? first.Length : all is delegate*<int, bool>[] second ? 10 * second.Length : all is delegate* unmanaged<int, int>[] third ? 100 * third.Length : all is delegate*<in int, int>[] fourth ? 1000 * fourth.Length : 1;
    }

    public static unsafe int IsOfDotnet(int number)
    {
        object all = new delegate* unmanaged<int, int>[number];
        return all is delegate*<int, int>[] ? 1 : all is delegate* unmanaged<int, int>[] ? 2 : 3;
    }

    // ---- what it does not say --------------------------------------------------------------

    private static Link Last(int steps)
    {
        Link last = new One();
        while (steps-- > 0 && last.Next() is { } next) last = next;
        return last;
    }

    /// <summary>What <c>Next</c> gives hangs on what is in the variable, and that on what <c>Next</c> gives.</summary>
    public static int NumberOfLast(byte steps) => Last(steps).Number;

    private static int NumberOrOne(Link? one)
    {
        one ??= new One();
        return one.Number;
    }

    /// <summary>It can be the one that is made there, and also the one that is given.</summary>
    public static int NumberOfTwoOrOne() => NumberOrOne(new Two());

    private static Link? AsOne(Link one) => one as One;

    private static Link? NoOne() => AsOne(new Two());

    /// <summary>The object is there, and after <c>as</c> there is none.</summary>
    public static int NumberOfNoOne() => NoOne()?.Number ?? 0;

    private static Link Through(Link one, int steps) => steps <= 0 ? one : Through(one.Next() ?? one, steps - 1);

    public static int NumberThrough(sbyte steps) => Through(new One(), steps).Number;

    private static Link Changed(int number)
    {
        Link one = new One();
        Change(ref one, number);
        return one;
    }

    private static void Change(ref Link one, int number)
    {
        if (number > 0) one = new Two();
    }

    public static int NumberOfChanged(int number) => Changed(number).Number;

    private static Link Written(int number)
    {
        Link one = new One();
        ref Link place = ref one;
        if (number > 0) place = new Two();
        return one;
    }

    /// <summary>It is written through a reference, and the code there does not name the variable.</summary>
    public static int NumberOfWritten(int number) => Written(number).Number;

    private static object Uncast(object one) => (Link)one;

    /// <summary>A cast does not say more than the class that it names.</summary>
    public static int NumberOfUncast(int number) => ((Link)Uncast(number > 0 ? new Two() : new One())).Number;

    private static Link Caught(int number)
    {
        Link one = new One();
        try
        {
            if (number > 0) one = new Two();
            _ = 1 / number;
            one = new Three();
        }
        catch (DivideByZeroException)
        {
            return one;
        }
        return one;
    }

    public static int NumberOfCaught(int number) => Caught(number).Number;

    public sealed class Open
    {
        private Link _given = new One();
        private Link _byPlace = new One();
        private Link _byName = new One();
        [System.ComponentModel.DataAnnotations.Schema.NotMapped]
        private Link _marked = new One();
        public Link Seen = new One();

        /// <summary>It has the name of a field, and could write by that.</summary>
        public Expression<Func<int>> ByName() => () => _byName.Number;

        public int MarkedNumber() => _marked.Number;

        internal Link Inside = new One();

        public int InsideNumber() => Inside.Number;

        public int Given(Link other)
        {
            _given = other;
            return GivenNumber();
        }

        private int GivenNumber() => _given.Number;

        public int ByPlace(int number)
        {
            Change(ref _byPlace, number);
            return _byPlace.Number;
        }

        public int SeenNumber() => Seen.Number;
    }

    public static int NumberOfGiven() => new Open().Given(new Two());

    public static int NumberByPlace(int number) => new Open().ByPlace(number);

    public static int NumberOfSeen() => new Open { Seen = new Two() }.SeenNumber();


    /// <summary>Each closed type has a field of its own. One of them also gets another class.</summary>
    public sealed class Shelf<T>
    {
        private Link _link = new One();

        public static void Put(Shelf<int> shelf) => shelf._link = new Two();

        public static void PutForText(Shelf<string> shelf) => shelf._link = new Three();

        public int Number => _link.Number;
    }

    public static int NumberOnShelf()
    {
        var shelf = new Shelf<int>();
        Shelf<int>.Put(shelf);
        return shelf.Number;
    }

    public static int NumberOnOtherShelf() => new Shelf<long>().Number;

    public interface IMakes
    {
        static virtual Link Make() => new One();
    }

    public class MakesTwo : IMakes
    {
        public static Link Make() => new Two();
    }

    private static Link MadeBy<T>()
        where T : IMakes => T.Make();

    /// <summary>The interface says what its method does, and the class says something else.</summary>
    public static int NumberOfMade() => MadeBy<MakesTwo>().Number;

    /// <summary>Two fields are one place.</summary>
    [StructLayout(LayoutKind.Explicit)]
    public sealed class OnePlace
    {
        [FieldOffset(0)]
        private Link? _first;
        [FieldOffset(0)]
        private Link? _second;

        public int Number(int number)
        {
            _second = null;
            _first = new One();
            if (number > 0) _second = new Two();
            return _first.Number + (_second is null ? 10 : 0);
        }
    }

    [InlineArray(2)]
    public struct Pair
    {
        private Link _one;

        public static int SecondOf(ref Pair pair)
        {
            pair._one = new One();
            return pair._one.Number;
        }
    }

    /// <summary>The struct has its field twice, and both are written without the name of the field.</summary>
    public static int NumberInPair()
    {
        Pair pair = default;
        int first = Pair.SecondOf(ref pair);
        pair[0] = new Two();
        return (first * 10) + FirstOf(in pair);
    }

    private static int FirstOf(in Pair pair) => pair[0].Number;

    /// <summary>The handle that stands for no type.</summary>
    public static bool IsNoType(int number) => TypeOf(default, number) is null;

    public static bool IsSomeType(int number) => TypeOf(typeof(string).TypeHandle, number) is null;

    public static bool IsOwnType() => OfText() is null;

    [MethodImpl(MethodImplOptions.NoInlining)]
    private static Type OfText() => typeof(string);

    public static string NameOfNoType(int number) => TypeOf(default, number)!.Name;

    [MethodImpl(MethodImplOptions.NoInlining)]
    private static Type? TypeOf(RuntimeTypeHandle handle, int number)
    {
        int sum = number;
        for (int i = 0; i < 3; i++) sum = (sum * 31) ^ i;
        return sum == 0 ? Type.GetTypeFromHandle(handle) : Type.GetTypeFromHandle(handle);
    }
}
