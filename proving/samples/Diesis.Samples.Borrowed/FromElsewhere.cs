// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Globalization;
using Diesis.Samples.Elsewhere;

namespace Diesis.Samples.Borrowed;

/// <summary>Code that uses enums of a library whose file the tests take away. What an enum is, the instructions say: a number, and how long it is where something is calculated with it.</summary>
public static class EnumsFromElsewhere
{
    public static bool IsHigh(Grade grade) => grade == Grade.High;

    public static bool IsLow(Grade grade) => grade == Grade.Low;

    public static bool IsBelow(Grade one, Grade other) => one < other;

    public static bool IsAbove(Marks one, Marks other) => one > other;

    public static bool IsAtLeast(Far one, Far other) => one >= other;

    public static bool IsNone(Grade grade) => grade == 0;

    public static int NumberOf(Grade grade) => (int)grade;

    public static int NextAfter(Grade grade) => (int)grade + 1;

    public static long LongOf(Grade grade) => (long)grade;

    public static long LongOfSlope(Slope slope) => (long)slope * 3;

    public static byte ByteOf(Tint tint) => (byte)tint;

    public static short ShortOf(Grade grade) => (short)grade;

    public static double RealOf(Grade grade) => (double)grade;

    public static long LongOfFar(Far far) => (long)far + 1;

    public static int CheckedByte(Grade grade) => checked((byte)grade);

    public static Grade FromNumber(int number) => (Grade)number;

    public static Tint TintFrom(int number) => (Tint)number;

    public static Slope SlopeFrom(int number) => (Slope)number;

    public static Marks MarksFrom(uint number) => (Marks)number;

    public static Far FarFrom(long number) => (Far)number;

    public static Grade Next(Grade grade) => grade + 1;

    public static Marks Both(Marks one, Marks other) => one | other;

    public static Marks Without(Marks one, Marks other) => one & ~other;

    public static bool HasLast(Marks marks) => (marks & Marks.Last) != 0;

    public static bool HasSecond(Marks marks) => (marks & Marks.Second) == Marks.Second;

    public static string NameOf(Grade grade) => grade switch
    {
        Grade.None => "none",
        Grade.Mid => "mid",
        Grade.High => "high",
        _ => "other",
    };

    public static int WeightOf(Tint tint)
    {
        switch (tint)
        {
            case Tint.Red: return 3;
            case Tint.Green: return 5;
            case Tint.Blue: return 8;
            default: return 0;
        }
    }

    public static int CountOf(Grade[] grades, Grade wanted)
    {
        int count = 0;
        foreach (Grade one in grades)
            if (one == wanted) count++;
        return count;
    }

    public static void Put(Grade[] grades, int at, Grade grade) => grades[at] = grade;

    public static void PutTint(Tint[] tints, int at) => tints[at] = Tint.Blue;

    public static Slope Steepest(Slope[] slopes) => slopes.Length == 0 ? Slope.Down : slopes[^1];

    public static void Raise(ref Grade grade) => grade++;

    public static void Mark(ref Marks marks, bool isLast) => marks |= isLast ? Marks.Last : Marks.First;

    public static int SumOfPlaces(Grade grade)
    {
        Raise(ref grade);
        return (int)grade;
    }

    public static Grade OrMid(Grade? grade) => grade ?? Grade.Mid;

    public static bool IsGrade(object given) => given is Grade;

    public static Grade Unpack(object given) => (Grade)given;

    public static object Pack(Grade grade) => grade;

    public static Grade Default() => default;

    public static Grade[] Made(int count, Grade grade)
    {
        var made = new Grade[count];
        for (int i = 0; i < made.Length; i += 2) made[i] = grade;
        return made;
    }

    public static string Written(Grade grade) => grade.ToString();

    public static bool AreEqual(Grade one, Grade other) => EqualityComparer<Grade>.Default.Equals(one, other);

    public static int Found(Dictionary<Grade, int> numbers, Grade grade) => numbers.TryGetValue(grade, out int number) ? number : -1;
}

/// <summary>A class with such fields.</summary>
public sealed class Lesson
{
    private Grade _grade;
    private Tint _tint;
    private Marks _marks;
    private int _count;

    public Grade Grade => _grade;

    public void Set(Grade grade, Tint tint)
    {
        _grade = grade;
        _tint = tint;
        _count++;
    }

    public bool IsMarked(Marks marks) => (_marks & marks) != 0 || (_tint == Tint.Green && _count > 1);

    public void Add(Marks marks) => _marks ^= marks;
}

/// <summary>A class that has its interface from there.</summary>
public sealed class Taker : ITake
{
    internal int Taken;

    public int Take(int given) => Taken += given;
}

/// <summary>A class that is derived from one of there.</summary>
public class LargeBasket : Basket
{
    internal int Extra;

    public override int Take(int given) => base.Take(given) + Extra;

    public int Peek() => Extra;

    /// <summary>The method of the base class, and not that of this one.</summary>
    public int TakeBelow(int given) => base.Take(given);

    /// <summary>One of each.</summary>
    public bool TakesTheSame(int given) => base.Take(given) == Take(given);
}

public sealed class TroubleHere() : TroubleElsewhere("here");

/// <summary>Code that uses classes, structs and delegates of such a library.</summary>
public static class FromElsewhere
{
    public static int TakeOne(ITake from) => from.Take(1);

    public static int TakeOfOwn(Taker from) => from.Take(2) + from.Taken;

    public static int TakeTwice(Taker from) => ((ITake)from).TakeTwice(3);

    public static int TakeAsInterface(int given)
    {
        ITake taker = given < 0 ? new LargeBasket() : new Taker();
        return taker.Take(given) + taker.Take(given);
    }

    public static int CountOf(Basket basket) => basket.Count;

    public static int Fill(LargeBasket basket)
    {
        basket.Extra = 5;
        basket.Count = 7;
        return basket.Extra + basket.Count;
    }

    public static int TakeLarge(LargeBasket basket) => basket.Take(4);

    public static bool IsBasket(object given) => given is Basket;

    public static bool IsTaker(LargeBasket basket) => (object)basket is ITake;

    public static bool IsTakerAfterAll(object given) => given is ITake;

    public static int Most() => Basket.Most;

    public static int TwiceOf(int given) => Tools.Twice(given) + 1;

    /// <summary>The compiler writes a class for such a list into each of the two libraries, and gives both one name.</summary>
    public static int OfBothLists(int given)
    {
        IReadOnlyList<int> own = [given, 5];
        return own[1] + Tools.LastOf(given);
    }

    public static int Turned(int given, int more)
    {
        Turn turn = x => x + more;
        return turn(given);
    }

    public static int TurnedElsewhere(int given, int more) => Tools.Use(x => x + more, given);

    public static int OfPair(int number)
    {
        var pair = new Pair(number, null);
        pair.Add(2);
        return pair.Number;
    }

    /// <summary>The method changes the value, and not a copy of it.</summary>
    public static int WrittenPair(int number)
    {
        var pair = new Pair(number, null);
        string text = pair.ToString();
        return pair.Number + text.Length;
    }

    public static object? OtherOf(Pair pair) => pair.Other;

    public static Pair Same(Pair pair) => pair;

    public static bool AreEqual(Pair one, Pair other) => one.Equals(other);

    public static int Kept(int number) => new Holder<int>(number).Value;

    public static int CatchesAbove(bool isHere)
    {
        try
        {
            throw isHere ? new TroubleHere() : new InvalidCastException();
        }
        catch (InvalidOperationException)
        {
            return 1;
        }
        catch (InvalidCastException)
        {
            return 2;
        }
    }

    public static int CatchesElsewhere(bool isHere)
    {
        try
        {
            if (isHere) throw new TroubleHere();
            return int.Parse("x", CultureInfo.InvariantCulture);
        }
        catch (TroubleElsewhere trouble)
        {
            return trouble.Message.Length;
        }
        catch (FormatException)
        {
            return -1;
        }
    }

    public static Type TypeOf() => typeof(Pair);

    public static bool IsEnum() => typeof(Grade).IsEnum;

    public static bool IsStruct() => typeof(Pair).IsValueType;
}

/// <summary>Code of the other library calls a method of this class. The program does not say so: it names the interface, and not that this has such a method.</summary>
internal sealed class Porter : IHost
{
    private object? _last;

    public int Meet(object guest)
    {
        _last = guest;
        return 1;
    }

    public static int LettersAfterTwo()
    {
        var porter = new Porter();
        int met = porter.Meet(new Coat()) + Inn.MeetItself(porter);
        return porter.Letters() + met;
    }

    /// <summary>It can be a coat, as the code here shows, and it can be what the other library has handed over.</summary>
    public int Letters() => _last is null ? 0 : _last.ToString()!.Length;

    public override string ToString() => "porter";
}

internal sealed class Coat
{
    public override string ToString() => "coat";
}

public static class Guests
{
    public static int Letters() => Porter.LettersAfterTwo();

    public static int TakenByOther(int given) => new Basket().Take(given);

    public static int TakenByOneOf(int given)
    {
        Basket[] all = [new Basket(), new Basket()];
        return all[given & 1].Take(given);
    }
}

[System.Runtime.CompilerServices.InlineArray(2)]
internal struct TwoNames
{
    private string _first;
}

internal struct NameAndTwo
{
    public string Name;
    public int First;
    public int Second;
}

internal static class ByAny
{
    public static int Shifted<T>(T by, int n) where T : struct, IShift
    {
        int[] all = [n, 2];
        int other = 0;
        by.Shift(all, 0, ref other);
        all[0] = n;
        Hands.Change();
        return all[0] + other;
    }
}

/// <summary>What the other library can change when it is called, and what it cannot reach.</summary>
public static class Reached
{
    /// <summary>The array is kept there, and the struct with the method is given as a place.</summary>
    public static int ByAStruct(int n) => ByAny.Shifted(new Shifter(), n);

    /// <summary>From the first one it is not far to the second.</summary>
    public static string BesideTheFirst(string a, string b)
    {
        TwoNames two = default;
        two[0] = a;
        two[1] = b;
        Hands.ChangeNext(ref two[0]);
        return two[1];
    }

    /// <summary>The same in a struct with a reference in it.</summary>
    public static int BesideAField(string name, int n)
    {
        var all = new NameAndTwo { Name = name, First = n, Second = 5 };
        Hands.RaiseNext(ref all.First);
        return all.Name is null ? all.Second : (10 * all.Second) + all.First;
    }

    /// <summary>In a loop, the variables of the method have another name in the model.</summary>
    public static int BesideInALoop(string name, int n)
    {
        var all = new NameAndTwo { Name = name, First = n, Second = 5 };
        for (int i = 0; i < (n & 3); i++) Hands.RaiseNext(ref all.First);
        return all.Name is null ? all.Second : (10 * all.Second) + all.First;
    }

    /// <summary>Two references into one struct, and two to one variable.</summary>
    public static int Swapped(string name, int n)
    {
        var all = new NameAndTwo { Name = name, First = n, Second = 5 };
        Hands.Swap(ref all.First, ref all.Second);
        Hands.Swap(ref all.Second, ref all.First);
        Hands.Swap(ref n, ref n);
        Hands.Swap(ref n, ref all.Second);
        return (100 * n) + (10 * all.First) + all.Second + (all.Name is null ? 1 : 0);
    }

    public static int BesideAnother(int n)
    {
        int[] own = [n, 3];
        int other = 4;
        Hands.Raise(ref other);
        Hands.Change();
        return own[1] + other;
    }

    public static int ReadTwice(int[] shared)
    {
        int n = 1;
        Hands.Raise(ref n);
        return shared.Length == 0 ? n : shared[0] + shared[0];
    }
}

/// <summary>A struct of the other library has a reference in it, which the code here does not show.</summary>
public static class KeptThere
{
    public static int ByAReference(int n)
    {
        int[] all = [1, 2];
        Held held = Hands.Hold(ref all[0]);
        all[0] = n;
        Hands.Write(held, 99);
        return all[0];
    }
}
