// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;

namespace Diesis.Samples;

/// <summary>A class whose methods another class can fill in its own way.</summary>
internal class Tariff
{
    public int Base = 10;
    public int Asked;

    public virtual int Price(int amount) => Base + amount;
    public virtual int Fee => 1;
    public virtual void Note(int by) => Asked += by;
    public virtual int Hidden(int amount) => amount + 100;
    public virtual int Fixed(int amount) => amount - 1;
    public virtual T Same<T>(T one, T other) where T : struct => one;
    public virtual Tariff Copy() => new() { Base = Base };

    /// <summary>Puts back what it writes, and looks at another object in between.</summary>
    public virtual int Peek(Tariff other) { int old = Asked; Asked = 7; int seen = other.Asked; Asked = old; return seen; }

    /// <summary>A property that writes, and puts back what was there.</summary>
    public virtual int Glance { get { int old = Asked; Asked = Base; int seen = Asked; Asked = old; return seen; } }

    /// <summary>Fails for zero.</summary>
    public virtual int Share(int by) => Base / by;
    public virtual double Rate(int by) => Base / by;

    /// <summary>Has written already when it throws.</summary>
    public virtual void NoteUpTo(int most) { Asked++; if (Asked > most) throw new InvalidOperationException(); }

    /// <summary>Not virtual. What it calls writes, and puts back.</summary>
    public int GlanceTwice(Tariff other) => Peek(other) + Peek(other);

    /// <summary>Make the exception that somebody else throws.</summary>
    public virtual Exception Problem(int amount) => amount < 0 ? new ArgumentException("few") : new InvalidOperationException("many");
    public virtual object Hint(int amount) => amount;
    public Exception WorstOf(int amount) => Problem(-amount);

    /// <summary>Not virtual, and calls what is.</summary>
    public int Total(int amount) => Price(amount) + Fee;

    /// <summary>Calls itself on the same object, and another class may stop that.</summary>
    public int Twice(int amount) { Note(1); return Price(amount) * 2; }
}

/// <summary>Leaves most as it is. Has a method that only has the name of the one above.</summary>
internal class LocalTariff : Tariff
{
    public int Extra = 3;

    public override int Fee => Extra;
    public new virtual int Hidden(int amount) => amount + 200;
    public sealed override int Fixed(int amount) => amount - 2;
}

/// <summary>Takes the place of the nearest one: <c>Hidden</c> is the second of that name.</summary>
internal sealed class NightTariff : LocalTariff
{
    public int Hour = 22;

    public override int Price(int amount) => base.Price(amount) * 2 + Hour;
    public override void Note(int by) { base.Note(by); base.Note(by); Hour++; }
    public override int Hidden(int amount) => amount + 300;
    public override Exception Problem(int amount) => new NotSupportedException("night");
    public override Exception Hint(int amount) => new NotSupportedException("hint");
    public override T Same<T>(T one, T other) => other;
    public override NightTariff Copy() => new() { Base = Base, Hour = Hour + 1 };

    public int Own(int amount) => Price(amount) + Hidden(amount);
}

/// <summary>Gives an array away that it had in a field.</summary>
internal class OpenRows
{
    public int[] Upper = [1];
    public int[] Lower = [2];
    public virtual int[] Empty() { int[] taken = Upper; Upper = []; return taken; }
}

internal sealed class LockedRows : OpenRows
{
    public int Emptied;
    public override int[] Empty() { Emptied++; return base.Empty(); }
}

/// <summary>A generic class above, with its type argument given below.</summary>
internal abstract class Scale<T>
{
    public T Last = default!;
    public int Count;

    public abstract int Weigh(T thing);
    public virtual void Put(T thing) { Last = thing; Count++; }
    public virtual int Put(int thing, int more) => thing + more;

    /// <summary>What it calls is open here.</summary>
    public int WeighTwice(T thing) { Put(thing); return Weigh(thing) + Weigh(Last); }
}

internal sealed class NumberScale : Scale<int>
{
    public override int Weigh(int thing) => thing * 2 + Count;
    public override void Put(int thing) { base.Put(thing + 1); Count++; }
}

/// <summary>Ends a method for all classes below, though it is abstract itself.</summary>
internal abstract class HalfDone : Tariff
{
    public sealed override int Price(int amount) => amount / 2;
    public abstract int Open();
}

/// <summary>Its constructor calls what a class below may fill.</summary>
internal class Prepared
{
    public int Size;
    public int Ready;

    public Prepared(int size) { Size = size; Prepare(); }
    protected virtual void Prepare() => Ready = Size + 1;
}

internal sealed class WellPrepared(int size) : Prepared(size)
{
    protected override void Prepare() => Ready = -Size;
}

/// <summary>Nothing can change an object of these. One is kept under the name of the other.</summary>
internal class Medal(int worth)
{
    public int Worth { get; } = worth;
    public virtual int Value() => Worth;
}

internal sealed class GoldMedal(int worth) : Medal(worth)
{
    public override int Value() => Worth * 100;
}

/// <summary>Give a more and more exact type back. Each takes the places of all above.</summary>
internal class Paper
{
    public int Size = 1;
    public virtual Paper Next() => new() { Size = Size + 1 };
    public virtual object Any() => this;
    public virtual int Hidden() => 1;
}

internal class Letter : Paper
{
    public int Pages = 2;
    public override Letter Next() => new() { Size = Size + 2 };
    public override Paper Any() => this;
    protected new virtual int Hidden() => 2;
    public int ReadHidden() => Hidden();
}

internal class LongLetter : Letter
{
    public override Letter Next() => new() { Size = Size + 3 };
    public override Letter Any() => this;
}

internal class LastLetter : LongLetter
{
    public override LastLetter Next() => new() { Size = Size + 4 };
    protected override int Hidden() => 3;
}

internal sealed class NoLetter : LastLetter;

/// <summary>A class that leaves a part open, and calls it over several steps. Nothing can change an object of it.</summary>
internal abstract class Outline(int name)
{
    public int Name { get; } = name;
    public abstract int Area { get; }
    public virtual bool IsLarge => Area > 100;
    public int Report(int times) => IsLarge ? Name : Rows(times);
    private int Rows(int times) { int all = 0; for (int i = 0; i < times; i++) all += Area; return all; }
}

internal sealed class Ring(int name, int radius) : Outline(name)
{
    public int Radius { get; } = radius;
    public override int Area => 3 * Radius * Radius;
}

/// <summary>A struct with a method that generic code calls through the one of <c>object</c>.</summary>
internal readonly struct Milestone(int at)
{
    public readonly int At = at;
    public override int GetHashCode() => At * 31;
}

/// <summary>Keeps what the method of another type gives, whatever type it is.</summary>
internal readonly struct WithHash<T>(T key) where T : struct
{
    public readonly int Hash = key.GetHashCode();
}

/// <summary>Has an object that can be of a derived class.</summary>
internal sealed class Office
{
    public Tariff Own = new();
    public int Open;
}

internal sealed class Closed
{
    public Tariff? Other;
}

internal static class Overridden
{
    // The object is given: its class has to be exactly the one that is named.
    public static int OfGiven(Tariff tariff, int amount) => tariff.Price(amount);
    public static int FeeOf(Tariff tariff) => tariff.Fee;

    // The number of elements and the elements themselves say what comes out. The lambda is called all the same.
    public static int[] OrderedWhileItIsAsked(Tariff tariff, int[] values) => System.Linq.Enumerable.ToArray(System.Linq.Enumerable.OrderBy(values, x => { _ = tariff.Fee; return x; }));
    public static bool AnyThatIsAsked(Tariff tariff, string text) => System.Linq.Enumerable.Any(System.Linq.Enumerable.Select(text, c => tariff.Price(c)));
    public static int Changes(Tariff tariff, int by) { tariff.Note(by); return tariff.Asked; }
    public static int InBetween(LocalTariff tariff, int amount) => tariff.Price(amount) + tariff.Fee + tariff.Hidden(amount);
    public static int ByTheNameAbove(LocalTariff tariff, int amount) { Tariff above = tariff; return above.Hidden(amount); }
    public static int OverACall(Tariff tariff, int amount) => OfGiven(tariff, amount) + 1;
    public static int OverAMethod(Tariff tariff, int amount) => tariff.Total(amount) + tariff.Twice(amount);
    public static int OfAll(List<Tariff> tariffs, int amount) { int all = 0; foreach (Tariff tariff in tariffs) all += tariff.Price(amount); return all; }
    public static int OfAnArray(Tariff[] tariffs) => tariffs.Length > 1 ? tariffs[1].Fee : 0;
    public static int OfTwo(Tariff tariff, LocalTariff local) => tariff.Fee + local.Fee;
    public static bool OfGenericMethod(Tariff tariff) => tariff.Same(true, false);
    public static int OfCoin(Medal coin) => coin.Value();
    public static int NewOrGiven(Medal coin, bool isNew)
    {
        if (isNew) coin = new Medal(1);
        return coin.Value();
    }
    public static int OfAField(Office office, int amount) { office.Open++; return office.Own.Price(amount); }
    public static int AfterItIsChanged(Office office, int amount) { office.Own.Note(2); office.Own = new Tariff { Base = amount }; return office.Own.Price(office.Own.Fee); }

    public static int InheritedOnGiven(LocalTariff tariff, int amount) => tariff.Total(amount);

    public static bool OfOpenRecords(Open a, Open b) => a == b;
    public static bool OfARecordInARecord(Parcelled a, Parcelled b) => a == b;
    public static bool OfTwoPennies(Penny a, Penny b) => OfAnyType.AreEqual(a, b);
    public static Open WithAnOpenRecord(Open a) => a with { Number = a.Number + 1 };
    public static int Throws(Tariff tariff, int amount) => amount > 5 ? throw tariff.Problem(amount) : amount;
    public static int ThrowsOverACall(Tariff tariff, int amount) => amount > 5 ? throw tariff.WorstOf(amount) : amount;

    // Two objects are given, and nothing is left of what is written to the first.
    public static int PutBack(Tariff one, Tariff other) { int old = one.Asked; one.Note(3); int seen = other.Asked; one.Asked = old; return seen; }
    public static int PutBackInside(Tariff one, Tariff other) => one.Peek(other);
    public static int PutBackByAnInherited(LocalTariff one, LocalTariff other) => one.Peek(other) + other.Fee;
    public static int BeforeAnException(Tariff one, Tariff other, int most) { int old = one.Asked; one.Note(1); if (other.Asked > most) throw new InvalidOperationException(); one.Asked = old; return old; }
    public static int PutBackOverTwoCalls(Tariff one, Tariff other) => PutBackInside(one, other) + 1;
    public static int PutBackOverAnInherited(LocalTariff one, LocalTariff other) => one.GlanceTwice(other);
    public static int PutBackInAProperty(Tariff one, Tariff other) => one.Glance + other.Asked;
    public static int PutBackByAFunctionOfTheOther(Tariff one, Tariff other) => other.Peek(one) - one.Asked;
    public static int WrittenBeforeItThrows(Tariff one, Tariff other, int most) { one.NoteUpTo(most); return other.Asked; }
    public static int TakenAndWritten(OpenRows rows) { int[] taken = rows.Empty(); if (taken.Length > 0) taken[0] = 9; return rows.Lower.Length > 0 ? rows.Lower[0] : -1; }
    public static int TakenAndWrittenBelow(LockedRows rows) { int[] taken = rows.Empty(); if (taken.Length > 0) taken[0] = 9; return rows.Lower.Length > 0 ? rows.Lower[0] : -1; }

    private static int Both(int count, bool isMore) => isMore ? count + 1 : count;
    public static int FeeBeforeAText(Tariff tariff, string text) => Both(tariff.Fee, text.Equals("abc"));
    public static int OnlyRead(Tariff one, Tariff other) => one.Price(other.Asked) + other.Price(one.Asked);
    public static int WrittenAndGiven(Tariff one, Tariff other, int by) { one.Note(by); return other.Price(1); }

    // There may be no object, and then no method runs.
    public static int OfAFieldThatMayBeEmpty(Closed closed, int amount) => closed.Other?.Price(amount) ?? -1;
    public static int OfAFieldWithoutAsking(Closed closed, int amount) => closed.Other!.Price(amount);
    public static int WhatIsGivenComesFirst(Closed closed, int amount) => closed.Other!.Price(10 / amount);
    public static int InheritedOnAFieldThatMayBeEmpty(Closed closed, int amount) => closed.Other!.Total(amount);
    public static int OfAFieldThatIsFilled(Closed closed, int amount) { closed.Other ??= new Tariff { Base = amount }; return closed.Other.Price(amount); }

    public static int NewOrGivenOfOnePlace(Tariff tariff, bool isNew) { if (isNew) tariff = new Tariff { Base = 1 }; return tariff.Price(3); }
    public static int ThrowsNeverHere(Tariff tariff) => tariff.Fee > 1 ? throw (Exception)tariff.Hint(1) : 1;

    // The class of the object is known.
    public static int OfNothing(int amount) { Tariff? tariff = null; return tariff!.Price(amount); }
    public static int OfAnEmptyField(int amount) => new Closed().Other!.Price(amount);
    public static GoldMedal? PerhapsGold(int worth) => worth > 3 ? new GoldMedal(worth) : null;
    public static int OfASealedResultOrNothing(int worth) => PerhapsGold(worth)?.Value() ?? -1;
    public static int ThrowsAtNight(NightTariff tariff, int amount) => amount > 5 ? throw tariff.Problem(amount) : amount;
    public static int ThrowsOverACallAtNight(NightTariff tariff, int amount) => amount > 5 ? throw tariff.WorstOf(amount) : amount;
    public static int OfNew(int amount) => new Tariff { Base = amount }.Price(amount);
    public static int OfNewBelow(int amount) { Tariff tariff = new NightTariff { Hour = 7 }; tariff.Note(3); return tariff.Price(amount) + tariff.Fee + tariff.Asked; }
    public static int BothHidden(int amount) { var tariff = new NightTariff(); Tariff above = tariff; return above.Hidden(amount) * 1000 + tariff.Hidden(amount); }
    public static int OfSealed(NightTariff tariff, int amount) => tariff.Price(amount) + tariff.Fee;
    public static int OfSealedBySecondName(NightTariff tariff, int amount) { LocalTariff local = tariff; Tariff above = local; return local.Hidden(amount) - above.Hidden(amount); }
    public static int OfSealedMethod(LocalTariff tariff, int amount) => tariff.Fixed(amount);
    public static int OfHalfDone(HalfDone tariff, int amount) => tariff.Price(amount);
    public static int OfGenericClass(NumberScale scale, int thing) { scale.Put(thing); return scale.Weigh(scale.Last) + scale.Put(1, 2); }
    public static bool OfGenericMethodBelow(NightTariff tariff) => tariff.Same(true, false);
    public static long OfGenericMethodOfNumbers(NightTariff tariff, long a, long b) => tariff.Same(a, b);
    public static int MoreExactResult(NightTariff tariff) { NightTariff copy = tariff.Copy(); copy.Base = 1; return copy.Hour + tariff.Base; }
    public static int MoreAndMoreExact(int size)
    {
        Paper[] none = [];
        Paper paper = new Paper { Size = size }, letter = new Letter { Size = size }, longer = new LongLetter { Size = size }, last = new NoLetter { Size = size };
        return none.Length + paper.Next().Size + letter.Next().Size * 10 + longer.Next().Size * 100 + last.Next().Size * 1000 + last.Hidden() * 7 + letter.Hidden();
    }
    public static int InheritedThatCalls(NightTariff tariff, int amount) => tariff.Total(amount);
    public static int ByTheNearerName(int size) { Letter letter = new NoLetter { Size = size }; return letter.Next().Size + letter.ReadHidden(); }
    public static int InheritedTwice(NightTariff tariff, int amount) => tariff.Total(amount) + tariff.Twice(amount) + tariff.Total(amount);
    public static int InheritedOnNew(int amount) { Tariff tariff = new LocalTariff { Extra = amount }; return tariff.Total(amount); }
    public static int OfOneThatIsOpenAbove(NumberScale scale, int thing) => scale.WeighTwice(thing);
    public static int OfOneThatEndsWell(Ring circle) => circle.Report(3);
    public static int OwnMethods(NightTariff tariff, int amount) => tariff.Own(amount);
    public static int NewByHelper(int amount) => OfGiven(new Tariff { Base = 4 }, amount);
    public static int OfNewPrepared(int size) => new Prepared(size).Ready;
    public static int OfNewCoinByAnotherName(int worth) { Medal coin = new GoldMedal(worth), other = new GoldMedal(3); Medal same = coin; return coin.Value() + other.Value() * 7 + same.Worth; }
    public static int OfNewCoinOnTwoWays(int worth, bool isLarge)
    {
        Medal coin = new GoldMedal(worth);
        int value = coin.Value();
        if (isLarge) coin = new Medal(value);
        return coin.Worth + value;
    }
    public static int OfNewCoin(int worth) => new GoldMedal(worth).Value() + new Medal(worth).Value();
    public static int OfANumberInGenericCode(int key) => new WithHash<int>(key).Hash;
    public static int OfAStructInGenericCode(int at) => new WithHash<Milestone>(new Milestone(at)).Hash;
    public static int OfAStruct(int at) { var there = new Milestone(at); return there.GetHashCode(); }
    public static int PutBackAtNight(NightTariff one, NightTariff other) => one.Peek(other);
    public static int HashOf(NightTariff tariff) => tariff.Price(tariff.Base);
    public static int OfFieldThatIsNew(int amount) { var tariff = new Tariff(); tariff.Note(amount); tariff.Note(amount); return tariff.Asked; }
}

/// <summary>What a model cannot know.</summary>
internal static class RefusedOverridden
{
    private static readonly Medal Known = new GoldMedal(2);
    private static readonly Medal Plain = new(2);

    public static int OfAbstract(Scale<int> scale) => scale.Weigh(3);
    public static int OfOpen(HalfDone tariff) => tariff.Open();
    public static int GivenAsAbove(LocalTariff tariff) => Overridden.FeeOf(tariff);
    public static int NewAsAbove(int amount) => Overridden.OfGiven(new NightTariff(), amount);
    public static Tariff Any(int hour) => new NightTariff { Hour = hour };
    public static int OfAResult(int hour) => Any(hour).Fee;
    public static int OfAResultAndGiven(Tariff tariff, int hour) { int fee = tariff.Fee; return fee + Any(hour).Fee; }
    public static Medal AsCoin(GoldMedal coin) => coin;
    public static int OfAChangedName(GoldMedal gold, Medal coin) { int worth = coin.Value(); Medal other = AsCoin(gold); return worth + other.Value(); }
    public static int OfAStaticField() => Known.Value();
    public static int OfAPlainStaticField(Medal coin) => coin.Value() + Plain.Value();
    public static int OpenAndGiven(Outline figure) => figure.Report(1);
    public static int ThrowsWithoutSaying(Tariff tariff, int most) => tariff.Fee > most ? throw (Exception)tariff.Hint(1) : 1;
    public static int SaysLess(NightTariff tariff) { _ = ((Tariff)tariff).Hint(1); return tariff.Fee; }
    public static bool OfARecordBelow(Square a, Figure b) => b == a;
    public static Medal? Perhaps(int worth) => worth > 3 ? new GoldMedal(worth) : null;
    public static int OfAResultOrNothing(int worth) => Perhaps(worth)?.Value() ?? -1;
    public static int CaughtAfterAWrite(Tariff one, Tariff other, int most)
    {
        try
        {
            one.NoteUpTo(most);
        }
        catch (InvalidOperationException)
        {
            return other.Asked;
        }
        return 0;
    }
    private static int Both(int count, bool isMore) => isMore ? count + 1 : count;
    public static int ShareBeforeAText(Tariff tariff, int by, string text) => Both(tariff.Share(by), text.Equals("abc"));
    public static double RateOrNothing(Tariff tariff, int by) => Math.Max(tariff.Rate(by), double.NaN);
    public static int PeekAtItself(Tariff tariff) => tariff.Peek(tariff);
    public static int BelowInAnEmptyField(Closed closed, int amount) { closed.Other = new NightTariff(); return closed.Other.Price(amount); }
    public static int BelowInAField(Office office, int amount) { office.Own = new NightTariff(); return office.Own.Price(amount); }
    public static int PreparedBelow(int size) => new WellPrepared(size).Ready;
    public static int OfNewCoinAfterwards(int worth, bool isLarge) { Medal coin = new GoldMedal(worth); if (isLarge) coin = new Medal(1); return coin.Value(); }
    public static int NewCoinOverALoop(int worth) { Medal coin = new GoldMedal(worth); int all = 0; for (int i = 0; i < 3; i++) all += coin.Value(); return all; }
    public static int IntoAnArray(GoldMedal gold) { Medal[] coins = [gold]; return coins[0].Value(); }
    public static int IntoAList(GoldMedal gold) { var coins = new List<Medal> { gold }; return coins[0].Value(); }
    public static string Text(Tariff tariff) => tariff.ToString()!;
    public static int Hash(NightTariff tariff) => tariff.GetHashCode();
    public static int ByAFunction(Tariff tariff) { Func<int, int> price = tariff.Price; return price(1); }
}

/// <summary>A record that others may be derived from, with another one in it.</summary>
public record Parcelled(Open Inner, int Number);
