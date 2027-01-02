// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;

namespace Diesis.Samples;

internal interface IHasLimit
{
    long Limit { get; }
}

/// <summary>The rules of a shop: what most methods want from an object behind an interface.</summary>
internal interface IRules : IHasLimit
{
    bool IsSale { get; }

    decimal Rate { get; }

    DayOfWeek Closed { get; }

    int? Bonus { get; }

    string Name { get; }

    /// <summary>What a class can leave as it is, or fill in its own way.</summary>
    int Largest => 100;

    /// <summary>What nobody can fill in another way.</summary>
    sealed int Twice => 2 * Largest;

    int[] Steps { get; }

    int Asked { get; set; }

    int this[int index] { get; }

    int Of(int amount);
}

internal interface IPair<T>
{
    T First { get; }

    T Second { get; }
}

/// <summary>Leads to another interface, and to itself.</summary>
internal interface IBranch
{
    IHasLimit Root { get; }

    IBranch Next { get; }

    int Depth { get; }
}

/// <summary>Two interfaces with a property of one name.</summary>
internal interface IOther
{
    long Limit { get; }
}

internal interface IBothLimits : IHasLimit, IOther
{
    new int Limit { get; }
}

/// <summary>Properties that may give null, as C# says it with <c>?</c>, beside one that does not.</summary>
internal interface IMail
{
    Stamp First { get; }

    Stamp? Newest { get; }

    IHasLimit? Room { get; }

    int[]? Weights { get; }

    [property: System.Diagnostics.CodeAnalysis.MaybeNull]
    Stamp Lost { get; }
}

/// <summary>An interface with a property that takes null and never says that it gives it back.</summary>
internal interface IDrawer
{
    [System.Diagnostics.CodeAnalysis.AllowNull]
    Stamp Kept { get; set; }
}

#nullable disable
/// <summary>Says nothing about null.</summary>
internal interface IOldMail
{
    Stamp First { get; }
}
#nullable restore

/// <summary>Has nothing that a model could speak about.</summary>
internal interface IWriter
{
    void Write(int number);
}

internal static class Interfaces
{
    public static long Capped(IRules rules, long amount) => rules.IsSale ? Math.Min(amount, rules.Limit) : amount;

    /// <summary>Asks twice. Both times the property gives the same.</summary>
    public static long TwoQuestions(IRules rules) => rules.Limit == long.MaxValue ? 0 : rules.Limit + 1;

    public static int ByItsOwn(IRules rules) => rules.Largest - rules.Twice;

    public static decimal Price(IRules rules, decimal amount) => amount * rules.Rate;

    public static bool LostIsThere(IMail mail) => mail.Lost is not null;

    public static bool KeptIsNull(IDrawer drawer) => drawer.Kept is null;

    public static int KeptDay(IDrawer drawer) => drawer.Kept is null ? -1 : drawer.Kept.Day;

    public static bool IsOpen(IRules rules, DayOfWeek day) => day != rules.Closed;

    public static int WithBonus(IRules rules, int amount) => amount + (rules.Bonus ?? 0);

    public static bool IsNamed(IRules rules, string name) => rules.Name == name;

    /// <summary>Hands the object on as one behind the interface that its own asks for.</summary>
    public static long OverACall(IRules rules, long amount) => LimitOf(rules) - Capped(rules, amount);

    private static long LimitOf(IHasLimit from) => from.Limit;

    public static IHasLimit AsAskedFor(IRules rules) => rules;

    public static int Sum(IPair<int> pair) => pair.First + pair.Second;

    public static long Mixed(IPair<int> numbers, IPair<bool> flags) => flags.First ? numbers.First : flags.Second ? numbers.Second : -1;

    public static long FromTheRoot(IBranch branch) => branch.Root.Limit + branch.Depth;

    public static long OfBothNames(IBothLimits both) => both.Limit + ((IHasLimit)both).Limit - ((IOther)both).Limit;

    /// <summary>Writes to an array as well. What the properties give does not depend on it: a theorem has to say so.</summary>
    public static void Fill(IRules rules, int[] into)
    {
        for (int i = 0; i < into.Length; i++) into[i] = rules.Largest;
    }

    /// <summary>What a property gives has no place, so the variable is another one.</summary>
    public static void IntoAVariable(IRules rules, ref int into) => into += rules.Largest;

    public static IHasLimit Larger(IHasLimit a, IHasLimit b) => a.Limit < b.Limit ? b : a;

    public static long Total(IHasLimit[] all)
    {
        long sum = 0;
        foreach (IHasLimit one in all) sum += one.Limit;
        return sum;
    }

    public static long TotalOfSales(IRules[] all, IHasLimit other)
    {
        long sum = 0;
        for (int i = 0; i < all.Length; i++) if (all[i].IsSale) sum += Larger(all[i], other).Limit;
        return sum;
    }

    public static int NewestValue(IMail mail) => mail.Newest?.Value ?? -1;

    public static int NewestDay(IMail mail) => mail.First.Value / 3 + mail.Newest!.Day;

    public static int FirstDay(IMail mail) => mail.First is null ? 0 : mail.First.Day;

    public static long RoomOf(IMail mail) => mail.Room is { Limit: > 5 } room ? room.Limit : 0;

    public static Stamp? OneOf(IMail mail, int number) => number > 0 ? mail.First : mail.Newest;

    public static int LostDay(IMail mail) => mail.Lost!.Day;

    public static int OldDay(IOldMail mail) => mail.First.Day;

    public static bool OldIsThere(IOldMail mail) => mail.First is not null;

    public static int NewestOfPair(IPair<Stamp> pair) => pair.First.Day + pair.Second.Day;

    public static long MaybeOverACall(IRules? rules) => LimitIfGiven(rules) + LimitIfGiven(null);

    private static long LimitIfGiven(IHasLimit? from) => from?.Limit ?? -1;

    public static int MaybeAsked(IRules rules, bool ask)
    {
        IRules? asked = null;
        if (ask) asked = rules;
        return asked?.Largest ?? -1;
    }

    public static int OrNothing(IRules? rules) => rules is null ? 0 : rules.Largest;

    public static bool Refuses(IRules rules, int amount)
    {
        ArgumentNullException.ThrowIfNull(rules);
        ArgumentOutOfRangeException.ThrowIfGreaterThan(amount, rules.Largest);
        return rules.IsSale;
    }
}

/// <summary>A class with such an object in a field. The model of the class is silent about it.</summary>
internal sealed class Shop(IRules rules, int stock)
{
    private readonly IRules _rules = rules;

    public int Stock { get; } = stock;

    public int Double() => 2 * Stock;

    public long Limit() => _rules.Limit;
}

internal sealed class FixedLimit(long limit) : IHasLimit
{
    public long Limit { get; } = limit;
}

internal static class RefusedInterfaces
{
    public static bool OneOfAPairIsThere(IPair<Stamp> pair) => pair.First is not null;

    public static int WeightsOf(IMail mail) => mail.Weights?.Length ?? 0;

    public static void Writes(IRules rules) => rules.Asked = 1;

    public static int Calls(IRules rules) => rules.Of(2);

    public static int WithIndex(IRules rules) => rules[2];

    public static int GivesAnArray(IRules rules) => rules.Steps[0];

    public static int LeadsBack(IBranch branch) => branch.Next.Depth;

    public static bool AreOne(IRules a, IRules b) => ReferenceEquals(a, b);

    public static bool AreEqual(IRules a, IRules b) => a == b;

    public static bool IsAnother(IHasLimit from) => from is IRules;

    public static bool OtherClass(IHasLimit from) => from is IRules { IsSale: true };

    public static long OfAClass() => Interfaces.Larger(new FixedLimit(4), new FixedLimit(5)).Limit;

    public static long GivesAClass(FixedLimit limit) => Interfaces.Larger(limit, limit).Limit;

    public static void HasNoProperties(IWriter writer) => writer.Write(1);

    public static int OfDotnet(ICollection<int> all) => all.Count;

    public static long InAField(Shop shop) => shop.Limit();

    public static void IntoAnArray(IHasLimit[] all, IHasLimit one) => all[0] = one;

    internal static readonly IHasLimit One = new FixedLimit(4);

    public static long InAStaticField() => One.Limit;

    public static long OfNothing()
    {
        var none = new IHasLimit[2];
        return none[0].Limit;
    }

    public static long InATuple((IHasLimit One, int Two) both) => both.One.Limit;

    public static long OfAnyType<T>(T one) where T : IHasLimit => one.Limit;

    public static long OfAType(IRules rules) => OfAnyType(rules);

    public static long ByReference(ref IHasLimit from) => from.Limit;

    public static void Give(IRules rules, out IHasLimit given) => given = rules;

    public static int HashCode(IRules rules) => rules.GetHashCode();
}
