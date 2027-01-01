// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Threading.Tasks;

namespace Diesis.Samples.OldTests;

/// <summary>
/// Old tests that get an object from elsewhere, and only its declared type says what it can be. The gift, which they make themselves, has nothing to do with it: what that one has in place of <c>Cost</c> is not what runs.
/// </summary>
internal static class UnknownObjects
{
    /// <summary>A test framework, or whoever runs the test, puts something there.</summary>
    internal static class Fixture
    {
        public static Given.IItem Item = null!;
    }

    private static class Taken
    {
        public static Given.IItem Item = new Given.Gift();
    }

    private static int Gift() => new Given.Gift().Cost();

    public static int OfAMethod() => Given.Of(17).Cost() + Gift();

    public static int OfAField() => Given.First.Cost() + Gift();

    public static int OfAFieldOfTheTest() => Fixture.Item.Cost() + Gift();

    public static int OfAFieldThatAnotherOneFills()
    {
        Given.Take(17, out Taken.Item);
        return Taken.Item.Cost() + Gift();
    }

    /// <summary>The list is made here. What is in it can come from <see cref="Stock"/>, which this test does not call.</summary>
    public static int OfAListThatOthersFill() => Shelf.Items.Sum(static item => item.Cost());

    public static void Stock(int euros) => Shelf.Items.Add(Given.Of(euros));

    private static class Shelf
    {
        public static readonly List<Given.IItem> Items = [new Given.Gift()];
    }

    public static int OfAVariable()
    {
        Given.Take(17, out Given.IItem item);
        return item.Cost() + Gift();
    }

    public static int OfAnArray()
    {
        Given.IItem[] items = [new Given.Gift()];
        Given.Fill(items);
        return items[0].Cost();
    }

    public static int OfAList() => Given.Filled(17).Sum(static item => item.Cost()) + Gift();

    public static async Task<int> OfATask() => (await Given.Later(17)).Cost() + Gift();

    public static int OfADelegate()
    {
        int sum = Gift();
        Given.Each(17, item => sum += item.Cost());
        return sum;
    }

    public static int OfADelegateOfTheProject() => Given.Ask(17, static item => item.Cost()) + Gift();

    public static int OfAMethodThatTheProjectCalls() => Given.Show(17, new Adds()) + Gift();

    public static int OfACast() => Given.Anything(17) is object[] all ? ((Given.IItem)all[0]).Cost() + Gift() : 0;

    public static int OfAQuestion() => Given.Anything(17) is object[] all && all[0] is Given.IItem item ? item.Cost() + Gift() : 0;

    public static int OfAMethodOfNet() => Given.Anything(17).Cast<Given.IItem>().First().Cost() + Gift();

    public static int OfCodeForEveryType() => Twice<Given.IItem>(new Given.Gift()).Cost();

    private static T Twice<T>(T item) => Given.Same(Given.Same(item));

    /// <summary>A letter with a text in it is no answer for one with a number.</summary>
    public static int OfAnotherTypeArgument() => Given.Packed(17).Content + new Given.Letter<string>("").Content.Length;

    /// <summary>The class that the test has for one type argument only, and another one for each.</summary>
    public static int BesideOneForEveryType() => Given.Packed(17).Content + new Empty<string>().Count(static held => held.Content is null);

    /// <summary>The words fit for a source of objects. But nothing here was made for one, and another source may have come in unseen.</summary>
    public static string OfAnotherTypeArgumentThatFits() => new Given.ISource<object>[] { new Given.Words() }[0].Next().ToString()!;

    public static int ThroughAHelperForEveryType(Given.IHolds<int> held) => ContentOf(held) + new Empty<string>().Count(static other => other.Content is null);

    private static T ContentOf<T>(Given.IHolds<T> held) => held.Content;

    /// <summary>A call of a method of .NET. Here no abstract method of the project stands for what runs.</summary>
    public static string TextOfOne() => Given.Of(17).ToString()!;

    /// <summary>Only the declaration of the method that the class has in place of the other one says that a price comes.</summary>
    public static string TextOfTheLast() => One(isSeller: true).Last().ToString()!;

    private static Given.Owner One(bool isSeller) => isSeller ? new Given.Seller() : new Given.Owner();

    /// <summary>Optimized code has no variable for the exception.</summary>
    public static string TextOfAnException()
    {
        try
        {
            Given.Sell(17);
            return "";
        }
        catch (Given.SoldOutException problem)
        {
            return problem.Message;
        }
    }

    /// <summary>The class has the method from the one above it, and the call names that of an interface of the test.</summary>
    public static int ThroughAnInterfaceOfTheTest() => One(17).Cost();

    private static ICosts One(int euros) => euros > 0 ? new Own() : new Mine();

    // ---- and where the test names the class of every object ------------------------------------

    public static int OfBoth() => new Given.IItem[] { new Given.Price(17), new Given.Gift() }.Sum(static item => item.Cost());

    public static int OfAFieldThatTheTestFills() => new Keeper(17).Cost;

    /// <summary>Another test reads the field, and cannot change what is in it.</summary>
    public static int OfAFieldThatOthersRead() => Kept.Item.Cost();

    public static bool IsThere() => Kept.Item is not null;

    private static class Kept
    {
        public static readonly Given.IItem Item = Environment.ProcessorCount > 1 ? new Given.Price(17) : new Given.Gift();
    }

    /// <summary>The <c>Equals</c> of the pair belongs to .NET, and it asks the coins.</summary>
    public static bool OfAPair() => (new Given.Coin(1), 2).Equals((new Given.Coin(1), 2));

    public static int OfACallWithItsOwnObject() => Given.Show(0, new Ignores());

    /// <summary>A method that gives a row of rows leads from each type to the next one, without an end.</summary>
    public static int OfRows() => new Given.Row<int>().Rows().Count();

    private interface ICosts
    {
        int Cost();
    }

    private sealed class Own : Given.Fee, ICosts;

    private sealed class Mine : ICosts
    {
        public int Cost() => 0;
    }

    private sealed class Adds : Given.Visitor
    {
        public override int Visit(Given.IItem item) => item.Cost();
    }

    private sealed class Ignores : Given.Visitor
    {
        public override int Visit(Given.IItem item) => 3;
    }

    private sealed class Keeper(int euros)
    {
        private readonly Given.IItem _item = euros > 0 ? new Given.Price(euros) : new Given.Gift();

        public int Cost => _item.Cost();
    }

    private sealed class Empty<T> : List<Given.IHolds<T>>, Given.IHolds<T>
    {
        public T Content => default!;
    }
}
