// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections;
using System.Collections.Generic;
using System.Threading.Tasks;

namespace Diesis.Samples;

/// <summary>Objects that are given to a caller with a type that says less than their class. What a call does with them is in the class.</summary>
internal static class Given
{
    public interface IItem
    {
        int Cost();
    }

    public class Price(int euros) : IItem
    {
        public virtual int Cost() => euros;

        public override string ToString() => $"{euros} euro";
    }

    public sealed class Gift : IItem
    {
        public int Cost() => 0;
    }

    public sealed class Coin(int cents)
    {
        private readonly int _cents = cents;

        public override bool Equals(object? obj) => obj is Coin other && other._cents == _cents;

        public override int GetHashCode() => _cents;
    }

    /// <summary>It is no <see cref="IItem"/>, and has the same method.</summary>
    public class Fee
    {
        public virtual int Cost() => 41;
    }

    public interface IHolds<T>
    {
        T Content { get; }
    }

    public class Parcel<T>(T content) : IHolds<T>
    {
        public T Content => content;
    }

    public sealed class Letter<T>(T content) : Parcel<T>(content);

    public interface ISource<out T>
    {
        T Next();
    }

    public sealed class Words : ISource<string>
    {
        public string Next() => "word";
    }

    public class Row<T>
    {
        public virtual Row<Row<T>> Rows() => new();

        public virtual int Count() => 0;
    }

    public sealed class Basket : List<IItem>;

    public sealed class SoldOutException : Exception
    {
        public override string Message => "sold out";
    }

    public class Owner
    {
        public virtual object Last() => 17;
    }

    public sealed class Seller : Owner
    {
        public override Price Last() => new(17);
    }

    public abstract class Visitor
    {
        public abstract int Visit(IItem item);
    }

    public delegate int Question(IItem item);

    public static IItem First = Of(17);

    public static IItem Of(int euros) => euros == 0 ? new Gift() : new Price(euros);

    public static IHolds<int> Packed(int content) => content == 0 ? new Letter<int>(content) : new Parcel<int>(content);

    public static void Take(int euros, out IItem item) => item = Of(euros);

    public static void Fill(IItem[] items) => items[0] = Of(items.Length);

    public static async Task<IItem> Later(int euros)
    {
        await Task.Yield();
        return Of(euros);
    }

    public static Basket Filled(int euros) => [Of(euros)];

    public static IEnumerable Anything(int euros) => new object[] { Of(euros) };

    public static T Same<T>(T item) => item;

    public static void Each(int euros, Action<IItem> action) => action(Of(euros));

    public static int Ask(int euros, Question question) => question(Of(euros));

    public static int Show(int euros, Visitor visitor) => visitor.Visit(Of(euros));

    public static void Sell(int euros)
    {
        if (euros > 0) throw new SoldOutException();
    }
}
