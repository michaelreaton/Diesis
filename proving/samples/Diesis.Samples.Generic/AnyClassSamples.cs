// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Runtime.CompilerServices;

namespace Diesis.Proving.Tests;

/// <summary>
/// Generic methods, for the models that speak of every class at once. Each does something that is not the same for all classes. So whatever a model says of one class and not of the others makes it wrong for one of the classes in
/// <see cref="AnyClassTests"/>.
/// </summary>
internal static class AnyClassSamples
{
    // ---- types ----------------------------------------------------------------------------

    public interface IThing
    {
        string Name => "thing";

        int Size();
    }

    public interface IMade<T>
    {
        static abstract T Make();

        static virtual int Count() => 1;
    }

    public interface IBox<out T>
    {
        T Get();
    }

    public interface IMarked<T>
    {
        bool Is(T one);
    }

    public sealed class Small : IThing
    {
        public int Size() => 1;
    }

    public class Large : IThing
    {
        public string Name => "large";

        public int Size() => 100;
    }

    /// <summary>It has the interface for a class above it, and that can stand for one of its own.</summary>
    public class Ordered : IComparable<Ordered>
    {
        public int At { get; set; }

        public int CompareTo(Ordered? other) => other is null ? 1 : At.CompareTo(other.At);
    }

    public class BelowOrdered : Ordered;

    /// <summary>It says itself what it is equal to.</summary>
    public sealed class Equal : Ordered, IEquatable<Equal>
    {
        public bool Equals(Equal? other) => other is not null && other.At == At;

        public override bool Equals(object? obj) => Equals(obj as Equal);

        public override int GetHashCode() => At;
    }

    /// <summary>It says so only when it is asked as an object.</summary>
    public class EqualAsObject
    {
        public int At { get; set; }

        public override bool Equals(object? obj) => obj is EqualAsObject other && other.At == At;

        public override int GetHashCode() => At;
    }

    /// <summary>It says another thing when it is asked as an object. So it shows which of the two .NET asks.</summary>
    public class SaysTwoThings : IEquatable<SaysTwoThings>, IComparable<SaysTwoThings>, IComparable
    {
        public bool Equals(SaysTwoThings? other) => true;

        public override bool Equals(object? obj) => false;

        public override int GetHashCode() => 1;

        public int CompareTo(SaysTwoThings? other) => -2;

        public int CompareTo(object? obj) => 2;
    }

    /// <summary>It has the order of its base class by the <c>in</c> of the interface, and no equality of its own.</summary>
    public class BelowSaysTwoThings : SaysTwoThings;

    /// <summary>The same for a generic class.</summary>
    public class Ranked<T> : IComparable<Ranked<T>>, IComparable
    {
        public int CompareTo(Ranked<T>? other) => -3;

        int IComparable.CompareTo(object? obj) => 3;
    }

    public class BelowRanked<T> : Ranked<T>;

    /// <summary>Something that others can change.</summary>
    public sealed class Counter
    {
        public int At { get; set; }
    }

    public interface IKeeper
    {
        void Keep(int[] items);

        void Use();
    }

    public sealed class Forgetful : IKeeper
    {
        public void Keep(int[] items)
        {
        }

        public void Use()
        {
        }
    }

    /// <summary>What it says is another thing each time, it changes itself and what it is given, and it hands itself on.</summary>
    public class Restless : IThing, IKeeper, IEquatable<Restless>, IComparable<Restless>
    {
        public static object? Last { get; set; }

        private int _asked;
        private int[]? _kept;

        public Restless() => Last = this;

        public int Size() => Next();

        public bool Equals(Restless? other) => (Next() & 1) == 0;

        public int CompareTo(Restless? other) => Next();

        public override bool Equals(object? obj)
        {
            if (obj is Counter counter) counter.At++;
            return (Next() & 1) == 0;
        }

        public override int GetHashCode() => Next();

        public override string ToString() => (Next() & 1) == 0 ? "even" : "odd";

        public void Keep(int[] items) => _kept = items;

        public void Use()
        {
            if (_kept is { Length: > 0 }) _kept[0]++;
        }

        private int Next()
        {
            Last = this;
            return ++_asked;
        }
    }

    public class MadeHere : IMade<MadeHere>
    {
        public int At { get; set; }

        public static MadeHere Make() => new() { At = 5 };
    }

    public class CountsItself : IMade<CountsItself>
    {
        public static CountsItself Make() => new();

        static int IMade<CountsItself>.Count() => 2;
    }

    public class TwoBoxes : IBox<string>, IBox<Version>
    {
        string IBox<string>.Get() => "one";

        Version IBox<Version>.Get() => new(1, 2);
    }

    public class TextBox : IBox<string>
    {
        public string Get() => "text";
    }

    public class Marked<T> : IMarked<T>
    {
        public bool Is(T one) => true;
    }

    /// <summary>For a <c>string</c>, it has the interface twice, and another method runs.</summary>
    public class MarkedTwice<T> : Marked<T>, IMarked<string>
    {
        bool IMarked<string>.Is(string one) => false;
    }

    public sealed class Error<T> : Exception;

    /// <summary>It has static fields of its own for each class.</summary>
    public sealed class Box<T>(T value) : IBox<T>
    {
        private T _value = value;

        public static int Made { get; set; }

        public T Get() => _value;

        public void Set(T value) => _value = value;

        public bool Has(T other) => EqualityComparer<T>.Default.Equals(_value, other);
    }

    /// <summary>Each class has these for itself, and no one writes there a second time.</summary>
    public static class Fixed<T>
    {
        public static readonly object Key = new();
        public static readonly T[] Two = new T[2];
        public static readonly Box<T?> Empty = new(default);
        public static readonly Func<object?, bool> IsOne = static x => x is T;
        public static readonly bool IsText = typeof(T) == typeof(string);
        public static readonly string Name = typeof(T) == typeof(string) ? "a text" : "no text";
        public static readonly IEqualityComparer<T> Comparer = EqualityComparer<T>.Default;

        public static object KeyHere() => Key;
    }

    /// <summary>Its static constructor does something that others see, so a model asks that it has ended.</summary>
    public static class Started<T>
    {
        private static readonly int s_at;

        static Started()
        {
            Restless.Last = typeof(T);
            s_at = 3;
        }

        public static int At() => s_at;
    }

    public class Shelf<T>
    {
        private T?[] _items = new T[1];
        private int _count;

        public void Put(T item)
        {
            if (_count < 0 || _count > _items.Length) throw new InvalidOperationException();
            if (_count == _items.Length) Array.Resize(ref _items, _count + 1);
            _items[_count++] = item;
        }

        public T? Take()
        {
            if (_count == 0) throw new InvalidOperationException();
            T? last = _items[--_count];
            _items[_count] = default;
            return last;
        }

        public bool Has(T item)
        {
            for (int i = 0; i < _count; i++)
                if (EqualityComparer<T>.Default.Equals(_items[i], item)) return true;
            return false;
        }
    }

    // ---- what a type is -------------------------------------------------------------------

    public static bool IsText<T>() => typeof(T) == typeof(string);

    public static bool IsNumber<T>() => typeof(T) == typeof(int);

    public static bool IsSmall<T>() => typeof(T) == typeof(Small);

    public static bool AreOne<T, TOther>() => typeof(T) == typeof(TOther);

    public static bool AreBoxesOfOne<T, TOther>() => typeof(Box<T>) == typeof(Box<TOther>);

    public static bool IsBoxOfSmall<T>() => typeof(Box<T>) == typeof(Box<Small>);

    public static bool IsBoxOfText<T>() => typeof(Box<T>) == typeof(Box<string>);

    public static bool IsNumbers<T>() => typeof(T) == typeof(int[]);

    public static bool IsArrayAText<T>() => typeof(T[]) == typeof(string);

    public static bool IsArray<T>() => typeof(T).IsArray;

    public static bool IsStruct<T>() => typeof(T).IsValueType;

    public static bool IsInterface<T>() => typeof(T).IsInterface;

    public static bool HasReferences<T>() => RuntimeHelpers.IsReferenceOrContainsReferences<T>();

    public static int SizeOf<T>() => Unsafe.SizeOf<T>();

    // Code for many types at once takes the result for what it is, after it has asked for the type.
    public static T TextOr<T>(T other, string text) => typeof(T) == typeof(string) ? Unsafe.As<string, T>(ref text) : other;

    public static bool PutText<T>(ref T place, string text)
    {
        if (typeof(T) != typeof(string)) return false;
        Unsafe.As<T, string>(ref place) = text;
        return true;
    }

    public static bool IsOfExactly<T>(object one) => one.GetType() == typeof(T);

    // ---- objects as a type ----------------------------------------------------------------

    public static bool Is<T>(object? one) => one is T;

    public static T As<T>(object one) => (T)one;

    public static T? AsOrNull<T>(object? one)
        where T : class => one as T;

    /// <summary>The way from a number to <c>ValueType</c> goes past more than a hundred interfaces.</summary>
    public static bool IsAlsoValue<T>(Half number, T one)
    {
        object there = number;
        return there is ValueType && there is not T;
    }

    public static bool IsArrayOf<T>(object? one) => one is T[];

    public static bool IsPairOf<T>(object? one) => one is KeyValuePair<T, T>;

    public static bool IsListOfTexts<T>(List<T>? one) => (object?)one is List<string>;

    public static T FromBox<T>(object one) => ((Box<T>)one).Get();

    public static TOther Up<T, TOther>(T one)
        where T : TOther => one;

    public static bool IsCaught<T>(Exception thrown)
        where T : Exception
    {
        try
        {
            throw thrown;
        }
        catch (T)
        {
            return true;
        }
        catch (InvalidOperationException)
        {
            return false;
        }
    }

    public static bool IsErrorOfTextCaught<T>()
    {
        try
        {
            throw new Error<T>();
        }
        catch (Error<string>)
        {
            return true;
        }
        catch (Error<T>)
        {
            return false;
        }
    }

    public static bool IsNoNumberCaught<T>()
        where T : Exception
    {
        try
        {
            throw new ArgumentNullException();
        }
        catch (T)
        {
            return true;
        }
        catch (ArgumentException)
        {
            return false;
        }
    }

    // ---- values ---------------------------------------------------------------------------

    public static T Same<T>(T one) => one;

    public static void Swap<T>(ref T a, ref T b) => (a, b) = (b, a);

    public static T? Nothing<T>() => default;

    public static bool IsNothing<T>(T one) => one is null;

    public static T OrElse<T>(T? one, Func<T> other)
        where T : class => one ?? other();

    public static KeyValuePair<T, TOther> Pair<T, TOther>(T one, TOther other) => new(one, other);

    public static T FirstOf<T, TOther>((T, TOther) both) => both.Item1;

    /// <summary>Two classes in the place of one type parameter.</summary>
    public static int CountOfPairs<T, TOther>(T one, TOther other) => CountOfKind<KeyValuePair<T, TOther>>([new KeyValuePair<T, TOther>(one, other), new KeyValuePair<TOther, T>(other, one)]);

    private static int CountOfKind<T>(object[] all)
    {
        int count = 0;
        foreach (object one in all) if (one is T) count++;
        return count;
    }

    public static bool IsThisPair<T, TOther>(object? one) => Is<KeyValuePair<T, TOther>>(one);

    public static bool IsPairOfOne<T, TOther>(T one, TOther other)
    {
        object pair = new KeyValuePair<T, TOther>(one, other);
        return Is<KeyValuePair<T, T>>(pair);
    }

    /// <summary>The struct has the interface that is asked of it only because its types belong together.</summary>
    public static T Again<T>(T one) => AnyStructSamples.Cache<T, Box<T>, AnyStructSamples.Policy<T>>.KeyAgain(one);

    // ---- arrays ---------------------------------------------------------------------------

    /// <summary>An array of <c>T</c> can be one of a class below it, and then it takes no other object.</summary>
    public static void Put<T>(T[] items, int at, T one) => items[at] = one;

    public static void PutAsObject<T>(object?[] items, T one) => items[0] = one;

    public static void PutInNew<T>(T one)
    {
        var items = new T[1];
        items[0] = one;
    }

    public static T[] NewArray<T>(int length) => new T[length > 100 ? 0 : length];

    public static T First<T>(T[] items) => items[0];

    /// <summary>A place in an array of a class below is none for a <c>T</c>.</summary>
    public static ref T PlaceIn<T>(T[] items, int at) => ref items[at];

    public static ref T FirstInSpan<T>(Span<T> items) => ref items[0];

    public static void Fill<T>(Span<T> items, T one)
    {
        for (int i = 0; i < items.Length; i++) items[i] = one;
    }

    public static int CountOfSame<T>(T[] items, T one)
    {
        int count = 0;
        foreach (T item in items) if (ReferenceEquals(item, one)) count++;
        return count;
    }

    // ---- equality and order ---------------------------------------------------------------

    public static bool AreEqual<T>(T a, T b) => EqualityComparer<T>.Default.Equals(a, b);

    public static int Compare<T>(T a, T b) => Comparer<T>.Default.Compare(a, b);

    public static IEqualityComparer<T> ComparerOf<T>() => EqualityComparer<T>.Default;

    public static IComparer<T> OrderOf<T>() => Comparer<T>.Default;

    public static bool HasComparerOfTexts<T>() => (object)EqualityComparer<T>.Default is EqualityComparer<string>;

    public static bool AreEqualBoxes<T>(Box<T> a, Box<T> b) => EqualityComparer<Box<T>>.Default.Equals(a, b);

    public static int CompareRanked<T>() => Comparer<BelowRanked<T>>.Default.Compare(new(), new());

    public static bool AreEqualObjects<T>(T a, T b) => Equals(a, b);

    public static int CompareWith<T>(T a, T b)
        where T : IComparable<T> => a.CompareTo(b);

    public static bool EqualTo<T>(T a, T b)
        where T : IEquatable<T> => a.Equals(b);

    // ---- static fields --------------------------------------------------------------------

    public static int CountMade<T>() => ++Box<T>.Made;

    /// <summary>With one class for both, the second write is one to the first place.</summary>
    public static int MadeAfterBoth<T, TOther>()
    {
        Box<T>.Made = 1;
        Box<TOther>.Made = 2;
        return Box<T>.Made;
    }

    /// <summary>What is <c>T</c> in <see cref="Started{T}"/> is a list here.</summary>
    public static int AtOfList<T>() => Started<List<T>>.At();

    // ---- calls that the class decides -----------------------------------------------------

    public static int SizeOfThing<T>(T one)
        where T : IThing => one.Size();

    public static string NameOfThing<T>(T one)
        where T : IThing => one.Name;

    public static T Create<T>()
        where T : new() => new();

    public static T Make<T>()
        where T : IMade<T> => T.Make();

    public static int CountOf<T>()
        where T : IMade<T> => T.Count();

    public static T GetFrom<T>(IBox<T> box) => box.Get();

    public static object GetObject(IBox<object> box) => box.Get();

    public static bool IsMarked<T>(IMarked<T> marked, T one) => marked.Is(one);

    /// <summary>No class here has it, so nobody knows what it picks.</summary>
    public interface IPicks
    {
        T Pick<T>(T one);
    }

    public static T PickedBy<T>(IPicks? by, T one) => by is null ? one : by.Pick(one);

    public static bool IsMarkedTwice<T>(MarkedTwice<T> marked, T one) => ((IMarked<T>)marked).Is(one);

    public static bool IsMarkedInNew<T>(T one)
    {
        IMarked<T> marked = one is null ? new Marked<T>() : new MarkedTwice<T>();
        return marked.Is(one);
    }

    /// <summary>What it makes is known, and which of the two methods runs is not.</summary>
    public static bool IsMarkedInNewTwice<T>(T one) => ((IMarked<T>)new MarkedTwice<T>()).Is(one);

    /// <summary>The new object is of one class, and only for that one it has the method.</summary>
    public static int CompareWithVersion<T>(T other) => ((IComparable<T>)(object)new Version(1, 2)).CompareTo(other);

    public static T Apply<T>(Func<T, T> function, T one) => function(one);

    public static Func<T, T> SameAgain<T>() => static one => one;

    // ---- calls that say another thing each time -------------------------------------------

    public static bool AreEqualTwice<T>(T a, T b) => EqualityComparer<T>.Default.Equals(a, b) == EqualityComparer<T>.Default.Equals(a, b);

    public static bool HasOneOrder<T>(T a, T b) => Comparer<T>.Default.Compare(a, b) == Comparer<T>.Default.Compare(a, b);

    public static bool HasOneHash<T>(T one)
        where T : class => one.GetHashCode() == one.GetHashCode();

    public static bool HasOneText<T>(T one)
        where T : class, IThing => one.ToString() == one.ToString();

    public static bool HasOneSize<T>(T one)
        where T : IThing => one.Size() == one.Size();

    /// <summary>Whether the call has put the object where others find it.</summary>
    public static bool IsHandedOn<T>(T one)
        where T : class
    {
        Restless.Last = null;
        _ = one.GetHashCode();
        return ReferenceEquals(Restless.Last, one);
    }

    /// <summary>Whether the constructor has put the object there.</summary>
    public static bool IsNewHandedOn<T>()
        where T : new()
    {
        Restless.Last = null;
        T made = new();
        return ReferenceEquals(Restless.Last, made);
    }

    /// <summary>What a method has made is its own until somebody gets it, and what is asked here is asked of <c>T</c>.</summary>
    public static int CountAfterAsking<T>(T one)
        where T : class
    {
        var counter = new Counter();
        _ = one.Equals(counter);
        return counter.At;
    }

    /// <summary>The second call can still change what the first one was given.</summary>
    public static int FirstAfterUse<T>(T one)
        where T : IKeeper
    {
        int[] items = new int[1], others = new int[1];
        one.Keep(items);
        one.Use();
        return items[0] + others[0];
    }

    // ---- collections of .NET --------------------------------------------------------------

    /// <summary>What the array is decides whether the object may be written: for <c>string</c> it is no text, and for <c>object</c> it may.</summary>
    public static int PutBehind<T>(T one, object other) where T : class
    {
        T[] all = [one];
        ((IList<object>)all)[0] = other;
        return all.Length;
    }

    public static bool IsBehind<T>(T one, object other) where T : class => ((ICollection<object>)new T[] { one }).Contains(other);

    public static int PutInList<T>(IList<T> all, T one)
    {
        all[0] = one;
        return all.Count;
    }

    public static int CountAll<T>(IEnumerable<T> items)
    {
        int count = 0;
        foreach (T _ in items) count++;
        return count;
    }

    public static T At<T>(List<T> items, int at) => items[at];

    public static T Add<T>(T one, T other)
    {
        var items = new List<T>();
        items.Add(one);
        items.Add(other);
        return items[^1];
    }

    public static bool Has<T>(HashSet<T> items, T one) => items.Contains(one);

    public static int PlaceOf<T>(T[] items, T one) => Array.IndexOf(items, one);

    public static IEnumerable<T> Twice<T>(T one)
    {
        yield return one;
        yield return one;
    }

    // ---- static fields that are written once ----------------------------------------------

    public static bool HaveOneKey<T, TOther>() => ReferenceEquals(Fixed<T>.Key, Fixed<TOther>.Key);

    public static bool HasTheKeyOfText<T>() => ReferenceEquals(Fixed<T>.Key, Fixed<string>.Key);

    public static bool HasTheKeyOfBoxes<T>() => ReferenceEquals(Fixed<T>.Key, Fixed<Box<T>>.KeyHere());

    public static int LengthOfTwo<T>() => Fixed<T>.Two.Length;

    public static bool IsTwoOfText<T>() => (object)Fixed<T>.Two is string[];

    public static bool IsTwoOfItself<T>() => Fixed<T>.Two.GetType() == typeof(T[]) && (object)Fixed<T>.Two is T[] and not object[][];

    public static bool IsEmptyOfText<T>() => (object)Fixed<T>.Empty is Box<string>;

    public static bool AsksForOne<T>(object? x) => Fixed<T>.IsOne(x);

    public static bool AsksForText<T>(object? x) => Fixed<string>.IsOne(x) == Fixed<T>.IsOne(x);

    public static bool WasText<T>() => Fixed<T>.IsText;

    public static string NameOnce<T>() => Fixed<T>.Name;

    public static bool EqualOnce<T>(T one, T other) => Fixed<T>.Comparer.Equals(one, other);

    public static bool AreTwoOfOne<T>(Box<T> one, Box<T> other) => Comparer<Box<T>>.Default.Compare(one, one) == 0 && !ReferenceEquals(one, other);

    // ---- a longer type each time ----------------------------------------------------------

    public static int Depth<T>(T one, int depth) => depth is <= 0 or > 5 ? 0 : 1 + Depth(new Box<T>(one), depth - 1);

    public static int DepthOfText(string one, int depth) => Depth(one, depth);

    /// <summary>Two methods that call each other, each time with a longer type.</summary>
    public static bool IsEven<T>(T one, int depth) => depth is <= 0 or > 5 || IsOdd(new Box<T>(one), depth - 1);

    public static bool IsOdd<T>(T one, int depth) => depth is > 0 and <= 5 && IsEven(new Box<T>(one), depth - 1);
}

/// <summary>Methods whose type parameter can only be a struct. Each struct has a model of its own.</summary>
internal static class AnyStructSamples
{
    public interface IShape
    {
        int Corners();
    }

    public struct Triangle : IShape
    {
        public int Base { get; set; }

        public readonly int Corners() => 3;
    }

    public struct Named<T> : IShape
    {
        public T? Name { get; set; }

        public readonly int Corners() => Name is null ? 0 : 1;
    }

    public interface IPolicy<TKey, TItem>
    {
        TItem Make(TKey key);

        TKey KeyOf(TItem item);
    }

    /// <summary>It has the interface only where the item is one for the same key.</summary>
    public struct Policy<TKey> : IPolicy<TKey, AnyClassSamples.Box<TKey>>
    {
        public readonly AnyClassSamples.Box<TKey> Make(TKey key) => new(key);

        public readonly TKey KeyOf(AnyClassSamples.Box<TKey> item) => item.Get();
    }

    public static class Cache<TKey, TItem, TPolicy>
        where TPolicy : struct, IPolicy<TKey, TItem>
    {
        /// <summary>Nobody calls it here. What stands for the first three is told by the other method.</summary>
        public static TOther Other<TOther>(TKey key, TOther other)
        {
            TPolicy policy = default;
            return policy.Make(key) is null ? throw new InvalidOperationException() : other;
        }

        public static TKey KeyAgain(TKey key)
        {
            TPolicy policy = default;
            return policy.KeyOf(policy.Make(key));
        }
    }

    /// <summary>Only used with one struct, and any other one could stand there as well.</summary>
    public static class Ring<T>
        where T : struct
    {
        public static bool IsFull(int count) => count >= Most();

        /// <summary>Nobody calls it here. What stands for the parameter is told by the other methods.</summary>
        public static int Free(int count) => IsFull(count) ? 0 : Most() - count;

        private static int Most() => typeof(T) == typeof(Triangle) ? 3 : 4;
    }

    public static bool IsFullOfTriangles(int count) => Ring<Triangle>.IsFull(count);

    public interface IWork<T>
    {
        T Twice(T one);
    }

    /// <summary>It works on two kinds of numbers.</summary>
    public struct Work : IWork<int>, IWork<long>
    {
        public readonly int Twice(int one) => unchecked(2 * one);

        public readonly long Twice(long one) => unchecked(one + one);
    }

    /// <summary>Nobody uses it here, and the two types have to fit each other.</summary>
    public static T TwiceBy<TWork, T>(T one)
        where TWork : struct, IWork<T>
        where T : struct => default(TWork).Twice(one);

    public interface IJoins<T>
    {
        T Join(T one, T other);
    }

    public struct Sum : IJoins<int>
    {
        public readonly int Join(int one, int other) => unchecked(one + other);
    }

    public struct FirstText : IJoins<string>
    {
        public readonly string Join(string one, string other) => one ?? other;
    }

    public struct FirstBox<TItem> : IJoins<AnyClassSamples.Box<TItem>>
    {
        public readonly AnyClassSamples.Box<TItem> Join(AnyClassSamples.Box<TItem> one, AnyClassSamples.Box<TItem> other) => one is null ? other : new(one.Get());
    }

    /// <summary>It joins no numbers.</summary>
    public struct LastOfClass<TItem> : IJoins<TItem>
        where TItem : class
    {
        public readonly TItem Join(TItem one, TItem other) => other ?? one;
    }

    /// <summary>Only with one of the other structs there is such a thing.</summary>
    public struct Twice<TItem, TJoins> : IJoins<TItem>
        where TJoins : struct, IJoins<TItem>
    {
        public readonly TItem Join(TItem one, TItem other) => default(TJoins).Join(default(TJoins).Join(one, other), other);
    }

    /// <summary>Nobody uses it here. Each struct says for which type it joins.</summary>
    public static T Join<TJoins, T>(T one, T other)
        where TJoins : struct, IJoins<T> => default(TJoins).Join(one, other);

    public static bool JoinAlike<TFirst, TSecond, T>(T one, T other)
        where TFirst : struct, IJoins<T>
        where TSecond : struct, IJoins<T> => default(TFirst).Join(one, other) is null == default(TSecond).Join(one, other) is null;

    public interface INobody
    {
        int Nothing();
    }

    public static T? OrNothing<T>(T? one)
        where T : struct => one;

    public static bool IsZero<T>(T one)
        where T : struct => EqualityComparer<T>.Default.Equals(one, default);

    public static int SizeOf<T>()
        where T : unmanaged => Unsafe.SizeOf<T>();

    public static int CornersOf<T>(T one)
        where T : struct, IShape => one.Corners();

    public static int CornersOfNamed<T>(T name)
        where T : class => CornersOf(new Named<T> { Name = name });

    public static TValue Second<T, TValue>(T one, TValue other)
        where TValue : struct => one is null ? default : other;

    public static bool IsNamed<TEnum>(TEnum one)
        where TEnum : struct, Enum => Enum.IsDefined(one);

    /// <summary>`Enum` is a class, and what stands here is a struct.</summary>
    public static bool AreEqualEnums<TEnum>(TEnum a, TEnum b)
        where TEnum : Enum => a.Equals(b);

    /// <summary>It is used only with a triangle.</summary>
    public static int TwiceTheCorners(Triangle one) => 2 * CornersOf(one);
}

/// <summary>No struct is here that could stand there, so there is nothing to compare.</summary>
internal static class NoStructSamples
{
    public static int OfNobody<T>(T one)
        where T : struct, AnyStructSamples.INobody => one.Nothing();

    public interface IAction
    {
        void Invoke(int at);
    }

    /// <summary>It has a method of the same name as another interface, and one with code.</summary>
    public interface IAsked : AnyStructSamples.INobody
    {
        new int Nothing();

        int Twice() => unchecked(2 * Nothing());

        int At { get; set; }
    }

    public interface IAdds<TSelf>
        where TSelf : struct, IAdds<TSelf>
    {
        static abstract TSelf Zero { get; }

        static abstract TSelf operator +(TSelf one, TSelf other);

        static virtual int SizeOf(TSelf one) => 1;

        int Size();
    }

    public interface IPasses<T>
    {
        bool TryGive(out T? one);

        void Exchange(ref T one, in int by);

        TOther Same<TOther>(TOther one);

        T[] All(T one);
    }

    public interface IMakes<TItem>
        where TItem : struct, IAsked
    {
        TItem Make(int number);
    }

    public static void For<TAction>(int from, int to, in TAction action)
        where TAction : struct, IAction
    {
        for (int i = from; i < to; i++) System.Runtime.CompilerServices.Unsafe.AsRef(in action).Invoke(i);
    }

    public static int WithNumbers<TAction>(int[] numbers, TAction action)
        where TAction : struct, IAction
    {
        int before = numbers.Length;
        For(0, 2, action);
        return before == numbers.Length ? numbers.Length : throw new InvalidOperationException();
    }

    public static int BothNothings<T>(T one)
        where T : struct, IAsked => unchecked((one.Nothing() * 31) + ((AnyStructSamples.INobody)one).Nothing());

    public static int TwiceAndAt<T>(ref T one, int at)
        where T : struct, IAsked
    {
        one.At = at;
        return unchecked(one.Twice() + one.At);
    }

    public static int SumOf<T>(T one, T other)
        where T : struct, IAdds<T>
    {
        T all = T.Zero + one + other;
        return unchecked(all.Size() + T.SizeOf(all));
    }

    public static T? GivenBy<TPasses, T>(TPasses passes)
        where TPasses : struct, IPasses<T> => passes.TryGive(out T? one) ? one : default;

    public static T ExchangedBy<TPasses, T>(TPasses passes, T one, int by)
        where TPasses : struct, IPasses<T>
    {
        passes.Exchange(ref one, in by);
        return passes.Same(one);
    }

    public static int LengthOf<TPasses>(TPasses passes, int one)
        where TPasses : struct, IPasses<int>
    {
        int[] all = passes.All(one);
        return all is null ? -1 : all.Length;
    }

    public static int MadeBy<TMakes, TItem>(TMakes makes, int number)
        where TMakes : struct, IMakes<TItem>
        where TItem : struct, IAsked => makes.Make(number).Nothing();

    public static string? TextOf<T>(T one)
        where T : struct, IAction => one.ToString();

    public static bool IsSame<T>(T one, T other)
        where T : struct, IAction => one.Equals(other) && one.GetHashCode() == other.GetHashCode();

    public static bool HasOnly<T>(T one)
        where T : struct, IAction => one is not IAsked && typeof(T) != typeof(int);

    public static void ThroughAnObject<T>(T one, int at)
        where T : struct, IAction
    {
        object boxed = one;
        ((IAction)boxed).Invoke(at);
    }

    /// <summary>In an array, in a struct and in an object.</summary>
    public static int CountIn<T>(T one, int count)
        where T : struct, IAction
    {
        var all = new T[count & 7];
        for (int i = 0; i < all.Length; i++) all[i] = one;
        (T One, int Count) two = (one, all.Length);
        return new Runner<T>(two.One, two.Count).Count;
    }

    public class Runner<TAction>(TAction action, int count)
        where TAction : struct, IAction
    {
        public int Count => count;

        public int Run(int at)
        {
            action.Invoke(at);
            return count;
        }
    }
}
