// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;

namespace Diesis.Samples;

/// <summary>An object that nothing can change.</summary>
internal sealed class Stamp(int day, int value)
{
    public int Day { get; } = day;
    public int Value { get; } = value;
}

/// <summary>Has fields that may be null, as C# says it with <c>?</c>.</summary>
internal sealed class Parcel
{
    private int[]? _weights;
    private List<int>? _stops;
    private Tallied? _seen;

    public Stamp? Stamp { get; set; }
    public long[] Codes = [];
    public int Number;

    public Parcel(int number) => Number = number;

    // Tests in the forms in which people write them.
    public bool IsEmpty => _weights is null;
    public bool HasStops() => _stops != null;
    public int Pieces() => _weights?.Length ?? -1;
    public int Heaviest()
    {
        if (_weights is null || _weights.Length == 0) return 0;
        int most = _weights[0];
        foreach (int weight in _weights) most = Math.Max(most, weight);
        return most;
    }
    public int Postage() => Stamp == null ? 0 : Stamp.Value;
    public int DayOr(int other) { Stamp? there = Stamp; return there is { Day: > 0 } ? there.Day : other; }
    public bool HasBoth => _weights != null && _stops is { Count: > 1 };

    public int AskedLater(int day) { Stamp? there = Stamp; if (day > 3) return 1; return there is null ? 2 : there.Value; }

    // Uses without a test fail when the field is null.
    public int First() => _weights![0];
    public int StopsOf(int i) => _stops![i];
    public int Value() => Stamp!.Value;
    public int Tried() { try { return _weights!.Length; } catch (NullReferenceException) { return -1; } }

    // Changes.
    public void Clear() { _weights = null; _stops = null; Stamp = null; }
    public void Weigh(int count) { if (count is >= 0 and < 9) _weights = new int[count]; }
    public void Set(int i, int weight) { if (_weights is not null) _weights[i] = weight; }
    public void Glue(int value) => Stamp = new Stamp(Number, value);
    public void Stop(int at) { _stops ??= []; _stops.Add(at); }
    public int Next() { _seen ??= new Tallied(); return ++_seen.Times; }
    public int Swap(int count) { int[]? before = _weights; _weights = new int[count & 3]; return before is null ? _weights.Length : before.Length - _weights.Length; }
    public int Sum() { int sum = 0; for (int i = 0; _weights != null && i < _weights.Length; i++) sum += _weights[i]; return sum; }
    public void Forget(int rounds) { for (int i = 0; i < (rounds & 7); i++) { Number++; if (Number > 100) _weights = null; } }

    // Results that are null.
    public static Parcel? Of(int number) => number < 0 ? null : new Parcel(number);
    public static int[]? Parts(int count) { if (count is < 0 or > 5) return null; return new int[count]; }
    public static Stamp? StampOf(int value) => value == 0 ? null : new Stamp(value & 31, value);
    public static int NumberOf(int number) => Of(number)?.Number ?? -1;
    public static int PartsOf(int count) { int[]? parts = Parts(count); return parts == null ? -1 : parts.Length; }
    public static int[]? Doubled(int[]? values)
    {
        int[]? result = values is { Length: > 0 } ? new int[values.Length] : null;
        for (int i = 0; result != null && i < result.Length; i++) result[i] = values![i] * 2;
        return result;
    }
    public int CodesIfAny() { long[] all = Codes; long[]? some = all.Length > 1 ? all : null; Number++; return some?.Length ?? -Number; }
    public static int DayOf(int value) => StampOf(value)!.Day;

    // The other field is never null.
    public bool HasCodes => Codes != null;
    public static bool Is(Parcel? parcel) => parcel is not null;
}

internal sealed class Tallied
{
    public int Times;
}

/// <summary>A struct with a field that may be null.</summary>
internal readonly struct Voucher(Stamp? stamp, int seat)
{
    public Stamp? Stamp { get; } = stamp;
    public int Seat { get; } = seat;

    public static int Of(int value, int seat) => new Voucher(new Stamp(1, value), seat).Price();
    public static int OfEither(int value, int seat) => new Voucher(value > 0 ? null : new Stamp(1, value), seat).Price();
    public static int NewestOf(int value) { Stamp? newest = value > 0 ? null : new Stamp(1, value); return newest is null ? 7 : newest.Value; }
    public int Price() => Stamp is null ? Seat : Seat + Stamp.Value;
    public static int OfNothing() => default(Voucher).Price();
    public static int OfNew(int at) { var all = new Voucher[3]; return all[at].Price(); }
}

/// <summary>Its constructors use the array while the field is still null, on each way or on one of them, and three of them throw away what they find.</summary>
internal sealed class Impatient
{
    private int[]? _items;

    public Impatient(int count) { _ = _items!.Length; Count = count; _items = new int[2]; }
    public Impatient(int count, bool first) { if (first) _items = new int[count & 7]; if (_items!.Length == 3) Count = 0; Count = count; _items = new int[2]; }
    public Impatient(long count) { _ = Length; Count = (int)count; _items = new int[2]; }
    public Impatient(byte count) { _items = new int[1]; for (int i = 0; i < (count & 3); i++) { _ = _items!.Length; _items = null; } Count = count; _items = new int[2]; }

    public int Count { get; }
    public int Length => _items!.Length;
}

/// <summary>C# says that these parameters are never null, or says nothing, and here they are.</summary>
internal static class HandedNull
{
    public static int OfNull() => LengthOf(null!);
    public static int OfNullToo(int value) => ValueOf(value > 0 ? null! : new Stamp(1, value));
    public static int OfNullUnmarked() => OldCrate.LengthOf(null!);
    public static int OfPerhaps(int[]? values) => LengthOf(values!);
    public static int Asked(int value) => LengthOrNone(value > 0 ? null! : [value, 1]);
    public static int OneOfTwo(int value) => Longer(null!, new int[value & 3]);
    public static int TheOther(int value) => Longer(new int[value & 3], null!);
    public static int BothOfThem(int value) => Longer(value > 0 ? null! : [value], value > 9 ? [1, 2] : null!);
    public static int Checked(int value) => Must(value > 3 ? null! : [1, value]);
    public static int HandedOn(int value) => OnceMore(value > 3 ? null! : [1, value]);
    public static int OfAConstructor(int value) => new Ruler(null!, value).Size;
    public static int OfAMethod(int value) => new Ruler([value], 1).Add(value > 0 ? null! : [1, 2, 3]);
    public static int Written(int value) { int[] row = [value]; return Fill(row, null!) + row[0]; }
    public static int AfterItIsAsked(int[]? values) => values is null ? LengthOrNone(values!) - 1 : LengthOf(values);

    public static int ToAFactory(int value) => value > 3 ? throw HandedOver.Problem(null!) : value < -3 ? throw HandedOver.Problem([value]) : value;
    public static int ToAGenericMethod(int value) => HandedOver.Number(value > 3 ? null! : new int[value & 3]) + HandedOver.Number("a");
    public static int NoDictionary(int key) => HandedOver.ValueOf(null!, key);
    public static long NoRules() => HandedOver.HalfOf(null!);
    public static int WithTwoNames(bool first) => first ? HandedOver.ThreeOf(null!, null!, [1]) : HandedOver.ThreeOf([1], [2], null!);

    private static int LengthOf(int[] values) => values.Length;
    private static int LengthOrNone(int[] values) => values is null ? -1 : values.Length;
    private static int ValueOf(Stamp stamp) => stamp.Value;
    private static int Longer(int[] a, int[] b) => a is null ? b is null ? 0 : b.Length : b is null ? -a.Length : Math.Max(a.Length, b.Length);
    private static int Must(int[] values) { ArgumentNullException.ThrowIfNull(values); return values[1]; }
    private static int OnceMore(int[] values) => LengthOrNone(values) + LengthOf(values);
    private static int Fill(int[] into, long[] from) { into[0] = from?.Length ?? 7; return from is null ? 1 : 2; }

    // The class says nothing about null, and somebody asks all the same.
    public static int Unmarked(OldCrate crate) => crate.Things == null ? 0 : crate.Things.Length;
    public static int UnmarkedFirst(OldCrate crate) => crate.Things.Length;
    public static int UnmarkedSwap(OldCrate crate, int value) { int before = crate.Things?.Length ?? -1; crate.Things = value > 0 ? null : new int[value & 3]; return before; }
}

/// <summary>What others hand null to.</summary>
internal static class HandedOver
{
    public static int Number<T>(T one) where T : class => one is null ? -1 : 1;
    public static int ValueOf(Dictionary<int, int> values, int key) => values is null ? -1 : values.TryGetValue(key, out int value) ? value : 0;
    public static long HalfOf(IRules rules) => rules is null ? -1 : rules.Limit / 2;
    public static Exception Problem(int[] values) => values is null ? new InvalidOperationException() : new FormatException();

    // Null for the first two, and null for the third, are different methods, and need different names.
    public static int ThreeOf(int[] x, int[] y, int[] x_null_at_y) => ((x?.Length ?? -1) * 100) + ((y?.Length ?? -2) * 10) + (x_null_at_y?.Length ?? -3);
}

internal sealed class Ruler(int[] row, int other)
{
    public int Size { get; } = (row?.Length ?? -1) + other;
    public int Add(int[] more) => more is null ? Size : Size + more.Length;
}

/// <summary>Has null where C# says that there is none.</summary>
internal sealed class Trusting(int[] row)
{
    private readonly int[] _row = row;
    public int Length => _row.Length;
    public bool HasOne => _row is not null;
}

internal static class RefusedNulls
{
    /// <summary>The object has null in a field of which C# says that it has none.</summary>
    public static int KeptNull() => new Trusting(null!).Length;
    public static bool KeptNullAsked(int value) => new Trusting(value > 0 ? null! : [1]).HasOne;

    /// <summary>The method calls itself, with null on some way.</summary>
    public static int CallsItselfWithNull(int n) => Depth([1, 2], n & 7);
    private static int Depth(int[] row, int n) => n <= 0 ? row is null ? 0 : row.Length : Depth(n % 2 == 0 ? null! : row, n - 1);

    /// <summary>What a function is called on or with is there.</summary>
    public static int OfNoFunction(int x) => Apply(null, x);
    private static int Apply(Func<int, int>? change, int x) => change is null ? x : change(x);

    /// <summary>One array is given twice.</summary>
    public static void Turned(int[] values) => Copy(values, values);
    private static void Copy(int[]? from, int[]? to) { if (from is null || to is null) return; for (int i = 0; i < from.Length && i < to.Length; i++) to[i] = from[from.Length - 1 - i]; }

    /// <summary>The variable of an array that may be null is given by reference.</summary>
    public static int ByReference(int[]? values) { Swap(ref values); return values is null ? 0 : 1; }
    private static void Swap(ref int[]? values) => values = null;

    /// <summary>Two fields would have one array.</summary>
    public static void Shared(Crate a, Crate b) => a.Things = b.Things;

    /// <summary>C# says that the field is never null, and here it is.</summary>
    public static bool AskedInAProperty() => default(Unfilled).HasThings;
    public static bool AskedInAMethod() => default(Unfilled).HasThingsToo();
    public static bool AskedInAnArray(int count) { var all = new Unfilled[count & 7]; return all[0].HasThings; }
    public static bool AskedTooEarly() => new Hasty().Was;
    public static bool AskedTooEarlyToo() => new Hasty(1).Was;
    public static int UsedForNothing() { default(Unfilled).Look(); return 1; }

    public static int UnmarkedAny(Crate<int[]> crate) => crate.Thing is null ? 0 : 1;

    /// <summary>The variable has an object before the loop, and after a round it may have none.</summary>
    public static int LastGiven(int count, Stamp? given) { Stamp? last = new(1, 5); for (int i = 0; i < count; i++) last = given; return last is null ? 0 : last.Value; }
    public static int LastInAField(int count, Parcel from) { Stamp? last = new(1, 5); for (int i = 0; i < count; i++) last = from.Stamp; return last is null ? 0 : last.Value; }
    public static int GoneAfterOne(int count) { Stamp? last = new(1, 5); for (int i = 0; i < count; i++) last = null; return last is null ? 0 : last.Value; }
    public static int LastOfTheInner(int count, Stamp? given)
    {
        Stamp? last = new(1, 5);
        int sum = 0;
        for (int i = 0; i < count; i++)
        {
            for (int k = 0; k < i; k++) last = given;
            sum += last is null ? 1 : last.Value;
        }
        return sum;
    }
}

internal sealed class Crate
{
    public int[]? Things;

    [System.Diagnostics.CodeAnalysis.MaybeNull]
    public int[] Perhaps = [];
}

/// <summary>Its constructors ask for the array before it is there.</summary>
internal sealed class Hasty
{
    public int[] Things;
    public bool Was;
    public Hasty() { Was = HasThings; Things = []; }
    public Hasty(int count) { Was = HasThingsToo(); Things = new int[count]; }
    public bool HasThings => Things is not null;
    public bool HasThingsToo() { for (int i = 0; i < 3; i++) { } return Things is not null; }
}

internal struct Unfilled
{
    public int[] Things;
    public readonly bool HasThings => Things is not null;
    public readonly bool HasThingsToo() { for (int i = 0; i < 3; i++) { } return Things is not null; }
    public readonly void Look() { int length = Things.Length; }
}

internal sealed class Crate<T>
{
    public T Thing = default!;
}

#nullable disable
internal sealed class OldCrate
{
    public int[] Things;
    public static int LengthOf(int[] values) => values.Length;
}
#nullable restore
