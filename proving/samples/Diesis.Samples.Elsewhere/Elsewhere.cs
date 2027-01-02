// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;

namespace Diesis.Samples.Elsewhere;

public enum Grade
{
    Low = -2,
    None = 0,
    Mid = 1,
    High = 2,
}

public enum Tint : byte
{
    Red,
    Green = 1,
    Blue = 200,
}

public enum Slope : sbyte
{
    Down = -1,
    Flat,
    Up,
}

[Flags]
public enum Marks : uint
{
    None,
    First = 1,
    Second = 2,
    Last = 0x80000000,
}

public enum Far : long
{
    Here,
    There = 1L << 40,
    Behind = -1,
}

/// <summary>A number and an object, and methods that change them.</summary>
public struct Pair(int number, object? other) : IEquatable<Pair>
{
    private int _number = number;

    internal object? Other = other;

    public readonly int Number => _number;

    public void Add(int more) => _number += more;

    public readonly bool Equals(Pair other) => other._number == _number;

    public override readonly bool Equals(object? obj) => obj is Pair other && Equals(other);

    public override readonly int GetHashCode() => _number;

    public static bool operator ==(Pair left, Pair right) => left.Equals(right);

    public static bool operator !=(Pair left, Pair right) => !left.Equals(right);

    /// <summary>It changes the value.</summary>
    public override string ToString() => (++_number).ToString(System.Globalization.CultureInfo.InvariantCulture);
}

public interface ITake
{
    int Take(int given);

    int TakeTwice(int given) => Take(Take(given));
}

public class Basket : ITake
{
    internal int Count;

    public static readonly int Most = 12;

    public virtual int Take(int given)
    {
        Count += given;
        return Count;
    }

    public int Empty()
    {
        int all = Count;
        Count = 0;
        return all;
    }
}

public delegate int Turn(int given);

public sealed class Holder<T>(T value)
{
    public T Value { get; set; } = value;
}

public class TroubleElsewhere(string text) : InvalidOperationException(text);

public static class Tools
{
    public static int Twice(int given) => 2 * given;

    public static int Use(Turn turn, int given) => turn(turn(given));

    public static int LastOf(int given)
    {
        IReadOnlyList<int> both = [given, given + 1];
        return both[1];
    }

    public static int SpareAfter(int given) => Borrowed.Spare.After(given);
}

/// <summary>A reference to a place, kept in a struct.</summary>
public ref struct Held
{
    internal ref int At;
}

public interface IShift
{
    void Shift(int[] all, int zero, ref int other);
}

public struct Shifter : IShift
{
    public readonly void Shift(int[] all, int zero, ref int other)
    {
        Hands.Kept = all;
        other++;
    }
}

/// <summary>What code that nobody can read may do with what it was given before.</summary>
public static class Hands
{
    internal static int[]? Kept { get; set; }

    public static void Change()
    {
        if (Kept is { Length: > 0 } all) all[0] = 999;
        Kept = null;
    }

    public static Held Hold(ref int at) => new() { At = ref at };

    public static void Write(Held held, int value) => held.At = value;

    public static void ChangeNext(ref string first) => System.Runtime.CompilerServices.Unsafe.Add(ref first, 1) = "after";

    public static void Raise(ref int at) => at++;

    public static void RaiseNext(ref int at) => System.Runtime.CompilerServices.Unsafe.Add(ref at, 1)++;

    public static void Swap(ref int a, ref int b) => (a, b) = (b, a);
}

public interface IHost
{
    int Meet(object guest);
}

public static class Inn
{
    public static int MeetItself(IHost host) => host.Meet(host);
}
