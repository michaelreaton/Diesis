// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Numerics;
using System.Runtime.InteropServices;
using System.Runtime.Intrinsics;

namespace Diesis.Samples.Memory;

/// <summary>A struct and a class with a vector between other fields.</summary>
internal struct AroundVector { public byte Before; public Vector<int> Inside; public short Behind; }

internal sealed class KeepsVector { public int Times; public Vector<long> Last; public string? Name; }

/// <summary>Vectors that are as long as the processor has them.</summary>
internal static class LongVectors
{
    public static int Counts() => (Vector<byte>.Count * 1000) + Vector<int>.Count + (Vector<double>.Count * 100);

    public static int Sum(int[] all)
    {
        int i = 0, sum = 0;
        Vector<int> sums = Vector<int>.Zero;
        for (; i <= all.Length - Vector<int>.Count; i += Vector<int>.Count) sums += new Vector<int>(all, i);
        for (int lane = 0; lane < Vector<int>.Count; lane++) sum += sums[lane];
        for (; i < all.Length; i++) sum += all[i];
        return sum;
    }

    public static int SumOfEight(int n) { int[] all = [n, 1, 2, 3, n, 5, 6, 7, 8]; return Sum(all) + Vector.Sum(new Vector<int>(all.AsSpan(1))); }

    public static byte[] Mixed(byte a, byte b)
    {
        byte[] from = new byte[40], to = new byte[40];
        for (int i = 0; i < from.Length; i++) (from[i], to[i]) = ((byte)(a + i), (byte)(b * i));
        Mix(from, to);
        return to;
    }

    public static void Mix(ReadOnlySpan<byte> from, Span<byte> to)
    {
        int i = 0;
        if (Vector.IsHardwareAccelerated)
            for (; i <= to.Length - Vector<byte>.Count; i += Vector<byte>.Count) (new Vector<byte>(from[i..]) ^ new Vector<byte>(to[i..])).CopyTo(to[i..]);
        for (; i < to.Length; i++) to[i] ^= from[i];
    }

    public static int At(int n, int lane) => new Vector<int>(n)[lane];

    private static Vector<T> Largest<T>(Vector<T> a, Vector<T> b) => Vector.MaxNative(a, b);

    public static int LargestOfEach(int a, int b) => Vector.Sum(Largest(new Vector<int>(a), Vector.CreateSequence(b, 1)));

    /// <summary>There is no vector of decimals, and every calculation with one throws.</summary>
    public static bool HasNoDecimals() { try { return Largest<decimal>(default, default).Equals(default); } catch (NotSupportedException) { return true; } }

    public static bool TooShort(int[] all) { try { return new Vector<int>(all) == Vector<int>.Zero; } catch (IndexOutOfRangeException) { return false; } }

    public static int Compared(int a, int b)
    {
        Vector<int> x = Vector.CreateSequence(a, 1), y = new(b);
        Vector<int> most = Vector.Max(x, y), larger = Vector.GreaterThan(x, y), chosen = Vector.ConditionalSelect(larger, x, -y);
        return Vector.Sum(most) + (Vector.EqualsAny(x, y) ? 1 : 0) + (Vector.LessThanAll(x, y) ? 2 : 0) + Vector.Dot(chosen, Vector<int>.One) + (x.Equals(y) ? 4 : 0);
    }

    public static ulong Shifted(ulong a, int by) => Vector.Sum((new Vector<ulong>(a) << by) | (new Vector<ulong>(a) >>> 3) & ~new Vector<ulong>(7));

    public static int Widened(short a, sbyte b)
    {
        Vector.Widen(new Vector<short>(a), out Vector<int> low, out Vector<int> high);
        Vector<sbyte> narrow = Vector.Narrow(new Vector<short>(a), new Vector<short>(b));
        return low[0] + high[7] + narrow[0] + narrow[31];
    }

    public static ulong Seen(int a) => Vector.AsVectorUInt64(new Vector<int>(a))[3];

    public static double Real(double a, double b) => (new Vector<double>(a) + new Vector<double>(b) * new Vector<double>(2))[1];

    public static float Smaller(float a, float b) => Vector.Min(new Vector<float>(a), new Vector<float>(b))[2];

    public static int Inside(AroundVector it, int n) { it.Inside += new Vector<int>(n); return it.Inside[3] + it.Before + it.Behind; }

    public static AroundVector Around(byte a, short b, int n) => new() { Before = a, Inside = new Vector<int>(n), Behind = b };

    public static KeepsVector New(string name, long n) => new() { Name = name, Last = new Vector<long>(n) };

    public static int SizeOf() => System.Runtime.CompilerServices.Unsafe.SizeOf<AroundVector>();

    public static long Kept(KeepsVector it, long n) { it.Last += new Vector<long>(n); it.Times++; return it.Last[2]; }

    public static int InBytes(byte[] all) => MemoryMarshal.Cast<byte, Vector<byte>>(all).Length;

    public static int OfArray(int n) { var all = new Vector<int>[3]; all[1] = new Vector<int>(n); return all[1][5] + all[2][0] + MemoryMarshal.Cast<Vector<int>, int>(all)[9]; }
}

/// <summary>Methods of which .NET leaves a part of the result to the processor.</summary>
internal static class LeftToProcessor
{
    public static double Adds(double a, double b, double more) => double.MultiplyAddEstimate(a, b, more);

    public static Vector128<float> AddsAll(Vector128<float> a, Vector128<float> b, Vector128<float> more) => Vector128.MultiplyAddEstimate(a, b, more);

    /// <summary>Whatever the processor estimates, this is what comes out.</summary>
    public static int Estimates(float a) => float.ReciprocalEstimate(a) is var one && (one > 0 || one <= 0 || float.IsNaN(one)) ? 1 : 0;

    public static int EstimatesRoot(double a) => double.ReciprocalSqrtEstimate(a) is var one && (one < 0 || one >= 0 || double.IsNaN(one)) ? 2 : 0;

    public static double Least(double a, double b) => double.MinNative(a, b);

    public static Vector128<float> Greatest(Vector128<float> a, Vector128<float> b) => Vector128.MaxNative(a, b);

    public static Vector128<short> LeastOfWhole(Vector128<short> a, Vector128<short> b) => Vector128.MinNative(a, b);

    public static Vector128<double> Between(Vector128<double> a, Vector128<double> least, Vector128<double> most) => Vector128.ClampNative(a, least, most);

    public static int ToInt(double a) => double.ConvertToIntegerNative<int>(a);

    public static ulong ToULong(float a) => float.ConvertToIntegerNative<ulong>(a);

    public static Vector128<uint> AllToUInt(Vector128<float> a) => Vector128.ConvertToUInt32Native(a);

    public static Vector128<byte> Chosen(Vector128<byte> from, Vector128<byte> numbers) => Vector128.ShuffleNative(from, numbers);

    public static Vector128<int> ChosenInside(Vector128<int> from, Vector128<int> numbers) => Vector128.ShuffleNative(from, numbers & Vector128.Create(3));

    public static float FirstAlone(float a) => (Vector128.CreateScalarUnsafe(a) + Vector128.CreateScalarUnsafe(a)).ToScalar();

    public static long Nearest(double a) => double.ConvertToInteger<long>(a);

    public static double Further(double a, double b) => double.MaxMagnitude(a, b) - double.MinMagnitudeNumber(a, b);

    public static Vector128<double> OnTheWay(Vector128<double> a, Vector128<double> b, Vector128<double> amount) => Vector128.Lerp(a, b, amount);
}
