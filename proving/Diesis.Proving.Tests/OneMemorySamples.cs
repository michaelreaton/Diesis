// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Globalization;
using System.Linq.Expressions;
using System.Numerics;
using System.Reflection;
using System.Runtime.CompilerServices;
using System.Runtime.InteropServices;
using System.Runtime.Intrinsics.X86;

namespace Diesis.Proving.Tests;

/// <summary>Methods as ordinary libraries have them, for the models with one memory. Each one runs beside its model.</summary>
internal static unsafe class OneMemorySamples
{
    // ---- types as values ------------------------------------------------------------------

    public class Animal
    {
        public int Legs;

        public virtual int CountLegs() => Legs;
    }

    public sealed class Dog : Animal
    {
        public string? Name;

        public override int CountLegs() => Legs + 1;
    }

    public sealed class Cat : Animal
    {
        public double Weight;
    }

    public enum Color : short
    {
        Red = 1,
        Blue = 7,
    }

    public static bool IsExactlyADog(Animal one) => one.GetType() == typeof(Dog);

    public static bool AreOfOneType(object one, object other) => one.GetType() == other.GetType();

    public static bool AreNotOfOneType(object one, object other) => one.GetType() != other.GetType();

    public static Type TypeOfOne(object one) => one.GetType();

    public static Type TypeOrInt(object? one) => one?.GetType() ?? typeof(int);

    public static bool IsTheTypeOfInt(Type? type) => type == typeof(int);

    public static bool IsNoType(Type? type) => type is null;

    public static bool AreEqualTypes(Type one, Type? other) => one.Equals(other);

    public static int KindOfType(Type type) => (type.IsValueType ? 1 : 0) + (type.IsEnum ? 2 : 0) + (type.IsArray ? 4 : 0) + (type.IsGenericType ? 8 : 0) + (type.IsInterface ? 16 : 0) + (type.IsAbstract ? 32 : 0) + (type.IsSealed ? 64 : 0) + (type.IsPrimitive ? 128 : 0) + (type.IsClass ? 256 : 0);

    public static int KindOfInt() => (typeof(int).IsValueType ? 1 : 0) + (typeof(int).IsEnum ? 2 : 0) + (typeof(int).IsPrimitive ? 4 : 0) + (typeof(Color).IsEnum ? 8 : 0) + (typeof(Dog).IsSealed ? 16 : 0) + (typeof(Animal).IsSealed ? 32 : 0);

    public static bool CanHold(Type one, Type? other) => one.IsAssignableFrom(other);

    public static bool AnimalHolds(Type? other) => typeof(Animal).IsAssignableFrom(other);

    public static bool HoldsTheObject(Type type, object? one) => type.IsInstanceOfType(one);

    public static bool IsBelowAnimal(Type type) => type.IsSubclassOf(typeof(Animal));

    public static Type? BaseOf(Type type) => type.BaseType;

    public static Type? ElementOf(Type type) => type.GetElementType();

    public static string NameOfDog() => typeof(Dog).Name;

    public static string NameOfType(Type type) => type.Name;

    public static string? FullNameOfType(Type type) => type.FullName;

    public static TypeCode CodeOf(Type? type) => Type.GetTypeCode(type);

    public static TypeCode CodeOfColor() => Type.GetTypeCode(typeof(Color));

    public static int WhichNumber(Type type)
    {
        if (type == typeof(int)) return 1;
        if (type == typeof(string)) return 2;
        if (type == typeof(double) || type == typeof(float)) return 3;
        return type.IsArray ? 4 : 0;
    }

    public static bool HasTheSameHash(Type one, Type other) => one != other || one.GetHashCode() == other.GetHashCode();

    public static void ThrowsAboutAType(Type type) => throw new InvalidOperationException("no " + type);

    // ---- real numbers in memory -----------------------------------------------------------

    public sealed class Measure
    {
        public double Value;
        public float Small;
        public double? Maybe;
    }

    public struct Point
    {
        public double X, Y;
        public float Z;
    }

    public static void WriteDouble(double[] into, int at, double value) => into[at] = value;

    public static void WriteFloat(float[] into, int at, float value) => into[at] = value;

    public static void KeepSum(Measure at, double one, double other) => at.Value = one + other;

    public static void KeepSmall(Measure at, double value) => at.Small = (float)value;

    public static void KeepMaybe(Measure at, double value) => at.Maybe = value > 1 ? value : null;

    public static Point PointOf(double x, double y) => new() { X = x, Y = -y, Z = (float)(x * y) };

    public static void Scale(Point[] all, double by)
    {
        for (int i = 0; i < all.Length; i++)
        {
            all[i].X *= by;
            all[i].Y /= by;
        }
    }

    public static object Boxed(double value) => value * 2;

    public static long BitsOf(double value) => BitConverter.DoubleToInt64Bits(value);

    public static int BitsOfSmall(float value) => BitConverter.SingleToInt32Bits(value);

    public static double OfBits(long bits) => BitConverter.Int64BitsToDouble(bits);

    public static float OfSmallBits(uint bits) => BitConverter.UInt32BitsToSingle(bits);

    public static bool IsMinus(double value) => BitConverter.DoubleToInt64Bits(value) < 0;

    public static long BitsOfSum(double one, double other) => BitConverter.DoubleToInt64Bits(one + other);

    public static ulong BitsByCast(double value) => Unsafe.BitCast<double, ulong>(value);

    public static Guid GuidOfNumber(Int128 value) => Unsafe.BitCast<Int128, Guid>(value);

    public static double Largest(double[] all)
    {
        double most = double.NegativeInfinity;
        foreach (double one in all) if (one > most) most = one;
        return most;
    }

    // ---- real numbers to whole ones -------------------------------------------------------

    public static int ToInt(double value) => (int)value;

    public static uint ToUInt(double value) => (uint)value;

    public static long ToLong(double value) => (long)value;

    public static ulong ToULong(double value) => (ulong)value;

    public static int FloatToInt(float value) => (int)value;

    public static ulong FloatToULong(float value) => (ulong)value;

    public static byte ToByte(double value) => value is >= 0 and < 256 ? (byte)value : (byte)0;

    public static short ToShort(double value) => value is > -32769 and < 32768 ? (short)value : (short)0;

    public static int ToIntChecked(double value) => checked((int)value);

    public static uint ToUIntChecked(double value) => checked((uint)value);

    public static long ToLongChecked(double value) => checked((long)value);

    public static ulong ToULongChecked(double value) => checked((ulong)value);

    public static byte ToByteChecked(double value) => checked((byte)value);

    public static sbyte ToSByteChecked(double value) => checked((sbyte)value);

    public static short ToShortChecked(float value) => checked((short)value);

    public static ushort ToUShortChecked(float value) => checked((ushort)value);

    public static long FloatToLongChecked(float value) => checked((long)value);

    // ---- fields where the program puts them -----------------------------------------------

    [StructLayout(LayoutKind.Explicit)]
    public struct Either
    {
        [FieldOffset(0)] public string? Name;
        [FieldOffset(8)] public long Long;
        [FieldOffset(8)] public double Double;
        [FieldOffset(12)] public ushort High;
        [FieldOffset(16)] public object? Tag;
        [FieldOffset(24)] public byte Kind;
    }

    [StructLayout(LayoutKind.Explicit)]
    public struct Bits
    {
        [FieldOffset(0)] public float Real;
        [FieldOffset(0)] public uint Whole;
        [FieldOffset(3)] public byte Last;
    }

    public sealed class Holder
    {
        public Either One;
        public Bits Two;
    }

    public static Either EitherOf(string? name, double value) => new() { Name = name, Double = value, Tag = name, Kind = 3 };

    public static long LongOf(Either one) => one.Long + one.High + one.Kind;

    public static void PutInto(Holder at, long value, string? name)
    {
        at.One.Long = value;
        at.One.High = 7;
        at.One.Tag = name;
        at.Two.Whole = (uint)value;
        at.Two.Last = 0x40;
    }

    public static double DoubleIn(Holder at) => at.One.Double + at.Two.Real;

    /// <summary>Two structs of one shape over each other. Which of them is there, only the program knows.</summary>
    [StructLayout(LayoutKind.Explicit)]
    public struct Parts
    {
        [FieldOffset(0)] public ArraySegment<byte> Bytes;
        [FieldOffset(0)] public ArraySegment<char> Characters;
    }

    public sealed class PartsHolder
    {
        public int Kind;
        public Parts Parts;
    }

    public static Parts PartsOf(char[] all, int count) => new() { Characters = new ArraySegment<char>(all, 0, count) };

    public static int BytesIn(PartsHolder at) => at.Kind == 1 ? at.Parts.Bytes.Count : at.Kind == 2 ? at.Parts.Characters.Count + at.Parts.Characters.Array!.Length : -at.Kind;

    public static void PutCharacters(PartsHolder at, char[] all)
    {
        at.Parts.Characters = all;
        at.Kind = 2;
    }

    public static int FirstOfAny(Parts one) => one.Bytes.Array is { Length: > 0 } all ? all[0] : one.Bytes.Offset;

    public static uint WholeOf(float value) => BitsOfReal(value).Whole;

    public static int LastOf(float value) => BitsOfReal(value).Last;

    [MethodImpl(MethodImplOptions.NoInlining)]
    private static Bits BitsOfReal(float value) => new() { Real = value };

    // ---- blocks of memory -----------------------------------------------------------------

    [StructLayout(LayoutKind.Sequential)]
    public struct Large
    {
        public int First;
        public fixed byte Bytes[1200];
        public int Last;
    }

    public struct Wide
    {
        public long A, B, C, D;
    }

    public static int UsesALargeOne(int value, int at)
    {
        Large one = default;
        one.First = value;
        one.Last = value + 1;
        one.Bytes[at & 1023] = (byte)value;
        return one.First + one.Last + one.Bytes[at & 1023] + one.Bytes[(at + 1) & 1023];
    }

    public struct Huge
    {
        public int First;
        public fixed byte Bytes[5000];
    }

    private static int FillsAHugeOne(Huge* one, int value, int at)
    {
        one->First = value;
        one->Bytes[at & 4095] = (byte)(value + 1);
        return one->First + one->Bytes[at & 4095];
    }

    /// <summary>It is as short as what stands in the place of its call, but has a variable that no model has on its stack.</summary>
    public static int HasAHugeOne(int value, int at)
    {
        Huge one;
        return FillsAHugeOne(&one, value, at);
    }

    public static int UsesAHugeOneThere(int value, int at)
    {
        int sum = 0;
        for (int i = 0; i < 3; i++) sum += HasAHugeOne(value + i, at);
        return sum;
    }

    public static void ClearsALargeOne(Large[] all, int at) => all[at] = default;

    public static void CopiesALargeOne(Large[] all, int from, int to) => all[to] = all[from];

    public static int CopiesByPointer(int value)
    {
        Large one = default, other = default;
        one.First = value;
        one.Bytes[5] = 9;
        Unsafe.CopyBlock(&other, &one, (uint)sizeof(Large));
        return other.First + other.Bytes[5];
    }

    public static int FillsABlock(byte value, int count)
    {
        byte* bytes = stackalloc byte[64];
        Unsafe.InitBlock(bytes, value, (uint)(count & 63));
        return bytes[0] + bytes[31] + bytes[62];
    }

    public static void CopiesBytesOfArrays(int[] from, int begin, byte[] to, int into, int count) => Buffer.BlockCopy(from, begin, to, into, count);

    public static void CopiesWithinOne(short[] all, int begin, int into, int count) => Buffer.BlockCopy(all, begin, all, into, count);

    public static long LengthOf(int[] all) => all.LongLength;

    // ---- arrays with several dimensions ---------------------------------------------------

    public static int[,] GridOf(int rows, int columns)
    {
        var all = new int[rows % 5, columns % 5];
        for (int i = 0; i < all.GetLength(0); i++)
            for (int j = 0; j < all.GetLength(1); j++) all[i, j] = (i * 10) + j;
        return all;
    }

    public static int AtInGrid(int[,] all, int row, int column) => all[row, column];

    public static string? PutInGrid(string?[,] all, int row, int column, string? value)
    {
        string? old = all[row, column];
        all[row, column] = value;
        return old;
    }

    public static void PutObjectInGrid(object?[,] all, object? one) => all[1, 0] = one;

    public static void AddInGrid(double[,] all, int row) => all[row, 1] += 1.5;

    public static int SumOfGrid(int[,] all)
    {
        int sum = 0;
        foreach (int one in all) sum = unchecked((sum * 3) + one);
        return sum;
    }

    public static int SizesOf(long[,,] all) => (all.GetLength(0) * 100) + (all.GetUpperBound(1) * 10) + all.GetLowerBound(2) + all.Rank + all.Length;

    public static int LengthInGrid(int[,] all, int dimension) => all.GetLength(dimension);

    public static int[,] FixedGrid() => new[,] { { 1, 2, 3 }, { 4, 5, 6 } };

    public static int[,] CopyOfGrid(int[,] all) => (int[,])all.Clone();

    public static bool[,,] NegativeGrid(int count) => new bool[2, count & 3, -(count % 1000)];

    // ---- methods that are written in the same way -----------------------------------------

    public readonly struct Amount
    {
        public static explicit operator int(Amount _) => 1;

        public static explicit operator long(Amount _) => 2;
    }

    /// <summary>With <c>int</c> for <c>T</c>, the first two are both written <c>Put&lt;int&gt;(int)</c>.</summary>
    public static class Alike
    {
        public static int Put<T>(T one) => one is null ? 0 : 1;

        public static int Put<T>(int one) => one + 2;

        public static int Put(int one) => one + 3;
    }

    // ---- what a model can only say in part ------------------------------------------------

    public sealed class Code
    {
        public nint At = (nint)(delegate*<int, int>)&Twice;

        private static int Twice(int value) => value * 2;
    }

    /// <summary>What the code at an address does, nobody knows. The rest can be said.</summary>
    public static int CallsByAddress(Code code, int value)
    {
        if (value < 0) return -1;
        return ((delegate*<int, int>)code.At)(value) + 1;
    }

    /// <summary>Which number the address is, nobody knows. The rest can be said.</summary>
    public static nint AddressOfCode(int value)
    {
        if (value < 0) return -1;
        return (nint)(delegate*<Code, int, int>)&CallsByAddress ^ value;
    }

    public static Func<string?> NamerOf(object one) => one.ToString;

    public static Func<int> LegsOf(Animal one) => one.CountLegs;

    public static int CatchesWithALoop(int value, int[] log)
    {
        int result = 0;
        try
        {
            try
            {
                result = 100 / value;
            }
            finally
            {
                log[0]++;
            }
        }
        catch (DivideByZeroException) when (HasMany(log))
        {
            result = -1;
        }
        return result;
    }

    /// <summary>The constructor goes through the list, and throws another exception where there is none.</summary>
    public static Exception Gathers(Exception[] all, bool isOne) => isOne ? new InvalidOperationException("one", all.Length == 0 ? null : all[0]) : new AggregateException(all);

    public static Exception Wraps(string message, Exception? inside) => new AggregateException(message, inside!);

    public static Exception Limits(string name, object? value, int kind) => kind switch
    {
        0 => new ArgumentOutOfRangeException(name, value, "too far"),
        1 => new ArgumentNullException(name),
        2 => new ObjectDisposedException(name, "gone"),
        3 => new OperationCanceledException(name),
        4 => new KeyNotFoundException(),
        _ => new NotSupportedException(name, new FormatException(name)),
    };

    /// <summary>The condition writes to a variable, and the block of the <c>catch</c> reads it.</summary>
    public static string? CatchesWhatIsInside(string? message, int value)
    {
        try
        {
            if (value > 1) throw new InvalidOperationException(message, value > 5 ? null : new NotSupportedException(message));
            return "nothing";
        }
        catch (InvalidOperationException outside) when (outside.InnerException is { HResult: var number } inside && number != 0)
        {
            return ReferenceEquals(inside, outside) ? "the same" : "another";
        }
        catch (InvalidOperationException)
        {
            return "none";
        }
    }

    /// <summary>Each condition asks something of the exception without a variable for it: what is inside, what it says, and what its class is called.</summary>
    public static int AsksTheException(string? message, int value)
    {
        try
        {
            if (value > 1) throw new InvalidOperationException(message, value > 5 ? null : new NotSupportedException(message));
            if (value < 0) throw new FormatException(message);
            return 0;
        }
        catch (InvalidOperationException outside) when (outside.InnerException is not null)
        {
            return 1;
        }
        catch (InvalidOperationException outside) when (outside.GetType() == typeof(InvalidOperationException))
        {
            return 2;
        }
        catch (Exception any) when (any.GetType().Name == "FormatException")
        {
            return 3;
        }
    }

    /// <summary>The flag of a task is a field that other threads write to.</summary>
    public static int AsksATask(System.Threading.Tasks.Task? task, int value)
    {
        try
        {
            return 100 / value;
        }
        catch (DivideByZeroException) when (task is { IsCanceled: true })
        {
            return -1;
        }
    }

    private static bool HasMany(int[] all)
    {
        int sum = 0;
        foreach (int one in all) sum += one;
        return sum > 3;
    }

    // ---- arrays of which the code does not say the type ------------------------------------

    public static int LengthOfAny(Array all) => all.Length;

    public static int[]? CopyOfAny(int[] all) => (int[]?)((Array)all).Clone();

    /// <summary>.NET copies them, or says that it cannot. The model says it with a call of which nobody knows what it does.</summary>
    public static int CopiesIntoAny(int[] from, Array to)
    {
        if (from.Length == 0) return -1;
        Array.Copy(from, to, from.Length);
        return from[0];
    }

    public static long CopiesAsLong(int[] from, long[] to)
    {
        from.CopyTo(to, 0);
        return to[0];
    }

    public static void ClearsAny(Array all) => Array.Clear(all);

    /// <summary>The compiler names the property and the variable by their handles. Nobody knows what .NET makes of them.</summary>
    public static Expression<Func<Measure, bool>>? IsAbove(double limit, bool isAny) => isAny ? null : one => one.Value > limit;

    // ---- answers that nobody knows --------------------------------------------------------

    public static string Greets(int guest) => $"Hello {guest}";

    public static string GreetsToo(int guest) => $"Hello {guest}";

    public static string SaysGoodbye(int guest) => $"Goodbye {guest}";

    public static string GreetsTheNext(int guest) => $"Hello {guest + 1}";

    public static string Joins(string first, string second) => first + second;

    public static string JoinsTheOtherWay(string first, string second) => second + first;

    public static bool IsYes(string word) => word.Equals("yes", StringComparison.OrdinalIgnoreCase);

    public static bool IsNot(string word) => word.Equals("not", StringComparison.OrdinalIgnoreCase);

    public static byte SmallOf(double value) => (byte)value;

    public static byte SmallOfHalf(double value) => (byte)(value / 2);

    public static nint AddressOfOne() => (nint)(delegate*<ulong, float>)&FloatOf;

    public static nint AddressOfAnother() => (nint)(delegate*<uint, float>)&FloatOfShort;

    /// <summary>The condition sees what was in the array before the <c>finally</c> block.</summary>
    public static bool SeesTheLevel(int[] levels, int level, int value)
    {
        if (levels.Length == 0) return false;
        levels[0] = level;
        try
        {
            try
            {
                return 100 / value > 0;
            }
            finally
            {
                levels[0] = 0;
            }
        }
        catch (DivideByZeroException) when (levels[0] > 3)
        {
            return true;
        }
        catch (DivideByZeroException)
        {
            return false;
        }
    }

    /// <summary>The same for the <c>finally</c> block of a method that is called.</summary>
    public static bool SeesTheLevelInACall(int[] levels, int level, int value)
    {
        if (levels.Length == 0) return false;
        levels[0] = level;
        try
        {
            return DividesAndClears(levels, value);
        }
        catch (DivideByZeroException) when (levels[0] > 3)
        {
            return true;
        }
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private static bool DividesAndClears(int[] levels, int value)
    {
        try
        {
            return 100 / value > 0;
        }
        finally
        {
            levels[0] = 0;
        }
    }

    public static int WhatIsInWhatItThrows(string? message, int value)
    {
        try
        {
            if (value > 2) throw new InvalidOperationException(message, new FormatException(message));
            return 100 / value > 9 ? 1 : 2;
        }
        catch (ArithmeticException it)
        {
            return it.InnerException is null ? 3 : 4;
        }
        catch (InvalidOperationException it)
        {
            return it.InnerException!.HResult + it.HResult;
        }
    }

    public static int WhatIsInWhatACallThrows(int value)
    {
        try
        {
            return NotAbove(value, 3);
        }
        catch (ArgumentException it) when (it.InnerException is null)
        {
            return -1;
        }
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private static int NotAbove(int value, int most) => value > most ? throw new ArgumentOutOfRangeException(nameof(value)) : value;

    /// <summary>Which number .NET gives to an exception that it makes itself is not in the code of this method.</summary>
    public static int NumberOfWhatACallThrows(int value)
    {
        try
        {
            return NotAbove(value, 3);
        }
        catch (ArgumentException it)
        {
            return it.HResult;
        }
    }

    public static Exception? MarksWhatItCatches(int value, string text)
    {
        try
        {
            return 100 / value > 9 ? null : new FormatException(text);
        }
        catch (DivideByZeroException it)
        {
            it.HResult = 7;
            return it.HResult == 7 ? it : null;
        }
    }

    /// <summary>The <c>finally</c> block sees what the condition has written.</summary>
    public static int WritesInACondition(int[] levels, int value)
    {
        int seen = 1;
        if (levels.Length < 2) return seen;
        try
        {
            try
            {
                return 100 / value;
            }
            finally
            {
                levels[1] = seen;
            }
        }
        catch (DivideByZeroException) when ((seen = levels[0]) != 7)
        {
            return seen;
        }
    }

    public static string NameOfClass(object one) => one.GetType().Name;

    public static string? LongNameOfClass(object one) => one.GetType().FullName;

    public static Expression<Func<Measure, double>> ReadsValue() => static one => one.Value;

    public static Expression<Func<Measure, float>> ReadsSmall() => static one => one.Small;

    /// <summary>How long such a vector is depends on the processor.</summary>
    public static int AddsLongVectors(int[] all)
    {
        if (all.Length < 100) return all.Length;
        var sum = new Vector<int>(all);
        Vector<int> next = new(all, Vector<int>.Count);
        sum += next;
        return sum.ToString("G", CultureInfo.InvariantCulture).Length + next[0];
    }

    /// <summary>The only thing that is done with the vector is that a method gets its place.</summary>
    public static int GivesPlaceOfLongVector(int value)
    {
        if (value < 0) return value;
        FillLongVector(value, out Vector<int> all);
        return all[0];
    }

    private static void FillLongVector(int value, out Vector<int> all) => all = new Vector<int>(value);

    /// <summary>Each part can be the next one after each other part. To write a loop for each of them would take too much.</summary>
    public static int GoesAnywhere(int value, int rounds)
    {
        if (rounds is < 0 or > 1000) return -1;
        switch ((uint)value % 10) { case 0: goto A; case 1: goto B; case 2: goto C; case 3: goto D; case 4: goto E; case 5: goto F; case 6: goto G; case 7: goto H; case 8: goto I; case 9: goto J; default: return -2; }
    A:
        if (--rounds < 0) return 0;
        value = (value * 3) + 1;
        switch ((uint)value % 10) { case 0: goto A; case 1: goto B; case 2: goto C; case 3: goto D; case 4: goto E; case 5: goto F; case 6: goto G; case 7: goto H; case 8: goto I; case 9: goto J; default: return -2; }
    B:
        if (--rounds < 0) return 1;
        value = (value * 5) + 2;
        switch ((uint)value % 10) { case 0: goto A; case 1: goto B; case 2: goto C; case 3: goto D; case 4: goto E; case 5: goto F; case 6: goto G; case 7: goto H; case 8: goto I; case 9: goto J; default: return -2; }
    C:
        if (--rounds < 0) return 2;
        value = (value * 7) + 3;
        switch ((uint)value % 10) { case 0: goto A; case 1: goto B; case 2: goto C; case 3: goto D; case 4: goto E; case 5: goto F; case 6: goto G; case 7: goto H; case 8: goto I; case 9: goto J; default: return -2; }
    D:
        if (--rounds < 0) return 3;
        value = (value * 9) + 4;
        switch ((uint)value % 10) { case 0: goto A; case 1: goto B; case 2: goto C; case 3: goto D; case 4: goto E; case 5: goto F; case 6: goto G; case 7: goto H; case 8: goto I; case 9: goto J; default: return -2; }
    E:
        if (--rounds < 0) return 4;
        value = (value * 11) + 5;
        switch ((uint)value % 10) { case 0: goto A; case 1: goto B; case 2: goto C; case 3: goto D; case 4: goto E; case 5: goto F; case 6: goto G; case 7: goto H; case 8: goto I; case 9: goto J; default: return -2; }
    F:
        if (--rounds < 0) return 5;
        value = (value * 13) + 6;
        switch ((uint)value % 10) { case 0: goto A; case 1: goto B; case 2: goto C; case 3: goto D; case 4: goto E; case 5: goto F; case 6: goto G; case 7: goto H; case 8: goto I; case 9: goto J; default: return -2; }
    G:
        if (--rounds < 0) return 6;
        value = (value * 15) + 7;
        switch ((uint)value % 10) { case 0: goto A; case 1: goto B; case 2: goto C; case 3: goto D; case 4: goto E; case 5: goto F; case 6: goto G; case 7: goto H; case 8: goto I; case 9: goto J; default: return -2; }
    H:
        if (--rounds < 0) return 7;
        value = (value * 17) + 8;
        switch ((uint)value % 10) { case 0: goto A; case 1: goto B; case 2: goto C; case 3: goto D; case 4: goto E; case 5: goto F; case 6: goto G; case 7: goto H; case 8: goto I; case 9: goto J; default: return -2; }
    I:
        if (--rounds < 0) return 8;
        value = (value * 19) + 9;
        switch ((uint)value % 10) { case 0: goto A; case 1: goto B; case 2: goto C; case 3: goto D; case 4: goto E; case 5: goto F; case 6: goto G; case 7: goto H; case 8: goto I; case 9: goto J; default: return -2; }
    J:
        if (--rounds < 0) return 9;
        value = (value * 21) + 10;
        switch ((uint)value % 10) { case 0: goto A; case 1: goto B; case 2: goto C; case 3: goto D; case 4: goto E; case 5: goto F; case 6: goto G; case 7: goto H; case 8: goto I; case 9: goto J; default: return -2; }
    }

    // ---- functions of Math -----------------------------------------------------------------

    public static double Distance(double x, double y) => Math.Round(Math.Sqrt(Math.Pow(x, 2) + Math.Pow(y, 2)));

    public static float Turned(float x, float y) => MathF.Max(MathF.Sin(x), Math.Min(MathF.Exp(y), Math.Abs(x)));

    public static double Angle(double x, double y) => Math.Atan2(x, y) + Math.Log(Math.Max(x, y)) - Math.Log10(Math.Min(x, y));

    public static double Rounds(double value, int digits, MidpointRounding mode) => mode == MidpointRounding.ToZero ? Math.Round(value) : digits > 0 ? Math.Round(value, digits) : value;

    // ---- numbers without a sign as real ones ---------------------------------------------

    public static float FloatOf(ulong value) => value;

    public static float FloatOfShort(uint value) => value;

    public static double DoubleOf(ulong value) => (double)value + 0.5;

    // ---- exceptions -----------------------------------------------------------------------

    /// <summary>Both ways begin with one memory, and so the objects have one number.</summary>
    public static int MadeOnTwoWays(bool isFirst)
    {
        Animal made = isFirst ? new Dog { Legs = 4 } : new Cat { Legs = 5 };
        return made is Dog ? made.Legs : -made.Legs;
    }

    private static void Check(bool isClosed)
    {
        if (isClosed) ThrowClosed();
    }

    private static void ThrowClosed() => throw new ObjectDisposedException("closed");

    public static int CatchesWhatAnotherMethodThrows(object? one, bool isClosed)
    {
        try
        {
            Check(isClosed);
            return one!.GetHashCode() == 0 ? 1 : 2;
        }
        catch (OperationCanceledException)
        {
            return 3;
        }
        catch (Exception problem)
        {
            return problem is ObjectDisposedException ? 4 : 5;
        }
    }

    // ---- pointers and numbers -------------------------------------------------------------

    public struct WithPointer
    {
        public short First;
        public byte* At;
        public byte Last;
    }

    public static int SizeOfWithPointer() => sizeof(WithPointer) + sizeof(WithPointer*);

    /// <summary>With an empty span both pointers are null.</summary>
    public static int SumOfSpan(ReadOnlySpan<char> text, int behind)
    {
        int sum = 0;
        fixed (char* first = text)
        {
            char* end = first + text.Length;
            for (char* at = first; at < end; at++) sum += *at;
            return end + behind == end ? sum : -sum;
        }
    }

    public static int ThroughOneOrTheOther(byte[] all, bool isFirst)
    {
        fixed (byte* first = all)
        {
            byte* at = isFirst ? first : null;
            return at == null ? -1 : *at;
        }
    }

    public static nint NativeOf(int value) => new(value);

    public static nint NativeOfLong(long value) => new(value);

    public static int NumberOf(nint value) => value.ToInt32();

    public static bool IsNoAddress(nint value) => value == IntPtr.Zero;

    public static nuint UnsignedOf(ulong value) => new(value);

    public static bool PointsToNothing(nint address) => (byte*)address == null;

    public static nint ThereAndBack(nint address) => (nint)((byte*)address + 3);

    public static long BetweenAddresses(nint one, nint other) => (byte*)one - (byte*)other;

    private static bool AreOne(byte* one, byte* other) => one == other;

    private static bool IsBelow(byte* one, byte* other) => one + 1 < other;

    public static bool IsOneAddress(nint one, nint other) => AreOne((byte*)one, (byte*)other);

    public static bool IsAddressBelow(nint one, nint other) => IsBelow((byte*)one, (byte*)other);

    public static int ThroughTwoPointers(int value)
    {
        int here = value;
        int** behind = stackalloc int*[1];
        behind[0] = &here;
        **behind += 2;
        return here;
    }

    public static int SumByPointer(int[] all)
    {
        int sum = 0;
        fixed (int* first = all)
        {
            for (int* at = first, end = first + all.Length; at < end; at++) sum += *at;
        }
        return sum;
    }

    // ---- values with a question mark ------------------------------------------------------

    public static object? AsObject(int? value) => value;

    public static bool IsNothing(double? value) => (object?)value is null;

    public static int? AsMaybe(object? one) => one as int?;

    public static int OrNothing(object? one) => one as int? ?? -1;

    public static bool IsColor(object? one) => one is Color?;

    public static Color? CastToColor(object? one) => one is null or Color ? (Color?)one : null;

    // ---- arrays from a pool ---------------------------------------------------------------

    public static string? KeepsInAPool(string? first, string? second)
    {
        string?[] all = System.Buffers.ArrayPool<string?>.Shared.Rent(3);
        (all[0], all[1]) = (first, second);
        string? found = all[0] is null ? all[1] : all[0];
        System.Buffers.ArrayPool<string?>.Shared.Return(all, clearArray: true);
        return found;
    }

    public static int LengthInAPool(int count)
    {
        ArraySegment<byte>[] all = System.Buffers.ArrayPool<ArraySegment<byte>>.Shared.Rent(count & 63);
        all[0] = new ArraySegment<byte>(new byte[4], 1, 2);
        int length = all.Length + all[0].Offset;
        System.Buffers.ArrayPool<ArraySegment<byte>>.Shared.Return(all, clearArray: true);
        return length;
    }

    public static int WhereIs(object?[] all, object? one) => Array.IndexOf(all, one);

    public static int PlaceOf(string a, char b) => a.IndexOf(b);

    public static int LastPlaceOf(string a, char b) => a.LastIndexOf(b);

    public static int PlaceOfEither(byte[] a, byte b, byte c) => a.AsSpan().IndexOfAny(b, c);

    /// <summary>For more than five characters .NET has three ways, and the lengths decide between them.</summary>
    public static int PlaceOfMany(string a, char b) => a.IndexOfAny([b, 'e', 'i', 'o', 'u', '\u00fc', 'y']);

    public static int PlaceOfManyBehind(string a, char b) => (new string('-', 40) + a).IndexOfAny([b, 'e', 'i', 'o', 'u', '\u00fc', 'y']);

    public static int LastPlaceOfMany(string a, char b) => (a + new string('-', 40)).LastIndexOfAny([b, 'e', 'i', 'o', 'u', '\u00fc', 'y']);

    public static int PlaceOfNoneOfMany(string a, char b) => (new string('e', 30) + a).AsSpan().IndexOfAnyExcept([b, 'e', 'i', 'o', 'u', 'a', 'y']);

    /// <summary>How long an array is that was made here, no call can change.</summary>
    public static int LastOfThree(int a)
    {
        var all = new int[3];
        SetLast(all, a);
        return all[2];
    }

    public static int ThirdOfTwoOrThree(bool isShort, int a)
    {
        int[] all = isShort ? new int[2] : new int[3];
        SetLast(all, a);
        return all[2];
    }

    public static int ThirdOfTwoOrThreeAfterAnother(bool isShort, int a)
    {
        int[] all, other = [];
        if (isShort) all = new int[2];
        else
        {
            other = new int[a & 1];
            all = new int[3];
        }
        SetLast(all, a);
        return all[2] + other.Length;
    }

    public static object? FirstOfARow(string? a, int b)
    {
        object?[] row = new object?[2];
        SetLast([b, b], b);
        row[0] = a;
        return row[0] ?? row[1];
    }

    private static void SetLast(int[] all, int a) => all[^1] = a;

    // ---- texts ----------------------------------------------------------------------------

    public static bool StartsWithA(string text) => text.StartsWith('a');

    public static bool EndsWithB(string text) => text.EndsWith('b');

    public static bool StartsWithText(string text, string with) => text.StartsWith(with, StringComparison.Ordinal);

    public static bool EndsWithText(string text, string with) => text.EndsWith(with, StringComparison.Ordinal);

    public static bool StartsWithAnyCase(string text, string with) => text.StartsWith(with, StringComparison.OrdinalIgnoreCase);

    public static bool IsEqualByNumbers(string? one, string? other) => string.Equals(one, other, StringComparison.Ordinal);

    public static bool IsEqualInAnyCase(string? one, string? other) => string.Equals(one, other, StringComparison.OrdinalIgnoreCase);

    public static bool IsEqualInKind(string? one, string? other, StringComparison kind) => string.Equals(one, other, kind);

    public static bool IsEqualOrdinal(string one, string? other) => one.Equals(other, StringComparison.Ordinal);

    public static bool SpanStartsWith(ReadOnlySpan<char> text) => text.StartsWith("ab");

    public static bool MemoryHasFirst(byte[] all, int start)
    {
        ReadOnlyMemory<byte> memory = all.AsMemory(start);
        return memory.Span.Length > 0 && memory.Span[0] == 1;
    }

    /// <summary>Two references to objects lead to one place only when it is the same element of the same array.</summary>
    public static bool AreOnePlace(object?[] all, object?[] others, int i, int k) => Unsafe.AreSame(ref all[i], ref others[k]);

    /// <summary>Which of two elements comes first, and how many bytes lie between them.</summary>
    public static nint OrderOfElements(object?[] all, int i, int k)
    {
        ref object? one = ref all[i], other = ref all[k];
        nint order = Unsafe.IsAddressLessThan(ref one, ref other) ? 1 : Unsafe.IsAddressGreaterThan(ref one, ref other) ? 2 : 3;
        return order + (Unsafe.ByteOffset(ref one, ref other) * 4) + (Unsafe.IsAddressLessThan(ref one, ref Unsafe.Add(ref all[0], all.Length)) ? 1000 : 0);
    }

    // ---- values without a field -------------------------------------------------------------

    public interface IFollows
    {
        int After(int number);
    }

    public readonly struct Nothing : IFollows
    {
        public int After(int number) => number + 1;
    }

    private static Nothing Given(int[] log)
    {
        log[0]++;
        return default;
    }

    public static int CallsOnNothing(int[] log)
    {
        Nothing first = Given(log), second = Given(log);
        return first.After(second.After(log[0]));
    }

    /// <summary>With a loop it is a call in the model, and does not stand in the place of its call.</summary>
    private static Nothing GivenAtTheEnd(int[] log)
    {
        foreach (int one in log) log[0] += one;
        return default;
    }

    public static int CallsOnNothingAtTheEnd(int[] log) => GivenAtTheEnd(log).After(log[0]);

    /// <summary>What .NET gives here has no field, and nobody knows what the call does.</summary>
    public static int AsksForNothing(int value)
    {
        System.Threading.Tasks.Task.Yield().GetAwaiter();
        return value + 1;
    }

    private static void StartsATask(System.Action work) => System.Threading.Tasks.Task.Run(work);

    private static void FreesAHandle(object one)
    {
        using var pin = new PinnedGCHandle<object>(one);
    }

    public static Nothing GivesNothing(int[] log) => log.Length > 1 ? Given(log) : new Nothing();

    // ---- rows of objects on the stack -------------------------------------------------------

    [InlineArray(4)]
    public struct Four<T>
    {
        private T _first;
    }

    public struct Marked
    {
        public int Mark;
        public object? What;
    }

    public static int CountsNothing(object? a, object? b, object? c)
    {
        ReadOnlySpan<object?> all = [a, b, c];
        int count = 0;
        foreach (object? one in all) count = (count * 2) + (one is null ? 1 : 0);
        return count;
    }

    private static string? LongestOf(params ReadOnlySpan<string?> all)
    {
        string? longest = null;
        for (int i = 0; i < all.Length; i++)
            if (all[i] is { } one && one.Length > (longest?.Length ?? -1)) longest = one;
        return longest;
    }

    /// <summary>Nobody uses the element, but .NET asks whether the reference leads anywhere.</summary>
    public static int AsksForARow(object? a, bool isThere)
    {
        var four = new Four<object?>();
        four[1] = a;
        ref Four<object?> at = ref isThere ? ref four : ref Unsafe.NullRef<Four<object?>>();
        ref object? one = ref at[1];
        return isThere && one is null ? 1 : 2;
    }

    /// <summary>The same for the first element. Nothing else in the code would notice.</summary>
    public static int AsksForTheFirst(bool isThere)
    {
        var four = new Four<object?>();
        ref Four<object?> at = ref isThere ? ref four : ref Unsafe.NullRef<Four<object?>>();
        ref object? one = ref at[0];
        return isThere && one is null ? 1 : 2;
    }

    /// <summary>Right behind a row is its end. Nobody says what stands further on.</summary>
    public static bool IsBehindARow(object? a, bool isFar)
    {
        var four = new Four<object?>();
        four[3] = a;
        ref object? end = ref Unsafe.Add(ref four[0], 4);
        return isFar ? Unsafe.AreSame(ref Unsafe.Add(ref four[0], 5), ref end) : Unsafe.AreSame(ref Unsafe.Add(ref four[3], 1), ref end);
    }

    private static object? LastOfARow(object? a)
    {
        var four = new Four<object?>();
        four[3] = a;
        return Unsafe.Add(ref four[0], 3);
    }

    /// <summary>No run has this method: in .NET it takes whatever stands on the stack for an object.</summary>
    private static object? BehindARow(object? a)
    {
        var four = new Four<object?>();
        four[3] = a;
        return Unsafe.Add(ref four[0], 4);
    }

    private static string WritesARow(int a, string b) => string.Format("{0}{1}{2}{3}", a, b, "c", "d");

    /// <summary>No run has this one either, nor those below it that take five of four or as much as another text, nor the one that reads bytes as characters.</summary>
    private static string WritesTwoOfOne(string a)
    {
        object? one = a;
        return string.Format("{0}{1}", MemoryMarshal.CreateReadOnlySpan(ref one, 2));
    }

    private static string WritesFiveOfFour(string a)
    {
        var four = new Four<object?>();
        four[0] = a;
        return string.Format("{0}{1}{2}{3}{4}", MemoryMarshal.CreateReadOnlySpan(ref four[0], 5));
    }

    private static object? ClearsAllOfFour(object? a)
    {
        var four = new Four<object?>();
        four[1] = a;
        MemoryMarshal.CreateSpan(ref four[0], 4).Clear();
        return four[1];
    }

    /// <summary>No element is read here, so only the number of them can say that one is not there.</summary>
    private static object? ClearsFiveOfFour(object? a)
    {
        var four = new Four<object?>();
        four[1] = a;
        MemoryMarshal.CreateSpan(ref four[0], 5).Clear();
        return four[1];
    }

    /// <summary>The span begins where the text does, and is as long as another one.</summary>
    private static int ReadsAsMuchAsAnother(string text, string other)
        => int.TryParse(MemoryMarshal.CreateReadOnlySpan(in text.GetPinnableReference(), other.Length), NumberStyles.Integer, CultureInfo.InvariantCulture, out int number) ? number : -1;

    private static int ReadsAText(string text) => int.TryParse(text, NumberStyles.Integer, CultureInfo.InvariantCulture, out int number) ? number : -1;
    private static bool WritesIntoAnArray(int number) => number.TryFormat(new char[12], out _, default, CultureInfo.InvariantCulture);
    private static string WritesBytes(byte a) => Convert.ToHexString(new[] { a, a });
    private static bool ReadsBytesAsCharacters(byte a)
    {
        byte[] all = [a, a];
        return int.TryParse(MemoryMarshal.CreateReadOnlySpan(ref Unsafe.As<byte, char>(ref all[0]), all.Length), NumberStyles.Integer, CultureInfo.InvariantCulture, out _);
    }

    public static string? GivesARow(string? a, string? b) => LongestOf(a, "ab", b);

    public static string? GivesOne(string? a) => LongestOf(new ReadOnlySpan<string?>(in a));

    /// <summary>Behind the only element nothing stands, and .NET asks.</summary>
    public static object? AsksBehindOne(object? a, int at)
    {
        var one = new ReadOnlySpan<object?>(in a);
        return one[at];
    }

    public static string? WritesInARow(string? a, int to, int from)
    {
        var four = new Four<string?>();
        four[1] = "b";
        four[to] = a;
        Span<string?> all = four;
        all[2..].Reverse();
        string? got = four[from];
        four[from] = null;
        return four[0] ?? got ?? four[3];
    }

    public static int RowOfStructs(object? a, int at)
    {
        var four = new Four<Marked>();
        for (int i = 0; i < 4; i++) four[i].Mark = i * i;
        four[at].What = a;
        four[3] = four[at];
        int sum = 0;
        foreach (Marked one in four) sum = (sum * 10) + one.Mark + (one.What is null ? 0 : 5);
        return sum;
    }

    /// <summary>Two rows, and a variable beside them.</summary>
    public static int TwoRows(object? a, object? b)
    {
        ReadOnlySpan<object?> one = [a, b], other = [b, a, b];
        int equal = 0;
        for (int i = 0; i < one.Length; i++)
            for (int k = 0; k < other.Length; k++)
                if (ReferenceEquals(one[i], other[k])) equal += 1 << (i * 3) + k;
        return equal;
    }

    // ---- where the fields of a struct with references stand ----------------------------------

    /// <summary>The second field stands first in memory: .NET puts objects before structs, whatever the order in the code.</summary>
    public struct ObjectBehind
    {
        public Only Struct;
        public object? Object;
    }

    public struct Only
    {
        public object? It;
    }

    [InlineArray(3)]
    public struct ThreeObjects
    {
        private object? _first;
    }

    [InlineArray(2)]
    public struct TwoObjects
    {
        private object? _first;
    }

    /// <summary>A generic struct in two ways. In one its second field stands first, in the other its first one.</summary>
    [StructLayout(LayoutKind.Explicit)]
    public struct TwoOrders
    {
        [FieldOffset(0)] public KeyValuePair<Only, object?> One;
        [FieldOffset(0)] public KeyValuePair<object?, Only> Other;
    }

    public static object? FirstByType(ObjectBehind all, bool isAsked) => isAsked ? Unsafe.As<ObjectBehind, object?>(ref all) : all.Struct.It;

    public static bool IsFirstByPointer(ObjectBehind all, bool isAsked)
    {
        if (!isAsked) return all.Object is null;
        unsafe
        {
            return Unsafe.AsPointer(ref all) == Unsafe.AsPointer(ref all.Struct);
        }
    }

    public struct LeftAndRight
    {
        public long Left, Right;
    }

    public static bool IsWhereItsFirstIs(LeftAndRight all, bool isAsked) => isAsked ? Unsafe.AreSame(ref all.Left, ref Unsafe.As<LeftAndRight, long>(ref all)) : all.Left == all.Right;

    public static bool HasAddressOfItsFirst(LeftAndRight all, bool isAsked)
    {
        if (!isAsked) return all.Left == all.Right;
        unsafe
        {
            return (ulong)&all == (ulong)&all.Left;
        }
    }

    public static bool IsWhereItsFirstIsInArray(LeftAndRight[] all, int i) => Unsafe.AreSame(ref all[0].Left, ref Unsafe.As<LeftAndRight, long>(ref all[i]));

    public static bool IsWhereItsOtherIs(LeftAndRight all) => Unsafe.AreSame(ref all.Left, ref all.Right) || !Unsafe.AreSame(ref all.Right, ref all.Right);

    /// <summary>.NET puts the object of such a struct first, also where the code has it last.</summary>
    public struct ObjectLast
    {
        public long Number;
        public object? It;
    }

    public sealed class HasObjectLast
    {
        public int Before;
        public ObjectLast Last;
    }

    public static ref ObjectLast PlaceOfStruct(HasObjectLast all) => ref all.Last;

    public static ref long PlaceOfNumber(HasObjectLast all) => ref all.Last.Number;

    public static ref object? PlaceOfObject(HasObjectLast all) => ref all.Last.It;

    public static ref ObjectLast PlaceOfElement(ObjectLast[] all, int i) => ref all[i];

    public static ref long PlaceOfNumberInElement(ObjectLast[] all, int i) => ref all[i].Number;

    // ---- what stands in the message of an exception -------------------------------------------

    /// <summary>A key with a text of its own, which not every key has.</summary>
    public readonly struct Key(int number) : IEquatable<Key>
    {
        public bool Equals(Key other) => number == other.Number;

        public override bool Equals(object? obj) => obj is Key other && Equals(other);

        public override int GetHashCode() => number;

        public override string ToString() => number > 0 ? "a key" : throw new NotSupportedException();

        private int Number => number;
    }

    /// <summary>.NET writes the key that is not there into the message, and so the method of the key runs.</summary>
    public static int MissesAKey(int number) => new Dictionary<Key, int>()[new Key(number)];

    public static int MissesANumber(int number) => new Dictionary<int, int> { [3] = 4 }[number];

    public static int MissesAColor(int number) => new Dictionary<Color, int> { [Color.Blue] = 4 }[(Color)number];

    // ---- delegates as objects ---------------------------------------------------------------

    private sealed class Adder(int by)
    {
        public int Add(int n) => n + by;
    }

    /// <summary>.NET has more in a delegate than a model, and in other places. So nobody knows what its own code finds there.</summary>
    public static bool TargetOfADelegate(int by)
    {
        var one = new Adder(by);
        return ReferenceEquals(((Func<int, int>)one.Add).Target, one);
    }

    public static bool HasADelegateOneMethod(int by) => ((Func<int, int>)new Adder(by).Add).HasSingleTarget;

    public sealed class TwoNumbers
    {
        public int First, Second;
    }

    /// <summary>Nobody says where a field ends and the next one begins. In .NET these two are neighbours.</summary>
    public static bool IsRightBehind(TwoNumbers all) => Unsafe.AreSame(ref Unsafe.Add(ref all.First, 1), ref all.Second);

    public static object? OnlyOne(Only one, object? other)
    {
        Unsafe.As<Only, object?>(ref one) ??= other;
        return Unsafe.As<object?, Only>(ref one.It).It;
    }

    public static object? SomeOfThem(object? one, object? other, int index)
    {
        var all = new ThreeObjects();
        all[0] = one;
        all[1] = other;
        return Unsafe.As<ThreeObjects, TwoObjects>(ref all)[index & 1];
    }

    public static int LengthOfMemory(Memory<char> text) => Unsafe.As<Memory<char>, ReadOnlyMemory<char>>(ref text).Length;

    internal static object? KeyOfOther(object? one, object? other) => new TwoOrders { One = new(new Only { It = one }, other) }.Other.Key;

    public static string WritesThree(int number, bool isBig, char letter) => string.Format(System.Globalization.CultureInfo.InvariantCulture, "{0}-{1}-{2}", number, isBig, letter);

    // ---- instructions of a processor --------------------------------------------------------

    public static uint LowestBits(uint value)
    {
        uint result = 0;
        for (int i = 0; i < 40 && value != 0; i++)
        {
            result = (result * 3) + (uint)(value & (0 - value));
            value = Bmi1.IsSupported ? Bmi1.ResetLowestSetBit(value) : value & (value - 1);
        }
        return result;
    }

    public static ulong LowestOfLong(ulong value) => Bmi1.X64.IsSupported ? Bmi1.X64.ExtractLowestSetBit(value) ^ Bmi1.X64.GetMaskUpToLowestSetBit(value) : value & (0 - value) ^ value ^ (value - 1);

    public static uint AndNotOf(uint one, uint other) => Bmi1.IsSupported ? Bmi1.AndNot(one, other) : ~one & other;
}

/// <summary>Methods that have other parameters than the code that they call by its address.</summary>
internal static unsafe class ByAddressSamples
{
    public struct Three
    {
        public object? First;
        public object? Second;
        public object? Last;
    }

    /// <summary>It is given the place of one number itself, and the code gets that of three objects.</summary>
    public static bool GivesMore(ref int one, delegate*<ref Three, void> code)
    {
        Three all = default;
        code(ref all);
        return all.Last is null && one > 0;
    }

    /// <summary>It is given more than the code.</summary>
    public static int GivesLess(Three all, ref int one, delegate*<ref int, void> code)
    {
        int count = all.First is null ? 0 : 1;
        code(ref count);
        return count + one;
    }
}

/// <summary>What a method asks an object that somebody gives it. Nobody knows the answer.</summary>
internal static class AskingSamples
{
    public interface IHost
    {
        string Say(string word, int guest);
    }

    public static string Greets(IHost host, int guest) => host.Say("Hello", guest);

    public static string GreetsToo(IHost host, int guest) => host.Say("Hello", guest);

    public static string SaysGoodbye(IHost host, int guest) => host.Say("Goodbye", guest);

    public static string GreetsTheNext(IHost host, int guest) => host.Say("Hello", guest + 1);

    public static int Joins(IComparer<string> order, string first, string second) => order.Compare(first, second);

    public static int JoinsTheOtherWay(IComparer<string> order, string first, string second) => order.Compare(second, first);

    public static bool IsYes(IEqualityComparer<string> comparer, string word) => comparer.Equals(word, "yes");

    public static bool IsNot(IEqualityComparer<string> comparer, string word) => comparer.Equals(word, "not");
}
