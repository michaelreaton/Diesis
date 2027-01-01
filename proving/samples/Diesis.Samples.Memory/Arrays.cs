// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Runtime.CompilerServices;

namespace Diesis.Samples.Memory;

internal enum Size : byte { Small, Large }

internal enum Weight : byte { Light, Heavy }

[Flags]
internal enum Access { None, Reads = 1, Writes = 2, Makes = 4 }

/// <summary>Values that come out of objects, and arrays that have a more exact type than their variable.</summary>
internal static class CastsAndArrays
{
    /// <summary>.NET takes a number out of an enum with the same numbers, and the other way round.</summary>
    public static int Out(int kind, int n)
    {
        object it = kind switch { 0 => n, 1 => (DayOfWeek)n, 2 => (uint)n, 3 => (long)n, 4 => (Size)n, _ => "n" };
        try { return (int)it; } catch (InvalidCastException) { return -1; }
    }

    public static DayOfWeek Day(int kind, int n)
    {
        object it = kind switch { 0 => n, 1 => (DayOfWeek)n, 2 => (StringComparison)n, 3 => (uint)n, _ => (Size)n };
        try { return (DayOfWeek)it; } catch (InvalidCastException) { return DayOfWeek.Sunday; }
    }

    public static Weight Heavy(int kind, byte n)
    {
        object it = kind switch { 0 => n, 1 => (Size)n, 2 => (Weight)n, 3 => (sbyte)n, _ => n > 3 };
        return (Weight)it;
    }

    // What `Enum` has itself is called on an object of the enum, also where the code only names a type parameter.
    private static bool HasAll<T>(T all, T these) where T : struct, Enum => all.HasFlag(these);
    private static int Order<T>(T a, T b) where T : struct, Enum => a.CompareTo(b);
    public static bool HasAll(int all, int these) => HasAll((Access)all, (Access)these);
    public static bool HasAllOfBytes(byte all, byte these) => HasAll((Size)all, (Size)these);
    public static int Order(int a, int b) => Math.Sign(Order((Access)a, (Access)b));

    /// <summary>To ask whether an object is a number is another question: an enum is none.</summary>
    public static bool IsNumber(object it) => it is int || it is byte;

    public static int? Maybe(int kind, int n) { object? it = kind switch { 0 => n, 1 => null, _ => (DayOfWeek)n }; return (int?)it; }

    public static long OutOfLong(object it) => (long)it;

    public static void Put(object?[] all, int at, object? one) => all[at] = one;

    public static void PutBelow(IComparable?[] all, int at, IComparable? one) => all[at] = one;

    public static int PutCaught(object?[] all, int at, object? one) { try { all[at] = one; return 1; } catch (ArrayTypeMismatchException) { return -1; } catch (IndexOutOfRangeException) { return -2; } }

    /// <summary>A reference to an element can be written through, so the array has to be one of exactly this type.</summary>
    public static void PutThrough(object?[] all, int at, object? one) { ref object? there = ref all[at]; there = one; }

    public static int InSpan(object?[]? all) => new Span<object?>(all).Length;

    public static object? InReadOnlySpan(object?[] all, int at) { ReadOnlySpan<object?> span = all; return span[at]; }

    public static void Copy(object?[] from, object?[] to) => Array.Copy(from, to, from.Length);

    public static void CopyPart(object?[] from, int first, object?[] to, int second, int count) => Array.Copy(from, first, to, second, count);

    public static void ToTexts(object?[] from, string?[] to, int count) => Array.Copy(from, to, count);

    public static void OfTexts(string?[] from, object?[] to) => from.CopyTo(to, 0);

    /// <summary>Those before the first wrong one are there all the same.</summary>
    public static int CopyCaught(object?[] from, object?[] to, int count) { try { Array.Copy(from, to, count); return 1; } catch (InvalidCastException) { return -1; } catch (ArrayTypeMismatchException) { return -2; } catch (ArgumentException) { return -3; } }

    public static void Clear(object?[] all, int from, int count) => Array.Clear(all, from, count);

    public static void ClearAll(Array all) => Array.Clear(all);

    public static object?[] Cloned(object?[] all) => (object?[])all.Clone();

    public static int Many(int a, int b) => new byte[a, b].Length;

    public static long Three(int a, int b, int c) { var all = new int[a, b, c]; return all.Length + 100 * all.GetLength(0) + 10000 * all.GetLength(2); }

    public static void PutInTable(object?[,] all, int i, int j, object? one) => all[i, j] = one;

    public static int OfLong(long length) { try { return new byte[length].Length; } catch (OverflowException) { return -1; } }

    /// <summary>The same place of an array, once as an object and once by a reference that the compiler does not check.</summary>
    public static object? Unchecked(object?[] all, int by) => by >= 0 && by < all.Length ? Unsafe.Add(ref System.Runtime.InteropServices.MemoryMarshal.GetArrayDataReference(all), by) : null;
}
