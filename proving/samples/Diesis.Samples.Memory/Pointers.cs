// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Runtime.CompilerServices;
using System.Runtime.InteropServices;

namespace Diesis.Samples.Memory;

internal unsafe struct OnePlace { public int* At; }

[InlineArray(4)]
internal struct FourPlaces { private OnePlace _first; }

/// <summary>It has pointers in it and no objects, so .NET leaves the fields in their order.</summary>
internal struct Table { public int Count; public FourPlaces Rows; public int Last; }

/// <summary>Both are written in the same way, apart from what the code at the address gives back. A method with a loop has a definition of its own.</summary>
internal static unsafe class Runners
{
    public static int Run(delegate*<int, int> code, int n) { int sum = code == null ? 1 : 0; for (int i = 0; i < (n & 7); i++) sum += 3; return sum; }
    public static int Run(delegate*<int, long> code, int n) { int sum = code == null ? 1 : 0; for (int i = 0; i < (n & 7); i++) sum += 5; return sum; }
}

/// <summary>Addresses of code in a generic struct.</summary>
internal readonly unsafe struct TwoSteps<T>(delegate*<T, T, T> first, delegate*<T, int> second) where T : unmanaged
{
    public int Known => (first == null ? 0 : 1) + (second == null ? 0 : 2);
}

/// <summary>Some of these types are one for .NET.</summary>
internal static unsafe class CodeTypesInAList
{
    public static void Take(delegate*<int, int> a, delegate*<int, long> b, delegate* unmanaged<int, int> c, delegate* unmanaged[Cdecl]<int, int> d, delegate*<ref int, int> e, delegate*<in int, int> f, delegate*<int, int, int> g,
        delegate*<int, int> h, delegate*<void> i, delegate*<delegate*<int, int>, int> j, delegate*<delegate*<int, long>, int> k, delegate*<int, int>[] l, delegate*<int, long>[] m, delegate*<int, int>* n) { }
}

/// <summary>Pointers and references that go through an array. Where one leads out of it, the model says nothing.</summary>
internal static unsafe class Pointers
{
    public static int Sum(int[] all) { int sum = 0; fixed (int* at = all) for (int i = 0; i < all.Length; i++) sum += at[i]; return sum; }
    public static int SumOfPointers(int[] all) { int sum = 0; fixed (int* first = all) { int* last = first + all.Length; for (int* at = first; at < last; at++) sum += *at; } return sum; }
    public static void Fill(byte[] all, byte with) { fixed (byte* at = all) for (nint i = 0; i < all.Length; i++) *(at + i) = with; }
    public static int Characters(string? text) { int sum = 0; fixed (char* at = text) { if (at == null) return -1; for (char* next = at; *next != 0; next++) sum += *next; } return sum; }
    public static long Distance(int[] all, int i, int j) { fixed (int* at = all) return &at[i] - &at[j]; }
    public static bool IsNull(int[]? all) { fixed (int* at = all) return at == null; }
    public static ulong Eight(byte[] all, int at) { if (at < 0 || at > all.Length - 8) return 0; fixed (byte* first = all) return *(ulong*)(first + at); }
    public static ulong EightByReference(byte[] all, int at) => at < 0 || at > all.Length - 8 ? 0 : Unsafe.ReadUnaligned<ulong>(ref all[at]);
    public static void PutFour(byte[] all, int at, uint four) { if (at >= 0 && at <= all.Length - 4) Unsafe.WriteUnaligned(ref all[at], four); }
    public static int FirstOf(Span<int> all) => MemoryMarshal.GetReference(all);
    public static int Behind(int[] all, int by) => (uint)by < (uint)all.Length ? Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(all), by) : -1;
    public static int Unchecked(int[] all, int by) => Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(all), by);
    public static int Backwards(int[] all) { int sum = 0; ref int first = ref MemoryMarshal.GetArrayDataReference(all); for (ref int at = ref Unsafe.Add(ref first, all.Length); Unsafe.IsAddressGreaterThan(ref at, ref first);) { at = ref Unsafe.Subtract(ref at, 1); sum = sum * 3 + at; } return sum; }
    public static bool IsOneBegin(int[] a, int[] b) => Unsafe.AreSame(ref MemoryMarshal.GetArrayDataReference(a), ref MemoryMarshal.GetArrayDataReference(b));
    public static bool AreEqual(ReadOnlySpan<int> a, ReadOnlySpan<int> b) => a.SequenceEqual(b);
    public static bool HaveSame(Square[] a, Square[] b) => a.AsSpan().SequenceEqual(b);
    public static bool Meet(ReadOnlySpan<int> a, ReadOnlySpan<int> b) => a.Overlaps(b);
    public static bool IsBefore(int[] a, int[] b) => a.Length > 0 && b.Length > 0 && Unsafe.IsAddressLessThan(ref a[0], ref b[^1]);
    public static long Bytes(int[] all, int i) => i < 0 || i >= all.Length ? 0 : (long)Unsafe.ByteOffset(ref all[0], ref all[i]);
    public static int OnTheStack(int n) { int* few = stackalloc int[8]; for (int i = 0; i < 8; i++) few[i] = i * n; return few[3] + few[7]; }
    public static int OnTheStack(ReadOnlySpan<int> all) { Span<int> own = all.Length <= 16 ? stackalloc int[all.Length] : new int[all.Length]; all.CopyTo(own); own.Reverse(); return own.Length > 0 ? own[0] : 0; }
    public static int OfLocal(int n) { int* at = &n; *at += 3; return n; }
    public static void ByPointer(int[] all) { fixed (int* at = all) if (at != null) Raise(at, all.Length); }
    private static void Raise(int* at, int count) { while (count-- > 0) (*at++)++; }
    public static bool IsAligned(long[] all) { fixed (long* at = all) return ((nuint)at & 7) == 0; }
    public static int Same(byte[] all, int n) { fixed (byte* at = all) { byte* p = at + n; return (int)(p - at); } }
    public static void Block(byte[] a, byte[] b, uint count) { if (count <= a.Length && count <= b.Length) fixed (byte* x = a) fixed (byte* y = b) if (count > 0) Unsafe.CopyBlockUnaligned(x, y, count); }
    public static void Block(byte[] a, byte with, int count) { if (count > 0 && count <= a.Length) Unsafe.InitBlockUnaligned(ref a[0], with, (uint)count); }
    public static void Overlap(byte[] a, int from, int to, int count) => Buffer.BlockCopy(a, from, a, to, count);
    public static int Pinned(int[] all) { GCHandle handle = GCHandle.Alloc(all, GCHandleType.Pinned); try { return all.Length == 0 ? 0 : *(int*)handle.AddrOfPinnedObject(); } finally { handle.Free(); } }
    public static int ThroughTable(int value) { Table all = default; all.Rows[0].At = &value; return LastOf(&all, value) + *all.Rows[0].At; }
    [MethodImpl(MethodImplOptions.NoInlining)] private static int LastOf(Table* at, int value) { at->Last = value; at->Count++; return at->Last + at->Count; }
    public static nint ToNext(long[] all) { fixed (long* at = all) return -(nint)at & 63; }
    [SkipLocalsInit] public static int Skips(int n) { int* own = stackalloc int[4]; own[1] = n; return own[1]; }

    /// <summary>The address of a struct that begins with an object is that of the object. As a number it goes to code that is no C#.</summary>
    public static bool HasOneAddress(string? name, int n) { (string?, int) one = (name, n); return (nint)Unsafe.AsPointer(ref one) == (nint)Unsafe.AsPointer(ref one) && one.Item2 == n; }

    /// <summary>An object is taken for a text. Where it is none, the model says nothing.</summary>
    public static int LengthOfAny(ref object? it) => Unsafe.As<object?, string?>(ref it)?.Length ?? -1;

    private static T Taken<T>(object it) => Unsafe.As<object, T>(ref it);
    public static int LengthOfTaken(int[] all, bool isOne) => isOne ? Taken<int[]>(all).Length : Taken<string>("one").Length;
    public static object? PutThrough(ref object? it, string?[] with) { Unsafe.As<object?, string?[]>(ref it) = with; return it; }

    private static int Twice(int n) => 2 * n;
    public static int AddressesIn(int count) { var all = new delegate*<int, int>[count & 7]; for (int i = 1; i < all.Length; i++) all[i] = &Twice; return all.Length > 0 && all[0] == null ? all.Length : -1; }
    private static long Wide(int n) => n * 3L;

    public static int OfEither(int n) => Runners.Run(&Twice, n) + (10 * Runners.Run(&Wide, n));

    private static int Add(int a, int b) => a + b;
    private static int Multiply(int a, int b) => a * b;
    private static int Negative(int n) => -n;
    public static int OfTwoSteps(bool adds) { TwoSteps<int> steps = adds ? new TwoSteps<int>(&Add, &Twice) : new TwoSteps<int>(&Multiply, &Negative); return steps.Known; }
    public static bool IsSomewhere(int n) => (nuint)Unsafe.ByteOffset(ref Unsafe.NullRef<int>(), ref n) > 4096;
    public static ref int Null() => ref Unsafe.NullRef<int>();
    public static bool IsNullPlace(bool isNull) { int own = 1; ref int at = ref isNull ? ref Null() : ref own; return Unsafe.IsNullRef(ref at); }
}
