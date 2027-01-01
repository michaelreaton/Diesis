// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Buffers;
using System.Collections.Generic;
using System.Numerics;
using System.Runtime;
using System.Runtime.CompilerServices;
using System.Runtime.InteropServices;
using System.Runtime.Intrinsics;
using System.Text;
using System.Threading;

namespace Diesis.Samples.Memory;

/// <summary>Methods of .NET whose code the model has in it, or for which it has a meaning of its own, and the order in which they look at what they are given.</summary>
internal static class OfDotnet
{
    /// <summary>For this many signs .NET has a table of them, and hands it on by a pointer to a span.</summary>
    public static int FirstSign(string text, char more) => text.IndexOfAny((more + "\u00e4\u00f6\u00fc\u00df.,;aeiou").ToCharArray());

    public static int FirstOfAny(string text, char[] signs) => text.IndexOfAny(signs);

    public static void Copy(int[] from, int start, int[] to, int place, int count) => Array.Copy(from, start, to, place, count);
    public static void Copy(string[] from, string[] to, int count) => Array.Copy(from, to, count);
    public static void CopyTo(int[] from, int[] to, int place) => from.CopyTo(to, place);
    public static void Clear(string?[] all, int start, int count) => Array.Clear(all, start, count);
    public static void Fill(long[] all, long with) => Array.Fill(all, with);
    public static object Cloned(int[] all) { var copy = (int[])all.Clone(); if (copy.Length > 0) copy[0]++; return copy; }
    public static int IndexOf(int[] all, int one) => Array.IndexOf(all, one);
    public static void Reverse(byte[] all, int start, int count) => Array.Reverse(all, start, count);
    public static void Resize(ref int[] all, int count) => Array.Resize(ref all, count);
    public static void Sort(int[] all) => Array.Sort(all);
    public static bool AreSame(ReadOnlySpan<byte> a, ReadOnlySpan<byte> b) => a.SequenceEqual(b);
    public static int Find(ReadOnlySpan<byte> all, byte one) => all.IndexOf(one);
    public static bool StartsWith(string? text, char one) => text!.StartsWith(one);
    public static bool EndsWith(string? text, char one) => text!.EndsWith(one);
    public static bool IsText(string? a, string? b) => a == b;
    public static int Lengths(string? a, string b) => string.IsNullOrEmpty(a) ? -1 : a.Length - b.Length;
    public static string Part(string text, int start, int count) => text.Substring(start, count);
    public static string Joined(string? a, string? b) => a + b;
    public static string Repeated(char one, int count) => new(one, count & 7);
    public static string OfCharacters(ReadOnlySpan<char> all) => new(all);
    public static string Made(int count) => string.Create(count & 7, count, static (to, n) => to.Fill((char)('a' + (n & 3))));
    public static int Get(List<int> all, int at) => all[at];
    public static void Add(List<string?> all, string? one) => all.Add(one);
    public static void Insert(List<int> all, int at, int one) => all.Insert(at, one);
    public static int Sum(List<int> all) { int sum = 0; foreach (int one in all) sum += one; return sum; }
    public static int WhileItChanges(List<int> all) { int sum = 0; foreach (int one in all) { sum += one; if (one == 1) all.Add(2); } return sum; }
    public static int? First(int[] all) => all.Length > 0 ? all[0] : null;
    public static bool Has(int[] all, int one) { var set = new HashSet<int>(all); return set.Contains(one); }
    public static int Counted(int[] all) { var counts = new Dictionary<int, int>(); foreach (int one in all) counts[one] = counts.GetValueOrDefault(one) + 1; int most = 0; foreach (int n in counts.Values) most = Math.Max(most, n); return most; }
}

/// <summary>What is written for more than one thread, and run by one.</summary>
internal sealed class Shared
{
    private readonly Lock _gate = new();
    private int _number;
    private volatile bool _isDone;
    private object? _made;
    [ThreadStatic] private static int s_ofThread;
    private static int s_ofAll;

    public int Add(int n) { lock (_gate) { _number += n; return _number; } }
    public int AddWithAnyObject(int n) { lock (this) { return _number += n; } }
    public int AddAtOnce(int n) => Interlocked.Add(ref _number, n);
    public bool Exchange(int from, int to) => Interlocked.CompareExchange(ref _number, to, from) == from;
    public bool Finish() { bool was = _isDone; _isDone = true; return was; }
    public object Made() => LazyInitializer.EnsureInitialized(ref _made, static () => new object());
    public static int Next() => ++s_ofThread + ++s_ofAll;
    public int Fails(int n) { lock (_gate) { _number = n; if (n > 3) throw new InvalidOperationException(); } return Volatile.Read(ref _number); }
}

/// <summary>Arrays that go back to a pool.</summary>
internal static class Pools
{
    public static int Sum(int[] all) { int[] own = ArrayPool<int>.Shared.Rent(Math.Max(all.Length, 1)); try { all.CopyTo(own, 0); int sum = 0; for (int i = 0; i < all.Length; i++) sum += own[i]; return sum; } finally { ArrayPool<int>.Shared.Return(own); } }
    public static bool IsLongEnough(int count) { byte[] own = ArrayPool<byte>.Shared.Rent(count & 0xffff); bool is_ = own.Length >= (count & 0xffff); ArrayPool<byte>.Shared.Return(own); return is_; }
}

/// <summary>Many numbers at once, with the instructions that the processor has.</summary>
internal static class Lanes
{
    public static int Sum(int[] all) { var sum = Vector128<int>.Zero; int i = 0; for (; i <= all.Length - 4; i += 4) sum += Vector128.LoadUnsafe(ref all[i]); int rest = Vector128.Sum(sum); for (; i < all.Length; i++) rest += all[i]; return rest; }
    public static uint Bits(byte[] all, byte one) => all.Length < 16 ? 0 : Vector128.Equals(Vector128.LoadUnsafe(ref all[0]), Vector128.Create(one)).ExtractMostSignificantBits();
    public static void Add(Span<short> all, short n) { if (all.Length < 8) return; (Vector128.Create<short>(all) + Vector128.Create(n)).CopyTo(all); }
    public static ulong Wide(ulong a, ulong b, int at) => (Vector256.Create(a) ^ Vector256.Create(b, a, b, 7)).GetElement(at & 3);
    public static byte Shuffled(byte[] all, int at) => all.Length < 16 ? (byte)0 : Vector128.Shuffle(Vector128.LoadUnsafe(ref all[0]), Vector128.Create((byte)15, 0, 14, 1, 13, 2, 12, 3, 11, 4, 10, 5, 9, 6, 8, 7)).GetElement(at & 15);
    public static int Less(Vector128<sbyte> a, Vector128<sbyte> b) => BitOperations.PopCount(Vector128.LessThan(a, b).ExtractMostSignificantBits());
    public static Vector128<uint> Shifted(Vector128<uint> a, int by) => (a << by) | (a >> (32 - by));
    public static uint Crc(uint crc, ulong data) => BitOperations.Crc32C(BitOperations.Crc32C(crc, data), (byte)data);
}

/// <summary>What only the runtime, the collector and the system know, and what .NET does with it.</summary>
internal static class Machine
{
    public static int[] Blank(int count) { int[] made = GC.AllocateUninitializedArray<int>(count & 15); made.AsSpan().Fill(3); return made; }
    public static int Kept(Node it) { int n = it.Number; GC.KeepAlive(it); return n; }
    public static bool HasGenerations() => GC.MaxGeneration is var most && most == GC.MaxGeneration;
    public static int Compact(int n) { GCSettings.LargeObjectHeapCompactionMode = GCLargeObjectHeapCompactionMode.Default; return n + 1; }
    public static bool IsPage(int n) => (n & (Environment.SystemPageSize - 1)) < Environment.SystemPageSize;
    public static int SizeOfOne() => Marshal.SizeOf<long>() + Marshal.SizeOf<byte>();
    public static int Dependent(Node key, Node with) { var both = new DependentHandle(key, with); try { int sum = ((Node?)both.Target)!.Number + ((Node?)both.Dependent)!.Number; GC.KeepAlive(key); return sum; } finally { both.Dispose(); } }
    public static string Digits(BigInteger n) => n.ToString("D", System.Globalization.CultureInfo.InvariantCulture) + n.Sign.ToString("D", System.Globalization.CultureInfo.InvariantCulture);
    public static long Pinned(long[] all) { using var pin = new PinnedGCHandle<long[]>(all); return all.Length == 0 ? 0 : Marshal.ReadInt64(Marshal.UnsafeAddrOfPinnedArrayElement(all, 0)); }
    public static bool IsPinnedAt(long[] all) { using var pin = new PinnedGCHandle<long[]>(all); nint at = Marshal.UnsafeAddrOfPinnedArrayElement(all, 0); return at == Marshal.UnsafeAddrOfPinnedArrayElement(all, 1) - 8; }
    public static int Handled(Node it) { GCHandle handle = GCHandle.Alloc(it); try { return ((Node)handle.Target!).Number; } finally { handle.Free(); } }
    public static bool HasOne(object a, object b) { var all = new HashSet<object>(ReferenceEqualityComparer.Instance) { a }; return all.Contains(b); }
    public static bool AreSame(ReadOnlySpan<Rune> a, ReadOnlySpan<Rune> b) => a.SequenceEqual(b);
    public static int BytesOf(string text) => Encoding.UTF8.GetByteCount(text);
    public static string TextOf(ReadOnlySpan<byte> bytes) => Encoding.UTF8.GetString(bytes);
    public static byte[] InBytes(string text) => Encoding.UTF8.GetBytes(text);
}
