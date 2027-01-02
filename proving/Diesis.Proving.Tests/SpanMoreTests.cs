// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Linq;
using System.Reflection;
using Diesis.Cli;
using Xunit;

namespace Diesis.Proving.Tests;

internal enum SpanByteKind : byte { Zero = 0, One = 1, Two = 2, Three = 3 }

internal readonly struct CustomEquatable(int value) : IEquatable<CustomEquatable>
{
    public int Value { get; } = value;
    public bool Equals(CustomEquatable other) => (Value & 1) == (other.Value & 1);
    public override bool Equals(object? obj) => obj is CustomEquatable other && Equals(other);
    public override int GetHashCode() => Value & 1;
}

internal sealed class ModTwoKindComparer : System.Collections.Generic.IEqualityComparer<SpanByteKind>
{
    public bool Equals(SpanByteKind x, SpanByteKind y) => ((byte)x & 1) == ((byte)y & 1);
    public int GetHashCode(SpanByteKind obj) => (byte)obj & 1;
}

internal sealed class MemoryHolder
{
    private ReadOnlyMemory<byte> _data;

    public MemoryHolder() { }

    public MemoryHolder(ReadOnlyMemory<byte> data) => _data = data;

    public MemoryHolder(int length, byte fill)
    {
        byte[] buf = new byte[length];
        buf.AsSpan().Fill(fill);
        _data = buf;
    }

    public int Count() => _data.IsEmpty ? 0 : _data.Length;

    public int FirstOrMinusOne() => _data.IsEmpty ? -1 : _data.Span[0];

    public int ClearAndReportOldLength()
    {
        ReadOnlyMemory<byte> before = _data;
        _data = default;
        return before.Length * 10 + _data.Length + (_data.IsEmpty ? 1 : 0);
    }
}

/// <summary>Methods exercising extended span operations, <c>MemoryExtensions</c>, and <c>Memory&lt;T&gt;</c>. Read in compiled form.</summary>
internal static class ProposedSpanMore
{
    public static byte[] CopyIntoNew(byte[] src, int dstLen)
    {
        byte[] dst = new byte[dstLen];
        dst.AsSpan().Fill(0xEE);
        ReadOnlySpan<byte> ro = src;
        ro.CopyTo(dst);
        return dst;
    }

    public static byte[] CopyMutableIntoNew(byte[] src, int dstLen)
    {
        byte[] dst = new byte[dstLen];
        dst.AsSpan().Fill(0xAA);
        Span<byte> s = src;
        s.CopyTo(dst);
        return dst;
    }

    public static int TryCopyIntoNew(byte[] src, int dstLen)
    {
        byte[] dst = new byte[dstLen];
        dst.AsSpan().Fill(7);
        bool ok = ((ReadOnlySpan<byte>)src).TryCopyTo(dst);
        int sum = ok ? 1000 : 0;
        for (int i = 0; i < dst.Length; i++) sum += dst[i];
        return sum;
    }

    public static byte[] CopySlicedIntoNew(byte[] src, int start)
    {
        ReadOnlySpan<byte> tail = src.AsSpan(start);
        byte[] dst = new byte[tail.Length];
        tail.CopyTo(dst);
        return dst;
    }

    public static byte[] CopyToSelf(byte[] data)
    {
        data.AsSpan().CopyTo(data);
        return data;
    }

    public static int TryCopyToSelf(byte[] data)
    {
        bool ok = data.AsSpan().TryCopyTo(data);
        return (ok ? 100 : 0) + (data.Length > 0 ? data[0] : 0);
    }

    public static int[] FillWhole(int[] data, int value)
    {
        data.AsSpan().Fill(value);
        return data;
    }

    public static int FillAllKinds(int len, string? textFill, decimal decFill, bool flag)
    {
        byte[] bytes = new byte[len];
        bytes.AsSpan().Fill(0xFE);
        sbyte[] sbytes = new sbyte[len];
        sbytes.AsSpan().Fill(-7);
        bool[] bools = new bool[len];
        bools.AsSpan().Fill(flag);
        string?[] texts = new string?[len];
        texts.AsSpan().Fill(textFill);
        decimal[] decs = new decimal[len];
        decs.AsSpan().Fill(decFill);
        Int128[] wide = new Int128[len];
        wide.AsSpan().Fill((Int128)123);
        Span<int>.Empty.Fill(99);
        Span<int>.Empty.Clear();
        return len == 0 ? 0 : bytes[0] + sbytes[0] + (bools[0] ? 1 : 0) + (texts[0]?.Length ?? -1) + (decs[0] == decFill ? 10 : 0) + (wide[0] == 123 ? 20 : 0);
    }

    public static int NullArraySpanEdges(int which) => which switch
    {
        0 => new Span<byte>(null).Length,
        1 => new ReadOnlySpan<byte>(null).Length,
        2 => new Span<byte>(null, 0, 0).Length,
        3 => new ReadOnlySpan<byte>(null, 0, 0).Length,
        4 => new Span<byte>(null, 1, 0).Length,
        5 => new ReadOnlySpan<byte>(null, 0, 1).Length,
        6 => new Span<byte>(null, -1, 0).Length,
        7 => ((Span<byte>)(byte[]?)null).Length,
        8 => ((ReadOnlySpan<byte>)(byte[]?)null).Length,
        9 => ((byte[]?)null).AsSpan().Length,
        10 => ((byte[]?)null).AsSpan(0).Length,
        11 => ((byte[]?)null).AsSpan(1).Length,
        12 => ((byte[]?)null).AsSpan(-1).Length,
        13 => ((byte[]?)null).AsSpan(0, 0).Length,
        14 => ((byte[]?)null).AsSpan(0, 1).Length,
        15 => ReadOnlySpan<byte>.Empty.Slice(0).Length,
        _ => ReadOnlySpan<byte>.Empty.Slice(1).Length,
    };

    public static int EmptySpans()
    {
        ReadOnlySpan<int> ro = ReadOnlySpan<int>.Empty;
        Span<int> rw = Span<int>.Empty;
        ro.CopyTo(rw);
        return ro.Length + rw.Length + (ro.IsEmpty ? 10 : 0) + (rw.IsEmpty ? 20 : 0) + ro.ToArray().Length;
    }

    // ---- string <-> span ------------------------------------------------------------------

    public static int ImplicitTextSpan(string? text)
    {
        ReadOnlySpan<char> chars = text;
        return chars.Length;
    }

    public static string AsSpanSliceToString(string? text, int start, int length)
        => text.AsSpan(start, length).ToString();

    public static string AsSpanTailNewString(string? text, int start)
        => new string(text.AsSpan(start));

    public static string MutableCharSpanToString(char[] chars)
    {
        Span<char> span = chars;
        return span.ToString();
    }

    public static string StringCopyToSpan(string? text, int dstLen)
    {
        char[] dst = new char[dstLen];
        dst.AsSpan().Fill('_');
        text!.CopyTo(dst);
        return new string(dst);
    }

    public static int StringTryCopyToSpan(string? text, int dstLen)
    {
        char[] dst = new char[dstLen];
        dst.AsSpan().Fill('x');
        bool ok = text!.TryCopyTo(dst);
        return (ok ? 100 : 0) + (dst.Length > 0 ? dst[0] : 0);
    }

    public static string CopyTextSliceToSpan(string? text, int start, int dstLen)
    {
        char[] dst = new char[dstLen];
        dst.AsSpan().Fill('.');
        text.AsSpan(start).CopyTo(dst);
        return new string(dst);
    }

    // ---- MemoryExtensions search & compare ------------------------------------------------

    public static int SingleSearches(byte[] data, byte target)
    {
        ReadOnlySpan<byte> s = data;
        int a = s.IndexOf(target);
        int b = s.LastIndexOf(target);
        int c = s.Contains(target) ? 1 : 0;
        int d = s.StartsWith(target) ? 2 : 0;
        int e = s.EndsWith(target) ? 4 : 0;
        int f = s.IndexOfAnyExcept(target);
        int g = s.LastIndexOfAnyExcept(target);
        int h = s.ContainsAnyExcept(target) ? 8 : 0;
        return (a + 2) * 10000 + (b + 2) * 1000 + (f + 2) * 100 + (g + 2) * 10 + c + d + e + h;
    }

    public static int MultiValueSearches(int[] data, int v0, int v1, int v2)
    {
        ReadOnlySpan<int> s = data;
        int a = s.IndexOfAny(v0, v1);
        int b = s.LastIndexOfAny(v0, v1);
        int c = s.ContainsAny(v0, v1) ? 1 : 0;
        int d = s.IndexOfAny(v0, v1, v2);
        int d2 = s.LastIndexOfAny(v0, v1, v2);
        int d3 = s.ContainsAny(v0, v1, v2) ? 4 : 0;
        int e = s.IndexOfAnyExcept(v0, v1);
        int e2 = s.LastIndexOfAnyExcept(v0, v1);
        int e3 = s.IndexOfAnyExcept(v0, v1, v2);
        int f = s.LastIndexOfAnyExcept(v0, v1, v2);
        int g = s.ContainsAnyExcept(v0, v1) ? 2 : 0;
        int g2 = s.ContainsAnyExcept(v0, v1, v2) ? 8 : 0;
        return (a + 2) * 100000 + (b + 2) * 10000 + (d + 2) * 1000 + (d2 + 2) * 100 + (e + 2) * 10 + (e2 + 2) + (e3 + 2) * 3 + (f + 2) * 7 + c + d3 + g + g2;
    }

    public static int MutableSpanSearches(int[] data, int target)
    {
        Span<int> s = data;
        int a = s.IndexOf(target);
        int b = s.LastIndexOf(target);
        int c = s.Contains(target) ? 1 : 0;
        int d = s.SequenceEqual(s) ? 2 : 0;
        return (a + 2) * 100 + (b + 2) * 10 + c + d;
    }

    public static int OverlappingReadOnlySearches(int[] data)
    {
        ReadOnlySpan<int> s = data;
        if (s.Length < 2) return s.IndexOf(s) + (s.SequenceEqual(s) ? 10 : 0);
        ReadOnlySpan<int> tail = s.Slice(1);
        ReadOnlySpan<int> head = s.Slice(0, s.Length - 1);
        int a = s.IndexOf(tail);
        int b = s.LastIndexOf(head);
        int c = s.StartsWith(head) ? 1 : 0;
        int d = s.EndsWith(tail) ? 2 : 0;
        int e = s.SequenceEqual(s) ? 4 : 0;
        int f = tail.IndexOf(s); // needle longer than haystack -> -1
        int g = tail.LastIndexOf(s); // needle longer than haystack -> -1
        return (a + 2) * 10000 + (b + 2) * 1000 + (f + 2) * 100 + (g + 2) * 10 + c + d + e;
    }

    public static int AllSearchElementWidths(int x)
    {
        bool[] bArr = [false, true];
        sbyte[] sbArr = [-5, (sbyte)x, 5];
        short[] sArr = [-10, (short)x, 10];
        ushort[] usArr = [1, (ushort)x, 65000];
        char[] cArr = ['a', (char)(x & 0x7F), 'z'];
        uint[] uArr = [0u, (uint)x, uint.MaxValue];
        long[] lArr = [long.MinValue, x, long.MaxValue];
        ulong[] ulArr = [0ul, (ulong)(uint)x, ulong.MaxValue];
        Int128[] i128Arr = [Int128.MinValue, (Int128)x, Int128.MaxValue];
        UInt128[] u128Arr = [UInt128.Zero, (UInt128)(uint)x, UInt128.MaxValue];
        return ((ReadOnlySpan<bool>)bArr).IndexOf(true)
            + ((ReadOnlySpan<sbyte>)sbArr).IndexOf((sbyte)x) * 2
            + ((ReadOnlySpan<short>)sArr).IndexOf((short)x) * 3
            + ((ReadOnlySpan<ushort>)usArr).IndexOf((ushort)x) * 5
            + ((ReadOnlySpan<char>)cArr).IndexOf((char)(x & 0x7F)) * 7
            + ((ReadOnlySpan<uint>)uArr).IndexOf((uint)x) * 11
            + ((ReadOnlySpan<long>)lArr).IndexOf(x) * 13
            + ((ReadOnlySpan<ulong>)ulArr).IndexOf((ulong)(uint)x) * 17
            + ((ReadOnlySpan<Int128>)i128Arr).IndexOf((Int128)x) * 19
            + ((ReadOnlySpan<UInt128>)u128Arr).IndexOf((UInt128)(uint)x) * 23;
    }

    public static int EnumSearch(SpanByteKind[] data, SpanByteKind wanted)
        => data.AsSpan().IndexOf(wanted) * 100
            + (data.AsSpan().Contains(wanted, System.Collections.Generic.EqualityComparer<SpanByteKind>.Default) ? 1 : 0);

    public static int SpanPairComparisons(int[] first, int[] second)
    {
        ReadOnlySpan<int> a = first, b = second;
        int seq = a.SequenceEqual(b) ? 1 : 0;
        int sw = a.StartsWith(b) ? 2 : 0;
        int ew = a.EndsWith(b) ? 4 : 0;
        int io = a.IndexOf(b);
        int lio = a.LastIndexOf(b);
        return (io + 2) * 1000 + (lio + 2) * 10 + seq + sw + ew;
    }

    public static int SpanAnySearches(byte[] data, byte[] candidates)
    {
        ReadOnlySpan<byte> s = data, c = candidates;
        int a = s.IndexOfAny(c);
        int b = s.LastIndexOfAny(c);
        int ca = s.ContainsAny(c) ? 1 : 0;
        int d = s.IndexOfAnyExcept(c);
        int e = s.LastIndexOfAnyExcept(c);
        int ce = s.ContainsAnyExcept(c) ? 2 : 0;
        return (a + 2) * 10000 + (b + 2) * 1000 + (d + 2) * 100 + (e + 2) * 10 + ca + ce;
    }

    public static int CharSpanOrdinalOps(string? text, string? needle)
    {
        ReadOnlySpan<char> a = text.AsSpan(), b = needle.AsSpan();
        int eq = a.Equals(b, StringComparison.Ordinal) ? 1 : 0;
        int sw = a.StartsWith(b, StringComparison.Ordinal) ? 2 : 0;
        int ew = a.EndsWith(b, StringComparison.Ordinal) ? 4 : 0;
        int ct = a.Contains(b, StringComparison.Ordinal) ? 8 : 0;
        int io = a.IndexOf(b, StringComparison.Ordinal);
        int lio = a.LastIndexOf(b, StringComparison.Ordinal);
        return (io + 2) * 1000 + (lio + 2) * 10 + eq + sw + ew + ct;
    }

    // ---- Memory<T> and ReadOnlyMemory<T> --------------------------------------------------

    public static int MemoryWriteThrough(int[] data, int index, int value)
    {
        Memory<int> mem = data;
        mem.Span[index] = value;
        ReadOnlyMemory<int> ro = mem;
        return data[0] + ro.Length + (ro.IsEmpty ? 1 : 0);
    }

    public static int MemorySliceAndToArray(byte[] data, int start, int length)
    {
        ReadOnlyMemory<byte> mem = new ReadOnlyMemory<byte>(data, start, length);
        byte[] copy = mem.ToArray();
        int sum = 0;
        for (int i = 0; i < copy.Length; i++) sum += copy[i];
        return sum + mem.Length;
    }

    public static byte[] MemoryCopyIntoNew(byte[] src, int dstLen)
    {
        byte[] dst = new byte[dstLen];
        Memory<byte> d = dst;
        d.Span.Fill(0x55);
        ReadOnlyMemory<byte> s = src.AsMemory();
        s.CopyTo(d);
        return dst;
    }

    public static int MemoryTryCopyIntoNew(byte[] src, int dstLen)
    {
        byte[] dst = new byte[dstLen];
        dst.AsSpan().Fill(3);
        bool ok = src.AsMemory().TryCopyTo(dst.AsMemory());
        int sum = ok ? 500 : 0;
        for (int i = 0; i < dst.Length; i++) sum += dst[i];
        return sum;
    }

    public static int MemoryCopyToSelf(byte[] data)
    {
        Memory<byte> m = data;
        m.CopyTo(m);
        bool ok = m.TryCopyTo(m);
        return (ok ? 100 : 0) + (m.IsEmpty ? 0 : m.Span[0]);
    }

    public static int DirectReadOnlyMemoryParameter(ReadOnlyMemory<byte> mem, int start, int length)
    {
        ReadOnlyMemory<byte> slice = mem.Slice(start, length);
        return slice.Length * 100 + (slice.IsEmpty ? 0 : slice.Span[0]);
    }

    public static int DirectMutableMemoryParameter(Memory<int> mem, int value)
    {
        mem.Span.Fill(value);
        return mem.Length;
    }

    public static string StringAsMemorySlice(string? text, int start, int length)
        => text.AsMemory(start, length).ToString();

    public static int NullArrayMemoryEdges(int which) => which switch
    {
        0 => new Memory<byte>(null).Length,
        1 => new Memory<byte>(null, 0, 0).Length,
        2 => new Memory<byte>(null, 1, 0).Length,
        3 => new ReadOnlyMemory<byte>(null, 0, 1).Length,
        4 => ((byte[]?)null).AsMemory().Length,
        5 => ((byte[]?)null).AsMemory(0).Length,
        6 => ((byte[]?)null).AsMemory(1).Length,
        7 => Memory<byte>.Empty.Length + ReadOnlyMemory<byte>.Empty.Length,
        _ => ((byte[]?)null).AsSpan(0, 0).Length,
    };

    public static int MemoryFieldRead(MemoryHolder holder)
        => holder.Count() * 1000 + holder.FirstOrMinusOne();

    public static int MemoryFieldConstructed(int length, byte fill)
    {
        var holder = new MemoryHolder(length, fill);
        return holder.Count() * 1000 + holder.FirstOrMinusOne();
    }

    public static int MemoryDefaultFieldAndReset(int length, byte fill)
    {
        var empty = new MemoryHolder();
        ReadOnlyMemory<byte> localDefault = default;
        var filled = new MemoryHolder(length, fill);
        return empty.Count() * 10000 + localDefault.Length * 1000 + filled.ClearAndReportOldLength();
    }

    // ---- claims for --propose ------------------------------------------------------------

    public static bool FillSetsEveryElement(byte v)
    {
        Span<byte> buf = stackalloc byte[4];
        buf.Fill(v);
        return buf[0] == v && buf[1] == v && buf[2] == v && buf[3] == v;
    }

    public static bool CopyPreservesTail(byte a, byte b, byte c, byte d, byte e)
    {
        Span<byte> src = stackalloc byte[3];
        src[0] = a; src[1] = b; src[2] = c;
        Span<byte> dst = stackalloc byte[5];
        dst[3] = d; dst[4] = e;
        ((ReadOnlySpan<byte>)src).CopyTo(dst);
        return dst[0] == a && dst[1] == b && dst[2] == c && dst[3] == d && dst[4] == e;
    }

    public static bool NullStringAsSpanIsEmpty()
    {
        string? s = null;
        return s.AsSpan().IsEmpty && ReadOnlySpan<char>.Empty.ToString() == "";
    }

    public static bool IndexOfFindsFirst(int a, int b)
    {
        Span<int> buf = stackalloc int[3];
        buf[0] = a; buf[1] = b; buf[2] = a;
        return ((ReadOnlySpan<int>)buf).IndexOf(a) == 0;
    }

    public static bool MemoryWriteSeenInArray(int x)
    {
        int[] arr = [1, 2, 3];
        Memory<int> m = arr;
        m.Span[1] = x;
        return arr[1] == x;
    }

    /// <summary>Wrong: CopyTo throws ArgumentException when destination is shorter than source.</summary>
    public static bool WrongCopyWithoutLengthCheck(byte[] src)
    {
        Span<byte> dst = stackalloc byte[2];
        ((ReadOnlySpan<byte>)src).CopyTo(dst);
        return true;
    }

    /// <summary>Wrong: IndexOf returns first index (0), not last index (2).</summary>
    public static bool WrongIndexOfReturnsLast(int a)
    {
        Span<int> buf = stackalloc int[3];
        buf[0] = a; buf[1] = a; buf[2] = a;
        return ((ReadOnlySpan<int>)buf).IndexOf(a) == 2;
    }

    /// <summary>Wrong: string.CopyTo throws NullReferenceException when receiver is null.</summary>
    public static bool WrongNullStringCopyTo(string? s)
    {
        Span<char> dst = stackalloc char[4];
        s!.CopyTo(dst);
        return true;
    }

    // ---- refused neighbours --------------------------------------------------------------

    public static int RefusedDoubleIndexOf(double[] data, double wanted) => data.AsSpan().IndexOf(wanted);

    public static bool RefusedDoubleSequenceEqual(double[] a, double[] b) => a.AsSpan().SequenceEqual(b);

    public static int RefusedCustomStructIndexOf(CustomEquatable[] data, CustomEquatable wanted) => data.AsSpan().IndexOf(wanted);

    public static bool RefusedInvariantCultureIgnoreCase(string a, string b) => a.AsSpan().StartsWith(b.AsSpan(), StringComparison.InvariantCultureIgnoreCase);

    public static void RefusedPinMemory(byte[] data) { using var h = data.AsMemory().Pin(); }

    public static int RefusedMemoryOfObjects(object[] data) => new Memory<object>(data).Length;

    public static int RefusedRefMemory(ref Memory<int> m) => m.Length;

    public static void FillSlice(int[] data, int v) => data.AsSpan(1).Fill(v);

    public static void CopyIntoSlice(byte[] src, byte[] dst) => ((ReadOnlySpan<byte>)src).CopyTo(dst.AsSpan(1));

    public static void OverlapForwardCopyTo(byte[] data) => data.AsSpan(0, 3).CopyTo(data.AsSpan(1, 3));

    public static void OverlapBackwardCopyTo(byte[] data) => data.AsSpan(1, 3).CopyTo(data.AsSpan(0, 3));

    public static void OverlapSliceToWholeCopyTo(byte[] data) => data.AsSpan(1).CopyTo(data.AsSpan());

    public static void OverlapWholeToSliceCopyTo(byte[] data) => data.AsSpan().CopyTo(data.AsSpan(1));

    public static bool OverlapSliceToWholeTryCopyTo(byte[] data) => data.AsSpan(1).TryCopyTo(data.AsSpan());

    public static void OverlapMemoryCopyTo(byte[] data) => data.AsMemory(0, 3).CopyTo(data.AsMemory(1, 3));

    public static void OverlapMemorySliceToWhole(byte[] data) => data.AsMemory(1).CopyTo(data.AsMemory());

    public static void StringCopyIntoSlice(string text, char[] dst) => text.CopyTo(dst.AsSpan(1));

    public static ReadOnlyMemory<int> RefusedReturnMemorySlice(int[] data) => data.AsMemory(1);

    public static int WriteBehindMemorySlice(int[] data)
    {
        ReadOnlyMemory<int> part = data.AsMemory(1);
        data[1] = 9;
        return part.Span[0];
    }

    public static void RefusedAliasedCopyTo(ReadOnlySpan<byte> src, Span<byte> dst) => src.CopyTo(dst);

    public static string RefusedNonCharSpanToString(byte[] data) => data.AsSpan().ToString();

    public static string RefusedNonCharMemoryToString(byte[] data) => data.AsMemory().ToString();

    public static int RefusedCustomComparerIndexOf(SpanByteKind[] data, SpanByteKind wanted)
        => data.AsSpan().IndexOf(wanted, new ModTwoKindComparer());
}

/// <summary>Tests for extended span methods, <c>MemoryExtensions</c>, and <c>Memory&lt;T&gt;</c>.</summary>
public class SpanMoreTests
{
    private static readonly string Here = typeof(ProposedSpanMore).Assembly.Location;

    private static void CheckAgrees(string method, object?[][] cases, int expectedThrows = 0, bool asksForDifferentPlaces = false)
    {
        string name = $"{typeof(ProposedSpanMore).FullName}.{method}";
        CodeModels models = asksForDifferentPlaces ? CompiledCodeTests.ModelsWithConditionsOf(Here, name) : CompiledCodeTests.ModelsOf(Here, name);
        var runner = new ModelRunner(models);
        MethodModel model = models.Methods.Single(m => m.Model.Method.Name == method).Model;
        Assert.Equal(asksForDifferentPlaces, model.HasConditions);
        MethodBase compiled = typeof(ProposedSpanMore).GetMethod(method)!;
        int thrown = 0;
        foreach (object?[] raw in cases)
        {
            object?[] input = [.. raw.Select(static x => x is Array arr ? arr.Clone() : x)];
            (ModelValue[] given, ModelValue? result, string? exception) = CompiledCodeSupport.RunCompiled(model, compiled, input, static place => Assert.Fail(place));
            Assert.True(runner.Agrees(model, given, result, exception, out string ends), $"{method}: model {ends}, dotnet {exception ?? "returns"}");
            if (exception is not null) thrown++;
        }
        Assert.Equal(expectedThrows, thrown);
    }

    [Fact]
    public void CopyTo_TryCopyTo_Fill_and_Empty_agree_with_dotnet()
    {
        byte[][] srcs = [[], [1], [1, 2, 3], [4, 5, 6, 7]];
        int[] dstLens = [0, 1, 3, 5];
        object?[][] pairs = [.. srcs.SelectMany(s => dstLens.Select(l => new object?[] { s, l }))];
        int shortPairs = srcs.Sum(s => dstLens.Count(l => l < s.Length));

        CheckAgrees(nameof(ProposedSpanMore.CopyIntoNew), pairs, expectedThrows: shortPairs);
        CheckAgrees(nameof(ProposedSpanMore.CopyMutableIntoNew), pairs, expectedThrows: shortPairs);
        CheckAgrees(nameof(ProposedSpanMore.TryCopyIntoNew), pairs, expectedThrows: 0);
        CheckAgrees(nameof(ProposedSpanMore.CopyToSelf), [.. srcs.Select(static s => new object?[] { s })]);
        CheckAgrees(nameof(ProposedSpanMore.TryCopyToSelf), [.. srcs.Select(static s => new object?[] { s })]);
        byte[] sliceSample = [10, 20, 30];
        CheckAgrees(nameof(ProposedSpanMore.CopySlicedIntoNew), [
            [sliceSample, -1],
            [sliceSample, 0],
            [sliceSample, 1],
            [sliceSample, 3],
            [sliceSample, 4],
        ], expectedThrows: 2);
        int[] oneInt = [1], fourInts = [1, 2, 3, 4];
        CheckAgrees(nameof(ProposedSpanMore.FillWhole), [
            [Array.Empty<int>(), 9],
            [oneInt, -3],
            [fourInts, 42],
        ]);
        CheckAgrees(nameof(ProposedSpanMore.FillAllKinds), [
            [0, null, 0m, false],
            [1, null, -1.5m, false],
            [3, "ok", 2.25m, true],
        ]);
        CheckAgrees(nameof(ProposedSpanMore.NullArraySpanEdges), [.. Enumerable.Range(0, 17).Select(static i => new object?[] { i })], expectedThrows: 7);
        CheckAgrees(nameof(ProposedSpanMore.EmptySpans), [[]]);
    }

    [Fact]
    public void What_is_written_into_a_part_of_an_array_agrees_with_dotnet()
    {
        byte[][] sizes = [.. Enumerable.Range(0, 7).Select(static n => Enumerable.Range(1, n).Select(static i => (byte)(i * 11)).ToArray())];
        object?[][] each = [.. sizes.Select(static s => new object?[] { s })], pairs = [.. sizes.SelectMany(a => sizes.Select(b => new object?[] { a, b }))];
        CheckAgrees(nameof(ProposedSpanMore.FillSlice), [.. Enumerable.Range(0, 5).Select(static n => new object?[] { Enumerable.Range(0, n).ToArray(), 42 })], expectedThrows: 1);
        CheckAgrees(nameof(ProposedSpanMore.CopyIntoSlice), pairs, expectedThrows: pairs.Count(static p => ((byte[])p[1]!).Length < ((byte[])p[0]!).Length + 1), asksForDifferentPlaces: true);
        CheckAgrees(nameof(ProposedSpanMore.OverlapForwardCopyTo), each, expectedThrows: 4);
        CheckAgrees(nameof(ProposedSpanMore.OverlapBackwardCopyTo), each, expectedThrows: 4);
        CheckAgrees(nameof(ProposedSpanMore.OverlapSliceToWholeCopyTo), each, expectedThrows: 1);
        CheckAgrees(nameof(ProposedSpanMore.OverlapWholeToSliceCopyTo), each, expectedThrows: 7);
        CheckAgrees(nameof(ProposedSpanMore.OverlapSliceToWholeTryCopyTo), each, expectedThrows: 1);
        CheckAgrees(nameof(ProposedSpanMore.OverlapMemoryCopyTo), each, expectedThrows: 4);
        CheckAgrees(nameof(ProposedSpanMore.OverlapMemorySliceToWhole), each, expectedThrows: 1);
        CheckAgrees(nameof(ProposedSpanMore.StringCopyIntoSlice), [["", new char[1]], ["", Array.Empty<char>()], ["ab", new char[2]], ["ab", new char[3]], ["ab", new char[5]]], expectedThrows: 2);
        CheckAgrees(nameof(ProposedSpanMore.WriteBehindMemorySlice), [.. Enumerable.Range(0, 5).Select(static n => new object?[] { new int[n] })], expectedThrows: 2);
    }

    [Fact]
    public void Text_span_conversions_and_CopyTo_agree_with_dotnet()
    {
        string?[] texts = [null, "", "a", "abcd"];
        CheckAgrees(nameof(ProposedSpanMore.ImplicitTextSpan), [.. texts.Select(static t => new object?[] { t })]);
        char[] oneChar = ['x'], threeChars = ['h', 'i', '!'];
        CheckAgrees(nameof(ProposedSpanMore.MutableCharSpanToString), [
            [Array.Empty<char>()],
            [oneChar],
            [threeChars],
        ]);

        var sliceCases = new System.Collections.Generic.List<object?[]>();
        int sliceThrows = 0;
        foreach (string? t in texts)
            foreach (int start in (int[])[-1, 0, 1, 2, 4, 5])
                foreach (int len in (int[])[-1, 0, 1, 2, 4])
                {
                    sliceCases.Add([t, start, len]);
                    int total = t?.Length ?? 0;
                    if ((uint)start > (uint)total || (uint)len > (uint)(total - start)) sliceThrows++;
                }
        CheckAgrees(nameof(ProposedSpanMore.AsSpanSliceToString), [.. sliceCases], expectedThrows: sliceThrows);

        var tailCases = new System.Collections.Generic.List<object?[]>();
        int tailThrows = 0;
        foreach (string? t in texts)
            foreach (int start in (int[])[-1, 0, 1, 4, 5])
            {
                tailCases.Add([t, start]);
                if ((uint)start > (uint)(t?.Length ?? 0)) tailThrows++;
            }
        CheckAgrees(nameof(ProposedSpanMore.AsSpanTailNewString), [.. tailCases], expectedThrows: tailThrows);

        var copyCases = new System.Collections.Generic.List<object?[]>();
        int copyThrows = 0, tryCopyThrows = 0;
        foreach (string? t in texts)
            foreach (int dstLen in (int[])[0, 1, 4, 6])
            {
                copyCases.Add([t, dstLen]);
                if (t is null) { copyThrows++; tryCopyThrows++; }
                else if (t.Length > dstLen) copyThrows++;
            }
        CheckAgrees(nameof(ProposedSpanMore.StringCopyToSpan), [.. copyCases], expectedThrows: copyThrows);
        CheckAgrees(nameof(ProposedSpanMore.StringTryCopyToSpan), [.. copyCases], expectedThrows: tryCopyThrows);

        CheckAgrees(nameof(ProposedSpanMore.CopyTextSliceToSpan), [
            [null, 0, 0],
            [null, 1, 2],
            ["abcd", 1, 2],
            ["abcd", 1, 3],
            ["abcd", 1, 5],
        ], expectedThrows: 2);
    }

    [Fact]
    public void MemoryExtensions_searches_and_comparisons_agree_with_dotnet()
    {
        byte[][] byteArrays = [[], [5], [5, 5], [1, 5, 2, 5, 3], [1, 2, 3]];
        CheckAgrees(nameof(ProposedSpanMore.SingleSearches), [.. byteArrays.SelectMany(a => ((byte[])[0, 1, 3, 5]).Select(v => new object?[] { a, v }))]);

        int[][] intArrays = [[], [1], [1, 2], [1, 2, 1, 2, 3], [3, 3, 3], [9, 8, 7]];
        CheckAgrees(nameof(ProposedSpanMore.MultiValueSearches), [.. intArrays.Select(static a => new object?[] { a, 1, 2, 3 })]);
        CheckAgrees(nameof(ProposedSpanMore.MutableSpanSearches), [.. intArrays.SelectMany(a => ((int[])[0, 1, 3, 9]).Select(v => new object?[] { a, v }))]);
        CheckAgrees(nameof(ProposedSpanMore.OverlappingReadOnlySearches), [.. intArrays.Select(static a => new object?[] { a })]);
        CheckAgrees(nameof(ProposedSpanMore.AllSearchElementWidths), [[-5], [0], [42], [65000]]);

        SpanByteKind[] threeKinds = [SpanByteKind.Zero, SpanByteKind.Two, SpanByteKind.One];
        SpanByteKind[] twoKinds = [SpanByteKind.Zero, SpanByteKind.Two];
        CheckAgrees(nameof(ProposedSpanMore.EnumSearch), [
            [Array.Empty<SpanByteKind>(), SpanByteKind.One],
            [threeKinds, SpanByteKind.One],
            [twoKinds, SpanByteKind.Three],
        ]);

        int[][] subArrays = [[], [1], [1, 2], [1, 2, 3], [2, 3], [1, 2, 1, 2, 3], [1, 1], [1, 1, 1], [9]];
        CheckAgrees(nameof(ProposedSpanMore.SpanPairComparisons), [.. subArrays.SelectMany(a => subArrays.Select(b => new object?[] { a, b }))]);

        byte[][] candArrays = [[], [1], [5], [1, 2], [1, 5, 2, 3]];
        CheckAgrees(nameof(ProposedSpanMore.SpanAnySearches), [.. byteArrays.SelectMany(a => candArrays.Select(c => new object?[] { a, c }))]);

        string?[] words = [null, "", "a", "ab", "abab", "baba", "xyz"];
        CheckAgrees(nameof(ProposedSpanMore.CharSpanOrdinalOps), [.. words.SelectMany(a => words.Select(b => new object?[] { a, b }))]);
    }

    [Fact]
    public void Memory_and_ReadOnlyMemory_agree_with_dotnet()
    {
        int[] threeInts = [1, 2, 3];
        CheckAgrees(nameof(ProposedSpanMore.MemoryWriteThrough), [
            [Array.Empty<int>(), 0, 7],
            [threeInts, 0, 9],
            [threeInts, 2, -4],
            [threeInts, 3, 1],
        ], expectedThrows: 2);

        byte[] sample = [1, 2, 4, 8];
        CheckAgrees(nameof(ProposedSpanMore.MemorySliceAndToArray), [
            [sample, -1, 1],
            [sample, 0, 0],
            [sample, 1, 2],
            [sample, 4, 0],
            [sample, 2, 3],
        ], expectedThrows: 2);

        byte[][] srcs = [[], [1], [1, 2, 3]];
        int[] dstLens = [0, 1, 3, 4];
        object?[][] pairs = [.. srcs.SelectMany(s => dstLens.Select(l => new object?[] { s, l }))];
        CheckAgrees(nameof(ProposedSpanMore.MemoryCopyIntoNew), pairs, expectedThrows: srcs.Sum(s => dstLens.Count(l => l < s.Length)));
        CheckAgrees(nameof(ProposedSpanMore.MemoryTryCopyIntoNew), pairs);
        CheckAgrees(nameof(ProposedSpanMore.MemoryCopyToSelf), [.. srcs.Select(static s => new object?[] { s })]);
        CheckAgrees(nameof(ProposedSpanMore.DirectReadOnlyMemoryParameter), [
            [sample, -1, 0],
            [sample, 0, 0],
            [sample, 1, 2],
            [sample, 3, 2],
        ], expectedThrows: 2);
        CheckAgrees(nameof(ProposedSpanMore.DirectMutableMemoryParameter), [
            [Array.Empty<int>(), 9],
            [threeInts, -5],
        ]);

        CheckAgrees(nameof(ProposedSpanMore.StringAsMemorySlice), [
            [null, 0, 0],
            [null, 1, 0],
            ["hello", 1, 3],
            ["hello", 4, 2],
        ], expectedThrows: 2);

        CheckAgrees(nameof(ProposedSpanMore.NullArrayMemoryEdges), [.. Enumerable.Range(0, 9).Select(static i => new object?[] { i })], expectedThrows: 3);

        byte[] oneByte = [42], threeBytes = [7, 8, 9];
        CheckAgrees(nameof(ProposedSpanMore.MemoryFieldRead), [
            [Array.Empty<byte>()],
            [oneByte],
            [threeBytes],
        ]);
        CheckAgrees(nameof(ProposedSpanMore.MemoryFieldConstructed), [
            [0, (byte)5],
            [1, (byte)42],
            [3, (byte)7],
        ]);
        CheckAgrees(nameof(ProposedSpanMore.MemoryDefaultFieldAndReset), [
            [0, (byte)5],
            [3, (byte)9],
        ]);
    }

    [Fact]
    public void Former_refused_samples_OfAText_and_Find_now_agree_with_dotnet()
    {
        foreach (bool optimized in (bool[])[true, false])
        {
            string path = CompiledCodeSupport.Samples(optimized);
            var context = LoadedCopies.New("span-more-samples");
            Assembly loaded = context.LoadFromAssemblyPath(path);

            CodeModels textModels = CompiledCodeTests.ModelsOf(path, "Diesis.Samples.RefusedSpans.OfAText");
            var textRunner = new ModelRunner(textModels);
            MethodModel textModel = textModels.Methods.Single(m => m.Model.Method.Name == "OfAText").Model;
            MethodBase textMethod = CompiledCodeSupport.Loaded(loaded, textModel.Method);
            foreach (string? s in (string?[])[null, "", "a", "hello"])
            {
                (ModelValue[] given, ModelValue? result, string? exception) = CompiledCodeSupport.RunCompiled(textModel, textMethod, [s], static place => Assert.Fail(place));
                Assert.True(textRunner.Agrees(textModel, given, result, exception, out string ends), $"OfAText({s}): model {ends}");
            }

            CodeModels findModels = CompiledCodeTests.ModelsOf(path, "Diesis.Samples.RefusedSpans.Find");
            var findRunner = new ModelRunner(findModels);
            MethodModel findModel = findModels.Methods.Single(m => m.Model.Method.Name == "Find").Model;
            MethodBase findMethod = CompiledCodeSupport.Loaded(loaded, findModel.Method);
            foreach ((int[] arr, int wanted) in ((int[], int)[])[(Array.Empty<int>(), 1), ([1, 2, 3], 1), ([1, 2, 3], 3), ([1, 2, 3], 9), ([2, 2, 2], 2)])
            {
                (ModelValue[] given, ModelValue? result, string? exception) = CompiledCodeSupport.RunCompiled(findModel, findMethod, [arr, wanted], static place => Assert.Fail(place));
                Assert.True(findRunner.Agrees(findModel, given, result, exception, out string ends), $"Find({wanted}): model {ends}");
            }
        }
    }

    [Theory]
    [InlineData(nameof(ProposedSpanMore.RefusedDoubleIndexOf))]
    [InlineData(nameof(ProposedSpanMore.RefusedDoubleSequenceEqual))]
    [InlineData(nameof(ProposedSpanMore.RefusedCustomStructIndexOf))]
    [InlineData(nameof(ProposedSpanMore.RefusedInvariantCultureIgnoreCase))]
    [InlineData(nameof(ProposedSpanMore.RefusedPinMemory))]
    [InlineData(nameof(ProposedSpanMore.RefusedMemoryOfObjects))]
    [InlineData(nameof(ProposedSpanMore.RefusedRefMemory))]
    [InlineData(nameof(ProposedSpanMore.RefusedReturnMemorySlice), "a part of an array that is given back")]
    [InlineData(nameof(ProposedSpanMore.RefusedAliasedCopyTo), "two references that may be to one place")]
    [InlineData(nameof(ProposedSpanMore.RefusedNonCharSpanToString))]
    [InlineData(nameof(ProposedSpanMore.RefusedNonCharMemoryToString))]
    [InlineData(nameof(ProposedSpanMore.RefusedCustomComparerIndexOf), "a comparer that is not that of .NET")]
    public void Unsupported_span_and_memory_shapes_are_refused(string method, string? expectedConstruct = null)
    {
        using CodeLibrary library = CodeLibrary.Beside(Here);
        CilMethod found = Assert.Single(CodeModels.Find(library.Open(Here), $"{typeof(ProposedSpanMore).FullName}.{method}"));
        NotModeledException problem = Assert.Throws<NotModeledException>(() => new CodeModels().Add(found));
        if (expectedConstruct is not null) Assert.Equal(expectedConstruct, problem.Construct);
    }

    [Fact]
    public void True_claims_are_proved_and_wrong_claims_are_refused()
    {
        string host = typeof(ProposedSpanMore).FullName!;
        Assert.Equal(CheckExport.ExitAccepted, ProposeTests.Propose($"{host}.{nameof(ProposedSpanMore.FillSetsEveryElement)}").Exit);
        Assert.Equal(CheckExport.ExitAccepted, ProposeTests.Propose($"{host}.{nameof(ProposedSpanMore.CopyPreservesTail)}").Exit);
        Assert.Equal(CheckExport.ExitAccepted, ProposeTests.Propose($"{host}.{nameof(ProposedSpanMore.NullStringAsSpanIsEmpty)}").Exit);
        Assert.Equal(CheckExport.ExitAccepted, ProposeTests.Propose($"{host}.{nameof(ProposedSpanMore.IndexOfFindsFirst)}").Exit);
        Assert.Equal(CheckExport.ExitAccepted, ProposeTests.Propose($"{host}.{nameof(ProposedSpanMore.MemoryWriteSeenInArray)}").Exit);

        (int copyExit, string copyText) = ProposeTests.Propose($"{host}.{nameof(ProposedSpanMore.WrongCopyWithoutLengthCheck)}");
        Assert.Equal(CheckExport.ExitRejected, copyExit);
        Assert.Contains("throws System.ArgumentException", copyText, StringComparison.Ordinal);

        (int idxExit, string idxText) = ProposeTests.Propose($"{host}.{nameof(ProposedSpanMore.WrongIndexOfReturnsLast)}");
        Assert.Equal(CheckExport.ExitRejected, idxExit);
        Assert.Contains("NO:", idxText, StringComparison.Ordinal);

        (int nullExit, string nullText) = ProposeTests.Propose($"{host}.{nameof(ProposedSpanMore.WrongNullStringCopyTo)}");
        Assert.Equal(CheckExport.ExitRejected, nullExit);
        Assert.Contains("throws System.NullReferenceException", nullText, StringComparison.Ordinal);
    }
}
