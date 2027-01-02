// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Buffers.Binary;
using System.Linq;
using System.Reflection;
using Diesis.Cli;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>Methods exercising <see cref="BinaryPrimitives"/>. They are read in their compiled form.</summary>
internal static class ProposedBinaryPrimitives
{
    public static sbyte ReverseSByte(sbyte x) => BinaryPrimitives.ReverseEndianness(x);
    public static byte ReverseByte(byte x) => BinaryPrimitives.ReverseEndianness(x);
    public static short ReverseInt16(short x) => BinaryPrimitives.ReverseEndianness(x);
    public static ushort ReverseUInt16(ushort x) => BinaryPrimitives.ReverseEndianness(x);
    public static int ReverseInt32(int x) => BinaryPrimitives.ReverseEndianness(x);
    public static uint ReverseUInt32(uint x) => BinaryPrimitives.ReverseEndianness(x);
    public static long ReverseInt64(long x) => BinaryPrimitives.ReverseEndianness(x);
    public static ulong ReverseUInt64(ulong x) => BinaryPrimitives.ReverseEndianness(x);
    public static Int128 ReverseInt128(Int128 x) => BinaryPrimitives.ReverseEndianness(x);
    public static UInt128 ReverseUInt128(UInt128 x) => BinaryPrimitives.ReverseEndianness(x);
    public static uint ReverseLiteral() => BinaryPrimitives.ReverseEndianness(0x01020304u);

    public static short ReadI16LE(byte[] data) => BinaryPrimitives.ReadInt16LittleEndian(data);
    public static short ReadI16BE(byte[] data) => BinaryPrimitives.ReadInt16BigEndian(data);
    public static ushort ReadU16LE(byte[] data) => BinaryPrimitives.ReadUInt16LittleEndian(data);
    public static ushort ReadU16BE(byte[] data) => BinaryPrimitives.ReadUInt16BigEndian(data);
    public static int ReadI32LE(byte[] data) => BinaryPrimitives.ReadInt32LittleEndian(data);
    public static int ReadI32BE(byte[] data) => BinaryPrimitives.ReadInt32BigEndian(data);
    public static uint ReadU32LE(byte[] data) => BinaryPrimitives.ReadUInt32LittleEndian(data);
    public static uint ReadU32BE(byte[] data) => BinaryPrimitives.ReadUInt32BigEndian(data);
    public static long ReadI64LE(byte[] data) => BinaryPrimitives.ReadInt64LittleEndian(data);
    public static long ReadI64BE(byte[] data) => BinaryPrimitives.ReadInt64BigEndian(data);
    public static ulong ReadU64LE(byte[] data) => BinaryPrimitives.ReadUInt64LittleEndian(data);
    public static ulong ReadU64BE(byte[] data) => BinaryPrimitives.ReadUInt64BigEndian(data);
    public static Int128 ReadI128LE(byte[] data) => BinaryPrimitives.ReadInt128LittleEndian(data);
    public static Int128 ReadI128BE(byte[] data) => BinaryPrimitives.ReadInt128BigEndian(data);
    public static UInt128 ReadU128LE(byte[] data) => BinaryPrimitives.ReadUInt128LittleEndian(data);
    public static UInt128 ReadU128BE(byte[] data) => BinaryPrimitives.ReadUInt128BigEndian(data);

    public static int ReadSlicedBE(byte[] data, int offset) => BinaryPrimitives.ReadInt32BigEndian(data.AsSpan(offset));

    public static int TryReadAll16(byte[] data, bool bigEndian)
    {
        bool okS = bigEndian ? BinaryPrimitives.TryReadInt16BigEndian(data, out short s) : BinaryPrimitives.TryReadInt16LittleEndian(data, out s);
        bool okU = bigEndian ? BinaryPrimitives.TryReadUInt16BigEndian(data, out ushort u) : BinaryPrimitives.TryReadUInt16LittleEndian(data, out u);
        return (okS ? 1 : 0) + (okU ? 2 : 0) + s * 4 + u * 8;
    }

    public static ulong TryReadAll32And64(byte[] data, bool bigEndian, out int outI32, out long outI64)
    {
        bool ok1 = bigEndian ? BinaryPrimitives.TryReadInt32BigEndian(data, out outI32) : BinaryPrimitives.TryReadInt32LittleEndian(data, out outI32);
        bool ok2 = bigEndian ? BinaryPrimitives.TryReadUInt32BigEndian(data, out uint u32) : BinaryPrimitives.TryReadUInt32LittleEndian(data, out u32);
        bool ok3 = bigEndian ? BinaryPrimitives.TryReadInt64BigEndian(data, out outI64) : BinaryPrimitives.TryReadInt64LittleEndian(data, out outI64);
        bool ok4 = bigEndian ? BinaryPrimitives.TryReadUInt64BigEndian(data, out ulong u64) : BinaryPrimitives.TryReadUInt64LittleEndian(data, out u64);
        return (ok1 ? 1ul : 0ul) ^ (ok2 ? (ulong)u32 : 0ul) ^ (ok3 ? 4ul : 0ul) ^ (ok4 ? u64 : 0ul);
    }

    public static UInt128 TryReadAll128(byte[] data, bool bigEndian, out Int128 outI128)
    {
        bool ok1 = bigEndian ? BinaryPrimitives.TryReadInt128BigEndian(data, out outI128) : BinaryPrimitives.TryReadInt128LittleEndian(data, out outI128);
        bool ok2 = bigEndian ? BinaryPrimitives.TryReadUInt128BigEndian(data, out UInt128 u128) : BinaryPrimitives.TryReadUInt128LittleEndian(data, out u128);
        return (ok1 ? UInt128.One : UInt128.Zero) ^ (ok2 ? u128 : UInt128.Zero);
    }

    public static bool TryReadSliced(byte[] data, int offset, out ushort value)
        => BinaryPrimitives.TryReadUInt16BigEndian(data.AsSpan(offset), out value);

    public static byte[] WriteI16(byte[] dst, short v, bool bigEndian)
    {
        if (bigEndian) BinaryPrimitives.WriteInt16BigEndian(dst, v);
        else BinaryPrimitives.WriteInt16LittleEndian(dst, v);
        return dst;
    }

    public static byte[] WriteU16(byte[] dst, ushort v, bool bigEndian)
    {
        if (bigEndian) BinaryPrimitives.WriteUInt16BigEndian(dst, v);
        else BinaryPrimitives.WriteUInt16LittleEndian(dst, v);
        return dst;
    }

    public static byte[] WriteI32(byte[] dst, int v, bool bigEndian)
    {
        if (bigEndian) BinaryPrimitives.WriteInt32BigEndian(dst, v);
        else BinaryPrimitives.WriteInt32LittleEndian(dst, v);
        return dst;
    }

    public static byte[] WriteU32(byte[] dst, uint v, bool bigEndian)
    {
        if (bigEndian) BinaryPrimitives.WriteUInt32BigEndian(dst, v);
        else BinaryPrimitives.WriteUInt32LittleEndian(dst, v);
        return dst;
    }

    public static byte[] WriteI64(byte[] dst, long v, bool bigEndian)
    {
        if (bigEndian) BinaryPrimitives.WriteInt64BigEndian(dst, v);
        else BinaryPrimitives.WriteInt64LittleEndian(dst, v);
        return dst;
    }

    public static byte[] WriteU64(byte[] dst, ulong v, bool bigEndian)
    {
        if (bigEndian) BinaryPrimitives.WriteUInt64BigEndian(dst, v);
        else BinaryPrimitives.WriteUInt64LittleEndian(dst, v);
        return dst;
    }

    public static byte[] WriteI128(byte[] dst, Int128 v, bool bigEndian)
    {
        if (bigEndian) BinaryPrimitives.WriteInt128BigEndian(dst, v);
        else BinaryPrimitives.WriteInt128LittleEndian(dst, v);
        return dst;
    }

    public static byte[] WriteU128(byte[] dst, UInt128 v, bool bigEndian)
    {
        if (bigEndian) BinaryPrimitives.WriteUInt128BigEndian(dst, v);
        else BinaryPrimitives.WriteUInt128LittleEndian(dst, v);
        return dst;
    }

    public static bool TryWriteI16(byte[] dst, short v, bool bigEndian)
        => bigEndian ? BinaryPrimitives.TryWriteInt16BigEndian(dst, v) : BinaryPrimitives.TryWriteInt16LittleEndian(dst, v);

    public static bool TryWriteU16(byte[] dst, ushort v, bool bigEndian)
        => bigEndian ? BinaryPrimitives.TryWriteUInt16BigEndian(dst, v) : BinaryPrimitives.TryWriteUInt16LittleEndian(dst, v);

    public static bool TryWriteI32(byte[] dst, int v, bool bigEndian)
        => bigEndian ? BinaryPrimitives.TryWriteInt32BigEndian(dst, v) : BinaryPrimitives.TryWriteInt32LittleEndian(dst, v);

    public static bool TryWriteU32(byte[] dst, uint v, bool bigEndian)
        => bigEndian ? BinaryPrimitives.TryWriteUInt32BigEndian(dst, v) : BinaryPrimitives.TryWriteUInt32LittleEndian(dst, v);

    public static bool TryWriteI64(byte[] dst, long v, bool bigEndian)
        => bigEndian ? BinaryPrimitives.TryWriteInt64BigEndian(dst, v) : BinaryPrimitives.TryWriteInt64LittleEndian(dst, v);

    public static bool TryWriteU64(byte[] dst, ulong v, bool bigEndian)
        => bigEndian ? BinaryPrimitives.TryWriteUInt64BigEndian(dst, v) : BinaryPrimitives.TryWriteUInt64LittleEndian(dst, v);

    public static bool TryWriteI128(byte[] dst, Int128 v, bool bigEndian)
        => bigEndian ? BinaryPrimitives.TryWriteInt128BigEndian(dst, v) : BinaryPrimitives.TryWriteInt128LittleEndian(dst, v);

    public static bool TryWriteU128(byte[] dst, UInt128 v, bool bigEndian)
        => bigEndian ? BinaryPrimitives.TryWriteUInt128BigEndian(dst, v) : BinaryPrimitives.TryWriteUInt128LittleEndian(dst, v);

    // ---- claims for --propose ------------------------------------------------------------

    public static bool ReverseInvolution16(short x) => BinaryPrimitives.ReverseEndianness(BinaryPrimitives.ReverseEndianness(x)) == x;

    public static bool ReverseInvolution32(int x) => BinaryPrimitives.ReverseEndianness(BinaryPrimitives.ReverseEndianness(x)) == x;

    public static bool ReverseInvolution64(ulong x) => BinaryPrimitives.ReverseEndianness(BinaryPrimitives.ReverseEndianness(x)) == x;

    public static bool ReverseInvolution128(Int128 x) => BinaryPrimitives.ReverseEndianness(BinaryPrimitives.ReverseEndianness(x)) == x;

    public static bool RoundTripBigEndian32(int x)
    {
        Span<byte> buf = stackalloc byte[4];
        BinaryPrimitives.WriteInt32BigEndian(buf, x);
        return BinaryPrimitives.ReadInt32BigEndian(buf) == x;
    }

    public static bool LittleVsBigIsReverse32(uint x)
    {
        Span<byte> buf = stackalloc byte[4];
        BinaryPrimitives.WriteUInt32LittleEndian(buf, x);
        return BinaryPrimitives.ReadUInt32BigEndian(buf) == BinaryPrimitives.ReverseEndianness(x);
    }

    public static bool ShortTryWriteLeavesBufferAlone(byte a, byte b, byte c, int x)
    {
        Span<byte> buf = stackalloc byte[3];
        buf[0] = a;
        buf[1] = b;
        buf[2] = c;
        bool wrote = BinaryPrimitives.TryWriteInt32BigEndian(buf, x);
        return !wrote && buf[0] == a && buf[1] == b && buf[2] == c;
    }

    /// <summary>Wrong: little-endian and big-endian differ when bytes are not palindromic.</summary>
    public static bool WrongSameEndian(byte[] data)
        => data.Length < 4 || BinaryPrimitives.ReadInt32LittleEndian(data) == BinaryPrimitives.ReadInt32BigEndian(data);

    /// <summary>Wrong: missing length guard throws ArgumentOutOfRangeException on short input.</summary>
    public static bool WrongMissingGuard(byte[] data)
        => BinaryPrimitives.ReadUInt32BigEndian(data) == BinaryPrimitives.ReadUInt32BigEndian(data);

    /// <summary>Wrong: ReverseEndianness is not the identity on 16-bit integers.</summary>
    public static bool WrongReverseIsIdentity(ushort x) => BinaryPrimitives.ReverseEndianness(x) == x;

    // ---- refused neighbours --------------------------------------------------------------

    public static nint RefusedNInt(nint x) => BinaryPrimitives.ReverseEndianness(x);

    public static nuint RefusedNUInt(nuint x) => BinaryPrimitives.ReverseEndianness(x);

    public static void RefusedReverseSpan(ReadOnlySpan<int> src, Span<int> dst) => BinaryPrimitives.ReverseEndianness(src, dst);

    public static double RefusedReadDouble(byte[] data) => BinaryPrimitives.ReadDoubleLittleEndian(data);

    public static float RefusedReadSingle(byte[] data) => BinaryPrimitives.ReadSingleBigEndian(data);

    public static Half RefusedReadHalf(byte[] data) => BinaryPrimitives.ReadHalfLittleEndian(data);

    public static bool RefusedTryReadDouble(byte[] data, out double value) => BinaryPrimitives.TryReadDoubleBigEndian(data, out value);

    public static void RefusedWriteDouble(byte[] data, double value) => BinaryPrimitives.WriteDoubleLittleEndian(data, value);

    public static bool RefusedTryWriteSingle(byte[] data, float value) => BinaryPrimitives.TryWriteSingleBigEndian(data, value);

    public static void WriteSlice(byte[] data, int value) => BinaryPrimitives.WriteInt32BigEndian(data.AsSpan(1), value);

    public static int RefusedAliasedWrite(Span<byte> dst, ReadOnlySpan<byte> src)
    {
        BinaryPrimitives.WriteInt32BigEndian(dst, 1);
        return src.Length > 0 ? src[0] : 0;
    }
}

/// <summary>Tests for <see cref="BinaryPrimitives"/>: agreement with .NET across widths and lengths, refused neighbours, and proof checks.</summary>
public class BinaryPrimitivesTests
{
    private static readonly string Here = typeof(ProposedBinaryPrimitives).Assembly.Location;

    private static void CheckAgrees(string method, object[][] cases, int expectedThrows = 0, bool asksForDifferentPlaces = false)
    {
        string name = $"{typeof(ProposedBinaryPrimitives).FullName}.{method}";
        CodeModels models = asksForDifferentPlaces ? CompiledCodeTests.ModelsWithConditionsOf(Here, name) : CompiledCodeTests.ModelsOf(Here, name);
        var runner = new ModelRunner(models);
        MethodModel model = models.Methods.Single(m => m.Model.Method.Name == method).Model;
        Assert.Equal(asksForDifferentPlaces, model.HasConditions);
        MethodBase compiled = typeof(ProposedBinaryPrimitives).GetMethod(method)!;
        int thrown = 0;
        foreach (object[] rawInput in cases)
        {
            object[] input = [.. rawInput.Select(static x => x is byte[] bytes ? (object)bytes.ToArray() : x)];
            (ModelValue[] given, ModelValue? result, string? exception) = CompiledCodeSupport.RunCompiled(model, compiled, input, static place => Assert.Fail(place));
            Assert.True(runner.Agrees(model, given, result, exception, out string ends), $"{method}: model {ends}, dotnet {exception ?? "returns"}");
            if (exception is not null) thrown++;
        }
        Assert.Equal(expectedThrows, thrown);
    }

    private static byte[][] SampleBuffers()
        => [.. ((int[])[0, 1, 2, 3, 4, 7, 8, 9, 15, 16, 17]).Select(static len => Enumerable.Range(0, len).Select(static i => (byte)(0x81 + i * 17)).ToArray())];

    [Fact]
    public void ReverseEndianness_agrees_with_dotnet_on_every_integer_width()
    {
        CheckAgrees(nameof(ProposedBinaryPrimitives.ReverseSByte), [.. ((sbyte[])[sbyte.MinValue, -1, 0, 1, 0x5A, sbyte.MaxValue]).Select(static x => new object[] { x })]);
        CheckAgrees(nameof(ProposedBinaryPrimitives.ReverseByte), [.. ((byte[])[0, 1, 0x7F, 0x80, 0xA5, byte.MaxValue]).Select(static x => new object[] { x })]);
        CheckAgrees(nameof(ProposedBinaryPrimitives.ReverseInt16), [.. ((short[])[short.MinValue, -1, 0, 1, 0x0080, 0x0102, 0x7F80, short.MaxValue]).Select(static x => new object[] { x })]);
        CheckAgrees(nameof(ProposedBinaryPrimitives.ReverseUInt16), [.. ((ushort[])[0, 1, 0x0080, 0x0102, 0x8000, 0xFFFE, ushort.MaxValue]).Select(static x => new object[] { x })]);
        CheckAgrees(nameof(ProposedBinaryPrimitives.ReverseInt32), [.. ((int[])[int.MinValue, -1, 0, 1, 0x01020304, unchecked((int)0x8090A0B0), int.MaxValue]).Select(static x => new object[] { x })]);
        CheckAgrees(nameof(ProposedBinaryPrimitives.ReverseUInt32), [.. ((uint[])[0u, 1u, 0x01020304u, 0x8090A0B0u, uint.MaxValue]).Select(static x => new object[] { x })]);
        CheckAgrees(nameof(ProposedBinaryPrimitives.ReverseInt64), [.. ((long[])[long.MinValue, -1L, 0L, 1L, 0x0102030405060708L, unchecked((long)0x8090A0B0C0D0E0F0UL), long.MaxValue]).Select(static x => new object[] { x })]);
        CheckAgrees(nameof(ProposedBinaryPrimitives.ReverseUInt64), [.. ((ulong[])[0ul, 1ul, 0x0102030405060708ul, 0x8090A0B0C0D0E0F0ul, ulong.MaxValue]).Select(static x => new object[] { x })]);
        CheckAgrees(nameof(ProposedBinaryPrimitives.ReverseInt128), [.. ((Int128[])[Int128.MinValue, -1, 0, 1, new Int128(0x0102030405060708ul, 0x090A0B0C0D0E0F10ul), Int128.MaxValue]).Select(static x => new object[] { x })]);
        CheckAgrees(nameof(ProposedBinaryPrimitives.ReverseUInt128), [.. ((UInt128[])[UInt128.Zero, UInt128.One, new UInt128(0x0102030405060708ul, 0x090A0B0C0D0E0F10ul), new UInt128(0x8090A0B0C0D0E0F0ul, 0x1122334455667788ul), UInt128.MaxValue]).Select(static x => new object[] { x })]);
        CheckAgrees(nameof(ProposedBinaryPrimitives.ReverseLiteral), [[]]);
    }

    [Theory]
    [InlineData(nameof(ProposedBinaryPrimitives.ReadI16LE), 2)]
    [InlineData(nameof(ProposedBinaryPrimitives.ReadI16BE), 2)]
    [InlineData(nameof(ProposedBinaryPrimitives.ReadU16LE), 2)]
    [InlineData(nameof(ProposedBinaryPrimitives.ReadU16BE), 2)]
    [InlineData(nameof(ProposedBinaryPrimitives.ReadI32LE), 4)]
    [InlineData(nameof(ProposedBinaryPrimitives.ReadI32BE), 4)]
    [InlineData(nameof(ProposedBinaryPrimitives.ReadU32LE), 4)]
    [InlineData(nameof(ProposedBinaryPrimitives.ReadU32BE), 4)]
    [InlineData(nameof(ProposedBinaryPrimitives.ReadI64LE), 8)]
    [InlineData(nameof(ProposedBinaryPrimitives.ReadI64BE), 8)]
    [InlineData(nameof(ProposedBinaryPrimitives.ReadU64LE), 8)]
    [InlineData(nameof(ProposedBinaryPrimitives.ReadU64BE), 8)]
    [InlineData(nameof(ProposedBinaryPrimitives.ReadI128LE), 16)]
    [InlineData(nameof(ProposedBinaryPrimitives.ReadI128BE), 16)]
    [InlineData(nameof(ProposedBinaryPrimitives.ReadU128LE), 16)]
    [InlineData(nameof(ProposedBinaryPrimitives.ReadU128BE), 16)]
    public void Read_agrees_with_dotnet_including_short_span_exceptions(string method, int needBytes)
    {
        byte[][] buffers = SampleBuffers();
        int expectedThrows = buffers.Count(b => b.Length < needBytes);
        CheckAgrees(method, [.. buffers.Select(static b => new object[] { b })], expectedThrows);
    }

    [Fact]
    public void TryRead_and_sliced_reads_agree_with_dotnet()
    {
        byte[][] buffers = SampleBuffers();
        object[][] boolBuffers = [.. buffers.SelectMany(static b => new object[][] { [b, false], [b, true] })];
        CheckAgrees(nameof(ProposedBinaryPrimitives.TryReadAll16), boolBuffers);
        CheckAgrees(nameof(ProposedBinaryPrimitives.TryReadAll32And64), boolBuffers, asksForDifferentPlaces: true);
        CheckAgrees(nameof(ProposedBinaryPrimitives.TryReadAll128), boolBuffers, asksForDifferentPlaces: true);

        byte[] eight = [0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77, 0x88];
        int[] offsets = [-1, 0, 1, 4, 5, 7, 8, 9];
        CheckAgrees(nameof(ProposedBinaryPrimitives.ReadSlicedBE), [.. offsets.Select(o => new object[] { eight, o })], expectedThrows: 5);
        CheckAgrees(nameof(ProposedBinaryPrimitives.TryReadSliced), [.. offsets.Select(o => new object[] { eight, o })], expectedThrows: 2, asksForDifferentPlaces: true);
    }

    [Fact]
    public void Write_and_TryWrite_agree_with_dotnet_across_widths_and_lengths()
    {
        byte[][] buffers = SampleBuffers();
        CheckWrite(nameof(ProposedBinaryPrimitives.WriteI16), nameof(ProposedBinaryPrimitives.TryWriteI16), (short)-0x1234, 2);
        CheckWrite(nameof(ProposedBinaryPrimitives.WriteU16), nameof(ProposedBinaryPrimitives.TryWriteU16), (ushort)0xABCD, 2);
        CheckWrite(nameof(ProposedBinaryPrimitives.WriteI32), nameof(ProposedBinaryPrimitives.TryWriteI32), unchecked((int)0x8192A3B4), 4);
        CheckWrite(nameof(ProposedBinaryPrimitives.WriteU32), nameof(ProposedBinaryPrimitives.TryWriteU32), 0x11223344u, 4);
        CheckWrite(nameof(ProposedBinaryPrimitives.WriteI64), nameof(ProposedBinaryPrimitives.TryWriteI64), unchecked((long)0x8182838485868788UL), 8);
        CheckWrite(nameof(ProposedBinaryPrimitives.WriteU64), nameof(ProposedBinaryPrimitives.TryWriteU64), 0x0102030405060708ul, 8);
        CheckWrite(nameof(ProposedBinaryPrimitives.WriteI128), nameof(ProposedBinaryPrimitives.TryWriteI128), new Int128(0x8182838485868788ul, 0x090A0B0C0D0E0F10ul), 16);
        CheckWrite(nameof(ProposedBinaryPrimitives.WriteU128), nameof(ProposedBinaryPrimitives.TryWriteU128), new UInt128(0x0102030405060708ul, 0x9192939495969798ul), 16);

        CheckAgrees(nameof(ProposedBinaryPrimitives.WriteSlice), [.. buffers.Select(static b => new object[] { b, 0x01020384 })], expectedThrows: buffers.Count(static b => b.Length < 5));

        void CheckWrite(string writeMethod, string tryWriteMethod, object value, int needBytes)
        {
            object[][] cases = [.. buffers.SelectMany(b => new object[][] { [b, value, false], [b, value, true] })];
            int expectedThrows = buffers.Count(b => b.Length < needBytes) * 2;
            CheckAgrees(writeMethod, cases, expectedThrows);
            CheckAgrees(tryWriteMethod, cases, expectedThrows: 0);
        }
    }

    [Theory]
    [InlineData(nameof(ProposedBinaryPrimitives.RefusedNInt))]
    [InlineData(nameof(ProposedBinaryPrimitives.RefusedNUInt))]
    [InlineData(nameof(ProposedBinaryPrimitives.RefusedReverseSpan))]
    [InlineData(nameof(ProposedBinaryPrimitives.RefusedReadDouble))]
    [InlineData(nameof(ProposedBinaryPrimitives.RefusedReadSingle))]
    [InlineData(nameof(ProposedBinaryPrimitives.RefusedReadHalf))]
    [InlineData(nameof(ProposedBinaryPrimitives.RefusedTryReadDouble))]
    [InlineData(nameof(ProposedBinaryPrimitives.RefusedWriteDouble))]
    [InlineData(nameof(ProposedBinaryPrimitives.RefusedTryWriteSingle))]
    [InlineData(nameof(ProposedBinaryPrimitives.RefusedAliasedWrite), "two references that may be to one place")]
    public void Unsupported_BinaryPrimitives_shapes_are_refused(string method, string? expectedConstruct = null)
    {
        using CodeLibrary library = CodeLibrary.Beside(Here);
        CilMethod found = Assert.Single(CodeModels.Find(library.Open(Here), $"{typeof(ProposedBinaryPrimitives).FullName}.{method}"));
        NotModeledException problem = Assert.Throws<NotModeledException>(() => new CodeModels().Add(found));
        if (expectedConstruct is not null) Assert.Equal(expectedConstruct, problem.Construct);
    }

    [Fact]
    public void True_claims_are_proved_and_wrong_claims_are_refused()
    {
        string host = typeof(ProposedBinaryPrimitives).FullName!;
        Assert.Equal(CheckExport.ExitAccepted, ProposeTests.Propose($"{host}.{nameof(ProposedBinaryPrimitives.ReverseInvolution16)}").Exit);
        Assert.Equal(CheckExport.ExitAccepted, ProposeTests.Propose($"{host}.{nameof(ProposedBinaryPrimitives.ReverseInvolution32)}").Exit);
        Assert.Equal(CheckExport.ExitAccepted, ProposeTests.Propose($"{host}.{nameof(ProposedBinaryPrimitives.ReverseInvolution64)}").Exit);
        Assert.Equal(CheckExport.ExitAccepted, ProposeTests.Propose($"{host}.{nameof(ProposedBinaryPrimitives.ReverseInvolution128)}").Exit);
        Assert.Equal(CheckExport.ExitAccepted, ProposeTests.Propose($"{host}.{nameof(ProposedBinaryPrimitives.RoundTripBigEndian32)}").Exit);
        Assert.Equal(CheckExport.ExitAccepted, ProposeTests.Propose($"{host}.{nameof(ProposedBinaryPrimitives.LittleVsBigIsReverse32)}").Exit);
        Assert.Equal(CheckExport.ExitAccepted, ProposeTests.Propose($"{host}.{nameof(ProposedBinaryPrimitives.ShortTryWriteLeavesBufferAlone)}").Exit);

        (int endianExit, string endianText) = ProposeTests.Propose($"{host}.{nameof(ProposedBinaryPrimitives.WrongSameEndian)}");
        Assert.Equal(CheckExport.ExitRejected, endianExit);
        Assert.Contains("NO:", endianText, StringComparison.Ordinal);

        (int guardExit, string guardText) = ProposeTests.Propose($"{host}.{nameof(ProposedBinaryPrimitives.WrongMissingGuard)}");
        Assert.Equal(CheckExport.ExitRejected, guardExit);
        Assert.Contains("throws System.ArgumentOutOfRangeException", guardText, StringComparison.Ordinal);

        (int idExit, string idText) = ProposeTests.Propose($"{host}.{nameof(ProposedBinaryPrimitives.WrongReverseIsIdentity)}");
        Assert.Equal(CheckExport.ExitRejected, idExit);
        Assert.Contains("NO:", idText, StringComparison.Ordinal);
    }
}
