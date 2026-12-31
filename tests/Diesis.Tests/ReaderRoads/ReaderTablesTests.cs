// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Globalization;
using System.Linq;
using System.Reflection;
using System.Runtime.CompilerServices;
using System.Runtime.InteropServices;
using System.Runtime.Intrinsics;
using System.Text;
using Diesis.Load;
using Xunit;

namespace Diesis.Tests.ReaderRoads;

/// <summary>
/// The parts of the reader's fast ways that look at several bytes at once: which bytes they let through and what they
/// make of them, over all cases where there are few of them, and every entry of the tables they choose from.
/// </summary>
public sealed class ReaderTablesTests
{
    private const BindingFlags Hidden = BindingFlags.NonPublic | BindingFlags.Static;

    [UnsafeAccessor(UnsafeAccessorKind.StaticMethod, Name = "TakeDigits")]
    private static extern bool TakeDigits(ExportReader? reader, ref byte at, out ulong digits, out int bits);

    [UnsafeAccessor(UnsafeAccessorKind.StaticMethod, Name = "DigitsValue")]
    private static extern uint DigitsValue(ExportReader? reader, ulong digits);

    [UnsafeAccessor(UnsafeAccessorKind.StaticMethod, Name = "NonDigits")]
    private static extern ulong NonDigits(ExportReader? reader, ReadOnlySpan<byte> fields);

    [UnsafeAccessor(UnsafeAccessorKind.StaticMethod, Name = "NonDigitsUnsafe")]
    private static extern ulong NonDigitsInPlace(ExportReader? reader, ref byte fields);

    [UnsafeAccessor(UnsafeAccessorKind.StaticMethod, Name = "PlainTextLength")]
    private static extern int PlainTextLength(ExportReader? reader, ReadOnlySpan<byte> line, int start);

    [UnsafeAccessor(UnsafeAccessorKind.StaticMethod, Name = "PlainTextLengthUnsafe")]
    private static extern int PlainTextLengthInPlace(ExportReader? reader, ref byte line, int start);

    [UnsafeAccessor(UnsafeAccessorKind.StaticMethod, Name = "LeanIndexUnsafe")]
    private static extern uint LeanIndexInPlace(ExportReader? reader, ref byte line, int start, int count);

    [Fact]
    public void Only_digits_are_taken_for_digits()
    {
        if (!ProcessorParts.ReaderByBlocks) return;
        var text = new byte[48];
        foreach (byte fill in "09\0\u007f"u8)
        {
            for (int i = 0; i < text.Length; i++)
            {
                for (int value = 0; value < 256; value++)
                {
                    Array.Fill(text, fill);
                    text[i] = (byte)value;
                    ulong expected = 0;
                    for (int k = 0; k < text.Length; k++)
                        if (text[k] is < (byte)'0' or > (byte)'9') expected |= 1UL << k;
                    if (NonDigits(null, text) != expected || NonDigitsInPlace(null, ref text[0]) != expected) Assert.Fail($"byte {value} at {i}");
                }
            }
        }
    }

    [Fact]
    public void The_text_of_a_name_ends_at_the_first_byte_that_does_not_stand_for_itself()
    {
        if (!ProcessorParts.ReaderByBlocks) return;
        var text = new byte[160];
        for (int start = 24; start < 57; start += 4)
        {
            int last = start + (128 - start) / 32 * 32;
            for (int i = start; i < 128; i++)
            {
                for (int value = 0; value < 256; value++)
                {
                    Array.Fill(text, (byte)'x');
                    text[i] = (byte)value;
                    int expected = value is < 0x20 or >= 0x7F or '"' or '\\' && i < last ? i - start : -1;
                    if (PlainTextLength(null, text, start) != expected || PlainTextLengthInPlace(null, ref text[0], start) != expected)
                        Assert.Fail($"byte {value} at {i} of a text from {start}");
                }
            }
        }
    }

    [Fact]
    public void A_number_ends_at_the_first_byte_that_is_no_digit()
    {
        var text = new byte[8];
        byte[] behind = [0, (byte)'"', (byte)'0', (byte)'5', (byte)'9', (byte)':', 0x7F, 0xC9, 0xCA, 0xFF];
        foreach (string lead in (string[])["00", "01", "09", "10", "19", "50", "90", "99"])
        {
            for (int count = 0; count <= 8; count++)
            {
                for (int end = 0; end < 256; end++)
                {
                    if (end is >= '0' and <= '9' && count < 8) continue;
                    foreach (byte next in behind)
                    {
                        foreach (byte rest in behind)
                        {
                            for (int i = 0; i < 8; i++)
                                text[i] = i < count ? (byte)lead[i == 0 ? 0 : 1] : i == count ? (byte)end : i == count + 1 ? next : rest;
                            bool taken = TakeDigits(null, ref text[0], out ulong digits, out int bits);
                            ulong expected = 0;
                            for (int i = 0; i < count; i++) expected |= (ulong)(text[i] - '0') << 8 * (8 - count + i);
                            if (bits != 8 * count || taken != (count == 1 || (count > 1 && lead[0] != '0')) || (count > 0 && digits != expected))
                                Assert.Fail($"{Convert.ToHexString(text)}: {taken}, {bits} bits, {digits:x}");
                        }
                    }
                }
            }
        }
    }

    [Fact]
    public void Numbers_have_their_value_in_every_place()
    {
        if (!ProcessorParts.ReaderByBlocks) return;
        Span<byte> text = stackalloc byte[24];
        // Every number of one to five digits, and of the longer ones those a prime step apart, with the first and the last.
        for (int width = 1, from = 0, to = 10; width <= 8; width++, from = to, to *= 10)
        {
            text.Fill((byte)'7');
            ulong mask = 0x0F0F0F0F0F0F0F0FUL << (8 - width) * 8;
            for (int step = width <= 5 ? 1 : (to - from) / 200_000 | 1, v = from; v < to; v = v < to - 1 ? Math.Min(v + step, to - 1) : to)
            {
                for (int i = 15, rest = v; i >= 16 - width; i--, rest /= 10) text[i] = (byte)('0' + rest % 10);
                ulong word = MemoryMarshal.Read<ulong>(text[8..]) & mask;
                uint value = (uint)v;
                var first = ExportReader.LeanIndex3(word, 0, 0);
                var second = ExportReader.LeanIndex3(0, word, 0);
                var third = ExportReader.LeanIndex3(0, 0, word);
                if (ExportReader.LeanIndex(text, 16 - width, width) != value
                    || LeanIndexInPlace(null, ref text[0], 16 - width, width) != value
                    || DigitsValue(null, word) != value
                    || ExportReader.LeanIndex2(word, 0) != value
                    || ExportReader.LeanIndex2(0, word) != (ulong)value << 32
                    || (first.A, first.B, first.C) != (value, 0u, 0u)
                    || (second.A, second.B, second.C) != (0u, value, 0u)
                    || (third.A, third.B, third.C) != (0u, 0u, value))
                {
                    Assert.Fail($"{v}");
                }
            }
        }
    }

    // Every index below 20,000, and for the longer ones the first ten thousand of each length and some with other digits
    // before them: neither a step nor a carry reaches a digit before the last four.
    public static TheoryData<int> FirstIndexes => [0, 10_000, 90_000, 100_000, 980_000, 1_000_000, 9_990_000, 10_000_000, 99_990_000, 100_000_000, 390_000_000, 999_980_000];

    [Theory]
    [MemberData(nameof(FirstIndexes))]
    public void The_end_of_a_line_is_that_of_the_next_index(int from)
    {
        object state = Call("MakeAppTail", from);
        Vector256<byte> expected = Field(state, "Expected"), step = Field(state, "Step");
        int length = Digits(from);
        for (int v = from; ;)
        {
            string text = $"}},\"ie\":{v}}}\n";
            Assert.Equal(text, Compared(expected, Field(state, "Mask")));
            Assert.Equal(text + "{\"app\":{\"arg\":", Compared(expected, Field(state, "Wide")));
            if (++v == from + 10_000) return;
            // These are the steps of the loop that reads a run.
            if (v % 10 != 0) expected += step;
            else if (v % 100 != 0 && length >= 2) expected += Field(state, "Carry10");
            else if (v % 1000 != 0 && length >= 3) expected += Field(state, "Carry100");
            else if (v % 10_000 != 0 && length >= 4) expected += Field(state, "Carry1000");
            else
            {
                state = Call("MakeAppTail", v);
                (length, expected, step) = (Digits(v), Field(state, "Expected"), Field(state, "Step"));
            }
        }
    }

    [Theory]
    [MemberData(nameof(FirstIndexes))]
    public void The_beginning_of_a_name_is_that_of_the_next_index(int from)
    {
        if (from >= 100_000_000) return;
        object state = Head(from);
        Vector256<byte> expected = Field(state, "Expected");
        for (int v = from; ;)
        {
            Assert.Equal($"{{\"in\":{v},\"str\":{{\"pre\":", Compared(expected, Field(state, "Mask")));
            Assert.Equal($"{{\"in\":{v},\"num\":{{\"i\":", Compared(expected ^ Field(state, "Num"), Field(state, "NumMask")));
            if (++v == from + 10_000) return;
            expected += Field(state, "Step");
            if (v % 10 != 0) continue;
            if (v % 100 != 0 && Digits(v) == Digits(v - 1)) expected += Field(state, "Tens");
            else if (v % 1000 != 0 && Digits(v) == Digits(v - 1)) expected += Field(state, "Hundreds");
            else (state, expected) = (Head(v), Field(Head(v), "Expected"));
        }

        static object Head(int value)
        {
            object?[] arguments = [value, null];
            typeof(ExportReader).GetMethod("MakeNameHead", Hidden)!.Invoke(null, arguments);
            return arguments[1]!;
        }
    }

    /// <summary>
    /// An entry has the lowest byte and the range for each place. Together they are the layout of one pair of numbers of
    /// certain widths, and the places from which the digits are taken are those of the same pair.
    /// </summary>
    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void Every_entry_of_the_layouts_is_the_layout_of_two_numbers(bool nine)
    {
        if (!ProcessorParts.ReaderByBlocks) return;
        byte[] all = Layouts(nine);
        int most = nine ? 9 : 8;
        for (int i = 0; i < (nine ? 1024 : 512); i++)
        {
            Entry(all.AsSpan((nine ? At("NineApps") : 0) + i * 128, 128), ",\"fn\":", "", most, before: 14);
            Entry(all.AsSpan(At(nine ? "NineFields" : "Fields") + i * 128, 128), ",\"name\":", ",\"type\":", 8, before: 0);
        }

        void Entry(ReadOnlySpan<byte> entry, string between, string end, int mostSecond, int before)
        {
            string layout = Describe(entry[..32], entry.Slice(32, 32));
            for (int first = 1; first <= most; first++)
            {
                for (int second = 1; second <= mostSecond; second++)
                {
                    if (layout != Number(first, nine) + between + Number(second, nine && mostSecond == 9) + end) continue;
                    Assert.Equal(before + first + between.Length + second, MemoryMarshal.Read<nint>(entry[112..]));
                    Assert.Equal(Kept(second), entry.Slice(64, 8).ToArray());
                    Assert.Equal(Kept(first), entry.Slice(72, 8).ToArray());
                    var places = new byte[32];
                    Array.Fill(places, (byte)128);
                    for (int k = Math.Max(0, 8 - first); k < 8; k++) places[8 + k] = (byte)(first - 8 + k);
                    if (second == 9) places[16] = (byte)(first + between.Length);
                    if (first == 9) places[24] = 0;
                    Assert.Equal(places, entry.Slice(80, 32).ToArray());
                    return;
                }
            }

            Assert.Fail("no layout of two numbers: " + layout);
        }
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void Every_entry_for_the_text_of_a_binder_has_one_of_the_four_texts(bool nine)
    {
        if (!ProcessorParts.ReaderByBlocks) return;
        byte[] all = Layouts(nine);
        foreach ((string at, ExprKind kind) in ((string, ExprKind)[])[("OfLam", ExprKind.Lam), ("OfForall", ExprKind.ForallE)])
        {
            for (int i = 0; i < 32; i++)
            {
                ReadOnlySpan<byte> entry = all.AsSpan(At(at) + i * 128, 128);
                (string word, BinderInfo binder) = i switch
                {
                    'm' & 31 => ("implicit", BinderInfo.Implicit),
                    'n' & 31 => ("instImplicit", BinderInfo.InstImplicit),
                    't' & 31 => ("strictImplicit", BinderInfo.StrictImplicit),
                    _ => ("default", BinderInfo.Default),
                };
                word += "\",\"body\":";
                Assert.Equal(word, Compared(Vector256.Create(entry[..32]), Vector256.Create(entry.Slice(32, 32))));
                Assert.Equal(word.Length, MemoryMarshal.Read<nint>(entry[80..]));
                Assert.Equal((byte)kind, entry[64]);
                // The upper half of the second byte of a node.
                Assert.Equal((byte)((uint)binder << 4), entry[65]);
                Assert.Equal(new byte[14], entry.Slice(66, 14).ToArray());
            }
        }
    }

    [Theory]
    [InlineData(false, "OfLam", "}}\n", 6)]
    [InlineData(false, "OfForall", "", 6)]
    [InlineData(false, "ConstNames", ",\"us\":[", 4)]
    [InlineData(true, "OfLam", "}}\n", 6)]
    [InlineData(true, "OfForall", "", 6)]
    [InlineData(true, "ConstNames", ",\"us\":[", 4)]
    public void Every_entry_for_the_digits_before_an_end_asks_for_that_many(bool nine, string at, string end, int bit)
    {
        if (!ProcessorParts.ReaderByBlocks) return;
        byte[] all = Layouts(nine);
        // The names of constants have one table for both.
        bool wide = nine && at != "ConstNames";
        int start = At(at) + (at == "ConstNames" ? 0 : At("Types")), size = At(wide ? "NineTypeSize" : "TypeSize"), last = wide ? 9 : 8;
        for (int digits = 0; digits <= last + (wide ? 1 : 0); digits++)
        {
            int from = start + (wide ? digits * 16 : digits == 8 ? 512 : (8 * digits + bit) * 8);
            ReadOnlySpan<byte> lower = all.AsSpan(from, 16), range = all.AsSpan(from + size, 16);
            if (digits == 0 || digits > last)
            {
                // No digit is taken for a number of none: these entries let nothing through, since no byte of a line is FF.
                Assert.Equal(-1, lower.IndexOfAnyExcept((byte)255));
                Assert.Equal(-1, range.IndexOfAnyExcept((byte)0));
                continue;
            }

            int before = last - digits;
            Assert.Equal(-1, range[..before].IndexOfAnyExcept((byte)255));
            Assert.Equal(Number(digits, wide) + end, Describe(lower[before..], range[before..]));
            byte[] taken = all.AsSpan(from + 2 * size, wide ? 16 : 8).ToArray();
            if (!wide)
            {
                Assert.Equal(Kept(digits), taken);
                continue;
            }

            for (int k = 0; k < 16; k++) Assert.Equal(k < 8 && k >= 8 - digits ? k + 1 : 128, taken[k]);
            var lead = new byte[16];
            if (digits == 9) lead[0] = 3;
            Assert.Equal(lead, all.AsSpan(from + 3 * size, 16).ToArray());
        }
    }

    [Fact]
    public void Every_entry_of_the_layouts_of_names_is_one_of_their_layouts()
    {
        var table = (Array)typeof(ExportReader).GetField("NameNumbers", Hidden)!.GetValue(null)!;
        ReadOnlySpan<byte> all = MemoryMarshal.CreateReadOnlySpan(ref MemoryMarshal.GetArrayDataReference(table), table.Length * 128);
        const int Numbered = 32 + 32 * 16 + 1;
        for (int i = 0; i < Numbered; i++)
        {
            ReadOnlySpan<byte> entry = all.Slice(i * 128, 128);
            string layout = Describe(entry[..32], entry.Slice(32, 32));
            (int component, int prefix) = Enumerable.Range(1, 10).SelectMany(_ => Enumerable.Range(1, 8), (x, y) => (x, y))
                .Single(p => layout == $"{Number(p.x, false)},\"pre\":{Number(p.y, false)}}}}}\n");
            Assert.Equal(Kept(component), entry.Slice(64, 8).ToArray());
            Assert.Equal(Kept(prefix), entry.Slice(72, 8).ToArray());
            Assert.Equal(component, MemoryMarshal.Read<nint>(entry[80..]));
            Assert.Equal(component + 7 + prefix, MemoryMarshal.Read<nint>(entry[88..]));
        }

        for (int digits = 0; digits <= 32; digits++)
        {
            ReadOnlySpan<byte> entry = all.Slice(Numbered * 128 + digits * 64, 64);
            // An entry for a number of digits that is not read asks for sixteen bytes of which none, or one, is where the entry was looked for.
            string expected = digits is >= 1 and <= 8 ? Number(digits, false) + ",\"str\":\"" : new string(digits < 16 ? 'x' : '\0', 16);
            Assert.Equal(expected, Describe(entry[..16], entry.Slice(16, 16)));
            if (digits is >= 1 and <= 8) Assert.Equal(Kept(digits), entry.Slice(32, 8).ToArray());
        }
    }

    private static int Digits(int value) => value.ToString(CultureInfo.InvariantCulture).Length;

    // The eight bytes that keep the last digits of a word.
    private static byte[] Kept(int digits) => [.. Enumerable.Range(0, 8).Select(k => (byte)(k >= 8 - digits ? 15 : 0))];

    // A number without a leading zero. One of nine digits begins with 1, 2 or 3, so that its terms can be counted.
    private static string Number(int width, bool nine)
        => width == 1 ? "[0-9]" : (nine && width == 9 ? "[1-3]" : "[1-9]") + string.Concat(Enumerable.Repeat("[0-9]", width - 1));

    // The texts that a comparison with a lowest byte and a range lets through. A range of all bytes ends the text.
    private static string Describe(ReadOnlySpan<byte> lower, ReadOnlySpan<byte> range)
    {
        int length = range.Length;
        while (length > 0 && range[length - 1] == 255) length--;
        var text = new StringBuilder();
        for (int i = 0; i < length; i++)
        {
            if (range[i] == 0) text.Append((char)lower[i]);
            else text.Append('[').Append((char)lower[i]).Append('-').Append((char)(lower[i] + range[i])).Append(']');
        }

        return text.ToString();
    }

    // The text that a comparison under a mask asks for. The mask has whole bytes and no hole.
    private static string Compared(Vector256<byte> expected, Vector256<byte> mask)
    {
        uint kept = Vector256.Equals(mask, Vector256<byte>.AllBitsSet).ExtractMostSignificantBits();
        int length = uint.TrailingZeroCount(~kept) is var n and < 32 ? (int)n : 32;
        Assert.Equal(mask, Vector256.Create([.. Enumerable.Range(0, 32).Select(i => (byte)(i < length ? 255 : 0))]));
        var bytes = new byte[32];
        expected.CopyTo(bytes);
        return Encoding.Latin1.GetString(bytes, 0, length);
    }

    private static Type Tables => typeof(ExportReader).GetNestedType("BinderLayouts", BindingFlags.NonPublic)!;

    private static byte[] Layouts(bool nine) => (byte[])Tables.GetMethod("Join", Hidden)!.Invoke(null, [nine])!;

    private static int At(string part) => (int)Tables.GetField(part, Hidden)!.GetRawConstantValue()!;

    private static object Call(string method, int value) => typeof(ExportReader).GetMethod(method, Hidden)!.Invoke(null, [value])!;

    private static Vector256<byte> Field(object state, string name)
        => (Vector256<byte>)state.GetType().GetField(name, BindingFlags.NonPublic | BindingFlags.Public | BindingFlags.Instance)!.GetValue(state)!;
}
