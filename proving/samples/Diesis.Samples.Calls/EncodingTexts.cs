// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Buffers.Text;
using System.Text;

namespace Diesis.Samples.Calls;

/// <summary>Texts as bytes and bytes as texts. A model of these says each byte itself.</summary>
public static class EncodingSamples
{
    private static readonly UTF8Encoding s_strict = new(encoderShouldEmitUTF8Identifier: false, throwOnInvalidBytes: true);

    /// <summary>A text that can have half a letter in it, and letters of each length.</summary>
    private static string? Spoiled(string? a, byte kind) => (kind % 7) switch
    {
        0 => "\uD800",
        1 => "\uDC00\uD800",
        2 => a + "\uD83D\uDE00" + a,
        3 => a + "\u00E9\u20AC",
        4 => a + "\uDFFF" + a,
        _ => a,
    };

    /// <summary>Bytes of which some are no letter.</summary>
    private static byte[]? Spoiled(byte[]? a, byte kind) => (kind % 7) switch
    {
        0 => [0xE2, 0x82],
        1 => [0x68, 0xC3, 0xA9, 0xF0, 0x9F, 0x98, 0x80, 0xFF, 0x41],
        2 => [0xF0, 0x9F, 0x98, 0x41],
        3 => [0xED, 0xA0, 0x80, 0xC0, 0x80, 0x31],
        4 => [],
        _ => a,
    };

    public static byte[] InUtf8(string a, byte kind) => Encoding.UTF8.GetBytes(Spoiled(a, kind)!);

    public static byte[] InUtf8OrNot(string a, byte kind) => s_strict.GetBytes(Spoiled(a, kind)!);

    public static byte[] InAnEncodingMadeHere(string a, byte kind, bool isStrict) => new UTF8Encoding(false, isStrict).GetBytes(Spoiled(a, kind)!);

    public static byte[] InAscii(string a, byte kind) => Encoding.ASCII.GetBytes(Spoiled(a, kind)!);

    public static byte[] InUtf16(string a, byte kind) => kind > 100 ? Encoding.Unicode.GetBytes(Spoiled(a, kind)!) : Encoding.BigEndianUnicode.GetBytes(Spoiled(a, kind)!);

    public static byte[] PartInUtf8(string a, int first, int count) => Encoding.UTF8.GetBytes(a.ToCharArray(), first % 4, count % 4);

    public static int CountOfBytes(string a, byte kind) => Encoding.UTF8.GetByteCount(Spoiled(a, kind)!) + (1000 * Encoding.Unicode.GetByteCount(a));

    public static byte[] IntoAnArray(string a, byte kind, int first)
    {
        var all = new byte[9];
        string text = Spoiled(a, kind)!;
        all[8] = (byte)Encoding.UTF8.GetBytes(text, 0, text.Length, all, first % 10);
        return all;
    }

    public static byte[] AsFarAsThereIsRoom(string a, byte kind)
    {
        var all = new byte[6];
        try
        {
            all[5] += (byte)Encoding.UTF8.GetBytes(Spoiled(a, kind), all);
        }
        catch (ArgumentException)
        {
            all[5] += 100;
        }
        return all;
    }

    public static int WhenThereIsRoom(string a, byte kind)
    {
        var all = new byte[6];
        return Encoding.UTF8.TryGetBytes(Spoiled(a, kind), all, out int written) ? written + (10 * all[0]) : -1;
    }

    public static string OfUtf8(byte[] a, byte kind) => Encoding.UTF8.GetString(Spoiled(a, kind)!);

    public static string OfUtf8OrNot(byte[] a, byte kind) => s_strict.GetString(Spoiled(a, kind)!);

    public static string OfEachOther(byte[] a, byte kind) => Encoding.ASCII.GetString(Spoiled(a, kind)!) + "/" + Encoding.Latin1.GetString(Spoiled(a, kind)!) + "/" + Encoding.Unicode.GetString(Spoiled(a, kind)!);

    public static string PartOfUtf8(byte[] a, int first, int count) => Encoding.UTF8.GetString(a, first % 4, count % 4);

    public static char[] LettersOfUtf8(byte[] a, byte kind) => Encoding.UTF8.GetChars(Spoiled(a, kind)!);

    public static int IntoLetters(byte[] a, byte kind, int first)
    {
        var all = new char[5];
        byte[] bytes = Spoiled(a, kind)!;
        return Encoding.UTF8.GetChars(bytes, 0, bytes.Length, all, first % 6) + (10 * all[0]);
    }

    /// <summary>For no byte, Latin-1 makes an object and the others do not.</summary>
    public static int SharedOnes()
    {
        object none = string.Empty, empty = Array.Empty<byte>();
        return (ReferenceEquals(Encoding.Latin1.GetString(Array.Empty<byte>()), none) ? 1 : 0) + (ReferenceEquals(Encoding.UTF8.GetString([]), none) ? 2 : 0) + (ReferenceEquals(Encoding.Latin1.GetString(default(ReadOnlySpan<byte>)), none) ? 64 : 0) + (ReferenceEquals(Encoding.UTF8.GetBytes(""), empty) ? 4 : 0)
            + (ReferenceEquals(Encoding.ASCII.GetBytes(""), empty) ? 8 : 0) + (ReferenceEquals(Convert.FromHexString(""), empty) ? 16 : 0) + (ReferenceEquals(Convert.FromBase64String(""), empty) ? 32 : 0);
    }

    public static int MostBytes(int a) => Encoding.UTF8.GetMaxByteCount(a) ^ Encoding.ASCII.GetMaxByteCount(a);

    public static int MostLetters(int a) => Encoding.UTF8.GetMaxCharCount(a) ^ Encoding.Unicode.GetMaxCharCount(a);

    public static string InBase64(byte[] a) => Convert.ToBase64String(a);

    public static string PartInBase64(byte[] a, int first, int count) => Convert.ToBase64String(a, first % 4, count % 4);

    public static string InBase64WithLines(byte a, Base64FormattingOptions options)
    {
        var all = new byte[a];
        for (int i = 0; i < all.Length; i++) all[i] = (byte)(i * a);
        return Convert.ToBase64String(all, options);
    }

    public static string InBase64ForAnAddress(byte[] a) => Base64Url.EncodeToString(a);

    public static byte[] OfBase64(string a, byte kind) => Convert.FromBase64String((kind % 9) switch { 0 => "TQ==", 1 => "TWE=", 2 => " T W\tF\r\nu", 3 => "TQ= =", 4 => "TR==", 5 => "TQ==TQ==", 6 => "TQ=", 7 => "TWFu\u0141", _ => a });

    public static byte[] ThereAndBack(byte[] a) => Convert.FromBase64String(Convert.ToBase64String(a));

    public static string InHexadecimal(byte[] a, bool isLower) => isLower ? Convert.ToHexStringLower(a) : Convert.ToHexString(a);

    public static byte[] OfHexadecimal(string a, byte kind) => Convert.FromHexString((kind % 6) switch { 0 => "09afAF", 1 => "0aF", 2 => "0g", 3 => "\u0130a", 4 => "@1", _ => a });

    public static int HexadecimalWhenThereIsRoom(byte[] a)
    {
        var all = new char[6];
        return Convert.TryToHexString(a, all, out int written) ? written + (10 * all[0]) : -1;
    }
}
