// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Text;

namespace Diesis.Proving;

/// <summary>What the library says of characters as bytes and of bytes as characters, for the run of a model. An encoding is the number that .NET gives it.</summary>
internal static class Encodings
{
    public const uint Utf8 = 65001, Ascii = 20127, Latin1 = 28591, Utf16 = 1200, Utf16Large = 1201;

    public enum Status
    {
        IsDone,
        HasNoRoom,

        /// <summary>There is something that the encoding does not have.</summary>
        IsWrong,
    }

    /// <summary>The bytes for a text, piece by piece. Null for what the encoding does not have.</summary>
    private static IEnumerable<byte[]?> Pieces(uint encoding, string text)
    {
        for (int i = 0; i < text.Length; i++)
        {
            if (encoding is Ascii or Latin1)
            {
                yield return text[i] < (encoding == Ascii ? 128 : 256) ? [(byte)text[i]] : null;
                continue;
            }
            if (!Rune.TryGetRuneAt(text, i, out Rune letter))
            {
                yield return null;
                continue;
            }
            i += letter.Utf16SequenceLength - 1;
            if (encoding == Utf8)
            {
                var bytes = new byte[letter.Utf8SequenceLength];
                letter.EncodeToUtf8(bytes);
                yield return bytes;
            }
            else
            {
                yield return [.. letter.ToString().SelectMany(u => encoding == Utf16 ? new[] { (byte)u, (byte)(u >> 8) } : [(byte)(u >> 8), (byte)u])];
            }
        }
    }

    /// <summary>The characters that bytes are, piece by piece. Null where they are wrong.</summary>
    private static List<string?> Pieces(uint encoding, byte[] bytes)
    {
        var pieces = new List<string?>();
        switch (encoding)
        {
            case Utf8:
                for (ReadOnlySpan<byte> rest = bytes; rest.Length > 0;)
                {
                    bool isOne = Rune.DecodeFromUtf8(rest, out Rune letter, out int length) == System.Buffers.OperationStatus.Done;
                    pieces.Add(isOne ? letter.ToString() : null);
                    rest = rest[length..];
                }
                break;
            case Utf16 or Utf16Large:
            {
                string units = new([.. bytes.Chunk(2).Where(static two => two.Length == 2).Select(two => (char)(encoding == Utf16 ? two[0] | (two[1] << 8) : two[1] | (two[0] << 8)))]);
                for (int i = 0; i < units.Length; i++)
                {
                    bool isOne = Rune.TryGetRuneAt(units, i, out Rune letter);
                    pieces.Add(isOne ? letter.ToString() : null);
                    if (isOne) i += letter.Utf16SequenceLength - 1;
                }
                if (bytes.Length % 2 != 0) pieces.Add(null);
                break;
            }
            default:
                pieces.AddRange(bytes.Select(b => encoding == Ascii && b > 127 ? null : ((char)b).ToString()));
                break;
        }
        return pieces;
    }

    public static byte[] Encoded(uint encoding, string other, string text)
    {
        byte[] instead = [.. Pieces(encoding, other).SelectMany(static p => p ?? [])];
        return [.. Pieces(encoding, text).SelectMany(p => p ?? instead)];
    }

    public static bool HasNoCode(uint encoding, string text) => Pieces(encoding, text).Any(static p => p is null);

    public static string Decoded(uint encoding, string other, byte[] bytes) => string.Concat(Pieces(encoding, bytes).Select(p => p ?? other));

    public static bool IsBroken(uint encoding, byte[] bytes) => Pieces(encoding, bytes).Contains(null);

    /// <summary>Writes a text as bytes where there is room for so many, character by character.</summary>
    public static (Status Status, byte[] Bytes) EncodedInto(uint encoding, bool isStrict, string other, uint room, string text)
        => Into(room, Pieces(encoding, text).SelectMany(p => p is null && !isStrict ? Pieces(encoding, other) : [p]));

    /// <summary>Writes bytes as a text where there is room for so many characters. Latin-1 writes nothing when there is too little.</summary>
    public static (Status Status, string Text) DecodedInto(uint encoding, bool isStrict, string other, uint room, byte[] bytes)
    {
        if (encoding == Latin1 && room < bytes.Length) return (Status.HasNoRoom, "");
        char[]?[] instead = encoding is Utf16 or Utf16Large ? [.. other.Select(static u => new[] { u })] : [.. other.EnumerateRunes().Select(static l => l.ToString().ToCharArray())];
        (Status status, char[] units) = Into(room, Pieces(encoding, bytes).SelectMany(p => p is null && !isStrict ? instead : [p?.ToCharArray()]));
        return (status, new string(units));
    }

    private static (Status Status, T[] Found) Into<T>(uint room, IEnumerable<T[]?> pieces)
    {
        var found = new List<T>();
        foreach (T[]? piece in pieces)
        {
            if (piece is null) return (Status.IsWrong, [.. found]);
            if (found.Count + piece.Length > room) return (Status.HasNoRoom, [.. found]);
            found.AddRange(piece);
        }
        return (Status.IsDone, [.. found]);
    }

    private const string Letters = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";

    /// <summary>Bytes in base64, bit by bit.</summary>
    public static string ToBase64(bool isForUrl, bool hasLines, byte[] bytes)
    {
        var text = new StringBuilder();
        string letters = isForUrl ? Letters.Replace('+', '-').Replace('/', '_') : Letters;
        for (int i = 0; i < bytes.Length * 8; i += 6)
        {
            if (hasLines && i > 0 && i % (76 * 6) == 0) text.Append("\r\n");
            int value = 0;
            for (int bit = i; bit < i + 6; bit++) value = (value * 2) + (bit < bytes.Length * 8 ? (bytes[bit / 8] >> (7 - (bit % 8))) & 1 : 0);
            text.Append(letters[value]);
        }
        return isForUrl ? text.ToString() : text.Append('=', (3 - (bytes.Length % 3)) % 3).ToString();
    }

    /// <summary>The bytes of a text in base64. Null when it is none.</summary>
    public static byte[]? FromBase64(bool isExact, string text)
    {
        string letters = string.Concat(text.Where(static u => u is not (' ' or '\t' or '\r' or '\n')));
        string given = letters.EndsWith("==", StringComparison.Ordinal) ? letters[..^2] : letters.EndsWith('=') ? letters[..^1] : letters;
        if (letters.Length % 4 != 0 || given.Any(static u => !Letters.Contains(u, StringComparison.Ordinal))) return null;
        int[] bits = [.. given.SelectMany(static u => Enumerable.Range(0, 6).Select(i => (Letters.IndexOf(u, StringComparison.Ordinal) >> (5 - i)) & 1))];
        if (isExact && bits.Skip(bits.Length / 8 * 8).Any(static bit => bit != 0)) return null;
        return [.. Enumerable.Range(0, bits.Length / 8).Select(i => (byte)bits.Skip(i * 8).Take(8).Aggregate(0, static (n, bit) => (n * 2) + bit))];
    }

    public static string ToHex(bool isLower, byte[] bytes) => string.Concat(bytes.Select(b => b.ToString(isLower ? "x2" : "X2", System.Globalization.CultureInfo.InvariantCulture)));

    /// <summary>The bytes of a text that has two hexadecimal digits for each. Null for any other.</summary>
    public static byte[]? FromHex(string text)
        => text.Length % 2 != 0 || !text.All(char.IsAsciiHexDigit) ? null : [.. text.Chunk(2).Select(static two => (byte)((Digit(two[0]) * 16) + Digit(two[1])))];

    private static int Digit(int unit) => unit <= '9' ? unit - '0' : (unit | 32) - 'a' + 10;
}
