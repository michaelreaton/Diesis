// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Buffers;
using System.Globalization;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Text;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>Claims about white space, ASCII and names in a path, which scripts/propose.sh proves or refutes.</summary>
public static class ProposedAscii
{
    private static readonly char[] Delimiters = ['/', ':', ';'];

    public static bool WhiteSpaceIsSixCharacters(char c) => c >= 128 || char.IsWhiteSpace(c) == (c == ' ' || (c >= '\t' && c <= '\r'));

    public static bool ToLowerAddsThirtyTwo(char c) => c >= 128 || char.ToLowerInvariant(c) == (c >= 'A' && c <= 'Z' ? (char)(c + 32) : c);

    public static bool ACharacterIsAsciiBelow128(char c) => Ascii.IsValid(c) == (c <= 0x7F);

    public static int FirstDelimiter(string? s) => s!.IndexOfAny(Delimiters);

    public static int FirstDelimiterByHelper(string? s) => Find(s!, Delimiters);

    private static int Find(string s, char[] table) => s.IndexOfAny(table);

    public static string? NameOf(string? path) => Path.GetFileName(path);

    public static string? NameOfSpan(string? path) => path is null ? null : Path.GetFileName(path.AsSpan()).ToString();

    public static string? ExtensionOf(string? path) => Path.GetExtension(path);

    public static string? ExtensionOfSpan(string? path) => path is null ? null : Path.GetExtension(path.AsSpan()).ToString();

    /// <summary>Wrong: a text without white space at its ends stays as it is.</summary>
    public static bool TrimMakesShorter(string? s) => s is null || s.Length == 0 || s.Trim().Length < s.Length;

    /// <summary>Wrong: a point at the end is no extension.</summary>
    public static bool APointAtTheEndIsAnExtension(string? s) => s is null || !s.EndsWith('.') || Path.GetExtension(s).Length > 0;
}

/// <summary>
/// Textbook samples covering <c>char.IsWhiteSpace</c>, <c>string.IsNullOrWhiteSpace</c>, <c>string.Trim*</c>,
/// <c>string.IndexOfAny</c>/<c>LastIndexOfAny</c>, <c>MemoryExtensions.IsWhiteSpace</c>/<c>Trim*</c>,
/// <c>System.Text.Ascii</c>, proven-ASCII <c>ToLowerInvariant</c>/<c>ToUpperInvariant</c>,
/// private read-only <c>static readonly char[]</c> tables, and pure lexical Unix <c>System.IO.Path</c> helpers.
/// </summary>
public static class TextAndPathSamples
{
    private static readonly char[] PrivateDelimiters = ['/', ':', ';'];
    private static readonly char[] PrivateTrimChars = ['-', '_'];
    private static readonly char[] MutatedChars = ['a', 'b'];
    public static readonly char[] PublicDelimiters = ['/', ':'];

    // ---- char.IsWhiteSpace & IsNullOrWhiteSpace -------------------------------------------

    public static bool CharIsWhiteSpace(char c) => char.IsWhiteSpace(c);

    public static bool CharIsWhiteSpaceAt(string? s, int index) => char.IsWhiteSpace(s!, index);

    public static bool StringIsNullOrWhiteSpace(string? s) => string.IsNullOrWhiteSpace(s);

    public static bool StringIsNullOrEmpty(string? s) => string.IsNullOrEmpty(s);

    public static bool SpanIsWhiteSpace(string? s) => s.AsSpan().IsWhiteSpace();

    public static bool SlicedSpanIsWhiteSpace(string s, int start, int length) => s.AsSpan(start, length).IsWhiteSpace();

    // ---- string.Trim / TrimStart / TrimEnd ------------------------------------------------

    public static string StringTrim(string? s) => s!.Trim();

    public static string StringTrimStart(string? s) => s!.TrimStart();

    public static string StringTrimEnd(string? s) => s!.TrimEnd();

    public static string StringTrimChar(string? s, char c) => s!.Trim(c);

    public static string StringTrimStartChar(string? s, char c) => s!.TrimStart(c);

    public static string StringTrimEndChar(string? s, char c) => s!.TrimEnd(c);

    public static string StringTrimArray(string? s, char[]? chars) => s!.Trim(chars);

    public static string StringTrimStartArray(string? s, char[]? chars) => s!.TrimStart(chars);

    public static string StringTrimEndArray(string? s, char[]? chars) => s!.TrimEnd(chars);

    public static string StringTrimNullArray(string? s) => s!.Trim((char[]?)null);

    public static string StringTrimEmptyArray(string? s) => s!.Trim(Array.Empty<char>());

    public static string StringTrimParamsSpan(string? s) => s!.Trim('x', 'y');

    public static string StringTrimStartParamsSpan(string? s) => s!.TrimStart('x', 'y');

    public static string StringTrimEndParamsSpan(string? s) => s!.TrimEnd('x', 'y');

    public static string StringTrimPrivateStatic(string? s) => s!.Trim(PrivateTrimChars);

    public static string StringTrimStartPrivateStatic(string? s) => s!.TrimStart(PrivateTrimChars);

    public static string StringTrimEndPrivateStatic(string? s) => s!.TrimEnd(PrivateTrimChars);

    // ---- MemoryExtensions.Trim / TrimStart / TrimEnd --------------------------------------

    public static string RosCharTrim(string? s) => MemoryExtensions.Trim(s.AsSpan()).ToString();

    public static string RosCharTrimStart(string? s) => MemoryExtensions.TrimStart(s.AsSpan()).ToString();

    public static string RosCharTrimEnd(string? s) => MemoryExtensions.TrimEnd(s.AsSpan()).ToString();

    public static string RosCharTrimSingle(string? s, char c) => MemoryExtensions.Trim(s.AsSpan(), c).ToString();

    public static string RosCharTrimSetNonGeneric(string? s, string? trimChars)
        => MemoryExtensions.Trim(s.AsSpan(), trimChars.AsSpan()).ToString();

    public static string RosCharTrimStartSetNonGeneric(string? s, string? trimChars)
        => MemoryExtensions.TrimStart(s.AsSpan(), trimChars.AsSpan()).ToString();

    public static string RosCharTrimEndSetNonGeneric(string? s, string? trimChars)
        => MemoryExtensions.TrimEnd(s.AsSpan(), trimChars.AsSpan()).ToString();

    public static string RosCharTrimSetGeneric(string? s, string? trimChars)
        => MemoryExtensions.Trim<char>(s.AsSpan(), trimChars.AsSpan()).ToString();

    public static string SpanCharTrimWhitespace(char[] chars) => MemoryExtensions.Trim(chars.AsSpan()).ToString();

    public static string SpanCharTrimGenericEmpty(char[] chars) => MemoryExtensions.Trim(chars.AsSpan(), ReadOnlySpan<char>.Empty).ToString();

    public static string RomCharTrimWhitespace(string? s) => s.AsMemory().Trim().ToString();

    public static string MemCharTrimWhitespace(char[] chars) => chars.AsMemory().Trim().ToString();

    public static int[] RosIntTrimSingle(int[] values, int trimValue)
        => MemoryExtensions.Trim<int>(values.AsSpan(), trimValue).ToArray();

    public static int[] RosIntTrimSet(int[] values, int[] trimValues)
        => MemoryExtensions.Trim<int>(values.AsSpan(), trimValues.AsSpan()).ToArray();

    public static int[] RosIntTrimStartSet(int[] values, int[] trimValues)
        => MemoryExtensions.TrimStart<int>(values.AsSpan(), trimValues.AsSpan()).ToArray();

    public static int[] RosIntTrimEndSet(int[] values, int[] trimValues)
        => MemoryExtensions.TrimEnd<int>(values.AsSpan(), trimValues.AsSpan()).ToArray();

    // ---- string.IndexOfAny & LastIndexOfAny -----------------------------------------------

    public static int StringIndexOfAny(string? s, char[] anyOf) => s!.IndexOfAny(anyOf);

    public static int StringIndexOfAnyNullable(string? s, char[]? anyOf) => s!.IndexOfAny(anyOf!);

    public static int StringIndexOfAnyNullConst(string? s) => s!.IndexOfAny(null!);

    public static int StringIndexOfAnyStart(string? s, char[] anyOf, int startIndex) => s!.IndexOfAny(anyOf, startIndex);

    public static int StringIndexOfAnyStartCount(string? s, char[] anyOf, int startIndex, int count) => s!.IndexOfAny(anyOf, startIndex, count);

    public static int StringLastIndexOfAny(string? s, char[] anyOf) => s!.LastIndexOfAny(anyOf);

    public static int StringLastIndexOfAnyNullable(string? s, char[]? anyOf) => s!.LastIndexOfAny(anyOf!);

    public static int StringLastIndexOfAnyNullConst(string? s) => s!.LastIndexOfAny(null!);

    public static int StringLastIndexOfAnyStart(string? s, char[] anyOf, int startIndex) => s!.LastIndexOfAny(anyOf, startIndex);

    public static int StringLastIndexOfAnyStartCount(string? s, char[] anyOf, int startIndex, int count) => s!.LastIndexOfAny(anyOf, startIndex, count);

    public static int StringIndexOfAnyPrivateStatic(string? s) => s!.IndexOfAny(PrivateDelimiters);

    public static int StringLastIndexOfAnyPrivateStatic(string? s) => s!.LastIndexOfAny(PrivateDelimiters);

    public static int StringIndexOfAnyHelperStatic(string s) => FindWithTable(s, PrivateDelimiters);

    private static int FindWithTable(string s, char[] table) => s.IndexOfAny(table);

    // ---- Pure lexical System.IO.Path helpers (Unix) ---------------------------------------

    public static string? PathGetFileNameString(string? path) => Path.GetFileName(path);

    public static string PathGetFileNameSpan(string? path) => Path.GetFileName(path.AsSpan()).ToString();

    public static string PathGetFileNameMutableArray(char[] chars) => Path.GetFileName(chars.AsSpan()).ToString();

    public static string? PathGetExtensionString(string? path) => Path.GetExtension(path);

    public static string PathGetExtensionSpan(string? path) => Path.GetExtension(path.AsSpan()).ToString();

    public static string PathGetExtensionMutableArray(char[] chars) => Path.GetExtension(chars.AsSpan()).ToString();

    public static string? PathGetFileNameWithoutExtensionString(string? path) => Path.GetFileNameWithoutExtension(path);

    public static string PathGetFileNameWithoutExtensionSpan(string? path) => Path.GetFileNameWithoutExtension(path.AsSpan()).ToString();

    public static string PathTrimEndingSepSpan(string? path) => Path.TrimEndingDirectorySeparator(path.AsSpan()).ToString();

    public static bool PathMatchesExtension(string? path, string expectedExt)
        => Path.GetExtension(path.AsSpan()).SequenceEqual(expectedExt.AsSpan());

    // ---- System.Text.Ascii ----------------------------------------------------------------

    public static bool AsciiIsValidByte(byte b) => Ascii.IsValid(b);

    public static bool AsciiIsValidChar(char c) => Ascii.IsValid(c);

    public static bool AsciiIsValidByteSpan(byte[] bytes) => Ascii.IsValid(bytes);

    public static bool AsciiIsValidCharSpan(string? s) => Ascii.IsValid(s.AsSpan());

    public static bool AsciiEqualsBytes(byte[] a, byte[] b) => Ascii.Equals(a, b);

    public static bool AsciiEqualsByteChar(byte[] a, string? b) => Ascii.Equals(a, b.AsSpan());

    public static bool AsciiEqualsCharByte(string? a, byte[] b) => Ascii.Equals(a.AsSpan(), b);

    public static bool AsciiEqualsChars(string? a, string? b) => Ascii.Equals(a.AsSpan(), b.AsSpan());

    public static bool AsciiEqualsIgnoreCaseBytes(byte[] a, byte[] b) => Ascii.EqualsIgnoreCase(a, b);

    public static bool AsciiEqualsIgnoreCaseByteChar(byte[] a, string? b) => Ascii.EqualsIgnoreCase(a, b.AsSpan());

    public static bool AsciiEqualsIgnoreCaseCharByte(string? a, byte[] b) => Ascii.EqualsIgnoreCase(a.AsSpan(), b);

    public static bool AsciiEqualsIgnoreCaseChars(string? a, string? b) => Ascii.EqualsIgnoreCase(a.AsSpan(), b.AsSpan());

    public static OperationStatus AsciiToLowerBytes(byte[] source, byte[] destination, out int written)
        => Ascii.ToLower(source, destination, out written);

    public static int AsciiToLowerBytesLocal(byte[] source, byte[] destination)
        => Ascii.ToLower(source, destination, out int written) == OperationStatus.Done ? written : -1;

    public static OperationStatus AsciiToUpperBytes(byte[] source, byte[] destination, out int written)
        => Ascii.ToUpper(source, destination, out written);

    public static OperationStatus AsciiToLowerChars(char[] source, char[] destination, out int written)
        => Ascii.ToLower(source, destination, out written);

    public static OperationStatus AsciiToUpperFromString(string? source, char[] destination, out int written)
        => Ascii.ToUpper(source.AsSpan(), destination, out written);

    public static int AsciiToUpperFromStringLocal(string? source, char[] destination)
        => Ascii.ToUpper(source.AsSpan(), destination, out int written) == OperationStatus.Done ? written : -1;

    public static OperationStatus AsciiToLowerByteToChar(byte[] source, char[] destination, out int written)
        => Ascii.ToLower(source, destination, out written);

    public static int AsciiToLowerByteToCharLocal(byte[] source, char[] destination)
        => Ascii.ToLower(source, destination, out int written) == OperationStatus.Done ? written : -1;

    public static OperationStatus AsciiToUpperCharToByte(string? source, byte[] destination, out int written)
        => Ascii.ToUpper(source.AsSpan(), destination, out written);

    public static OperationStatus AsciiFromUtf16(string? source, byte[] destination, out int written)
        => Ascii.FromUtf16(source.AsSpan(), destination, out written);

    public static int AsciiFromUtf16Local(string? source, byte[] destination)
        => Ascii.FromUtf16(source.AsSpan(), destination, out int written) == OperationStatus.Done ? written : -1;

    public static OperationStatus AsciiToUtf16(byte[] source, char[] destination, out int written)
        => Ascii.ToUtf16(source, destination, out written);

    public static int AsciiToUtf16Local(byte[] source, char[] destination)
        => Ascii.ToUtf16(source, destination, out int written) == OperationStatus.Done ? written : -1;

    public static OperationStatus AsciiToLowerInPlaceBytes(byte[] buffer, out int written)
        => Ascii.ToLowerInPlace(buffer, out written);

    public static int AsciiToLowerInPlaceBytesLocal(byte[] buffer)
        => Ascii.ToLowerInPlace(buffer, out int written) == OperationStatus.Done ? written : -1;

    public static OperationStatus AsciiToUpperInPlaceChars(char[] buffer, out int written)
        => Ascii.ToUpperInPlace(buffer, out written);

    public static string AsciiTrimSpan(string? s)
    {
        ReadOnlySpan<char> span = s.AsSpan();
        return span[Ascii.Trim(span)].ToString();
    }

    // ---- Proven-ASCII ToLowerInvariant / ToUpperInvariant ---------------------------------

    public static char CharToLowerConstAscii() => char.ToLowerInvariant('Q');

    public static char CharToUpperGuardedLe(char c) => c <= 0x7F ? char.ToUpperInvariant(c) : c;

    public static char CharToLowerGuardedIsAscii(char c) => char.IsAscii(c) ? char.ToLowerInvariant(c) : c;

    public static char CharToUpperGuardedAsciiValid(char c) => Ascii.IsValid(c) ? char.ToUpperInvariant(c) : c;

    public static char CharToLowerGuardedIsAsciiLetter(char c) => char.IsAsciiLetter(c) ? char.ToLowerInvariant(c) : c;

    public static char CharToLowerGuardedRange(char c) => c is >= 'A' and <= 'Z' ? char.ToLowerInvariant(c) : c;

    public static char CharToUpperGuardedMask(char c) => (c & ~0x7F) == 0 ? char.ToUpperInvariant(c) : c;

    public static char CharToLowerFromMaskedByte(byte b) => char.ToLowerInvariant((char)(b & 0x7F));

    public static char CharToLowerEarlyExit(char c)
    {
        if (c > 0x7F) return c;
        return char.ToLowerInvariant(c);
    }

    public static int SumLoweredAsciiChars(string? s)
    {
        if (s is null || !Ascii.IsValid(s)) return -1;
        int sum = 0;
        for (int i = 0; i < s.Length; i++)
            sum += char.ToLowerInvariant(s[i]);
        return sum;
    }

    public static string StringToLowerConstAscii() => "Hello, World! 0123".ToLowerInvariant();

    public static string StringToUpperConstEmpty() => "".ToUpperInvariant();

    public static string? StringToLowerGuardedAscii(string? s)
        => Ascii.IsValid(s) ? s!.ToLowerInvariant() : null;

    public static string? StringTrimAndUpperGuardedAscii(string? s)
        => s is not null && Ascii.IsValid(s) ? s.Trim().ToUpperInvariant() : null;

    public static string? PathExtensionLowerGuardedAscii(string? path)
        => path is not null && Ascii.IsValid(path) ? Path.GetExtension(path).ToLowerInvariant() : null;

    public static string? StringLowerAfterEqualsIgnoreCase(string? a, string? b)
        => a is not null && Ascii.EqualsIgnoreCase(a, b) ? a.ToLowerInvariant() : null;

    public static int SpanToLowerFromConstAscii(char[] destination)
        => MemoryExtensions.ToLowerInvariant("AbC-9".AsSpan(), destination.AsSpan());

    public static int SpanToUpperGuardedAscii(char[] source, char[] destination)
        => Ascii.IsValid(source) ? MemoryExtensions.ToUpperInvariant(source.AsSpan(), destination.AsSpan()) : -2;

    public static string? StringLowerAndUpperAgain(string? s)
        => s is not null && Ascii.IsValid(s) ? s.ToLowerInvariant().ToUpperInvariant() : null;

    public static int SpanOfTrimmedToLower(string? s, char[] destination)
        => s is not null && Ascii.IsValid(s) ? s.Trim().AsSpan().ToLowerInvariant(destination) : -2;

    public static char CharToUpperGuardedShift(char c) => (c >> 7) == 0 ? char.ToUpperInvariant(c) : c;

    public static char ByteToUpperGuardedBit(byte b) => (b & 0x80) == 0 ? char.ToUpperInvariant((char)b) : '?';

    public static string? ReplacedAndUpper(string? s)
        => s is not null && Ascii.IsValid(s) ? s.Replace(' ', '-').Replace("a", "bc").ToUpperInvariant() : null;

    public static string? RefusedReplacedByAnotherAndUpper(string? s)
        => s is not null && Ascii.IsValid(s) ? s.Replace(' ', '\u017F').ToUpperInvariant() : null;

    public static string? RefusedReplacedByAnyTextAndUpper(string? s, string? by)
        => s is not null && Ascii.IsValid(s) ? s.Replace("a", by).ToUpperInvariant() : null;

    // ---- too short a destination, which may overlap ----------------------------------------

    public static int UpperIntoTooFew(char[] source, char[] destination)
    {
        if (!Ascii.IsValid(source) || destination.Length >= source.Length) return -2;
        return MemoryExtensions.ToUpperInvariant(source, destination);
    }

    public static int RefusedUpperIntoTooFewOfItself(char[] letters)
    {
        if (letters.Length < 4 || !Ascii.IsValid(letters)) return -2;
        ReadOnlySpan<char> source = letters.AsSpan(0, 3);
        Span<char> destination = letters.AsSpan(1, 2);
        return (uint)destination.Length < (uint)source.Length ? source.ToUpperInvariant(destination) : 0;
    }

    public static int RefusedLowerIntoTooFewOfItself()
    {
        Span<char> letters = stackalloc char[4];
        ReadOnlySpan<char> source = letters[..3];
        Span<char> destination = letters.Slice(1, 2);
        try
        {
            return (uint)destination.Length < (uint)source.Length ? source.ToLowerInvariant(destination) : 0;
        }
        catch (InvalidOperationException)
        {
            return 99;
        }
    }

    // ---- texts that are no longer than what they are made of, where the end of the memory is caught

    public static int TrimsInATry(string s, int by)
    {
        try
        {
            return s.Trim().Length / by;
        }
        catch (Exception)
        {
            return -1;
        }
    }

    public static int TrimsWhereAConditionAsks(string s, int by)
    {
        try
        {
            return s.TrimEnd('x').Trim().Length / by;
        }
        catch (Exception) when (s.Trim('-').Length > 2)
        {
            return -1;
        }
    }

    public static int NamesInATry(string path, int by)
    {
        try
        {
            return Path.GetFileName(path).Length / by;
        }
        catch (Exception)
        {
            return -1;
        }
    }

    public static int ReplacesInATry(string s, int by)
    {
        try
        {
            return (s.Replace('a', 'b').IndexOf('b') + 7) / by;
        }
        catch (Exception)
        {
            return -1;
        }
    }

    // ---- a delegate of a method that gives a part of what it is given ----------------------

    public static string TrimsByDelegate(char[] chars)
    {
        Func<Memory<char>, Memory<char>> trim = MemoryExtensions.Trim;
        return trim(chars).ToString();
    }

    public static string NamesByDelegate(char[] chars)
    {
        SpanToSpan name = Path.GetFileName;
        return name(chars).ToString();
    }

    public delegate ReadOnlySpan<char> SpanToSpan(ReadOnlySpan<char> path);

    /// <summary>It has the name of one of .NET, and is none.</summary>
    private static int Trim(ReadOnlyMemory<char> chars) => chars.Length;

    public static int OwnTrimByDelegate(char[] chars)
    {
        Func<ReadOnlyMemory<char>, int> trim = Trim;
        return trim(chars);
    }

    public static string BoundTrims(string text, char c)
    {
        Func<string> trim = text.Trim;
        Func<char, string> start = text.TrimStart;
        return trim() + "|" + start(c);
    }

    public static string BoundReplaces(string text, string old, string? other)
    {
        Func<string, string?, string> replace = text.Replace;
        return replace(old, other);
    }

    private static Memory<char> Give(Func<Memory<char>, Memory<char>> f, Memory<char> chars) => f(chars);

    public static char RefusedWriteIntoTrimmedByDelegate(char[] chars)
    {
        Memory<char> trimmed = Give(MemoryExtensions.Trim, chars);
        if (trimmed.Length > 0) trimmed.Span[0] = 'Z';
        return chars.Length > 0 ? chars[0] : '!';
    }

    public static char RefusedWriteAfterTrimByDelegate(char[] chars)
    {
        Func<ReadOnlyMemory<char>, ReadOnlyMemory<char>> trim = MemoryExtensions.Trim;
        ReadOnlyMemory<char> trimmed = trim(chars);
        if (chars.Length > 0) chars[0] = 'Z';
        return trimmed.Length > 0 ? trimmed.Span[0] : '!';
    }

    public static char RefusedWriteAfterPathNameByDelegate(char[] chars)
    {
        SpanToSpan name = Path.GetFileName;
        ReadOnlySpan<char> found = name(chars);
        if (chars.Length > 0) chars[0] = 'Z';
        return found.Length > 0 ? found[0] : '!';
    }

    // ---- places that may be one ------------------------------------------------------------

    public static OperationStatus WidensInSpans(ReadOnlySpan<byte> source, Span<char> destination, out int written) => Ascii.ToUtf16(source, destination, out written);

    public static OperationStatus LowersInPlaceOfASpan(Span<byte> buffer, out int written) => Ascii.ToLowerInPlace(buffer, out written);

    // ---- a length that is less than zero ---------------------------------------------------

    public static int FewerThanNone(string? s)
    {
        try
        {
            return s is null ? new string('a', -1).Length : s.PadLeft(-1).Length;
        }
        catch (Exception)
        {
            return -5;
        }
    }

    // ---- Sound refusals -------------------------------------------------------------------

    public static int RefusedPublicStaticCharArray(string s) => s.IndexOfAny(PublicDelimiters);

    public static void MutatePrivateArray() => MutatedChars[0] = 'z';

    public static int RefusedMutatedStaticCharArray(string s) => s.IndexOfAny(MutatedChars);

    public static ReadOnlySpan<char> RefusedReturnTrimmedMutableSpan(char[] chars) => MemoryExtensions.Trim(chars.AsSpan());

    public static char RefusedWriteAfterTrimMutableSpan(char[] chars)
    {
        ReadOnlySpan<char> trimmed = MemoryExtensions.Trim(chars.AsSpan());
        chars[0] = '!';
        return trimmed.Length > 0 ? trimmed[0] : '\0';
    }

    public static ReadOnlySpan<char> RefusedReturnPathGetFileNameMutable(char[] chars) => Path.GetFileName(chars.AsSpan());

    public static char RefusedWriteAfterPathGetExtensionMutable(char[] chars)
    {
        ReadOnlySpan<char> ext = Path.GetExtension(chars.AsSpan());
        chars[0] = '!';
        return ext.Length > 0 ? ext[0] : '\0';
    }

    public static string RefusedPathGetFullPath(string path) => Path.GetFullPath(path);

    public static string RefusedStringToUpper(string s) => s.ToUpper();

    public static string RefusedUnconstrainedStringToLowerInvariant(string s) => s.ToLowerInvariant();

    public static string RefusedNonAsciiConstStringToUpperInvariant() => "\u017F".ToUpperInvariant();

    public static char RefusedUnconstrainedCharToUpperInvariant(char c) => char.ToUpperInvariant(c);

    public static char RefusedNonAsciiConstCharToUpperInvariant() => char.ToUpperInvariant('\u017F');

    public static char RefusedNonAsciiBoundCharToLowerInvariant(char c) => c <= 0x80 ? char.ToLowerInvariant(c) : c;

    public static int RefusedUnconstrainedSpanToLowerInvariant(char[] source, char[] destination)
        => MemoryExtensions.ToLowerInvariant(source.AsSpan(), destination.AsSpan());

    public static OperationStatus RefusedAsciiToLowerSameArray(byte[] buffer, out int written)
        => Ascii.ToLower(buffer, buffer, out written);

    public static OperationStatus RefusedAsciiToLowerOverlappingSlice(byte[] buffer, out int written)
        => Ascii.ToLower(buffer.AsSpan(0, 2), buffer.AsSpan(1, 2), out written);

    public static int RefusedGuardedSpanToLowerSameArray(char[] buffer)
        => Ascii.IsValid(buffer) ? MemoryExtensions.ToLowerInvariant(buffer.AsSpan(), buffer.AsSpan()) : -2;

    public static Exception RefusedExceptionWithOutParam(string s, out int length)
    {
        length = s.Trim().Length;
        return new FormatException();
    }
}

public sealed class TextAndPathTests
{
    private const long Steps = 200_000;
    private static readonly char[] EmptyChars = [];
    private static readonly char[] AbChars = ['a', 'b'];
    private static readonly char[] SlashDotChars = ['/', '.'];
    private static readonly int[] ZeroOneZero = [0, 1, 2, 0];
    private static readonly int[] ZeroTwo = [0, 2];

    private static string ThisAssembly => typeof(TextAndPathSamples).Assembly.Location;

    [Fact]
    public void Char_IsWhiteSpace_agrees_with_dotnet_on_all_25_whitespace_code_points_and_neighbors()
    {
        char[] probes =
        [
            '\u0000', '\u0008', '\u0009', '\u000A', '\u000B', '\u000C', '\u000D', '\u000E',
            '\u001F', '\u0020', '\u0021', 'a', 'Z',
            '\u0084', '\u0085', '\u0086', '\u009F', '\u00A0', '\u00A1',
            '\u167F', '\u1680', '\u1681',
            '\u1FFF', '\u2000', '\u2001', '\u2005', '\u200A', '\u200B',
            '\u2027', '\u2028', '\u2029', '\u202A',
            '\u202E', '\u202F', '\u2030',
            '\u205E', '\u205F', '\u2060',
            '\u2FFF', '\u3000', '\u3001', '\uFEFF', '\uFFFF',
        ];
        Verify(nameof(TextAndPathSamples.CharIsWhiteSpace), [.. probes.Select(static c => (object?[])[c])]);
        Verify(nameof(TextAndPathSamples.CharIsWhiteSpaceAt), [
            [null, 0],
            [null, -1],
            ["", 0],
            [" a", 0],
            [" a", 1],
            [" a", 2],
            ["\u3000x", 0],
            ["\u200Bx", 0],
            ["a", -1],
        ]);
    }

    [Fact]
    public void IsNullOrWhiteSpace_and_span_IsWhiteSpace_agree_with_dotnet()
    {
        object?[][] cases =
        [
            [null],
            [""],
            ["   "],
            [" \t\r\n\v\f\u0085\u00A0\u1680\u2000\u200A\u2028\u2029\u202F\u205F\u3000"],
            ["\u200B"],
            [" a "],
            ["a"],
        ];
        Verify(nameof(TextAndPathSamples.StringIsNullOrWhiteSpace), cases);
        Verify(nameof(TextAndPathSamples.StringIsNullOrEmpty), cases);
        Verify(nameof(TextAndPathSamples.SpanIsWhiteSpace), cases);
        Verify(nameof(TextAndPathSamples.SlicedSpanIsWhiteSpace), [
            ["a   b", 1, 3],
            ["a   b", 0, 2],
            ["a   b", 2, 0],
            ["a   b", 4, 5],
        ]);
    }

    [Fact]
    public void String_Trim_overloads_agree_with_dotnet()
    {
        object?[][] textCases =
        [
            [null],
            [""],
            ["   "],
            [" \t\r\n\u00A0\u2000\u3000 "],
            ["  hello  "],
            ["  hello"],
            ["hello  "],
            ["a b c"],
            ["\u200Bhello\u200B"],
        ];
        Verify(nameof(TextAndPathSamples.StringTrim), textCases);
        Verify(nameof(TextAndPathSamples.StringTrimStart), textCases);
        Verify(nameof(TextAndPathSamples.StringTrimEnd), textCases);

        object?[][] charCases =
        [
            [null, 'a'],
            ["", 'a'],
            ["aaa", 'a'],
            ["aabaa", 'a'],
            ["\0 a \0", '\0'],
            ["xyz", 'a'],
        ];
        Verify(nameof(TextAndPathSamples.StringTrimChar), charCases);
        Verify(nameof(TextAndPathSamples.StringTrimStartChar), charCases);
        Verify(nameof(TextAndPathSamples.StringTrimEndChar), charCases);

        object?[][] arrayCases =
        [
            [null, false, EmptyChars],
            [null, true, AbChars],
            [" a ", false, EmptyChars],
            [" a ", true, EmptyChars],
            ["abxba", true, AbChars],
            ["abba", true, AbChars],
            ["", true, AbChars],
            ["x", true, AbChars],
        ];
        Verify(nameof(TextAndPathSamples.StringTrimArray), arrayCases);
        Verify(nameof(TextAndPathSamples.StringTrimStartArray), arrayCases);
        Verify(nameof(TextAndPathSamples.StringTrimEndArray), arrayCases);

        Verify(nameof(TextAndPathSamples.StringTrimNullArray), [[null], [" a "], ["\t\u3000x\n"]]);
        Verify(nameof(TextAndPathSamples.StringTrimEmptyArray), [[null], [" a "], ["\t\u3000x\n"]]);

        object?[][] paramsCases = [[null], [""], ["xyZyx"], ["xxx"], [" x "]];
        Verify(nameof(TextAndPathSamples.StringTrimParamsSpan), paramsCases);
        Verify(nameof(TextAndPathSamples.StringTrimStartParamsSpan), paramsCases);
        Verify(nameof(TextAndPathSamples.StringTrimEndParamsSpan), paramsCases);

        object?[][] staticCases = [[null], [""], ["-_-_"], ["-_abc_-"], ["abc"]];
        Verify(nameof(TextAndPathSamples.StringTrimPrivateStatic), staticCases);
        Verify(nameof(TextAndPathSamples.StringTrimStartPrivateStatic), staticCases);
        Verify(nameof(TextAndPathSamples.StringTrimEndPrivateStatic), staticCases);
    }

    [Fact]
    public void MemoryExtensions_Trim_overloads_agree_with_dotnet()
    {
        object?[][] textCases = [[null], [""], ["   "], [" \t\u3000a b\r\n "]];
        Verify(nameof(TextAndPathSamples.RosCharTrim), textCases);
        Verify(nameof(TextAndPathSamples.RosCharTrimStart), textCases);
        Verify(nameof(TextAndPathSamples.RosCharTrimEnd), textCases);
        Verify(nameof(TextAndPathSamples.RosCharTrimSingle), [[null, 'a'], ["", 'a'], ["aaXaa", 'a'], ["aaa", 'a']]);

        // Non-generic ReadOnlySpan<char>.Trim(empty) trims whitespace, whereas generic Trim<char>(empty) trims nothing.
        object?[][] setCases = [[null, ""], [" a ", ""], [" a ", null], ["abxba", "ab"], ["abba", "ab"]];
        Verify(nameof(TextAndPathSamples.RosCharTrimSetNonGeneric), setCases);
        Verify(nameof(TextAndPathSamples.RosCharTrimStartSetNonGeneric), setCases);
        Verify(nameof(TextAndPathSamples.RosCharTrimEndSetNonGeneric), setCases);
        Verify(nameof(TextAndPathSamples.RosCharTrimSetGeneric), setCases);

        Verify(nameof(TextAndPathSamples.SpanCharTrimWhitespace), [[EmptyChars], [" a ".ToCharArray()], ["\t\u3000".ToCharArray()]]);
        Verify(nameof(TextAndPathSamples.SpanCharTrimGenericEmpty), [[EmptyChars], [" a ".ToCharArray()]]);
        Verify(nameof(TextAndPathSamples.RomCharTrimWhitespace), textCases);
        Verify(nameof(TextAndPathSamples.MemCharTrimWhitespace), [[EmptyChars], [" a ".ToCharArray()]]);

        Verify(nameof(TextAndPathSamples.RosIntTrimSingle), [
            [Array.Empty<int>(), 0],
            [ZeroOneZero, 0],
            [ZeroOneZero, 1],
        ]);
        object?[][] intSetCases =
        [
            [ZeroOneZero, Array.Empty<int>()],
            [ZeroOneZero, ZeroTwo],
            [Array.Empty<int>(), ZeroTwo],
        ];
        Verify(nameof(TextAndPathSamples.RosIntTrimSet), intSetCases);
        Verify(nameof(TextAndPathSamples.RosIntTrimStartSet), intSetCases);
        Verify(nameof(TextAndPathSamples.RosIntTrimEndSet), intSetCases);
    }

    [Fact]
    public void String_IndexOfAny_and_LastIndexOfAny_agree_with_dotnet()
    {
        object?[][] basicCases =
        [
            [null, AbChars],
            ["", AbChars],
            ["xyz", AbChars],
            ["xbyaz", AbChars],
            ["abc", EmptyChars],
        ];
        Verify(nameof(TextAndPathSamples.StringIndexOfAny), basicCases);
        Verify(nameof(TextAndPathSamples.StringLastIndexOfAny), basicCases);

        object?[][] nullableCases =
        [
            [null, false, EmptyChars],
            ["", false, EmptyChars],
            ["abc", false, EmptyChars],
            ["abc", true, AbChars],
        ];
        Verify(nameof(TextAndPathSamples.StringIndexOfAnyNullable), nullableCases);
        Verify(nameof(TextAndPathSamples.StringLastIndexOfAnyNullable), nullableCases);
        Verify(nameof(TextAndPathSamples.StringIndexOfAnyNullConst), [[null], [""], ["abc"]]);
        Verify(nameof(TextAndPathSamples.StringLastIndexOfAnyNullConst), [[null], [""], ["abc"]]);

        Verify(nameof(TextAndPathSamples.StringIndexOfAnyStart), [
            [null, AbChars, 0],
            ["", EmptyChars, 0],
            ["", EmptyChars, 1],
            ["", AbChars, -1],
            ["abc", AbChars, 0],
            ["abc", AbChars, 1],
            ["abc", AbChars, 3],
            ["abc", AbChars, 4],
        ]);
        Verify(nameof(TextAndPathSamples.StringIndexOfAnyStartCount), [
            ["", EmptyChars, 0, 0],
            ["", AbChars, 0, 1],
            ["", AbChars, -1, 0],
            ["abc", AbChars, 3, 0],
            ["abc", AbChars, 2, 2],
            ["abc", AbChars, 1, 2],
            ["abc", AbChars, 1, -1],
            ["cab", AbChars, 0, 1],
            ["cab", AbChars, 0, 2],
        ]);
        Verify(nameof(TextAndPathSamples.StringLastIndexOfAnyStart), [
            [null, AbChars, 0],
            ["", AbChars, 0],
            ["", AbChars, -1],
            ["", AbChars, 5],
            ["", EmptyChars, -5],
            ["abc", AbChars, -1],
            ["abc", AbChars, 0],
            ["abc", AbChars, 2],
            ["abc", AbChars, 3],
        ]);
        Verify(nameof(TextAndPathSamples.StringLastIndexOfAnyStartCount), [
            ["", AbChars, 0, 0],
            ["", AbChars, 0, 1],
            ["", AbChars, -1, 0],
            ["", EmptyChars, -5, -5],
            ["abc", AbChars, 2, 3],
            ["abc", AbChars, 2, 4],
            ["abc", AbChars, 2, 0],
            ["abc", AbChars, 2, -1],
            ["abc", AbChars, 0, 1],
            ["abc", AbChars, 0, 2],
            ["cab", AbChars, 2, 2],
        ]);

        object?[][] staticCases = [[null], [""], ["plain"], ["dir/file:1;2"], [";end"]];
        Verify(nameof(TextAndPathSamples.StringIndexOfAnyPrivateStatic), staticCases);
        Verify(nameof(TextAndPathSamples.StringLastIndexOfAnyPrivateStatic), staticCases);
        Verify(nameof(TextAndPathSamples.StringIndexOfAnyHelperStatic), [["plain"], ["a:b"], ["x/y"]]);
    }

    /// <summary>On Windows a path can begin with a drive or a server and has two kinds of slashes. These methods have no model there.</summary>
    [Fact]
    public void Names_in_a_path_have_a_model_where_only_a_slash_separates_them()
    {
        if (OperatingSystem.IsWindows())
        {
            string[] all = [nameof(TextAndPathSamples.PathGetFileNameString), nameof(TextAndPathSamples.PathGetFileNameSpan), nameof(TextAndPathSamples.PathGetExtensionString), nameof(TextAndPathSamples.PathGetFileNameWithoutExtensionString)];
            Assert.All(all, static name => Assert.Throws<NotModeledException>(() => new CodeModels().AddWithCondition(Method(CodeLibrary.Beside(ThisAssembly), name))));
            return;
        }

        object?[][] pathCases =
        [
            [null], [""], ["."], [".."], ["a."], [".a"], [".a.b"], ["a.b"],
            ["a/b"], ["a/b.c"], ["a/b."], ["a/.b"], ["a.b/c"], ["a/b/"],
            ["/"], ["//"], ["///"], ["a\\b"], ["a.b\\c"], ["C:a.txt"], ["C:foo"], ["foo\0bar.txt"],
        ];
        Verify(nameof(TextAndPathSamples.PathGetFileNameString), pathCases);
        Verify(nameof(TextAndPathSamples.PathGetFileNameSpan), pathCases);
        Verify(nameof(TextAndPathSamples.PathGetExtensionString), pathCases);
        Verify(nameof(TextAndPathSamples.PathGetExtensionSpan), pathCases);
        Verify(nameof(TextAndPathSamples.PathGetFileNameWithoutExtensionString), pathCases);
        Verify(nameof(TextAndPathSamples.PathGetFileNameWithoutExtensionSpan), pathCases);
        Verify(nameof(TextAndPathSamples.PathTrimEndingSepSpan), pathCases);

        object?[][] charArrCases =
        [
            [EmptyChars],
            ["a/b.txt".ToCharArray()],
            ["a.b/c".ToCharArray()],
            [SlashDotChars],
        ];
        Verify(nameof(TextAndPathSamples.PathGetFileNameMutableArray), charArrCases);
        Verify(nameof(TextAndPathSamples.PathGetExtensionMutableArray), charArrCases);

        Verify(nameof(TextAndPathSamples.PathMatchesExtension), [
            [null, ""],
            ["dir/file.txt", ".txt"],
            ["dir/file.txt", ".bin"],
            ["dir/file.", ""],
            ["dir/.env", ".env"],
        ]);
    }

    [Fact]
    public void System_Text_Ascii_methods_agree_with_dotnet_including_simd_lengths_and_non_ascii_rejection()
    {
        Verify(nameof(TextAndPathSamples.AsciiIsValidByte), [
            [(byte)0x00], [(byte)0x41], [(byte)0x7F], [(byte)0x80], [(byte)0xFF],
        ]);
        Verify(nameof(TextAndPathSamples.AsciiIsValidChar), [
            ['\u0000'], ['A'], ['\u007F'], ['\u0080'], ['\u017F'], ['\uFFFF'],
        ]);

        byte[] emptyBytes = [];
        byte[] asciiBytes = "Hello, World! 0123456789-AbCdEfGhIjKlMnOpQrStUvWxYz"u8.ToArray();
        byte[] asciiLowerBytes = "hello, world! 0123456789-abcdefghijklmnopqrstuvwxyz"u8.ToArray();
        byte[] nonAsciiAtEnd = [.. asciiBytes, 0x80];
        byte[] nonAsciiAtMid = [.. asciiBytes[..17], 0xE0, .. asciiBytes[18..]];

        Verify(nameof(TextAndPathSamples.AsciiIsValidByteSpan), [
            [emptyBytes], [asciiBytes], [nonAsciiAtEnd], [nonAsciiAtMid], [(byte[])[0x80]],
        ]);
        Verify(nameof(TextAndPathSamples.AsciiIsValidCharSpan), [
            [null], [""], ["Hello, World! 0123456789-AbCdEfGhIjKlMnOpQrStUvWxYz"], ["abc\u0080def"], ["\u017F"],
        ]);

        Verify(nameof(TextAndPathSamples.AsciiEqualsBytes), [
            [emptyBytes, emptyBytes],
            [asciiBytes, asciiBytes],
            [asciiBytes, asciiLowerBytes],
            [(byte[])[0x80], (byte[])[0x80]],
            [nonAsciiAtEnd, nonAsciiAtEnd],
            [(byte[])[65], (byte[])[65, 66]],
        ]);
        Verify(nameof(TextAndPathSamples.AsciiEqualsByteChar), [
            [emptyBytes, ""],
            [(byte[])[65, 66], "AB"],
            [(byte[])[65, 66], "ab"],
            [(byte[])[0x80], "\u0080"],
            [(byte[])[65], "\u0141"],
        ]);
        Verify(nameof(TextAndPathSamples.AsciiEqualsCharByte), [
            ["AB", (byte[])[65, 66]],
            ["\u0141", (byte[])[65]],
            ["\u0080", (byte[])[0x80]],
        ]);
        Verify(nameof(TextAndPathSamples.AsciiEqualsChars), [
            ["Hello", "Hello"],
            ["Hello", "hello"],
            ["\u0080", "\u0080"],
            [null, ""],
        ]);

        Verify(nameof(TextAndPathSamples.AsciiEqualsIgnoreCaseBytes), [
            [emptyBytes, emptyBytes],
            [asciiBytes, asciiLowerBytes],
            [nonAsciiAtEnd, nonAsciiAtEnd],
            [(byte[])[0xC0], (byte[])[0xE0]],
            [(byte[])[0x80], (byte[])[0x80]],
            [(byte[])[0x40], (byte[])[0x60]],
            [(byte[])[0x5B], (byte[])[0x7B]],
        ]);
        Verify(nameof(TextAndPathSamples.AsciiEqualsIgnoreCaseByteChar), [
            [asciiBytes, "hello, world! 0123456789-abcdefghijklmnopqrstuvwxyz"],
            [(byte[])[0x80], "\u0080"],
            [(byte[])[65], "\u0161"],
        ]);
        Verify(nameof(TextAndPathSamples.AsciiEqualsIgnoreCaseCharByte), [
            ["HeLLo", "hello"u8.ToArray()],
            ["\u0080", (byte[])[0x80]],
        ]);
        Verify(nameof(TextAndPathSamples.AsciiEqualsIgnoreCaseChars), [
            ["HeLLo-123", "hello-123"],
            ["\u0080", "\u0080"],
            ["\u017F", "s"],
            ["\u017F", "\u017F"],
        ]);

        Verify(nameof(TextAndPathSamples.AsciiToLowerBytes), [
            [emptyBytes, emptyBytes, 0],
            [asciiBytes, new byte[asciiBytes.Length], 0],
            [asciiBytes, new byte[10], 0],
            [nonAsciiAtMid, new byte[nonAsciiAtMid.Length], 0],
            [nonAsciiAtMid, new byte[17], 0],
            [nonAsciiAtMid, new byte[18], 0],
            [(byte[])[0x80, 65], emptyBytes, 0],
        ]);
        Verify(nameof(TextAndPathSamples.AsciiToUpperBytes), [
            [emptyBytes, emptyBytes, 0],
            [asciiLowerBytes, new byte[asciiLowerBytes.Length], 0],
            [asciiLowerBytes, new byte[5], 0],
            [nonAsciiAtEnd, new byte[nonAsciiAtEnd.Length], 0],
        ]);
        Verify(nameof(TextAndPathSamples.AsciiToLowerChars), [
            [EmptyChars, EmptyChars, 0],
            ["AbCdEf123!@#[{".ToCharArray(), new char[16], 0],
            ["AbCdEf".ToCharArray(), new char[3], 0],
            ["Ab\u017FCd".ToCharArray(), new char[5], 0],
        ]);
        Verify(nameof(TextAndPathSamples.AsciiToUpperFromString), [
            [null, EmptyChars, 0],
            ["aBcDeF-9", new char[10], 0],
            ["aBcDeF", new char[2], 0],
            ["aB\u0080c", new char[4], 0],
        ]);
        Verify(nameof(TextAndPathSamples.AsciiToLowerByteToChar), [
            [asciiBytes, new char[asciiBytes.Length], 0],
            [nonAsciiAtMid, new char[nonAsciiAtMid.Length], 0],
            [asciiBytes, new char[4], 0],
        ]);
        Verify(nameof(TextAndPathSamples.AsciiToUpperCharToByte), [
            ["aBcDeF0123456789xyz", new byte[20], 0],
            ["aB\u0141c", new byte[4], 0],
            ["aBcDeF", new byte[3], 0],
        ]);
        Verify(nameof(TextAndPathSamples.AsciiFromUtf16), [
            ["AbC123", new byte[8], 0],
            ["AbC123", new byte[2], 0],
            ["Ab\u0080C", new byte[4], 0],
        ]);
        Verify(nameof(TextAndPathSamples.AsciiToUtf16), [
            [asciiBytes, new char[asciiBytes.Length], 0],
            [asciiBytes, new char[6], 0],
            [nonAsciiAtMid, new char[nonAsciiAtMid.Length], 0],
        ]);
        Verify(nameof(TextAndPathSamples.AsciiToLowerInPlaceBytes), [
            [emptyBytes, 0],
            [asciiBytes, 0],
            [nonAsciiAtMid, 0],
            [(byte[])[0x80], 0],
        ]);
        Verify(nameof(TextAndPathSamples.AsciiToUpperInPlaceChars), [
            [EmptyChars, 0],
            ["aBcDeF0123456789xyz".ToCharArray(), 0],
            ["aBc\u017Fd".ToCharArray(), 0],
        ]);
        Verify(nameof(TextAndPathSamples.AsciiTrimSpan), [
            [null], [""], ["  \t\r\nhello \v\f"], ["   "], ["\u00A0a\u00A0"],
        ]);

        // Same-type Ascii.ToLower requires Dotnet.DifferentPlaces; mixed byte->char, string->char[], and InPlace do not.
        using CodeLibrary library = CodeLibrary.Beside(ThisAssembly);
        CodeAssembly assembly = library.Open(ThisAssembly);
        CilMethod sameType = Assert.Single(CodeModels.Find(assembly, "Diesis.Proving.Tests.TextAndPathSamples." + nameof(TextAndPathSamples.AsciiToLowerBytesLocal)));
        Assert.Equal("two references that may be to one place", Assert.Throws<NotModeledException>(() => new CodeModels().Add(sameType)).Construct);
        var models = new CodeModels();
        Assert.EndsWith(".when", models.AddWithCondition(sameType), StringComparison.Ordinal);
        Assert.Contains("Dotnet.DifferentPlaces \"source\" \"destination\"", models.Write(), StringComparison.Ordinal);

        foreach (string noCond in (string[])[
            nameof(TextAndPathSamples.AsciiToLowerByteToCharLocal),
            nameof(TextAndPathSamples.AsciiToUpperFromStringLocal),
            nameof(TextAndPathSamples.AsciiToLowerInPlaceBytesLocal),
            nameof(TextAndPathSamples.AsciiFromUtf16Local),
            nameof(TextAndPathSamples.AsciiToUtf16Local),
        ])
        {
            CilMethod m = Assert.Single(CodeModels.Find(assembly, "Diesis.Proving.Tests.TextAndPathSamples." + noCond));
            new CodeModels().Add(m);
        }
    }

    [Fact]
    public void Proven_ascii_ToLowerInvariant_and_ToUpperInvariant_agree_with_dotnet()
    {
        Verify(nameof(TextAndPathSamples.CharToLowerConstAscii), [[]]);

        object?[][] charCases =
        [
            ['\u0000'], ['@'], ['A'], ['M'], ['Z'], ['['], ['`'], ['a'], ['z'], ['{'], ['\u007F'],
            ['\u0080'], ['\u017F'], ['Ä'], ['ß'], ['\uFFFF'],
        ];
        Verify(nameof(TextAndPathSamples.CharToUpperGuardedLe), charCases);
        Verify(nameof(TextAndPathSamples.CharToLowerGuardedIsAscii), charCases);
        Verify(nameof(TextAndPathSamples.CharToUpperGuardedAsciiValid), charCases);
        Verify(nameof(TextAndPathSamples.CharToLowerGuardedIsAsciiLetter), charCases);
        Verify(nameof(TextAndPathSamples.CharToLowerGuardedRange), charCases);
        Verify(nameof(TextAndPathSamples.CharToUpperGuardedMask), charCases);
        Verify(nameof(TextAndPathSamples.CharToLowerEarlyExit), charCases);
        Verify(nameof(TextAndPathSamples.CharToLowerFromMaskedByte), [
            [(byte)0x00], [(byte)0x41], [(byte)0x5A], [(byte)0xC1], [(byte)0xFF],
        ]);
        Verify(nameof(TextAndPathSamples.SumLoweredAsciiChars), [
            [null], [""], ["AbC-019"], ["Ab\u017FC"],
        ]);

        Verify(nameof(TextAndPathSamples.StringToLowerConstAscii), [[]]);
        Verify(nameof(TextAndPathSamples.StringToUpperConstEmpty), [[]]);
        Verify(nameof(TextAndPathSamples.StringToLowerGuardedAscii), [
            [null],
            [""],
            ["Hello, World! 0123"],
            ["ABC\u017F"],
            ["äöü"],
        ]);
        Verify(nameof(TextAndPathSamples.StringTrimAndUpperGuardedAscii), [
            [null],
            [""],
            ["  \tHeLLo\r\n "],
            ["  \u017F  "],
        ]);
        if (!OperatingSystem.IsWindows())
        {
            Verify(nameof(TextAndPathSamples.PathExtensionLowerGuardedAscii), [
                [null],
                [""],
                ["/dir/File.TXT"],
                ["/dir/file."],
                ["/dir/file.\u017F"],
            ]);
        }
        Verify(nameof(TextAndPathSamples.StringLowerAfterEqualsIgnoreCase), [
            [null, "abc"],
            ["AbC", "abc"],
            ["AbC", "def"],
            ["\u017F", "\u017F"],
        ]);

        Verify(nameof(TextAndPathSamples.SpanToLowerFromConstAscii), [
            [EmptyChars],
            ["ZZZZZZ".ToCharArray()],
            ["ZZ".ToCharArray()],
        ]);
        Verify(nameof(TextAndPathSamples.SpanToUpperGuardedAscii), [
            [EmptyChars, EmptyChars],
            ["aBc".ToCharArray(), "zzzz".ToCharArray()],
            ["aBc".ToCharArray(), "zz".ToCharArray()],
            ["a\u017Fc".ToCharArray(), "zzzz".ToCharArray()],
        ]);
    }

    [Fact]
    public void What_is_known_to_be_ASCII_is_so_after_it_was_changed()
    {
        Verify(nameof(TextAndPathSamples.StringLowerAndUpperAgain), [[null], [""], ["aBc-9"], ["a\u017F"]]);
        Verify(nameof(TextAndPathSamples.SpanOfTrimmedToLower), [[null, EmptyChars], [" ABc ", "zzzz".ToCharArray()], [" ABc ", "zz".ToCharArray()], ["\u212A", "zz".ToCharArray()]]);
        Verify(nameof(TextAndPathSamples.ReplacedAndUpper), [[null], [""], ["a b ca"], ["a\u017F"]]);
        Verify(nameof(TextAndPathSamples.UpperIntoTooFew), [["abc".ToCharArray(), "zz".ToCharArray()], ["a\u017F".ToCharArray(), EmptyChars], [EmptyChars, EmptyChars]]);
        object?[][] letters = [['\0'], ['a'], ['Z'], ['z'], ['\u007F'], ['\u0080'], ['\u00E9'], ['\u017F'], ['\u0161'], ['\uFFFF']];
        Verify(nameof(TextAndPathSamples.CharToUpperGuardedShift), letters);
        Verify(nameof(TextAndPathSamples.ByteToUpperGuardedBit), [[(byte)0], [(byte)'a'], [(byte)'z'], [(byte)127], [(byte)128], [(byte)0xE9], [(byte)255]]);
    }

    /// <summary>.NET has a limit for the length of a text, and whoever catches the end of the memory sees it. A part of a text stays below it.</summary>
    [Fact]
    public void A_text_that_is_no_longer_can_be_made_where_the_end_of_the_memory_is_caught()
    {
        Verify(nameof(TextAndPathSamples.TrimsInATry), [["  ab ", 1], ["  ab ", 0], ["", 0], ["", 3]]);
        Verify(nameof(TextAndPathSamples.TrimsWhereAConditionAsks), [["  ab xx", 1], ["-ab-", 0], ["-abc-", 0], ["", 3]]);
        Verify(nameof(TextAndPathSamples.ReplacesInATry), [["xa", 1], ["xa", 0], ["", 2]]);
        if (!OperatingSystem.IsWindows()) Verify(nameof(TextAndPathSamples.NamesInATry), [["/a/bcd", 2], ["/a/bcd", 0], ["/", 0]]);
    }

    /// <summary>A delegate of <c>Trim</c> gives a part of the array too.</summary>
    [Fact]
    public void A_delegate_can_give_a_part_of_what_it_is_given()
    {
        object?[][] cases = [[EmptyChars], ["  ".ToCharArray()], [" a b\t".ToCharArray()], ["/x/ yz".ToCharArray()]];
        Verify(nameof(TextAndPathSamples.TrimsByDelegate), cases);
        Verify(nameof(TextAndPathSamples.OwnTrimByDelegate), cases);
        if (!OperatingSystem.IsWindows()) Verify(nameof(TextAndPathSamples.NamesByDelegate), cases);
        Verify(nameof(TextAndPathSamples.BoundTrims), [["", 'a'], ["  a b a ", 'a'], ["aab", 'a']]);
        Verify(nameof(TextAndPathSamples.BoundReplaces), [["a.b", ".", "::"], ["a.b", "", "x"], ["a.b", "b", null]]);
    }

    [Fact]
    public void Nothing_is_made_with_a_length_below_zero() => Verify(nameof(TextAndPathSamples.FewerThanNone), [[null], ["ab"]]);

    /// <summary>Bytes can be shown as characters, and an <c>out int</c> can lie among them.</summary>
    [Theory]
    [InlineData(nameof(TextAndPathSamples.WidensInSpans), "\"source\" \"destination\"", "\"source\" \"written\"", "\"destination\" \"written\"")]
    [InlineData(nameof(TextAndPathSamples.LowersInPlaceOfASpan), "\"buffer\" \"written\"")]
    public void What_a_method_of_Ascii_reads_and_writes_has_to_be_apart(string method, params string[] pairs)
    {
        using CodeLibrary library = CodeLibrary.Beside(ThisAssembly);
        CilMethod outer = Method(library, method);
        // The one of .NET alone, too.
        string own = pairs.Length == 1 ? "System.Text.Ascii.ToLowerInPlace" : "System.Text.Ascii.ToUtf16";
        CilMethod inside = CodeModels.Find(outer.Assembly, own + ", System.Private.CoreLib").First(static m => m.Signature.ParameterTypes[0].Text.Contains("byte", StringComparison.Ordinal));
        foreach (CilMethod one in (CilMethod[])[outer, inside])
        {
            var models = new CodeModels();
            Assert.EndsWith(LeanNames.When, models.AddWithCondition(one), StringComparison.Ordinal);
            string text = models.Write().Replace("\"value\"", "\"buffer\"", StringComparison.Ordinal).Replace("\"bytesWritten\"", "\"written\"", StringComparison.Ordinal).Replace("\"charsWritten\"", "\"written\"", StringComparison.Ordinal);
            Assert.All(pairs, pair => Assert.Contains("DifferentPlaces " + pair, text, StringComparison.Ordinal));
        }
    }

    [Theory]
    [InlineData(nameof(TextAndPathSamples.RefusedWriteIntoTrimmedByDelegate), "a part of an array that is given back")]
    [InlineData(nameof(TextAndPathSamples.RefusedWriteAfterTrimByDelegate), "a part of an array in a method that changes such an array")]
    [InlineData(nameof(TextAndPathSamples.RefusedWriteAfterPathNameByDelegate), "a part of an array in a method that changes such an array")]
    [InlineData(nameof(TextAndPathSamples.RefusedPublicStaticCharArray), "a static field for an array that other code can change")]
    [InlineData(nameof(TextAndPathSamples.RefusedMutatedStaticCharArray), "a static field for an array that other code can change")]
    [InlineData(nameof(TextAndPathSamples.RefusedReturnTrimmedMutableSpan), "a part of an array that is given back")]
    [InlineData(nameof(TextAndPathSamples.RefusedWriteAfterTrimMutableSpan), "a part of an array in a method that changes such an array")]
    [InlineData(nameof(TextAndPathSamples.RefusedReturnPathGetFileNameMutable), "a part of an array that is given back")]
    [InlineData(nameof(TextAndPathSamples.RefusedWriteAfterPathGetExtensionMutable), "a part of an array in a method that changes such an array")]
    [InlineData(nameof(TextAndPathSamples.RefusedAsciiToLowerSameArray), "two references that may be to one place")]
    [InlineData(nameof(TextAndPathSamples.RefusedAsciiToLowerOverlappingSlice), "two references that may be to one place")]
    [InlineData(nameof(TextAndPathSamples.RefusedGuardedSpanToLowerSameArray), "two references that may be to one place")]
    [InlineData(nameof(TextAndPathSamples.RefusedStringToUpper), "the method System.String.ToUpper()")]
    [InlineData(nameof(TextAndPathSamples.RefusedUnconstrainedStringToLowerInvariant), "the method System.String.ToLowerInvariant()")]
    [InlineData(nameof(TextAndPathSamples.RefusedNonAsciiConstStringToUpperInvariant), "the method System.String.ToUpperInvariant()")]
    [InlineData(nameof(TextAndPathSamples.RefusedExceptionWithOutParam), "an exception that is given back")]
    [InlineData(nameof(TextAndPathSamples.RefusedUpperIntoTooFewOfItself), "two references that may be to one place")]
    [InlineData(nameof(TextAndPathSamples.RefusedLowerIntoTooFewOfItself), "two references that may be to one place")]
    [InlineData(nameof(TextAndPathSamples.RefusedReplacedByAnotherAndUpper), "the method System.String.ToUpperInvariant()")]
    [InlineData(nameof(TextAndPathSamples.RefusedReplacedByAnyTextAndUpper), "the method System.String.ToUpperInvariant()")]
    public void Unsafe_aliasing_or_locale_dependent_text_and_path_methods_are_refused(string method, string expectedConstruct)
    {
        using CodeLibrary library = CodeLibrary.Beside(ThisAssembly);
        CilMethod found = Method(library, method);
        NotModeledException problem = Assert.Throws<NotModeledException>(() => new CodeModels().AddWithCondition(found));
        // On Windows it is refused for the path already.
        if (!OperatingSystem.IsWindows() || !method.Contains("Path", StringComparison.Ordinal)) Assert.Equal(expectedConstruct, problem.Construct);
    }

    [Theory]
    [InlineData(nameof(TextAndPathSamples.RefusedPathGetFullPath))]
    [InlineData(nameof(TextAndPathSamples.RefusedUnconstrainedCharToUpperInvariant))]
    [InlineData(nameof(TextAndPathSamples.RefusedNonAsciiConstCharToUpperInvariant))]
    [InlineData(nameof(TextAndPathSamples.RefusedNonAsciiBoundCharToLowerInvariant))]
    [InlineData(nameof(TextAndPathSamples.RefusedUnconstrainedSpanToLowerInvariant))]
    public void Unconstrained_non_ascii_casing_and_OS_dependent_Path_methods_are_refused(string method)
    {
        using CodeLibrary library = CodeLibrary.Beside(ThisAssembly);
        CilMethod found = Method(library, method);
        Assert.Throws<NotModeledException>(() => new CodeModels().AddWithCondition(found));
    }

    private static CilMethod Method(CodeLibrary library, string name) => Assert.Single(CodeModels.Find(library.Open(ThisAssembly), "Diesis.Proving.Tests.TextAndPathSamples." + name));

    private static void Verify(string methodName, object?[][] cases)
    {
        using CodeLibrary library = CodeLibrary.Beside(ThisAssembly);
        CodeAssembly assembly = library.Open(ThisAssembly);
        CilMethod cil = Assert.Single(CodeModels.Find(assembly, "Diesis.Proving.Tests.TextAndPathSamples." + methodName));
        var models = new CodeModels();
        models.AddWithCondition(cil);
        MethodModel model = models.Methods.Single(m => m.Model.Method.Equals(cil)).Model;
        MethodBase compiled = CompiledCodeSupport.Loaded(typeof(TextAndPathSamples).Assembly, cil);
        var runner = new ModelRunner(models);
        foreach (object?[] input in cases)
        {
            object?[] cloned = [.. input.Select(CloneValue)];
            (ModelValue[] given, ModelValue? result, string? exception) = CompiledCodeSupport.RunCompiled(model, compiled, cloned, static place => Assert.Fail($"unexpected change in {place}"));
            ModelEnd end = runner.Follow(model, [.. given.Select(ModelRunner.OfConstant)], Steps);
            Assert.True(end.Ended, $"{methodName}: model did not finish within {Steps} steps");
            string wanted = exception ?? ModelRunner.Text(result is null ? null : ModelRunner.OfConstant(result));
            string got = end.Exception ?? ModelRunner.Text(end.Result);
            Assert.True(wanted == got, $"{methodName}: model gives {got}, .NET gives {wanted}");
        }
    }

    private static object? CloneValue(object? value) => value is Array arr ? (Array)arr.Clone() : value;
}
