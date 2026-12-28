// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Buffers;
using System.Numerics;
using System.Runtime.InteropServices;
using System.Runtime.Intrinsics;

namespace Diesis;

/// <summary>
/// Arithmetic on numerals of many machine words, where the general routines of
/// <see cref="BigInteger"/> cost several times what the operation needs.
/// </summary>
/// <remarks>
/// Every method returns exactly what the operator of <see cref="BigInteger"/> returns for the
/// same operands, and hands small operands and unusual shapes to that operator. The operands
/// are natural numbers, so there are no signs to extend: a word past the end of one is zero.
/// The scratch buffers are rented, filled before they are read and returned; no digit of one
/// call can reach another.
/// </remarks>
internal static class LargeNat
{
    /// <summary>Below this many words in the longer operand the copies cost more than they save.</summary>
    internal const int LeastWords = 32;

    /// <summary>Above this size a copy of the digits would cost more memory than it is worth.</summary>
    internal const int MostWords = 1 << 17;

    /// <summary>
    /// A factor this long is where dividing the product into smaller ones begins to pay. No more
    /// single products than such a factor needs are made here, so a dense pair stays with
    /// <see cref="BigInteger"/>.
    /// </summary>
    private const int LongestShortFactor = 32;

    private static int Words(BigInteger value) => (value.GetByteCount(isUnsigned: true) + 7) >> 3;

    private static bool Fits(int longer) => longer is >= LeastWords and <= MostWords;

    private static void Read(BigInteger value, Span<ulong> words)
    {
        Span<byte> bytes = MemoryMarshal.AsBytes(words);
        if (!BitConverter.IsLittleEndian || !value.TryWriteBytes(bytes, out int written, isUnsigned: true))
            throw new InvalidOperationException("A numeral did not fit the words counted for it.");
        bytes[written..].Clear();
    }

    private static BigInteger Made(ReadOnlySpan<ulong> words)
        => new(MemoryMarshal.AsBytes(words), isUnsigned: true);

    public static BigInteger And(BigInteger x, BigInteger y) => Combine(x, y, Operation.And);

    public static BigInteger Or(BigInteger x, BigInteger y) => Combine(x, y, Operation.Or);

    public static BigInteger Xor(BigInteger x, BigInteger y) => Combine(x, y, Operation.Xor);

    private enum Operation { And, Or, Xor }

    private static BigInteger General(BigInteger x, BigInteger y, Operation operation) => operation switch
    {
        Operation.And => x & y,
        Operation.Or => x | y,
        _ => x ^ y,
    };

    private static BigInteger Combine(BigInteger x, BigInteger y, Operation operation)
    {
        int n = Words(x), m = Words(y);
        if (!BitConverter.IsLittleEndian || !Fits(Math.Max(n, m))) return General(x, y, operation);
        if (n < m) (x, y, n, m) = (y, x, m, n);

        ulong[] rented = ArrayPool<ulong>.Shared.Rent(n + m);
        try
        {
            Span<ulong> a = rented.AsSpan(0, n), b = rented.AsSpan(n, m), low = a[..m];
            Read(x, a);
            Read(y, b);
            int done = 0;
            Span<Vector256<ulong>> left = MemoryMarshal.Cast<ulong, Vector256<ulong>>(low);
            ReadOnlySpan<Vector256<ulong>> right = MemoryMarshal.Cast<ulong, Vector256<ulong>>(b)[..left.Length];
            switch (operation)
            {
                case Operation.And:
                    for (int i = 0; i < left.Length; i++) left[i] &= right[i];
                    for (done = left.Length * 4; done < low.Length; done++) low[done] &= b[done];
                    return Made(low);
                case Operation.Or:
                    for (int i = 0; i < left.Length; i++) left[i] |= right[i];
                    for (done = left.Length * 4; done < low.Length; done++) low[done] |= b[done];
                    return Made(a);
                default:
                    for (int i = 0; i < left.Length; i++) left[i] ^= right[i];
                    for (done = left.Length * 4; done < low.Length; done++) low[done] ^= b[done];
                    return Made(a);
            }
        }
        finally { ArrayPool<ulong>.Shared.Return(rented); }
    }

    /// <summary>The sum, four words at a time.</summary>
    public static BigInteger Add(BigInteger x, BigInteger y)
    {
        int n = Words(x), m = Words(y);
        if (!BitConverter.IsLittleEndian || !Fits(Math.Max(n, m))) return x + y;
        if (n < m) (x, y, n, m) = (y, x, m, n);

        ulong[] rented = ArrayPool<ulong>.Shared.Rent(n + 1 + m);
        try
        {
            Span<ulong> a = rented.AsSpan(0, n + 1), b = rented.AsSpan(n + 1, m), low = a[..m];
            Read(x, a);
            Read(y, b);
            uint carry = 0;
            Span<Vector256<ulong>> left = MemoryMarshal.Cast<ulong, Vector256<ulong>>(low);
            ReadOnlySpan<Vector256<ulong>> right = MemoryMarshal.Cast<ulong, Vector256<ulong>>(b)[..left.Length];
            Vector256<ulong> place = Vector256.Create(1UL, 2, 4, 8);
            for (int i = 0; i < left.Length; i++)
            {
                Vector256<ulong> sum = left[i] + right[i];
                // One bit for each word: which words overflowed, and which are all ones and pass a
                // carry on. No word is both. Adding the two lets a carry run through the full words.
                uint over = Vector256.LessThan(sum, right[i]).ExtractMostSignificantBits();
                uint full = Vector256.Equals(sum, Vector256<ulong>.AllBitsSet).ExtractMostSignificantBits();
                uint takes = ((over << 1 | carry) + full) ^ full;
                carry = takes >> 4;
                if (takes != 0) sum -= Vector256.Equals(Vector256.Create((ulong)takes) & place, place);
                left[i] = sum;
            }
            for (int i = left.Length * 4; i < low.Length; i++)
            {
                ulong sum = low[i] + b[i], whole = sum + carry;
                carry = (sum < b[i] ? 1U : 0) + (whole < sum ? 1U : 0);
                low[i] = whole;
            }
            if (carry != 0)
            {
                // It runs through the words that are all ones. The word past the end of the
                // longer operand is zero and takes it at the latest.
                Span<ulong> above = a[m..];
                int full = above.IndexOfAnyExcept(ulong.MaxValue);
                above[..full].Clear();
                above[full]++;
            }
            return Made(a);
        }
        finally { ArrayPool<ulong>.Shared.Return(rented); }
    }

    /// <summary>The difference, four words at a time. <paramref name="y"/> must not be the larger.</summary>
    public static BigInteger Subtract(BigInteger x, BigInteger y)
    {
        int n = Words(x), m = Words(y);
        if (!BitConverter.IsLittleEndian || !Fits(n) || m > n) return x - y;

        ulong[] rented = ArrayPool<ulong>.Shared.Rent(n + m);
        try
        {
            Span<ulong> a = rented.AsSpan(0, n), b = rented.AsSpan(n, m), low = a[..m];
            Read(x, a);
            Read(y, b);
            uint borrow = 0;
            Span<Vector256<ulong>> left = MemoryMarshal.Cast<ulong, Vector256<ulong>>(low);
            ReadOnlySpan<Vector256<ulong>> right = MemoryMarshal.Cast<ulong, Vector256<ulong>>(b)[..left.Length];
            Vector256<ulong> place = Vector256.Create(1UL, 2, 4, 8);
            for (int i = 0; i < left.Length; i++)
            {
                // As in the sum: a word that fell below zero borrows, and a word of zero passes it on.
                Vector256<ulong> rest = left[i] - right[i];
                uint under = Vector256.LessThan(left[i], right[i]).ExtractMostSignificantBits();
                uint empty = Vector256.Equals(rest, Vector256<ulong>.Zero).ExtractMostSignificantBits();
                uint gives = ((under << 1 | borrow) + empty) ^ empty;
                borrow = gives >> 4;
                if (gives != 0) rest += Vector256.Equals(Vector256.Create((ulong)gives) & place, place);
                left[i] = rest;
            }
            for (int i = left.Length * 4; i < low.Length; i++)
            {
                ulong rest = low[i] - b[i], whole = rest - borrow;
                borrow = (low[i] < b[i] ? 1U : 0) + (rest < borrow ? 1U : 0);
                low[i] = whole;
            }
            if (borrow != 0)
            {
                // It runs through the words that are zero. The larger operand has one that is
                // not, or none is found and this throws.
                Span<ulong> above = a[m..];
                int empty = above.IndexOfAnyExcept(0UL);
                above[..empty].Fill(ulong.MaxValue);
                above[empty]--;
            }
            return Made(a);
        }
        finally { ArrayPool<ulong>.Shared.Return(rented); }
    }

    /// <summary>
    /// The product, by the words that are not zero of one factor. A bit mask over the rows of a
    /// table is a long number of nearly nothing but zeros.
    /// </summary>
    public static BigInteger Multiply(BigInteger x, BigInteger y)
    {
        int n = Words(x), m = Words(y);
        int longer = Math.Max(n, m);
        if (!BitConverter.IsLittleEndian || !Fits(longer)) return x * y;

        ulong[] rented = ArrayPool<ulong>.Shared.Rent(2 * (n + m));
        try
        {
            Span<ulong> a = rented.AsSpan(0, n), b = rented.AsSpan(n, m), product = rented.AsSpan(n + m, n + m);
            Read(x, a);
            Read(y, b);
            long byX = (long)NotZero(a) * m, byY = (long)NotZero(b) * n;
            if (Math.Min(byX, byY) > (long)LongestShortFactor * longer) return x * y;
            product.Clear();
            if (byX <= byY) AddProducts(a, b, product); else AddProducts(b, a, product);
            return Made(product);
        }
        finally { ArrayPool<ulong>.Shared.Return(rented); }
    }

    private static int NotZero(ReadOnlySpan<ulong> words)
    {
        ReadOnlySpan<Vector256<ulong>> blocks = MemoryMarshal.Cast<ulong, Vector256<ulong>>(words);
        Vector256<ulong> zeros = Vector256<ulong>.Zero;
        // A lane that is equal is all ones, which is one less than nothing.
        foreach (Vector256<ulong> block in blocks) zeros -= Vector256.Equals(block, Vector256<ulong>.Zero);
        int count = words.Length - (int)Vector256.Sum(zeros);
        for (int i = blocks.Length * 4; i < words.Length; i++) if (words[i] == 0) count--;
        return count;
    }

    private static void AddProducts(ReadOnlySpan<ulong> outer, ReadOnlySpan<ulong> inner, Span<ulong> product)
    {
        for (int i = 0; i < outer.Length; i++)
        {
            ulong factor = outer[i];
            if (factor == 0) continue;
            Span<ulong> row = product.Slice(i, inner.Length + 1);
            ulong carry = 0;
            int j = 0;
            for (; j < inner.Length && j < row.Length; j++)
            {
                // factor * word + carry + row is at most 2^128 - 1: the high word never overflows.
                ulong high = Math.BigMul(factor, inner[j], out ulong low);
                low += carry;
                if (low < carry) high++;
                ulong sum = row[j] + low;
                if (sum < low) high++;
                row[j] = sum;
                carry = high;
            }
            // Rows are added from the lowest up, so this word has not been written yet.
            row[j] = carry;
        }
    }
}
