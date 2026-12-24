// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Numerics;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// Arithmetic on numerals of many words. Every result is compared with one made digit by digit
/// here, from bytes, so that no routine under test and no operator of BigInteger is its own judge.
/// </summary>
public sealed class Round39Slot311Tests
{
    private static BigInteger FromWords(params ulong[] words)
    {
        byte[] bytes = new byte[words.Length * 8 + 1];
        for (int i = 0; i < words.Length * 8; i++) bytes[i] = (byte)(words[i / 8] >> (8 * (i % 8)));
        return new BigInteger(bytes);
    }

    private static byte[] Digits(BigInteger value) => value.ToByteArray(isUnsigned: true);

    private static BigInteger ByDigits(BigInteger x, BigInteger y, Func<int, int, int> digit)
    {
        byte[] a = Digits(x), b = Digits(y);
        byte[] sum = new byte[Math.Max(a.Length, b.Length) + 2];
        int carry = 0;
        for (int i = 0; i < sum.Length; i++)
        {
            int whole = digit(i < a.Length ? a[i] : 0, i < b.Length ? b[i] : 0) + carry;
            sum[i] = (byte)whole;
            carry = whole >> 8;
        }
        return new BigInteger(sum, isUnsigned: true);
    }

    private static BigInteger ProductByDigits(BigInteger x, BigInteger y)
    {
        byte[] a = Digits(x), b = Digits(y);
        byte[] product = new byte[a.Length + b.Length + 1];
        for (int i = 0; i < a.Length; i++)
        {
            if (a[i] == 0) continue;
            int carry = 0;
            for (int j = 0; j < b.Length || carry != 0; j++)
            {
                int whole = product[i + j] + (j < b.Length ? a[i] * b[j] : 0) + carry;
                product[i + j] = (byte)whole;
                carry = whole >> 8;
            }
        }
        return new BigInteger(product, isUnsigned: true);
    }

    private static ulong[] Random(Random random, int words, int oneIn)
    {
        ulong[] made = new ulong[words];
        for (int i = 0; i < words; i++)
            if (random.Next(oneIn) == 0) made[i] = random.Next(4) == 0 ? ulong.MaxValue : (ulong)random.NextInt64() << 1 | 1;
        if (words > 0 && made[^1] == 0) made[^1] = 1;
        return made;
    }

    private static List<BigInteger> Numbers()
    {
        var random = new Random(311);
        var numbers = new List<BigInteger> { 0, 1, ulong.MaxValue };
        foreach (int words in (int[])[2, 5, 13, 31, 32, 33, 34, 35, 36, 67, 130])
        {
            numbers.Add(FromWords(Random(random, words, 1)));
            numbers.Add(FromWords(Random(random, words, 9)));
            ulong[] ones = new ulong[words];
            Array.Fill(ones, ulong.MaxValue);
            numbers.Add(FromWords(ones));
        }
        return numbers;
    }

    [Fact]
    public void Every_operation_agrees_with_one_made_digit_by_digit()
    {
        List<BigInteger> numbers = Numbers();
        foreach (BigInteger x in numbers)
            foreach (BigInteger y in numbers)
            {
                Assert.Equal(ByDigits(x, y, (a, b) => a & b), LargeNat.And(x, y));
                Assert.Equal(ByDigits(x, y, (a, b) => a | b), LargeNat.Or(x, y));
                Assert.Equal(ByDigits(x, y, (a, b) => a ^ b), LargeNat.Xor(x, y));
                Assert.Equal(ByDigits(x, y, (a, b) => a + b), LargeNat.Add(x, y));
                Assert.Equal(ProductByDigits(x, y), LargeNat.Multiply(x, y));
                // The one number that gives the sum back, by an addition made here.
                BigInteger sum = ByDigits(x, y, (a, b) => a + b);
                Assert.Equal(x, LargeNat.Subtract(sum, y));
                Assert.Equal(y, LargeNat.Subtract(sum, x));
            }
    }

    [Fact]
    public void A_borrow_runs_through_every_word_from_any_place()
    {
        foreach (int words in (int[])[32, 33, 41])
            for (int at = 0; at < words; at++)
            {
                ulong[] power = new ulong[words + 1], one = new ulong[words], rest = new ulong[words];
                power[words] = 1;
                one[at] = 1;
                Array.Fill(rest, ulong.MaxValue, at, words - at);
                Assert.Equal(FromWords(rest), LargeNat.Subtract(FromWords(power), FromWords(one)));
                Assert.Equal(FromWords(power), LargeNat.Add(FromWords(rest), FromWords(one)));
            }
    }

    [Fact]
    public void A_carry_runs_through_every_word_and_past_the_last()
    {
        foreach (int words in (int[])[31, 32, 33, 40])
        {
            ulong[] ones = new ulong[words], power = new ulong[words + 1];
            Array.Fill(ones, ulong.MaxValue);
            power[words] = 1;
            Assert.Equal(FromWords(power), LargeNat.Add(FromWords(ones), 1));
            Assert.Equal(FromWords(power), LargeNat.Add(1, FromWords(ones)));

            // (2^k - 1)^2 = 2^2k - 2^(k+1) + 1 has the largest carry in every place.
            ulong[] square = new ulong[2 * words];
            square[0] = 1;
            for (int i = words; i < 2 * words; i++) square[i] = i == words ? ulong.MaxValue - 1 : ulong.MaxValue;
            Assert.Equal(FromWords(square), LargeNat.Multiply(FromWords(ones), FromWords(ones)));
        }
    }

    [Fact]
    public void One_word_at_any_place_of_a_long_factor_is_not_lost()
    {
        const int words = 70;
        BigInteger other = FromWords(0x123456789ABCDEFUL, ulong.MaxValue, 7);
        for (int at = 0; at < words; at++)
        {
            ulong[] sparse = new ulong[words], moved = new ulong[words + 4];
            sparse[at] = 1;
            sparse[^1] |= 1;
            moved[at] = 0x123456789ABCDEFUL;
            moved[at + 1] = ulong.MaxValue;
            moved[at + 2] = 7;
            ulong[] last = new ulong[words + 4];
            last[words - 1] = 0x123456789ABCDEFUL;
            last[words] = ulong.MaxValue;
            last[words + 1] = 7;
            BigInteger expected = at == words - 1 ? FromWords(last) : ByDigits(FromWords(moved), FromWords(last), (a, b) => a + b);
            Assert.Equal(expected, LargeNat.Multiply(FromWords(sparse), other));
            Assert.Equal(expected, LargeNat.Multiply(other, FromWords(sparse)));
        }
    }

    [Fact]
    public void The_largest_size_and_the_one_past_it_give_the_same_kind_of_result()
    {
        foreach (int words in (int[])[LargeNat.MostWords, LargeNat.MostWords + 1])
        {
            ulong[] sparse = new ulong[words];
            sparse[0] = sparse[^1] = 0x8000000000000001UL;
            BigInteger x = FromWords(sparse), y = FromWords(3, 1);
            Assert.Equal(ProductByDigits(x, y), LargeNat.Multiply(x, y));
            Assert.Equal(ByDigits(x, y, (a, b) => a + b), LargeNat.Add(x, y));
            Assert.Equal(ByDigits(x, y, (a, b) => a & b), LargeNat.And(x, y));
            Assert.Equal(ByDigits(x, y, (a, b) => a | b), LargeNat.Or(x, y));
            Assert.Equal(ByDigits(x, y, (a, b) => a ^ b), LargeNat.Xor(x, y));
        }
    }

    /// <summary>What a rented buffer held before must not show in a later, smaller result.</summary>
    [Fact]
    public void A_buffer_used_before_leaves_nothing_behind()
    {
        ulong[] ones = new ulong[60];
        Array.Fill(ones, ulong.MaxValue);
        BigInteger full = FromWords(ones);
        ulong[] sparse = new ulong[40];
        sparse[^1] = 1;
        BigInteger x = FromWords(sparse);
        for (int i = 0; i < 4; i++)
        {
            Assert.NotEqual(BigInteger.Zero, LargeNat.Multiply(full, full));
            Assert.Equal(ByDigits(x, 1, (a, b) => a + b), LargeNat.Add(x, 1));
            Assert.NotEqual(BigInteger.Zero, LargeNat.Multiply(full, full));
            Assert.Equal(ProductByDigits(x, 5), LargeNat.Multiply(x, 5));
            Assert.NotEqual(BigInteger.Zero, LargeNat.Multiply(full, full));
            Assert.Equal(BigInteger.Zero, LargeNat.And(x, 5));
        }
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void Both_kernels_compute_and_refuse_with_large_numerals(bool useValueChecker)
    {
        LeanCorePrelude core = LeanCorePrelude.Load(useValueChecker);
        ExprArena a = core.Arena;
        ExprId Apply(string op, BigInteger x, BigInteger y)
            => a.App(a.App(a.Const(core.N("Nat", op), ReadOnlySpan<LevelId>.Empty), a.NatLit(x)), a.NatLit(y));

        var random = new Random(39);
        BigInteger x = FromWords(Random(random, 80, 9)), y = FromWords(Random(random, 13, 1)), z = FromWords(Random(random, 80, 1));
        (string Op, BigInteger X, BigInteger Y, BigInteger Value)[] cases =
        [
            ("mul", x, y, ProductByDigits(x, y)), ("mul", y, x, ProductByDigits(x, y)), ("mul", x, z, ProductByDigits(x, z)),
            ("add", x, z, ByDigits(x, z, (p, q) => p + q)), ("add", y, z, ByDigits(y, z, (p, q) => p + q)),
            ("land", x, z, ByDigits(x, z, (p, q) => p & q)), ("lor", x, y, ByDigits(x, y, (p, q) => p | q)),
            ("xor", x, z, ByDigits(x, z, (p, q) => p ^ q)), ("sub", ByDigits(x, z, (p, q) => p + q), z, x), ("sub", y, z, 0),
        ];
        foreach ((string op, BigInteger left, BigInteger right, BigInteger value) in cases)
        {
            Assert.True(core.Tc.IsDefEq(Apply(op, left, right), a.NatLit(value)), op);
            Assert.False(core.Tc.IsDefEq(Apply(op, left, right), a.NatLit(value + 1)), op);
            Assert.False(core.Tc.IsDefEq(Apply(op, left, right), a.NatLit(value + (BigInteger.One << 4000))), op);
        }
    }
}
