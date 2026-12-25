// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System.Buffers;
using System;
using System.Collections.Generic;
using System.Numerics;
using System.Reflection;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// Powers and products with a power of two are computed by a shift, and a large numeral is
/// interned with one search. Every result is compared with one that repeated doubling and
/// long multiplication give, near each size where the representation changes, on both kernels.
/// </summary>
public sealed class Round34LargeNumeralTests
{
    private sealed class Lean(bool useValueChecker)
    {
        private readonly LeanCorePrelude _core = LeanCorePrelude.Load(useValueChecker);

        internal TypeChecker Tc => _core.Tc;
        internal ExprArena A => _core.Arena;
        internal ExprId Nat => A.Const(_core.Names.FromParts("Nat"), ReadOnlySpan<LevelId>.Empty);
        internal ExprId Lit(BigInteger n) => A.NatLit(n);

        internal ExprId Apply(string op, BigInteger a, BigInteger b)
            => A.App(A.App(A.Const(_core.N("Nat", op), ReadOnlySpan<LevelId>.Empty), Lit(a)), Lit(b));

        internal BigInteger Value(ExprId e)
        {
            ExprId r = Tc.Whnf(e);
            Assert.Equal(ExprKind.Lit, A.Kind(r));
            return A.Literal(r).AsBigInteger();
        }
    }

    // One bit set, without any of the operations under test.
    private static BigInteger Bit(int at)
    {
        byte[] bytes = new byte[at / 8 + 2];
        bytes[at / 8] = (byte)(1 << (at % 8));
        return new BigInteger(bytes);
    }

    private static BigInteger LongProduct(BigInteger x, BigInteger y)
    {
        BigInteger sum = BigInteger.Zero;
        for (; !y.IsZero; y >>= 1, x += x)
            if (!y.IsEven) sum += x;
        return sum;
    }

    private static BigInteger LongPower(BigInteger x, int k)
    {
        BigInteger product = BigInteger.One;
        for (int i = 0; i < k; i++) product = LongProduct(product, x);
        return product;
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void A_power_of_a_power_of_two_is_one_bit_in_its_place(bool useValueChecker)
    {
        var lean = new Lean(useValueChecker);
        foreach (int log in (int[])[0, 1, 2, 3, 31, 32, 33, 62, 63, 64, 65, 127, 128, 200])
            foreach (int k in (int[])[0, 1, 2, 3, 5, 31, 32, 63, 64, 65, 1000])
                Assert.Equal(Bit(log * k), lean.Value(lean.Apply("pow", Bit(log), k)));
        Assert.Equal(Bit(1_953_125), lean.Value(lean.Apply("pow", 2, 1_953_125)));
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void The_neighbours_of_a_power_of_two_are_not_taken_for_one(bool useValueChecker)
    {
        var lean = new Lean(useValueChecker);
        foreach (int log in (int[])[2, 32, 63, 64, 65, 128])
            foreach (BigInteger x in (BigInteger[])[Bit(log) - 1, Bit(log) + 1, Bit(log) + Bit(log - 1)])
                foreach (int k in (int[])[1, 2, 3, 7])
                {
                    BigInteger expected = LongPower(x, k);
                    Assert.Equal(expected, lean.Value(lean.Apply("pow", x, k)));
                    Assert.NotEqual(expected, lean.Value(lean.Apply("pow", Bit(log), k)));
                }
        Assert.Equal(BigInteger.Zero, lean.Value(lean.Apply("pow", 0, 70)));
        Assert.Equal(BigInteger.One, lean.Value(lean.Apply("pow", 0, 0)));
        Assert.Equal(BigInteger.One, lean.Value(lean.Apply("pow", 1, 70)));
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void A_product_agrees_with_long_multiplication(bool useValueChecker)
    {
        var lean = new Lean(useValueChecker);
        var sizes = new List<BigInteger> { 0, 1, 3 };
        foreach (int log in (int[])[1, 31, 32, 63, 64, 65, 200])
        {
            sizes.Add(Bit(log) - 1);
            sizes.Add(Bit(log));
            sizes.Add(Bit(log) + 1);
        }
        foreach (BigInteger x in sizes)
            foreach (BigInteger y in sizes)
                Assert.Equal(LongProduct(x, y), lean.Value(lean.Apply("mul", x, y)));
    }

    // The size rule is applied before anything is computed, at the same sizes for every base.
    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void The_size_rule_does_not_depend_on_how_a_result_is_computed(bool useValueChecker)
    {
        // A base of one word counts as eight bytes, however small it is.
        var lean = new Lean(useValueChecker);
        lean.Tc.MaxNatBytes = 64 * 8;
        Assert.Equal(Bit(64), lean.Value(lean.Apply("pow", 2, 64)));
        Assert.Equal(LongPower(3, 64), lean.Value(lean.Apply("pow", 3, 64)));
        foreach (int radix in (int[])[2, 3, 128, 255])
        {
            // A checker of its own, as a declined reduction stops partway.
            var own = new Lean(useValueChecker);
            own.Tc.MaxNatBytes = 64 * 8;
            Assert.Throws<BudgetExceededException>(() => own.Tc.Whnf(own.Apply("pow", radix, 65)));
        }
        foreach (BigInteger x in (BigInteger[])[Bit(300), Bit(300) + 1])
        {
            var own = new Lean(useValueChecker);
            own.Tc.MaxNatBytes = 64;
            Assert.Throws<BudgetExceededException>(() => own.Tc.Whnf(own.Apply("mul", x, Bit(300))));
        }
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void A_false_equation_between_large_numerals_is_refused(bool useValueChecker)
    {
        var lean = new Lean(useValueChecker);
        foreach (int k in (int[])[64, 65, 640, 100_000])
        {
            ExprId power = lean.Apply("pow", 2, k);
            Assert.True(lean.Tc.IsDefEq(power, lean.Lit(Bit(k))));
            Assert.False(lean.Tc.IsDefEq(power, lean.Lit(Bit(k) + 1)));
            Assert.False(lean.Tc.IsDefEq(power, lean.Lit(Bit(k) - 1)));
            Assert.False(lean.Tc.IsDefEq(power, lean.Lit(Bit(k - 1))));
            Assert.False(lean.Tc.IsDefEq(power, lean.Lit(Bit(k + 1))));
            Assert.False(lean.Tc.IsDefEq(lean.Apply("mul", Bit(k), 3), lean.Lit(Bit(k + 1) + Bit(k) + 1)));
        }
    }

#if DIESIS_V5
    /// <summary>
    /// The hash of a numeral reads all of it, however it was made. One that skipped a part
    /// would give no wrong answer, but numerals that differ there only would share a bucket.
    /// </summary>
    [Fact]
    public void Every_part_of_a_numeral_reaches_its_hash()
    {
        foreach (int bits in (int[])[65, 255, 256, 257, 511, 2047, 2048, 2049, 5000, 70_000, 8 << 20, (8 << 20) + 9])
        {
            BigInteger n = Bit(bits) + 77;
            int hash = ValueStore.HashNat(n);
            // The buffer comes back with whatever its last user left in it.
            for (int fill = 0; fill < 256; fill += 85)
            {
                byte[] used = ArrayPool<byte>.Shared.Rent((n.GetByteCount(isUnsigned: true) + 31) & ~31);
                used.AsSpan().Fill((byte)fill);
                ArrayPool<byte>.Shared.Return(used);
                Assert.Equal(hash, ValueStore.HashNat(n));
            }
            Assert.Equal(hash, ValueStore.HashNat(BigInteger.Parse(n.ToString("X").Insert(0, "0"), System.Globalization.NumberStyles.HexNumber)));
            Assert.Equal(hash, ValueStore.HashNat(n + n - n));
            int same = 0, tried = 0;
            for (int at = 0; at < bits; at += Math.Max(1, bits / 400), tried++)
                if (ValueStore.HashNat(n ^ Bit(at)) == hash) same++;
            Assert.True(same <= 1, $"{same} of {tried} at {bits}");
            Assert.NotEqual(hash, ValueStore.HashNat(Bit(bits + 256) + 77));
        }
    }

    /// <summary>Equal literals share a value, different ones never do, also after a reset.</summary>
    [Fact]
    public void Every_large_literal_keeps_a_value_of_its_own()
    {
        var lean = new Lean(useValueChecker: true);
        Assert.True(lean.Tc.IsDefEq(lean.Lit(0), lean.Lit(0)));
        var store = (ValueStore)typeof(ValueChecker)
            .GetField("_store", BindingFlags.Instance | BindingFlags.NonPublic)!
            .GetValue(lean.Tc.ValueCheckerForTesting)!;
        for (int session = 0; session < 3; session++)
        {
            store.ResetSession(1 << 16);
            var known = new Dictionary<uint, BigInteger>();
            // Enough of them for the table and the list to grow several times.
            for (int turn = 0; turn < 2; turn++)
            {
                for (int i = 0; i < 700; i++)
                {
                    BigInteger n = Bit(64 + session) + i * Bit(i % 90);
                    uint value = store.MkLiteral(LiteralValue.Nat(n));
                    Assert.Equal(ValKind.LitRef, store.Nodes[value].Kind);
                    Assert.Equal(n, store.RefLiterals[(int)store.Nodes[value].A].AsBigInteger());
                    if (known.TryGetValue(value, out BigInteger before)) Assert.Equal(before, n);
                    known[value] = n;
                    uint text = store.MkLiteral(LiteralValue.OfString("s" + i));
                    Assert.NotEqual(value, text);
                    Assert.Equal("s" + i, store.RefLiterals[(int)store.Nodes[text].A].Str);
                }
            }
            Assert.Equal(new HashSet<BigInteger>(known.Values).Count, known.Count);
        }
    }
#endif
}
