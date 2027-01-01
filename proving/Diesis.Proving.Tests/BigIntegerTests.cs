// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Numerics;
using System.Reflection;
using Diesis.Cli;
using Diesis.Load;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>Conditions about whole numbers of any size. They are read in their compiled form.</summary>
internal static class ProposedBigIntegers
{
    private static readonly BigInteger Most = BigInteger.Pow(2, 256) - 1;

    /// <summary>Wrong: it can be the largest one.</summary>
    public static bool WhatIsLimitedIsBelowTheLimit(BigInteger a) => BigInteger.Min(a, Most) < Most;

    public static bool WhatIsLimitedIsNotAboveTheLimit(BigInteger a) => BigInteger.Min(a, Most) <= Most;

    /// <summary>Wrong: the remainder has the sign of the first number.</summary>
    public static bool ARemainderIsNeverNegative(BigInteger a, BigInteger b) => b.IsZero || (a % b).Sign >= 0;

    /// <summary>Wrong: a quotient is rounded towards zero, and not down.</summary>
    public static bool AQuotientIsRoundedDown(BigInteger a, BigInteger b) => b.Sign <= 0 || a / b * b <= a;

    /// <summary>Wrong for what an <c>int</c> has no room for: the conversion throws.</summary>
    public static bool EveryNumberIsAnInt(BigInteger a) => (int)a == a;

    /// <summary>The highest bit of the last byte is the sign.</summary>
    public static bool BytesAreNeverBelowZero(byte[] a) => new BigInteger(a).Sign >= 0;

    /// <summary>Zero has 32 of them.</summary>
    public static bool AnOddNumberOrZeroHasNoZerosAtTheEnd(BigInteger a) => BigInteger.TrailingZeroCount(a).IsZero || a.IsEven && !a.IsZero;

    public static bool WhatIsWrittenIsReadAgain(BigInteger a) => new BigInteger(a.ToByteArray()) == a;

    public static bool TheOppositeOfTheOppositeIsTheNumber(BigInteger a) => -(-a) == a;
}

/// <summary>A <c>BigInteger</c>, of which the Lean library says what each calculation gives: here the kernel calculates it, and .NET does.</summary>
public class BigIntegerTests
{
    private const string Samples = "Diesis.Samples.BigIntegers";

    /// <summary>How many bits a number can have, without its sign.</summary>
    private const int MostBits = 2147483584;

    [Theory]
    [InlineData(true, 0)]
    [InlineData(true, 1)]
    [InlineData(true, 2)]
    [InlineData(true, 3)]
    [InlineData(false, 0)]
    [InlineData(false, 1)]
    [InlineData(false, 2)]
    [InlineData(false, 3)]
    public void The_kernel_calculates_with_a_big_integer_as_dotnet_does(bool optimized, int part)
    {
        string path = CompiledCodeSupport.Samples(optimized);
        CodeModels models = CompiledCodeTests.ModelsWithConditionsOf(path, Samples);
        var context = LoadedCopies.New("samples");
        Assembly loaded = context.LoadFromAssemblyPath(path);
        var wrong = new List<string>();
        int runs = 0, exceptions = 0;
        CompiledCodeSupport.WithExport(CompiledCodeSupport.LibraryExport, export =>
        {
            (ExportFile file, TypeChecker checker) = (export.File, export.Checker);
            var terms = new KernelTerms(file.Exprs, file.Names);
            foreach (LeanDefinition model in models.Definitions)
                if (!model.Name.EndsWith(LeanNames.When, StringComparison.Ordinal))
                    checker.AddDeclaration(ConstantKind.Definition, terms.Name(model.Name), [], terms.Of(model.Type), terms.Of(model.Value));
            foreach ((MethodModel model, string name) in models.Methods.Where((_, i) => i % 4 == part))
            {
                MethodBase compiled = CompiledCodeSupport.Loaded(loaded, model.Method);
                foreach (object?[] input in CompiledCodeSupport.Inputs(CompiledCodeSupport.LeavesOf(model, compiled), new Random(part), 1000))
                {
                    (LeanTerm got, LeanTerm expected) = CompiledCodeSupport.Run(model, name, compiled, input, static _ => { });
                    runs++;
                    if (expected.Write().Contains("throws", StringComparison.Ordinal)) exceptions++;
                    if (!checker.IsDefEq(terms.Of(got), terms.Of(expected))) wrong.Add($"{model.Method.Display} on ({string.Join(", ", input)}) gives {expected.Write()}");
                }
            }
        });
        Assert.True(wrong.Count == 0, $"{wrong.Count} of {runs}: {string.Join("\n", wrong.Take(5))}");
        Assert.True(runs > 2000, $"only {runs} runs");
        Assert.True(exceptions > 50, $"only {exceptions} exceptions");
    }

    /// <summary>
    /// The largest number, and what is one more: .NET ends with an exception exactly where the model says it. A number of that size cannot be written down for the kernel, so it is asked for the limit itself.
    /// </summary>
    [Fact]
    public void The_largest_size_is_that_of_dotnet()
    {
        BigInteger half = BigInteger.One << (MostBits - 1);
        BigInteger most = half - 1 + half;
        Assert.Equal(MostBits, most.GetBitLength());
        Assert.Throws<OverflowException>(() => most + 1);
        Assert.Throws<OverflowException>(() => half + half);
        Assert.Throws<OverflowException>(() => -most - 1);
        Assert.Throws<OverflowException>(() => half * 2);
        Assert.Throws<OverflowException>(() => (BigInteger.One << (MostBits - 64)) * (BigInteger.One << 64));
        Assert.Equal(MostBits, ((BigInteger.One << (MostBits - 64)) * (BigInteger.One << 63)).GetBitLength());
        Assert.Equal(-most, most / -1);
        Assert.Equal(most - 1, most + -1);
        Assert.Equal(BigInteger.Zero, most - most);
        CompiledCodeSupport.WithExport(CompiledCodeSupport.LibraryExport, export =>
        {
            var terms = new KernelTerms(export.File.Exprs, export.File.Names);
            LeanTerm five = LeanTerm.Apply(LeanTerm.Const("Int.ofNat"), LeanSyntax.Nat(5));
            Assert.True(IsLimit(MostBits));
            Assert.False(IsLimit(MostBits - 1));
            Assert.False(IsLimit((long)MostBits + 1));

            bool IsLimit(long bits) => export.Checker.IsDefEq(terms.Of(LeanTerm.Apply(LeanTerm.Const("Dotnet.BigInteger.Fits"), five)),
                terms.Of(LeanTerm.Apply(LeanTerm.Const("Nat.lt"), LeanTerm.Apply(LeanTerm.Const("Nat.log2"), LeanSyntax.Nat(5)), LeanSyntax.Nat(bits))));
        });
    }

    /// <summary>Each pair of edges, since a rule for bits has four cases by the signs, and each has its own places where a piece of 32 or 64 bits ends.</summary>
    [Theory]
    [InlineData("and")]
    [InlineData("or")]
    [InlineData("xor")]
    [InlineData("div")]
    [InlineData("rem")]
    [InlineData("gcd")]
    public void The_kernel_agrees_with_dotnet_on_each_pair_of_edges(string calculation)
    {
        BigInteger[] edges = [.. CompiledCodeSupport.BigIntegerEdges.Cast<BigInteger>()];
        Compare(edges.SelectMany(a => edges.Select(b => (Model(a, b), End(() => calculation switch
        {
            "and" => a & b,
            "or" => a | b,
            "xor" => a ^ b,
            "div" => a / b,
            "gcd" => BigInteger.GreatestCommonDivisor(a, b),
            _ => a % b,
        })))), 9000);

        LeanTerm Model(BigInteger a, BigInteger b) => calculation == "gcd" ? LeanSyntax.Value(ModelType.BigInteger, Call(calculation, a, b)) : Call(calculation, a, b);
    }

    /// <summary>Exponents and moduli of every length, with both signs, and those that end with an exception.</summary>
    [Fact]
    public void The_kernel_agrees_with_dotnet_on_powers_with_a_modulus()
    {
        BigInteger[] numbers = [0, 1, -1, 2, -2, 7, -10, uint.MaxValue, -(BigInteger)ulong.MaxValue, (BigInteger.One << 255) + 12345];
        BigInteger[] exponents = [-1, 0, 1, 2, 3, 64, 65537, uint.MaxValue, (BigInteger)ulong.MaxValue + 2, (BigInteger.One << 256) - 189];
        BigInteger[] moduli = [0, 1, -1, 2, 10, -10, 65536, uint.MaxValue, (BigInteger.One << 64) - 59, -((BigInteger.One << 127) - 1), (BigInteger.One << 255) - 19, BigInteger.One << 256];
        Compare(numbers.SelectMany(a => exponents.SelectMany(n => moduli.Select(m => (Call("modPow", a, n, m), End(() => BigInteger.ModPow(a, n, m)))))), 1200);
    }

    /// <summary>With 256 all bytes are any at all.</summary>
    private static readonly int[] HighestBytes = [0, 1, 127, 128, 255, 256];

    /// <summary>Bytes of every length up to 40, with and without a sign, in both orders: those of numbers beside a power of two, only zeros, and the shortest and longer ways to write one number.</summary>
    [Fact]
    public void The_kernel_reads_bytes_as_dotnet_does()
    {
        var random = new Random(40);
        IEnumerable<byte[]> all = Enumerable.Range(0, 41).SelectMany(length => HighestBytes.Select(highest =>
        {
            var bytes = new byte[length];
            if (highest == 256) random.NextBytes(bytes);
            else if (length > 0) bytes[^1] = (byte)highest;
            return bytes;
        }).SelectMany(static bytes => new[] { bytes, [.. bytes.Select(static b => (byte)~b)], [.. bytes.Reverse()] }));
        Compare(all.SelectMany(bytes => new[] { (false, false), (false, true), (true, false), (true, true) }.Select(asked => (
            LeanTerm.Apply(LeanTerm.Const("Dotnet.BigInteger.ofBytes"), Bytes(bytes), Bool(asked.Item1), Bool(asked.Item2)),
            End(() => new BigInteger(bytes, isUnsigned: asked.Item1, isBigEndian: asked.Item2))))), 2900);
    }

    [Fact]
    public void The_kernel_writes_bytes_as_dotnet_does()
    {
        ModelType bytes = ModelType.ArrayOf(ModelType.Bits(8));
        var ends = new List<(LeanTerm, LeanTerm)>();
        foreach (BigInteger a in CompiledCodeSupport.BigIntegerEdges.Cast<BigInteger>())
            foreach (bool isBigEndian in (bool[])[false, true])
            {
                ends.Add((LeanSyntax.Value(bytes, Model("toBytes", a, isBigEndian)), LeanSyntax.Value(bytes, Bytes(a.ToByteArray(isBigEndian: isBigEndian)))));
                Assert.Equal(a.Sign < 0, Record.Exception(() => a.ToByteArray(isUnsigned: true, isBigEndian)) is OverflowException);
                ends.Add((Model("toUnsignedBytes", a, isBigEndian), a.Sign < 0 ? LeanSyntax.Throws(bytes, "System.OverflowException") : LeanSyntax.Value(bytes, Bytes(a.ToByteArray(isUnsigned: true, isBigEndian)))));
            }
        Compare(ends, 350);

        static LeanTerm Model(string name, BigInteger a, bool isBigEndian) => LeanTerm.Apply(LeanTerm.Const("Dotnet.BigInteger." + name), LeanSyntax.OfKnown(new ModelValues().Big(a)), Bool(isBigEndian));
    }

    private static LeanTerm Bool(bool value) => LeanSyntax.OfKnown(new ModelValues().Bool(value));

    private static LeanTerm Bytes(byte[] bytes)
    {
        var values = new ModelValues();
        return LeanSyntax.OfKnown(values.Elements(ModelType.Bits(8), [.. bytes.Select(b => values.Literal(8, b))]));
    }

    private static LeanTerm Call(string calculation, params BigInteger[] numbers)
        => LeanTerm.Apply(LeanTerm.Const("Dotnet.BigInteger." + calculation), [.. numbers.Select(static n => LeanSyntax.OfKnown(new ModelValues().Big(n)))]);

    private static LeanTerm End(Func<BigInteger> calculation)
    {
        try
        {
            return LeanSyntax.Value(ModelType.BigInteger, LeanSyntax.OfKnown(new ModelValues().Big(calculation())));
        }
        catch (Exception thrown) when (thrown is ArithmeticException or ArgumentException)
        {
            return LeanSyntax.Throws(ModelType.BigInteger, thrown.GetType().FullName!);
        }
    }

    private static void Compare(IEnumerable<(LeanTerm Model, LeanTerm Dotnet)> ends, int least)
    {
        int count = 0;
        CompiledCodeSupport.WithExport(CompiledCodeSupport.LibraryExport, export =>
        {
            var terms = new KernelTerms(export.File.Exprs, export.File.Names);
            foreach ((LeanTerm model, LeanTerm dotnet) in ends)
            {
                Assert.True(export.Checker.IsDefEq(terms.Of(model), terms.Of(dotnet)), $"{model.Write()} is not {dotnet.Write()}");
                count++;
            }
        });
        Assert.True(count >= least, $"only {count}");
    }

    /// <summary>What the comparison of the kernel with .NET rests on: two numbers that differ are two for the kernel, also when only the sign or the highest piece is another.</summary>
    [Fact]
    public void Numbers_that_differ_are_two_for_the_kernel()
    {
        CompiledCodeSupport.WithExport(CompiledCodeSupport.LibraryExport, export =>
        {
            var terms = new KernelTerms(export.File.Exprs, export.File.Names);
            BigInteger[] numbers = [0, 1, -1, 2, ulong.MaxValue, (BigInteger)ulong.MaxValue + 1, -((BigInteger)ulong.MaxValue + 1), BigInteger.One << 256, (BigInteger.One << 256) + 1, BigInteger.One << 257];
            foreach (BigInteger a in numbers)
                foreach (BigInteger b in numbers)
                    Assert.True(a == b == export.Checker.IsDefEq(terms.Of(Term(a)), terms.Of(Term(b))), $"{a} and {b}");
        });

        static LeanTerm Term(BigInteger number) => LeanSyntax.OfKnown(new ModelValues().Big(number));
    }

    [Theory]
    [InlineData("Text")]
    [InlineData("Read")]
    [InlineData("ReadHexadecimal")]
    [InlineData("ReadWithBlanks")]
    [InlineData("ToBytesIfAsked")]
    [InlineData("TryWriteIfAsked")]
    [InlineData("Hash")]
    [InlineData("ToDouble")]
    [InlineData("OfDouble")]
    [InlineData("ToDecimal")]
    [InlineData("RightWithoutSign")]
    [InlineData("Logarithm")]
    [InlineData("BytesIfAsked")]
    [InlineData("Caught")]
    public void What_a_model_cannot_say_about_a_big_integer_is_refused_by_name(string method)
    {
        foreach (bool optimized in (bool[])[true, false])
        {
            string path = CompiledCodeSupport.Samples(optimized);
            using CodeLibrary library = CodeLibrary.Beside(path);
            CilMethod found = Assert.Single(CodeModels.Find(library.Open(path), "Diesis.Samples.OtherBigIntegers." + method));
            string construct = Assert.Throws<NotModeledException>(() => new CodeModels().Add(found)).Construct;
            Assert.True(construct.Contains("BigInteger", StringComparison.Ordinal) || method == "Caught", construct);
        }
    }

    [Theory]
    [InlineData(nameof(ProposedBigIntegers.ARemainderIsNeverNegative))]
    [InlineData(nameof(ProposedBigIntegers.AQuotientIsRoundedDown))]
    [InlineData(nameof(ProposedBigIntegers.EveryNumberIsAnInt))]
    [InlineData(nameof(ProposedBigIntegers.BytesAreNeverBelowZero))]
    [InlineData(nameof(ProposedBigIntegers.AnOddNumberOrZeroHasNoZerosAtTheEnd))]
    [InlineData(nameof(ProposedBigIntegers.WhatIsLimitedIsBelowTheLimit))]
    public void A_wrong_claim_about_a_big_integer_gets_an_example(string name)
    {
        (int exit, string text) = ProposeTests.Propose($"{typeof(ProposedBigIntegers).FullName}.{name}");
        Assert.Equal(CheckExport.ExitRejected, exit);
        Assert.Contains($"NO: ProposedBigIntegers.{name}(", text, StringComparison.Ordinal);
    }

    [Theory]
    [InlineData(nameof(ProposedBigIntegers.TheOppositeOfTheOppositeIsTheNumber))]
    [InlineData(nameof(ProposedBigIntegers.WhatIsLimitedIsNotAboveTheLimit))]
    public void A_right_claim_about_a_big_integer_is_proved(string name)
    {
        (int exit, string text) = ProposeTests.Propose($"{typeof(ProposedBigIntegers).FullName}.{name}");
        Assert.True(exit == CheckExport.ExitAccepted, text);
        Assert.DoesNotContain("NO:", text, StringComparison.Ordinal);
    }

    [Fact]
    public void There_is_no_example_against_a_right_claim_about_a_big_integer()
    {
        Assert.DoesNotContain("NO:", ProposeTests.Propose($"{typeof(ProposedBigIntegers).FullName}.{nameof(ProposedBigIntegers.WhatIsWrittenIsReadAgain)}").Text, StringComparison.Ordinal);
    }
}
