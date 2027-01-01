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

/// <summary>Conditions about rounded money. They are read in their compiled form.</summary>
internal static class ProposedMoney
{
    public static bool TwiceIsOnce(decimal a) => Math.Round(Math.Round(a, 2), 2) == Math.Round(a, 2);

    public static bool TwiceIsOnceAwayFromZero(decimal a)
    {
        decimal once = Math.Round(a, 2, MidpointRounding.AwayFromZero);
        return Math.Round(once, 2, MidpointRounding.AwayFromZero) == once;
    }

    public static bool HalfACentAtMost(decimal a) => Math.Abs(Math.Round(a, 2) - a) <= 0.005m;

    public static bool HalfACentAtMostAwayFromZero(decimal a) => Math.Abs(a - Math.Round(a, 2, MidpointRounding.AwayFromZero)) <= 0.005m;

    public static bool LessThanACent(decimal a) => Math.Abs(a - Math.Round(a, 2, MidpointRounding.ToZero)) < 0.01m;

    /// <summary>Wrong for an exact half.</summary>
    public static bool LessThanHalfACent(decimal a) => Math.Abs(Math.Round(a, 2) - a) < 0.005m;

    /// <summary>Wrong: digits that are cut off can be almost a whole unit.</summary>
    public static bool HalfACentAtMostToZero(decimal a) => Math.Abs(Math.Round(a, 2, MidpointRounding.ToZero) - a) <= 0.005m;

    /// <summary>Wrong: first to three places and then to two is not the same as to two at once.</summary>
    public static bool InTwoSteps(decimal a) => Math.Round(Math.Round(a, 3), 2) == Math.Round(a, 2);

    /// <summary>Wrong: the total of an invoice is not always the sum of its rounded lines.</summary>
    public static bool PartsAddUp(int a, int b) => Math.Round(a / 1000m, 2) + Math.Round(b / 1000m, 2) == Math.Round((a + (long)b) / 1000m, 2);
}

/// <summary>Rounding a <c>decimal</c> with a mode inside a <c>try</c> block.</summary>
internal static class RoundingInTry
{
    public static decimal MathThreeArgsCatchRange(decimal a, int places, MidpointRounding mode)
    {
        try { return Math.Round(a, places, mode); }
        catch (ArgumentOutOfRangeException) { return -1m; }
    }

    public static decimal MathTwoArgsCatchArg(decimal a, MidpointRounding mode)
    {
        try { return Math.Round(a, mode); }
        catch (ArgumentException) { return -2m; }
    }

    public static decimal DecimalThreeArgsCatchAll(decimal a, int places, MidpointRounding mode)
    {
        try { return decimal.Round(a, places, mode); }
        catch (Exception) { return -3m; }
    }

    public static decimal DecimalTwoArgsCatchArg(decimal a, MidpointRounding mode)
    {
        try { return decimal.Round(a, mode); }
        catch (ArgumentException) { return -4m; }
    }

    public static decimal MathThreeArgsWithFinally(decimal a, int places, MidpointRounding mode)
    {
        decimal result = 0m;
        try { result = Math.Round(a, places, mode); }
        finally { result += 1m; }
        return result;
    }

    public static decimal MathThreeArgsCatchUnrelated(decimal a, int places, MidpointRounding mode)
    {
        try { return Math.Round(a, places, mode); }
        catch (IndexOutOfRangeException) { return -5m; }
    }
}

/// <summary>The rounding of a <c>decimal</c>, which the Lean library says digit by digit: here the kernel calculates it, and .NET does.</summary>
public class RoundingTests
{
    private const string Samples = "Diesis.Samples.Rounding";

    private static CodeModels ModelsOf(string path, string name)
    {
        using CodeLibrary library = CodeLibrary.Beside(path);
        CodeAssembly assembly = library.Open(path);
        var models = new CodeModels();
        foreach (string part in name.Split(' '))
        {
            IReadOnlyList<CilMethod> methods = CodeModels.Find(assembly, part);
            Assert.NotEmpty(methods);
            foreach (CilMethod method in methods) models.Add(method);
        }
        return models;
    }

    private static decimal Number(BigInteger digits, bool isNegative, int scale)
        => new((int)(uint)(digits & uint.MaxValue), (int)(uint)(digits >> 32 & uint.MaxValue), (int)(uint)(digits >> 64), isNegative, (byte)scale);

    /// <summary>Exact halves with their neighbours, the largest numbers, zeros, and numbers of any length, with any scale.</summary>
    private static decimal Any(Random random)
    {
        BigInteger most = (BigInteger.One << 96) - 1;
        BigInteger digits = random.Next(6) switch
        {
            0 => (new BigInteger(random.Next(100_000)) * 10 + 5) * BigInteger.Pow(10, random.Next(24)) + random.Next(-1, 2),
            1 => most - random.Next(4),
            2 => random.Next(3),
            3 => most / BigInteger.Pow(10, random.Next(28)) + random.Next(-2, 3),
            4 => new BigInteger(random.NextInt64()) << random.Next(33),
            _ => random.Next(100_000),
        };
        return Number(BigInteger.Clamp(digits, 0, most), random.Next(2) == 0, random.Next(29));
    }

    /// <summary>The values for a parameter: also places and modes that there are not.</summary>
    private static object Any(Type type, Random random)
        => type == typeof(decimal) ? Any(random)
            : type == typeof(int) ? random.Next(8) == 0 ? random.Next(-3, 34) : random.Next(29)
            : type == typeof(MidpointRounding) ? (MidpointRounding)(random.Next(10) == 0 ? random.Next(-2, 9) : random.Next(5))
            : type == typeof(long) ? random.NextInt64(long.MinValue, long.MaxValue) >> random.Next(64)
            : type == typeof(ulong) ? (object)((ulong)random.NextInt64(long.MinValue, long.MaxValue) >> random.Next(64)) : throw new ArgumentException(type.Name);

    [Theory]
    [InlineData(true, 1)]
    [InlineData(true, 2)]
    [InlineData(true, 3)]
    [InlineData(false, 4)]
    public void The_kernel_calculates_with_a_decimal_as_dotnet_does(bool optimized, int seed)
    {
        string path = CompiledCodeSupport.Samples(optimized);
        CodeModels models = ModelsOf(path, Samples);
        var context = LoadedCopies.New("samples");
        Assembly loaded = context.LoadFromAssemblyPath(path);
        var wrong = new List<string>();
        int runs = 0, exceptions = 0;
        CompiledCodeSupport.WithExport(CompiledCodeSupport.LibraryExport, export =>
        {
            (ExportFile file, TypeChecker checker) = (export.File, export.Checker);
            var terms = new KernelTerms(file.Exprs, file.Names);
            foreach (LeanDefinition model in models.Definitions)
                checker.AddDeclaration(ConstantKind.Definition, terms.Name(model.Name), [], terms.Of(model.Type), terms.Of(model.Value));
            var random = new Random(seed);
            foreach ((MethodModel model, string name) in models.Methods)
            {
                MethodBase compiled = CompiledCodeSupport.Loaded(loaded, model.Method);
                Type[] types = [.. compiled.GetParameters().Select(static p => p.ParameterType)];
                for (int i = 0; i < (types.Length > 1 ? 400 : 150); i++)
                {
                    object?[] input = [.. types.Select(t => Any(t, random))];
                    (LeanTerm got, LeanTerm expected) = CompiledCodeSupport.Run(model, name, compiled, input, static _ => { });
                    runs++;
                    if (expected.Write().Contains("throws", StringComparison.Ordinal)) exceptions++;
                    if (!checker.IsDefEq(terms.Of(got), terms.Of(expected))) wrong.Add($"{model.Method.Display} on ({string.Join(", ", input)}) gives {expected.Write()}");
                }
            }
        });
        Assert.True(wrong.Count == 0, $"{wrong.Count} of {runs}: {string.Join("\n", wrong.Take(5))}");
        Assert.True(runs > 5000, $"only {runs} runs");
        Assert.True(exceptions > 100, $"only {exceptions} exceptions");
    }

    /// <summary>Every number of places with every mode, for an exact half on both sides of zero, one digit less and one more.</summary>
    [Fact]
    public void Every_mode_does_with_a_half_what_dotnet_does()
    {
        CompiledCodeSupport.WithExport(CompiledCodeSupport.LibraryExport, export =>
        {
            var terms = new KernelTerms(export.File.Exprs, export.File.Names);
            for (int places = 0; places < 28; places++)
                for (int mode = 0; mode < 5; mode++)
                    foreach (int digits in (int[])[1249, 1250, 1251, 1349, 1350, 1351, 0, 9999])
                        foreach (bool isNegative in (bool[])[false, true])
                        {
                            // With two digits more than places where there is room, else with one.
                            int scale = Math.Min(places + 2, 28);
                            decimal number = Number(digits, isNegative, scale), rounded = Math.Round(number, places, (MidpointRounding)mode);
                            LeanTerm call = LeanTerm.Apply(LeanTerm.Const("Dotnet.Decimal.cut"), Term(number), LeanSyntax.Nat(places), LeanSyntax.Nat(mode));
                            Assert.True(export.Checker.IsDefEq(terms.Of(call), terms.Of(Term(rounded))), $"{number} to {places} with {mode}");
                            // The neighbour is another number for the model too.
                            Assert.False(export.Checker.IsDefEq(terms.Of(call), terms.Of(Term(Number(digits / 10 + 7, isNegative, places)))));
                        }
        });
    }

    /// <summary>
    /// A zero has a sign and digits behind the point too, and both can be seen in the text and in the bits. Of two zeros the one with more digits behind the point gives the
    /// sign of the sum, and of two numbers that cancel out the one with fewer. Numbers of any value hardly ever cancel out, so these are made to, with every pair of scales.
    /// </summary>
    [Fact]
    public void A_result_that_is_zero_has_the_sign_and_the_digits_that_dotnet_gives_it()
    {
        CompiledCodeSupport.WithExport(CompiledCodeSupport.LibraryExport, export =>
        {
            var terms = new KernelTerms(export.File.Exprs, export.File.Names);
            var wrong = new List<string>();
            int below = 0, above = 0;
            for (int first = 0; first <= 28; first++)
                foreach (bool isNegative in (bool[])[false, true])
                {
                    decimal zero = Number(0, isNegative, first), small = Number(4, isNegative, first);
                    for (int second = 0; second <= 28; second++)
                    {
                        // Three with both scales, which cancels out, and zero with both.
                        int few = Math.Min(first, second);
                        foreach (BigInteger digits in (BigInteger[])[3, 0])
                        {
                            decimal a = Number(digits * BigInteger.Pow(10, first - few), isNegative, first), b = Number(digits * BigInteger.Pow(10, second - few), !isNegative, second);
                            Fails("add", a + b, a, b);
                            Fails("sub", a - -b, a, -b);
                        }
                        foreach (bool other in (bool[])[false, true])
                        {
                            Fails("add", zero + Number(0, other, second), zero, Number(0, other, second));
                            Fails("mul", zero * Number(7, other, second), zero, Number(7, other, second));
                            Fails("mul", Number(BigInteger.One << 32, other, second) * zero, Number(BigInteger.One << 32, other, second), zero);
                        }
                        // Too small for 28 digits behind the point.
                        if (first + second > 29) Fails("mul", small * Number(1, false, second), small, Number(1, false, second));
                    }
                    Gives("neg", -zero, zero);
                    Gives("abs", Math.Abs(zero), zero);
                    foreach (decimal number in first == 0 ? (decimal[])[zero] : [zero, small])
                    {
                        Gives("round", Math.Round(number), number);
                        Gives("truncate", Math.Truncate(number), number);
                        Gives(isNegative ? "ceiling" : "floor", isNegative ? Math.Ceiling(number) : Math.Floor(number), number);
                    }
                }
            Assert.True(wrong.Count == 0, $"{wrong.Count}: {string.Join("\n", wrong.Take(5))}");
            Assert.True(below > 2000 && above > 2000, $"{below} below zero and {above} not");

            void Fails(string name, decimal result, params decimal[] given) => Compare(name, result, LeanTerm.Apply(LeanTerm.Const("Dotnet.Outcome.value"), LeanTerm.Const("Dotnet.Decimal"), Term(result)), given);
            void Gives(string name, decimal result, params decimal[] given) => Compare(name, result, Term(result), given);

            void Compare(string name, decimal result, LeanTerm expected, decimal[] given)
            {
                Assert.Equal(0m, result);
                if (decimal.IsNegative(result)) below++;
                else above++;
                LeanTerm call = LeanTerm.Apply(LeanTerm.Const("Dotnet.Decimal." + name), [.. given.Select(Term)]);
                if (!export.Checker.IsDefEq(terms.Of(call), terms.Of(expected))) wrong.Add($"{name} of {string.Join(" and ", given)} is {result}");
            }
        });
    }

    private static LeanTerm Term(decimal number)
    {
        int[] parts = decimal.GetBits(number);
        return LeanSyntax.Of(new ModelValues().Real(ModelType.Decimal, new UInt128((ulong)(uint)parts[3] << 32 | (uint)parts[2], (ulong)(uint)parts[1] << 32 | (uint)parts[0])), []);
    }

    [Theory]
    [InlineData(nameof(ProposedMoney.LessThanHalfACent))]
    [InlineData(nameof(ProposedMoney.HalfACentAtMostToZero))]
    [InlineData(nameof(ProposedMoney.InTwoSteps))]
    [InlineData(nameof(ProposedMoney.PartsAddUp))]
    public void A_wrong_claim_about_rounding_gets_an_example(string name)
    {
        (int exit, string text) = Propose(name);
        Assert.Equal(CheckExport.ExitRejected, exit);
        Assert.Contains($"NO: ProposedMoney.{name}(", text, StringComparison.Ordinal);
    }

    [Theory]
    [InlineData(nameof(ProposedMoney.TwiceIsOnce))]
    [InlineData(nameof(ProposedMoney.TwiceIsOnceAwayFromZero))]
    [InlineData(nameof(ProposedMoney.HalfACentAtMost))]
    [InlineData(nameof(ProposedMoney.HalfACentAtMostAwayFromZero))]
    [InlineData(nameof(ProposedMoney.LessThanACent))]
    public void There_is_no_example_against_a_right_claim_about_rounding(string name)
    {
        (int exit, string text) = Propose(name);
        Assert.Equal(CheckExport.ExitAccepted, exit);
        Assert.DoesNotContain("NO:", text, StringComparison.Ordinal);
    }

    [Theory]
    [InlineData(nameof(RoundingInTry.MathThreeArgsCatchRange), false)]
    [InlineData(nameof(RoundingInTry.MathTwoArgsCatchArg), false)]
    [InlineData(nameof(RoundingInTry.DecimalThreeArgsCatchAll), false)]
    [InlineData(nameof(RoundingInTry.DecimalTwoArgsCatchArg), false)]
    [InlineData(nameof(RoundingInTry.MathThreeArgsWithFinally), false)]
    [InlineData(nameof(RoundingInTry.MathThreeArgsCatchUnrelated), true)]
    public void Rounding_a_decimal_with_a_mode_in_a_try_block_is_refused_when_its_exceptions_can_be_caught(string method, bool hasModel)
    {
        string here = typeof(RoundingInTry).Assembly.Location;
        using CodeLibrary library = CodeLibrary.Beside(here);
        CilMethod found = Assert.Single(CodeModels.Find(library.Open(here), $"{typeof(RoundingInTry).FullName}.{method}"));
        if (!hasModel)
        {
            Assert.Equal("a call that can fail in a try block", Assert.Throws<NotModeledException>(() => new CodeModels().Add(found)).Construct);
            return;
        }
        CodeModels models = CompiledCodeTests.ModelsOf(here, $"{typeof(RoundingInTry).FullName}.{method}");
        MethodModel model = models.Methods.Single(m => m.Model.Method.Name == method).Model;
        MethodBase compiled = typeof(RoundingInTry).GetMethod(method)!;
        var runner = new ModelRunner(models);
        foreach (object?[] input in new object?[][] { [2.5m, 0, MidpointRounding.AwayFromZero], [0m, -1, MidpointRounding.AwayFromZero], [0m, 0, (MidpointRounding)99] })
        {
            (ModelValue[] given, ModelValue? result, string? exception) = CompiledCodeSupport.RunCompiled(model, compiled, input, static place => Assert.Fail(place));
            Assert.True(runner.Agrees(model, given, result, exception, out string ends), $"{method}({string.Join(", ", input)}): model {ends}, .NET {exception ?? result?.ToString()}");
        }
    }

    private static (int Exit, string Text) Propose(string name) => ProposeTests.Propose($"{typeof(ProposedMoney).FullName}.{name}");
}
