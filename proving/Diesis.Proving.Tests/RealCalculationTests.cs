// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using System.Reflection.Metadata.Ecma335;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>Methods that calculate with <c>double</c> and <c>float</c> through methods that the runtime or the processor does itself.</summary>
internal static class RealCalculationSamples
{
    public static double OfOne(double number, int which) => which switch
    {
        0 => Math.Abs(number),
        1 => Math.Sqrt(number),
        2 => Math.Floor(number),
        3 => Math.Ceiling(number),
        4 => Math.Truncate(number),
        5 => Math.Round(number),
        6 => Math.Exp(number),
        7 => Math.Log(number),
        8 => Math.Log10(number),
        9 => Math.Log2(number),
        10 => Math.Cbrt(number),
        11 => Math.Sin(number),
        12 => Math.Cos(number),
        13 => Math.Tan(number),
        14 => Math.Asin(number),
        15 => Math.Acos(number),
        16 => Math.Atan(number),
        17 => Math.Sinh(number),
        18 => Math.Cosh(number),
        19 => Math.Tanh(number),
        20 => double.Abs(number),
        21 => double.Sqrt(number),
        _ => number,
    };

    public static float OfOneShort(float number, int which) => which switch
    {
        0 => Math.Abs(number),
        1 => MathF.Sqrt(number),
        2 => MathF.Floor(number),
        3 => MathF.Ceiling(number),
        4 => MathF.Truncate(number),
        5 => MathF.Round(number),
        6 => MathF.Exp(number),
        7 => MathF.Log(number),
        8 => MathF.Log10(number),
        9 => MathF.Log2(number),
        10 => MathF.Cbrt(number),
        11 => MathF.Sin(number),
        12 => MathF.Cos(number),
        13 => MathF.Tan(number),
        14 => MathF.Asin(number),
        15 => MathF.Acos(number),
        16 => MathF.Atan(number),
        17 => MathF.Sinh(number),
        18 => MathF.Cosh(number),
        19 => MathF.Tanh(number),
        20 => MathF.Abs(number),
        21 => float.Sqrt(number),
        _ => number,
    };

    public static double OfTwo(double a, double b, int which) => which switch
    {
        0 => Math.Atan2(a, b),
        1 => Math.Max(a, b),
        2 => Math.Min(a, b),
        3 => Math.IEEERemainder(a, b),
        4 => Math.FusedMultiplyAdd(a, b, 0.1),
        _ => a / b,
    };

    public static float OfTwoShort(float a, float b, int which) => which switch
    {
        0 => MathF.Atan2(a, b),
        1 => Math.Max(a, b),
        2 => MathF.Min(a, b),
        3 => MathF.FusedMultiplyAdd(a, b, 0.1f),
        _ => a / b,
    };

    public static double Power(double number, double power) => Math.Pow(number, power);

    public static float PowerShort(float number, float power) => MathF.Pow(number, power);

    public static double Cube(double number) => Math.Pow(number, 3);

    public static double PowerOfTen(double power) => Math.Pow(10, power);

    public static double SignOfOther(double number, double sign) => Math.CopySign(number, sign);

    public static float SignOfOtherShort(float number, float sign) => MathF.CopySign(number, sign);

    public static double KeepsItsSign(double number) => Math.CopySign(number, -0.0);

    public static double RoundsTo(double number, int digits) => Math.Round(number, digits & 3);

    public static double RoundsAway(double number) => Math.Round(number, MidpointRounding.AwayFromZero);

    public static int Asks(double number)
        => (double.IsNaN(number) ? 1 : 0) + (double.IsFinite(number) ? 2 : 0) + (double.IsInfinity(number) ? 4 : 0) + (double.IsPositiveInfinity(number) ? 8 : 0) + (double.IsNegativeInfinity(number) ? 16 : 0) + (double.IsInteger(number) ? 32 : 0);

    public static int AsksShort(float number)
        => (float.IsNaN(number) ? 1 : 0) + (float.IsFinite(number) ? 2 : 0) + (float.IsInfinity(number) ? 4 : 0) + (float.IsPositiveInfinity(number) ? 8 : 0) + (float.IsNegativeInfinity(number) ? 16 : 0) + (float.IsInteger(number) ? 32 : 0);

    public static ulong LongProduct(ulong a, ulong b)
    {
        ulong high = Math.BigMul(a, b, out ulong low);
        return high ^ (low * 3);
    }

    public static long LongProductWithSign(long a, long b)
    {
        long high = Math.BigMul(a, b, out long low);
        return high ^ (low * 3);
    }
}

/// <summary>Methods with <c>Math.Max</c> and <c>Math.Min</c> of which an operand does something.</summary>
internal static class LargerOfTwoSamples
{
    public sealed class Box
    {
        public double Width;

        public double Height { get; set; }
    }

    /// <summary>What is in a variable is not known to the compiler of .NET.</summary>
    public static double LargestOf(double[] numbers)
    {
        double largest = double.NegativeInfinity;
        foreach (double number in numbers) largest = Math.Max(largest, number);
        return largest;
    }

    public static double LargestSize(double[] numbers)
    {
        double largest = 0;
        for (int i = 0; i <= numbers.Length; i++) largest = Math.Max(largest, Math.Abs(numbers[i]));
        return largest;
    }

    public static double WiderOf(Box a, Box b) => Math.Max(a.Width, b.Width);

    public static double AtLeastOne(Box box) => Math.Max(1.0, box.Height);

    public static double AtMostTen(Box box) => Math.Min(box.Height, 10.0);

    public static double HigherOf(Box a, Box b) => Math.Max(a.Height, b.Height);

    /// <summary>A small method stands in the place of its call, here twice.</summary>
    public static double AtLeastZero(Box a, Box b) => NotBelowZero(a.Height) - NotBelowZero(b.Height);

    private static double NotBelowZero(double number) => Math.Max(0, number);

    /// <summary>A caller can give it <c>double.NaN</c>, and .NET can put this method in the place of the call. Then it does not ask whether there is a box.</summary>
    public static double AtLeast(double least, Box box) => Math.Max(least, box.Width);

    public static double AtLeastNoNumber(Box box) => Math.Max(double.NaN, box.Width);

    public static double OfACall(Func<double> gives, double most) => 1 + Math.Min(gives(), most);

    public static double OfAProperty(double least, Box box) => Math.Max(box.Height, least);

    /// <summary>Where ways meet, .NET puts the operand into a variable.</summary>
    public static double AtLeastEither(bool isFirst, double least, Box box) => Math.Max(isFirst ? least : 2 * least, box.Width);
}

/// <summary>What a model with one memory makes of calculations with <c>double</c> and <c>float</c>.</summary>
public sealed class RealCalculationTests : IDisposable
{
    private readonly Assembly _loaded = typeof(RealCalculationSamples).Assembly;
    private readonly CodeLibrary _library = CodeLibrary.Beside(typeof(RealCalculationSamples).Assembly.Location, System.IO.Path.GetDirectoryName(typeof(object).Assembly.Location));

    public void Dispose() => _library.Dispose();

    public static TheoryData<string> Names => [.. MethodsOf(typeof(RealCalculationSamples)).Select(static m => m.Name)];

    private static MethodInfo[] MethodsOf(Type samples) => samples.GetMethods(BindingFlags.Static | BindingFlags.Public | BindingFlags.DeclaredOnly);

    [Theory, MemberData(nameof(Names))]
    public void A_calculation_gives_what_dotnet_gives(string name)
    {
        MethodInfo method = MethodsOf(typeof(RealCalculationSamples)).Single(m => m.Name == name);
        MethodModel model = ModelOf(method);
        Assert.Empty(UnknownIn(model));
        var runs = new MemoryRuns(_library, _loaded);
        var call = new RealCall(method);
        foreach (object?[] given in Inputs([.. method.GetParameters().Select(static p => p.ParameterType)]))
        {
            (MemoryRunOutcome outcome, string about) = runs.Compare(model, call, given);
            Assert.True(outcome == MemoryRunOutcome.Same, $"{name}({string.Join(", ", given)}): {outcome} {about}");
        }
    }

    /// <summary>Which bits a value has that is no number, nobody knows. Only where the result can depend on them, the model leaves it open.</summary>
    [Theory]
    [InlineData(nameof(RealCalculationSamples.Power), true)]
    [InlineData(nameof(RealCalculationSamples.Cube), false)]
    [InlineData(nameof(RealCalculationSamples.PowerOfTen), false)]
    [InlineData(nameof(RealCalculationSamples.SignOfOther), true)]
    [InlineData(nameof(RealCalculationSamples.KeepsItsSign), false)]
    [InlineData(nameof(RealCalculationSamples.Asks), false)]
    public void Only_what_depends_on_the_bits_of_a_value_that_is_no_number_is_left_open(string name, bool isOpen)
    {
        string text = string.Concat(ModelWriter.Write(ModelOf(typeof(RealCalculationSamples).GetMethod(name)!)).Select(static d => d.Write()));
        Assert.Equal(isOpen, text.Contains(".says ", StringComparison.Ordinal) || text.Contains(".answer64 ", StringComparison.Ordinal));
    }

    /// <summary>
    /// .NET may leave out an operand with all that it does, when the other one is a constant that is no number: https://github.com/dotnet/runtime/issues/133718. Where the method has such a constant itself, the model ends there.
    /// Where a caller could give it one, the model has the condition that no operand is left out.
    /// </summary>
    [Theory]
    [InlineData(nameof(LargerOfTwoSamples.LargestOf), false)]
    [InlineData(nameof(LargerOfTwoSamples.LargestSize), false)]
    [InlineData(nameof(LargerOfTwoSamples.WiderOf), false)]
    [InlineData(nameof(LargerOfTwoSamples.HigherOf), false)]
    [InlineData(nameof(LargerOfTwoSamples.AtLeastZero), false)]
    [InlineData(nameof(LargerOfTwoSamples.AtLeastOne), false)]
    [InlineData(nameof(LargerOfTwoSamples.AtMostTen), false)]
    [InlineData(nameof(LargerOfTwoSamples.AtLeastEither), false)]
    [InlineData(nameof(LargerOfTwoSamples.AtLeast), true)]
    [InlineData(nameof(LargerOfTwoSamples.OfAProperty), true)]
    [InlineData(nameof(LargerOfTwoSamples.OfACall), true)]
    public void A_model_asks_that_an_operand_is_kept_when_dotnet_can_leave_it_out(string name, bool isAsked)
    {
        MethodInfo method = typeof(LargerOfTwoSamples).GetMethod(name)!;
        MethodModel model = ModelOf(method);
        Assert.DoesNotContain(UnknownIn(model), static u => u.IsRest);
        Assert.Equal(isAsked, model.KeepsOperands);
        Assert.Equal(isAsked, TextOf(method).Contains("(_kept : Dotnet.OperandsKept)", StringComparison.Ordinal));
        var runs = new MemoryRuns(_library, _loaded) { MayRun = static _ => true };
        var call = new RealCall(method);
        foreach (object?[] given in Inputs([.. method.GetParameters().Select(static p => p.ParameterType)]))
        {
            (MemoryRunOutcome outcome, string about) = runs.CompareInPieces(model, call, () => given);
            Assert.True(outcome == MemoryRunOutcome.Same, $"{name}({string.Join(", ", given)}): {outcome} {about}");
        }
    }

    [Fact]
    public void A_model_ends_where_dotnet_leaves_an_operand_out()
    {
        // Nothing is said before that: no exception of an operand, and no call.
        MemoryCallStep rest = Assert.IsType<MemoryCallStep>(ModelOf(typeof(LargerOfTwoSamples).GetMethod(nameof(LargerOfTwoSamples.AtLeastNoNumber))!).Root.Step);
        Assert.True(rest.IsRest);
        Assert.Contains("Math.Min or Math.Max with NaN", rest.Unknown!, StringComparison.Ordinal);
    }

    private string TextOf(MethodInfo method)
    {
        var models = new CodeModels();
        models.AddInMemory(CompiledOf(method));
        return models.Write();
    }

    private static MemoryCallStep[] UnknownIn(MethodModel model) => [.. MethodTranslator.EveryPlace(model.Root).Select(static p => p.Step).OfType<MemoryCallStep>().Where(static c => c.Unknown is not null).Distinct()];

    private CilMethod CompiledOf(MethodInfo method) => CilMethod.OfType(_library.Open(_loaded.Location), MetadataTokens.TypeDefinitionHandle(method.DeclaringType!.MetadataToken)).Single(m => MetadataTokens.GetToken(m.Handle) == method.MetadataToken);

    private MethodModel ModelOf(MethodInfo method)
    {
        CilMethod compiled = CompiledOf(method);
        CodeModels.InMemoryWithCallees(compiled);
        return CodeModels.InMemoryOf(compiled);
    }

    // ---- inputs ---------------------------------------------------------------------------

    private static IEnumerable<object?[]> Inputs(Type[] parameters)
        => parameters.Select(ValuesOf).Aggregate((IEnumerable<object?[]>)[[]], static (all, values) => all.SelectMany(_ => values, static (before, one) => (object?[])[.. before, one]));

    /// <summary>The last two are no number, and the bits of the second one are of the kind that a processor would report.</summary>
    private static readonly double[] s_numbers =
        [0, -0.0, 1, -1, 0.5, -2.5, 3, 10, 1e-300, 1.7e308, double.Epsilon, 4503599627370497.5, double.PositiveInfinity, double.NegativeInfinity, double.NaN, BitConverter.UInt64BitsToDouble(0x7FF0000000000001)];

    private static readonly float[] s_shortNumbers =
        [0, -0.0f, 1, -1, 0.5f, -2.5f, 3, 10, 1e-30f, 3e38f, float.Epsilon, 8388609, float.PositiveInfinity, float.NegativeInfinity, float.NaN, BitConverter.UInt32BitsToSingle(0x7F800001)];

    private static object?[] ValuesOf(Type type)
    {
        if (type == typeof(double)) return [.. s_numbers.Cast<object>()];
        if (type == typeof(float)) return [.. s_shortNumbers.Cast<object>()];
        if (type == typeof(int)) return [.. Enumerable.Range(0, 23).Cast<object>()];
        if (type == typeof(bool)) return [false, true];
        if (type == typeof(ulong)) return [0UL, 1UL, 3UL, 1UL << 63, ulong.MaxValue, 0x123456789ABCDEFUL];
        if (type == typeof(long)) return [0L, 1L, -1L, long.MinValue, long.MaxValue, 0x123456789ABCDEFL];
        if (type == typeof(Func<double>)) return [null, () => 2.5, () => double.NaN];
        if (type == typeof(double[])) return [null, Array.Empty<double>(), new[] { 1.0, -7, double.NaN, 3 }, new[] { -1.0, -0.0, 0.0, -3 }];
        if (type == typeof(LargerOfTwoSamples.Box)) return [null, new LargerOfTwoSamples.Box(), new LargerOfTwoSamples.Box { Width = -3, Height = 12 }, new LargerOfTwoSamples.Box { Width = double.NaN, Height = double.NaN }];
        throw new NotSupportedException($"no inputs for {type}");
    }
}
