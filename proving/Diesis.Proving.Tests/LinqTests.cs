// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Globalization;
using System.Linq;
using System.Reflection;
using System.Reflection.Metadata;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>The methods that stand in a model for what .NET's LINQ does.</summary>
public class LinqTests
{
    private const string Letters = "WS", AllLetters = "WSTKtkD";
    private const int Inputs = 62, FewInputs = 14;

    /// <summary>How many elements a Take or Skip can be given.</summary>
    private static readonly int[] Counts = [-1, 0, 1, 2, 3, 5, int.MaxValue];

    /// <summary>
    /// Every pipeline of up to three steps, with every end: the method that is translated in place of .NET's code runs beside it, on arrays, on lists, and on what gives one element after the other, as a text does. The delegates write down each call, and some of
    /// them fail for some numbers, so the order of the calls and the place where a walk stops are compared, too. Where .NET may leave out a call, a model asks for delegates that cannot fail, and only the results are compared.
    /// </summary>
    [Theory]
    [InlineData(PrimitiveTypeCode.Int32, 216)]
    [InlineData(PrimitiveTypeCode.Int64, 215)]
    [InlineData(PrimitiveTypeCode.Double, 187)]
    [InlineData(PrimitiveTypeCode.Object, 217)]
    public void A_pipeline_is_walked_as_dotnet_walks_it(PrimitiveTypeCode number, int pipelines)
    {
        MethodInfo check = typeof(LinqTests).GetMethod(nameof(Compare), BindingFlags.NonPublic | BindingFlags.Static)!;
        (Type type, Delegate make) = number switch
        {
            PrimitiveTypeCode.Int32 => (typeof(int), (Delegate)(Func<int, int>)(static x => x)),
            PrimitiveTypeCode.Int64 => (typeof(long), (Func<int, long>)(static x => (long)x << 32 | 5)),
            PrimitiveTypeCode.Double => (typeof(double), (Func<int, double>)(static x => x % 7 == 0 ? -0.0 : x / 3.0)),
            // The scale shows which one of two equal numbers was taken.
            _ => (typeof(decimal), (Func<int, decimal>)(static x => x % 2 == 0 ? x * 1.0m : x * 1.000m)),
        };
        Assert.Equal(pipelines * 3 * Inputs, (int)check.MakeGenericMethod(type).Invoke(null, [number, make, ThreeOf(Letters), 1])!);
    }

    /// <summary>The same with the steps that keep a part of the elements: Take, Skip, TakeWhile, SkipWhile and Distinct. Of the pipelines with three steps, each has some of the ends.</summary>
    [Theory]
    [InlineData(PrimitiveTypeCode.Int32)]
    [InlineData(PrimitiveTypeCode.Object)]
    public void A_pipeline_that_keeps_a_part_is_walked_as_dotnet_walks_it(PrimitiveTypeCode number)
    {
        string[] steps = [.. ThreeOf(AllLetters).Where(static s => s.Any(static l => !Letters.Contains(l)))];
        Assert.Equal(7 + 49 + 343 - 14, steps.Length);
        int runs = number == PrimitiveTypeCode.Int32 ? Compare<int>(number, static x => x, steps, 5) : Compare<decimal>(number, static x => x % 2 == 0 ? x * 1.0m : x * 1.000m, steps, 5);
        Assert.True(runs > 60_000, $"only {runs} runs");
    }

    /// <summary>The largest and the smallest number of every type. With and without a sign, the same bits have another order.</summary>
    [Theory]
    [InlineData(PrimitiveTypeCode.SByte)]
    [InlineData(PrimitiveTypeCode.Byte)]
    [InlineData(PrimitiveTypeCode.Int16)]
    [InlineData(PrimitiveTypeCode.UInt16)]
    [InlineData(PrimitiveTypeCode.Char)]
    [InlineData(PrimitiveTypeCode.UInt32)]
    [InlineData(PrimitiveTypeCode.UInt64)]
    public void The_largest_number_is_the_one_that_dotnet_finds(PrimitiveTypeCode number)
    {
        string[] steps = ["", "W", "S", "T", "K", "D", "SW"];
        int runs = number switch
        {
            PrimitiveTypeCode.SByte => Compare(number, static x => (sbyte)(x * 37), steps, 1),
            PrimitiveTypeCode.Byte => Compare(number, static x => (byte)(x * 37), steps, 1),
            PrimitiveTypeCode.Int16 => Compare(number, static x => (short)(x * 9973), steps, 1),
            PrimitiveTypeCode.UInt16 => Compare(number, static x => (ushort)(x * 9973), steps, 1),
            PrimitiveTypeCode.Char => Compare(number, static x => (char)(x * 9973), steps, 1),
            PrimitiveTypeCode.UInt32 => Compare(number, static x => (uint)x * 2654435761u, steps, 1),
            _ => Compare(number, static x => (ulong)x * 0x9e3779b97f4a7c15ul, steps, 1),
        };
        Assert.Equal(steps.Length * 2 * 3 * Inputs, runs);
    }

    /// <summary>.NET leaves out the lambda of a Select before Any, or not. A walk that calls it does so as .NET does for what gives one element after the other.</summary>
    [Fact]
    public void Any_can_call_the_lambda_of_a_select()
    {
        var shape = new PipelineShape("S", PipelineEnd.Any, null, false);
        Assert.True(shape.LeavesOutSelect);
        shape = shape with { AsksSelect = true };
        Assert.False(shape.LeavesOutSelect);
        MethodInfo walk = Assembly.Load(LinqPipelines.Write(shape)).GetType(LinqPipelines.Space + "." + LinqPipelines.Class)!.GetMethod(shape.Name)!.MakeGenericMethod(typeof(int), typeof(int));
        foreach (int[] input in (int[][])[[], [3], [3, 4]])
        {
            var first = new List<int>();
            var second = new List<int>();
            Assert.Equal(OneByOne(input).Select(x => { first.Add(x); return x; }).Any(), walk.Invoke(null, [input, (Func<int, int>)(x => { second.Add(x); return x; })]));
            Assert.Equal(input.Take(1), first);
            Assert.Equal(first, second);
        }
    }

    private static string[] ThreeOf(string letters) => ["", .. Shapes(1, letters), .. Shapes(2, letters), .. Shapes(3, letters)];

    /// <param name="number">What the elements are.</param>
    /// <param name="make">Makes an element of a small number.</param>
    /// <param name="pipelines">The steps of each pipeline.</param>
    /// <param name="every">Of three steps, each pipeline has only every so many of the ends.</param>
    private static int Compare<T>(PrimitiveTypeCode number, Func<int, T> make, string[] pipelines, int every) where T : IComparable<T>
    {
        var random = new Random(7);
        int runs = 0, turn = 0;
        int[] edges = [0, 1, -1, 2, 3, 5, 7, 10, 100, int.MaxValue, int.MinValue, int.MaxValue - 1];
        // Of double, the first two have -0.0 alone.
        T[][] inputs = [[make(0)], [make(0), make(7)], .. Enumerable.Range(0, Inputs - 2).Select(n => Enumerable.Range(0, n < 6 ? n : random.Next(n < 50 ? 9 : 90)).Select(_ => make(random.Next(3) == 0 ? edges[random.Next(edges.Length)] : random.Next(-20, 20))).ToArray())];
        if (every > 1) inputs = [.. inputs.Take(4), .. Enumerable.Range(0, FewInputs - 4).Select(_ => Enumerable.Range(0, random.Next(2, 9)).Select(_ => make(random.Next(5))).ToArray())];
        foreach (string steps in pipelines)
        {
            foreach (PipelineEnd end in Enum.GetValues<PipelineEnd>())
            {
                if ((end == PipelineEnd.All && !steps.EndsWith('W')) || (number == PrimitiveTypeCode.Double && end is PipelineEnd.Max or PipelineEnd.Min)) continue;
                bool isAboutNumbers = end is PipelineEnd.Sum or PipelineEnd.Max or PipelineEnd.Min or PipelineEnd.Average;
                if (number is not (PrimitiveTypeCode.Int32 or PrimitiveTypeCode.Int64 or PrimitiveTypeCode.Double or PrimitiveTypeCode.Object) && end is not (PipelineEnd.Max or PipelineEnd.Min)) continue;
                // A sum of whole numbers without a step is refused: there .NET goes another way.
                if (steps.Length == 0 && end == PipelineEnd.Sum && number is (PrimitiveTypeCode.Int32 or PrimitiveTypeCode.Int64)) continue;
                if (steps.Length == 0 && end == PipelineEnd.Average && number == PrimitiveTypeCode.Int64) continue;
                if (turn++ % every != 0 && steps.Length == 3) continue;
                int[] order = LinqPipelines.OrderOf(steps);
                bool mayLeaveOut = LinqPipelines.MayLeaveOut(steps, end);
                var shape = new PipelineShape(string.Concat(order.Select(i => steps[i])), end, isAboutNumbers && number != PrimitiveTypeCode.Object ? number : null, isAboutNumbers && number == PrimitiveTypeCode.Object,
                    KeepsPlace: end is PipelineEnd.Last or PipelineEnd.LastOrDefault or PipelineEnd.Single or PipelineEnd.SingleOrDefault && !steps.Contains('S') && turn % 2 == 0);
                MethodInfo walkOfList = Written(shape), walkOneByOne = end == PipelineEnd.Average && steps.Length == 0 ? Written(shape with { IsNoList = true }) : walkOfList;
                foreach (T[] input in inputs)
                {
                    foreach (IEnumerable<T> source in (IEnumerable<T>[])[input, input.ToList(), OneByOne(input)])
                    {
                        int seed = random.Next(1000);
                        int[] counts = [.. steps.Select(_ => Counts[random.Next(Counts.Length)])];
                        bool isAtTheEnd = random.Next(2) == 0;
                        var first = new List<string>();
                        var second = new List<string>();
                        object?[] own = Given(second);
                        MethodInfo walk = source is IReadOnlyList<T> ? walkOfList : walkOneByOne;
                        string expected = End(() => OfDotnet(source, steps, end, isAtTheEnd, Given(first)));
                        string got = End(() => walk.Invoke(null, [source as IReadOnlyList<T> ?? input, .. order.Where(i => steps[i] != 'D').Select(i => own[i])]));
                        Assert.True(expected == got && (mayLeaveOut || first.SequenceEqual(second)),
                            $"{steps} as {shape.Name} of {string.Join(", ", input)} with {string.Join(' ', counts)}: {expected} after {string.Join(' ', first)}, and {got} after {string.Join(' ', second)}");
                        runs++;

                        // What each step is given.
                        object?[] Given(List<string> calls)
                        {
                            return [.. steps.Select((kind, step) => kind switch
                            {
                                'T' or 'K' => counts[step],
                                'D' => null,
                                'S' => (Func<T, T>)(x => make(Called(step, x) % (every > 1 ? 6 : 50) - (every > 1 ? 0 : 20))),
                                _ => (object)(Func<T, bool>)(x => (Called(step, x) & 3) != 0),
                            })];

                            int Called(int step, T x)
                            {
                                calls.Add($"{step}:{Text(x)}");
                                int mixed = (int)(unchecked((uint)(Fold(Text(x)) + step * 31 + seed) * 2654435761u) >> 8);
                                return mixed % 40 == 0 && !mayLeaveOut ? throw new FormatException() : mixed;
                            }
                        }
                    }
                }
            }
        }
        return runs;

        static MethodInfo Written(PipelineShape shape)
        {
            MethodInfo walk = Assembly.Load(LinqPipelines.Write(shape)).GetType(LinqPipelines.Space + "." + LinqPipelines.Class)!.GetMethod(shape.Name)!;
            return shape.TypeParameters > 0 ? walk.MakeGenericMethod([.. Enumerable.Repeat(typeof(T), shape.TypeParameters)]) : walk;
        }
    }

    /// <summary>For LINQ this is neither an array nor a list, and no more is a text.</summary>
    private static IEnumerable<T> OneByOne<T>(T[] all)
    {
        foreach (T one in all) yield return one;
    }

    private static int Fold(string text) => text.Aggregate(17, static (sum, c) => unchecked(sum * 31 + c));

    private static IEnumerable<string> Shapes(int length, string letters) => length == 0 ? [""] : Shapes(length - 1, letters).SelectMany(s => letters.Select(l => s + l));

    /// <param name="source">What is walked.</param>
    /// <param name="steps">The steps.</param>
    /// <param name="end">How the query ends.</param>
    /// <param name="isAtTheEnd">Whether the last filter is given to the end: <c>First(x => …)</c> in place of <c>Where(x => …).First()</c>.</param>
    /// <param name="given">What each step is given.</param>
    private static object? OfDotnet<T>(IEnumerable<T> source, string steps, PipelineEnd end, bool isAtTheEnd, object?[] given)
    {
        IEnumerable<T> some = source;
        isAtTheEnd = end == PipelineEnd.All || (isAtTheEnd && steps.EndsWith('W') && end is PipelineEnd.Count or PipelineEnd.Any or PipelineEnd.First or PipelineEnd.FirstOrDefault or PipelineEnd.Last or PipelineEnd.LastOrDefault
            or PipelineEnd.Single or PipelineEnd.SingleOrDefault);
        for (int i = 0; i < steps.Length - (isAtTheEnd ? 1 : 0); i++)
        {
            some = steps[i] switch
            {
                'W' => some.Where((Func<T, bool>)given[i]!),
                'S' => some.Select((Func<T, T>)given[i]!),
                'T' => some.Take((int)given[i]!),
                'K' => some.Skip((int)given[i]!),
                't' => some.TakeWhile((Func<T, bool>)given[i]!),
                'k' => some.SkipWhile((Func<T, bool>)given[i]!),
                _ => some.Distinct(),
            };
        }
        var asked = isAtTheEnd ? (Func<T, bool>)given[^1]! : static _ => true;
        return end switch
        {
            PipelineEnd.Count when isAtTheEnd => some.Count(asked),
            PipelineEnd.Any when isAtTheEnd => some.Any(asked),
            PipelineEnd.First when isAtTheEnd => some.First(asked),
            PipelineEnd.FirstOrDefault when isAtTheEnd => some.FirstOrDefault(asked),
            PipelineEnd.Last when isAtTheEnd => some.Last(asked),
            PipelineEnd.LastOrDefault when isAtTheEnd => some.LastOrDefault(asked),
            PipelineEnd.Single when isAtTheEnd => some.Single(asked),
            PipelineEnd.SingleOrDefault when isAtTheEnd => some.SingleOrDefault(asked),
            PipelineEnd.Last => some.Last(),
            PipelineEnd.LastOrDefault => some.LastOrDefault(),
            PipelineEnd.Single => some.Single(),
            PipelineEnd.SingleOrDefault => some.SingleOrDefault(),
            PipelineEnd.Count => some.Count(),
            PipelineEnd.Any => some.Any(),
            PipelineEnd.All => some.All(asked),
            PipelineEnd.First => some.First(),
            PipelineEnd.FirstOrDefault => some.FirstOrDefault(),
            PipelineEnd.ToArray => some.ToArray(),
            PipelineEnd.ToList => some.ToList(),
            // For .NET an array of uint is one of int, too. So these come first.
            _ when default(T) is sbyte or byte or short or ushort or char or uint or ulong => end == PipelineEnd.Max ? some.Max() : some.Min(),
            _ => (some, end) switch
            {
                (IEnumerable<int> all, PipelineEnd.Sum) => all.Sum(),
                (IEnumerable<int> all, PipelineEnd.Max) => all.Max(),
                (IEnumerable<int> all, PipelineEnd.Average) => all.Average(),
                (IEnumerable<int> all, _) => all.Min(),
                (IEnumerable<long> all, PipelineEnd.Sum) => all.Sum(),
                (IEnumerable<long> all, PipelineEnd.Max) => all.Max(),
                (IEnumerable<long> all, PipelineEnd.Average) => all.Average(),
                (IEnumerable<long> all, _) => all.Min(),
                (IEnumerable<double> all, PipelineEnd.Average) => all.Average(),
                (IEnumerable<double> all, _) => all.Sum(),
                (IEnumerable<decimal> all, PipelineEnd.Sum) => all.Sum(),
                (IEnumerable<decimal> all, PipelineEnd.Max) => all.Max(),
                (IEnumerable<decimal> all, PipelineEnd.Average) => all.Average(),
                (IEnumerable<decimal> all, _) => all.Min(),
                _ => throw new ArgumentException("No such numbers.", nameof(source)),
            },
        };
    }

    /// <summary>How a call ends, with every bit of a number.</summary>
    private static string End(Func<object?> call)
    {
        try
        {
            return Text(call());
        }
        catch (TargetInvocationException thrown)
        {
            return thrown.InnerException!.GetType().Name;
        }
        catch (Exception thrown) when (thrown is FormatException or OverflowException or InvalidOperationException)
        {
            return thrown.GetType().Name;
        }
    }

    private static string Text(object? value) => value switch
    {
        double number => BitConverter.DoubleToInt64Bits(number).ToString("x", CultureInfo.InvariantCulture),
        decimal number => string.Join('.', decimal.GetBits(number)),
        System.Collections.IEnumerable all => $"[{string.Join(' ', all.Cast<object>().Select(Text))}]",
        _ => string.Create(CultureInfo.InvariantCulture, $"{value}"),
    };
}
