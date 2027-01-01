// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Linq;
using System.Reflection;
using Xunit;

namespace Diesis.Proving.Tests;

[Flags]
internal enum SignedMarks : sbyte { None = 0, First = 1, Second = 2, Sign = -128 }

[Flags]
internal enum SmallMarks : byte { None = 0, First = 1, Second = 2, Sign = 0x80 }

[Flags]
internal enum WideMarks : ushort { None = 0, First = 1, Second = 2, Sign = 0x8000 }

/// <summary>Methods that carry a number in an object, most of them through loops. They are read in their compiled form.</summary>
internal static class BoxedNumbers
{
    public static int AfterALoop(int x, int n) { object box = x; int sum = 0; for (int i = 0; i < (n & 7); i++) sum += i; return sum + (int)box; }
    public static int InALoop(int x, int n) { object box = x + 1; int sum = 0; for (int i = 0; i < (n & 7); i++) sum += (int)box * i; return sum; }
    public static int InTwoLoops(int x, int n) { object box = x; int sum = 0; for (int i = 0; i < (n & 3); i++) { for (int k = 0; k < i; k++) sum += (int)box + k; sum ^= (int)box; } return sum - (int)box; }
    public static int OfAConstant(int x, int n) { object box = 7; int sum = x; for (int i = 0; i < (n & 7); i++) sum += (int)box; return sum; }
    public static long OfAStruct(int x, int n) { object box = new DateTime(x & 0xffff); long sum = 0; for (int i = 0; i < (n & 7); i++) sum += ((DateTime)box).Ticks; return sum + ((DateTime)box).Ticks; }
    public static int LeftFromTheInside(int x, int n) { object box = x; for (int i = 0; i < 4; i++) for (int k = 0; k < 4; k++) if (i * k == (n & 15)) goto Found; return -(int)box; Found: return (int)box; }
    public static int ByteAsShort(byte x, int n) { object box = (short)x; return (short)box + n; }
    public static int ByteAsUShort(byte x, int n) { object box = (ushort)x; return box is ushort number ? number - n : n; }
    public static int ByteAsChar(byte x, int n) { object box = (char)x; return (char)box ^ n; }
    public static int SByteAsShort(sbyte x, int n) { object box = (short)x; return (short)box * n; }
    public static int SByteAsByte(sbyte x, int n) { object box = (byte)x; return (byte)box + n; }
    public static int ShortAsUShort(short x, int n) { object box = (ushort)x; return (ushort)box + n; }
    public static int OfTwoMarks(SignedMarks x, int n) { object box = ~x ^ (SignedMarks)n; return (int)(SignedMarks)box; }
    public static int OfThreeMarks(WideMarks x, int n) { object box = x & ~(WideMarks)n | WideMarks.Sign; return (int)(WideMarks)box; }
    public static bool OnTwoWays(SmallMarks[] marks, int i, SmallMarks asked) => (i >= 0 && i < marks.Length ? marks[i] : SmallMarks.None).HasFlag(asked);
    public static bool OnThreeWays(SmallMarks[] marks, int i, SmallMarks asked) => (i >= 0 && i < marks.Length ? marks[i] & ~asked : i == -7 ? SmallMarks.Sign : asked | SmallMarks.Second).HasFlag(asked | SmallMarks.First);
    public static int OrThrows(byte x, int n) { object box = n > 3 ? x : n < -3 ? throw new ArgumentException("no") : (byte)200; return (byte)box + n; }
    public static char OfAText(string x, int n) { object box = n >= 0 && n < x.Length ? x[n] : '!'; return (char)box; }
    public static int OfAMadeOne(int x, int n) { object box = x; for (int i = 0; i < (n & 7); i++) box = i; return (int)box; }
}

/// <summary>It counts a number without a sign. What is derived from it may ask for another type.</summary>
internal class Meter { public virtual int Read(object? a) => a is uint u ? (int)u : -1; }

internal sealed class SignedMeter : Meter { public override int Read(object? a) => a is int n ? n : -1; }

internal sealed class DoubleMeter : Meter { public override int Read(object? a) => a is uint u ? (int)u * 2 : -2; }

internal class MeterOf<T> where T : struct { public virtual int Read(object? a) => a is T ? 1 : -1; }

internal sealed class DayMeterOf<T> : MeterOf<T> where T : struct { public override int Read(object? a) => a is DayOfWeek day ? (int)day : -1; }

/// <summary>Methods that hand an object on before they ask for its type themselves.</summary>
internal static class HandedOnNumbers
{
    private static int Number(object? a) => a is uint u ? (int)u : -1;

    public static int ToAnotherOne(object? a) { int read = Number(a); return a is uint ? read : -read; }
    public static int ToOneThatIsDerived(object? a) { Meter meter = new DoubleMeter(); int read = meter.Read(a); return a is uint u ? read + (int)u : read; }
    public static int InEachRound(object? a, int n) { int sum = 0; for (int i = 0; i < (n & 3); i++) sum += Number(a) + i; return a is uint ? sum : -sum; }
    public static int InEachRoundOfTwoLoops(object? a, int n) { int sum = 0; for (int i = 0; i < (n & 3); i++) for (int k = 0; k < i; k++) sum += Number(a) + k; return a is uint ? sum : -sum; }

    public static int AfterAQuestionAboutNull(object? a) { if (a is null) return -9; int read = Number(a); return a is uint u ? read + (int)u : read; }
    public static int InEachRoundAfterAQuestionAboutNull(object? a, int n) { if (a is null) return -9; int sum = 0; for (int i = 0; i < (n & 3); i++) sum += Number(a) + i; return a is uint ? sum : -sum; }

    public static int ToOneThatAsksForAnotherTypeAfterAQuestionAboutNull(object? a) { if (a is null) return -9; Meter meter = new SignedMeter(); int read = meter.Read(a); return a is uint u ? read + (int)u : read; }
    public static int ToOneThatAsksForAnotherType(object? a) { Meter meter = new SignedMeter(); int read = meter.Read(a); return a is uint u ? read + (int)u : read; }
    public static int ToOneThatAsksAfterwards(object? a) { Meter meter = new SignedMeter(); return a is uint ? meter.Read(a) : 0; }
    public static int ToAnEnumeration(object? a) { MeterOf<int> meter = new DayMeterOf<int>(); int read = meter.Read(a); return a is int ? read : -read; }
}

/// <summary>A number in an object that a method carries along or hands on.</summary>
public class BoxedNumberTests
{
    private static readonly string Here = typeof(BoxedNumbers).Assembly.Location;

    /// <summary>A <c>uint</c> and an <c>int</c> have one type in the model, and so have an enumeration and its number. So it is not enough that the object has the right one there.</summary>
    [Theory]
    [InlineData(nameof(HandedOnNumbers.ToAnotherOne), 7u, 7, 1)]
    [InlineData(nameof(HandedOnNumbers.ToOneThatIsDerived), 7u, 21, -2)]
    [InlineData(nameof(HandedOnNumbers.InEachRound), 7u, 24, 0, 3)]
    [InlineData(nameof(HandedOnNumbers.InEachRoundOfTwoLoops), 7u, 22, 2, 3)]
    [InlineData(nameof(HandedOnNumbers.AfterAQuestionAboutNull), 7u, 14, -1)]
    [InlineData(nameof(HandedOnNumbers.InEachRoundAfterAQuestionAboutNull), 7u, 24, 0, 3)]
    [InlineData(nameof(HandedOnNumbers.ToOneThatAsksForAnotherTypeAfterAQuestionAboutNull), 7u, 6, 7, null, "an object of a type that is not known")]
    [InlineData(nameof(HandedOnNumbers.ToOneThatAsksAfterwards), 7u, -1, 0, null, "an object of a type that is not known")]
    [InlineData(nameof(HandedOnNumbers.ToOneThatAsksForAnotherType), 7u, 6, 7, null, "an object of a type that is not known")]
    [InlineData(nameof(HandedOnNumbers.ToAnEnumeration), 7, -1, 1, null, "an object of a type that is not known")]
    public void An_object_is_handed_on_to_a_method_that_asks_for_the_same_type(string method, object given, int gives, int ofAnother, int? rounds = null, string? refused = null)
    {
        MethodBase compiled = typeof(HandedOnNumbers).GetMethod(method)!;
        object another = given is uint number ? (int)number : (object)7u;
        object?[] more = rounds is { } n ? [n] : [];
        Assert.Equal(gives, compiled.Invoke(null, [given, .. more]));
        if (refused is not null)
        {
            Assert.Equal(refused, Assert.Throws<NotModeledException>(() => CompiledCodeTests.ModelsOf(Here, $"{typeof(HandedOnNumbers).FullName}.{method}")).Construct);
            return;
        }
        Assert.Equal(ofAnother, compiled.Invoke(null, [another, .. more]));
        CodeModels models = CompiledCodeTests.ModelsOf(Here, $"{typeof(HandedOnNumbers).FullName}.{method}");
        Assert.NotEmpty(models.Write());
        MethodModel model = models.Methods.Single(m => m.Model.Method.Name == method).Model;
        int[] results = [.. CompiledCodeSupport.Inputs(CompiledCodeSupport.LeavesOf(model, compiled), new Random(3), 200).Select(input =>
        {
            (ModelValue[] values, ModelValue? result, string? exception) = CompiledCodeSupport.RunCompiled(model, compiled, input, static place => Assert.Fail(place));
            Assert.True(new ModelRunner(models).Agrees(model, values, result, exception, out string ends), $"({string.Join(", ", input)}): the model {ends}, the method {exception ?? "returns"}");
            return (int)(uint)result!.Literal;
        })];
        Assert.True(results.Distinct().Count() > 5);
    }

    [Theory]
    [InlineData(nameof(BoxedNumbers.AfterALoop))]
    [InlineData(nameof(BoxedNumbers.InALoop))]
    [InlineData(nameof(BoxedNumbers.InTwoLoops))]
    [InlineData(nameof(BoxedNumbers.OfAConstant))]
    [InlineData(nameof(BoxedNumbers.OfAStruct))]
    [InlineData(nameof(BoxedNumbers.LeftFromTheInside))]
    [InlineData(nameof(BoxedNumbers.ByteAsShort))]
    [InlineData(nameof(BoxedNumbers.ByteAsUShort))]
    [InlineData(nameof(BoxedNumbers.ByteAsChar))]
    [InlineData(nameof(BoxedNumbers.SByteAsShort))]
    [InlineData(nameof(BoxedNumbers.SByteAsByte))]
    [InlineData(nameof(BoxedNumbers.ShortAsUShort))]
    [InlineData(nameof(BoxedNumbers.OfTwoMarks))]
    [InlineData(nameof(BoxedNumbers.OfThreeMarks))]
    [InlineData(nameof(BoxedNumbers.OnTwoWays))]
    [InlineData(nameof(BoxedNumbers.OnThreeWays))]
    [InlineData(nameof(BoxedNumbers.OrThrows))]
    [InlineData(nameof(BoxedNumbers.OfAText))]
    public void Each_round_has_the_number_in_the_object(string method)
    {
        CodeModels models = CompiledCodeTests.ModelsOf(Here, $"{typeof(BoxedNumbers).FullName}.{method}");
        // The text is written, too: it is there that a number from outside of a round would have no name.
        Assert.NotEmpty(models.Write());
        var runner = new ModelRunner(models);
        MethodModel model = models.Methods.Single(m => m.Model.Method.Name == method).Model;
        MethodBase compiled = typeof(BoxedNumbers).GetMethod(method)!;
        foreach (object?[] input in CompiledCodeSupport.Inputs(CompiledCodeSupport.LeavesOf(model, compiled), new Random(3), 200))
        {
            (ModelValue[] given, ModelValue? result, string? exception) = CompiledCodeSupport.RunCompiled(model, compiled, input, static place => Assert.Fail(place));
            Assert.True(runner.Agrees(model, given, result, exception, out string ends), $"({string.Join(", ", input)}): the model {ends}, the method {exception ?? "returns"}");
        }
    }

    [Fact]
    public void An_object_that_a_loop_replaces_is_refused()
        => Assert.Equal("the instruction unbox.any", Assert.Throws<NotModeledException>(() => CompiledCodeTests.ModelsOf(Here, $"{typeof(BoxedNumbers).FullName}.{nameof(BoxedNumbers.OfAMadeOne)}")).Construct);
}
