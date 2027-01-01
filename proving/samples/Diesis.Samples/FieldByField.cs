// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;

namespace Diesis.Samples;

internal struct Step3
{
    public int X, Y, Z;

    public readonly int Sum() => unchecked(X + Y + Z);
    public void Turn() { X = ~X; Y = ~Y; Z = ~Z; }
    public void Set(int all) { X = all; Y = all; Z = all; }
}

internal struct Lane
{
    public Step3 From;
    public Step3 To;
    public bool IsOpen;
}

internal struct Step2<T>
{
    public T First;
    public T Second;
}

internal struct Real3
{
    public double X, Y, Z;
}

/// <summary>A struct with a text in it.</summary>
internal struct NamedStep
{
    public string Name;
    public int X;
}

/// <summary>A struct with an array in it.</summary>
internal struct StepWithRow
{
    public int X;
    public int[] Row;
}

internal sealed class Receipt(int number)
{
    public readonly int Number = number;
}

/// <summary>A struct with an object in it that never changes.</summary>
internal struct PaidStep(int number)
{
    public Receipt Receipt = new(number);
    public int X = number;
}

/// <summary>Structs of .NET, each of which a model knows as numbers.</summary>
internal struct MeasuredStep
{
    public Guid Id;
    public DateTimeOffset At;
    public TimeSpan Took;
    public DateOnly Day;
    public TimeOnly Time;
    public Half Share;
    public Int128 All;
    public Index From;
    public KeyValuePair<int, long?> Pair;
}

internal sealed class StepHolder
{
    public Step3 At;
}

/// <summary>The constructor and the <c>init</c> setter hand on the object together with a field of it that nobody else can write to.</summary>
internal sealed class StepsThatStay
{
    public readonly Step3 At;
    private readonly Step3 _next;

    public StepsThatStay(Step3 at)
    {
        At = at;
        FieldByField.OfAReadOnlyField(this, out At);
    }

    public Step3 Next
    {
        get => _next;
        init
        {
            _next = value;
            FieldByField.OfAnInitSetter(this, out _next);
        }
    }
}

internal sealed class StepsInside
{
    public required StepsThatStay Steps;
}

internal interface IHasLength
{
    int Length { get; }
}

/// <summary>A struct without fields has one value, and nobody has to write it.</summary>
internal struct NoStep : IHasLength
{
    public readonly int Length => 0;
}

/// <summary>A constructor calls the setters of its own struct. That of <c>Length</c> reads the struct, too, so C# clears the fields first that have no value yet.</summary>
internal struct Stretch
{
    public int Start { get; set; }
    public long End { get; set; }
    public long Length { readonly get => End - Start; set => End = Start + value; }

    public Stretch(int start, long end)
    {
        Start = start;
        End = end;
    }

    public Stretch(long length)
    {
        Length = length;
        Start = 2;
    }
}

/// <summary>A constructor reads properties of its own struct that it has written just before, while others have no value yet.</summary>
internal readonly struct Band
{
    public int Low { get; }
    public int High { get; }
    public long Sum { get; }

    public Band(int low, int size)
    {
        Low = low;
        High = Low + size;
        Sum = (long)Low + High;
    }
}

internal struct Mixed
{
    public NoStep None;
    public char Letter;
    public DayOfWeek Day;
    public int? Maybe;
    public (int Count, bool IsOpen) Both;
    public decimal Price;
    public DateTime When;
}

/// <summary>Methods that fill a struct field by field. Until the last field is written, the struct as a whole has no value.</summary>
internal static class FieldByField
{
    public static void Add(ref Step3 left, ref Step3 right, out Step3 result)
    {
        unchecked
        {
            result.X = left.X + right.X;
            result.Y = left.Y + right.Y;
            result.Z = left.Z + right.Z;
        }
    }

    /// <summary>Each line reads another field than the one before it has written, so with one place for both it gives something else.</summary>
    public static void Cycle(in Step3 from, out Step3 result) { result.X = from.Y; result.Y = from.Z; result.Z = from.X; }

    public static Step3 Added(Step3 left, Step3 right) { Add(ref left, ref right, out Step3 sum); return sum; }
    public static Step3 Twice(Step3 step) { Add(ref step, ref step, out Step3 sum); return sum; }
    public static int AddedAndOneMore(Step3 left, Step3 right, out Step3 result) { Add(ref left, ref right, out result); result.Y ^= 1; return result.Y; }

    public static void InAnotherOrder(int by, out Step3 result)
    {
        if (by > 0) { result.X = by; result.Y = 1; result.Z = by - 1; }
        else { result.Z = by ^ 3; result.X = 7; result.Y = by; }
    }

    public static void OneFieldInTwoWays(int by, out Step3 result)
    {
        result.Z = 5;
        if (by > 0) result.X = by; else result.X = ~by;
        result.Y = result.X ^ result.Z;
    }

    public static bool TryFill(int by, out Step3 result)
    {
        if (by < 0) { result = default; return false; }
        result.X = by;
        result.Y = by ^ 1;
        result.Z = by ^ 2;
        return true;
    }

    public static void AroundALoop(byte rounds, out Step3 result)
    {
        result.X = 3;
        int last = 1;
        for (int i = 0; i < rounds; i++) last ^= i;
        result.Y = last;
        result.Z = result.X ^ last;
    }

    public static void OneFieldInEachRound(byte rounds, out Step3 result)
    {
        result.Y = rounds;
        result.X = 1;
        for (int i = 0; i < rounds; i++) result.X ^= i + result.Y;
        result.Z = result.X;
    }

    /// <summary>What a round writes for the first time, the code after the loop reads.</summary>
    public static void FirstInTheLoop(byte rounds, out Step3 result)
    {
        result.X = 1;
        int i = 0;
        do { result.Y = result.X ^ i; result.X = i; } while (++i < rounds);
        result.Z = result.Y;
    }

    public static void Nested(int by, in Step3 to, out Lane result)
    {
        result.From.X = by;
        result.To = to;
        result.From.Z = result.To.Y;
        result.IsOpen = by > 0;
        result.From.Y = 2;
        result.To.Z = by ^ 1;
    }

    /// <summary>A method of a field that is whole, while the others have no value yet.</summary>
    public static int OfAWholeField(int by, out Lane result)
    {
        result.From.X = by;
        result.From.Y = by ^ 5;
        result.From.Z = 1;
        result.From.Turn();
        int sum = result.From.Sum();
        result.To = result.From;
        result.IsOpen = sum == by;
        return sum;
    }

    private static void Number(int from, out int number) => number = from ^ 9;
    private static void Raise(ref int number) => number ^= 6;

    public static void FieldsHandedOut(int by, out Step3 result)
    {
        Number(by, out result.Y);
        Number(result.Y, out result.X);
        Raise(ref result.X);
        result.Z = 0;
        Raise(ref result.Z);
    }

    public static void StructsHandedOut(int by, out Lane result)
    {
        InAnotherOrder(by, out result.To);
        result.IsOpen = TryFill(by, out result.From);
        Add(ref result.From, ref result.To, out Step3 sum);
        result.To.X = sum.Z;
    }

    /// <summary>With a zero it ends when one field is written. A model says that it throws, and nothing about that field.</summary>
    public static void EndsInTheMiddle(int by, int of, out Step3 result) { result.X = by; result.Y = 100 / of; result.Z = 1; }

    public static void Caught(int by, int of, out Step3 result)
    {
        result.X = by;
        try
        {
            result.Y = 100 / of;
            result.Z = result.Y;
        }
        catch (DivideByZeroException)
        {
            result.Y = result.X;
            result.Z = 4;
        }
    }

    public static void OfTwoTypes(int by, long other, out Step2<int> one, out Step2<long> two)
    {
        one.Second = by;
        two.Second = other;
        one.First = one.Second ^ 1;
        two.First = two.Second ^ 2;
    }

    /// <summary>In one place, the first struct would be gone when the method ends.</summary>
    public static void TwoOfThem(int by, out Step3 one, out Step3 two)
    {
        two.X = by;
        one.X = by ^ 1;
        one.Y = 1;
        two.Y = 2;
        two.Z = one.X;
        one.Z = 3;
    }

    /// <summary>What a local is made of field by field has no zeros left in it.</summary>
    public static int InALocal(int by)
    {
        Step3 step;
        step.X = by;
        step.Z = by ^ 1;
        step.Y = step.X ^ step.Z;
        return step.Sum();
    }

    public static void OfAnObject(StepHolder holder, out Step3 result) { result.X = holder.At.Y; result.Y = holder.At.X; result.Z = holder.At.Y; }
    public static void OfAReadOnlyField(StepsThatStay steps, out Step3 result) { result.X = steps.At.Y; result.Y = steps.At.Z; result.Z = steps.At.X; }
    public static void OfAnInitSetter(StepsThatStay steps, out Step3 result) { result.X = steps.Next.Y; result.Y = steps.Next.Z; result.Z = steps.Next.X; }
    public static void OfAnObjectInside(StepsInside holder, out Step3 result) { result.X = holder.Steps.At.Y; result.Y = holder.Steps.At.Z; result.Z = holder.Steps.At.X; }

    public static void OfAnyObject(object? it, out Step3 result)
    {
        result.X = 1;
        if (it is StepsThatStay steps) { result.Y = steps.At.X; result.Z = steps.At.Y; }
        else { result.Y = 2; result.Z = 3; }
    }

    public static Stretch OfItsSetters(int start, long end) => new(start, end);
    public static Stretch OfASetterThatReads(long length) => new(length);
    public static Band OfItsOwnGetters(int low, int size) => new(low, size);

    // What has a text or an object in it is written as a whole first.
    public static void AfterDefault(int by, string name, out NamedStep result) { result = default; result.X = by; result.Name = name; }
    public static void AfterAConstructor(int by, out PaidStep result) { result = new PaidStep(by); result.X = ~by; }

    public static void OfDotnet(in MeasuredStep from, out MeasuredStep result)
    {
        result.Id = from.Id;
        result.At = from.At;
        result.Took = from.Took;
        result.Day = from.Day;
        result.Time = from.Time;
        result.Share = from.Share;
        result.All = from.All;
        result.From = from.From;
        result.Pair = from.Pair;
    }

    public static int OfOtherNumbers(int by, out Mixed result)
    {
        result.Letter = (char)by;
        result.Day = (DayOfWeek)(by & 3);
        result.Maybe = by > 5 ? by : null;
        result.Both.IsOpen = by > 1;
        result.Both.Count = by ^ result.Letter;
        result.Price = by;
        result.When = new DateTime(2026, 12, 31);
        return result.None.Length + result.Both.Count;
    }
}

/// <summary>The same with <c>double</c>.</summary>
internal static class FieldByFieldOfReals
{
    public static void Cross(ref Real3 left, ref Real3 right, out Real3 result)
    {
        result.X = (left.Y * right.Z) - (left.Z * right.Y);
        result.Y = (left.Z * right.X) - (left.X * right.Z);
        result.Z = (left.X * right.Y) - (left.Y * right.X);
    }

    public static Real3 Crossed(Real3 left, Real3 right) { Cross(ref left, ref right, out Real3 result); return result; }
}

/// <summary>The same with something that no model says. C# takes <c>ref</c> for a place that has a value already, and so lets a method read it, or leave it as it is.</summary>
internal static class NotEachField
{
    public static int ReadsWhatWasThere(ref Step3 result) { int old = result.X; result.X = 1; result.Y = 2; result.Z = 3; return old; }
    public static void LeavesOne(ref Step3 result) { result.X = 1; result.Z = 3; }
    public static void LeavesAll(ref Step3 result) => _ = result;
    public static void LeavesOneOfAField(int by, ref Lane result) { result.From.X = by; result.From.Z = by; result.To = default; result.IsOpen = true; }
    public static void OnOneWayOnly(int by, ref Step3 result) { if (by > 0) result.X = by; result.Y = 1; result.Z = 2; }
    public static void OnlyWhenThereIsARound(byte rounds, ref Step3 result) { result.X = 1; result.Y = 2; for (int i = 0; i < rounds; i++) result.Z = i; }
    public static void FromTheRoundBefore(byte rounds, ref Step3 result) { result.X = 1; result.Z = 2; int i = 0; do { result.X ^= result.Y; result.Y = i; } while (++i < rounds); }
    public static int CopiesTheWhole(ref Step3 result) { result.X = 1; result.Y = 2; Step3 copy = result; result.Z = 3; return copy.Sum(); }
    public static int CallsAMethodOfTheWhole(ref Step3 result) { result.X = 1; result.Y = 2; int sum = result.Sum(); result.Z = 3; return sum; }
    public static void ChangesTheWhole(ref Step3 result) { result.X = 1; result.Y = 2; result.Turn(); result.Z = 3; }
    public static void HandsOverTheWhole(ref Step3 result) { result.X = 1; result.Z = 2; FieldByField.Cycle(in result, out Step3 turned); result = turned; }
    public static int CaughtBeforeItIsThere(int by, int of, ref Step3 result)
    {
        result.X = by;
        result.Z = 1;
        try
        {
            result.Y = 100 / of;
        }
        catch (DivideByZeroException)
        {
            result.X = 2;
        }
        return result.X;
    }
}

/// <summary>What C# allows with <c>out</c>, and has no model.</summary>
internal static class FieldsWithoutAModel
{
    public static Step3 IntoOneOfItsOwn(Step3 step) { FieldByField.Cycle(in step, out step); return step; }
    /// <summary>After the exception the caller could read what was written before it.</summary>
    public static int CallsWhatEndsInTheMiddle(int by, int of)
    {
        try
        {
            FieldByField.EndsInTheMiddle(by, of, out Step3 result);
            return result.Y;
        }
        catch (DivideByZeroException)
        {
            return -1;
        }
    }

    public static void WithAText(int by, out NamedStep result) { result.X = by; result.Name = "step"; }
    public static void WithAnObject(int by, out PaidStep result) { result.X = by; result.Receipt = new Receipt(by); }
    public static void WithAnArray(int by, out StepWithRow result) { result.X = by; result.Row = [by]; }
}
