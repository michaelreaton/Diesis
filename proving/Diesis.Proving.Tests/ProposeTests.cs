// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Numerics;
using System.Reflection;
using System.Threading;
using System.Threading.Tasks;
using Diesis.Cli;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>Methods with a claim about them. They are read in their compiled form.</summary>
internal static class Proposed
{
    public static int Zigzag(int x) => (x << 1) ^ (x >> 31);

    public static int Unzigzag(int x) => (int)((uint)x >> 1) ^ -(x & 1);

    /// <summary>Wrong for negative numbers.</summary>
    public static int UnzigzagWrong(int x) => (x >> 1) ^ -(x & 1);

    public static int Up8(int x) => (x + 7) & ~7;

    /// <summary>Wrong for one number.</summary>
    public static int Up8ButOne(int x) => x == 1_234_567_891 ? 0 : (x + 7) & ~7;

    public static bool HasNoBitsOfItsOwn(BigInteger a) => (a ^ a).IsZero;

    public static int Up8Simple(int x)
    {
        int up = x + 7, rest = up % 8;
        return up - (rest < 0 ? rest + 8 : rest);
    }

    /// <summary>Wrong for one number, which no constant of the code gives away.</summary>
    public static int Up8Hidden(int x) => (x ^ 0x2B5A_71C3) * 5 == 0x1234_5679 ? 0 : (x + 7) & ~7;

    public static bool Share(int part, int whole)
    {
        long percent = (long)part * 100 / whole;
        return percent is >= 0 and <= 100;
    }

    public static int Middle(int a, int b) => (a + b) / 2;

    public static int MiddleByLong(int a, int b) => (int)(((long)a + b) / 2);

    public static uint Gcd(uint a, uint b) => b == 0 ? a : Gcd(b, a % b);

    public static uint GcdByLoop(uint a, uint b)
    {
        while (b != 0) (a, b) = (b, a % b);
        return a;
    }

    /// <summary>With the same question asked the other way round.</summary>
    public static uint GcdTurned(uint a, uint b)
    {
        if (b != 0) return GcdTurned(b, a % b);
        return a;
    }

    /// <summary>Wrong when the last remainder before zero is one.</summary>
    public static uint GcdWrong(uint a, uint b) => b == 0 ? a : b == 1 ? 0 : GcdWrong(b, a % b);

    /// <summary>Wrong only where one number comes out.</summary>
    public static uint GcdButOne(uint a, uint b) => b == 0 ? (a == 1_234_567_891 ? 0 : a) : GcdButOne(b, a % b);

    public static int SumTo(byte n) => n == 0 ? 0 : n + SumTo((byte)(n - 1));

    public static int SumToAtOnce(byte n) => n * (n + 1) / 2;

    public static int QuotientOrZero(int a, int b)
    {
        try
        {
            return a / b;
        }
        catch (DivideByZeroException)
        {
            return 0;
        }
    }

    public static int QuotientOrZeroAsked(int a, int b) => b == 0 ? 0 : a / b;

    /// <summary>Wrong for the one quotient that is too large, since it catches that too.</summary>
    public static int QuotientOrZeroAlways(int a, int b)
    {
        try
        {
            return a / b;
        }
        catch (ArithmeticException)
        {
            return 0;
        }
    }

    /// <summary>A record of two numbers.</summary>
    internal sealed record Pair(int First, int Second);

    public static bool SamePair(int a, int b, int c, int d) => new Pair(a, b) == new Pair(c, d);

    public static bool SamePairAsked(int a, int b, int c, int d) => a == c && b == d;

    /// <summary>Does not look at the second numbers.</summary>
    public static bool SamePairWrong(int a, int b, int c, int d) => a == c;

    public static bool HasRoom(int used, int capacity) => capacity - used >= 0;

    public static int Sum(int[] values)
    {
        int sum = 0;
        for (int i = 0; i < values.Length; i++) sum += values[i];
        return sum;
    }

    /// <summary>Wrong once there are as many values as this.</summary>
    public static int SumOf200(int[] values)
    {
        int sum = 0;
        for (int i = 0; i < values.Length && i < 200; i++) sum += values[i];
        return sum;
    }

    public static int[] Running(int[] values)
    {
        int[] sums = new int[values.Length];
        int sum = 0;
        for (int i = 0; i < values.Length; i++) sums[i] = sum += values[i];
        return sums;
    }

    /// <summary>What it gives at the beginning depends on the end.</summary>
    public static int[] FromLast(int[] values)
    {
        int[] differences = new int[values.Length];
        for (int i = 0; i < values.Length; i++) differences[i] = values[^1] - values[i];
        return differences;
    }

    private static void ForMany(Func<int, bool> condition) => Assert.True(condition(1));

    /// <summary>An old test, as one is written for a library that tries many values.</summary>
    public static void OldRoundtrip() => ForMany(static x => Unzigzag(Zigzag(x)) == x);

    public static void OldWrongRoundtrip() => ForMany(static x => UnzigzagWrong(Zigzag(x)) == x);

    public static void OldWrongArithmetic() => ForMany(static x => x + 1 == x);

    /// <summary>Two of the three are wrong.</summary>
    public static void OldWrongTwice()
    {
        ForMany(static x => UnzigzagWrong(Zigzag(x)) == x);
        ForMany(static x => Unzigzag(Zigzag(x)) == x);
        ForMany(static x => Up8ButOne(x) == Up8(x));
    }

    // ---- old tests with questions to a test framework ----

    public static void OldEveryNumber()
    {
        for (int x = -500; x <= 1000; x++) Assert.Equal(Up8Simple(x), Up8(x));
    }

    /// <summary>The number for which this one is wrong is not among those that the test takes.</summary>
    public static void OldFewNumbers()
    {
        for (int x = 1; x < 1000; x++) Assert.Equal(Up8Simple(x), Up8ButOne(x));
    }

    /// <summary>The second question is the one with the wrong answer, and only for numbers above 90.</summary>
    public static void OldWrongSecondQuestion()
    {
        for (int x = 0; x < 100; x++)
        {
            Assert.True(Up8(x) >= x);
            Assert.True(Up8(x) < 96 || x < 90);
        }
    }

    public static void OldEverySecond()
    {
        for (int x = 0; x < 100; x += 2) Assert.False(x < 0);
    }

    /// <summary>What it asks is true, but no method of the program is in it.</summary>
    public static void OldAsksNoMethod()
    {
        for (int x = -500; x <= 1000; x++) Assert.Equal(x + x, 2 * x);
    }

    public static void OldDraws()
    {
        var random = new Random(1);
        for (int n = 0; n < 1000; n++)
        {
            int low = random.Next(-50, 50), high = random.Next(-50, 50);
            if (low > high) continue;
            Assert.InRange(Middle(low, high), low, high);
        }
    }

    /// <summary>As before, without the line that leaves pairs out.</summary>
    public static void OldWrongDraws()
    {
        var random = new Random(1);
        for (int n = 0; n < 1000; n++)
        {
            int low = random.Next(-50, 50), high = random.Next(-50, 50);
            Assert.InRange(Middle(low, high), low, high);
        }
    }

    public static void OldAfterTheLoop()
    {
        int sum = 0;
        for (int x = 0; x < 10; x++)
        {
            sum += x;
            Assert.True(x < 10);
        }
        Assert.Equal(45, sum);
    }

    public static void OldTank()
    {
        var random = new Random(1);
        var tank = new Tank(random.Next(0, 100));
        for (int step = 0; step < 1000; step++)
        {
            if (random.Next(2) == 0) tank.Fill(random.Next()); else tank.Empty(random.Next());
            Assert.InRange(tank.Level, 0, tank.Size);
        }
    }

    public static void OldLeakyTank()
    {
        var random = new Random(1);
        var tank = new Tank(random.Next(0, 100));
        for (int step = 0; step < 1000; step++)
        {
            if (random.Next(2) == 0) tank.Fill(random.Next()); else tank.EmptyWrong(random.Next());
            Assert.InRange(tank.Level, 0, tank.Size);
        }
    }

    public static void OldReceipt()
    {
        var random = new Random(1);
        var receipt = new Receipt();
        for (int step = 0; step < 1000; step++)
        {
            receipt.Add(random.Next());
            Assert.Equal(receipt.Afresh(), receipt.Total);
        }
    }

    public static void OldForgetfulReceipt()
    {
        var random = new Random(1);
        var receipt = new Receipt();
        for (int step = 0; step < 1000; step++)
        {
            receipt.AddWrong(random.Next());
            Assert.Equal(receipt.Afresh(), receipt.Total);
        }
    }

    public static void OldThrows() => Assert.Throws<DivideByZeroException>(() => { _ = Share(1, 0); });

    public static void OldAsksNothing() => _ = Up8(3);

    public static int SumEach(int[] values)
    {
        int sum = 0;
        foreach (int value in values) sum += value;
        return sum;
    }

    public static int Down(int x) => x > 0 ? Down(x - 1) : 0;
}

internal sealed class Tank(int size)
{
    public int Size { get; } = size;

    public int Level { get; private set; }

    public void Fill(int n)
    {
        if (n <= Size - Level) Level += n;
    }

    public void Empty(int n)
    {
        if (n <= Level) Level -= n;
    }

    /// <summary>It gives away one more than there is.</summary>
    public void EmptyWrong(int n)
    {
        if (n <= Level + 1) Level -= n;
    }
}

internal sealed class Receipt
{
    private readonly List<int> _prices = [];

    public int Total { get; private set; }

    public void Add(int price)
    {
        _prices.Add(price);
        Total += price;
    }

    /// <summary>The total stays as it is after the third price.</summary>
    public void AddWrong(int price)
    {
        _prices.Add(price);
        if (_prices.Count <= 3) Total += price;
    }

    public int Afresh()
    {
        int sum = 0;
        foreach (int price in _prices) sum += price;
        return sum;
    }
}

/// <summary>Methods that look alike in a model, where an <c>int</c> and a <c>uint</c> have one type. They are read in their compiled form.</summary>
internal static class ProposedLookalikes
{
    public static int OrMinusOne(object? a) => a is int n ? n : -1;
    public static int OrMinusOneAsked(object? a) { if (a is not int) return -1; return (int)a; }
    public static int OrMinusOneUnsigned(object? a) => a is uint u ? (int)u : -1;
    public static int OrMinusOneGiven(int? a) => a ?? -1;
    public static int OrMinusTwoUnsigned(object? a) => a is uint and not 7 and var u ? (int)u : a is uint ? -2 : -1;

    public static bool IsNotSeven(object? a) => !(a is uint u && u == 7);
    public static bool IsNotMinusSeven(object? a) => !(a is long u && u == -7);
    public static bool IsNotSevenSigned(object? a) => !(a is int n && n == 7);
    public static bool IsNotAHalf(object? a) => !(a is float n && n == 0.5f);

    public static bool IsSmall(int a) => a < 10;
    public static bool IsSmallUnsigned(uint a) => (int)a < 10;
    public static int Half(int a) => a >> 1;
    public static uint HalfUnsigned(int a) => (uint)(a >> 1);

    public static int OfShort(short a) => a;
    public static short ToShort(int a) => (short)a;
    public static char ToChar(int a) => (char)a;

    public static void WriteFirst(ref int x, ref int y) => x = 5;
    public static void WriteSecond(ref int x, ref int y) => y = 5;
    public static void WriteFirstAgain(ref int x, ref int y) { int five = 2 + 3; x = five; }

    public static int Count(int[] a) => a.Length;
    public static int CountList(List<int> a) => a.Count;
    public static int CountSpan(ReadOnlySpan<int> a) => a.Length;
    public static int CountUnsigned(uint[] a) => a.Length;

    public static void Turn(int[] a) { for (int i = 0; i < a.Length; i++) a[i] = ~a[i]; }
    public static void TurnUnsigned(uint[] a) { for (int i = 0; i < a.Length; i++) a[i] = ~a[i]; }

    // A text or an object that a method does not look at is not in its model.
    public static int LengthOfTheFirst(string a, string b) => a.Length;
    public static int LengthOfTheSecond(string a, string b) => b.Length;
    public static int LengthOfTheFirstAgain(string a, string b) { int length = a.Length; return length; }
    public static int FirstOrMinusOne(object? a, object? b) => a is int n ? n : -1;
    public static int SecondOrMinusOne(object? a, object? b) => b is int n ? n : -1;
    public static string First(string a, string b) => a;
    public static string Second(string a, string b) => b;
    public static int OneMore(int a) => a + 1;
    public static int OneMoreNamed(int a, string name) => a + 1;
    public static int OneLess(int a) => a - 1;
    public static int OneLessNamed(int a, string name) => a - 1;

    public static void TakeAway(int a, out int b) => b = -a;
    public static int Negative(int a) => -a;

    public static int[] Copied(int[] a) { var copy = new int[a.Length]; for (int i = 0; i < a.Length; i++) copy[i] = a[i]; return copy; }
    public static List<int> CopiedToAList(int[] a) { var copy = new List<int>(); for (int i = 0; i < a.Length; i++) copy.Add(a[i]); return copy; }
    public static void Note(Dictionary<int, int> a, int b) => a[b] = b;
    public static void NoteInAny(IDictionary<int, int> a, int b) => a[b] = b;

    public static int Read(ProposedGauge gauge) => gauge.Value;

    public static bool IsNotTheLast(object? a) => !(a is Far n && n == Far.Last);
    public static bool IsNotTheLastGiven(Far a) => a != Far.Last;
    public static bool IsNotTheLeast(object? a) => !(a is Int128 n && n == Int128.MinValue);
    public static bool IsNotTheLeastGiven(Int128 a) => a != Int128.MinValue;
    public static bool IsNotTheGreatest(object? a) => !(a is UInt128 n && n == UInt128.MaxValue);
    public static bool IsNotMinusEight(Int128 a) => a != -8;
    public static bool IsNotFar(object? a) => !(a is BigInteger n && n == new BigInteger(1UL << 63));
}

internal enum Far : sbyte { None, Last = -1 }

internal class ProposedGauge
{
    public int Value { get; init; }

    public virtual int Read() => Value;

    public int ReadAtOnce() => Value;
}

internal sealed class ProposedLouderGauge : ProposedGauge
{
    public override int Read() => Value + 1;
}

/// <summary>From methods and old tests to a claim and to an example against it. No Lean is run here: scripts/propose.sh does that.</summary>
public sealed class ProposeTests
{
    private const string Here = "Diesis.Proving.Tests.Proposed.";

    private static string Assembly => typeof(Proposed).Assembly.Location;

    internal static (int Exit, string Text) Propose(params string[] args)
    {
        var text = new StringWriter();
        int exit = ConsoleOfTest.Run(() => ProposeCommand.Run([Assembly, .. args.Select(static a => a.StartsWith('.') ? Here + a[1..] : a)], static (_, run) => run()), text, both: true);
        return (exit, text.ToString());
    }

    [Fact]
    public void What_another_test_writes_at_the_same_time_is_not_read_here()
    {
        using var stop = new CancellationTokenSource();
        using var written = new ManualResetEventSlim();
        Thread other;
        using (ExecutionContext.SuppressFlow())
        {
            other = new Thread(() =>
            {
                while (!stop.IsCancellationRequested)
                {
                    Console.Out.Write("(of another test)");
                    written.Set();
                    Thread.Yield();
                }
            });
            other.Start();
        }
        try
        {
            written.Wait();
            Assert.DoesNotContain("(of another test)", Propose(".OldRoundtrip").Text, StringComparison.Ordinal);
        }
        finally
        {
            stop.Cancel();
            other.Join();
        }
    }

    [Fact]
    public void The_condition_of_an_old_test_is_shown_as_it_was_written()
    {
        (int exit, string text) = Propose(".OldRoundtrip");
        Assert.Equal(CheckExport.ExitAccepted, exit);
        Assert.Contains("For every int x: Proposed.Unzigzag(Proposed.Zigzag(x)) == x", text, StringComparison.Ordinal);
        Assert.Contains("theorem OldRoundtrip_holds (x : BitVec 32) :", text, StringComparison.Ordinal);
        // The compiler gives a lambda another name after the next change of the file.
        Assert.DoesNotContain("b__", text, StringComparison.Ordinal);
    }

    /// <summary>The first number is a call that the found example has to be; the wrong method is asked in .NET whether it is one.</summary>
    [Fact]
    public void A_wrong_condition_gets_an_example_that_fails_in_dotnet_too()
    {
        (int exit, string text) = Propose(".OldWrongRoundtrip");
        Assert.Equal(CheckExport.ExitRejected, exit);
        string value = text.Split("NO: x = ")[1].Split(':')[0];
        int x = value == "int.MinValue" ? int.MinValue : int.Parse(value, System.Globalization.CultureInfo.InvariantCulture);
        Assert.NotEqual(x, Proposed.UnzigzagWrong(Proposed.Zigzag(x)));
        Assert.DoesNotContain("theorem", text, StringComparison.Ordinal);
    }

    /// <summary>What is wrong is shown with the texts as C# has them, and the simplest that do it.</summary>
    [Theory]
    [InlineData("NothingIsQuotedWrong", null, "NO: ProposedTexts.NothingIsQuotedWrong(\"a \\\"b\\\"\") returns false")]
    [InlineData("HasPartsWrong", null, "NO: ProposedTexts.HasPartsWrong(null) throws System.ArgumentNullException")]
    [InlineData("NoTextHasASpaceWrong", null, "NO: ProposedTexts.NoTextHasASpaceWrong(\"a \") returns false")]
    [InlineData("OneLengthIsEqualWrong", null, "\") returns false")]
    [InlineData("SameBeginningIsEqualWrong", null, "\") returns false")]
    [InlineData("WhatContainsItBeginsWithItWrong", null, "\") returns false")]
    [InlineData("TrimmedIsAsLongWrong", null, "\") returns false")]
    [InlineData("AnInvoiceHasNoSlashWrong", null, "NO: ProposedTexts.AnInvoiceHasNoSlashWrong(\"/.invoice.pdf\") returns false")]
    [InlineData("AnOrderHasTenCharactersWrong", null, "NO: ProposedTexts.AnOrderHasTenCharactersWrong(\"order-eu\") returns false")]
    [InlineData("AnOrderHasNoSpaceWrong", null, "NO: ProposedTexts.AnOrderHasNoSpaceWrong(\"order- -eu\") returns false")]
    [InlineData("Parts", "PartsWrong", "NO: ProposedTexts.Parts(\"JPY\") gives 1, but PartsWrong gives 100")]
    [InlineData("Sum", "SumWrong", ") throws System.InvalidOperationException, but SumWrong gives new Diesis.Proving.Tests.Priced(0, \"")]
    public void A_wrong_claim_about_texts_gets_an_example_with_texts(string first, string? second, string says)
    {
        string[] names = [.. new[] { first, second }.OfType<string>().Select(static n => "Diesis.Proving.Tests.ProposedTexts." + n)];
        (int exit, string text) = Propose(names);
        Assert.Equal(CheckExport.ExitRejected, exit);
        Assert.Contains(says, text, StringComparison.Ordinal);
    }

    [Theory]
    [InlineData("Sum", "SumTurned")]
    [InlineData("Parts", "PartsByIf")]
    [InlineData("HasAt", "HasAtByIndex")]
    [InlineData("HasParts", null)]
    [InlineData("ACommentHasTwoSlashes", null)]
    [InlineData("ASourceIsNotEmpty", null)]
    [InlineData("AnOrderHasEightCharacters", null)]
    [InlineData("EqualBothWays", null)]
    [InlineData("EqualHaveOneLength", null)]
    [InlineData("EmptyIsNullOrEmpty", null)]
    [InlineData("CapitalOnce", null)]
    public void There_is_no_example_against_what_is_true_of_texts(string first, string? second)
    {
        MethodClaim claim = Claim(second is null ? ClaimKind.Holds : ClaimKind.Same, "ProposedTexts." + first, second is null ? null : "ProposedTexts." + second, null);
        var search = new ClaimSearch(claim);
        Assert.Null(search.Run(20_000));
        Assert.True(search.Tried > 1000);
        // Only where a method asks for the length does it matter that no text is longer than an int can say.
        Assert.Equal(first is "EqualHaveOneLength" or "EmptyIsNullOrEmpty" or "HasAt" or "ACommentHasTwoSlashes" or "ASourceIsNotEmpty" or "AnOrderHasEightCharacters", claim.InLean().Before.Contains(".units.size < 2147483648", StringComparison.Ordinal));
    }

    public static TheoryData<string, string, string> WrongPairs => new()
    {
        { "Up8", "Up8ButOne", "same" },
        { "Middle", "MiddleByLong", "same" },
        { "Sum", "SumOf200", "same" },
        { "Gcd", "GcdWrong", "same" },
        { "SamePair", "SamePairWrong", "same" },
        { "QuotientOrZero", "QuotientOrZeroAlways", "same" },
        { "Zigzag", "UnzigzagWrong", "back" },
    };

    [Theory]
    [MemberData(nameof(WrongPairs))]
    public void Two_methods_that_differ_somewhere_get_values_for_which_they_do(string first, string second, string kind)
    {
        MethodClaim claim = Claim(kind == "same" ? ClaimKind.Same : ClaimKind.Back, first, second, null);
        (object[] values, string wrong) = Assert.NotNull(new ClaimSearch(claim).Run(100_000));
        object?[] given = [.. values.Select(Value)];
        object? one = Call(first, given), two = Call(second, kind == "same" ? given : [one]);
        Assert.NotEqual(kind == "same" ? one : given[0], two);
        Assert.NotEmpty(wrong);
    }

    [Theory]
    [InlineData("Up8", "Up8", "same")]
    [InlineData("Zigzag", "Unzigzag", "back")]
    [InlineData("Sum", "Sum", "same")]
    [InlineData("Gcd", "GcdByLoop", "same")]
    [InlineData("SamePair", "SamePairAsked", "same")]
    [InlineData("SumTo", "SumToAtOnce", "same")]
    [InlineData("QuotientOrZero", "QuotientOrZeroAsked", "same")]
    public void There_is_no_example_against_what_is_true(string first, string second, string kind)
    {
        var search = new ClaimSearch(Claim(kind == "same" ? ClaimKind.Same : ClaimKind.Back, first, second, null));
        Assert.Null(search.Run(2_000));
        Assert.True(search.Tried > 100, $"only {search.Tried} inputs");
    }

    /// <summary>What one of them is given could not be given to the other one, or is something else there. In the model it looks the same.</summary>
    [Theory]
    [InlineData("OrMinusOne", "OrMinusOneUnsigned", "same")]
    [InlineData("OrMinusOne", "OrMinusOneGiven", "same")]
    [InlineData("IsSmall", "IsSmallUnsigned", "same")]
    [InlineData("Half", "HalfUnsigned", "same")]
    [InlineData("WriteFirst", "WriteSecond", "same")]
    [InlineData("Count", "CountUnsigned", "same")]
    [InlineData("Turn", "TurnUnsigned", "same")]
    [InlineData("OfShort", "ToChar", "back")]
    [InlineData("Turn", "TurnUnsigned", "back")]
    [InlineData("OrMinusOne", "OrMinusOneUnsigned", null)]
    [InlineData("LengthOfTheFirst", "LengthOfTheSecond", "same")]
    [InlineData("FirstOrMinusOne", "SecondOrMinusOne", "same")]
    [InlineData("OneMore", "OneMoreNamed", "same")]
    [InlineData("First", "Second", "back")]
    [InlineData("OneMore", "OneLessNamed", "back")]
    public void Two_methods_with_other_types_or_that_write_something_else_are_not_compared(string first, string second, string? kind)
    {
        string type = typeof(ProposedLookalikes).FullName!;
        (int exit, string text) = Propose([$"{type}.{first}", $"{type}.{second}", .. kind is null ? (string[])[] : ["--claim", kind]]);
        Assert.Equal(CheckExport.ExitRefused, exit);
        Assert.Contains(kind == "same" ? "a comparison with a method that has other parameters or another result than" : "the way back from", text, StringComparison.Ordinal);
    }

    [Theory]
    [InlineData("OrMinusOne", "OrMinusOneAsked", "same", "For every object a: ")]
    [InlineData("WriteFirst", "WriteFirstAgain", "same", "For every int x, int y, where x and y are different places: ")]
    [InlineData("Count", "CountList", "same", "For every int[] a: ")]
    [InlineData("Count", "CountSpan", "same", "For every int[] a: ")]
    [InlineData("OfShort", "ToShort", "back", "For every short a: ")]
    [InlineData("Turn", "Turn", "back", "For every int[] a: ProposedLookalikes.Turn makes a again of what ProposedLookalikes.Turn(a) leaves.")]
    [InlineData("LengthOfTheFirst", "LengthOfTheFirstAgain", "same", "For every string a, string b: ProposedLookalikes.LengthOfTheFirst(a, b) gives the same as ProposedLookalikes.LengthOfTheFirstAgain(a, b), or ")]
    [InlineData("OneMoreNamed", "OneLess", "back", "For every int a, string name: ProposedLookalikes.OneLess(ProposedLookalikes.OneMoreNamed(a, name)) gives a back.")]
    [InlineData("TakeAway", "Negative", "back", "For every int a: ProposedLookalikes.Negative makes a again of what ProposedLookalikes.TakeAway(a, out b) leaves.")]
    public void Two_methods_with_the_same_types_are_compared(string first, string second, string kind, string begins)
    {
        string type = typeof(ProposedLookalikes).FullName!;
        (int exit, string text) = Propose($"{type}.{first}", $"{type}.{second}", "--claim", kind);
        Assert.StartsWith(begins, text, StringComparison.Ordinal);
        Assert.Equal(CheckExport.ExitAccepted, exit);
    }

    /// <summary>Without a word about the kind of the claim. Where C# has two types for the same content, the sentence says so, and has no call where C# makes the one into the other by no way of its own.</summary>
    [Theory]
    [InlineData("Count", "CountList", "CountList takes a as System.Collections.Generic.List<int> with the same content.", "a", "the method ProposedLookalikes.CountList(System.Collections.Generic.List<int>) with a")]
    [InlineData("Count", "CountSpan", "CountSpan takes a as System.ReadOnlySpan<int> with the same content.")]
    [InlineData("Copied", "CopiedToAList", "Its result is System.Collections.Generic.List<int> with the same content.")]
    [InlineData("Note", "NoteInAny", "NoteInAny takes a as System.Collections.Generic.IDictionary<int, int> with the same content.", "a, b")]
    public void Two_methods_that_take_the_same_content_are_compared_without_asking_for_it(string first, string second, string says, string given = "a", string? inWords = null)
    {
        string type = typeof(ProposedLookalikes).FullName!;
        (int exit, string text) = Propose($"{type}.{first}", $"{type}.{second}");
        Assert.Equal(CheckExport.ExitAccepted, exit);
        Assert.Contains($"ProposedLookalikes.{first}({given}) gives the same as {inWords ?? $"ProposedLookalikes.{second}({given})"}, or throws the same exception.", text, StringComparison.Ordinal);
        Assert.Contains(says, text, StringComparison.Ordinal);
    }

    /// <summary>The proof is about the method that is named. A class below it can have another one.</summary>
    [Fact]
    public void A_claim_about_a_method_that_can_be_overridden_says_that_it_is_about_this_one()
    {
        string gauge = typeof(ProposedGauge).FullName!, read = $"{typeof(ProposedLookalikes).FullName}.Read";
        const string Beside = " This is about ProposedGauge.Read itself, and not about a method that another class has in its place.";
        foreach (string[] two in (string[][])[[$"{gauge}.Read", read], [read, $"{gauge}.Read"]])
        {
            (int exit, string text) = Propose([.. two, "--claim", "same"]);
            Assert.Equal(CheckExport.ExitAccepted, exit);
            Assert.Contains(Beside, text, StringComparison.Ordinal);
        }
        (int all, string plain) = Propose($"{gauge}.ReadAtOnce", read);
        Assert.Equal(CheckExport.ExitAccepted, all);
        Assert.DoesNotContain("itself", plain, StringComparison.Ordinal);
        ProposedGauge louder = new ProposedLouderGauge { Value = 1 };
        Assert.NotEqual(louder.Read(), ProposedLookalikes.Read(louder));
    }

    public static TheoryData<string, object, string> ExamplesThatAreHardToWrite => new()
    {
        { "IsNotTheLast", Far.Last, "(Diesis.Proving.Tests.Far)(-1)" },
        { "IsNotTheLastGiven", Far.Last, "(Diesis.Proving.Tests.Far)(-1)" },
        { "IsNotTheLeast", Int128.MinValue, "System.Int128.Parse(\"-170141183460469231731687303715884105728\")" },
        { "IsNotTheLeastGiven", Int128.MinValue, "System.Int128.Parse(\"-170141183460469231731687303715884105728\")" },
        { "IsNotTheGreatest", UInt128.MaxValue, "System.UInt128.Parse(\"340282366920938463463374607431768211455\")" },
        { "IsNotMinusEight", (Int128)(-8), "-8" },
        { "IsNotFar", new BigInteger(1UL << 63), "System.Numerics.BigInteger.Parse(\"9223372036854775808\")" },
    };

    /// <summary>C# has no way to write some numbers, and wants brackets around one below zero behind the name of a type.</summary>
    [Theory]
    [MemberData(nameof(ExamplesThatAreHardToWrite))]
    public void An_example_is_written_so_that_CSharp_reads_it(string method, object given, string written)
    {
        (int exit, string text) = Propose($"{typeof(ProposedLookalikes).FullName}.{method}");
        Assert.Equal(CheckExport.ExitRejected, exit);
        Assert.Contains($"NO: {nameof(ProposedLookalikes)}.{method}({written}) returns false", text, StringComparison.Ordinal);
        Assert.Equal(false, typeof(ProposedLookalikes).GetMethod(method)!.Invoke(null, [given]));
    }

    /// <summary>In an <c>object</c> a <c>7</c> is an <c>int</c>. For a method that asks for a <c>uint</c> it would be no example.</summary>
    [Theory]
    [InlineData("IsNotSeven", null, 7u, "IsNotSeven((uint)7) returns false")]
    [InlineData("IsNotMinusSeven", null, -7L, "IsNotMinusSeven((long)(-7)) returns false")]
    [InlineData("IsNotSevenSigned", null, 7, "IsNotSevenSigned(7) returns false")]
    [InlineData("IsNotAHalf", null, 0.5f, "IsNotAHalf(0.5f) returns false")]
    [InlineData("OrMinusOneUnsigned", "OrMinusTwoUnsigned", 7u, "OrMinusOneUnsigned((uint)7) gives 7, but OrMinusTwoUnsigned gives -2")]
    public void An_example_with_an_object_has_the_type_of_the_number(string first, string? second, object given, string says)
    {
        string type = typeof(ProposedLookalikes).FullName!;
        (int exit, string text) = Propose([$"{type}.{first}", .. second is null ? (string[])[] : [$"{type}.{second}"]]);
        Assert.Equal(CheckExport.ExitRejected, exit);
        Assert.StartsWith("For every object a: ", text, StringComparison.Ordinal);
        Assert.Contains($"NO: {nameof(ProposedLookalikes)}.{says}", text, StringComparison.Ordinal);
        object? one = typeof(ProposedLookalikes).GetMethod(first)!.Invoke(null, [given]);
        Assert.Equal(second is null ? false : 7, one);
        if (second is not null) Assert.Equal(-2, typeof(ProposedLookalikes).GetMethod(second)!.Invoke(null, [given]));
    }

    /// <summary>More time is only advised where the time was used up, and for the bits of a <c>BigInteger</c> the theorems are named.</summary>
    [Fact]
    public void What_is_left_does_not_ask_for_time_that_would_not_help()
    {
        var folder = new ProofFolder(Path.GetTempPath());
        string numbers = new ClaimProof(Claim(ClaimKind.Same, "Up8", "Up8Simple", null), folder).Left(), bits = new ClaimProof(Claim(ClaimKind.Holds, "HasNoBitsOfItsOwn", null, null), folder).Left();
        Assert.Contains("gave up before the time was over", numbers, StringComparison.Ordinal);
        Assert.DoesNotContain("--seconds", numbers, StringComparison.Ordinal);
        Assert.Contains("BigInteger.xor_returns", bits, StringComparison.Ordinal);
        Assert.DoesNotContain("--seconds", bits, StringComparison.Ordinal);
    }

    [Fact]
    public void The_first_part_of_the_input_is_told_from_the_whole()
    {
        Assert.Null(new ClaimSearch(Claim(ClaimKind.FirstPart, "Running", null, null)).Run(2_000));
        (object[] values, string wrong) = Assert.NotNull(new ClaimSearch(Claim(ClaimKind.FirstPart, "FromLast", null, null)).Run(100_000));
        int[] all = (int[])Value(values[0])!;
        Assert.Contains(Enumerable.Range(0, all.Length), n => !Proposed.FromLast(all[..n]).SequenceEqual(Proposed.FromLast(all).Take(n)));
        Assert.Contains("when only the first", wrong, StringComparison.Ordinal);
    }

    /// <summary>Every calculation that looks ahead gets an input that shows it, however it does that.</summary>
    [Theory]
    [InlineData("Shares")]
    [InlineData("WithTheNext")]
    [InlineData("LaidFromTheEnd")]
    [InlineData("OtherForOneLength")]
    [InlineData("OneMore")]
    [InlineData("LastCorrected")]
    public void A_calculation_that_looks_ahead_is_shown_to(string name)
    {
        (int exit, string text) = Propose($"{typeof(ProposedLoopsThatLookAhead).FullName}.{name}", "--claim", "first-part");
        Assert.Equal(CheckExport.ExitRejected, exit);
        Assert.Contains($"NO: {nameof(ProposedLoopsThatLookAhead)}.{name}(", text, StringComparison.Ordinal);
        Assert.DoesNotContain("theorem", text, StringComparison.Ordinal);
        // An int is written with its sign.
        Assert.DoesNotMatch("[0-9]{11}|429496[0-9]{4}", text.Contains("double[]", StringComparison.Ordinal) ? "" : text);
    }

    [Theory]
    [InlineData("RunningTotal")]
    [InlineData("Windows")]
    [InlineData("MovingSum")]
    [InlineData("Differences")]
    [InlineData("SumsBefore")]
    [InlineData("Records")]
    [InlineData("MeansOfMeans")]
    [InlineData("ShareOfHighValues")]
    [InlineData("Gains")]
    [InlineData("Weighted")]
    public void A_calculation_that_does_not_look_ahead_gets_a_statement_that_says_so(string name)
    {
        (int exit, string text) = Propose($"{typeof(ProposedLoops).FullName}.{name}", "--claim", "first-part");
        Assert.Equal(CheckExport.ExitAccepted, exit);
        Assert.Contains($"theorem {name}_of_first_part", text, StringComparison.Ordinal);
        Assert.Contains("r.toList <+: q.toList", text, StringComparison.Ordinal);
    }

    [Theory]
    [InlineData("Windows")]
    [InlineData("MovingSum")]
    [InlineData("Records")]
    public void Two_ways_to_write_a_loop_are_told_apart_only_when_they_differ(string name)
    {
        string first = $"{typeof(ProposedLoops).FullName}.{name}";
        (int right, string says) = Propose(first, $"{typeof(ProposedLoopsAgain).FullName}.{name}", "--claim", "same");
        Assert.Equal(CheckExport.ExitAccepted, right);
        Assert.Contains($"theorem {name}_same_as_{name}", says, StringComparison.Ordinal);
        (int wrong, string example) = Propose(first, $"{typeof(ProposedLoopsAlmost).FullName}.{name}", "--claim", "same");
        Assert.Equal(CheckExport.ExitRejected, wrong);
        Assert.Contains($"NO: {nameof(ProposedLoops)}.{name}(", example, StringComparison.Ordinal);
    }

    [Theory]
    [InlineData("Added")]
    [InlineData("AddedPositive")]
    [InlineData("HasNegative")]
    [InlineData("AllBelow")]
    [InlineData("CountAbove")]
    [InlineData("Largest")]
    [InlineData("Mean")]
    public void A_query_and_a_loop_are_told_apart_only_when_they_differ(string name)
    {
        string first = $"{typeof(ProposedQueries).FullName}.{name}";
        (int right, string says) = Propose(first, $"{typeof(ProposedQueriesAgain).FullName}.{name}", "--claim", "same");
        Assert.Equal(CheckExport.ExitAccepted, right);
        Assert.Contains($"theorem {name}_same_as_{name}", says, StringComparison.Ordinal);
        (int wrong, string example) = Propose(first, $"{typeof(ProposedQueriesAlmost).FullName}.{name}", "--claim", "same");
        Assert.Equal(CheckExport.ExitRejected, wrong);
        Assert.Contains($"NO: {nameof(ProposedQueries)}.{name}(", example, StringComparison.Ordinal);
        Assert.DoesNotContain("theorem", example, StringComparison.Ordinal);
    }

    /// <summary>
    /// Whoever has found something is asked once to name Diesis, beneath the first example, however many there are, and is told that nobody has to. Without an example nobody is asked, and neither is anybody when the claim is
    /// about no method of the program.
    /// </summary>
    [Theory]
    [InlineData(".OldRoundtrip", 0)]
    [InlineData(".OldWrongRoundtrip", 1)]
    [InlineData(".OldWrongTwice", 2)]
    [InlineData(".OldWrongArithmetic", 1, false)]
    public void Only_an_example_comes_with_the_request_to_be_named(string test, int examples, bool isAboutAMethod = true)
    {
        (int exit, string text) = Propose(test);
        Assert.Equal(examples == 0 ? CheckExport.ExitAccepted : CheckExport.ExitRejected, exit);
        Assert.Equal(examples, text.Split("  NO: ").Length - 1);
        string[] lines = text.Split('\n', StringSplitOptions.TrimEntries);
        int first = Array.FindIndex(lines, static l => l.StartsWith("NO: ", StringComparison.Ordinal));
        Assert.Equal(first < 0 || !isAboutAMethod ? [] : [first + 1], Enumerable.Range(0, lines.Length).Where(i => lines[i] == ProposeCommand.PleaseName));
        Assert.Contains("a request, not a condition", ProposeCommand.PleaseName, StringComparison.Ordinal);
    }

    /// <summary>A limit that a person has given stands in the sentence and in the statement, and no example lies outside of it.</summary>
    [Fact]
    public void Limits_are_part_of_the_claim()
    {
        (int without, string example) = Propose(".HasRoom");
        Assert.Equal(CheckExport.ExitRejected, without);
        Assert.Contains("NO: Proposed.HasRoom(", example, StringComparison.Ordinal);
        (int with, string text) = Propose(".HasRoom", "--given", "0 <= used <= capacity");
        Assert.Equal(CheckExport.ExitAccepted, with);
        Assert.Contains("with 0 <= used and used <= capacity: Proposed.HasRoom(used, capacity) returns true.", text, StringComparison.Ordinal);
        Assert.Contains("(given1 : 0 ≤ used.toInt) (given2 : used.toInt ≤ capacity.toInt)", text, StringComparison.Ordinal);
        (int twice, string same) = Propose(".HasRoom", "--given", "0 <= used", "--given", "used <= capacity");
        Assert.Equal(CheckExport.ExitAccepted, twice);
        Assert.Contains("(given1 : 0 ≤ used.toInt) (given2 : used.toInt ≤ capacity.toInt)", same, StringComparison.Ordinal);
    }

    [Theory]
    [InlineData("used < ")]
    [InlineData("other < 3")]
    [InlineData("used + capacity < 3")]
    [InlineData("used")]
    public void A_limit_that_is_not_understood_is_refused(string given) => Assert.Equal(CheckExport.ExitRefused, Propose(".HasRoom", "--given", given).Exit);

    [Theory]
    [InlineData(CheckExport.ExitUsage)]
    [InlineData(CheckExport.ExitUsage, ".Up8", "--claim", "perhaps")]
    [InlineData(CheckExport.ExitUsage, ".Up8", "--seconds", "0")]
    [InlineData(CheckExport.ExitUsage, ".Up8", "--out")]
    [InlineData(CheckExport.ExitUsage, ".Up8", ".Up8", ".Up8")]
    [InlineData(CheckExport.ExitRefused, ".Nowhere")]
    [InlineData(CheckExport.ExitRefused, ".Up8")]
    [InlineData(CheckExport.ExitRefused, ".Up8", "--claim", "same")]
    [InlineData(CheckExport.ExitRefused, ".Up8", ".Sum", "--claim", "same")]
    [InlineData(CheckExport.ExitRefused, ".Up8", "--claim", "first-part")]
    [InlineData(CheckExport.ExitRefused, ".Down")]
    public void What_can_not_be_claimed_is_said(int exit, params string[] args)
    {
        (int said, string text) = Propose(args);
        Assert.Equal(exit, said);
        Assert.NotEmpty(text);
    }

    [Fact]
    public void Every_file_of_the_library_is_in_the_build()
    {
        Assert.Contains("DotnetBits.lean", CodeModels.LibraryFiles);
        foreach (string file in CodeModels.LibraryFiles) Assert.NotEmpty(CodeModels.LibraryFile(file));
    }

    /// <summary>Lean needs a minute for that module, so a proof that can do without it does not name it.</summary>
    [Fact]
    public void Only_a_proof_that_walks_imports_the_walk()
    {
        Assert.Contains(CodeModels.WalkModule + ".lean", CodeModels.LibraryFiles);
        var proof = new ClaimProof(Claim(ClaimKind.Holds, "HasRoom", null, null), new ProofFolder(Path.GetTempPath()));
        Assert.DoesNotContain(CodeModels.WalkModule, proof.Text("by_its_bits"), StringComparison.Ordinal);
        string walk = proof.Text("by_its_walk", library: CodeModels.WalkModule);
        Assert.Contains($"import {CodeModels.WalkModule}\n", walk.ReplaceLineEndings("\n"), StringComparison.Ordinal);
        Assert.DoesNotContain("import DotnetBits", walk, StringComparison.Ordinal);
    }

    // ---- old tests with questions to a test framework ---------------------------------------

    public static TheoryData<string, string> OldTests => new()
    {
        { "OldEveryNumber", "For every int x with -500 <= x and x <= 1000: Proposed.Up8Simple(x) == Proposed.Up8(x)" },
        { "OldFewNumbers", "For every int x with 1 <= x and x < 1000: Proposed.Up8Simple(x) == Proposed.Up8ButOne(x)" },
        { "OldEverySecond", "The test goes through x in steps of 2. The claim is about the numbers between them too." },
        { "OldDraws", "with -50 <= low and low < 50 and -50 <= high and high < 50 and low <= high:" },
        { "OldAfterTheLoop", "What the test asks after the last round is not in this claim." },
        { "OldTank", "OldTank never fails, however many rounds it makes and whatever they draw. After each round: tank.Level >= 0 && tank.Size >= tank.Level." },
        { "OldReceipt", "After each round: receipt.Afresh() == receipt.Total." },
    };

    [Theory]
    [MemberData(nameof(OldTests))]
    public void An_old_test_is_read_with_its_limits_and_what_it_asks_beyond(string test, string says)
    {
        (int exit, string text) = Propose("." + test);
        Assert.Contains(says, text, StringComparison.Ordinal);
        Assert.Contains($"theorem {test}_holds", text, StringComparison.Ordinal);
        Assert.Equal(CheckExport.ExitAccepted, exit);
    }

    [Theory]
    [InlineData("OldWrongSecondQuestion", "x = 9")]
    [InlineData("OldWrongDraws", "low = ")]
    [InlineData("OldLeakyTank", "tank.EmptyWrong(")]
    [InlineData("OldForgetfulReceipt", "in round 4, after these calls: new Receipt(); receipt.AddWrong(")]
    public void An_old_test_that_can_fail_gets_the_calls_that_do_it(string test, string how)
    {
        (int exit, string text) = Propose("." + test);
        Assert.Equal(CheckExport.ExitRejected, exit);
        Assert.Contains(how, text.Split("NO: ")[1], StringComparison.Ordinal);
        Assert.DoesNotContain("theorem", text, StringComparison.Ordinal);
    }

    /// <summary>A proof of arithmetic alone is none about the program, so nobody is sent on to make a test of it.</summary>
    [Fact]
    public void A_condition_that_calls_no_method_is_said_to_be_about_none()
    {
        const string Said = "No method of your program is in this condition";
        Assert.Contains(Said, Propose(".OldAsksNoMethod").Text, StringComparison.Ordinal);
        Assert.DoesNotContain(Said, Propose(".OldEveryNumber").Text, StringComparison.Ordinal);
    }

    /// <summary>What cannot be read as a whole is refused: half of a question would be a claim that nobody made.</summary>
    [Theory]
    [InlineData("OldThrows", "No model")]
    [InlineData("OldAsksNothing", "asks nothing")]
    public void An_old_test_that_is_not_understood_is_refused(string test, string says)
    {
        (int exit, string text) = Propose("." + test);
        Assert.Equal(CheckExport.ExitRefused, exit);
        Assert.Contains(says, text, StringComparison.Ordinal);
    }

    /// <summary>The rule is what the test asks where that is enough, and a wrong object has none.</summary>
    [Fact]
    public void A_rule_for_the_rounds_is_found_only_where_there_is_one()
    {
        Assert.NotNull(new RoundRule(Read("OldTank")).Find());
        Assert.NotNull(new RoundRule(Read("OldReceipt")).Find());
        Assert.Null(new RoundRule(Read("OldLeakyTank")).Find());

        static MethodClaim Read(string test)
        {
            CodeAssembly assembly = CodeLibrary.Beside(Assembly, null).Open(Assembly);
            return Assert.Single(MethodClaim.InTest(Assert.Single(CodeModels.Find(assembly, Here + test)), null));
        }
    }

    [Fact]
    public void A_loop_over_an_array_is_told_as_steps_and_another_loop_is_not()
    {
        CodeAssembly assembly = CodeLibrary.Beside(Assembly, null).Open(Assembly);
        MethodModel Of(string name) => CodeModels.ModelOf(Assert.Single(CodeModels.Find(assembly, Here + name)));
        Assert.Contains("(values.toList.drop k).foldl", ArrayWalk.Theorem(Of("SumEach"), "t"), StringComparison.Ordinal);
        Assert.Null(ArrayWalk.Theorem(Of("Up8"), "t"));
        Assert.Null(ArrayWalk.Theorem(Of("Running"), "t"));
    }

    /// <summary>Several ways to prove a claim are tried side by side, and all read the library with the methods. Whoever asked closes it afterwards, also when the disk is full.</summary>
    [Theory]
    [InlineData("a proof")]
    [InlineData("a failure")]
    [InlineData("a failure before the last try begins")]
    [InlineData("a failure, and another one while it stops")]
    [InlineData("nothing")]
    public void No_try_runs_any_more_when_the_search_ends(string first)
    {
        using var stop = new CancellationTokenSource();
        int running = 0;
        if (first.StartsWith("a failure", StringComparison.Ordinal))
            Assert.Equal("the disk is full", Assert.Throws<IOException>(() => ClaimProof.FirstOf(Tries(), stop)).Message);
        else Assert.Equal(first == "nothing" ? null : first, ClaimProof.FirstOf(Tries(), stop));
        Assert.Equal(0, Volatile.Read(ref running));
        // The caller asks afterwards whether the time was over, and that is known by the same mark.
        Assert.Equal(first != "nothing", stop.IsCancellationRequested);

        IEnumerable<Task<string?>> Tries()
        {
            if (first != "nothing") yield return Other();
            if (first.EndsWith("begins", StringComparison.Ordinal)) throw new IOException("the disk is full");
            yield return first.StartsWith("a failure", StringComparison.Ordinal) ? Task.FromException<string?>(new IOException("the disk is full")) : Task.FromResult(first == "nothing" ? null : first);
        }

        async Task<string?> Other()
        {
            Interlocked.Increment(ref running);
            try
            {
                await Task.Delay(Timeout.Infinite, stop.Token);
            }
            catch (OperationCanceledException)
            {
                // It still has to put something away. Whoever does not wait for that is faster.
                await Task.Delay(100);
            }
            Interlocked.Decrement(ref running);
            return first.EndsWith("stops", StringComparison.Ordinal) ? throw new InvalidOperationException() : null;
        }
    }

    /// <summary>A part of the library of the framework is built in advance, beside the search. When that fails and no try needed it, nobody has to hear of it, and the library stays open until it has ended.</summary>
    [Fact]
    public void What_runs_beside_the_search_has_ended_afterwards_and_does_not_change_its_answer()
    {
        using var stop = new CancellationTokenSource();
        ClaimProof.StopAndWait(stop, Task.FromException(new InvalidOperationException()));
        Assert.True(stop.IsCancellationRequested);

        using var other = new CancellationTokenSource();
        using CancellationTokenRegistration fails = other.Token.Register(static () => throw new InvalidOperationException("one process cannot be ended"));
        bool hasEnded = false;
        Task running = End();
        Assert.Throws<AggregateException>(() => ClaimProof.StopAndWait(other, running));
        Assert.True(hasEnded);

        async Task End()
        {
            await Task.Delay(Timeout.Infinite, other.Token).ConfigureAwait(ConfigureAwaitOptions.SuppressThrowing);
            await Task.Delay(100);
            hasEnded = true;
        }
    }

    [Fact]
    public void A_folder_that_cannot_be_written_is_named_and_not_the_library()
    {
        string file = Path.GetTempFileName();
        try
        {
            (int exit, string text) = Propose(".HasRoom", "--given", "0 <= used", "--given", "used <= capacity", "--out", file);
            Assert.Equal(CheckExport.ExitNoInput, exit);
            Assert.Contains($"diesis: the proof cannot be tried in {file}: ", text, StringComparison.Ordinal);
            Assert.DoesNotContain("cannot read", text, StringComparison.Ordinal);
        }
        finally
        {
            File.Delete(file);
        }
    }

    private static MethodClaim Claim(ClaimKind kind, string first, string? second, string? given)
    {
        CodeLibrary library = CodeLibrary.Beside(Assembly, null);
        CodeAssembly assembly = library.Open(Assembly);
        CilMethod Of(string name) => Assert.Single(CodeModels.Find(assembly, name.Contains('.', StringComparison.Ordinal) ? "Diesis.Proving.Tests." + name : Here + name));
        return MethodClaim.Of(kind, Of(first), second is null ? null : Of(second), given);
    }

    /// <summary>What a method gives, or the type of the exception that it throws.</summary>
    private static object? Call(string name, object?[] values)
    {
        MethodInfo method = typeof(Proposed).GetMethod(name, BindingFlags.Public | BindingFlags.Static)!;
        ParameterInfo[] parameters = method.GetParameters();
        try
        {
            return method.Invoke(null, [.. values.Select((v, i) => v is int number && parameters[i].ParameterType == typeof(uint) ? (uint)number : v)]);
        }
        catch (TargetInvocationException thrown)
        {
            return thrown.InnerException!.GetType();
        }
    }

    private static object? Value(object value) => value is object[] elements ? elements.Select(static e => (int)(uint)(UInt128)e).ToArray() : (int)(uint)(UInt128)value;
}
