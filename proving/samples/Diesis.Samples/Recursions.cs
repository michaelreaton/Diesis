// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;

namespace Diesis.Samples;

/// <summary>Methods that call themselves. For every input there are few enough calls inside each other for the stack of a thread.</summary>
public static class Recursions
{
    public static uint GreatestCommonDivisor(uint a, uint b) => b == 0 ? a : GreatestCommonDivisor(b, a % b);
    public static uint GreatestCommonDivisorByLoop(uint a, uint b) { while (b != 0) { (a, b) = (b, a % b); } return a; }
    public static int WithSigns(int a, int b) { if (b == 0) return a; return WithSigns(b, a % b); }
    public static int SumTo(byte n) => n == 0 ? 0 : n + SumTo((byte)(n - 1));
    public static int CheckedFactorial(byte n) => n <= 1 ? 1 : checked(n * CheckedFactorial((byte)(n - 1)));
    public static int Digits(ulong n) => n < 10 ? 1 : 1 + Digits(n / 10);
    public static int DigitSum(uint n, int sum) => n == 0 ? sum : DigitSum(n / 10, sum + (int)(n % 10));

    public static int Power(int of, uint times)
    {
        if (times == 0) return 1;
        int half = Power(of, times / 2);
        return times % 2 == 0 ? half * half : half * half * of;
    }

    /// <summary>Two calls in one, and the second is given what the first one gave.</summary>
    public static int Twice(byte n, int x)
    {
        if (n % 8 == 0) return x ^ n;
        int first = Twice((byte)(n - 1), x + 1);
        return first - Twice((byte)(n - 1), first);
    }

    /// <summary>Fails far inside, and all calls around it end with that.</summary>
    public static int FailsInside(byte n, int by) => n % 32 == 0 ? 100 / by : FailsInside((byte)(n - 1), by - 1) + 1;

    public static long Fibonacci(byte n) => n % 12 is 0 or 1 ? n % 12 : Fibonacci((byte)(n % 12 - 1)) + Fibonacci((byte)(n % 12 - 2));

    /// <summary>With a number that is not used, and one that stays.</summary>
    public static bool Reaches(byte n, int unused, byte end) => n == end || (n != 255 && Reaches((byte)(n + 1), unused ^ 1, end));

    public static Stretch Walk(Stretch step) => step.Left == 0 ? step : Walk(new Stretch { Left = (byte)(step.Left - 1), At = step.At * 3 + step.Left });

    /// <summary>A loop first, and then a method that calls itself.</summary>
    public static uint OfAll(uint[] values) { uint all = 0; foreach (uint value in values) all = GreatestCommonDivisor(all, value); return all; }

    /// <summary>A parameter with the name that a model gives to the method.</summary>
    public static int Named(byte self, int s) => self == 0 ? s : Named((byte)(self >> 1), s + self);

    public static int Caught(byte n, int by) { int inside = SumTo(n); try { return inside / by; } catch (DivideByZeroException) { return inside; } }

    /// <summary>Where one is and how far one has to go.</summary>
    public struct Stretch
    {
        public byte Left { get; set; }

        public int At { get; set; }
    }
}

/// <summary>Methods whose calls end only for some numbers, or are too many for a stack. No test runs them.</summary>
internal static class DeepRecursions
{
    public static int Factorial(int n) => n <= 1 ? 1 : n * Factorial(n - 1);
    public static int Forever(int n) => Forever(n + 1);
}

/// <summary>Methods that call themselves and have no model, each because of one thing.</summary>
internal static class RefusedRecursions
{
    public static int Turn(int n) => n <= 1 ? 1 : Refused.Itself(n - 1);
    public static int OfArray(int[] values, int i) => i >= values.Length ? 0 : values[i] + OfArray(values, i + 1);
    public static int ByPlace(ref int left) { if (left <= 0) return 0; left--; return 1 + ByPlace(ref left); }
    public static void Nothing(int n) { if (n > 0) Nothing(n - 1); }
    public static int[] GivesArray(int n) => n <= 0 ? new int[1] : GivesArray(n - 1);
    public static int InLoop(int n) { int sum = 0; for (int i = 0; i < n; i++) sum += InLoop(i); return sum; }
    public static int AfterLoop(int n) { int x = n; while (x > 9) x /= 10; return n <= 0 ? x : x + AfterLoop(n - 1); }
    public static int InTry(int n) { try { return n <= 0 ? 10 / n : InTry(n - 1); } catch (DivideByZeroException) { return 0; } }
    public static int OfText(string text, int n) => n <= 0 ? 0 : OfText(text, n - 1);
    public static int OfObject(object? value, int n) => n <= 0 ? (value is int number ? number : -1) : OfObject(value, n - 1);
    public static int OfAnotherObject(object? value, int n) => n <= 0 ? (value is int number ? number : -1) : OfAnotherObject(n, n - 1);
    public static int CaughtAround(byte n, int by) { try { return Recursions.FailsInside(n, by); } catch (DivideByZeroException) { return -1; } }
}
