// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;

namespace Diesis.Samples.OldTests;

/// <summary>Tests as a list of results names them, one for each answer to the question whether a proof could take their place.</summary>
internal class SlowTests
{
    public static void SignOfEach()
    {
        for (int x = -1000; x <= 1000; x++) Assert.True(Integers.Sign(x) >= -1);
    }

    /// <summary>Its words are no question to a test framework, so it is not read as a claim.</summary>
    public static void SignInWords()
    {
        for (int x = -10; x < 10; x++)
            if (Integers.Sign(x).ToString().Length > 2) throw new InvalidOperationException("Too long.");
    }

    public static void Sorted()
    {
        decimal[] values = [3, 1, 2];
        RefusedArrayMethods.SortsDecimals(values);
        Assert.True(values[0] == 1);
    }

    public static void OnlyOfDotnet() => Assert.True(Math.Abs(-3) == 3);

    public static void ForEither(int x) => Assert.True(Either.Of(true, x, 0) == x);

    public static void ForAny<T>(T x) => Assert.True(Either.Of(true, x, default)!.Equals(x));

    public sealed class Inside : SlowTests;

    /// <summary>The tests are those of the class above, and this happens before each of them.</summary>
    public sealed class Prepared : SlowTests
    {
        public Prepared() => RefusedArrayMethods.SortsDecimals([2, 1]);
    }

    /// <summary>Here it happens in the constructor of what the test framework hands to the class.</summary>
    public class Handed : SlowTests, IClassFixture<Handed.Numbers>
    {
        public sealed class Numbers
        {
            public Numbers() => RefusedArrayMethods.SortsDecimals([2, 1]);
        }
    }

    public sealed class HandedToTheClassAbove : Handed;

    /// <summary>As xUnit has it.</summary>
    public interface IClassFixture<T>;

    private static class Assert
    {
        public static void True(bool holds)
        {
            if (!holds) throw new InvalidOperationException("The old test failed.");
        }
    }
}
