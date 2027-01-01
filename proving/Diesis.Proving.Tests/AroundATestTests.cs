// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>Old tests in classes for which a test framework does something before or after a test. In a process of its own nobody does that for them, unless <c>Otherwise</c> does.</summary>
public class AroundATestTests
{
    public static TheoryData<string, string> Left => new()
    {
        { "WithDispose", "WithDispose.Dispose" },
        { "WithDisposeAsync", "WithDisposeAsync.DisposeAsync" },
        { "WithLifetime", "WithLifetime.InitializeAsync" },
        { "WithFixture", "the constructor of Fixture" },
        { "InCollection", "the constructor of Fixture" },
        { "WithMark", "WithMark.Prepare" },
        { "BelowMark", "WithMark.Prepare" },
        { "OverridesMark", "OverridesMark.Prepare" },
        { "Around", "[AroundItAttribute]" },
        { "Generic", "Generic`1.Dispose" },
        { "AroundMethod", "[AroundItAttribute]" },
        { "WithConstructor", "the constructor of WithConstructor" },
        { "BelowConstructor", "the constructor of WithConstructor" },
        { "BelowSetUp", "ForAll.Begin" },
    };

    [Theory]
    [MemberData(nameof(Left))]
    public void What_the_framework_does_around_a_test_is_named_when_nobody_does_it(string tests, string left)
        => Assert.Contains($"Otherwise does not run {left}. A test framework does that around a test", Assert.Throws<CodeProofException>(() => WatchedTestTests.Run(tests)).Message, StringComparison.Ordinal);

    [Theory]
    [InlineData("WithDispose used")]
    [InlineData("WithLifetime used")]
    [InlineData("WithFixture used")]
    [InlineData("WithMark used")]
    [InlineData("OverridesMark used")]
    [InlineData("WithConstructor used")]
    [InlineData("BelowSetUp used")]
    [InlineData("OnlyKeeps")]
    [InlineData("Generic used")]
    public void A_test_that_does_it_itself_is_replaced(string tests)
    {
        ClaimResult result = WatchedTestTests.Run(tests);
        Assert.True(result.Status == ClaimStatus.Proved, result.Message);
    }

    // The next two are about a class that has its test from a class in another project. Here .NET stands for that project, and List<string>.Add for the test.

    [Fact]
    public void What_the_framework_does_in_the_project_of_the_object_is_named_too()
    {
        using var code = new LoadedCode();
        Assert.Contains("does not run Names.Begin.", Assert.Throws<CodeNotReadException>(() => new AroundATest(new Names().Add, static _ => false, code).RequireNothing()).Message, StringComparison.Ordinal);
    }

    [Theory]
    [InlineData(typeof(Names), true)]
    [InlineData(typeof(Counted), false)]
    public void A_constructor_that_only_makes_the_object_of_the_test_is_no_part_of_what_is_tested(Type tests, bool isNone)
    {
        using var code = new LoadedCode();
        var around = new AroundATest(((List<string>)Activator.CreateInstance(tests)!).Add, static _ => true, code);
        Assert.Equal(isNone, around.OnlyMakesTheObject(code.MethodOf(tests.GetConstructor([])!)));
        // An object that the test makes by itself is another matter.
        Assert.False(around.OnlyMakesTheObject(code.MethodOf(typeof(Other).GetConstructor([])!)));
        Assert.False(around.OnlyMakesTheObject(code.MethodOf(typeof(Names).GetMethod(nameof(Names.Begin))!)));
    }

    private sealed class Names : List<string>
    {
        [AssemblyInitialize]
        public static void Begin()
        {
        }
    }

    private sealed class Counted : List<string>
    {
        private static int s_made;

        public Counted() => s_made++;
    }

    private sealed class Other;

    [AttributeUsage(AttributeTargets.Method)]
    private sealed class AssemblyInitializeAttribute : Attribute;
}
