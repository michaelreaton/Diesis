// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Threading.Tasks;
using Xunit;
using Xunit.Sdk;

namespace Diesis.Samples.OldTests;

/// <summary>Classes for which a test framework does something before or after each test. The claim stands in the class, as it does in a test project.</summary>
internal static class TestClasses
{
    public static Action<string> Of(string tests) => tests switch
    {
        nameof(WithDispose) => WithDispose.Claim,
        nameof(WithDispose) + " used" => WithDispose.Whole,
        nameof(WithDisposeAsync) => WithDisposeAsync.Claim,
        nameof(WithLifetime) => WithLifetime.Claim,
        nameof(WithLifetime) + " used" => WithLifetime.Whole,
        nameof(WithFixture) => WithFixture.Claim,
        nameof(WithFixture) + " used" => WithFixture.Whole,
        nameof(InCollection) => InCollection.Claim,
        nameof(WithMark) => WithMark.Claim,
        nameof(WithMark) + " used" => WithMark.Whole,
        nameof(BelowMark) => BelowMark.Claim,
        nameof(OverridesMark) => OverridesMark.Claim,
        nameof(OverridesMark) + " used" => OverridesMark.Whole,
        nameof(Around) => Around.Claim,
        nameof(AroundMethod) => AroundMethod.Claim(),
        nameof(WithConstructor) => WithConstructor.Claim,
        nameof(WithConstructor) + " used" => WithConstructor.Whole,
        nameof(BelowConstructor) => BelowConstructor.Claim,
        nameof(OnlyKeeps) => OnlyKeeps.Claim,
        nameof(SetUpForAll.BelowSetUp) => SetUpForAll.BelowSetUp.Claim,
        nameof(SetUpForAll.BelowSetUp) + " used" => SetUpForAll.BelowSetUp.Whole,
        "Generic" => static _ => new Generic<int>().Old(),
        "Generic used" => static _ =>
        {
            using var tests = new Generic<int>();
            tests.Old();
        },
        _ => throw new ArgumentException("There is no such class.", nameof(tests)),
    };
}

internal sealed class WithDispose : IDisposable
{
    private bool _hasRun;

    public static Action<string> Claim => static _ => new WithDispose().Old();

    public static Action<string> Whole => static _ =>
    {
        using var tests = new WithDispose();
        tests.Old();
    };

    private void Old()
    {
        OldTests.Sign();
        _hasRun = true;
    }

    public void Dispose() => OldTests.Require(_hasRun);
}

internal sealed class Generic<T> : IDisposable
{
    private bool _hasRun;

    public void Old()
    {
        OldTests.Sign();
        _hasRun = true;
    }

    public void Dispose() => OldTests.Require(_hasRun);
}

internal sealed class WithDisposeAsync : IAsyncDisposable
{
    public static Action<string> Claim => static _ => OldTests.Sign();

    public ValueTask DisposeAsync() => ValueTask.CompletedTask;
}

internal sealed class WithLifetime : IAsyncLifetime
{
    public static Action<string> Claim => static _ => OldTests.Sign();

    public static Action<string> Whole => static _ =>
    {
        var tests = new WithLifetime();
        tests.InitializeAsync().GetAwaiter().GetResult();
        OldTests.Sign();
        tests.DisposeAsync().GetAwaiter().GetResult();
    };

    public Task InitializeAsync() => Task.CompletedTask;

    public Task DisposeAsync() => Task.CompletedTask;
}

internal sealed class Fixture
{
    public int Number { get; } = 3;
}

internal sealed class WithFixture : IClassFixture<Fixture>
{
    public static Action<string> Claim => static _ => OldTests.Sign();

    public static Action<string> Whole => static _ => OldTests.Require(Old(new Fixture()) == 3);

    private static int Old(Fixture fixture)
    {
        OldTests.Sign();
        return fixture.Number;
    }
}

/// <summary>Of another collection.</summary>
[CollectionDefinition("numbers")]
internal sealed class CollectedNumbers : ICollectionFixture<List<int>>;

[CollectionDefinition("old tests")]
internal sealed class CollectedTests : ICollectionFixture<Fixture>;

[Collection("old tests")]
internal sealed class InCollection
{
    public static Action<string> Claim => static _ => OldTests.Sign();
}

/// <summary>xUnit does not ask for the mark. It stands for every one that comes with a package and is not that of a test.</summary>
internal class WithMark
{
    public static Action<string> Claim => static _ => OldTests.Sign();

    public static Action<string> Whole => static _ =>
    {
        new WithMark().Prepare();
        OldTests.Sign();
    };

    [Trait("before", "each")]
    public virtual void Prepare()
    {
    }
}

internal sealed class BelowMark : WithMark
{
    public static new Action<string> Claim => static _ => OldTests.Sign();
}

internal sealed class OverridesMark : WithMark
{
    public static new Action<string> Claim => static _ => OldTests.Sign();

    public static new Action<string> Whole => static _ =>
    {
        new OverridesMark().Prepare();
        OldTests.Sign();
    };

    public override void Prepare()
    {
    }
}

internal sealed class AroundItAttribute : BeforeAfterTestAttribute;

[AroundIt]
internal sealed class Around
{
    public static Action<string> Claim => static _ => OldTests.Sign();
}

internal static class AroundMethod
{
    [Fact, AroundIt]
    public static Action<string> Claim() => static _ => OldTests.Sign();
}

internal class WithConstructor
{
    private static int s_made;

    public WithConstructor() => s_made++;

    public static Action<string> Claim => static _ => OldTests.Sign();

    public static Action<string> Whole => static reason =>
    {
        _ = new WithConstructor();
        OldTests.Require(s_made == 1);
        OldTests.Sign();
    };
}

internal sealed class BelowConstructor : WithConstructor
{
    public static new Action<string> Claim => static _ => OldTests.Sign();
}

/// <summary>Its constructor does nothing that an old test without this object could notice.</summary>
internal sealed class OnlyKeeps(string name)
{
    private readonly List<int> _numbers = new(4);

    public string Name { get; } = name;

    public int Count => _numbers.Count;

    public static Action<string> Claim => static _ => OldTests.Sign();
}
