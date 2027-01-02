// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Globalization;
using System.Threading;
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
        nameof(WorksInDispose) => WorksInDispose.Claim,
        nameof(WithDisposeAsync) => WithDisposeAsync.Claim,
        nameof(WithLifetime) => WithLifetime.Claim,
        nameof(WithLifetime) + " used" => WithLifetime.Whole,
        nameof(WithFixture) => WithFixture.Claim,
        nameof(WithFixture) + " used" => WithFixture.Whole,
        nameof(InCollection) => InCollection.Claim,
        nameof(InInheritedCollection) => InInheritedCollection.Claim,
        nameof(InMarkedCollection) => InMarkedCollection.Claim,
        nameof(WithLaterFixture) => WithLaterFixture.Claim,
        nameof(WithCountedFixture) => WithCountedFixture.Claim,
        nameof(WithMark) => WithMark.Claim,
        nameof(WithMark) + " used" => WithMark.Whole,
        nameof(BelowMark) => BelowMark.Claim,
        nameof(OverridesMark) => OverridesMark.Claim,
        nameof(OverridesMark) + " used" => OverridesMark.Whole,
        nameof(Around) => Around.Claim,
        nameof(AroundMethod) => AroundMethod.Claim(),
        nameof(BelowAround) => BelowAround.Claim,
        nameof(OverridesAround) => OverridesAround.Claim,
        nameof(AsOwnFact) => AsOwnFact.Claim,
        nameof(WithOwnValues) => WithOwnValues.Claim,
        nameof(WithData) => WithData.Claim,
        nameof(WithData) + " half" => WithData.Half,
        nameof(WithData) + " used" => WithData.Whole,
        nameof(WithKeptData) => WithKeptData.Claim,
        nameof(WithKeptData) + " used" => WithKeptData.Whole,
        nameof(WithConstructor) => WithConstructor.Claim,
        nameof(WithConstructor) + " used" => WithConstructor.Whole,
        nameof(BelowConstructor) => BelowConstructor.Claim,
        nameof(OnlyKeeps) => OnlyKeeps.Claim,
        nameof(MakesALock) => MakesALock.Claim,
        nameof(AsksACalendar) => AsksACalendar.Claim,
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

/// <summary>Here another method of the project runs after the test.</summary>
internal sealed class WorksInDispose : IDisposable
{
    public static Action<string> Claim => static _ => new WorksInDispose().Old();

    private readonly int _began = 2;

    private void Old() => OldTests.Require(_began == 2 && Integers.Sign(-5) == -1);

    public void Dispose() => OldTests.Require(Integers.Midpoint(_began, 4) == 3);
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

[Collection("old tests")]
internal abstract class CollectedClass;

internal sealed class InInheritedCollection : CollectedClass
{
    public static Action<string> Claim => static _ => OldTests.Sign();
}

[CollectionDefinition("marked"), AroundIt]
internal sealed class MarkedCollection;

[Collection("marked")]
internal sealed class InMarkedCollection
{
    public static Action<string> Claim => static _ => OldTests.Sign();
}

internal sealed class LaterFixture : IAsyncLifetime
{
    public Task InitializeAsync() => Task.CompletedTask;

    public Task DisposeAsync() => Task.CompletedTask;
}

internal sealed class CountedFixture
{
    private static int s_made = Environment.ProcessId;

    public CountedFixture() => s_made++;

    public static bool IsThere => s_made > 0;
}

/// <summary>It runs the static constructor of the fixture, and that makes no object.</summary>
internal sealed class WithCountedFixture : IClassFixture<CountedFixture>
{
    public static Action<string> Claim => static _ =>
    {
        OldTests.Require(CountedFixture.IsThere);
        OldTests.Sign();
    };
}

internal sealed class WithLaterFixture : IClassFixture<LaterFixture>
{
    public static Action<string> Claim => static reason =>
    {
        _ = new LaterFixture();
        OldTests.Sign();
    };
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

internal sealed class BelowAround : AroundForAll
{
    public static Action<string> Claim => static _ => OldTests.Sign();
}

[AroundIt]
internal abstract class AroundForAll;

internal abstract class AroundAMethod
{
    [Fact, AroundIt]
    public abstract void Old();
}

internal sealed class OverridesAround : AroundAMethod
{
    public static Action<string> Claim => static _ => new OverridesAround().Old();

    public override void Old() => OldTests.Sign();
}

/// <summary>Whoever derives from a mark can have the framework do anything for it.</summary>
internal sealed class OwnFactAttribute : FactAttribute;

internal static class AsOwnFact
{
    public static Action<string> Claim => static _ => Old();

    [OwnFact]
    public static void Old() => OldTests.Sign();
}

[AttributeUsage(AttributeTargets.Parameter)]
internal sealed class OwnValuesAttribute : Attribute, ITraitAttribute;

internal static class WithOwnValues
{
    public static Action<string> Claim => static _ => Old(-5);

    private static void Old([OwnValues] int x) => OldTests.Require(Integers.Sign(x) == -1);
}

internal static class WithData
{
    public static Action<string> Claim => static _ => Old(-5);

    /// <summary>It asks for the data and takes none.</summary>
    public static Action<string> Half => static _ =>
    {
        OldTests.Require(Cases() is not null);
        Old(-5);
    };

    public static Action<string> Whole => static _ =>
    {
        foreach (object[] x in Cases()) Old((int)x[0]);
    };

    public static IEnumerable<object[]> Cases()
    {
        yield return [-5];
    }

    [Theory, MemberData(nameof(Cases))]
    public static void Old(int x) => OldTests.Require(Integers.Sign(x) == -1);
}

internal static class WithKeptData
{
    public static readonly object[][] Cases = [[Integers.Sign(-7) * 5]];

    public static Action<string> Claim => static _ => OtherTests.Old(-5);

    public static Action<string> Whole => static _ =>
    {
        foreach (object[] x in Cases) OtherTests.Old((int)x[0]);
    };

    private static class OtherTests
    {
        [Theory, MemberData(nameof(Cases), MemberType = typeof(WithKeptData))]
        public static void Old(int x) => OldTests.Require(Integers.Sign(x) == -1);
    }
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

/// <summary>.NET asks the calendar at once, and that can be one of the project.</summary>
internal sealed class AsksACalendar(Calendar calendar)
{
    public DateTime Begin { get; } = new(1, 1, 1, calendar);

    public static Action<string> Claim => static _ => OldTests.Sign();
}

/// <summary>Other programs can notice what its constructor makes.</summary>
internal sealed class MakesALock
{
    public object Lock { get; } = new Mutex(initiallyOwned: false, "Diesis.Samples.OldTests");

    public static Action<string> Claim => static _ => OldTests.Sign();
}
