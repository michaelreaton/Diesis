// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Collections.Immutable;
using System.Globalization;
using System.Linq;
using System.Reflection;
using System.Runtime.CompilerServices;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>Methods in which something is known of a text on one way and not on another one. They are read in their compiled form.</summary>
internal static class ProposedWays
{
    /// <summary>Behind the two tests there may be an object in the array whose text fails.</summary>
    public static int OfAnArray(bool a, bool b, object value)
    {
        object[] all = new object[1];
        all[0] = value;
        if (a)
        {
            all[0] = 42;
            if (b) throw new InvalidOperationException();
        }
        throw new ArgumentException(string.Format("{0}", all));
    }

    /// <summary>Behind the two tests the text may be for a culture that does not have the day.</summary>
    public static int OfACulture(bool a, bool b, DateTime day)
    {
        var text = new DefaultInterpolatedStringHandler(0, 1, CultureInfo.CurrentCulture);
        if (a)
        {
            text = new DefaultInterpolatedStringHandler(0, 1, CultureInfo.InvariantCulture);
            if (b) throw new InvalidOperationException();
        }
        text.AppendFormatted(day);
        throw new ArgumentException(text.ToStringAndClear());
    }

    /// <summary>One question, with a way for each answer.</summary>
    public static int OfAnArrayAfterOneQuestion(bool a, object value)
    {
        object[] all = new object[1];
        all[0] = value;
        if (a) all[0] = 42;
        throw new ArgumentException(string.Format("{0}", all));
    }

    public static int OfAnArrayAfterTheOtherAnswer(bool a, object value)
    {
        object[] all = new object[1];
        all[0] = 42;
        if (a) all[0] = value;
        throw new ArgumentException(string.Format("{0}", all));
    }

    /// <summary>Each of the two ways has an end of its own, so that no question is left that has only these two below it.</summary>
    public static int OfAnArrayBehindTwoEnds(bool a, bool b, object value)
    {
        object[] all = new object[1];
        all[0] = value;
        if (a)
        {
            all[0] = 42;
            if (b) throw new InvalidOperationException();
        }
        else if (b)
        {
            throw new NotSupportedException();
        }
        throw new ArgumentException(string.Format("{0}", all));
    }

    public static int OfACultureAfterOneQuestion(bool a, DateTime day)
    {
        var text = new DefaultInterpolatedStringHandler(0, 1, CultureInfo.CurrentCulture);
        if (a) text = new DefaultInterpolatedStringHandler(0, 1, CultureInfo.InvariantCulture);
        text.AppendFormatted(day);
        throw new ArgumentException(text.ToStringAndClear());
    }

    public static int OfACultureBehindTwoEnds(bool a, bool b, DateTime day)
    {
        var text = new DefaultInterpolatedStringHandler(0, 1, CultureInfo.CurrentCulture);
        if (a)
        {
            text = new DefaultInterpolatedStringHandler(0, 1, CultureInfo.InvariantCulture);
            if (b) throw new InvalidOperationException();
        }
        else if (b)
        {
            throw new NotSupportedException();
        }
        text.AppendFormatted(day);
        throw new ArgumentException(text.ToStringAndClear());
    }

    /// <summary>The text begins for one culture, and after the exception again for another one.</summary>
    public static int OfAnotherCultureThen(DateTime day)
    {
        var text = new DefaultInterpolatedStringHandler(0, 1, CultureInfo.InvariantCulture);
        try
        {
            text = new DefaultInterpolatedStringHandler(0, 1, CultureInfo.InvariantCulture);
            throw new InvalidOperationException();
        }
        catch (InvalidOperationException)
        {
        }
        try
        {
            text = new DefaultInterpolatedStringHandler(0, 1, CultureInfo.CurrentCulture);
        }
        catch (NotSupportedException)
        {
        }
        text.AppendFormatted(day);
        throw new ArgumentException(text.ToStringAndClear());
    }

    /// <summary>Here the second text begins where the method can still return.</summary>
    public static int OfAnotherCultureBefore(DateTime day, int x)
    {
        var text = new DefaultInterpolatedStringHandler(0, 1, CultureInfo.InvariantCulture);
        try
        {
            text = new DefaultInterpolatedStringHandler(0, 1, CultureInfo.InvariantCulture);
            throw new InvalidOperationException();
        }
        catch (InvalidOperationException)
        {
        }
        text = new DefaultInterpolatedStringHandler(0, 1, CultureInfo.CurrentCulture);
        if (x > 5)
        {
            text.AppendFormatted(day);
            throw new ArgumentException(text.ToStringAndClear());
        }
        _ = text.ToStringAndClear();
        return x;
    }

    /// <summary>Both variables have one array of the pool, and each gives it back.</summary>
    public static int OfTwoCopies(bool a, int x)
    {
        DefaultInterpolatedStringHandler one, two;
        one = two = a ? new DefaultInterpolatedStringHandler(256, 0) : new DefaultInterpolatedStringHandler(20, 0);
        _ = one.ToStringAndClear();
        _ = two.ToStringAndClear();
        return x;
    }

    public static int OfTwoCopiesForAnException(bool a, int x)
    {
        DefaultInterpolatedStringHandler one, two;
        one = two = a ? new DefaultInterpolatedStringHandler(256, 0) : new DefaultInterpolatedStringHandler(20, 0);
        one.AppendFormatted(x);
        two.AppendFormatted(x);
        throw new ArgumentException(one.ToStringAndClear() + two.ToStringAndClear());
    }

    public static int OfACopy(int x)
    {
        var one = new DefaultInterpolatedStringHandler(256, 0);
        DefaultInterpolatedStringHandler two = one;
        _ = one.ToStringAndClear();
        _ = two.ToStringAndClear();
        return x;
    }

    public static int OfOneText(int x)
    {
        DefaultInterpolatedStringHandler text = x < 0 ? new DefaultInterpolatedStringHandler(256, 0) : new DefaultInterpolatedStringHandler(20, 0);
        _ = text.ToStringAndClear();
        return x / 2;
    }

    public static int OfOneTextForAnException(int x)
    {
        try
        {
            DefaultInterpolatedStringHandler text = x < 0 ? new DefaultInterpolatedStringHandler(256, 1) : new DefaultInterpolatedStringHandler(20, 1);
            text.AppendFormatted(x);
            throw new ArgumentException(text.ToStringAndClear());
        }
        catch (InvalidOperationException)
        {
            return x;
        }
    }

    public static int OfADayInATryBlock(int x)
    {
        var day = new DateTime(2026, 1, 2);
        try
        {
            throw new ArgumentException(string.Create(CultureInfo.InvariantCulture, $"{day} {x}"));
        }
        catch (InvalidOperationException)
        {
            return x;
        }
    }
}

/// <summary>Where two ways come together, only what both know is known. And of two ways that end in the same block, one can stand for the other only when they know the same.</summary>
public class WaysThatMeetTests
{
    private static readonly string Here = typeof(ProposedWays).Assembly.Location;

    [Theory]
    [InlineData(nameof(ProposedWays.OfAnArray), "a reference that is not known")]
    [InlineData(nameof(ProposedWays.OfACulture), "the text of a value of the type System.DateTime")]
    [InlineData(nameof(ProposedWays.OfAnArrayAfterOneQuestion), "the method System.String.Format(string, object[]) with an argument array that is not known")]
    [InlineData(nameof(ProposedWays.OfAnArrayAfterTheOtherAnswer), "the method System.String.Format(string, object[]) with an argument array that is not known")]
    [InlineData(nameof(ProposedWays.OfAnArrayBehindTwoEnds), "a reference that is not known")]
    [InlineData(nameof(ProposedWays.OfACultureAfterOneQuestion), "the text of a value of the type System.DateTime")]
    [InlineData(nameof(ProposedWays.OfACultureBehindTwoEnds), "the text of a value of the type System.DateTime")]
    [InlineData(nameof(ProposedWays.OfAnotherCultureThen), "the text of a value of the type System.DateTime")]
    [InlineData(nameof(ProposedWays.OfAnotherCultureBefore), "the text of a value of the type System.DateTime")]
    [InlineData(nameof(ProposedWays.OfTwoCopies), "a copy of an interpolated text")]
    [InlineData(nameof(ProposedWays.OfTwoCopiesForAnException), "a copy of an interpolated text")]
    [InlineData(nameof(ProposedWays.OfACopy), "a copy of an interpolated text")]
    public void What_only_one_way_knows_is_not_known(string method, string construct)
        => Assert.Equal(construct, Assert.Throws<NotModeledException>(() => CompiledCodeTests.ModelsOf(Here, $"{typeof(ProposedWays).FullName}.{method}")).Construct);

    [Theory]
    [InlineData(nameof(ProposedWays.OfOneText))]
    [InlineData(nameof(ProposedWays.OfOneTextForAnException))]
    [InlineData(nameof(ProposedWays.OfADayInATryBlock))]
    public void What_every_way_knows_is_known(string method)
    {
        CodeModels models = CompiledCodeTests.ModelsOf(Here, $"{typeof(ProposedWays).FullName}.{method}");
        var runner = new ModelRunner(models);
        MethodModel model = models.Methods.Single(m => m.Model.Method.Name == method).Model;
        foreach (int number in (int[])[int.MinValue, -3, -2, -1, 0, 1, 2, int.MaxValue])
        {
            (ModelValue[] given, ModelValue? result, string? exception) = CompiledCodeSupport.RunCompiled(model, typeof(ProposedWays).GetMethod(method)!, [number], static place => Assert.Fail(place));
            Assert.True(runner.Agrees(model, given, result, exception, out string ends), $"{number}: the model {ends}, the method {exception ?? "returns"}");
        }
    }

    private static readonly ModelValues Values = new();
    private static readonly ModelValue One = Values.Literal(32, 1), Two = Values.Literal(32, 2), Carrier = Values.Variable(ModelType.Opaque, null);

    /// <summary>What a state can know beside another one: for each field, a state that knows more or something else, and whether nothing of that is left where the two meet.</summary>
    private static readonly Dictionary<string, (Func<CodeState> Other, Func<CodeState, bool> IsForgotten)> Different = new()
    {
        ["Arguments"] = (static () => State(argument: Two), static _ => true),
        ["Locals"] = (static () => State(local: Two), static _ => true),
        ["Places"] = (static () => State(place: Two), static _ => true),
        ["Stack"] = (static () => State(onStack: Two), static _ => true),
        ["FormatArrays"] = (static () => With(static s => s.FormatArrays = new() { [Carrier] = [One] }), static s => s.FormatArrays is null or { Count: 0 }),
        ["MessageHandlers"] = (static () => With(static s => s.MessageHandlers = new() { [1] = true }), static s => s.MessageHandlers is null or { Count: 0 }),
        ["BegunTexts"] = (static () => With(static s => s.BegunTexts = [0]), static s => s.BegunTexts.IsEmpty),
        ["Written"] = (static () => With(static s => s.Written = s.Written.SetItem(0, 5)), static s => s.Written.IsEmpty),
        // Here to know less is that something was done.
        ["LocalHasEffect"] = (static () => With(static s => s.LocalHasEffect[0] = true), static s => s.LocalHasEffect[0]),
        ["stackHasEffect"] = (static () => State(stackHasEffect: true), static s => s.StackHasEffect[0]),
        ["KeptBelow"] = (static () => With(static s => s.KeptBelow = 1), static _ => true),
    };

    /// <summary>What is asked within one block only. At its end, <see cref="CodeState.StackHasEffect"/> is left of it.</summary>
    private static readonly string[] OfOneBlock = ["Effects", "_begins", "_untouched"];

    private static CodeState State(ModelValue? argument = null, ModelValue? local = null, ModelValue? place = null, ModelValue? onStack = null, bool stackHasEffect = false)
        => new([argument ?? One], [local ?? One], [place ?? One], [onStack ?? One], stackHasEffect: [stackHasEffect]);

    private static CodeState With(Action<CodeState> change)
    {
        CodeState state = State();
        change(state);
        return state;
    }

    private static IEnumerable<string> Fields => typeof(CodeState).GetFields(BindingFlags.Instance | BindingFlags.Public | BindingFlags.NonPublic).Select(static f => f.Name is ['<', ..] name ? name[1..name.IndexOf('>', StringComparison.Ordinal)] : f.Name);

    /// <summary>A field that a state gets one day has to say here what becomes of it. Three were forgotten once where two ways are taken for one.</summary>
    [Fact]
    public void Every_field_of_a_state_is_looked_at_where_ways_come_together()
        => Assert.Equal(Different.Keys.Concat(OfOneBlock).Order(StringComparer.Ordinal), Fields.Order(StringComparer.Ordinal));

    public static TheoryData<string> Names => [.. Different.Keys];

    [Theory]
    [MemberData(nameof(Names))]
    public void Two_states_that_differ_in_one_field_are_not_the_same(string field)
    {
        CodeState one = State(), other = Different[field].Other();
        Assert.True(one.IsSameAs(State()));
        Assert.True(other.IsSameAs(Different[field].Other()));
        Assert.False(one.IsSameAs(other));
        Assert.False(other.IsSameAs(one));
        Assert.True(other.Copy().IsSameAs(other));
    }

    [Theory]
    [MemberData(nameof(Names))]
    public void Where_two_states_meet_nothing_is_left_that_only_one_knows(string field)
    {
        CodeState one = State(), other = Different[field].Other();
        foreach (CodeState[] ways in (CodeState[][])[[one, other], [other, one], [other, other, one]])
            Assert.True(Different[field].IsForgotten(CodeState.WhereTheyMeet(ways, [One], [One], [One], [One])));
        Assert.True(CodeState.WhereTheyMeet([other, other], other.Arguments, other.Locals, other.Places, other.Stack).IsSameAs(other));
    }

    [Theory]
    [InlineData(new[] { 0 }, new[] { 1 })]
    [InlineData(new[] { 0, 1 }, new[] { 1 })]
    public void Two_states_with_other_texts_or_arrays_are_not_the_same(int[] first, int[] second)
    {
        Assert.False(With(s => s.BegunTexts = [.. first]).IsSameAs(With(s => s.BegunTexts = [.. second])));
        Assert.False(With(s => s.MessageHandlers = first.ToDictionary(static i => i, static _ => true)).IsSameAs(With(s => s.MessageHandlers = second.ToDictionary(static i => i, static _ => true))));
        Assert.False(With(s => s.MessageHandlers = new() { [0] = true }).IsSameAs(With(s => s.MessageHandlers = new() { [0] = false })));
        Assert.False(With(s => s.FormatArrays = new() { [Carrier] = [.. first.Select(static i => i == 0 ? One : Two)] }).IsSameAs(With(s => s.FormatArrays = new() { [Carrier] = [.. second.Select(static i => i == 0 ? One : Two)] })));
        Assert.Null(CodeState.WhereTheyMeet([With(s => s.FormatArrays = new() { [Carrier] = [One] }), With(s => s.FormatArrays = new() { [Carrier] = [Two] })], [One], [One], [One], [One]).FormatArrays);
        Assert.Null(CodeState.WhereTheyMeet([With(s => s.MessageHandlers = new() { [0] = true }), With(s => s.MessageHandlers = new() { [0] = false })], [One], [One], [One], [One]).MessageHandlers);
    }

    /// <summary>An interpolated text that one way made longer is as long as on that way, whichever comes first.</summary>
    [Fact]
    public void Where_two_ways_meet_a_text_can_be_as_long_as_the_longer_one()
    {
        CodeState few = With(static s => s.Written = s.Written.SetItem(0, 5)), many = With(static s => s.Written = s.Written.SetItem(0, 700).SetItem(1, 3));
        Assert.False(few.IsSameAs(many));
        Assert.False(few.IsSameAs(With(static s => s.Written = s.Written.SetItem(0, 6))));
        Assert.False(few.IsSameAs(With(static s => s.Written = s.Written.SetItem(1, 5))));
        foreach (CodeState[] ways in (CodeState[][])[[few, many], [many, few], [few, many, few]])
            Assert.Equal([new KeyValuePair<int, int>(0, 700)], CodeState.WhereTheyMeet(ways, [One], [One], [One], [One]).Written);
    }

    /// <summary>Within a block, how much was done and where the code of a value begins is not a difference between two ways.</summary>
    [Fact]
    public void What_was_counted_within_a_block_makes_no_difference_behind_it()
    {
        CodeState other = With(static s => s.Effects = 3);
        other.Begin(null, 1);
        Assert.True(State().IsSameAs(other));
        Assert.True(other.IsSameAs(State()));
    }
}
