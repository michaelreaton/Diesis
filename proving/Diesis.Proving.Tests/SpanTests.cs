// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Buffers.Binary;
using System.Linq;
using Diesis.Cli;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>Conditions about views of an array. They are read in their compiled form.</summary>
internal static class ProposedSpans
{
    public static bool AWriteIsSeenThroughASpan(int value)
    {
        int[] values = [1, 2, 3];
        ReadOnlySpan<int> all = values;
        values[1] = value;
        return all[1] == value;
    }

    /// <summary>Wrong: a span is no copy.</summary>
    public static bool ASpanKeepsWhatWasThere(int value)
    {
        int[] values = [1, 2, 3];
        ReadOnlySpan<int> all = values;
        values[1] = value;
        return all[1] == 2;
    }

    public static int[] RunningTotal(ReadOnlySpan<int> values)
    {
        var totals = new int[values.Length];
        int total = 0;
        for (int i = 0; i < values.Length; i++) totals[i] = total += values[i];
        return totals;
    }

    /// <summary>Looks ahead: each number is the sum of all.</summary>
    public static int[] TotalOfAll(ReadOnlySpan<int> values)
    {
        int total = 0;
        foreach (int value in values) total += value;
        var totals = new int[values.Length];
        for (int i = 0; i < values.Length; i++) totals[i] = total;
        return totals;
    }

    public static bool APartBeginsWhereItSays(int[] values)
    {
        ReadOnlySpan<int> all = values;
        return all.Length < 2 || all.Slice(1)[0] == values[1];
    }

    public static bool AWriteIntoAPartIsInTheArray(int[] given, int at, int value)
    {
        int[] values = given.AsSpan().ToArray();
        if (at < 0 || at >= values.Length) return true;
        Span<int> rest = values.AsSpan(at);
        rest[0] = value;
        return values[at] == value;
    }

    /// <summary>Wrong: the part begins with the element at this place, and not with the one behind it.</summary>
    public static bool AWriteIntoAPartIsBehindIt(int[] given, int at, int value)
    {
        int[] values = given.AsSpan().ToArray();
        if (at < 0 || at >= values.Length - 1) return true;
        Span<int> rest = values.AsSpan(at);
        rest[0] = value;
        return values[at + 1] == value;
    }

    public static bool ANumberInTheMiddleIsReadBack(byte[] given, int at, uint number)
    {
        byte[] into = given.AsSpan().ToArray();
        if (at < 0 || at > into.Length - 4) return true;
        BinaryPrimitives.WriteUInt32BigEndian(into.AsSpan(at), number);
        return BinaryPrimitives.ReadUInt32BigEndian(into.AsSpan(at)) == number;
    }

    /// <summary>Wrong: it was written with its first byte in front.</summary>
    public static bool ANumberInTheMiddleIsReadBackwards(byte[] given, int at, uint number)
    {
        byte[] into = given.AsSpan().ToArray();
        if (at < 0 || at > into.Length - 4) return true;
        BinaryPrimitives.WriteUInt32BigEndian(into.AsSpan(at), number);
        return BinaryPrimitives.ReadUInt32LittleEndian(into.AsSpan(at)) == number;
    }
}

/// <summary>Spans over arrays: <see cref="CompiledCodeTests"/> compares the samples with .NET, and here is what has no model.</summary>
public class SpanTests
{
    /// <summary>Which array of the span another one could be, nobody can say.</summary>
    [Fact]
    public void An_array_may_be_one_of_those_in_a_span()
    {
        foreach (bool optimized in (bool[])[true, false])
        {
            string path = CompiledCodeSupport.Samples(optimized);
            using CodeLibrary library = CodeLibrary.Beside(path);
            CodeAssembly assembly = library.Open(path);
            Assert.EndsWith("SpansOfArrays.Unread", new CodeModels().Add(Assert.Single(CodeModels.Find(assembly, "Diesis.Samples.SpansOfArrays.Unread"))), StringComparison.Ordinal);
            CilMethod writes = Assert.Single(CodeModels.Find(assembly, "Diesis.Samples.SpansOfArrays.WriteToARow"));
            Assert.Equal("two references that may be to one place", Assert.Throws<NotModeledException>(() => new CodeModels().AddWithCondition(writes)).Construct);
        }
    }

    [Theory]
    [InlineData("Rest", "a part of an array that is given back")]
    [InlineData("WriteBehindAResult", "a part of an array that is given back")]
    [InlineData("KeptInAList", "an array or object that others have in a list or dictionary")]
    [InlineData("TwoPartsOfOne", "two references that may be to one place")]
    [InlineData("OfTwoArrays", "a loop that changes which array or object a variable has")]
    [InlineData("TwoSpans", "two references that may be to one place")]
    [InlineData("ByReference", "a reference to a span")]
    [InlineData("OfObjects", "the type object")]
    [InlineData("OnTheStackOfAnySize", "the instruction conv.u")]
    [InlineData("NumbersOnTheStack", "the instruction unaligned")]
    [InlineData("PricesOnTheStack", "an array with bytes of the file")]
    public void What_a_model_cannot_say_about_spans_is_refused_by_name(string method, string construct)
    {
        foreach (bool optimized in (bool[])[true, false])
        {
            string path = CompiledCodeSupport.Samples(optimized);
            using CodeLibrary library = CodeLibrary.Beside(path);
            CilMethod found = Assert.Single(CodeModels.Find(library.Open(path), "Diesis.Samples.RefusedSpans." + method));
            Assert.Equal(construct, Assert.Throws<NotModeledException>(() => new CodeModels().Add(found)).Construct);
        }
    }

    /// <summary>Every start and length around the ends of arrays of each small size, with the exceptions of .NET.</summary>
    [Theory]
    [InlineData("SumOfPart")]
    [InlineData("SumOfMiddle")]
    [InlineData("SumOfNew")]
    public void A_part_of_an_array_begins_and_ends_where_dotnet_says(string method)
    {
        string path = CompiledCodeSupport.Samples(true);
        CodeModels models = CompiledCodeTests.ModelsOf(path, "Diesis.Samples.Spans." + method);
        var runner = new ModelRunner(models);
        var context = LoadedCopies.New("samples");
        MethodModel model = models.Methods.Single(m => m.Model.Method.Name == method).Model;
        System.Reflection.MethodBase compiled = CompiledCodeSupport.Loaded(context.LoadFromAssemblyPath(path), model.Method);
        int exceptions = 0, results = 0;
        for (int size = 0; size < 6; size++)
            foreach (int start in (int[])[int.MinValue, -1, 0, 1, 2, 3, 4, 5, 6, int.MaxValue])
                foreach (int length in (int[])[int.MinValue, -1, 0, 1, 2, 3, 4, 5, 6, int.MaxValue])
                {
                    object[] input = [Enumerable.Range(0, size).Select(static i => 1 << i).ToArray(), start, length];
                    (ModelValue[] given, ModelValue? result, string? exception) = CompiledCodeSupport.RunCompiled(model, compiled, input, static place => Assert.Fail(place));
                    Assert.True(runner.Agrees(model, given, result, exception, out string ends), $"{size} {start} {length}: the model {ends}, the method {exception ?? "returns"}");
                    if (exception is null) results++;
                    else exceptions++;
                }
        Assert.True(results > 50 && exceptions > 300, $"{results} results, {exceptions} exceptions");
    }

    [Fact]
    public void A_claim_that_takes_a_span_for_a_copy_gets_an_example()
    {
        (int exit, string text) = ProposeTests.Propose($"{typeof(ProposedSpans).FullName}.{nameof(ProposedSpans.ASpanKeepsWhatWasThere)}");
        Assert.Equal(CheckExport.ExitRejected, exit);
        Assert.Contains("NO: ProposedSpans.ASpanKeepsWhatWasThere(", text, StringComparison.Ordinal);
        Assert.Equal(CheckExport.ExitAccepted, ProposeTests.Propose($"{typeof(ProposedSpans).FullName}.{nameof(ProposedSpans.AWriteIsSeenThroughASpan)}").Exit);
        Assert.Equal(CheckExport.ExitAccepted, ProposeTests.Propose($"{typeof(ProposedSpans).FullName}.{nameof(ProposedSpans.RunningTotal)}", "--claim", "first-part").Exit);
        Assert.Equal(CheckExport.ExitRejected, ProposeTests.Propose($"{typeof(ProposedSpans).FullName}.{nameof(ProposedSpans.TotalOfAll)}", "--claim", "first-part").Exit);
        Assert.Equal(CheckExport.ExitAccepted, ProposeTests.Propose($"{typeof(ProposedSpans).FullName}.{nameof(ProposedSpans.APartBeginsWhereItSays)}").Exit);
    }
}
