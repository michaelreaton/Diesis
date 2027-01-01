// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using Diesis.Cli;
using Diesis.Load;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>Claims about the order of two texts by the numbers of their characters. Those with "Wrong" in the name are false.</summary>
internal static class ProposedInOrder
{
    private const StringComparison ByNumber = StringComparison.Ordinal;

    public static bool NoneComesFirstWhenTheyAreEqual(string? a, string? b) => string.CompareOrdinal(a, b) is 0 == (a == b);
    public static bool OnlyOneComesFirst(string? a, string? b) => string.Compare(a, b, ByNumber) >= 0 || string.Compare(b, a, ByNumber) > 0;
    public static bool SpansAreEqualWhenNoneComesFirst(string a, string b) => a is null || b is null || a.AsSpan().CompareTo(b, ByNumber) is 0 == (a == b);
    public static bool NeitherBeforeNorBehindItIsIt(string? name) => string.CompareOrdinal(name, "it") is not 0 || name == "it";
    public static bool TheComparerSaysTheSame(string? a, string? b) => Math.Sign(StringComparer.Ordinal.Compare(a, b)) == Math.Sign(string.CompareOrdinal(a, b));
    public static bool TheSpansSayTheSame(string a, string b)
    {
        if (a is null || b is null) return true;
        int ofTexts = string.Compare(a, b, ByNumber), ofSpans = a.AsSpan().CompareTo(b, ByNumber);
        return ofTexts < 0 == ofSpans < 0 && ofTexts > 0 == ofSpans > 0;
    }

    public static bool NullIsBeforeEveryText(string? name) => name is null || string.CompareOrdinal(null, name) < 0;
    public static bool CapitalsComeFirst() => string.CompareOrdinal("Zebra", "apple") < 0 && StringComparer.Ordinal.Compare("apple", "app") > 0 && "a".AsSpan().CompareTo("b", ByNumber) < 0;
    public static bool SmallAndCapitalLettersInOrder() => StringComparer.OrdinalIgnoreCase.Compare("Zebra", "apple") > 0 && string.Compare("APPLE", "b", StringComparison.OrdinalIgnoreCase) < 0;
    /// <summary>It is so today, and .NET promises the sign only. So there is neither a proof nor an example against it.</summary>
    public static bool NullGivesMinusOne(string? name) => name is null || string.CompareOrdinal(null, name) == -1;
    /// <summary>So are these numbers, and .NET does not promise that they are the same.</summary>
    public static bool TheComparerGivesTheSameNumber(string? a, string? b) => StringComparer.Ordinal.Compare(a, b) == string.CompareOrdinal(a, b);

    public static bool TheShorterOneComesFirstWrong(string a, string b) => a.Length >= b.Length || string.CompareOrdinal(a, b) < 0;
    public static bool CaseMakesNoDifferenceWrong(string a, string b) => string.CompareOrdinal(a, b) < 0 == string.Compare(a, b, StringComparison.OrdinalIgnoreCase) < 0;
    public static bool AnEmptyTextComesFirstWrong(string a) => string.CompareOrdinal("", a) < 0;
}

/// <summary><c>StringComparison.Ordinal</c> where it asks which text comes first, and a comparer in a variable, a field or a dictionary, beside .NET.</summary>
public class TextsInOrderTests(Xunit.Abstractions.ITestOutputHelper output)
{
    private const string Samples = "Diesis.Samples.TextsInOrder";
    private const StringComparison ByNumber = StringComparison.Ordinal;

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void Each_method_gives_what_dotnet_gives(bool optimized)
    {
        (int methods, int failed) = IgnoringCaseTests.CompareWithDotnet(Samples, optimized, output);
        // .NET 11 has methods that ask about one character at an edge. Six samples are about these, and half of the exceptions are theirs.
        (int expected, int least) = Environment.Version.Major >= 11 ? (28, 100) : (22, 50);
        Assert.Equal(expected, methods);
        Assert.True(failed > least, $"{failed} runs with an exception");
    }

    [Theory]
    [InlineData("OrderBySystem", "the method System.String.CompareTo(string)")]
    [InlineData("OrderOfParts", "a comparison of objects")]
    [InlineData("SpansAsToldThen", "the method System.MemoryExtensions.CompareTo(System.ReadOnlySpan<char>, System.ReadOnlySpan<char>, System.StringComparison) with another comparison than StringComparison.Ordinal or OrdinalIgnoreCase")]
    [InlineData("OneOfTwo", "a choice between objects")]
    [InlineData("AnotherInTheNextRound", "a loop that changes which array or object a variable has")]
    [InlineData("AnotherAfterAFailure", "a choice between objects")]
    [InlineData("Changed", "the instruction stind.ref")]
    [InlineData("OfAnybody", "a call that may be of another method")]
    [InlineData("OfAFieldThatCanChange", "a static field that can change")]
    [InlineData("OfAFieldThatIsReplaced", "a static field whose value takes more than a calculation")]
    [InlineData("OfAFieldOfTheThread", "a static field whose value takes more than a calculation")]
    [InlineData("OfALanguage", "a static field whose value takes more than a calculation")]
    [InlineData("OfAGenericType", "a static field of a generic type")]
    [InlineData("ReadEarly", "a static field that a method reads before it has its value")]
    [InlineData("InAnObject", "a reference that is not known")]
    [InlineData("InALambda", "a choice between objects")]
    [InlineData("InALambdaAsItIs", "a reference that is not known")]
    [InlineData("OfAProperty", "a call that may be of another method")]
    [InlineData("IsThatOfDotnet", "the method System.Collections.Generic.Dictionary<string, int>.get_Comparer()")]
    [InlineData("OfOtherKeys", "the method System.Collections.Generic.Dictionary<string, int>.new(System.Collections.Generic.IEqualityComparer<string>)")]
    [InlineData("OfASet", "a reference that is not known")]
    [InlineData("OfAKnownDictionary", "the method System.Collections.Generic.Dictionary<string, int>.new(System.Collections.Generic.IDictionary<string, int>, System.Collections.Generic.IEqualityComparer<string>)")]
    public void A_comparer_that_may_be_another_one_has_no_model(string method, string construct)
    {
        foreach (bool optimized in (bool[])[true, false])
            Assert.Equal(construct, Assert.Throws<NotModeledException>(() => CompiledCodeTests.ModelsOf(CompiledCodeSupport.Samples(optimized), $"{Samples}.Refused.{method}")).Construct);
    }

    /// <summary>The comparer for files is often another one on another system. What the question for the system is refused with depends on the version of .NET.</summary>
    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void A_field_with_a_comparer_that_the_computer_chooses_has_no_model(bool optimized)
        => Assert.StartsWith("a static ", Assert.Throws<NotModeledException>(() => CompiledCodeTests.ModelsOf(CompiledCodeSupport.Samples(optimized), $"{Samples}.Refused.OfTheComputer")).Construct, StringComparison.Ordinal);

    /// <summary>The order of the definition is that of .NET in each of the four ways to ask. The number for two spans is often another one than that for two texts.</summary>
    [Fact]
    public void The_order_of_the_library_is_that_of_dotnet()
    {
        var random = new Random(264);
        string[] letters = ["a", "A", "z", "k", "\0", "\u007f", "\u0080", "\u00e9", "\u7fff", "\u8000", "\ud801", "\udc28", "\ue000", "\uffff"];
        (int equal, int others) = (0, 0);
        for (int run = 0; run < 300_000; run++)
        {
            string Any(int count) => string.Concat(Enumerable.Range(0, count).Select(_ => letters[random.Next(letters.Length)]));
            string start = Any(random.Next(4) == 0 ? random.Next(70) : random.Next(5)), a = start + Any(random.Next(3)), b = start + Any(random.Next(3));
            int expected = Order(a, b), number = string.CompareOrdinal(a, b), ofSpans = a.AsSpan().CompareTo(b, ByNumber), compared = string.Compare(a, b, ByNumber), ofComparer = StringComparer.Ordinal.Compare(a, b);
            string shown = $"{IgnoringCaseTests.Shown(a)} and {IgnoringCaseTests.Shown(b)}";
            Assert.True(Math.Sign(number) == expected && Math.Sign(ofSpans) == expected, $"{shown}: {number} and {ofSpans}, not {expected}");
            Assert.True(Math.Sign(compared) == expected && Math.Sign(ofComparer) == expected, $"{shown}: {compared} and {ofComparer}, not {expected}");
            if (expected == 0) equal++;
            if (number != ofSpans) others++;
        }
        output.WriteLine($"{equal} equal, {others} with another number for the spans");
        Assert.True(equal > 1000 && others > 1000);
    }

    [Theory]
    [InlineData("InOrder", "compare")]
    [InlineData("InOrderToo", "compareOrdinal")]
    [InlineData("InOrderForTheComparer", "comparer")]
    [InlineData("InOrderOfTheField", "comparer")]
    [InlineData("SpansInOrder", "spans")]
    public void Each_way_to_ask_has_a_number_of_its_own(string method, string way)
    {
        string text = CompiledCodeTests.ModelsOf(CompiledCodeSupport.Samples(true), $"{Samples}.{method}").Write();
        Assert.Contains($"Dotnet.Ordinal.compare Dotnet.Way.{way} ", text, StringComparison.Ordinal);
        Assert.DoesNotContain("Dotnet.Way.", text.Replace($"Dotnet.Way.{way} ", "", StringComparison.Ordinal), StringComparison.Ordinal);
    }

    /// <summary>The kernel calculates which of two texts comes first. It knows neither the number for them nor the one for null, and not that two ways to ask give one number.</summary>
    [Fact]
    public void The_kernel_knows_the_sign_and_not_the_number()
    {
        var wrong = new List<string>();
        CompiledCodeSupport.WithExport(CompiledCodeSupport.LibraryExport, export =>
        {
            (ExportFile file, TypeChecker checker) = (export.File, export.Checker);
            var terms = new KernelTerms(file.Exprs, file.Names);
            var values = new ModelValues();
            LeanTerm Units(string text) => CompiledCodeSupport.Term(values.Elements(ModelType.Bits16, [.. text.Select(c => values.Literal(16, c))]));
            bool Is(LeanTerm asked, int number) => checker.IsDefEq(terms.Of(asked), terms.Of(CompiledCodeSupport.Term(values.Literal(32, (uint)number))));
            string[] texts = ["", "a", "b", "ab", "A", "\0", "\u00e9", "\uffff"];
            foreach (string a in texts)
                foreach (string b in texts)
                {
                    string shown = $"{IgnoringCaseTests.Shown(a)} {IgnoringCaseTests.Shown(b)}";
                    LeanTerm Asked(TextOrder way) => LeanTerm.Apply(RealFunction.Order(way, ignoresCase: false).Term, Units(a), Units(b));
                    (TextOrder, int)[] ways = [(TextOrder.Compare, string.Compare(a, b, ByNumber)), (TextOrder.CompareOrdinal, string.CompareOrdinal(a, b)),
                        (TextOrder.Comparer, StringComparer.Ordinal.Compare(a, b)), (TextOrder.Spans, a.AsSpan().CompareTo(b, ByNumber))];
                    foreach ((TextOrder way, int number) in ways)
                    {
                        if (Is(Asked(way), 0) != (a == b)) wrong.Add($"{way} {shown}: 0");
                        if (a != b && Is(Asked(way), number)) wrong.Add($"{way} {shown}: {number}");
                    }
                }
            string[] names = ["compare", "compareOrdinal", "comparer", "spans"];
            foreach (string unknown in (string[])["Dotnet.Ordinal.number", "Dotnet.Unicode.orderNumber"])
                foreach (string way in names)
                    foreach (string other in names)
                    {
                        LeanTerm Number(string by) => LeanTerm.Apply(LeanTerm.Const(unknown), LeanTerm.Const("Dotnet.Way." + by), CompiledCodeSupport.Term(values.Characters("a")), CompiledCodeSupport.Term(values.Characters("b")));
                        if (checker.IsDefEq(terms.Of(Number(way)), terms.Of(Number(other))) != (way == other)) wrong.Add($"{unknown} {way} {other}");
                    }
            foreach (bool isFirst in (bool[])[true, false])
                foreach (int number in (int[])[isFirst ? -1 : 1, 0])
                    if (Is(LeanTerm.Apply(RealFunction.OrderOfNull(TextOrder.CompareOrdinal, ignoresCase: false, isFirst).Term, Units("a")), number)) wrong.Add($"the number with null is {number}, {isFirst}");
        });
        Assert.Empty(wrong);
    }

    /// <summary>Two dictionaries of .NET, one with <c>StringComparer.Ordinal</c> and one without a comparer, have the same after the same. Only the property <c>Comparer</c> tells them apart.</summary>
    [Fact]
    public void A_dictionary_with_this_comparer_is_one_without()
    {
        var random = new Random(7);
        string[] keys = ["", "a", "A", "b", "\u00e9", "e\u0301", "\u00c9", "\ud801\udc28", "\ud801", "\0", "a\0", "I", "i", "\u0130", "\u0131"];
        for (int run = 0; run < 2000; run++)
        {
            Dictionary<string, int> without = [], with = new(StringComparer.Ordinal);
            for (int step = 0; step < 60; step++)
            {
                string key = keys[random.Next(keys.Length)] + (random.Next(3) == 0 ? random.Next(40).ToString(System.Globalization.CultureInfo.InvariantCulture) : "");
                switch (random.Next(4))
                {
                    case 0: without[key] = with[key] = step; break;
                    case 1: Assert.Equal(without.TryAdd(key, step), with.TryAdd(key, step)); break;
                    case 2: Assert.Equal(without.Remove(key), with.Remove(key)); break;
                    default: Assert.Equal((without.TryGetValue(key, out int a), a), (with.TryGetValue(key, out int b), b)); break;
                }
            }
            Assert.Equal(without.ToArray(), [.. with]);
        }
        Assert.NotSame(new Dictionary<string, int>().Comparer, new Dictionary<string, int>(StringComparer.Ordinal).Comparer);
    }

    [Theory]
    [InlineData(nameof(ProposedInOrder.TheShorterOneComesFirstWrong))]
    [InlineData(nameof(ProposedInOrder.CaseMakesNoDifferenceWrong))]
    [InlineData(nameof(ProposedInOrder.AnEmptyTextComesFirstWrong))]
    public void A_false_claim_gets_an_example(string name)
    {
        (int exit, string text) = ProposeTests.Propose($"{typeof(ProposedInOrder).FullName}.{name}");
        Assert.True(exit == CheckExport.ExitRejected, text);
        Assert.Contains("NO:", text, StringComparison.Ordinal);
    }

    [Theory]
    [InlineData(nameof(ProposedInOrder.NoneComesFirstWhenTheyAreEqual))]
    [InlineData(nameof(ProposedInOrder.OnlyOneComesFirst))]
    [InlineData(nameof(ProposedInOrder.SpansAreEqualWhenNoneComesFirst))]
    [InlineData(nameof(ProposedInOrder.NeitherBeforeNorBehindItIsIt))]
    [InlineData(nameof(ProposedInOrder.TheComparerSaysTheSame))]
    [InlineData(nameof(ProposedInOrder.TheSpansSayTheSame))]
    [InlineData(nameof(ProposedInOrder.TheComparerGivesTheSameNumber))]
    [InlineData(nameof(ProposedInOrder.NullIsBeforeEveryText))]
    [InlineData(nameof(ProposedInOrder.CapitalsComeFirst))]
    [InlineData(nameof(ProposedInOrder.SmallAndCapitalLettersInOrder))]
    [InlineData(nameof(ProposedInOrder.NullGivesMinusOne))]
    public void There_is_no_example_against_what_is_true(string name)
    {
        (int exit, string text) = ProposeTests.Propose($"{typeof(ProposedInOrder).FullName}.{name}");
        Assert.True(exit != CheckExport.ExitRejected && !text.Contains("NO:", StringComparison.Ordinal), text);
    }

    /// <summary><c>Dotnet.Ordinal.order</c> in C#.</summary>
    private static int Order(string a, string b)
    {
        for (int i = 0; i < a.Length && i < b.Length; i++) if (a[i] != b[i]) return a[i] < b[i] ? -1 : 1;
        return a.Length.CompareTo(b.Length);
    }
}
