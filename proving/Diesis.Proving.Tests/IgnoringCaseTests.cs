// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Diesis.Cli;
using Diesis.Load;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>Claims about texts that are compared without regard to case. Those with "Wrong" in the name are false.</summary>
internal static class ProposedInAnyCase
{
    private const StringComparison AnyCase = StringComparison.OrdinalIgnoreCase;

    public static bool IsPdf(string name) => name.EndsWith(".pdf", AnyCase);
    public static bool AFileInCapitalsIsAPdf() => IsPdf("a.PDF");
    public static bool APdfEndsInTheseFour(string? name) => name is null || !IsPdf(name) || (name.Length >= 4 && name[^4] == '.' && name[^3] is 'p' or 'P' && name[^2] is 'd' or 'D' && name[^1] is 'f' or 'F');
    public static bool ASchemeIsOneOfTwo(string? url) => url is null || !url.StartsWith("ab", AnyCase) || (url.Length > 1 && (url[0] | 0x20) == 'a' && (url[1] | 0x20) == 'b');
    public static bool EqualIsEqualInAnyCase(string? a, string? b) => a != b || string.Equals(a, b, AnyCase);
    public static bool EqualInAnyCaseBothWays(string? a, string? b) => string.Equals(a, b, AnyCase) == string.Equals(b, a, AnyCase);
    public static bool EqualInAnyCaseHaveOneLength(string? a, string? b) => a is null || b is null || !a.Equals(b, AnyCase) || a.Length == b.Length;
    public static bool ComparedAsEqualIsEqualInAnyCase(string? a, string? b) => string.Compare(a, b, AnyCase) is 0 == string.Equals(a, b, AnyCase);
    public static bool TheWaysSayTheSame(string? a, string? b) => string.Compare(a, b, AnyCase) < 0 == StringComparer.OrdinalIgnoreCase.Compare(a, b) < 0;
    public static bool TheSpansSayTheSame(string a, string b) => a is null || b is null || string.Compare(a, b, AnyCase) > 0 == a.AsSpan().CompareTo(b, AnyCase) > 0;
    public static bool NullIsBeforeEveryText(string? name) => name is null || string.Compare(null, name, AnyCase) < 0;
    public static bool EveryTextIsAfterNull(string? name) => name is null || StringComparer.OrdinalIgnoreCase.Compare(name, null) > 0;
    /// <summary>It is so today, and .NET promises the sign only. So there is neither a proof nor an example against it.</summary>
    public static bool NullGivesMinusOne(string? name) => name is null || string.Compare(null, name, AnyCase) == -1;
    public static bool YesHasThreeLetters(string? answer) => !string.Equals(answer, "yes", AnyCase) || answer!.Length == 3;
    public static int Rate(string? currency) => string.Equals(currency, "eur", AnyCase) ? 1 : StringComparer.OrdinalIgnoreCase.Equals("JPY", currency) ? 100 : 0;
    public static int RateBySwitch(string? currency) => currency switch { null => 0, _ when currency.Equals("JPY", AnyCase) => 100, _ when currency.Equals("EUR", AnyCase) => 1, _ => 0 };

    public static bool EqualInAnyCaseIsEqualWrong(string? a, string? b) => !string.Equals(a, b, AnyCase) || a == b;
    public static bool APdfIsInSmallLettersWrong(string? name) => name is null || !IsPdf(name) || name.EndsWith(".pdf", StringComparison.Ordinal);
    public static bool AnAnswerIsNotYesWrong(string? answer) => answer == "yes" || !string.Equals(answer, "yes", AnyCase);
    public static bool ItContainsTheSameWrong(string? line) => line is null || !line.Contains("error", AnyCase) || line.Contains("error");
}

/// <summary><c>StringComparison.OrdinalIgnoreCase</c>, beside .NET.</summary>
public class IgnoringCaseTests(Xunit.Abstractions.ITestOutputHelper output)
{
    private const string Samples = "Diesis.Samples.TextsInAnyCase";
    private const StringComparison AnyCase = StringComparison.OrdinalIgnoreCase;
    /// <summary>So many that each text is asked beside each other one.</summary>
    private const int RunsOfEach = 6000;

    /// <summary>
    /// Some are the same but for their case: in ASCII, in other alphabets, and with characters of two halves. The long s, the i without a dot and the sign for Kelvin have a capital or small letter in ASCII for a language, and not here.
    /// </summary>
    private static readonly string?[] Texts =
    [
        null, "", "a", "A", "b", "ab", "AB", "aB", "aab", "AAB", "abab", "ABAB", "yes", "YES", "Yes", "ye\u017f", "a.pdf", "A.PDF", ".Pdf", "pdf", "b.pdf ", "https://a", "HTTPS://A", "HTTP", "http", "https", "Error: none", "no ERROR",
        "[", "{", "@", "`", "0", "-", "a=b", "A=", "key=value", "KEY", "a.TXT", "i", "I", "\u0130", "\u0131", "k", "K", "\u212a", "s", "\u017f", "\u00e9", "\u00c9", "a\u00e9b", "A\u00c9B", "\u00df", "\u1e9e", "\u00b5", "\u039c", "\u03bc", "\u03c3",
        "\u03a3", "\u03c2", "\u01c4", "\u01c5", "\u01c6", "\ud801\udc28", "\ud801\udc00", "\ud801", "\udc28", "\udc00", "\udc00\ud801", "a\ud801\udc28b", "A\ud801\udc00B", "\ud83d\ude00", "\uffff", "\ue000", "\0", "a\0", "abcdefghijklmnopq",
        "ABCDEFGHIJKLMNOPQ", "abcdefghijklmnop\u00e9", "ABCDEFGHIJKLMNOP\u00c9", "the quick brown fox jumps over the lazy dog, twice and once more, so that it is long", "THE QUICK BROWN FOX JUMPS OVER THE LAZY DOG, TWICE AND ONCE MORE, SO THAT IT IS LONG",
    ];
    private static readonly char[] Chars = ['a', 'A', 'b', 'i', 'I', 'k', 's', '[', '{', '@', '`', '0', '\0', '\u00e9', '\u00c9', '\u0130', '\u0131', '\u017f', '\u212a', '\u00b5', '\u039c', '\ud801', '\udc28', '\udc00', '\uffff'];
    private static readonly int[][] Counters = [[0], [1], [2]];
    private static readonly int[][][] Rows = [[], [[0]], [[1], []], [[1, 2], [3, 4, 5], [6]]];
    private static readonly int[] Numbers = [0, 1, 2, 3, 4, 5, 16, 17, 18, 80, -1, -2, int.MinValue];

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void Each_method_gives_what_dotnet_gives(bool optimized)
    {
        (int methods, int failed) = CompareWithDotnet(Samples, optimized, output);
        Assert.Equal(38, methods);
        Assert.True(failed > 1000, $"{failed} runs with an exception");
    }

    /// <summary>Runs each method of a class that has a model, and its model, for many texts.</summary>
    /// <returns>How many methods it has, and how many runs ended with an exception.</returns>
    internal static (int Methods, int Failed) CompareWithDotnet(string type, bool optimized, Xunit.Abstractions.ITestOutputHelper output)
    {
        string path = CompiledCodeSupport.Samples(optimized);
        CodeModels models = CompiledCodeTests.ModelsOf(path, type);
        var context = LoadedCopies.New("any case");
        Assembly loaded = context.LoadFromAssemblyPath(path);
        var runner = new ModelRunner(models);
        var random = new Random(264);
        (int methods, int runs, int failed) = (0, 0, 0);
        foreach ((MethodModel model, _) in models.Methods.Where(m => m.Model.Method.Assembly.Path == path))
        {
            MethodBase compiled = CompiledCodeSupport.Loaded(loaded, model.Method);
            object?[][] values = [.. CompiledCodeSupport.LeavesOf(model, compiled).Select(t => t == typeof(string) ? Texts : t == typeof(char) ? [.. Chars.Cast<object?>()] : t == typeof(int) ? [.. Numbers.Cast<object?>()]
                : t == typeof(bool) ? [true, false] : t == typeof(int[]) ? Counters : t == typeof(int[][]) ? Rows : Lists(random))];
            methods++;
            long all = values.Aggregate(1L, static (product, v) => product * v.Length);
            for (long i = 0; i < Math.Min(all, RunsOfEach); i++)
            {
                long which = all <= RunsOfEach ? i : random.NextInt64(all);
                object?[] given = [.. values.Select(v => { object? one = v[which % v.Length]; which /= v.Length; return one is int[] numbers ? numbers.Clone() : one; })];
                (ModelValue[] input, ModelValue? result, string? exception) = CompiledCodeSupport.RunCompiled(model, compiled, given, static _ => { });
                Assert.True(runner.Agrees(model, input, result, exception, out string ends), $"{model.Method.Name}({string.Join(", ", given.Select(Shown))}): the model gives {ends}, .NET {exception ?? result?.ToString()}");
                runs++;
                if (exception is not null) failed++;
            }
        }
        output.WriteLine($"{methods} methods, {runs} runs, {failed} of them with an exception");
        return (methods, failed);
    }

    [Theory]
    [InlineData("ByLanguage", "the method System.String.Equals(string, string, System.StringComparison) with another comparison than StringComparison.Ordinal or OrdinalIgnoreCase")]
    [InlineData("ByNoLanguage", "the method System.String.StartsWith(string, System.StringComparison) with another comparison than StringComparison.Ordinal or OrdinalIgnoreCase")]
    [InlineData("AsToldThen", "the method System.String.EndsWith(string, System.StringComparison) with another comparison than StringComparison.Ordinal or OrdinalIgnoreCase")]
    [InlineData("SpansAsToldThen", "the method System.MemoryExtensions.Equals(System.ReadOnlySpan<char>, System.ReadOnlySpan<char>, System.StringComparison) with another comparison than StringComparison.Ordinal or OrdinalIgnoreCase")]
    [InlineData("OrderByLanguage", "the method System.String.Compare(string, string, System.StringComparison) with another comparison than StringComparison.Ordinal or OrdinalIgnoreCase")]
    [InlineData("OrderByLanguageToo", "the method System.String.Compare(string, string, System.StringComparison) with another comparison than StringComparison.Ordinal or OrdinalIgnoreCase")]
    [InlineData("OrderAsToldThen", "the method System.String.Compare(string, string, System.StringComparison) with another comparison than StringComparison.Ordinal or OrdinalIgnoreCase")]
    [InlineData("SpansInOrderByLanguage", "the method System.MemoryExtensions.CompareTo(System.ReadOnlySpan<char>, System.ReadOnlySpan<char>, System.StringComparison) with another comparison than StringComparison.Ordinal or OrdinalIgnoreCase")]
    [InlineData("Replaces", "the method System.String.Replace(string, string, System.StringComparison) with another comparison than StringComparison.Ordinal")]
    [InlineData("HashOf", "a call that may be of another method")]
    [InlineData("HashOfText", "the method System.String.GetHashCode(System.StringComparison)")]
    [InlineData("ByOneOfTwo", "a choice between objects")]
    [InlineData("ByTheLanguageOfTheThread", "a reference that is not known")]
    [InlineData("OfObjects", "the method System.StringComparer.Equals(object, object)")]
    [InlineData("HandedOn", "a reference that is not known")]
    [InlineData("InADictionary", "the method System.Collections.Generic.Dictionary<string, int>.new(System.Collections.Generic.IEqualityComparer<string>)")]
    [InlineData("InAnArray", "a comparer that is not that of .NET")]
    [InlineData("GivesItAway", "a comparison of objects")]
    [InlineData("BehindAnEffect", "string.EndsWith with a constant text after an operand that has an effect")]
    [InlineData("BehindAnEffectAtTheStart", "string.StartsWith with a constant text after an operand that has an effect")]
    [InlineData("EqualBehindAnEffect", "string.Equals with a constant text after an operand that has an effect")]
    public void What_goes_by_more_than_the_model_knows_has_no_model(string method, string construct)
    {
        foreach (bool optimized in (bool[])[true, false])
            Assert.Equal(construct, Assert.Throws<NotModeledException>(() => CompiledCodeTests.ModelsOf(CompiledCodeSupport.Samples(optimized), $"{Samples}.Refused.{method}")).Construct);
    }

    /// <summary>
    /// What the definition in the library says of every computer: a character outside of ASCII is never equal to one of ASCII, half of a character is equal to itself alone, and a character with two halves to none without.
    /// .NET has other ways for short and long texts, so each is asked in texts of several lengths.
    /// </summary>
    [Fact]
    public void No_character_outside_of_ascii_is_equal_to_one_of_ascii()
    {
        var wrong = new List<string>();
        for (int a = 0; a < 128; a++)
            for (int b = 0; b < 128; b++)
                if (string.Equals(((char)a).ToString(), ((char)b).ToString(), AnyCase) != (UpperOf((char)a) == UpperOf((char)b))) wrong.Add($"{a:x2} {b:x2}");

        // All units outside of ASCII in a row, from the last one down, so that no two of them are halves of one character.
        string others = string.Concat(Enumerable.Range(128, 65536 - 128).Reverse().Select(static c => (char)c));
        for (int a = 0; a < 128; a++)
            if (others.Contains((char)a, AnyCase) || others.LastIndexOf(((char)a).ToString(), AnyCase) >= 0) wrong.Add($"{a:x2} in the others");
        foreach (int length in (int[])[1, 2, 4, 8, 9, 16, 17, 32, 33, 64, 65])
        {
            char[] one = new char[length], other = new char[length];
            Array.Fill(one, 'x');
            Array.Fill(other, 'X');
            foreach (int at in new[] { 0, length / 2, length - 1 }.Distinct())
            {
                foreach (char letter in "aikszAIKSZ[@0")
                {
                    other[at] = letter;
                    for (int c = 128; c <= char.MaxValue; c++)
                    {
                        one[at] = (char)c;
                        if (MemoryExtensions.Equals(one, other, AnyCase) || MemoryExtensions.Equals(other, one, AnyCase)) wrong.Add($"{c:x4} and {letter} at {at} of {length}");
                    }
                }
                one[at] = 'x';
                other[at] = 'X';
            }
        }

        char[] cased = [.. Enumerable.Range(0, 65536).Select(static c => (char)c).Where(static c => char.IsSurrogate(c) || char.ToUpperInvariant(c) != c || char.ToLowerInvariant(c) != c)];
        for (char half = '\ud800'; half <= '\udfff'; half++)
            foreach (char c in cased)
                if (MemoryExtensions.Equals([half], [c], AnyCase) != (c == half)) wrong.Add($"{(int)half:x4} and {(int)c:x4}");
        Assert.Empty(wrong);
    }

    /// <summary>The definition of the library, with what this computer has as the capital of a character outside of ASCII, gives what .NET gives for texts of many lengths, and so do searches that compare one part after the other.</summary>
    [Fact]
    public void The_definition_of_the_library_says_what_dotnet_says()
    {
        var random = new Random(46);
        string[] letters = ["a", "A", "z", "Z", "k", "\u212a", "s", "\u017f", "i", "\u0131", "\u0130", "[", "{", "@", "`", "\u00e9", "\u00c9", "\u00b5", "\u039c", "\u03bc", "\u01c4", "\u01c5", "\u01c6", "\ua64b", "\u1c88", "\u13a0", "\uab70", "\ud801", "\udc28",
            "\udc00", "\ud801\udc28", "\ud801\udc00", "\ud83a\udd22", "\ud83a\udd00", "\ue000", "\uff41", "\uff21", "\uffff"];
        int equal = 0, found = 0;
        for (int run = 0; run < 400_000; run++)
        {
            int alphabet = random.Next(2, letters.Length + 1), from = random.Next(letters.Length);
            string Any(int count) => string.Concat(Enumerable.Range(0, count).Select(_ => letters[(from + random.Next(alphabet)) % letters.Length]));
            string a = Any(random.Next(4) == 0 ? random.Next(40) : random.Next(7)), b = random.Next(3) == 0 ? Any(random.Next(4)) : InAnotherCase(a, letters, random);
            bool same = Same(a, b);
            if (same) equal++;
            Assert.True(same == string.Equals(a, b, AnyCase), $"{Shown(a)} and {Shown(b)}");
            string text = Any(random.Next(4)) + b + Any(random.Next(4));
            int[] places = [.. Enumerable.Range(0, Math.Max(text.Length - a.Length + 1, 0)).Where(i => Same(text.Substring(i, a.Length), a))];
            if (places.Length > 0) found++;
            Assert.True(text.IndexOf(a, AnyCase) == (places.Length == 0 ? -1 : places[0]) && text.LastIndexOf(a, AnyCase) == (places.Length == 0 ? -1 : places[^1]), $"{Shown(a)} in {Shown(text)}");
            Assert.True(text.StartsWith(a, AnyCase) == places.Contains(0) && text.EndsWith(a, AnyCase) == places.Contains(text.Length - a.Length), $"{Shown(a)} at an edge of {Shown(text)}");
            int order = string.Compare(a, b, AnyCase);
            if (Order(a, b) is { } sign) Assert.True(Math.Sign(order) == sign, $"{Shown(a)} and {Shown(b)}: {order}, not {sign}");
            else Assert.NotEqual(0, order);
            // The other two ways to ask say the same. Of their numbers no more than the sign is in the model.
            Assert.True(Math.Sign(order) == Math.Sign(MemoryExtensions.CompareTo(a, b, AnyCase)) && Math.Sign(order) == Math.Sign(StringComparer.OrdinalIgnoreCase.Compare(a, b)), $"{Shown(a)} and {Shown(b)}");
        }
        output.WriteLine($"{equal} equal, {found} found");
        Assert.True(equal > 50_000 && found > 50_000);
    }

    /// <summary>Of the number that .NET gives for null and a text it promises the sign only, as for two texts. So the model has no -1 and no 1.</summary>
    [Theory]
    [InlineData("InOrder", "compare")]
    [InlineData("InOrderForTheComparer", "comparer")]
    public void The_number_for_null_is_not_in_the_model(string method, string way)
    {
        string text = CompiledCodeTests.ModelsOf(CompiledCodeSupport.Samples(true), $"{Samples}.{method}").Write();
        Assert.Contains($"Dotnet.Unicode.compareNull Dotnet.Way.{way} ", text, StringComparison.Ordinal);
        Assert.Contains($"Dotnet.Unicode.compareWithNull Dotnet.Way.{way} ", text, StringComparison.Ordinal);
        Assert.DoesNotContain("4294967295#32", text, StringComparison.Ordinal);
        Assert.DoesNotContain(" 1#32", text, StringComparison.Ordinal);
    }

    /// <summary>For ASCII the kernel calculates the definition.</summary>
    [Fact]
    public void The_kernel_calculates_what_dotnet_says_for_ascii()
    {
        var wrong = new List<string>();
        CompiledCodeSupport.WithExport(CompiledCodeSupport.LibraryExport, export =>
        {
            (ExportFile file, TypeChecker checker) = (export.File, export.Checker);
            var terms = new KernelTerms(file.Exprs, file.Names);
            var values = new ModelValues();
            LeanTerm Units(string text) => CompiledCodeSupport.Term(values.Elements(ModelType.Bits16, [.. text.Select(c => values.Literal(16, c))]));
            LeanTerm Asked(string function, string a, string b) => LeanTerm.Apply(LeanTerm.Const(function), Units(a), Units(b));
            LeanTerm Is(bool answer) => LeanTerm.Const(answer ? "Bool.true" : "Bool.false");
            (string, string)[] pairs = [.. from a in Enumerable.Range(0, 128) from b in Enumerable.Range(0, 128) select (((char)a).ToString(), ((char)b).ToString()),
                ("a.pdf", "A.PDF"), ("a.pdf", "a.pd"), ("", ""), ("", "a"), ("yes", "YeS"), ("error", "errors"), ("[@", "{`")];
            foreach ((string a, string b) in pairs)
            {
                bool same = string.Equals(a, b, AnyCase);
                if (!checker.IsDefEq(terms.Of(Asked("Dotnet.Unicode.sameIgnoringCase", a, b)), terms.Of(Is(same)))) wrong.Add($"{a} and {b}: not {same}");
                if (same && !checker.IsDefEq(terms.Of(LeanTerm.Apply(RealFunction.Order(TextOrder.Comparer, ignoresCase: true).Term, Units(a), Units(b))), terms.Of(CompiledCodeSupport.Term(values.Literal(32, 0))))) wrong.Add($"{a} and {b}: not 0");
            }

            // Of a letter outside of ASCII the kernel knows neither that it is equal to its capital nor that it is not.
            LeanTerm unknown = Asked("Dotnet.Unicode.sameIgnoringCase", "\u00e9", "\u00c9");
            foreach (bool answer in (bool[])[true, false])
                if (checker.IsDefEq(terms.Of(unknown), terms.Of(Is(answer)))) wrong.Add($"a letter with an accent: {answer}");
            // Nor the number for null, which .NET does not promise.
            foreach (bool isFirst in (bool[])[true, false])
                foreach (ulong number in (ulong[])[isFirst ? uint.MaxValue : 1, 0])
                    if (checker.IsDefEq(terms.Of(LeanTerm.Apply(RealFunction.OrderOfNull(TextOrder.Compare, ignoresCase: true, isFirst).Term, Units("a"))), terms.Of(CompiledCodeSupport.Term(values.Literal(32, number))))) wrong.Add($"the number with null is {number}, {isFirst}");
        });
        Assert.Empty(wrong);
    }

    [Theory]
    [InlineData(nameof(ProposedInAnyCase.EqualInAnyCaseIsEqualWrong))]
    [InlineData(nameof(ProposedInAnyCase.APdfIsInSmallLettersWrong))]
    [InlineData(nameof(ProposedInAnyCase.AnAnswerIsNotYesWrong))]
    [InlineData(nameof(ProposedInAnyCase.ItContainsTheSameWrong))]
    public void A_false_claim_gets_an_example_in_another_case(string name)
    {
        (int exit, string text) = ProposeTests.Propose($"{typeof(ProposedInAnyCase).FullName}.{name}");
        Assert.True(exit == CheckExport.ExitRejected, text);
        Assert.Contains("NO:", text, StringComparison.Ordinal);
    }

    [Theory]
    [InlineData(nameof(ProposedInAnyCase.AFileInCapitalsIsAPdf))]
    [InlineData(nameof(ProposedInAnyCase.APdfEndsInTheseFour))]
    [InlineData(nameof(ProposedInAnyCase.ASchemeIsOneOfTwo))]
    [InlineData(nameof(ProposedInAnyCase.EqualIsEqualInAnyCase))]
    [InlineData(nameof(ProposedInAnyCase.EqualInAnyCaseBothWays))]
    [InlineData(nameof(ProposedInAnyCase.EqualInAnyCaseHaveOneLength))]
    [InlineData(nameof(ProposedInAnyCase.ComparedAsEqualIsEqualInAnyCase))]
    [InlineData(nameof(ProposedInAnyCase.TheWaysSayTheSame))]
    [InlineData(nameof(ProposedInAnyCase.TheSpansSayTheSame))]
    [InlineData(nameof(ProposedInAnyCase.NullIsBeforeEveryText))]
    [InlineData(nameof(ProposedInAnyCase.EveryTextIsAfterNull))]
    [InlineData(nameof(ProposedInAnyCase.NullGivesMinusOne))]
    [InlineData(nameof(ProposedInAnyCase.YesHasThreeLetters))]
    public void There_is_no_example_against_what_is_true(string name)
    {
        (int exit, string text) = ProposeTests.Propose($"{typeof(ProposedInAnyCase).FullName}.{name}");
        Assert.True(exit != CheckExport.ExitRejected && !text.Contains("NO:", StringComparison.Ordinal), text);
    }

    private static object?[] Lists(Random random)
        => [.. Enumerable.Range(0, 20).Select(_ => (object)Enumerable.Range(0, random.Next(5)).Select(_ => Texts[random.Next(1, 20)]!).ToArray())];

    private static char UpperOf(char c) => c is >= 'a' and <= 'z' ? (char)(c - 32) : c;

    /// <summary>A text in which some letters are exchanged for those that .NET takes for equal, and now and then for another one.</summary>
    private static string InAnotherCase(string text, string[] letters, Random random)
    {
        string other = random.Next(4) switch { 0 => text.ToUpperInvariant(), 1 => text.ToLowerInvariant(), _ => string.Concat(text.Select(c => random.Next(2) == 0 ? char.ToUpperInvariant(c) : char.ToLowerInvariant(c))) };
        return random.Next(4) == 0 && other.Length > 0 ? other.Remove(random.Next(other.Length), 1).Insert(random.Next(other.Length), letters[random.Next(letters.Length)]) : other;
    }

    /// <summary><c>Dotnet.Unicode.upper</c> in C#, with the capitals of this computer in place of the unknown functions.</summary>
    private static string Upper(string text)
    {
        var upper = new List<char>();
        for (int i = 0; i < text.Length; i++)
        {
            if (i + 1 < text.Length && char.IsSurrogatePair(text[i], text[i + 1]))
            {
                upper.AddRange(CapitalOf(text.Substring(i, 2)));
                i++;
                continue;
            }
            char c = text[i], capital = c < 128 ? UpperOf(c) : CapitalOf(c.ToString())[0];
            upper.Add(c >= 128 && (char.IsSurrogate(c) || capital < 128 || char.IsSurrogate(capital)) ? c : capital);
        }
        return new string([.. upper]);
    }

    /// <summary>The capital of a character, when .NET takes both for equal.</summary>
    private static string CapitalOf(string one) => one.ToUpperInvariant() is var capital && string.Equals(capital, one, AnyCase) ? capital : one;

    private static bool Same(string a, string b) => Upper(a) == Upper(b);

    /// <summary><c>Dotnet.Unicode.order</c> in C#.</summary>
    private static int? Order(string a, string b)
    {
        (a, b) = (Upper(a), Upper(b));
        int at = a.AsSpan().CommonPrefixLength(b);
        if (at == a.Length || at == b.Length) return a.Length.CompareTo(b.Length);
        return a[at] >= '\ud800' && b[at] >= '\ud800' ? null : a[at] < b[at] ? -1 : 1;
    }

    internal static string Shown(object? value) => value switch
    {
        null => "null",
        string text => $"\"{string.Concat(text.Select(static c => c is > ' ' and < '\x7f' ? c.ToString() : $"\\u{(int)c:x4}"))}\"",
        char letter => Shown(letter.ToString()),
        IEnumerable<string> texts => $"[{string.Join(", ", texts.Select(Shown))}]",
        _ => value.ToString()!,
    };
}
