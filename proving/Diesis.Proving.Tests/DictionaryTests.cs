// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Globalization;
using System.Linq;
using System.Reflection;
using Diesis.Cli;
using Xunit;

namespace Diesis.Proving.Tests;

internal static class ProposedPriceLists
{
    public static int Raised(Dictionary<int, int> prices, int article, int by) { prices[article] = prices[article] + by; return prices[article]; }
    public static int RaisedAsTold(Dictionary<int, int> prices, int article, int by) { int raised = prices[article] + by; prices[article] = raised; return raised; }
    public static int OfAnother(Dictionary<int, int> prices, int article, int other, int price) { prices[article] = price; return prices[other]; }
    public static int OfAnotherAsTold(Dictionary<int, int> prices, int article, int other, int price) { int found = article == other ? price : prices[other]; prices[article] = price; return found; }
    public static int OfAnotherAlmost(Dictionary<int, int> prices, int article, int other, int price) { int found = prices[other]; prices[article] = price; return found; }
}

/// <summary>What a method finds in a dictionary: what was written last for the key, or nothing.</summary>
public class DictionaryTests
{
    private const string Samples = "Diesis.Samples.Lookups.";

    /// <summary>A key and a value in turn. The key 7 is asked for: it is missing, was written once, or was written more than once.</summary>
    private static readonly int[][] Writes = [[], [3, 1], [7, 1], [3, 5, 7, 1], [7, 1, 7, 2], [7, 1, 3, 5, 7, 2], [3, 5, 7, 1, 3, 6, 7, 2, 8, 9, 7, 0], [-7, 4, 0, 5]];

    /// <summary>A model is given what was written, one after the other, and .NET a dictionary in which it was written. The kernel calculates what the definition in Lean gives.</summary>
    [Theory]
    [InlineData("At")]
    [InlineData("Has")]
    [InlineData("GetOr")]
    [InlineData("GetOrZero")]
    [InlineData("OrCaught")]
    public void What_was_written_last_is_what_is_found(string method)
    {
        foreach (bool optimized in new[] { true, false })
        {
            string path = CompiledCodeSupport.Samples(optimized);
            CodeModels models = CompiledCodeTests.ModelsWithConditionsOf(path, Samples + method);
            (MethodModel model, string name) = models.Methods[^1];
            var context = LoadedCopies.New("samples");
            var compiled = (MethodInfo)CompiledCodeSupport.Loaded(context.LoadFromAssemblyPath(path), model.Method);
            var runner = new ModelRunner(models);
            CompiledCodeSupport.WithExport(CompiledCodeSupport.LibraryExport, export =>
            {
                KernelTerms terms = CompiledCodeSupport.WithLoopsOfAtMost(3000, export.File, export.Checker);
                foreach (LeanDefinition one in models.Definitions)
                    export.Checker.AddDeclaration(ConstantKind.Definition, terms.Name(one.Name), [], terms.Of(one.Type), terms.Of(one.Value));
                foreach (int[] writes in Writes)
                {
                    var written = new WrittenPairs<int, int>();
                    var made = new Dictionary<int, int>();
                    for (int i = 0; i < writes.Length; i += 2) written[writes[i]] = made[writes[i]] = writes[i + 1];
                    object?[] rest = [7, .. compiled.GetParameters().Length > 2 ? (object[])[-1] : []];
                    object? result = null;
                    string? exception = null;
                    try
                    {
                        result = compiled.Invoke(null, [made, .. rest]);
                    }
                    catch (TargetInvocationException thrown)
                    {
                        exception = thrown.InnerException!.GetType().FullName;
                    }
                    var values = new ModelValues();
                    ModelValue[] given = [.. model.Parameters.Zip((object?[])[written, .. rest], (p, v) => CompiledCodeSupport.ValueOf(values, p.Type, v))];
                    ModelValue? expected = exception is null ? CompiledCodeSupport.ValueOf(values, model.Result, result) : null;
                    string call = $"{method} after [{string.Join(", ", writes)}]";
                    Assert.True(runner.Agrees(model, given, expected, exception, out string ends), $"{call}: the model {ends}, the method {exception ?? result}");
                    LeanTerm got = LeanTerm.Apply(LeanTerm.Const(name), [.. given.Select(CompiledCodeSupport.Term)]);
                    LeanTerm wanted = expected is null ? LeanSyntax.Throws(model.Result, exception!) : LeanSyntax.Value(model.Result, CompiledCodeSupport.Term(expected));
                    Assert.True(export.Checker.IsDefEq(terms.Of(got), terms.Of(wanted)), $"{call} is not {wanted.Write()}");
                }
            });
        }
    }

    /// <summary>The type of a dictionary does not say how it compares its keys. Here it is another way, and .NET gives something else than the model.</summary>
    [Fact]
    public void A_dictionary_with_a_comparer_of_its_own_finds_something_else()
    {
        string path = CompiledCodeSupport.Samples(true);
        CodeModels models = CompiledCodeTests.ModelsWithConditionsOf(path, Samples + "Get");
        MethodModel model = models.Methods[^1].Model;
        MethodBase compiled = CompiledCodeSupport.Loaded(Assembly.LoadFrom(path), model.Method);
        Assert.Equal(1, compiled.Invoke(null, [new Dictionary<string, int>(StringComparer.OrdinalIgnoreCase) { ["A"] = 1 }]));
        var values = new ModelValues();
        ModelValue given = CompiledCodeSupport.ValueOf(values, model.Parameters[0].Type, new Dictionary<string, int> { ["A"] = 1 });
        Assert.True(new ModelRunner(models).Agrees(model, [given], null, "System.Collections.Generic.KeyNotFoundException", out string ends), ends);

        Assert.True(model.NeedsUsualKeys);
        Assert.Contains("def Compiled.Diesis.Samples.Lookups.Get.when (numbers : Array (String × BitVec 32)) (_keys : Dotnet.UsualKeys) :", models.Write(), StringComparison.Ordinal);
        Assert.Throws<NotModeledException>(() => CompiledCodeTests.ModelsOf(path, Samples + "Get"));
    }

    /// <summary>To write a pair, .NET asks the comparer as well.</summary>
    [Theory]
    [InlineData("Reals", 1.25)]
    [InlineData("SameKey", 3)]
    public void A_write_fails_where_the_comparer_does(string method, object value)
    {
        string path = CompiledCodeSupport.Samples(true), name = "Diesis.Samples.Dictionaries." + method;
        MethodModel model = CompiledCodeTests.ModelsWithConditionsOf(path, name).Methods[^1].Model;
        MethodBase compiled = CompiledCodeSupport.Loaded(Assembly.LoadFrom(path), model.Method);
        object numbers = method == "Reals" ? new Dictionary<string, decimal>(new FailingKeys()) : new Dictionary<string, int>(new FailingKeys());
        object given = Convert.ChangeType(value, compiled.GetParameters()[1].ParameterType, CultureInfo.InvariantCulture);
        Assert.IsType<NotSupportedException>(Assert.Throws<TargetInvocationException>(() => compiled.Invoke(null, [numbers, given])).InnerException);

        Assert.True(model.NeedsUsualKeys);
        Assert.Equal("a dictionary that may have a comparer of its own", Assert.Throws<NotModeledException>(() => CompiledCodeTests.ModelsOf(path, name)).Construct);
    }

    private sealed class FailingKeys : IEqualityComparer<string>
    {
        public bool Equals(string? x, string? y) => x == y;
        public int GetHashCode(string obj) => throw new NotSupportedException();
    }

    [Theory]
    [InlineData("Dictionaries.Made", false)]
    [InlineData("Dictionaries.WithRoom", false)]
    [InlineData("Dictionaries.Reals", true)]
    [InlineData("Dictionaries.ByNumber", true)]
    [InlineData("Dictionaries.Through", true)]
    [InlineData("Results.Keep", true)]
    [InlineData("Lookups.CountOf", false)]
    [InlineData("Lookups.Fixed", false)]
    [InlineData("Lookups.AddsTwice", false)]
    [InlineData("Lookups.OfAHelper", false)]
    [InlineData("Lookups.MadeByAHelper", false)]
    [InlineData("Lookups.FromOneOfTwo", true)]
    [InlineData("Lookups.GivenBack", true)]
    [InlineData("Lookups.ByAProperty", true)]
    [InlineData("Lookups.OfAnException", true)]
    [InlineData("Lookups.OrderedWhileItIsAsked", true)]
    [InlineData("Lookups.AnyThatIsAsked", true)]
    [InlineData("Prices.Get", true)]
    [InlineData("Prices.IsKnown", true)]
    public void Only_a_dictionary_that_somebody_else_may_have_made_needs_a_word_about_its_comparer(string method, bool isNeeded)
    {
        foreach (bool optimized in new[] { true, false })
            Assert.Equal(isNeeded, CompiledCodeTests.ModelsWithConditionsOf(CompiledCodeSupport.Samples(optimized), "Diesis.Samples." + method.Replace("Prices.IsKnown", "Prices.get_IsKnown", StringComparison.Ordinal)).Methods[^1].Model.NeedsUsualKeys);
    }

    [Theory]
    [InlineData("Raised", "RaisedAsTold", true)]
    [InlineData("OfAnother", "OfAnotherAsTold", true)]
    [InlineData("OfAnother", "OfAnotherAlmost", false)]
    public void What_a_write_does_to_the_next_read_is_proved_and_what_it_does_not_is_refuted(string method, string other, bool isTrue)
    {
        string type = typeof(ProposedPriceLists).FullName!;
        (int exit, string text) = ProposeTests.Propose($"{type}.{method}", $"{type}.{other}", "--claim", "same");
        Assert.True(exit == (isTrue ? CheckExport.ExitAccepted : CheckExport.ExitRejected), text);
        Assert.Contains(isTrue ? "(keys1 : UsualKeys)" : $"NO: System.Collections.Generic.Dictionary<int, int> prices = new System.Collections.Generic.Dictionary<int, int>(); {nameof(ProposedPriceLists)}.{method}(prices, ", text, StringComparison.Ordinal);
    }
}
