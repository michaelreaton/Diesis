// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Diesis.Cli;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary><c>IndexOf</c>, <c>Contains</c>, <c>StartsWith</c>, <c>Replace</c>, <c>Trim</c> and other methods of <c>string</c>, beside .NET.</summary>
public class TextSearchTests(Xunit.Abstractions.ITestOutputHelper output)
{
    private const string Samples = "Diesis.Samples.TextSearches";
    private const int RunsOfEach = 4000;

    /// <summary>Some have what is looked for once, twice, at an edge, over itself, or only in part.</summary>
    private static readonly string?[] Texts =
    [
        null, "", "a", "b", " ", ".", "ab", "ba", "aa", "aaa", "aab", "aba", "abab", "ababab", "aabaab", "..", "a..b", "a.b", "...", "//", "// a", "/", "a//", "a.cs", ".cs", "cs", "@", "a@", "@a", "a@b", "k = v", "=", " k=v =", ",", "a,b,,",
        " a", "a ", " a ", "\t\r\n a\u00a0b \u2028", "\u0085\u3000", "\u200b a", "https://", "https", "https://a/", "http://a", "a\r\nb\r\n", "\r\n", "-a-", "\\", "\0", "a\0b", "\ud83d\ude00", "\ude00\ud83d", "\ud83d", "\u00e4", "a\u0308",
        "abcabcabcabcabcabcabcabcabcabcabcabcabd", "                    a                    ", "................................-",
    ];
    private static readonly char[] Chars = ['a', 'b', ' ', '.', '-', '=', ',', '/', '\\', '\0', 'd', '\u00a0', '\u3000', '\u00e4', '\ud83d', '\uffff'];
    private static readonly int[] Numbers = [0, 1, 2, 3, 4, 5, 8, 38, 39, 40, 41, -1, -2, int.MinValue];

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void Each_method_gives_what_dotnet_gives(bool optimized)
    {
        string path = CompiledCodeSupport.Samples(optimized);
        CodeModels models = CompiledCodeTests.ModelsOf(path, Samples);
        var context = LoadedCopies.New("texts");
        Assembly loaded = context.LoadFromAssemblyPath(path);
        var runner = new ModelRunner(models);
        var random = new Random(227);
        (int methods, int runs, int failed) = (0, 0, 0);
        foreach ((MethodModel model, _) in models.Methods.Where(m => m.Model.Method.Assembly.Path == path))
        {
            MethodBase compiled = CompiledCodeSupport.Loaded(loaded, model.Method);
            Type[] types = [.. compiled.GetParameters().Select(static p => p.ParameterType)];
            if (!types.All(static t => t == typeof(string) || t == typeof(char) || t == typeof(int))) continue;
            methods++;
            foreach (object?[] given in Inputs(types, random))
            {
                (ModelValue[] input, ModelValue? result, string? exception) = CompiledCodeSupport.RunCompiled(model, compiled, given, static place => Assert.Fail(place));
                Assert.True(runner.Agrees(model, input, result, exception, out string ends), $"{model.Method.Name}({string.Join(", ", given.Select(Shown))}): the model gives {ends}, .NET {exception ?? result?.ToString()}");
                runs++;
                if (exception is not null) failed++;
            }
        }
        output.WriteLine($"{methods} methods, {runs} runs, {failed} of them with an exception");
        Assert.Equal(48, methods);
        Assert.True(failed > 1000, $"{failed} runs with an exception");
    }

    [Theory]
    [InlineData("ByLanguage", "the method System.String.StartsWith(string)")]
    [InlineData("AtTheEndByLanguage", "the method System.String.EndsWith(string)")]
    [InlineData("FindsByLanguage", "the method System.String.IndexOf(string)")]
    [InlineData("FindsTheLastByLanguage", "the method System.String.LastIndexOf(string)")]
    [InlineData("InAnyCase", "the method System.String.StartsWith(string, System.StringComparison) with another comparison than StringComparison.Ordinal or OrdinalIgnoreCase")]
    [InlineData("HasInAnyCase", "the method System.String.Contains(string, System.StringComparison) with another comparison than StringComparison.Ordinal or OrdinalIgnoreCase")]
    [InlineData("AsToldThen", "the method System.String.Contains(string, System.StringComparison) with another comparison than StringComparison.Ordinal or OrdinalIgnoreCase")]
    [InlineData("ReplacesInAnyCase", "the method System.String.Replace(string, string, System.StringComparison) with another comparison than StringComparison.Ordinal")]
    [InlineData("TheLastBefore", "the method System.String.LastIndexOf(char, int)")]
    [InlineData("InCapitals", "the method System.String.ToUpperInvariant()")]
    [InlineData("BehindAnEffect", "string.EndsWith with a constant text after an operand that has an effect")]
    [InlineData("BehindAnEffectAtTheStart", "string.StartsWith with a constant text after an operand that has an effect")]
    [InlineData("BehindOneThatSetsIt", "string.StartsWith with a constant text after an operand that has an effect")]
    [InlineData("HandedBehindAnEffect", "string.EndsWith with a constant text after an operand that has an effect")]
    // .NET has a limit for the length of a text, and the method would go on.
    [InlineData("OfAnyLength", "a new text of any length where the end of the memory is caught")]
    [InlineData("OfAnyWidth", "a new text of any length where the end of the memory is caught")]
    [InlineData("OfAnyWidthBehind", "a new text of any length where the end of the memory is caught")]
    public void What_goes_by_a_language_has_no_model(string method, string construct)
    {
        foreach (bool optimized in (bool[])[true, false])
            Assert.Equal(construct, Assert.Throws<NotModeledException>(() => CompiledCodeTests.ModelsOf(CompiledCodeSupport.Samples(optimized), $"{Samples}.Refused.{method}")).Construct);
    }

    /// <summary>A theorem can name the method of .NET itself. Its model is given the characters of the text.</summary>
    [Theory]
    [InlineData("Trim", 2)]
    [InlineData("TrimStart", 2)]
    [InlineData("TrimEnd", 2)]
    [InlineData("Replace", 2)]
    public void The_model_of_a_method_of_dotnet_gives_what_it_gives(string name, int count)
    {
        string path = typeof(string).Assembly.Location;
        using CodeLibrary library = CodeLibrary.Beside(path);
        var random = new Random(250);
        int methods = 0, failed = 0;
        foreach (CilMethod method in CodeModels.Find(library.Open(path), "System.String." + name))
        {
            if (!method.Signature.ParameterTypes.All(static t => t.Text is "char" or "string")) continue;
            var models = new CodeModels();
            models.Add(method);
            MethodModel model = CodeModels.ModelOf(method);
            MethodBase compiled = CompiledCodeSupport.Loaded(typeof(string).Assembly, method);
            var runner = new ModelRunner(models);
            foreach (object?[] leaves in CompiledCodeSupport.InputsFor(model, compiled, random, 3000))
            {
                (ModelValue[] given, ModelValue? result, string? exception) = CompiledCodeSupport.RunCompiled(model, compiled, leaves, static place => Assert.Fail(place));
                Assert.True(runner.Agrees(model, given, result, exception, out string ends), $"{method.Display} on ({string.Join(", ", given.Select(static g => ModelRunner.Text(ModelRunner.OfConstant(g))))}): the model gives {ends}, .NET {exception ?? result?.ToString()}");
                if (exception is not null) failed++;
            }
            methods++;
        }
        Assert.Equal(count, methods);
        // With an empty text to replace.
        Assert.Equal(name == "Replace", failed > 0);
    }

    private static IEnumerable<object?[]> Inputs(Type[] types, Random random)
    {
        object?[][] values = [.. types.Select(static t => t == typeof(string) ? Texts : t == typeof(char) ? Chars.Cast<object?>().ToArray() : [.. Numbers.Cast<object?>()])];
        long all = values.Aggregate(1L, static (product, v) => product * v.Length);
        for (long i = 0; i < Math.Min(all, RunsOfEach); i++)
        {
            long which = all <= RunsOfEach ? i : random.NextInt64(all);
            var given = new object?[types.Length];
            for (int k = 0; k < given.Length; k++)
            {
                given[k] = values[k][which % values[k].Length];
                which /= values[k].Length;
            }
            yield return given;
        }
    }

    private static string Shown(object? value) => value is null ? "null" : value is int number ? number.ToString() : string.Concat(value.ToString()!.Select(static c => c is > ' ' and < '\x7f' ? c.ToString() : $"\\u{(int)c:x4}"));
}
