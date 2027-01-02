// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.IO;
using System.Linq;
using System.Reflection;
using Diesis.Cli;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>Claims about paths that are put together. Those with "Wrong" in the name are false.</summary>
internal static class ProposedPaths
{
    public static string FileOf(string name) => Path.Combine("/srv/shop", name);
    public static bool AFileIsBelowTheFolder(string? name) => string.IsNullOrEmpty(name) || name.Length > 4096 || Path.IsPathRooted(name) || FileOf(name).Length == 10 + name.Length;
    /// <summary>True with the rules of Linux and macOS, and false with those of Windows.</summary>
    public static bool AFileWithoutASlashInFrontIsBelowTheFolder(string? name) => string.IsNullOrEmpty(name) || name.Length > 4096 || name[0] == '/' || FileOf(name).Length == 10 + name.Length;
    public static bool AnEmptyNameIsTheFolder() => FileOf("") == "/srv/shop";
    public static bool ARootedNameIsAllThereIs() => FileOf("/etc/x") == "/etc/x";
    public static bool ItStaysBelowTheFolderWrong(string name) => FileOf(name).StartsWith("/srv/shop", StringComparison.Ordinal);
}

/// <summary><c>string.Concat</c> of spans, and what is made of it: <c>Path.Combine</c> and <c>Path.Join</c>.</summary>
public class JoinedSpansTests(Xunit.Abstractions.ITestOutputHelper output)
{
    private const int RunsOfEach = 3000;
    private static readonly string?[] Texts = [null, "", "/", "//", "a", "ab", "a/", "/a", "a/b", "/a/b/", "a.b", "..", "../x", "/srv/shop", "etc", "/etc/x", "\\", "\\a", "a\\", "c:", "c:a", "c:\\", "1:", ":", "\0", "\u00e9", "\ud83d", "\ude00", "a long name with spaces.txt"];
    private static readonly int[] Numbers = [0, 1, 2, 3, 5, 9, -1, int.MaxValue, int.MinValue];

    [Theory]
    [InlineData("JoinedSpans", 9, true)]
    [InlineData("JoinedSpans", 9, false)]
    [InlineData("JoinedPaths", 8, true)]
    [InlineData("JoinedPaths", 8, false)]
    public void Each_method_gives_what_dotnet_gives(string type, int count, bool optimized)
    {
        string path = CompiledCodeSupport.Samples(optimized);
        CodeModels models = CompiledCodeTests.ModelsOf(path, $"Diesis.Samples.{type}");
        Assembly loaded = LoadedCopies.New("joined spans").LoadFromAssemblyPath(path);
        var runner = new ModelRunner(models);
        var random = new Random(265);
        (int methods, int runs, int failed) = (0, 0, 0);
        foreach ((MethodModel model, _) in models.Methods.Where(m => m.Model.Method.Assembly.Path == path))
        {
            MethodBase compiled = CompiledCodeSupport.Loaded(loaded, model.Method);
            object?[][] values = [.. compiled.GetParameters().Select(static p => p.ParameterType == typeof(string) ? Texts : p.ParameterType == typeof(int) ? Numbers.Cast<object?>().ToArray()
                : [.. Texts.Select(static t => t?.ToCharArray())])];
            methods++;
            long all = values.Aggregate(1L, static (product, v) => product * v.Length);
            for (long i = 0; i < Math.Min(all, RunsOfEach); i++)
            {
                long which = all <= RunsOfEach ? i : random.NextInt64(all);
                object?[] given = [.. values.Select(v => { object? one = v[which % v.Length]; which /= v.Length; return one is char[] letters ? letters.Clone() : one; })];
                // A model speaks of arrays that are there.
                if (given.Zip(compiled.GetParameters()).Any(static g => g.First is null && g.Second.ParameterType == typeof(char[]))) continue;
                (ModelValue[] input, ModelValue? result, string? exception) = CompiledCodeSupport.RunCompiled(model, compiled, given, static _ => { });
                Assert.True(runner.Agrees(model, input, result, exception, out string ends), $"{model.Method.Name}({string.Join(", ", given.Select(static g => g is char[] l ? $"[{new string(l)}]" : g ?? "null"))}): the model gives {ends}, .NET {exception ?? result?.ToString()}");
                runs++;
                if (exception is not null) failed++;
            }
        }
        output.WriteLine($"{methods} methods, {runs} runs, {failed} of them with an exception");
        Assert.Equal(count, methods);
        Assert.True(runs > 5000 && failed > 100, $"{runs} runs, {failed} with an exception");
    }

    [Theory]
    [InlineData("JoinedSpans.Refused.OfAnyLength", "a new text of any length where the end of the memory is caught")]
    [InlineData("JoinedPaths.Refused.CombinedOfFour", "the instruction conv.u")]
    [InlineData("JoinedPaths.Refused.JoinedOfFour", "the instruction conv.u")]
    [InlineData("JoinedPaths.Refused.Many", "memory that is not cleared")]
    public void What_is_not_known_is_refused_by_name(string method, string construct)
    {
        foreach (bool optimized in (bool[])[true, false])
            Assert.Equal(construct, Assert.Throws<NotModeledException>(() => CompiledCodeTests.ModelsOf(CompiledCodeSupport.Samples(optimized), $"Diesis.Samples.{method}")).Construct);
    }

    /// <summary>
    /// .NET adds the lengths with <c>checked</c>. Two arrays can be too long together, and the model says so. Two whole texts cannot, since none has more than 0x3FFFFFDF characters. <c>Path.Combine</c> hands its texts to a
    /// method that gets spans of any length.
    /// </summary>
    [Theory]
    [InlineData("JoinedSpans.OfArrays", true)]
    [InlineData("JoinedSpans.OfTexts", false)]
    [InlineData("JoinedSpans.OfThree", true)]
    [InlineData("JoinedPaths.Combined", true)]
    public void A_sum_of_lengths_that_an_int_cannot_say_is_an_exception(string method, bool canOverflow)
        => Assert.Equal(canOverflow, CompiledCodeTests.ModelsOf(CompiledCodeSupport.Samples(true), $"Diesis.Samples.{method}").Write().Contains(".throws .overflow", StringComparison.Ordinal));

    [Theory]
    [InlineData(nameof(ProposedPaths.AFileIsBelowTheFolder))]
    [InlineData(nameof(ProposedPaths.AnEmptyNameIsTheFolder))]
    [InlineData(nameof(ProposedPaths.ARootedNameIsAllThereIs))]
    public void There_is_no_example_against_what_is_true(string name)
    {
        (int exit, string text) = ProposeTests.Propose($"{typeof(ProposedPaths).FullName}.{name}");
        Assert.True(exit != CheckExport.ExitRejected && !text.Contains("NO:", StringComparison.Ordinal), text);
    }

    /// <summary>On Windows a name with a backslash in front is rooted as well, and so is <c>c:</c>. So this claim has an example against it there, and nowhere else.</summary>
    [Fact]
    public void What_a_root_is_depends_on_the_system()
    {
        (int exit, string text) = ProposeTests.Propose($"{typeof(ProposedPaths).FullName}.{nameof(ProposedPaths.AFileWithoutASlashInFrontIsBelowTheFolder)}");
        Assert.True(exit == CheckExport.ExitRejected == OperatingSystem.IsWindows() && text.Contains("NO:", StringComparison.Ordinal) == OperatingSystem.IsWindows(), text);
    }

    [Fact]
    public void A_rooted_name_leaves_the_folder()
    {
        (int exit, string text) = ProposeTests.Propose($"{typeof(ProposedPaths).FullName}.{nameof(ProposedPaths.ItStaysBelowTheFolderWrong)}");
        Assert.True(exit == CheckExport.ExitRejected && text.Contains("NO:", StringComparison.Ordinal), text);
    }
}
