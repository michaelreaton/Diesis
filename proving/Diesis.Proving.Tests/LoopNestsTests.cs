// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Diesis.Load;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>Ways out of loops in loops meet where they come together, so that what comes after them is followed once.</summary>
public class LoopNestsTests
{
    private const string Samples = "Diesis.Samples.LoopNests.";
    private static readonly string[] Longer = ["Five", "Six", "Ten", "Twenty"];

    /// <summary>What is counted is work and not time, so the numbers are the same on every machine.</summary>
    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void Twice_as_many_pairs_of_loops_are_twice_the_work(bool optimized)
    {
        int[] followed = [.. Longer.Select(m => Model(optimized, m).Followed)];
        Assert.InRange(followed[3], 2 * followed[2] - 10, 2 * followed[2] + 10);
        Assert.InRange(followed[3], 100, 250);
    }

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void Ways_out_of_different_loops_meet_in_each_sample(bool optimized)
        => Assert.All(CompiledCodeTests.ModelsOf(CompiledCodeSupport.Samples(optimized), Samples.TrimEnd('.')).Methods, static m => Assert.True(m.Model.Method.Name == "Five" || Meets(m.Model), m.Name));

    [Theory]
    [InlineData("EachWithAnotherException", "a method with more than 5000 parts on all its ways")]
    [InlineData("CallsItselfAfterThem", "a method that calls itself in a loop or after one")]
    public void What_would_be_followed_too_often_or_calls_itself_after_loops_is_refused(string method, string construct)
        => Assert.All((bool[])[true, false], optimized => Assert.Equal(construct,
            Assert.Throws<NotModeledException>(() => CompiledCodeTests.ModelsOf(CompiledCodeSupport.Samples(optimized), "Diesis.Samples.RefusedLoopNests." + method)).Construct));

    /// <summary>All samples once more with ways that meet from the start: the kernel takes each model, it gives what .NET gives, and nothing else is refused.</summary>
    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void Where_ways_meet_the_model_gives_the_same(bool optimized)
    {
        string path = CompiledCodeSupport.Samples(optimized);
        var context = new System.Runtime.Loader.AssemblyLoadContext("samples", isCollectible: true);
        Assembly loaded = context.LoadFromAssemblyPath(path);
        var random = new Random(5);
        var wrong = new List<string>();
        var all = new CodeModels();
        int compared = 0;
        using (CodeLibrary library = CodeLibrary.Beside(path), asBefore = CodeLibrary.Beside(path))
        {
            library.RoundsMeet = true;
            // Opened once each: the types of a file that is opened again are others.
            CodeAssembly samples = library.Open(path), samplesBefore = asBefore.Open(path);
            foreach (string type in samples.Metadata.TypeDefinitions.Select(h => samples.NameOf(h)).Distinct())
            {
                if (!type.StartsWith("Diesis.Samples.", StringComparison.Ordinal)) continue;
                var plain = CodeModels.Find(samplesBefore, type).ToDictionary(static m => m.Handle);
                foreach (CilMethod method in CodeModels.Find(samples, type))
                {
                    var models = new CodeModels();
                    string? refused = Refusal(models, method), before = Refusal(new CodeModels(), plain[method.Handle]);
                    // Where static constructors need each other in a circle, the reason depends on where the circle was entered.
                    bool isCircle = refused is not null && before is not null && refused.Contains("calls itself", StringComparison.Ordinal) && before.Contains("needs its own type", StringComparison.Ordinal);
                    if (refused != before && !isCircle) wrong.Add($"{method.Display}: {before ?? "a model"} before, {refused ?? "a model"} now");
                    if (refused is not null || !Meets(models.Methods[^1].Model)) continue;
                    all.AddWithCondition(method);
                    MethodModel model = models.Methods[^1].Model;
                    MethodBase compiled = CompiledCodeSupport.Loaded(loaded, method);
                    if (compiled.GetParameters().Any(static p => p.ParameterType.IsByRefLike)) continue;
                    compared++;
                    var runner = new ModelRunner(models);
                    foreach (object?[] input in CompiledCodeSupport.Inputs(CompiledCodeSupport.LeavesOf(model, compiled), random, 200))
                    {
                        string call = $"{method.Display} on ({string.Join(", ", input)})";
                        (ModelValue[] given, ModelValue? result, string? exception) = CompiledCodeSupport.RunCompiled(model, compiled, input, place => wrong.Add($"{call} changes {place}"));
                        if (!runner.Agrees(model, given, result, exception, out string ends)) wrong.Add($"{call}: the model {ends}, the method {exception}");
                    }
                }
            }
        }
        context.Unload();
        Assert.True(wrong.Count == 0, $"{wrong.Count}: {string.Join("\n", wrong.Take(8))}");
        Assert.True(compared > 15, $"only {compared} methods");
        CompiledCodeSupport.WithExport(CompiledCodeSupport.LibraryExport, export =>
        {
            KernelTerms terms = CompiledCodeSupport.WithLoopsOfAtMost(3000, export.File, export.Checker);
            CompiledCodeSupport.Declare(all.Structures, terms, export.File, export.Checker);
            foreach (LeanDefinition model in all.Definitions)
                export.Checker.AddDeclaration(ConstantKind.Definition, terms.Name(model.Name), [], terms.Of(model.Type), terms.Of(model.Value));
        });
    }

    private static string? Refusal(CodeModels models, CilMethod method)
    {
        try
        {
            models.AddWithCondition(method);
            return null;
        }
        catch (NotModeledException problem)
        {
            return problem.Construct;
        }
    }

    private static MethodModel Model(bool optimized, string method) => CompiledCodeTests.ModelsOf(CompiledCodeSupport.Samples(optimized), Samples + method).Methods.Single().Model;

    private static bool Meets(MethodModel model)
    {
        var open = new Stack<StepPlace>([model.Root]);
        while (open.TryPop(out StepPlace? place))
        {
            if (!place.IsWritten) continue;
            if (place.Step is JoinStep { IsForRounds: true }) return true;
            foreach (StepPlace next in place.Step.Places) open.Push(next);
            if (place.Step is LoopStep loop) open.Push(loop.Round);
        }
        return false;
    }
}
