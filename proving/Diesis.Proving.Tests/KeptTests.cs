// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using System.Threading.Tasks;
using Xunit;
using Xunit.Abstractions;

namespace Diesis.Proving.Tests;

/// <summary>
/// An object that keeps an array that it is given has it together with whoever gave it. <c>samples/Diesis.Samples.Ways</c> has a method for each origin of an array, each way in which an object can keep it,
/// and each use of the two. A model says the same as .NET, or there is none.
/// </summary>
public sealed class KeptTests(ITestOutputHelper output)
{
    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void An_array_that_an_object_keeps_is_one_with_the_array_that_was_given(bool optimized)
    {
        string path = Path.Combine(Path.GetDirectoryName(CompiledCodeSupport.Samples(optimized))!, "Diesis.Samples.Ways.dll");
        var context = new System.Runtime.Loader.AssemblyLoadContext("kept", isCollectible: true);
        Assembly loaded = context.LoadFromAssemblyPath(path);
        var wrong = new List<string>();
        var modeled = new List<string>();
        var refused = new List<string>();
        int methods = 0, runs = 0;
        Type[] types = [.. loaded.GetTypes().Where(static t => t.Namespace == "Diesis.Samples.Ways" && (t.Name.StartsWith("Kept", StringComparison.Ordinal) || (t.Name.Contains("Bag", StringComparison.Ordinal) && !t.IsNested)))];
        // Without a limit, .NET adds threads as long as the first ones are at work, and each of them holds a library of its own.
        Parallel.ForEach(types, new ParallelOptions { MaxDegreeOfParallelism = Math.Max(2, Environment.ProcessorCount) }, type =>
        {
            using CodeLibrary library = CodeLibrary.Beside(path);
            CodeAssembly samples = library.Open(path);
            foreach (CilMethod method in CilMethod.OfType(samples, samples.Metadata.TypeDefinitions.Single(t => samples.NameOf(t) == type.FullName)).Where(static m => !m.IsMadeByCompiler))
            {
                string name = $"{(type.Name.StartsWith("Kept", StringComparison.Ordinal) ? type.Name["Kept".Length..] : type.Name)}.{method.Name}";
                (int ran, string? problem, string? construct) = Try(loaded, samples, method);
                lock (wrong)
                {
                    methods++;
                    runs += ran;
                    if (construct is not null) refused.Add($"{name}: {construct}");
                    else modeled.Add(name);
                    if (problem is not null) wrong.Add($"{name}: {problem}");
                }
            }
        });
        context.Unload();
        output.WriteLine($"{methods} methods, {modeled.Count} with a model, {runs} runs, {wrong.Count} wrong");
        foreach (IGrouping<string, string> why in refused.GroupBy(static r => r[(r.IndexOf(": ", StringComparison.Ordinal) + 2)..]).OrderByDescending(static g => g.Count())) output.WriteLine($"  refused {why.Count()} {why.Key}");
        foreach (IGrouping<string, string> of in modeled.GroupBy(static m => m.Split('.')[0]).OrderBy(static g => g.Key, StringComparer.Ordinal)) output.WriteLine($"  {of.Key}: {string.Join(' ', of.Select(static m => m.Split('.')[1]))}");
        Assert.True(wrong.Count == 0, $"{wrong.Count} wrong of {modeled.Count} models:\n{string.Join("\n", wrong.Order(StringComparer.Ordinal).Take(60))}");
        Assert.True(methods >= 4000 && modeled.Count >= 1, $"{modeled.Count} models of {methods} methods");
    }

    private static (int Runs, string? Problem, string? Refused) Try(Assembly loaded, CodeAssembly samples, CilMethod method)
    {
        var models = new CodeModels();
        bool hasCondition = false;
        try
        {
            try
            {
                models.Add(method);
            }
            catch (NotModeledException)
            {
                // With a condition, it says nothing about a call that has one object in two places.
                models = new CodeModels();
                models.AddWithCondition(method);
                hasCondition = true;
            }
        }
        catch (NotModeledException problem)
        {
            return (0, null, problem.Construct);
        }

        MethodModel model = models.Methods.Select(static m => m.Model).Single(m => m.Method.Display == method.Display);
        MethodBase compiled = CompiledCodeSupport.Loaded(loaded, method);
        var runner = new ModelRunner(models);
        var sharing = new SameObjects(new Random(3), f => CompiledCodeSupport.MayBeWrittenByReference(samples, (FieldDefinitionHandle)MetadataTokens.EntityHandle(f.MetadataToken)),
            f => samples.OwnFields.IsOwn((FieldDefinitionHandle)MetadataTokens.EntityHandle(f.MetadataToken)));
        string? wrong = null;
        int runs = 0;
        foreach (object?[] input in CompiledCodeSupport.Inputs(CompiledCodeSupport.LeavesOf(model, compiled), new Random(8), 60))
            foreach (SameObjects? places in hasCondition ? [null] : (SameObjects?[])[null, sharing])
            {
                string call = $"on ({string.Join(", ", input.Select(static i => i is int[] all ? $"[{string.Join(' ', all)}]" : i?.ToString() ?? "null"))}){(places is null ? "" : " with one object in two places")}";
                (ModelValue[] given, ModelValue? result, string? exception) = CompiledCodeSupport.RunCompiled(model, compiled, input, place => wrong ??= $"{call} changes {place}", places);
                if (places is { HasShared: false }) continue;
                runs++;
                if (places?.FieldIsAlso(model) is { } two) wrong ??= $"{call} leaves one array in {two}";
                if (places?.ResultIsAlso is { } also && !model.GivesOwn) wrong ??= $"{call} gives back what is in {also}";
                if (!runner.Agrees(model, given, result, exception, out string ends)) wrong ??= $"{call}: the model {ends}, the method {exception ?? "does not"}";
            }
        return (runs, wrong, null);
    }
}
