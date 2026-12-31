// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>
/// Two parameters, or a parameter and a field, may be one object. A model says nothing about that or has a condition, so each model without a condition is compared with .NET for such calls, too.
/// </summary>
public sealed class SameObjectTests
{
    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void A_model_without_a_condition_is_right_when_two_references_are_to_one_object(bool optimized)
    {
        string path = CompiledCodeSupport.Samples(optimized);
        var context = new System.Runtime.Loader.AssemblyLoadContext("samples", isCollectible: true);
        Assembly loaded = context.LoadFromAssemblyPath(path);
        using CodeLibrary library = CodeLibrary.Beside(path);
        CodeAssembly samples = library.Open(path);
        var random = new Random(3);
        var wrong = new List<string>();
        int runs = 0, methods = 0;
        foreach (CilMethod method in samples.Metadata.TypeDefinitions.Where(t => !samples.IsMadeByCompiler(t)).SelectMany(t => CilMethod.OfType(samples, t)).Where(static m => m.Name != ".cctor" && !m.IsMadeByCompiler))
        {
            var models = new CodeModels();
            MethodModel model;
            try
            {
                models.Add(method);
                model = models.Methods.Select(static m => m.Model).Single(m => m.Method.Display == method.Display);
            }
            catch (NotModeledException)
            {
                continue;
            }
            MethodBase compiled = CompiledCodeSupport.Loaded(loaded, model.Method);
            // There is no object of such a class. What its methods do is compared on objects of the classes below.
            if (compiled.GetParameters().Select(static p => p.ParameterType).Append(compiled.IsStatic ? typeof(object) : compiled.DeclaringType!).Any(static t => t is { IsClass: true, IsAbstract: true })) continue;
            ModelRunner? runner = null;
            int shared = 0, tried = 0;
            var sharing = new SameObjects(random, f => f.Module.Assembly == loaded && CompiledCodeSupport.MayBeWrittenByReference(samples, (FieldDefinitionHandle)MetadataTokens.EntityHandle(f.MetadataToken)),
                f => f.Module.Assembly == loaded && samples.OwnFields.IsOwn((FieldDefinitionHandle)MetadataTokens.EntityHandle(f.MetadataToken)));
            foreach (object?[] input in CompiledCodeSupport.Inputs(CompiledCodeSupport.LeavesOf(model, compiled), random, 100))
            {
                string call = $"{method.Display} on ({string.Join(", ", input)})";
                (ModelValue[] given, ModelValue? result, string? exception) = CompiledCodeSupport.RunCompiled(model, compiled, input, place => wrong.Add($"{call} changes {place}"), sharing);
                if (sharing.HasShared) shared++;
                else if (++tried == 50 && shared == 0) break;
                else continue;
                if (sharing.FieldIsAlso(model) is { } two) wrong.Add($"{call} leaves one object in {two}, and the model says nothing about it");
                if (sharing.ResultIsAlso is { } also && !model.GivesOwn) wrong.Add($"{call} gives back what is in {also}, and the model says nothing about it");
                if (!(runner ??= new ModelRunner(models)).Agrees(model, given, result, exception, out string ends)) wrong.Add($"{call}: the model {ends}, the method {exception ?? "does not"}");
            }
            runs += shared;
            if (shared > 0) methods++;
        }
        context.Unload();
        Assert.True(wrong.Count == 0, $"{wrong.Count} of {runs} in {methods} methods: {string.Join("\n", wrong.DistinctBy(static w => w[..w.IndexOf(" on (", StringComparison.Ordinal)]).Take(20))}");
        Assert.True(runs > 5000, $"only {runs} runs of {methods} methods");
    }
}
