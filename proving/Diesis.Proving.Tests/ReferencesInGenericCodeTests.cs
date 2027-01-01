// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Reflection;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary><c>ref</c>, <c>in</c> and <c>out</c> of a type parameter. What generic code reads there is a number, a struct or a reference to an object, and only the last one gives an object a second name.</summary>
public sealed class ReferencesInGenericCodeTests
{
    private const string Samples = "Diesis.Samples.";

    [Theory]
    [InlineData("ReadTwice")]
    [InlineData("ReadOnlyTwice")]
    [InlineData("ReadAndWritten")]
    [InlineData("Copied")]
    [InlineData("OnlyCopied")]
    [InlineData("Assigned")]
    [InlineData("GivenOut")]
    [InlineData("Swapped")]
    [InlineData("Exchanged")]
    [InlineData("ReadARow")]
    [InlineData("ReadAList")]
    [InlineData("ReadOfAField")]
    public void A_reference_to_an_object_that_can_change_is_refused_by_name(string method)
        => Assert.All(Refusals(method), static refused => Assert.Equal("a reference to a reference", refused));

    /// <summary>There is no model of these either. Why is not the same for each.</summary>
    [Theory]
    [InlineData("CalledThere")]
    [InlineData("ReadOfAVariable")]
    [InlineData("ReadOfANewOne")]
    [InlineData("FirstOfASpan")]
    public void What_else_would_give_an_object_a_second_name_has_no_model(string method) => Assert.Equal(2, Refusals(method).Count);

    [Theory]
    [InlineData("Number")]
    [InlineData("Numbers")]
    [InlineData("AStruct")]
    [InlineData("ARecord")]
    [InlineData("GivenOut")]
    [InlineData("FirstOfASpan")]
    public void Of_everything_else_the_model_gives_what_the_method_gives(string name)
    {
        foreach (bool optimized in (bool[])[true, false])
        {
            string path = CompiledCodeSupport.Samples(optimized);
            using var library = CodeLibrary.Beside(path);
            var context = LoadedCopies.New("references");
            CilMethod method = Assert.Single(CodeModels.Find(library.Open(path), Samples + "KnownReferences." + name));
            var models = new CodeModels();
            models.AddWithCondition(method);
            MethodModel model = CodeModels.ModelOf(method);
            MethodBase compiled = CompiledCodeSupport.Loaded(context.LoadFromAssemblyPath(path), method);
            var runner = new ModelRunner(models);
            foreach (object?[] input in CompiledCodeSupport.Inputs(CompiledCodeSupport.LeavesOf(model, compiled), new Random(4), 60))
            {
                string call = $"{method.Display} on ({string.Join(", ", input)})";
                (ModelValue[] given, ModelValue? result, string? exception) = CompiledCodeSupport.RunCompiled(model, compiled, input, place => Assert.Fail($"{call} changes {place}"));
                Assert.True(runner.Agrees(model, given, result, exception, out string ends), $"{call}: the model {ends}");
            }
        }
    }

    private static List<string> Refusals(string name)
    {
        var refused = new List<string>();
        foreach (bool optimized in (bool[])[true, false])
        {
            string path = CompiledCodeSupport.Samples(optimized);
            using var library = CodeLibrary.Beside(path);
            CilMethod method = Assert.Single(CodeModels.Find(library.Open(path), Samples + "RefusedReferences." + name));
            refused.Add(Assert.Throws<NotModeledException>(() => new CodeModels().AddWithCondition(method)).Construct);
        }
        return refused;
    }
}
