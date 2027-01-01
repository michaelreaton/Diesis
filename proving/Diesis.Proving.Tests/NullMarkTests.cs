// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using System.Reflection.Metadata;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>
/// Where C# lets null into a field, a model has null there, or there is none. The samples have each way to say so, and make an object with null wherever C# does not warn.
/// </summary>
public class NullMarkTests
{
    /// <summary>C# allows null in a constructor for this one, and writes nothing about it into the compiled file.</summary>
    private const string LeavesNoTrace = "AllowNullWithoutASetter";

    /// <summary>Those in which null can never be without a warning of C#. A question about them has its answer, and their fields are no <c>Option</c>.</summary>
    private static readonly string[] NeverNull =
    [
        "Plain", "PlainProperty", "GetterThatCounts", "GetterWithoutAQuestion", "Object", "ObjectProperty", "FilledByAMethod", "RequiredIsPromised", "Inside", "SetterThatPutsOneOfTwo", "SetterThatThrows",
        "SetterThatAsksANumber",
    ];

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void Each_way_to_allow_null_in_a_field_is_as_in_NET(bool optimized)
    {
        string path = CompiledCodeSupport.Samples(optimized);
        var context = LoadedCopies.New("marks");
        Assembly loaded = context.LoadFromAssemblyPath(path);
        using CodeLibrary library = CodeLibrary.Beside(path);
        CodeAssembly samples = library.Open(path);
        var random = new Random(5);
        List<string> wrong = [], refused = [];
        var never = new HashSet<string>();
        int withNull = 0;
        MetadataReader metadata = samples.Metadata;
        foreach (TypeDefinitionHandle type in metadata.TypeDefinitions.Where(t => samples.NameOf(t).StartsWith("Diesis.Samples.NullMarks.", StringComparison.Ordinal)))
        {
            string name = metadata.GetString(metadata.GetTypeDefinition(type).Name);
            object? holder = loaded.GetType("Diesis.Samples." + samples.NameOf(type)["Diesis.Samples.".Length..].Replace('.', '+'))?.GetMethod("Null", BindingFlags.Static | BindingFlags.Public)?.Invoke(null, null);
            foreach (CilMethod method in CilMethod.OfType(samples, type).Where(m => m is { IsStatic: true, IsMadeByCompiler: false, Parameters.Count: > 0, Name: not ".cctor" } || (m is { IsStatic: true, IsOpen: false } && name == "Answers")))
            {
                bool isAnswer = name == "Answers";
                var models = new CodeModels();
                try
                {
                    models.AddWithCondition(method);
                }
                catch (NotModeledException problem)
                {
                    refused.Add($"{name}.{method.Name}: {problem.Construct}");
                    continue;
                }
                MethodModel model = models.Methods.Select(static m => m.Model).Single(m => m.Method.Display == method.Display);
                MethodBase compiled = CompiledCodeSupport.Loaded(loaded, method);
                bool hasNull = !isAnswer && model.Parameters[0].Type is var given && given.Parts.Any(static p => p.Type.IsOptional && p.Name.StartsWith("item", StringComparison.OrdinalIgnoreCase));
                if (holder is not null && !hasNull && !isAnswer && name != LeavesNoTrace) wrong.Add($"{name}.{method.Name} gives {compiled.Invoke(null, [holder])} for an object with null, and the model has none");
                if (holder is null && !hasNull && !isAnswer) never.Add(name);
                if (hasNull) withNull++;
                var runner = new ModelRunner(models);
                foreach (object?[] input in CompiledCodeSupport.Inputs(CompiledCodeSupport.LeavesOf(model, compiled), random, 60))
                {
                    string call = $"{name}.{method.Name} on ({string.Join(", ", input)})";
                    (ModelValue[] values, ModelValue? result, string? exception) = CompiledCodeSupport.RunCompiled(model, compiled, input, place => wrong.Add($"{call} changes {place}"));
                    if (!runner.Agrees(model, values, result, exception, out string ends)) wrong.Add($"{call}: the model {ends}, the method {exception ?? "does not"}");
                }
            }
        }
        Assert.True(wrong.Count == 0, $"{wrong.Count} wrong: {string.Join("\n", wrong)}");
        Assert.Equal(NeverNull.Order(StringComparer.Ordinal), never.Order(StringComparer.Ordinal));
        Assert.True(withNull >= 49, $"{withNull} have a model with null\nrefused: {string.Join("\n", refused)}");
    }

    /// <summary>
    /// The assemblies of .NET have marks only for what others can see, and a mark for the rest of a type that says so. What is private in it may be null, and nothing says so there.
    /// </summary>
    [Theory]
    [InlineData("System.Linq", "System.Linq.Lookup`2", "_lastGrouping")]
    [InlineData("System.Private.CoreLib", "System.Threading.CancellationTokenSource", "_registrations")]
    public void A_private_field_of_NET_is_not_thought_to_be_never_null(string assembly, string type, string field)
    {
        using CodeLibrary library = CodeLibrary.Beside(CompiledCodeSupport.Samples(true));
        CodeAssembly from = library.Load(assembly);
        Assert.True(from.TryFindType(type, out TypeDefinitionHandle found));
        FieldDefinitionHandle asked = from.Metadata.GetTypeDefinition(found).GetFields().Single(f => from.Metadata.GetString(from.Metadata.GetFieldDefinition(f).Name) == field);
        Assert.NotEqual(1, from.NullMarkOf(asked));
    }
}
