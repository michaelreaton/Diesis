// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Collections.Immutable;
using System.Linq;
using System.Reflection;
using System.Reflection.Metadata;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>
/// A part of an array must not leave a method inside of anything: in a model, who gets it has a copy, and would not see what is written to the array afterwards.
/// </summary>
public sealed class PartsInsideTests
{
    private const string Samples = "Diesis.Samples.", Construct = "a part of an array in something that is given back";
    private static readonly string[] Kinds = ["Changing", "Reading", "Copied", "PartsInPlaces"];

    /// <summary>Each thing that a part can be in, with each way to write to the array or to the part afterwards: there is no model, or it gives what .NET gives.</summary>
    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void What_is_written_to_an_array_is_seen_in_a_part_of_it_wherever_that_is(bool optimized)
    {
        string path = CompiledCodeSupport.Samples(optimized);
        var context = LoadedCopies.New("parts");
        Assembly loaded = context.LoadFromAssemblyPath(path);
        using CodeLibrary library = CodeLibrary.Beside(path);
        CodeAssembly samples = library.Open(path);
        var random = new Random(5);
        var wrong = new List<string>();
        var asked = new Dictionary<string, int>();
        var modeled = new Dictionary<string, HashSet<string>>();
        int refusedAsParts = 0;
        foreach (TypeDefinitionHandle type in samples.Metadata.TypeDefinitions)
        {
            string name = samples.NameOf(type);
            if (!name.StartsWith(Samples, StringComparison.Ordinal) || Kinds.FirstOrDefault(k => name.StartsWith(Samples + k, StringComparison.Ordinal)) is not { } kind) continue;
            foreach (CilMethod method in CilMethod.OfType(samples, type).Where(static m => m.IsStatic && m.Signature.ReturnType.Is(PrimitiveTypeCode.Int32)))
            {
                asked[kind] = asked.GetValueOrDefault(kind) + 1;
                var models = new CodeModels();
                try
                {
                    models.Add(method);
                }
                catch (NotModeledException problem)
                {
                    if (problem.Construct == Construct) refusedAsParts++;
                    continue;
                }
                if (!modeled.TryGetValue(kind, out HashSet<string>? names)) modeled.Add(kind, names = []);
                names.Add($"{name[Samples.Length..]}.{method.Name}");
                MethodModel model = models.Methods.Select(static m => m.Model).Single(m => m.Method.Display == method.Display);
                MethodBase compiled = CompiledCodeSupport.Loaded(loaded, model.Method);
                var runner = new ModelRunner(models);
                foreach (object?[] input in CompiledCodeSupport.Inputs(CompiledCodeSupport.LeavesOf(model, compiled), random, 30))
                {
                    string call = $"{method.Display} on ({string.Join(", ", input)})";
                    (ModelValue[] given, ModelValue? result, string? exception) = CompiledCodeSupport.RunCompiled(model, compiled, input, place => wrong.Add($"{call} changes {place}"));
                    if (!runner.Agrees(model, given, result, exception, out string ends)) wrong.Add($"{call}: the model {ends}, the method {exception ?? "does not"}");
                }
            }
        }
        Assert.True(wrong.Count == 0, $"{wrong.Count} wrong: {string.Join("\n", wrong.DistinctBy(static w => w[..w.IndexOf(" on (", StringComparison.Ordinal)]).Take(60))}");
        Assert.True(asked["Changing"] > 200 && asked["Reading"] > 200 && asked["Copied"] > 150, string.Join(", ", asked));
        Assert.True(refusedAsParts > 50, $"only {refusedAsParts} are refused for this reason");
        // Only a part is refused: an array of its own may be in all that a model speaks of, and a text never changes.
        foreach (string own in (string[])["CopiedAsItIs", "CopiedInAList", "CopiedInBraces", "CopiedInAListOfLists", "CopiedBehindAReadOnlyList"])
            foreach (string way in (string[])["TheCaller", "TheCallerOfAParameter", "AnotherMethod", "ReadElsewhere", "TheMethodItself", "ThroughTwoMethods", "InARound"])
                Assert.Contains($"{own}.{way}", modeled["Copied"]);
        Assert.Contains("PartsInPlaces.Text", modeled["PartsInPlaces"]);
    }

    [Theory]
    [InlineData("ChangingInAList.Put")]
    [InlineData("ChangingInAList.Into")]
    [InlineData("ReadingInAList.Put")]
    [InlineData("ReadingInAList.Into")]
    [InlineData("ReadingInAList.PutOfAMemory")]
    [InlineData("ReadingInAList.PutPartOfAPart")]
    [InlineData("ReadingInAListOfLists.Put")]
    [InlineData("ReadingBehindAReadOnlyList.Put")]
    [InlineData("ReadingBehindAnEnumerable.Put")]
    public void A_part_in_a_list_that_is_given_back_is_refused_by_name(string method)
    {
        foreach (bool optimized in (bool[])[true, false])
            Assert.Equal(Construct, Assert.Throws<NotModeledException>(() => CompiledCodeTests.ModelsOf(CompiledCodeSupport.Samples(optimized), Samples + method)).Construct);
    }

    /// <summary>The list and the array of a caller may belong together: a model must not say otherwise without a condition.</summary>
    [Fact]
    public void A_list_of_parts_and_an_array_that_a_method_is_given_may_belong_together()
    {
        foreach (bool optimized in (bool[])[true, false])
        {
            using CodeLibrary library = CodeLibrary.Beside(CompiledCodeSupport.Samples(optimized));
            CilMethod both = Assert.Single(CodeModels.Find(library.Open(CompiledCodeSupport.Samples(optimized)), Samples + "PartsInPlaces.GivenBoth"));
            Assert.Throws<NotModeledException>(() => new CodeModels().Add(both));
        }
    }

    /// <summary>
    /// No list of containers can be complete, so the rule has none. Every generic type of .NET is asked here, with a <c>Memory</c> for its type parameters: if it has a model at all with such an array in
    /// it, a part may be in it.
    /// </summary>
    [Fact]
    public void Every_generic_type_of_dotnet_that_has_a_model_can_have_a_part_in_it()
    {
        string path = CompiledCodeSupport.Samples(true);
        using CodeLibrary library = CodeLibrary.Beside(path);
        CodeAssembly samples = library.Open(path);
        CilType number = Resulting("Read"), changing = Resulting("Put");
        CilType part = changing.Arguments[0];
        ModelType[] arrays = [CodeTypes.Of(part)];
        Assert.Equal("System.Memory<byte>", part.Text);
        var found = new List<string>();
        var without = new List<string>();
        int types = 0;
        foreach (string file in (string[])["System.Private.CoreLib", "System.Collections", "System.Linq", "System.Collections.Concurrent", "System.Collections.Immutable"])
        {
            CodeAssembly assembly = library.Load(file);
            foreach (TypeDefinitionHandle handle in assembly.Metadata.TypeDefinitions)
            {
                TypeDefinition definition = assembly.Metadata.GetTypeDefinition(handle);
                int count = definition.GetGenericParameters().Count;
                if (count is 0 or > 8) continue;
                CilType declared = assembly.Types.GetTypeFromDefinition(assembly.Metadata, handle, (byte)(CodeTypes.IsStruct(assembly, handle) ? SignatureTypeKind.ValueType : SignatureTypeKind.Class));
                foreach (int numbers in Enumerable.Range(0, count))
                {
                    types++;
                    CilType closed = assembly.Types.GetGenericInstantiation(declared, [.. Enumerable.Range(0, count).Select(i => i < numbers ? number : part)]);
                    foreach (CilType asked in (CilType[])[closed, assembly.Types.GetSZArrayType(closed), samples.Types.GetGenericInstantiation(changing.Element!, [closed])])
                    {
                        ModelType model;
                        try
                        {
                            model = CodeTypes.Of(asked);
                        }
                        catch (NotModeledException)
                        {
                            continue;
                        }
                        if (!CodeTypes.Has(model, arrays[0])) continue;
                        found.Add(asked.Text);
                        if (!CodeTypes.MayHavePart(asked, arrays)) without.Add(asked.Text);
                    }
                }
            }
        }
        Assert.Empty(without);
        Assert.True(types > 500, $"only {types} types");
        foreach (string expected in (string[])["System.Collections.Generic.List", "System.Collections.Generic.Dictionary", "System.Collections.Generic.IEnumerable", "System.Collections.Generic.KeyValuePair", "System.Nullable", "System.ValueTuple"])
            Assert.Contains(found, f => f.StartsWith(expected + "<", StringComparison.Ordinal));

        CilType Resulting(string method) => Assert.Single(CilMethod.OfType(samples, TypeOf("ChangingInAList")), m => m.Name == method).Signature.ReturnType;

        TypeDefinitionHandle TypeOf(string name)
        {
            Assert.True(samples.TryFindType(Samples + name, out TypeDefinitionHandle type));
            return type;
        }
    }

    [Theory]
    [InlineData("CopiedInAList", false)]
    [InlineData("CopiedInAStruct", false)]
    [InlineData("CopiedInARecord", false)]
    [InlineData("CopiedInAMap", false)]
    [InlineData("ReadingInAStruct", true)]
    [InlineData("ReadingInARecord", true)]
    [InlineData("ReadingInAListOfStructs", true)]
    [InlineData("ReadingInAListOfAnObject", true)]
    [InlineData("ReadingInAnArray", true)]
    [InlineData("ReadingAsItIs", true)]
    [InlineData("ReadingPerhapsNull", true)]
    public void An_array_of_its_own_is_no_part(string type, bool may)
    {
        string path = CompiledCodeSupport.Samples(true);
        using CodeLibrary library = CodeLibrary.Beside(path);
        CodeAssembly samples = library.Open(path);
        CilType bytes = Assert.Single(CodeModels.Find(samples, Samples + "PartsInside.Change")).Signature.ParameterTypes[0];
        CilType given = Assert.Single(CodeModels.Find(samples, $"{Samples}{type}.Put")).Signature.ReturnType;
        Assert.Equal(may, CodeTypes.MayHavePart(given, [CodeTypes.Of(bytes)]));
    }
}
