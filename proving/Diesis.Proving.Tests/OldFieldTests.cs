// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection.Metadata;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>Which fields of code without <c>#nullable</c> may be null. All may, but those of which the code of their assembly shows that they never are.</summary>
public class OldFieldTests
{
    /// <summary>The names of the fields say it. Debug and Release builds of one source have to say the same, or a proof about the one would not hold for the other.</summary>
    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void The_code_of_an_assembly_shows_which_fields_are_null(bool optimized)
    {
        using CodeLibrary library = CodeLibrary.Beside(CompiledCodeSupport.Samples(optimized));
        CodeAssembly samples = library.Open(CompiledCodeSupport.Samples(optimized));
        MetadataReader metadata = samples.Metadata;
        var wrong = new List<string>();
        int found = 0, there = 0;
        foreach (TypeDefinitionHandle type in metadata.TypeDefinitions.Where(t => samples.NameOf(t).StartsWith("Diesis.Samples.OldFields.", StringComparison.Ordinal)))
        {
            foreach (FieldDefinitionHandle field in metadata.GetTypeDefinition(type).GetFields())
            {
                string name = CodeTypes.NameOf(metadata.GetString(metadata.GetFieldDefinition(field).Name)).TrimStart('_');
                bool? expected = name.Equals("IsNull", StringComparison.OrdinalIgnoreCase) || name == "isNullToo" ? true : name.Equals("IsThere", StringComparison.OrdinalIgnoreCase) || name is "isThereToo" or "IsThereForAll" ? false : null;
                if (expected is not { } isNull || samples.NameOf(type).EndsWith(".NumbersOnly", StringComparison.Ordinal)) continue;
                if (isNull) found++;
                else there++;
                if (samples.NullMarkOf(field) != (isNull ? 2 : 0)) wrong.Add($"{samples.NameOf(type)}.{name}: {samples.NullMarkOf(field)}");
            }
        }
        Assert.Empty(wrong);
        Assert.Equal((71, 47), (found, there));
    }

    /// <summary>The same for the parameters of such code, of which a model has a case for null when the code asks about them.</summary>
    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void A_method_shows_about_which_parameters_it_asks(bool optimized)
    {
        using CodeLibrary library = CodeLibrary.Beside(CompiledCodeSupport.Samples(optimized));
        CodeAssembly samples = library.Open(CompiledCodeSupport.Samples(optimized));
        MetadataReader metadata = samples.Metadata;
        var wrong = new List<string>();
        int asked = 0, taken = 0;
        foreach (MethodDefinitionHandle handle in metadata.MethodDefinitions)
        {
            MethodDefinition method = metadata.GetMethodDefinition(handle);
            if (samples.NameOf(method.GetDeclaringType()) is not ("Diesis.Samples.OldParameters.Questions" or "Diesis.Samples.OldParameters.MoreQuestions" or "Diesis.Samples.OldParameters.Kept")) continue;
            bool isStatic = (method.Attributes & System.Reflection.MethodAttributes.Static) != 0;
            foreach (Parameter parameter in method.GetParameters().Select(metadata.GetParameter).Where(static p => p.SequenceNumber > 0))
            {
                string name = metadata.GetString(parameter.Name);
                bool? expected = name.StartsWith("asked", StringComparison.Ordinal) ? true : name == "taken" ? false : null;
                if (expected is not { } isAsked) continue;
                if (isAsked) asked++;
                else taken++;
                if (samples.Nulls.Asks(handle, parameter.SequenceNumber - (isStatic ? 1 : 0)) != isAsked) wrong.Add($"{metadata.GetString(method.Name)}({name})");
            }
        }
        Assert.Empty(wrong);
        Assert.Equal((29, 11), (asked, taken));
    }

    /// <summary>The case for null stands in the model, and only where the code asks.</summary>
    [Theory]
    [InlineData("Length", "(asked : Option (Array (BitVec 32)))", "if asked.isNone then 4294967295#32")]
    [InlineData("CheckedByHand", "(asked : Option (Array (BitVec 32)))", "if asked.isNone then .throws .argument")]
    [InlineData("ByAnotherTwice", "(taken : Array (BitVec 32)) (asked : Option (Array (BitVec 32)))", "ByAnother asked")]
    [InlineData("Only", "(taken : Array (BitVec 32))", ".value (BitVec.ofNat 32 taken.size)")]
    [InlineData("AfterUse", "(taken : Array (BitVec 32))", ".value (BitVec.ofNat 32 taken.size)")]
    public void A_model_has_the_case_about_which_the_code_asks(string method, string parameters, string contains)
    {
        foreach (bool optimized in (bool[])[true, false])
        {
            string text = CompiledCodeTests.ModelsOf(CompiledCodeSupport.Samples(optimized), "Diesis.Samples.OldParameters.Questions." + method).Definitions[^1].Write();
            Assert.Contains($"Questions.{method} {parameters} :", text, StringComparison.Ordinal);
            Assert.Contains(contains, text, StringComparison.Ordinal);
        }
    }
}
