// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection.Metadata;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>Which fields of code without <c>#nullable</c> may be null, as the code of their assembly shows.</summary>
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
                bool? expected = name.Equals("IsNull", StringComparison.OrdinalIgnoreCase) ? true : name.StartsWith("IsThere", StringComparison.Ordinal) ? false : null;
                if (expected is not { } isNull || samples.NameOf(type).EndsWith(".NumbersOnly", StringComparison.Ordinal)) continue;
                if (isNull) found++;
                else there++;
                if (samples.NullMarkOf(field) != (isNull ? 2 : 0)) wrong.Add($"{samples.NameOf(type)}.{name}: {samples.NullMarkOf(field)}");
            }
        }
        Assert.Empty(wrong);
        Assert.Equal((27, 17), (found, there));
    }
}
