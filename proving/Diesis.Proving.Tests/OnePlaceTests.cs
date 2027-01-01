// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>
/// What <c>ref</c>, <c>in</c> and <c>out</c> refer to and a field, an element or another variable can be one place. That holds for whatever stands there, also for a text and for an object that never changes.
/// </summary>
public sealed class OnePlaceTests
{
    private const string Samples = "Diesis.Samples.";

    /// <summary>Each type, each place where it can stand, and each way to write to the one name and look at the other.</summary>
    [Theory]
    [InlineData("Number", 14)]
    [InlineData("Truth", 14)]
    [InlineData("Text", 14)]
    [InlineData("TextOrNull", 14)]
    [InlineData("Settled", 14)]
    [InlineData("SettledOrNull", 1)]
    [InlineData("Pair", 14)]
    [InlineData("NumberOrNull", 14)]
    [InlineData("Decimal", 14)]
    [InlineData("Large", 14)]
    [InlineData("StructWithOne", 14)]
    [InlineData("Behind", 9)]
    public void One_place_with_two_names_needs_a_condition(string kind, int least)
    {
        foreach (bool optimized in (bool[])[true, false])
        {
            string path = CompiledCodeSupport.Samples(optimized);
            using var library = CodeLibrary.Beside(path);
            CodeAssembly samples = library.Open(path);
            var context = LoadedCopies.New("one-place");
            Assembly running = context.LoadFromAssemblyPath(path);
            CilMethod[] all = [.. samples.Metadata.TypeDefinitions.Where(t => samples.NameOf(t) == Samples + "PlaceFor" + kind).SelectMany(t => CilMethod.OfType(samples, t))];
            CilMethod[] asked = [.. all.Where(static m => m.Name.Contains("In", StringComparison.Ordinal) && !m.Name.EndsWith("Is", StringComparison.Ordinal))];
            Assert.Equal(33, asked.Length);
            var wrong = new List<string>();
            int conditions = 0;
            foreach (CilMethod method in asked)
            {
                // .NET sees the change when both are one place.
                Assert.Equal(true, CompiledCodeSupport.Loaded(running, all.Single(m => m.Name == method.Name + "Is")).Invoke(null, null));
                try
                {
                    if (CodeModels.ModelOf(method).Apart.Count > 0) conditions++;
                    else wrong.Add($"{method.Display} has a model without a condition");
                }
                catch (NotModeledException)
                {
                }
            }
            Assert.True(wrong.Count == 0, string.Join("\n", wrong));
            Assert.True(conditions >= least, $"{conditions} models with a condition");
        }
    }

    [Theory]
    [InlineData("ANumberAndRecords")]
    [InlineData("ATextAndRecords")]
    [InlineData("ARecordAndTexts")]
    [InlineData("InsideARecord")]
    [InlineData("ARecordAndARecord")]
    [InlineData("AKeyOfAMap")]
    [InlineData("OnlyLookedAt")]
    public void Where_no_place_can_have_both_names_there_is_no_condition(string method)
    {
        foreach (bool optimized in (bool[])[true, false])
        {
            string path = CompiledCodeSupport.Samples(optimized);
            using var library = CodeLibrary.Beside(path);
            Assert.Empty(CodeModels.ModelOf(Assert.Single(CodeModels.Find(library.Open(path), Samples + "PlacesApartAnyway." + method))).Apart);
        }
    }
}
