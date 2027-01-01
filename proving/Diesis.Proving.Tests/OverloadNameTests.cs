// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Reflection.Metadata.Ecma335;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>Methods with one name whose parameters only differ in how they say where a number stands.</summary>
internal static unsafe class OverloadSamples
{
    public static int Next(ref int at, int by) => at += by;

    public static int Next(int* at, int by) => at is null ? 0 : *at - by;

    public static int Next(int** at, int by) => at is null ? 1 : Next(*at, by);

    public static int CallsAll(int n)
    {
        int* to = &n;
        return Next(ref n, 3) + (100 * Next(&n, 1)) + (10_000 * Next(&to, 2));
    }
}

/// <summary>Each method has a name of its own in Lean, so that a file can have the models of all of them.</summary>
public sealed class OverloadNameTests
{
    /// <summary>Only the two that would have one name say which of them has the reference. The others keep the name that they always had.</summary>
    [Fact]
    public void A_reference_and_a_pointer_make_two_names()
    {
        Assembly loaded = typeof(OverloadSamples).Assembly;
        using var library = CodeLibrary.Beside(loaded.Location, Path.GetDirectoryName(typeof(object).Assembly.Location));
        CodeAssembly assembly = library.Open(loaded.Location);
        MethodInfo[] methods = typeof(OverloadSamples).GetMethods(BindingFlags.Static | BindingFlags.Public | BindingFlags.DeclaredOnly);
        CilMethod[] compiled = [.. CilMethod.OfType(assembly, MetadataTokens.TypeDefinitionHandle(typeof(OverloadSamples).MetadataToken))];
        string[] names = [.. compiled.Select(LeanNames.Of)];
        const string type = "Compiled.Diesis.Proving.Tests.OverloadSamples.";
        Assert.Equal([type + "CallsAll", type + "Next_int___int", type + "Next_int_ptr_int_to_int", type + "Next_int_ref_int_to_int"], names.Order(StringComparer.Ordinal));
        Assert.All(names.Zip(compiled), one => Assert.Equal(one.Second, LeanNames.MethodsOf(assembly, one.First).Single()));

        MethodInfo caller = methods.Single(static m => m.Name == nameof(OverloadSamples.CallsAll));
        CilMethod called = compiled.Single(m => MetadataTokens.GetToken(m.Handle) == caller.MetadataToken);
        var models = new CodeModels();
        foreach (CilMethod method in compiled) models.AddInMemory(method);
        Assert.Equal(compiled.Length, models.Definitions.Select(static d => d.Name).Distinct().Count());
        var runs = new MemoryRuns(library, loaded);
        foreach (int n in new[] { 0, 5, -7 }) Assert.Equal(MemoryRunOutcome.Same, runs.CompareInPieces(CodeModels.InMemoryOf(called), new RealCall(caller), () => [n]).Outcome);
    }
}
