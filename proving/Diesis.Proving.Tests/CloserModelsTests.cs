// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>Models for a certain use of a method, in which it is known what comes to its calls.</summary>
public sealed class CloserModelsTests : IDisposable
{
    private readonly Assembly _loaded = typeof(CloserModelsSamples).Assembly;
    private readonly CodeLibrary _library = CodeLibrary.Beside(typeof(CloserModelsSamples).Assembly.Location, Path.GetDirectoryName(typeof(object).Assembly.Location));
    private readonly CodeAssembly _assembly;

    public CloserModelsTests() => _assembly = _library.Open(_loaded.Location);

    public void Dispose() => _library.Dispose();

    private static readonly string[] s_names = [.. typeof(CloserModelsSamples).GetMethods(BindingFlags.Static | BindingFlags.Public | BindingFlags.DeclaredOnly).Select(static m => m.Name)];

    public static TheoryData<string> Names => [.. s_names];

    private CilMethod MethodOf(string name) => MethodOf(typeof(CloserModelsSamples), name);

    private CilMethod MethodOf(Type type, string name) => new(_assembly, (MethodDefinitionHandle)MetadataTokens.EntityHandle(type.GetMethod(name)!.MetadataToken));

    private static CilMethod[] ClosersIn(CilMethod method) => [.. CodeModels.InMemoryWithCallees(method).SelectMany(static g => g).Where(static m => m.Arrivals is { IsOfUser: false })];

    [Theory, MemberData(nameof(Names))]
    public void What_a_method_hands_over_is_asked_for_where_it_comes_to_a_call(string name)
    {
        CilMethod method = MethodOf(name), closest = CodeModels.Closest(method);
        // The other method does not know it by itself.
        Assert.Contains(WhoDecides.Of(method), static c => c.Who == Decider.Code);
        Assert.All(WhoDecides.Of(closest), static c => Assert.True(c.Who == Decider.Nobody, $"{c.Who}: {c.Call.Unknown} <- {c.Why}"));
        Assert.NotEmpty(ClosersIn(closest));
    }

    [Theory, MemberData(nameof(Names))]
    public void A_closer_model_does_what_the_method_does(string name)
    {
        MemoryCheck check = new MemoryRuns(_library, _loaded) { AsksWhoDecides = true }.Check(CodeModels.Closest(MethodOf(name)), 60, new RealInputs(new Random(7), _loaded));
        Assert.Null(check.Difference);
        Assert.Equal((0, 0), (check.Lost, check.NotRun));
    }

    [Fact]
    public void Two_methods_with_the_same_use_have_one_closer_model_and_others_have_another_one()
    {
        CilMethod longest = CodeModels.Closest(MethodOf(nameof(CloserModelsSamples.Longest))), length = CodeModels.Closest(MethodOf(nameof(CloserModelsSamples.LengthOfLongest))), shortest = CodeModels.Closest(MethodOf(nameof(CloserModelsSamples.Shortest)));
        CilMethod largest = Assert.Single(ClosersIn(longest));
        Assert.Equal(largest, Assert.Single(ClosersIn(length)));
        Assert.DoesNotContain(largest, ClosersIn(shortest));
        Assert.NotEqual(largest, largest.With(null));
    }

    [Fact]
    public void Each_model_in_a_file_has_a_name_of_its_own_and_the_user_has_the_usual_one()
    {
        var models = new CodeModels();
        foreach (string name in s_names) Assert.StartsWith(LeanNames.Of(MethodOf(name)) + ".inMemory", models.AddInMemory(MethodOf(name)), StringComparison.Ordinal);
        string[] names = [.. models.Definitions.Select(static d => d.Name)];
        Assert.Equal(names.Distinct(), names);
        Assert.Contains(names, static n => n.Contains("Largest", StringComparison.Ordinal) && n.Contains("_used_", StringComparison.Ordinal));
    }

    [Fact]
    public void A_method_that_is_given_everything_from_outside_has_no_other_model()
    {
        CilMethod largest = AnyClass.Of(MethodOf(typeof(CloserModelsReceivers), nameof(CloserModelsReceivers.Largest)), [null]);
        Assert.Same(largest, CodeModels.Closest(largest));
        // A class that is private elsewhere, or that the compiler has written, is not asked for there. It would say no more than that the object is unknown.
        Assert.All(CodeModels.InMemoryCallsOf(CodeModels.InMemoryOf(largest)), static c => Assert.DoesNotContain(c.Asked?.Classes ?? [], static t => t.Text.Contains("ByLength", StringComparison.Ordinal)));
        Assert.All(CodeModels.InMemoryCallsOf(CodeModels.InMemoryOf(MethodOf(typeof(CloserModelsReceivers), nameof(CloserModelsReceivers.Count)))), static c => Assert.Empty(c.Asked?.Codes ?? []));
    }

    /// <summary>What .NET says of each type that it has itself.</summary>
    [Fact]
    public void An_array_can_be_what_dotnet_says_and_nothing_else()
    {
        var world = new RealMemory(_library, _loaded);
        Type[] elements = [typeof(int), typeof(uint), typeof(byte), typeof(string), typeof(object), typeof(DayOfWeek), typeof(List<int>), typeof(int[])];
        Type[] all = [.. typeof(object).Assembly.GetExportedTypes().Where(static t => (t.IsClass || t.IsInterface) && !t.IsPointer)];
        Type[] above = [.. all.Where(static t => !t.IsGenericTypeDefinition), .. all.Where(static t => t.IsGenericTypeDefinition && t.GetGenericArguments() is [var one] && one.GetGenericParameterConstraints().Length == 0
            && (one.GenericParameterAttributes & GenericParameterAttributes.SpecialConstraintMask) == 0).SelectMany(t => elements.Select(e => t.MakeGenericType(e)))];
        int can = 0, cannot = 0;
        foreach (Type array in elements.Select(static e => e.MakeArrayType()))
        {
            foreach (Type one in above)
            {
                bool may = MemoryTranslator.MayBeBelow(world.TypeOf(array), world.TypeOf(one));
                if (one.IsAssignableFrom(array))
                {
                    Assert.True(may, $"{array} is a {one}");
                    can++;
                }
                else if (!one.IsGenericType)
                {
                    Assert.False(may, $"{array} is no {one}");
                    cannot++;
                }
            }
        }
        // `object`, `Array` and seven interfaces or more for each.
        Assert.True(can > 9 * elements.Length && cannot > 500 * elements.Length, $"{can} and {cannot}");
    }
}
