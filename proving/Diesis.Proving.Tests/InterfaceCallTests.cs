// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>
/// Which method fills a place in an interface, for each way in which a type can come to have one. The model takes the method that .NET runs, or there is none.
/// </summary>
public class InterfaceCallTests
{
    /// <summary>The samples that have a model: the method that runs is certain, and a derived class cannot have another one, or the model has the condition that the objects are of no derived class.</summary>
    private const string Modeled =
        "OfImplicit OfExplicit OfExplicitAndAlike OfForTwo OfOneForTwo OfBelowBoth OfImplicitStruct OfExplicitStruct OfChangingStruct OfInherits OfHidesForAnother OfHidesAndListsAgain "
        + "OfListsAgain OfExplicitAgain OfHidesByABelow OfOverrides OfOverridesAgain OfHidesSealed OfOverridesTheNewPlaceAndLists OfOverridesTheOther OfOverridesTheOtherAndLists OfTakesAlike "
        + "OfOverridesAlike OfForInt OfForAny OfForAnyByName OfForAnyAndInt OfForAnyAndIntWithLong OfOverridesGeneric OfGivesText OfGivesTextAndObject OfGivesObjectAndText "
        + "OfGivesObjectAboveTextAsObject OfGivesObjectTwice OfTakesTextAboveObjectAsText OfReplacesTheCode OfReplacesTheCodeBelow OfMakesOne OfMakesByName OfMakesStruct OfHashForAnother "
        + "OfOwnHash OfStructHash OfStructHidesHash OfEqualAndNot OfComparedAbove OfANumber OfTwoNumbers OfComparedNumbers OfNumberAbove DirectlyOfInherits OfHidesVirtual OfAboveBetween "
        + "OfOverridesTheNewPlace OfTakesAlikeVirtual OfHidesGeneric OfOwnEquals OfListsAnotherArgument OfInheritsHash OfHidesHash DirectlyOfOverrides DirectlyOfHidesVirtual DirectlyOfSquare";

    /// <summary>
    /// The samples without a model: a type is named that can have others below it, the code stands in the interface itself, a type stands for another
    /// one (<c>in</c> and <c>out</c>), or the method is one that every object has from .NET.
    /// </summary>
    private const string Refused =
        "OfOneThatIsNotSealed OfListsWithoutAMethod OfGivesTextAsObject OfGivesObjectAboveText OfTakesObjectAboveText OfTakesTextAboveObject OfGivesTextAboveObject OfLeavesTheCode "
        + "OfLeavesTheCodeAndLooksAlike OfLeavesTheCodeStruct OfTheCodeOfMakesOne OfHashForAnotherAsObject HashForAnotherIsNotThatOfTheObject StructHashIsNotThatOfTheObject OfSquare OfCircle "
        + "OfHasGenericMethod DirectlyThroughTheInterface";

    /// <summary>The same for methods that only the type arguments make alike.</summary>
    private const string ModeledAlike =
        "IntStructInt IntStructOfLong AnyStructAny AnyForIntAny IntClassInt AnyClassAny RightHas RightInt RightClassHas RightClassInt NotGenericHas "
        + "OfLists OfListsInt OfLeaf OfLeafOfOther OfLeafAlike";

    private const string RefusedAlike = "IntStructHas AnyStructHas AnyForIntHas IntClassHas AnyClassHas";

    [Theory]
    [InlineData("InterfaceCalls", Modeled, Refused, true)]
    [InlineData("InterfaceCalls", Modeled, Refused, false)]
    [InlineData("AlikeByArgument", ModeledAlike, RefusedAlike, true)]
    [InlineData("AlikeByArgument", ModeledAlike, RefusedAlike, false)]
    public void Each_way_to_fill_a_place_in_an_interface_is_as_in_NET(string of, string expected, string without, bool optimized)
    {
        string path = CompiledCodeSupport.Samples(optimized);
        var context = LoadedCopies.New("interfaces");
        Assembly loaded = context.LoadFromAssemblyPath(path);
        using CodeLibrary library = CodeLibrary.Beside(path);
        CodeAssembly samples = library.Open(path);
        var random = new Random(5);
        List<string> wrong = [], modeled = [], refused = [];
        Assert.True(samples.TryFindType("Diesis.Samples." + of, out System.Reflection.Metadata.TypeDefinitionHandle type));
        foreach (CilMethod method in CilMethod.OfType(samples, type).Where(m => (samples.Metadata.GetMethodDefinition(m.Handle).Attributes & MethodAttributes.Public) == MethodAttributes.Public))
        {
            var models = new CodeModels();
            try
            {
                models.AddWithCondition(method);
            }
            catch (NotModeledException problem)
            {
                Assert.True(problem.Construct.StartsWith("a call ", StringComparison.Ordinal) || problem.Construct.Contains("EqualityComparer", StringComparison.Ordinal), $"{method.Name}: {problem.Construct}");
                refused.Add(method.Name);
                continue;
            }
            modeled.Add(method.Name);
            MethodModel model = models.Methods.Select(static m => m.Model).Single(m => m.Method.Display == method.Display);
            MethodBase compiled = CompiledCodeSupport.Loaded(loaded, method);
            var runner = new ModelRunner(models);
            foreach (object?[] input in CompiledCodeSupport.Inputs(CompiledCodeSupport.LeavesOf(model, compiled), random, 100))
            {
                string call = $"{method.Name} on ({string.Join(", ", input)})";
                (ModelValue[] given, ModelValue? result, string? exception) = CompiledCodeSupport.RunCompiled(model, compiled, input, place => wrong.Add($"{call} changes {place}"));
                if (!runner.Agrees(model, given, result, exception, out string ends)) wrong.Add($"{call}: the model {ends}, the method {exception ?? "does not"}");
            }
        }
        Assert.True(wrong.Count == 0, $"{wrong.Count} wrong: {string.Join("\n", wrong.DistinctBy(static w => w[..w.IndexOf(" on (", StringComparison.Ordinal)]))}");
        Assert.Equal(expected.Split(' ').Order(StringComparer.Ordinal), modeled.Order(StringComparer.Ordinal));
        Assert.Equal(without.Split(' ').Order(StringComparer.Ordinal), refused.Order(StringComparer.Ordinal));
    }

    /// <summary>
    /// The runtime itself says which method fills each place of each type (<see cref="Type.GetInterfaceMap"/>). The search has the same one, or says that it does not know. There must be no difference: a model
    /// would be of the wrong method.
    /// </summary>
    [Theory]
    [InlineData("Diesis.Samples", 500)]
    [InlineData("System.Private.CoreLib", 15000)]
    [InlineData("System.Collections", 3000)]
    [InlineData("System.Linq", 1000)]
    [InlineData("System.Collections.Immutable", 3000)]
    [InlineData("System.Text.Json", 1000)]
    public void The_runtime_fills_each_place_with_the_same_method(string name, int atLeast)
    {
        string core = typeof(object).Assembly.Location, path = name == "Diesis.Samples" ? CompiledCodeSupport.Samples(true) : System.IO.Path.Combine(System.IO.Path.GetDirectoryName(core)!, name + ".dll");
        var context = LoadedCopies.New("places");
        Assembly loaded = name == "Diesis.Samples" ? context.LoadFromAssemblyPath(path) : Assembly.Load(name);
        using CodeLibrary library = CodeLibrary.Beside(path, System.IO.Path.GetDirectoryName(core));
        var types = new RuntimeTypes(library, library.Load(name), loaded);
        int same = 0;
        var wrong = new List<string>();
        foreach (Type type in types.All().Where(static t => !t.IsAbstract))
        {
            (CodeAssembly assembly, System.Reflection.Metadata.TypeDefinitionHandle definition, IReadOnlyList<CilType> arguments) = types.Read(type);
            foreach (InterfaceMapping map in type.GetInterfaces().Select(type.GetInterfaceMap))
            {
                foreach ((MethodInfo wanted, MethodInfo? truth) in map.InterfaceMethods.Zip(map.TargetMethods))
                {
                    if (wanted.IsStatic || wanted.IsGenericMethodDefinition) continue;
                    CilMethod? found;
                    try
                    {
                        found = CilMethod.InsteadOf(assembly, definition, arguments, types.Read(wanted));
                    }
                    catch (NotModeledException)
                    {
                        continue;
                    }
                    // Nobody fills it, or the code stands in the interface, or it is what a struct has from its base class. The caller makes no model then.
                    if (found is null ? truth is null || truth.DeclaringType!.IsInterface || (type.IsValueType && truth.DeclaringType != type) : types.IsSame(found, truth)) same++;
                    else wrong.Add($"{type} for {wanted.DeclaringType} {wanted}: {found?.Display ?? "nothing"}, and .NET runs {truth?.DeclaringType} {truth}");
                }
            }
        }
        Assert.True(wrong.Count == 0, $"{wrong.Count} wrong, {same} the same: {string.Join("\n", wrong.Take(20))}");
        Assert.True(same >= atLeast, $"only {same} places");
    }
}
