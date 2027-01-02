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
/// A virtual call runs the method of the object's own class. An object of a derived class can come to the call on many ways under the name of the class above. On each of them the model has the right method,
/// or the condition that there is no such object, or there is no model.
/// </summary>
public class WaysToACallTests
{
    /// <summary>The ways on which the class is known from the code, with and without optimization. Nothing has to be said there.</summary>
    private const string KnownOfLocker =
        "InAVariable AsTheSame OverTwoVariables OnTwoWays OnTwoWaysTurned OnTwoWaysAsked OnTwoWaysTwice OneOfTwoVariables ByASwitch OrNothing OrAnother FilledLater Swapped InALoop LeftByGoto "
        + "AfterATry InAFinally ByAListOfTheExactClass ByAResultOfTheExactClass ByItsOwnMethod ByItsOwnMethodDirectly ByItsOwnProperty BelowTheClassBelow InAnExactArrayAsAbove "
        + "GivenAndOnlyRead Give GiveOrNot BackFromAGenericMethodOfTheExactClass MadeOfTheClassBackAndChanged TestedAndRead MadeAndTestedAndRead MadeOfTheClassAndTested InAMessageOfOneMade "
        + "InAMessageOfItsOwnMethodForOneMade";

    private const string KnownOfStone =
        "InAVariable AsTheSame ByItsOwnMethod ByItsOwnMethodDirectly ByItsOwnProperty BelowTheClassBelow InAnExactArrayAsAbove GivenAndOnlyRead Give GiveOrNot TestedAndRead "
        + "MadeAndTestedAndRead MadeOfTheClassAndTested InAMessageOfItsOwnMethodForOneMade";

    /// <summary>Those on which an object is given, and the model says of which class it has to be.</summary>
    private const string ExactOfBoth =
        " TestedAndAsked TestedForNullToo TestedAndHandedOn TestedAndItsOwnMethod TestedAndBack GivenAndTested GivenAndBackFromATest InAMessage InAMessageOfAMethod InAMessageOfItsOwnMethod";

    private const string ExactOfLocker =
        "ReadOnlyBesideAGivenOne GivenBesideOneOfTheClassBelow Given GivenAsTheClassBelow GivenOrNew GivenOrNewAbove OneOfTwoGiven OneOfTwoClassesGiven GivenThatMayBeNull "
        + "GivenThatMayBeNullWithoutAsking GivenInAnArray GivenInAnArrayWalked GivenInAList GivenInAnObject GivenInAnObjectThatAsks GivenInARecord GivenInABox GivenAndSummed GivenAndSelected "
        + "GivenAndCounted GivenToAFunction GivenInAFunction GivenToAMethod GivenAndItsOwnMethod GivenAndHandedOn GivenInALoopLeftByGoto GivenInAGenericMethod AskFirst "
        + "GivenAndBack GivenAndItself GivenBackAndChanged" + ExactOfBoth;

    private const string ExactOfStone =
        "ReadOnlyBesideAGivenOne GivenBesideOneOfTheClassBelow Given GivenAsTheClassBelow GivenOrNewAbove OneOfTwoGiven GivenThatMayBeNull GivenThatMayBeNullWithoutAsking GivenInAnArray "
        + "GivenInAnArrayWalked GivenInAList GivenInAnObject GivenInAnObjectThatAsks GivenInAStruct GivenInARecord GivenInATuple GivenInABox GivenAndSummed GivenAndSelected GivenAndCounted "
        + "GivenAndFirst GivenToAFunction GivenInAFunction GivenToAMethod GivenAndBack GivenAndItself GivenAndItsOwnMethod GivenAndHandedOn GivenInALoopLeftByGoto GivenInAGenericMethod AskFirst" + ExactOfBoth;

    [Theory]
    [InlineData(true, "Locker", "DeepLocker", KnownOfLocker, ExactOfLocker)]
    [InlineData(false, "Locker", "DeepLocker", KnownOfLocker, ExactOfLocker)]
    [InlineData(true, "Stone", "RareStone", KnownOfStone, ExactOfStone)]
    [InlineData(false, "Stone", "RareStone", KnownOfStone, ExactOfStone)]
    public void On_each_way_the_method_of_the_object_runs(bool optimized, string above, string below, string expectedKnown, string expectedExact)
    {
        string path = CompiledCodeSupport.Samples(optimized);
        var context = LoadedCopies.New("ways");
        Assembly loaded = context.LoadFromAssemblyPath(path);
        using CodeLibrary library = CodeLibrary.Beside(path);
        CodeAssembly samples = library.Open(path);
        Type own = loaded.GetType("Diesis.Samples." + above, throwOnError: true)!, derived = loaded.GetType("Diesis.Samples." + below, throwOnError: true)!;
        FieldInfo size = own.GetFields(BindingFlags.Instance | BindingFlags.Public | BindingFlags.NonPublic).Single(static f => f.FieldType == typeof(int));
        var random = new Random(5);
        List<string> wrong = [], known = [], exact = [];
        Assert.True(samples.TryFindType("Diesis.Samples.WaysOf" + above, out TypeDefinitionHandle type));
        foreach (CilMethod method in CilMethod.OfType(samples, type).Where(m => (samples.Metadata.GetMethodDefinition(m.Handle).Attributes & MethodAttributes.Public) == MethodAttributes.Public))
        {
            var models = new CodeModels();
            try
            {
                models.AddWithCondition(method);
            }
            catch (NotModeledException)
            {
                continue;
            }
            MethodModel model = models.Methods.Select(static m => m.Model).Single(m => m.Method.Display == method.Display);
            (model.ExactClasses.Count > 0 ? exact : known).Add(method.Name);
            MethodBase compiled = CompiledCodeSupport.Loaded(loaded, method);
            var runner = new ModelRunner(models);
            foreach (object?[] input in CompiledCodeSupport.Inputs(CompiledCodeSupport.LeavesOf(model, compiled), random, 60))
                for (int objects = 0; objects < (model.ExactClasses.Count > 0 ? 1 : 3); objects++)
                {
                    int number = 0;
                    string call = $"{method.Name} on ({string.Join(", ", input)}), with others {objects}";
                    (ModelValue[] given, ModelValue? result, string? exception) = CompiledCodeSupport.RunCompiled(model, compiled, input, place => wrong.Add($"{call} changes {place}"), instead: g => objects == 0 ? g : Below(g));
                    if (!runner.Agrees(model, given, result, exception, out string ends)) wrong.Add($"{call}: the model {ends}, the method {exception ?? "does not"}");

                    // The same with objects of the derived class, wherever one is: all of them, or every second one.
                    object? Below(object? value)
                    {
                        switch (value)
                        {
                            case null or string:
                                return value;
                            case System.Collections.IList items:
                                for (int i = 0; i < items.Count; i++) items[i] = Below(items[i]);
                                return value;
                        }
                        if (value.GetType() == own) return objects == 2 && number++ % 2 == 0 ? value : Activator.CreateInstance(derived, size.GetValue(value));
                        if (value.GetType().IsPrimitive || value.GetType() == derived) return value;
                        foreach (FieldInfo field in value.GetType().GetFields(BindingFlags.Instance | BindingFlags.Public | BindingFlags.NonPublic)) field.SetValue(value, Below(field.GetValue(value)));
                        return value;
                    }
                }
        }
        Assert.True(wrong.Count == 0, $"{wrong.Count} wrong: {string.Join("\n", wrong.DistinctBy(static w => w[..w.IndexOf(" on (", StringComparison.Ordinal)]))}");
        string[] expected = expectedExact.Split(' ');
        Assert.True(expected.Order(StringComparer.Ordinal).SequenceEqual(exact.Order(StringComparer.Ordinal)), $"no longer with a condition: {string.Join(" ", expected.Except(exact))}\nnew with one: {string.Join(" ", exact.Except(expected))}\nknown: {string.Join(" ", known)}");
        Assert.Empty(expectedKnown.Split(' ').Except(known));
    }
}
