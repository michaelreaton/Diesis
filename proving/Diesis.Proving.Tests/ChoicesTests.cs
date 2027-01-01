// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>Which array, object, place or delegate a variable has can depend on the input. The ways are followed one after the other then.</summary>
public class ChoicesTests
{
    private static readonly string[] Types = ["Diesis.Samples.Choices", "Diesis.Samples.Spares"], Awkward = ["Diesis.Samples.AwkwardChoices", "Diesis.Samples.Yoke", "Diesis.Samples.ChoicesWithin"];

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void The_model_gives_what_the_compiled_method_gives(bool optimized)
    {
        string path = CompiledCodeSupport.Samples(optimized);
        var models = new CodeModels();
        var withCondition = new List<string>();
        using (CodeLibrary library = CodeLibrary.Beside(path))
            foreach (CilMethod method in Types.SelectMany(t => CodeModels.Find(library.Open(path), t)))
                if (models.AddWithCondition(method).EndsWith(".when", StringComparison.Ordinal)) withCondition.Add(method.Name);
        // What is written through one of them may be what the other one is.
        Assert.Equal(["ByReference", "OfObjects", "WritesInALoop", "WritesToAnArray"], withCondition.Order());
        var runner = new ModelRunner(models);
        var context = LoadedCopies.New("samples");
        Assembly loaded = context.LoadFromAssemblyPath(path);
        var random = new Random(7);
        var wrong = new List<string>();
        foreach ((MethodModel model, string _) in models.Methods.Where(static m => Types.Contains(m.Model.Method.TypeName)))
        {
            MethodBase compiled = CompiledCodeSupport.Loaded(loaded, model.Method);
            int returned = 0;
            foreach (object?[] input in CompiledCodeSupport.Inputs(CompiledCodeSupport.LeavesOf(model, compiled), random, 300))
            {
                // A way is chosen by a small number.
                if (compiled.GetParameters() is [.., { Name: "way" }] && random.Next(4) > 0) input[^1] = random.Next(4);
                string call = $"{model.Method.Display} on ({string.Join(", ", input)})";
                (ModelValue[] given, ModelValue? result, string? exception) = CompiledCodeSupport.RunCompiled(model, compiled, input, place => wrong.Add($"{call} changes {place}"));
                if (!runner.Agrees(model, given, result, exception, out string ends)) wrong.Add($"{call}: the model {ends}, the method {exception}");
                if (exception is null) returned++;
            }
            Assert.True(returned > 0, $"{model.Method.Display} never returns");
        }
        Assert.True(wrong.Count == 0, $"{wrong.Count}: {string.Join("\n", wrong.Take(5))}");
    }

    [Theory]
    [InlineData("TooMany", "a choice between places")]
    [InlineData("ChangesInALoop", "a loop that changes which array or object a variable has")]
    public void What_would_take_too_many_ways_or_changes_in_a_loop_is_refused(string method, string construct)
    {
        foreach (bool optimized in (bool[])[true, false])
            Assert.Equal(construct, Assert.Throws<NotModeledException>(() => CompiledCodeTests.ModelsOf(CompiledCodeSupport.Samples(optimized), "Diesis.Samples.RefusedChoices." + method)).Construct);
    }

    /// <summary>Two names of one place are where a model goes wrong first. Each of these has the right model, one that asks for different places, or none.</summary>
    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void What_is_written_after_a_choice_is_seen_under_the_other_name(bool optimized)
    {
        string path = CompiledCodeSupport.Samples(optimized);
        var refused = new SortedDictionary<string, string>(StringComparer.Ordinal);
        var conditions = new SortedSet<string>(StringComparer.Ordinal);
        var context = LoadedCopies.New("samples");
        Assembly loaded = context.LoadFromAssemblyPath(path);
        var random = new Random(11);
        var wrong = new List<string>();
        using CodeLibrary library = CodeLibrary.Beside(path);
        foreach (CilMethod method in Awkward.SelectMany(t => CodeModels.Find(library.Open(path), t)).Where(static m => !m.Name.StartsWith('.')))
        {
            var models = new CodeModels();
            try
            {
                if (models.AddWithCondition(method).EndsWith(".when", StringComparison.Ordinal)) conditions.Add(method.Name);
            }
            catch (NotModeledException problem)
            {
                refused.Add(method.Name, problem.Construct);
                continue;
            }
            var runner = new ModelRunner(models);
            MethodModel model = models.Methods.Select(static m => m.Model).Single(m => m.Method.Display == method.Display);
            MethodBase compiled = CompiledCodeSupport.Loaded(loaded, method);
            int returned = 0;
            foreach (object?[] input in CompiledCodeSupport.Inputs(CompiledCodeSupport.LeavesOf(model, compiled), random, 400))
            {
                string call = $"{method.Display} on ({string.Join(", ", input)})";
                (ModelValue[] given, ModelValue? result, string? exception) = CompiledCodeSupport.RunCompiled(model, compiled, input, place => wrong.Add($"{call} changes {place}"));
                if (!runner.Agrees(model, given, result, exception, out string ends)) wrong.Add($"{call}: the model {ends}, the method {exception}");
                if (exception is null) returned++;
            }
            Assert.True(returned > 0, $"{method.Display} never returns");
        }
        Assert.True(wrong.Count == 0, $"{wrong.Count}: {string.Join("\n", wrong.Take(8))}");
        Assert.Equal(
            """
            ByAGenericMethod: a result that the caller may have already
            CalleeGetsNewOnes: two references that may be to one place
            CalleeReadsTheOther: two references that may be to one place
            Chosen: a generic method or type without its type arguments
            DelegateOfAnObject: a field for an array or object that others have
            FunctionThatWrites: a field for an array or object that others have
            IntoAnArrayOfArrays: a new array of objects
            KeepWhatIsGiven: a field for an array or object that others have
            OfAList: a change of an object in an array
            OfAPart: a part of an array in a method that changes such an array
            OfAnArray: a change of an object in an array
            OfAnArrayOrGiven: a change of an object in an array
            OfRows: a change of an object in an array
            OfRowsAtPlaces: a change of an object in an array
            OfTwoParts: a part of an array in a method that changes such an array
            ParameterChanged: a reference that is changed
            PutBack: two references that may be to one place
            PutBackInAnArray: two references that may be to one place
            PutBackInAnElement: two references that may be to one place
            PutBackOfAField: two references that may be to one place
            PutBackOfNew: two references that may be to one place
            PutBackTheSame: two references that may be to one place
            PutIntoAList: a change in an array or object that a list or dictionary has
            ReadsWhatComesBack: a result that the caller may have already
            TakeOver: a field for an array or object that others have
            TwoPlaces: two references that may be to one place
            TwoPlacesOfOneBucket: two references that may be to one place
            UsesWhatComesBack: a result that the caller may have already
            WithBothTheSame: two references that may be to one place
            WrittenThroughAPart: a part of an array in a method that changes such an array
            Different places: AddAndRead AddedToTheOther AfterACaughtFault Both BothTurned ByCondition CalleeFills CalleeWrites FourWays GotoAfterAChoice InTwoLoops IntoAnother MakeNew MakeNewWithAName Mark OfAFieldThatMayBeNull OfTwoLists OfTwoListsWalked OfTwoTariffs OverALoop OverPairsOfLoops Peek PeekAt Pour PouredTwice PutBackBoth ReplacedByNull ReplacedLater ToADelegate TwoPlacesOfTwoBuckets WholeOrPart WholeSpans WithNull WritesBeforeItFails WritesInEachRound
            """, string.Join("\n", refused.Select(static r => $"{r.Key}: {r.Value}").Append("Different places: " + string.Join(' ', conditions))), ignoreLineEndingDifferences: true);
    }
}
