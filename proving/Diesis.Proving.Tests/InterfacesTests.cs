// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Reflection;
using Diesis.Cli;
using Xunit;

namespace Diesis.Proving.Tests;

internal interface IPrices
{
    int Low { get; }

    int High { get; }

    bool IsOpen { get; }
}

/// <summary>Claims about methods that are given an object behind an interface. They are read in their compiled form.</summary>
internal static class ProposedPrices
{
    public static int Spread(IPrices prices) => prices.IsOpen ? prices.High - prices.Low : 0;

    /// <summary>The same as long as a property gives the same each time.</summary>
    public static int SpreadTurned(IPrices prices) => !prices.IsOpen ? 0 : -prices.Low + prices.High;

    /// <summary>Wrong where the shop is closed.</summary>
    public static int SpreadAlways(IPrices prices) => prices.High - prices.Low;
}

/// <summary>
/// A method that is given an object behind an interface can do anything, because the class can. The model speaks of objects whose properties give the same each time, and so does every theorem.
/// </summary>
public class InterfacesTests
{
    private const string Samples = "Diesis.Samples.Interfaces";

    [Theory]
    [InlineData("Capped", "Diesis.Samples.IRules")]
    [InlineData("OverACall", "Diesis.Samples.IRules")]
    [InlineData("AsAskedFor", "Diesis.Samples.IRules")]
    [InlineData("Sum", "Diesis.Samples.IPair<int>")]
    [InlineData("Mixed", "Diesis.Samples.IPair<bool>; Diesis.Samples.IPair<int>")]
    [InlineData("FromTheRoot", "Diesis.Samples.IBranch")]
    [InlineData("Total", "Diesis.Samples.IHasLimit")]
    [InlineData("RoomOf", "Diesis.Samples.IMail")]
    [InlineData("OneOf", "Diesis.Samples.IMail")]
    public void The_condition_names_every_interface_that_the_method_is_given(string method, string expected)
    {
        foreach (bool optimized in (bool[])[true, false])
        {
            (CodeModels models, CodeLibrary library) = ModelsOf(CompiledCodeSupport.Samples(optimized), $"{Samples}.{method}");
            using (library)
            {
                (MethodModel model, string name) = models.Methods[^1];
                Assert.Equal(expected, string.Join("; ", model.SteadyInterfaces));
                LeanDefinition asking = models.Definitions[^1];
                Assert.Equal(name + ".when", asking.Name);
                Assert.Equal(model.SteadyInterfaces.Count, asking.Parameters.Count - model.Parameters.Count);
                foreach (string one in model.SteadyInterfaces) Assert.Contains($"Dotnet.SteadyProperties \"{one}\"", asking.Write(), StringComparison.Ordinal);
                Assert.Equal("properties of an interface that may not give the same each time", Assert.Throws<NotModeledException>(() => new CodeModels().Add(model.Method)).Construct);
            }
        }
    }

    [Fact]
    public void A_model_has_what_the_properties_give_and_names_what_it_is_silent_about()
    {
        (CodeModels models, CodeLibrary library) = ModelsOf(CompiledCodeSupport.Samples(true), $"{Samples}.Capped {Samples}.OfBothNames {Samples}.FromTheRoot");
        using CodeLibrary _ = library;
        string written = string.Concat(models.Structures.Select(static s => s.Write()));
        Assert.Contains("/-- What the properties of `interface Diesis.Samples.IRules` give. Nothing is said here about: Steps (an array or object that can change) -/", written, StringComparison.Ordinal);
        Assert.Contains("structure Compiled.Diesis.Samples.IRules where\n  IsSale : Bool\n  Rate : Dotnet.Decimal\n", written, StringComparison.Ordinal);
        Assert.Contains("  Asked : BitVec 32\n  Limit : BitVec 64\n", written, StringComparison.Ordinal);
        Assert.Contains("structure Compiled.Diesis.Samples.IBothLimits where\n  Limit : BitVec 32\n  Limit_of_IHasLimit : BitVec 64\n  Limit_of_IOther : BitVec 64\n", written, StringComparison.Ordinal);
        Assert.Contains("Nothing is said here about: Next (an object that can lead back here) -/\nstructure Compiled.Diesis.Samples.IBranch where\n  Root : Compiled.Diesis.Samples.IHasLimit\n", written, StringComparison.Ordinal);
    }

    /// <summary>Whoever fills a property that takes null may give it back, although C# writes no mark at what it gives.</summary>
    [Theory]
    [InlineData("KeptIsNull")]
    [InlineData("KeptDay")]
    public void A_property_that_takes_null_may_give_it_back(string method)
    {
        (CodeModels models, CodeLibrary library) = ModelsOf(CompiledCodeSupport.Samples(true), $"{Samples}.{method}");
        using CodeLibrary _ = library;
        Assert.Contains("  Kept : Option Compiled.Diesis.Samples.Stamp\n", string.Concat(models.Structures.Select(static s => s.Write())), StringComparison.Ordinal);
    }

    /// <summary>A class keeps the model that it had: what is said about it needs no condition.</summary>
    [Fact]
    public void A_class_with_such_an_object_in_a_field_is_silent_about_it()
    {
        using CodeLibrary library = CodeLibrary.Beside(CompiledCodeSupport.Samples(true));
        CilMethod method = Assert.Single(CodeModels.Find(library.Open(CompiledCodeSupport.Samples(true)), "Diesis.Samples.Shop.Double"));
        var models = new CodeModels();
        models.Add(method);
        Assert.Contains("_rules (an interface)", Assert.Single(models.Structures).Write(), StringComparison.Ordinal);
    }

    [Theory]
    [InlineData("OldIsThere", "a test of an object")]
    [InlineData("OneOfAPairIsThere", "a test of an object")]
    [InlineData("WeightsOf", "the property Weights (an array or object that can change)")]
    [InlineData("Writes", "a call that may be of another method")]
    [InlineData("Calls", "a call that may be of another method")]
    [InlineData("WithIndex", "a call that may be of another method")]
    [InlineData("GivesAnArray", "the property Steps (an array or object that can change)")]
    [InlineData("LeadsBack", "the property Next (an object that can lead back here)")]
    [InlineData("AreOne", "a comparison of objects")]
    [InlineData("AreEqual", "a comparison of objects")]
    [InlineData("IsAnother", "the instruction isinst")]
    [InlineData("OtherClass", "the instruction isinst")]
    [InlineData("OfAClass", "a value of another type than its variable")]
    [InlineData("GivesAClass", "a value of another type than its variable")]
    [InlineData("HasNoProperties", "an interface")]
    [InlineData("OfDotnet", "an interface")]
    [InlineData("InAField", "the field _rules (an interface)")]
    [InlineData("IntoAnArray", "the instruction stelem.ref")]
    [InlineData("InAStaticField", "a static constructor with a value of another type than its variable")]
    [InlineData("OfNothing", "a new array of objects")]
    [InlineData("InATuple", "the field Item1 (an interface)")]
    [InlineData("OfAType", "a call through an interface")]
    [InlineData("ByReference", "the instruction ldind.ref")]
    [InlineData("Give", "the instruction stind.ref")]
    [InlineData("HashCode", "a call that may be of another method")]
    public void What_a_model_cannot_know_of_the_class_is_refused(string method, string expected)
    {
        foreach (bool optimized in (bool[])[true, false])
        {
            string construct = Assert.Throws<NotModeledException>(() => ModelsOf(CompiledCodeSupport.Samples(optimized), "Diesis.Samples.RefusedInterfaces." + method)).Construct;
            Assert.Equal(expected, construct);
        }
    }

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void With_steady_properties_the_model_gives_what_the_compiled_method_gives(bool optimized)
    {
        string path = CompiledCodeSupport.Samples(optimized);
        (CodeModels models, CodeLibrary library) = ModelsOf(path, Samples);
        using CodeLibrary _ = library;
        var runner = new ModelRunner(models);
        var context = LoadedCopies.New("samples");
        Assembly loaded = context.LoadFromAssemblyPath(path);
        var random = new Random(5);
        int runs = 0;
        var wrong = new List<string>();
        foreach ((MethodModel model, string _) in models.Methods.Where(static m => m.Model.SteadyInterfaces.Count > 0))
        {
            MethodBase compiled = CompiledCodeSupport.Loaded(loaded, model.Method);
            if (compiled.DeclaringType!.IsInterface) continue;
            foreach (object?[] input in InputsOf(model, CompiledCodeSupport.LeavesOf(model, compiled)))
            {
                runs++;
                string call = $"{model.Method.Display} on ({string.Join(", ", input)})";
                (ModelValue[] given, ModelValue? result, string? exception) = CompiledCodeSupport.RunCompiled(model, compiled, input, place => wrong.Add($"{call} changes {place}"));
                if (!runner.Agrees(model, given, result, exception, out string ends)) wrong.Add($"{call}: the model {ends}, the method {exception}");
            }
        }
        Assert.True(wrong.Count == 0, $"{wrong.Count} of {runs}: {string.Join("\n", wrong.Take(5))}");
        Assert.True(runs > 5000, $"only {runs} runs");

        IEnumerable<object?[]> InputsOf(MethodModel model, IReadOnlyList<Type> leaves)
        {
            int objects = leaves.ToList().FindIndex(static l => l.IsArray && l.GetElementType()!.IsInterface);
            if (objects < 0) return CompiledCodeSupport.Inputs(leaves, random, 600);
            // The inputs of the other tests have no arrays of such objects.
            ModelType element = model.Inputs.Select(static i => i?.Type.Element).First(static e => e?.Record is { IsInterface: true })!;
            Type type = leaves[objects].GetElementType()!;
            return CompiledCodeSupport.Inputs([.. leaves.Where((_, i) => i != objects)], random, 100)
                .Select((rest, i) => (object?[])[.. rest[..objects], CompiledCodeSupport.ObjectsBehind(type, element, random, i % 12), .. rest[objects..]]);
        }
    }

    /// <summary>Why the condition has to be there: with a class that counts how often it is asked, two methods with one model differ.</summary>
    [Fact]
    public void A_class_that_gives_something_else_each_time_is_not_what_a_theorem_speaks_about()
        => Assert.NotEqual(ProposedPrices.Spread(new Rising()), ProposedPrices.SpreadTurned(new Rising()));

    private sealed class Rising : IPrices
    {
        private int _asked;

        public int Low => _asked++;

        public int High => 10 * _asked++;

        public bool IsOpen => true;
    }

    [Theory]
    [InlineData("SpreadTurned", CheckExport.ExitAccepted, "(steady1 : SteadyProperties \"Diesis.Proving.Tests.IPrices\")")]
    [InlineData("SpreadTurned", CheckExport.ExitAccepted, ", where the properties of every Diesis.Proving.Tests.IPrices, and of the objects that they give, give the same whenever they are asked, from the beginning of the call on, throw nothing and change nothing: ")]
    [InlineData("SpreadAlways", CheckExport.ExitRejected, "NO: ProposedPrices.Spread(a Diesis.Proving.Tests.IPrices with Low = ")]
    public void A_proposed_claim_says_that_the_properties_are_steady(string second, int expected, string says)
    {
        (int exit, string text) = ProposeTests.Propose($"{typeof(ProposedPrices).FullName}.Spread", $"{typeof(ProposedPrices).FullName}.{second}", "--claim", "same");
        Assert.Contains(says, text, StringComparison.Ordinal);
        Assert.Equal(expected, exit);
    }

    [Fact]
    public void The_start_of_a_proof_has_the_condition()
    {
        string folder = Directory.CreateTempSubdirectory("diesis-interface-").FullName;
        try
        {
            Assert.Equal(CheckExport.ExitAccepted, ModelCommand.Run([CompiledCodeSupport.Samples(true), $"{Samples}.Capped", "--out", folder, "--start", "Start.lean"], static (_, run) => run()));
            string text = File.ReadAllText(Path.Combine(folder, "Start.lean")), models = File.ReadAllText(Path.Combine(folder, "Compiled.lean"));
            Assert.Contains("Capped_is_right (rules : Compiled.Diesis.Samples.IRules) (amount : BitVec 64) (_steady : Dotnet.SteadyProperties \"Diesis.Samples.IRules\") :\n    (Compiled.Diesis.Samples.Interfaces.Capped.when rules amount _steady).returns fun r => sorry", text, StringComparison.Ordinal);
            Assert.Contains("for calls in which the properties of every `Diesis.Samples.IRules`, and of the objects that they give, give the same whenever they are asked, from the beginning of the call on, throw nothing and change nothing", models, StringComparison.Ordinal);
        }
        finally
        {
            Directory.Delete(folder, recursive: true);
        }
    }

    private static (CodeModels Models, CodeLibrary Library) ModelsOf(string path, string name)
    {
        CodeLibrary library = CodeLibrary.Beside(path);
        CodeAssembly assembly = library.Open(path);
        var models = new CodeModels();
        foreach (string part in name.Split(' '))
        {
            IReadOnlyList<CilMethod> methods = CodeModels.Find(assembly, part);
            Assert.NotEmpty(methods);
            foreach (CilMethod method in methods) models.AddWithCondition(method);
        }
        return (models, library);
    }
}
