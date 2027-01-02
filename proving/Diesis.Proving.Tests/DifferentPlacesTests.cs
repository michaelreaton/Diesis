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

/// <summary>Claims about methods that are given two places. They are read in their compiled form.</summary>
internal static class ProposedPlaces
{
    public static void Exchange(ref int a, ref int b) { a ^= b; b ^= a; a ^= b; }

    /// <summary>The same for two variables. With one variable for both, the method above leaves a zero in it.</summary>
    public static void ExchangeByACopy(ref int a, ref int b) => (a, b) = (b, a);

    /// <summary>Wrong: one more in the second variable.</summary>
    public static void ExchangeAlmost(ref int a, ref int b) { int old = a; a = b; b = old + 1; }

    public static void Raise(int[] some, int[] all) { if (some.Length > 0 && all.Length > 0) all[0] += some[0]; }

    /// <summary>The same with other names, so the condition has other names too.</summary>
    public static void RaiseTurned(int[] more, int[] each) { if (each.Length > 0 && more.Length > 0) each[0] += more[0]; }

    /// <summary>The same with the sum turned round, so both write a value to the array that is calculated in two ways.</summary>
    public static void RaiseByASum(int[] some, int[] all) { if (all.Length > 0 && some.Length > 0) all[0] = some[0] + all[0]; }

    /// <summary>Wrong: it takes away.</summary>
    public static void RaiseByLess(int[] some, int[] all) { if (all.Length > 0 && some.Length > 0) all[0] = all[0] - some[0]; }
}

/// <summary>Claims about methods that write values to arrays which are calculated in two ways. They are read in their compiled form.</summary>
internal static class ProposedWrites
{
    public static int Mark(int[] marks, int at, int by)
    {
        marks[at] = by * 2;
        marks[1] = at - by;
        return at + by;
    }

    public static int MarkTurned(int[] marks, int at, int by)
    {
        int sum = by + at;
        marks[at] = by + by;
        marks[1] = -by + at;
        return sum;
    }

    /// <summary>Wrong when both places are one: it writes them the other way round.</summary>
    public static int MarkBackwards(int[] marks, int at, int by)
    {
        if (marks.Length <= 1 || at < 0 || at >= marks.Length) return Mark(marks, at, by);
        marks[1] = at - by;
        marks[at] = by * 2;
        return at + by;
    }

    public static void Doubled(int[] marks) { for (int i = 0; i < marks.Length; i++) marks[i] = marks[i] * 2; }

    public static void DoubledBySum(int[] marks) { for (int i = 0; i < marks.Length; i++) marks[i] = marks[i] + marks[i]; }

    public static List<int> Differences(int[] marks, int from)
    {
        var made = new List<int>();
        foreach (int mark in marks) made.Add(mark - from);
        return made;
    }

    public static List<int> DifferencesTurned(int[] marks, int from)
    {
        var made = new List<int>();
        foreach (int mark in marks) made.Add(-from + mark);
        return made;
    }
}

/// <summary>
/// A method that writes to one of two places, as to one of two arrays, does something else when both are one. Its model is that of calls with two, and whoever says something about it has to say so.
/// </summary>
public class DifferentPlacesTests
{
    [Theory]
    [InlineData("Into", "from and into")]
    [InlineData("Sums", "a and into; b and into")]
    [InlineData("Exchange", "a and b")]
    [InlineData("First", "values and first")]
    [InlineData("Append", "from and into")]
    [InlineData("OfAField", "rows.Upper and into; rows.Lower and into")]
    [InlineData("OfTwoFields", "rows.Upper and rows.Lower")]
    [InlineData("OneOfTwoFields", "rows.Upper and rows.Lower")]
    [InlineData("OverACall", "from and into")]
    [InlineData("Turned", "into and from")]
    [InlineData("OfFieldsThatMayBeNull", "halves.Upper and halves.Lower; halves.Lower and halves.Whole")]
    [InlineData("OfOneThatMayBeNull", "halves.Upper and into; halves.Lower and into; halves.Whole and into")]
    [InlineData("OneThatMayBeNull", "halves.Upper and halves.Lower; halves.Upper and halves.Whole")]
    [InlineData("OrNull", "from and into")]
    [InlineData("BothMayBeNull", "from and into")]
    [InlineData("OneMayBeNull", "from and into")]
    [InlineData("OfAnObjectThatMayBeNull", "halves.Upper and into; halves.Lower and into; halves.Whole and into")]
    [InlineData("OfAFieldThatGoesOn", "halves.Upper and into; halves.Lower and into; halves.Whole and into")]
    [InlineData("StampOrNull", "a and b")]
    [InlineData("PutBack.Between", "a and b")]
    [InlineData("PutBack.ByReference", "a and b")]
    [InlineData("PutBack.OneOfThem", "a and b; a and b.Marks; a and b.Notes; a and b.Rack.Items")]
    [InlineData("PutBack.TheSameAgain", "a and b")]
    [InlineData("PutBack.BeforeExceptions", "a and b")]
    [InlineData("PutBack.BeforeOneException", "a and b")]
    [InlineData("PutBack.OnOneWay", "a and b")]
    [InlineData("PutBack.InALoop", "a and b")]
    [InlineData("PutBack.OverCalls", "a and b")]
    [InlineData("PutBack.InACall", "a and b")]
    [InlineData("PutBack.Finally", "a and b")]
    [InlineData("PutBack.OfElements", "a and b")]
    [InlineData("PutBack.OfAnInnerObject", "a.Marks and rack.Items; a.Notes and rack.Items; a.Rack and rack; a.Rack.Items and rack.Items")]
    [InlineData("PutBack.OfAnArrayThatWasTaken", "bench.Marks and bench.Notes; bench.Notes and bench.Rack.Items")]
    [InlineData("TakenOut.Taken", "halves.Upper and halves.Lower; halves.Upper and halves.Whole")]
    [InlineData("TakenOut.Emptied", "rows.Upper and rows.Lower")]
    [InlineData("TakenOut.OfAList", "pantry.Front and pantry.Back")]
    [InlineData("TakenOut.OfAnObject", "pantry.First and pantry.Second; pantry.First.Items and pantry.Second.Items")]
    [InlineData("TakenOut.FromWithin", "pantry.First and pantry.Second; pantry.First.Items and pantry.Second.Items")]
    [InlineData("TakenOut.InANewObject", "pantry.First and pantry.Second; pantry.First.Items and pantry.Second.Items")]
    [InlineData("TakenOut.InAnotherObject", "halves.Upper and halves.Whole; halves.Lower and halves.Whole; halves.Whole and rows.Upper; halves.Whole and rows.Lower")]
    [InlineData("TakenOut.Length", "halves.Upper and halves.Lower; halves.Upper and halves.Whole")]
    [InlineData("TakenOut.WrittenAfterwards", "rows.Upper and rows.Lower")]
    [InlineData("TakenOut.WrittenAndAnotherRead", "rows.Upper and rows.Lower; rows.Upper and other")]
    [InlineData("TakenOut.OverTwoCalls", "rows.Upper and rows.Lower")]
    [InlineData("TakenOut.AnotherWritten", "rows.Upper and rows.Lower")]
    [InlineData("TakenOut.AddedAfterwards", "pantry.Front and pantry.Back")]
    [InlineData("TakenOut.ObjectWritten", "pantry.First and pantry.Second; pantry.First.Items and pantry.Second.Items")]
    [InlineData("TakenOut.WrittenInTheNewObject", "pantry.First and pantry.Second; pantry.First.Items and pantry.Second.Items")]
    [InlineData("HandedBackOfTwo.Filled", "a and b; a.Coins and b.Coins")]
    [InlineData("HandedBackOfTwo.IntoTheOther", "jar.Coins and others")]
    public void The_condition_has_the_names_of_the_code(string method, string expected)
    {
        foreach (bool optimized in (bool[])[true, false])
        {
            (CodeModels models, CodeLibrary library) = ModelsOf(CompiledCodeSupport.Samples(optimized), "Diesis.Samples." + (method.Contains('.', StringComparison.Ordinal) ? method : "TwoPlaces." + method));
            using (library)
            {
                (MethodModel model, string name) = models.Methods[^1];
                Assert.Equal(expected, string.Join("; ", model.DifferentPlaces().Select(static p => $"{p.First} and {p.Second}")));
                LeanDefinition asking = models.Definitions[^1];
                Assert.Equal(name + ".when", asking.Name);
                Assert.Equal(model.DifferentPlaces().Count(), asking.Parameters.Count - model.Parameters.Count);
                Assert.Contains(model.DifferentPlaces().First() is var (first, second) ? $"Dotnet.DifferentPlaces \"{first}\" \"{second}\"" : "", asking.Write(), StringComparison.Ordinal);
                // Without the condition there is still no way to speak about it.
                Assert.Equal("two references that may be to one place", Assert.Throws<NotModeledException>(() => new CodeModels().Add(model.Method)).Construct);
            }
        }
    }

    /// <summary>Where the two are one place, or nobody can say which two they are, no condition helps.</summary>
    [Theory]
    [InlineData("RefusedApart.OneArray")]
    [InlineData("RefusedApart.OneArrayIfGiven")]
    [InlineData("RefusedApart.OneVariable")]
    [InlineData("RefusedApart.OneField")]
    [InlineData("RefusedApart.TwoElements")]
    [InlineData("RefusedApart.ElementsOfANewArray")]
    [InlineData("RefusedApart.ANewArrayTwice")]
    [InlineData("RefusedApart.TheOldArray")]
    [InlineData("RefusedLists.OneOfThem")]
    [InlineData("RefusedLists.TwinOfRows")]
    public void A_condition_does_not_help_where_the_places_are_one_or_not_known(string method)
    {
        foreach (bool optimized in (bool[])[true, false])
            Assert.Equal("two references that may be to one place", Assert.Throws<NotModeledException>(() => ModelsOf(CompiledCodeSupport.Samples(optimized), "Diesis.Samples." + method)).Construct);
    }

    /// <summary>What is taken out of a field and given back through a <c>ref</c>, or put into another field of the same object, has no model, with a condition or without one.</summary>
    [Theory]
    [InlineData("ByOut", "the instruction stind.ref")]
    [InlineData("ByRef", "the instruction stind.ref")]
    [InlineData("Exchanged", "a field for an array or object that others have")]
    [InlineData("ExchangedAndWritten", "a field for an array or object that others have")]
    public void Other_ways_out_of_a_field_have_no_model(string method, string construct)
    {
        foreach (bool optimized in (bool[])[true, false])
            Assert.Equal(construct, Assert.Throws<NotModeledException>(() => ModelsOf(CompiledCodeSupport.Samples(optimized), "Diesis.Samples.RefusedTakenOut." + method)).Construct);
    }

    /// <summary>What a class or a <c>ref</c> brings with it: a place may also be in another one, and an object may be taken as one of the class below.</summary>
    private const string OthersWithTwoPlaces = "Diesis.Samples.Refused.MayBeOne Diesis.Samples.Refused.MayBeInside Diesis.Samples.Refused.ArraysMayBeOne Diesis.Samples.Refused.MayBeAnElement "
        + "Diesis.Samples.Refused.MayBeOfTheClassBelow Diesis.Samples.Refused.MayBeOfTheClassAbove Diesis.Samples.Refused.MayBeAFieldForAll Diesis.Samples.Refused.MayBeAFieldForFriends "
        + "Diesis.Samples.Refused.MayBeTheField Diesis.Samples.RefusedLists.Twins Diesis.Samples.RefusedLists.TwinOfArray "
        + "Diesis.Samples.RefusedRecords.CountIfSame Diesis.Samples.RefusedDerived.BothMayChange Diesis.Samples.RefusedLockers.MayBeInside Diesis.Samples.Basin";

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void With_different_places_the_model_gives_what_the_compiled_method_gives(bool optimized)
    {
        string path = CompiledCodeSupport.Samples(optimized);
        (CodeModels models, CodeLibrary library) = ModelsOf(path, "Diesis.Samples.TwoPlaces Diesis.Samples.PutBack Diesis.Samples.TakenOut Diesis.Samples.HandedBackOfTwo " + OthersWithTwoPlaces);
        using CodeLibrary _ = library;
        var runner = new ModelRunner(models);
        var context = LoadedCopies.New("samples");
        Assembly loaded = context.LoadFromAssemblyPath(path);
        var random = new Random(4);
        int runs = 0;
        var wrong = new List<string>();
        foreach ((MethodModel model, string _) in models.Methods.Where(m => m.Model.Apart.Count > 0 && m.Model.Method.Assembly.Name == loaded.GetName().Name))
        {
            MethodBase compiled = CompiledCodeSupport.Loaded(loaded, model.Method);
            foreach (object?[] input in CompiledCodeSupport.Inputs(CompiledCodeSupport.LeavesOf(model, compiled), random, 600))
            {
                object?[] objects = [.. input.Where(static i => i is not null and not ValueType)];
                Assert.Equal(objects.Length, objects.Distinct(ReferenceEqualityComparer.Instance).Count());
                runs++;
                string call = $"{model.Method.Display} on ({string.Join(", ", input)})";
                (ModelValue[] given, ModelValue? result, string? exception) = CompiledCodeSupport.RunCompiled(model, compiled, input, place => wrong.Add($"{call} changes {place}"));
                if (!runner.Agrees(model, given, result, exception, out string ends)) wrong.Add($"{call}: the model {ends}, the method {exception}");
            }
        }
        Assert.True(wrong.Count == 0, $"{wrong.Count} of {runs}: {string.Join("\n", wrong.Take(5))}");
        Assert.True(runs > 3000, $"only {runs} runs");
    }

    /// <summary>Another array in a field changes the object with the field and no array.</summary>
    [Theory]
    [InlineData("Cleared")]
    [InlineData("Filled")]
    [InlineData("LeftByACall")]
    [InlineData("Twice")]
    [InlineData("InTheObjectWithin")]
    public void A_field_that_gets_another_array_needs_no_condition(string method)
    {
        foreach (bool optimized in (bool[])[true, false])
        {
            (CodeModels models, CodeLibrary library) = ModelsOf(CompiledCodeSupport.Samples(optimized), "Diesis.Samples.Replaced." + method);
            using (library) Assert.Equal("", string.Join("; ", models.Methods[^1].Model.DifferentPlaces().Select(static p => $"{p.First} and {p.Second}")));
        }
    }

    /// <summary>Why the condition has to be there although nothing is left of the write: these methods look at one place in between.</summary>
    [Fact]
    public void With_one_place_for_both_a_write_that_is_put_back_is_seen()
    {
        int one = 1;
        Assert.Equal(5, Seen(ref one, ref one));
        Assert.Equal(1, one);

        static int Seen(ref int a, ref int b)
        {
            int old = a;
            a = 5;
            int seen = b;
            a = old;
            return seen;
        }
    }

    /// <summary>The fields of an object that is being made begin with null, and each gets a new array.</summary>
    [Theory]
    [InlineData("TwoRows.new")]
    [InlineData("Basin.new")]
    public void A_constructor_needs_no_condition_about_its_own_fields(string method)
    {
        foreach (bool optimized in (bool[])[true, false])
        {
            (CodeModels models, CodeLibrary library) = ModelsOf(CompiledCodeSupport.Samples(optimized), "Diesis.Samples." + method);
            using (library) Assert.False(models.Methods[^1].Model.HasConditions);
        }
    }

    /// <summary>Also where a parameter with such a place is no input of the model.</summary>
    [Fact]
    public void Every_condition_of_a_sample_can_be_written()
    {
        foreach (bool optimized in (bool[])[true, false])
        {
            string path = CompiledCodeSupport.Samples(optimized);
            using CodeLibrary library = CodeLibrary.Beside(path);
            CodeAssembly assembly = library.Open(path);
            int written = 0;
            foreach (CilMethod method in assembly.Metadata.TypeDefinitions.SelectMany(t => CilMethod.OfType(assembly, t)).Where(static m => m.Address != 0 && !m.IsOpen))
            {
                try
                {
                    var models = new CodeModels();
                    if (!models.AddWithCondition(method).EndsWith(".when", StringComparison.Ordinal)) continue;
                    LeanDefinition definition = models.Definitions[^1];
                    Assert.Equal(CodeModels.ModelOf(method).Conditions().Count(), definition.Parameters.Count - CodeModels.ModelOf(method).Parameters.Count);
                    Assert.DoesNotContain("\"\"", definition.Write(), StringComparison.Ordinal);
                    written++;
                }
                catch (NotModeledException)
                {
                }
            }
            Assert.True(written > 40, $"only {written} conditions");
        }
    }

    /// <summary>Why the condition has to be there: for one variable these two methods differ.</summary>
    [Fact]
    public void With_one_place_for_both_the_methods_do_something_else()
    {
        int one = 5, other = 5;
        ProposedPlaces.Exchange(ref one, ref one);
        ProposedPlaces.ExchangeByACopy(ref other, ref other);
        Assert.Equal((0, 5), (one, other));
    }

    [Theory]
    [InlineData("Exchange", "ExchangeByACopy", CheckExport.ExitAccepted, "(apart1 : DifferentPlaces \"a\" \"b\")", ", where a and b are different places: ")]
    [InlineData("Raise", "RaiseTurned", CheckExport.ExitAccepted, "(apart1 : DifferentPlaces \"some\" \"all\") (apart2 : DifferentPlaces \"more\" \"each\")", "Raise.when some all apart1 = ")]
    [InlineData("Exchange", "ExchangeAlmost", CheckExport.ExitRejected, "NO: int a = 0; int b = 0; ProposedPlaces.Exchange(ref a, ref b) leaves 0 in a and leaves 0 in b, but ExchangeAlmost leaves 0 in a and leaves 1 in b", ", where a and b are different places: ")]
    public void A_proposed_claim_says_which_places_are_different(string first, string second, int expected, string says, string alsoSays)
    {
        (int exit, string text) = ProposeTests.Propose($"{typeof(ProposedPlaces).FullName}.{first}", $"{typeof(ProposedPlaces).FullName}.{second}", "--claim", "same");
        Assert.Contains(says, text, StringComparison.Ordinal);
        Assert.Contains(alsoSays, text, StringComparison.Ordinal);
        Assert.Equal(expected, exit);
    }

    [Fact]
    public void The_start_of_a_proof_has_the_condition()
    {
        string folder = Directory.CreateTempSubdirectory("diesis-apart-").FullName;
        try
        {
            Assert.Equal(CheckExport.ExitAccepted, ModelCommand.Run([CompiledCodeSupport.Samples(true), "Diesis.Samples.TwoPlaces.Exchange", "--out", folder, "--start", "Start.lean"], static (_, run) => run()));
            string text = File.ReadAllText(Path.Combine(folder, "Start.lean")), models = File.ReadAllText(Path.Combine(folder, "Compiled.lean"));
            Assert.Contains("theorem Diesis.Samples.TwoPlaces.Exchange_is_right (a b : BitVec 32) (_apart : Dotnet.DifferentPlaces \"a\" \"b\") :\n    (Compiled.Diesis.Samples.TwoPlaces.Exchange.when a b _apart).returns fun r => sorry", text, StringComparison.Ordinal);
            Assert.Contains("def Compiled.Diesis.Samples.TwoPlaces.Exchange.when (a b : BitVec 32) (_apart : Dotnet.DifferentPlaces \"a\" \"b\") : ", models, StringComparison.Ordinal);
            Assert.Contains("for calls in which `a` and `b` are different places", models, StringComparison.Ordinal);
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
