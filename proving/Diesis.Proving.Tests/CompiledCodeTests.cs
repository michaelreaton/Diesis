// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Buffers.Binary;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Reflection.Metadata;
using System.Reflection.PortableExecutable;
using System.Runtime.InteropServices;
using System.Text;
using System.Threading;
using System.Threading.Tasks;
using Diesis.Load;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>
/// The models of compiled methods: whether each does what the method does, and whether what has no exact model is refused.
/// </summary>
public class CompiledCodeTests
{
    private const string Integers = "Diesis.Samples.Integers";
    private const string Corners = "Diesis.Samples.Corners Diesis.Samples.Overloads Diesis.Samples.Whole Diesis.Samples.Whole.Range";
    private const string Loops = "Diesis.Samples.Loops";
    private const string LoopNests = "Diesis.Samples.LoopNests Diesis.Samples.MarkCounter.Count Diesis.Samples.MarkCounter.Walk Diesis.Samples.Locked.Sum Diesis.Samples.Locked.Add";
    private const string Wide = "Diesis.Samples.Wide";

    /// <summary>Arrays, and objects that have arrays or other objects.</summary>
    private const string Arrays = "Diesis.Samples.Arrays Diesis.Samples.Basket Diesis.Samples.Holder";

    /// <summary>Structs, objects, and methods that are given references to them.</summary>
    private const string Places = "Diesis.Samples.Money Diesis.Samples.Pair Diesis.Samples.Range Diesis.Samples.Register Diesis.Samples.Counter Diesis.Samples.Places";

    /// <summary>Lists, objects that do not change, and generic code.</summary>
    private const string Lists = "Diesis.Samples.Spot Diesis.Samples.Way Diesis.Samples.Lists Diesis.Samples.Account Diesis.Samples.Accounts";
    private const string Generics = "Diesis.Samples.Generics";

    /// <summary>Classes with a base class, whose fields and methods they use.</summary>
    private const string Derived = "Diesis.Samples.Gauge Diesis.Samples.LevelGauge Diesis.Samples.DeepGauge Diesis.Samples.TaggedGauge Diesis.Samples.Ticket Diesis.Samples.Station Diesis.Samples.Stop Diesis.Samples.Gauges Diesis.Samples.ShelvedLong Diesis.Samples.Box.Area Diesis.Samples.Shapes "
        + "Diesis.Samples.Stretched Diesis.Samples.Numbered Diesis.Samples.DerivedObject.Further Diesis.Samples.TopDrawer Diesis.Samples.Drawers";

    /// <summary>Dictionaries that a method writes into, and lists that are given arrays.</summary>
    private const string Written = "Diesis.Samples.Dictionaries Diesis.Samples.Results Diesis.Samples.Report";

    /// <summary>Methods that hand a delegate, or two places that are not one, to a method that has a model only with that.</summary>
    private const string Functions = "Diesis.Samples.Functions Diesis.Samples.Dial Diesis.Samples.Scale Diesis.Samples.Turner.TwiceItself Diesis.Samples.Apart";

    /// <summary>Exceptions that are caught, and what is done whether or not there was one.</summary>
    private const string Recursions = "Diesis.Samples.Recursions";
    private const string Records = "Diesis.Samples.Records";
    private const string Attempts = "Diesis.Samples.Attempts Diesis.Samples.Tank";
    private const string Conditions = "Diesis.Samples.Conditions Diesis.Samples.Valve";
    /// <summary>LINQ over arrays and lists.</summary>
    private const string Queries = "Diesis.Samples.Queries Diesis.Samples.Cart Diesis.Samples.Busy.Add Diesis.Samples.Busy.ReadsItsOwnList Diesis.Samples.Busy.TakesAnotherArray Diesis.Samples.Busy.CountsItsCalls";
    private const string QueriesOfAPart = "Diesis.Samples.QueriesOfAPart";
    private const string QueriesOfReals = "Diesis.Samples.QueriesOfReals";
    private const string QueriesInOrder = "Diesis.Samples.QueriesInOrder";
    private const string QueriesOfTexts = "Diesis.Samples.QueriesOfTexts";
    private const string QueriesInOrderOfReals = "Diesis.Samples.QueriesInOrderOfReals";
    /// <summary>Views of arrays. .NET cannot hand over a span by reflection, so methods that are given one are run by those that are given an array.</summary>
    private const string Spans = "Diesis.Samples.Spans";
    private const string Parts = "Diesis.Samples.Parts";

    /// <summary>What .NET does to whole arrays.</summary>
    private const string ArrayMethods = "Diesis.Samples.ArrayMethods Diesis.Samples.SearchedArrays";

    /// <summary>Fields that are written once, and arrays that begin with bytes of the file.</summary>
    private const string Statics = "Diesis.Samples.StaticFields Diesis.Samples.StaticNumbers Diesis.Samples.Exact Diesis.Samples.ChosenTables";

    /// <summary>Texts that are handed on, compared, and read character by character.</summary>
    private const string Texts = "Diesis.Samples.Payment.new Diesis.Samples.Payment.Plus Diesis.Samples.Payment.IsIn Diesis.Samples.Label Diesis.Samples.Named Diesis.Samples.Texts Diesis.Samples.Refused.OfText Diesis.Samples.Refused.Text";

    /// <summary>Fields and results that may be null.</summary>
    private const string Nulls = "Diesis.Samples.Parcel Diesis.Samples.Voucher Diesis.Samples.Impatient Diesis.Samples.Errand Diesis.Samples.Address Diesis.Samples.Reservoir Diesis.Samples.HandedNull Diesis.Samples.OldParameters.Questions";

    /// <summary>Objects of any type that are tested for one, as in <c>Equals(object)</c>.</summary>
    private const string OfOneType = "Diesis.Samples.Mark Diesis.Samples.Badge Diesis.Samples.Tested";

    /// <summary>Methods that give the caller back what it handed them, or what is in a field of it, and objects that keep it.</summary>
    private const string Handed = "Diesis.Samples.Jar Diesis.Samples.HandedBack Diesis.Samples.Keepsake Diesis.Samples.Keepers";

    /// <summary>Such methods where the models of both builds are written in two ways.</summary>
    private const string InTwoWays = "Diesis.Samples.HandedBackLater Diesis.Samples.TestedLater";

    /// <summary>Equality as people write it, which first asks whether both are one object.</summary>
    private const string Equality = "Diesis.Samples.Coin.op_Equality Diesis.Samples.Coin.op_Inequality Diesis.Samples.Coin.GetHashCode Diesis.Samples.Envelope Diesis.Samples.Coins";

    private const string LongSwitch = "Diesis.Samples.LongSwitch";

    /// <summary>Types, methods and fields with names that the texts of the models use themselves.</summary>
    private const string Words = "Diesis.Samples.Words.Array Diesis.Samples.Words.Nat Diesis.Samples.Words.Search";

    /// <summary>Structs and an object that say where their fields lie.</summary>
    private const string Placed = "Diesis.Samples.LongKey Diesis.Samples.KeyRange Diesis.Samples.PlacedCounter";

    /// <summary>Calculations with <c>double</c>, <c>float</c> and <c>decimal</c>, and questions about characters.</summary>
    private const string Reals = "Diesis.Samples.Doubles Diesis.Samples.Decimals Diesis.Samples.Batch Diesis.Samples.Mean Diesis.Samples.SortedNumbers Diesis.Samples.StaticReals Diesis.Samples.Rounding Diesis.Samples.SpansOfReals Diesis.Samples.Floats Diesis.Samples.Dot Diesis.Samples.Letters Diesis.Samples.Names";
    private const string BigIntegers = "Diesis.Samples.BigIntegers";

    /// <summary>What a dictionary has for a key. The model of a method that is given the dictionary has a condition.</summary>
    private const string Lookups = "Diesis.Samples.Lookups Diesis.Samples.Prices";

    /// <summary>A small number that is a <c>bool</c> on one way and nothing but a number on another one.</summary>
    private const string Meeting = "Diesis.Samples.MeetingWays";

    /// <summary>Calculations with a <c>long</c> that is 1 or 0 because of a condition.</summary>
    private const string WideBools = "Diesis.Samples.WideBools";

    /// <summary>Uses of an object that is null, where it is certain which exception comes. The models of two of them have a condition.</summary>
    private const string OneFailure = "Diesis.Samples.OneFailure";

    /// <summary>Structs that are filled field by field. The model of a method that reads one such struct and fills another has a condition.</summary>
    private const string Filled = "Diesis.Samples.FieldByField";
    private const string FilledWithReals = "Diesis.Samples.FieldByFieldOfReals";

    private static bool HasConditions(string type) => type is BigIntegers or Lookups or Written or OneFailure or Filled or FilledWithReals;

    /// <summary>Counts of bits. The kernel can calculate them, and so it can what a <c>double</c> is made of.</summary>
    private const string Bits = "Diesis.Samples.Bits Diesis.Samples.DoublesOfBits";

    /// <summary>Questions about the processor. Here it answers for itself, and with <c>DOTNET_EnableHWIntrinsic=0</c> .NET gives the other answer.</summary>
    private const string Processors = "Diesis.Samples.Processors";

    /// <summary>
    /// The one test that connects a model with the machine: the method runs in .NET, the kernel evaluates the model, and both have to end in the same way.
    /// </summary>
    [Theory]
    [InlineData(Integers, true, 40, 2000)]
    [InlineData(Integers, false, 40, 2000)]
    [InlineData(Corners, true, 40, 2000)]
    [InlineData(Corners, false, 40, 2000)]
    [InlineData(Wide, true, 60, 4000)]
    [InlineData(Wide, false, 60, 4000)]
    [InlineData(Loops, true, 12, 250)]
    [InlineData(Loops, false, 12, 250)]
    [InlineData(LoopNests, true, 8, 100)]
    [InlineData(LoopNests, false, 8, 100)]
    [InlineData(Arrays, true, 24, 1000)]
    [InlineData(Arrays, false, 24, 1000)]
    [InlineData(Places, true, 40, 2500)]
    [InlineData(Places, false, 40, 2500)]
    [InlineData(Lists, true, 24, 800)]
    [InlineData(Lists, false, 24, 800)]
    [InlineData(Generics, true, 40, 700)]
    [InlineData(Generics, false, 40, 700)]
    [InlineData(Derived, true, 40, 1000)]
    [InlineData(Derived, false, 40, 1000)]
    [InlineData(Written, true, 24, 400)]
    [InlineData(Written, false, 24, 400)]
    [InlineData(Meeting, true, 40, 450)]
    [InlineData(Meeting, false, 40, 450)]
    [InlineData(WideBools, true, 40, 550)]
    [InlineData(WideBools, false, 40, 550)]
    [InlineData(OneFailure, true, 40, 900)]
    [InlineData(OneFailure, false, 40, 900)]
    [InlineData(Filled, true, 24, 450)]
    [InlineData(Filled, false, 24, 450)]
    [InlineData(ArrayMethods, true, 24, 350)]
    [InlineData(ArrayMethods, false, 24, 350)]
    [InlineData(OfOneType, true, 24, 400)]
    [InlineData(OfOneType, false, 24, 400)]
    [InlineData(Handed, true, 24, 400)]
    [InlineData(InTwoWays, true, 24, 20)]
    [InlineData(Handed, false, 24, 400)]
    [InlineData(InTwoWays, false, 24, 20)]
    [InlineData(Equality, true, 24, 300)]
    [InlineData(Equality, false, 24, 300)]
    [InlineData(Nulls, true, 24, 600)]
    [InlineData(Nulls, false, 24, 600)]
    [InlineData(Statics, true, 24, 400)]
    [InlineData(Statics, false, 24, 400)]
    [InlineData(Functions, true, 24, 1000)]
    [InlineData(Functions, false, 24, 1000)]
    [InlineData(Attempts, true, 40, 1200)]
    [InlineData(Attempts, false, 40, 1200)]
    [InlineData(Conditions, true, 40, 900)]
    [InlineData(Conditions, false, 40, 900)]
    [InlineData(Records, true, 40, 500)]
    [InlineData(Records, false, 40, 500)]
    [InlineData(Recursions, true, 24, 300)]
    [InlineData(Recursions, false, 24, 300)]
    [InlineData(Queries, true, 24, 1000)]
    [InlineData(Queries, false, 24, 1000)]
    [InlineData(Spans, true, 40, 700)]
    [InlineData(Spans, false, 40, 700)]
    [InlineData(Parts, true, 40, 700)]
    [InlineData(Parts, false, 40, 700)]
    [InlineData(Texts, true, 40, 1500)]
    [InlineData(Texts, false, 40, 1500)]
    [InlineData(LongSwitch, true, 120, 40)]
    [InlineData(LongSwitch, false, 120, 40)]
    [InlineData(Words, true, 24, 100)]
    [InlineData(Words, false, 24, 100)]
    [InlineData(Placed, true, 60, 200)]
    [InlineData(Placed, false, 60, 200)]
    public void A_model_gives_what_the_compiled_method_gives(string type, bool optimized, int inputs, int atLeast)
    {
        string path = CompiledCodeSupport.Samples(optimized);
        CodeModels models = HasConditions(type) ? ModelsWithConditionsOf(path, type) : ModelsOf(path, type);
        // Both builds have one name, so each is loaded on its own.
        var context = LoadedCopies.New("samples");
        Assembly loaded = context.LoadFromAssemblyPath(path);
        int runs = 0;
        var wrong = new List<string>();
        CompiledCodeSupport.WithExport(CompiledCodeSupport.LibraryExport, export =>
        {
            (ExportFile file, TypeChecker checker) = (export.File, export.Checker);
            KernelTerms terms = CompiledCodeSupport.WithLoopsOfAtMost(3000, file, checker);
            CompiledCodeSupport.Declare(models.Structures, terms, file, checker);
            foreach (LeanDefinition model in models.Definitions)
                checker.AddDeclaration(ConstantKind.Definition, terms.Name(model.Name), [], terms.Of(model.Type), terms.Of(model.Value));

            var random = new Random(optimized ? 1 : 2);
            foreach ((MethodModel model, string name) in models.Methods)
            {
                if (model.Method.Assembly.Path != path || HasSpan(model)) continue;
                MethodBase compiled = CompiledCodeSupport.Loaded(loaded, model.Method);
                foreach (object?[] input in CompiledCodeSupport.Inputs(CompiledCodeSupport.LeavesOf(model, compiled), random, inputs))
                {
                    runs++;
                    string call = $"{model.Method.Display} on ({string.Join(", ", input)})";
                    (LeanTerm got, LeanTerm expected) = CompiledCodeSupport.Run(model, name, compiled, input, place => wrong.Add($"{call} changes {place}"));
                    if (!checker.IsDefEq(terms.Of(got), terms.Of(expected))) wrong.Add($"{call} gives {expected.Write()}");
                }
            }
        });
        Assert.True(wrong.Count == 0, $"{wrong.Count} of {runs}: {string.Join("\n", wrong.Take(5))}");
        Assert.True(runs > atLeast, $"only {runs} runs");
    }

    /// <summary>
    /// The same comparison without the kernel, which cannot calculate with <c>double</c> and <c>decimal</c>: .NET calculates on both sides, and what is compared is which
    /// calculations a model has, and in which order. All other samples are here once more with many more values.
    /// </summary>
    [Theory]
    [InlineData(Reals, true, 300, 14000)]
    [InlineData(Reals, false, 300, 14000)]
    [InlineData(BigIntegers, true, 300, 6000)]
    [InlineData(BigIntegers, false, 300, 6000)]
    [InlineData(Lookups, true, 300, 5000)]
    [InlineData(Lookups, false, 300, 5000)]
    [InlineData(Processors, true, 400, 800)]
    [InlineData(Processors, false, 400, 800)]
    [InlineData(Bits, true, 1000, 5000)]
    [InlineData(Bits, false, 1000, 5000)]
    [InlineData(Integers, true, 400, 15000)]
    [InlineData(Corners, true, 400, 14000)]
    [InlineData(Wide, true, 2500, 100000)]
    [InlineData(Loops, true, 60, 900)]
    [InlineData(LoopNests, true, 1000, 5000)]
    [InlineData(LoopNests, false, 1000, 5000)]
    [InlineData(Arrays, true, 200, 7000)]
    [InlineData(Places, true, 200, 7000)]
    [InlineData(Lists, true, 200, 7000)]
    [InlineData(Generics, true, 200, 3000)]
    [InlineData(Derived, true, 200, 5000)]
    [InlineData(Written, true, 200, 2500)]
    [InlineData(Written, false, 200, 2500)]
    [InlineData(Meeting, true, 400, 2900)]
    [InlineData(Meeting, false, 400, 2900)]
    [InlineData(WideBools, true, 400, 4200)]
    [InlineData(WideBools, false, 400, 4200)]
    [InlineData(OneFailure, true, 400, 5000)]
    [InlineData(OneFailure, false, 400, 5000)]
    [InlineData(Filled, true, 400, 7000)]
    [InlineData(Filled, false, 400, 7000)]
    [InlineData(FilledWithReals, true, 1000, 1500)]
    [InlineData(FilledWithReals, false, 1000, 1500)]
    [InlineData(ArrayMethods, true, 400, 4000)]
    [InlineData(ArrayMethods, false, 400, 4000)]
    [InlineData(OfOneType, true, 400, 6000)]
    [InlineData(OfOneType, false, 400, 6000)]
    [InlineData(Handed, true, 400, 6000)]
    [InlineData(InTwoWays, true, 400, 300)]
    [InlineData(Handed, false, 400, 6000)]
    [InlineData(InTwoWays, false, 400, 300)]
    [InlineData(Equality, true, 400, 4000)]
    [InlineData(Equality, false, 400, 4000)]
    [InlineData(Nulls, true, 400, 8000)]
    [InlineData(Nulls, false, 400, 8000)]
    [InlineData(Statics, true, 400, 6000)]
    [InlineData(Statics, false, 400, 6000)]
    [InlineData(Functions, true, 200, 7000)]
    [InlineData(Functions, false, 200, 7000)]
    [InlineData(Attempts, true, 1000, 25000)]
    [InlineData(Attempts, false, 1000, 25000)]
    [InlineData(Conditions, true, 1000, 20000)]
    [InlineData(Conditions, false, 1000, 20000)]
    [InlineData("Diesis.Samples.RecordsOfReals", true, 1000, 3000)]
    [InlineData("Diesis.Samples.RecordsOfReals", false, 1000, 3000)]
    [InlineData(Records, true, 1000, 12000)]
    [InlineData(Records, false, 1000, 12000)]
    [InlineData(Recursions, true, 200, 2500)]
    [InlineData(Recursions, false, 200, 2500)]
    [InlineData(Queries, true, 200, 5000)]
    [InlineData(Queries, false, 200, 5000)]
    [InlineData(QueriesOfAPart, true, 300, 5000)]
    [InlineData(QueriesOfAPart, false, 300, 5000)]
    [InlineData(QueriesOfReals, true, 300, 1000)]
    [InlineData(QueriesOfReals, false, 300, 1000)]
    [InlineData(QueriesInOrder, true, 300, 10000)]
    [InlineData(QueriesInOrder, false, 300, 10000)]
    [InlineData(QueriesOfTexts, true, 300, 5000)]
    [InlineData(QueriesOfTexts, false, 300, 5000)]
    [InlineData(QueriesInOrderOfReals, true, 1000, 3000)]
    [InlineData(QueriesInOrderOfReals, false, 1000, 3000)]
    [InlineData(Spans, true, 400, 4500)]
    [InlineData(Spans, false, 400, 4500)]
    [InlineData(Parts, true, 400, 4500)]
    [InlineData(Parts, false, 400, 4500)]
    [InlineData(Texts, true, 1000, 25000)]
    [InlineData(Texts, false, 1000, 25000)]
    [InlineData(LongSwitch, true, 1000, 250)]
    [InlineData(LongSwitch, false, 1000, 500)]
    [InlineData("Diesis.Samples.LettersOfAText", true, 1000, 1000)]
    [InlineData("Diesis.Samples.LettersOfAText", false, 1000, 1000)]
    public void Following_a_model_with_the_numbers_of_dotnet_gives_what_the_compiled_method_gives(string type, bool optimized, int inputs, int atLeast)
    {
        string path = CompiledCodeSupport.Samples(optimized);
        CodeModels models = HasConditions(type) ? ModelsWithConditionsOf(path, type) : ModelsOf(path, type);
        var runner = new ModelRunner(models);
        var context = LoadedCopies.New("samples");
        Assembly loaded = context.LoadFromAssemblyPath(path);
        var random = new Random(3);
        int runs = 0;
        var wrong = new List<string>();
        foreach ((MethodModel model, _) in models.Methods)
        {
            if (model.Method.Assembly.Path != path || HasSpan(model)) continue;
            MethodBase compiled = CompiledCodeSupport.Loaded(loaded, model.Method);
            foreach (object?[] input in CompiledCodeSupport.Inputs(CompiledCodeSupport.LeavesOf(model, compiled), random, inputs))
            {
                runs++;
                string call = $"{model.Method.Display} on ({string.Join(", ", input)})";
                (ModelValue[] given, ModelValue? result, string? exception) = CompiledCodeSupport.RunCompiled(model, compiled, input, place => wrong.Add($"{call} changes {place}"));
                if (!runner.Agrees(model, given, result, exception, out string ends)) wrong.Add($"{call}: the model {ends}, the method {exception ?? result?.Literal.ToString(System.Globalization.CultureInfo.InvariantCulture)}");
            }
        }
        Assert.True(wrong.Count == 0, $"{wrong.Count} of {runs}: {string.Join("\n", wrong.Take(5))}");
        Assert.True(runs > atLeast, $"only {runs} runs");
    }

    /// <summary>A prime tells such a name from the word. Without it, Lean would read <c>Array</c> in the class <c>Array</c> as the class.</summary>
    [Fact]
    public void A_name_that_is_a_word_of_the_models_has_a_prime()
    {
        CodeModels models = ModelsOf(CompiledCodeSupport.Samples(true), Words);
        Assert.Contains(models.Definitions, static d => d.Name == "Compiled.Diesis.Samples.Words.Array'.min'");
        string text = models.Write();
        Assert.Contains("structure Compiled.Diesis.Samples.Words.Array' where", text, StringComparison.Ordinal);
        Assert.Contains("  Bool' : Bool\n", text, StringComparison.Ordinal);
        Assert.Contains("(values : Array Compiled.Diesis.Samples.Words.Nat')", text, StringComparison.Ordinal);
        Assert.Contains(".Sum («given» «requires» «ensures» «throws» : BitVec 32) :", text, StringComparison.Ordinal);
        Assert.Equal("Array", LeanNames.Part("Array"));
        Assert.Equal("Compiled.X.Array'.Count", LeanNames.AsWritten("Compiled.X.Array'.Count"));
        Assert.Throws<NotModeledException>(static () => LeanNames.OfType("X.Array'"));
    }

    /// <summary>
    /// Lean has to make of the text of a model the term with which a proof is compared. With <c>DIESIS_SAMPLE_MODELS</c> set to a path, as
    /// <c>proving/scripts/compiled-code-library.sh</c> does, this test writes the text there in place of comparing what Lean made of it.
    /// </summary>
    [Fact]
    public void Lean_reads_the_text_of_each_model_as_the_term_that_is_compared()
    {
        CodeModels models = ModelsOf(CompiledCodeSupport.Samples(true), $"{Integers} {Corners} {Wide} {Bits} {Loops} {LoopNests} Diesis.Samples.Endless {Arrays} {Places} {Lists} {Generics} {Derived} {Functions} {Attempts} {Conditions} {Records} Diesis.Samples.RecordsOfReals {Recursions} Diesis.Samples.DeepRecursions {ArrayMethods} {Statics} {Reals} {Processors} {Spans} {Parts} {Texts} {Words} {Placed} {LongSwitch} {Nulls} {Equality} {OfOneType} {InTwoWays} {Handed}", $"{BigIntegers} {Written} {Lookups} {Filled} {FilledWithReals}");
        if (Environment.GetEnvironmentVariable("DIESIS_SAMPLE_MODELS") is { Length: > 0 } write)
        {
            File.WriteAllText(write, models.Write());
            return;
        }
        (ProvedCode? file, string reason) = ProofFile.Check(CompiledCodeSupport.Fixture($"samples-{LeanProfile.Version}.ndjson.gz"));
        Assert.True(file is not null, reason);
        Assert.Null(file.Differs(models.Structures, models.Definitions));
        Assert.True(models.Definitions.Count > 150);
    }

    [Theory]
    [InlineData(Integers)]
    [InlineData(Wide)]
    [InlineData(Loops)]
    [InlineData(LoopNests)]
    [InlineData(Arrays)]
    [InlineData(Places)]
    [InlineData(Lists)]
    [InlineData(Generics)]
    [InlineData(Derived)]
    [InlineData(Written)]
    [InlineData(Filled)]
    [InlineData(FilledWithReals)]
    [InlineData(ArrayMethods)]
    [InlineData(Spans)]
    [InlineData(Parts)]
    [InlineData(Statics)]
    [InlineData(Nulls)]
    [InlineData(OfOneType)]
    [InlineData(Handed)]
    [InlineData(Equality)]
    [InlineData(Functions)]
    [InlineData(Attempts)]
    [InlineData(Conditions)]
    [InlineData(Recursions)]
    [InlineData(Records)]
    [InlineData(Texts)]
    [InlineData(Reals)]
    [InlineData(BigIntegers)]
    [InlineData(Lookups)]
    [InlineData(Processors)]
    [InlineData(Bits)]
    [InlineData(Queries)]
    [InlineData(QueriesOfAPart)]
    [InlineData(QueriesOfReals)]
    [InlineData(QueriesInOrder)]
    [InlineData(QueriesInOrderOfReals)]
    [InlineData(QueriesOfTexts)]
    public void A_method_has_one_model_however_the_compiler_wrote_it(string type)
        => Assert.Equal((HasConditions(type) ? ModelsWithConditionsOf(CompiledCodeSupport.Samples(true), type) : ModelsOf(CompiledCodeSupport.Samples(true), type)).Write(),
            (HasConditions(type) ? ModelsWithConditionsOf(CompiledCodeSupport.Samples(false), type) : ModelsOf(CompiledCodeSupport.Samples(false), type)).Write());

    /// <summary>What a person or an agent begins with. Hours of work may be in the file later, so it is written once.</summary>
    [Fact]
    public void The_start_of_a_proof_has_an_open_theorem_for_each_method_that_was_named_and_is_written_once()
    {
        string folder = Directory.CreateTempSubdirectory("diesis-start-").FullName;
        try
        {
            string[] args = [CompiledCodeSupport.Samples(true), "Diesis.Samples.Integers.Clamp", "Diesis.Samples.Integers.Guarded", "Diesis.Samples.Loops.Gcd", "--out", folder, "--start", "Start.lean"];
            Assert.Equal(Diesis.Cli.CheckExport.ExitAccepted, ModelCommand.Run(args, static (_, run) => run()));
            string path = Path.Combine(folder, "Start.lean");
            string text = File.ReadAllText(path);
            Assert.StartsWith("import Compiled\nimport DotnetPatterns\nopen Dotnet\n\n/-- Say here in words what `int Diesis.Samples.Integers.Clamp(int x, int lo, int hi)` gives, for all arguments. -/\n"
                + "theorem Diesis.Samples.Integers.Clamp_is_right (x lo hi : BitVec 32) :\n    (Compiled.Diesis.Samples.Integers.Clamp x lo hi).returns fun r => sorry := by\n", text, StringComparison.Ordinal);
            Assert.Equal(3, text.Split("\ntheorem ").Length - 1);
            Assert.Contains("simp only [Compiled.Diesis.Samples.Integers.Require, Compiled.Diesis.Samples.Integers.Guarded, ", text, StringComparison.Ordinal);
            Assert.Contains("One round is Compiled.Diesis.Samples.Loops.Gcd.loop1\n", text, StringComparison.Ordinal);
            Assert.DoesNotContain("r.1, r.2", text, StringComparison.Ordinal);

            File.WriteAllText(path, "work");
            Assert.Equal(Diesis.Cli.CheckExport.ExitRefused, ModelCommand.Run(args, static (_, run) => run()));
            Assert.Equal("work", File.ReadAllText(path));
            Assert.Equal(Diesis.Cli.CheckExport.ExitUsage, ModelCommand.Run([args[0], args[1], "--start", "Start.lean"], static (_, run) => run()));
        }
        finally
        {
            Directory.Delete(folder, recursive: true);
        }
    }

    /// <summary>The test project may be for another .NET than diesis, and a method of .NET can have another body there.</summary>
    [Fact]
    public void The_code_of_net_comes_from_the_version_that_the_test_project_is_for()
    {
        string folder = Directory.CreateTempSubdirectory("diesis-dotnet-").FullName;
        try
        {
            string own = CompiledCodeSupport.Samples(true), other = Path.Combine(folder, "Diesis.Samples.dll");
            byte[] code = File.ReadAllBytes(own);
            string mine = $".NETCoreApp,Version=v{Environment.Version.ToString(2)}";
            int at = code.AsSpan().IndexOf(Encoding.ASCII.GetBytes(mine));
            Assert.True(at > 0, mine);
            Encoding.ASCII.GetBytes("12").CopyTo(code, at + mine.Length - 4);
            File.WriteAllBytes(other, code);

            Assert.Null(CodeLibrary.OtherDotnet(own, null));
            foreach (string version in (string[])["11.0.7", "12.0.2", "12.0.10", "12.0.11-rc.1", "12.1.0", "not a version"]) Directory.CreateDirectory(Path.Combine(folder, "shared", version));
            Assert.Equal(Path.Combine(folder, "shared", "12.0.10"), CodeLibrary.OtherDotnet(other, Path.Combine(folder, "shared")));

            string message = Assert.Throws<DirectoryNotFoundException>(() => ModelCommand.Run([other, "Diesis.Samples.Integers.Clamp"], static (_, run) => run())).Message;
            Assert.Contains("is for .NET 12.0, and that is not installed", message, StringComparison.Ordinal);
            string runtime = Path.GetDirectoryName(typeof(object).Assembly.Location)!;
            Assert.Equal(Diesis.Cli.CheckExport.ExitAccepted, ModelCommand.Run([other, "Diesis.Samples.Integers.Clamp", "--framework", runtime, "--out", Path.Combine(folder, "models")], static (_, run) => run()));
        }
        finally
        {
            Directory.Delete(folder, recursive: true);
        }
    }

    /// <summary>A person reads digits in a proof, and the machine has bits.</summary>
    [Theory]
    [InlineData("0")]
    [InlineData("1.25")]
    [InlineData("-1.250")]
    [InlineData("0.0000000000000000000000000001")]
    [InlineData("-79228162514264337593543950335")]
    [InlineData("7.9228162514264337593543950335")]
    public void The_digits_of_a_decimal_in_a_model_are_the_bits_that_dotnet_has(string digits)
    {
        decimal number = decimal.Parse(digits, System.Globalization.CultureInfo.InvariantCulture);
        int[] parts = decimal.GetBits(number);
        UInt128 bits = new((ulong)(uint)parts[3] << 32 | (uint)parts[2], (ulong)(uint)parts[1] << 32 | (uint)parts[0]);
        LeanTerm written = LeanSyntax.Of(new ModelValues().Real(ModelType.Decimal, bits), []);
        CompiledCodeSupport.WithExport(CompiledCodeSupport.LibraryExport, export =>
        {
            (ExportFile file, TypeChecker checker) = (export.File, export.Checker);
            var terms = new KernelTerms(file.Exprs, file.Names);
            LeanTerm Exact(UInt128 of) => LeanTerm.Apply(LeanTerm.Const("Dotnet.Decimal.mk"), LeanTerm.Apply(LeanTerm.Const("BitVec.ofNat"), LeanSyntax.Nat(128), LeanSyntax.Nat((System.Numerics.BigInteger)of)));
            Assert.True(checker.IsDefEq(terms.Of(written), terms.Of(Exact(bits))));
            Assert.False(checker.IsDefEq(terms.Of(written), terms.Of(Exact(bits ^ 1))));
            Assert.Equal(digits + "m", new StatementText(file.Exprs, file.Names, static _ => null).Of(terms.Of(written)));
        });
    }

    /// <summary>Many bits stand for no number, and in Lean they are different values. Only those that C# writes for <c>double.NaN</c> and <c>float.NaN</c> are shown so.</summary>
    [Theory]
    [InlineData("Double", 0x3ff4000000000000UL, "1.25d")]
    [InlineData("Double", 0xfff8000000000000UL, "NaNd")]
    [InlineData("Double", 0x7ff8000000000000UL, null)]
    [InlineData("Double", 0x7ff0000000000001UL, null)]
    [InlineData("Single", 0x3fa00000UL, "1.25f")]
    [InlineData("Single", 0xffc00000UL, "NaNf")]
    [InlineData("Single", 0x7fc00000UL, null)]
    [InlineData("Single", 0x7f800001UL, null)]
    public void A_double_or_float_is_shown_as_the_number_that_its_bits_stand_for(string type, ulong bits, string? shown)
        => CompiledCodeSupport.WithExport(CompiledCodeSupport.LibraryExport, export =>
        {
            LeanTerm number = LeanTerm.Apply(LeanTerm.Const($"Dotnet.{type}.mk"), LeanTerm.Apply(LeanTerm.Const("BitVec.ofNat"), LeanSyntax.Nat(type == "Double" ? 64 : 32), LeanSyntax.Nat((System.Numerics.BigInteger)bits)));
            string text = new StatementText(export.File.Exprs, export.File.Names, static _ => null).Of(new KernelTerms(export.File.Exprs, export.File.Names).Of(number));
            if (shown is null) Assert.DoesNotContain("NaN", text, StringComparison.Ordinal);
            else Assert.Equal(shown, text);
        });

    /// <summary>With one name for both, a theorem about one would count for a test of the other.</summary>
    [Fact]
    public void Methods_that_differ_only_in_what_they_give_have_two_names()
    {
        string text = ModelsOf(CompiledCodeSupport.Samples(true), "Diesis.Samples.Weight").Write();
        Assert.Contains(".Weight.op_Explicit_Diesis_Samples_Weight_to_int ", text, StringComparison.Ordinal);
        Assert.Contains(".Weight.op_Explicit_Diesis_Samples_Weight_to_long ", text, StringComparison.Ordinal);
        using CodeLibrary library = CodeLibrary.Beside(CompiledCodeSupport.Samples(true));
        CodeAssembly assembly = library.Open(CompiledCodeSupport.Samples(true));
        Assert.Equal(["Diesis.Samples.Weight.op_Explicit(Diesis.Samples.Weight) to int", "Diesis.Samples.Weight.op_Explicit(Diesis.Samples.Weight) to long"],
            CodeModels.Find(assembly, "Diesis.Samples.Weight.op_Explicit").Select(static m => m.Display));
    }

    /// <summary>What does not change in a loop is handed to it, and what no round uses is not there at all.</summary>
    [Fact]
    public void A_loop_carries_what_changes_and_what_is_used()
    {
        string text = ModelsOf(CompiledCodeSupport.Samples(true), Loops + ".Dead").Write();
        Assert.Contains("def Compiled.Diesis.Samples.Loops.Dead (_n : BitVec 32) :", text, StringComparison.Ordinal);
        Assert.Contains("Loops.Dead.loop1 (x1 x2 : BitVec 32) :", text, StringComparison.Ordinal);
    }

    /// <summary>Whether a question needs several lines was found by writing it out, for every question around it again: thirty would have taken hours.</summary>
    [Fact]
    public async Task Questions_inside_each_other_are_written_at_once()
    {
        CodeModels models = ModelsOf(CompiledCodeSupport.Samples(true), Loops + ".Questions");
        string text = await Task.Run(models.Write).WaitAsync(TimeSpan.FromSeconds(30));
        Assert.Contains("32#32", text, StringComparison.Ordinal);
        // One that needs several lines begins on its own.
        Assert.DoesNotContain("then if", text, StringComparison.Ordinal);
    }

    /// <summary>The text of a model is made from forms with numbered places, and here a number has two digits.</summary>
    [Fact]
    public void A_loop_with_more_variables_than_digits_hands_on_each_of_them()
    {
        string text = ModelsOf(CompiledCodeSupport.Samples(true), Loops + ".Twelve").Write();
        System.Text.RegularExpressions.Match start = System.Text.RegularExpressions.Regex.Match(text, @"\((\d+#32, ){11}\d+#32\)");
        Assert.True(start.Success, text);
        // They all begin with another number.
        Assert.Equal(12, start.Value.Trim('(', ')').Split(", ").Distinct().Count());
        Assert.DoesNotContain("}", text, StringComparison.Ordinal);
    }

    [Fact]
    public void A_loop_inside_of_another_says_where_it_is()
        => Assert.Contains("/-- One round of loop 1.1 in `int Diesis.Samples.Loops.NestedOut(int n)` -/\ndef Compiled.Diesis.Samples.Loops.NestedOut.loop1.loop1 ",
            ModelsOf(CompiledCodeSupport.Samples(true), Loops + ".NestedOut").Write(), StringComparison.Ordinal);

    [Fact]
    public void A_method_without_an_end_has_a_model_that_says_so()
        => Assert.Contains("Dotnet.loop", ModelsOf(CompiledCodeSupport.Samples(true), "Diesis.Samples.Endless.Forever").Write(), StringComparison.Ordinal);

    [Theory]
    [InlineData("Itself", "a method that calls itself")]
    [InlineData("Short", "the instruction conv.u4 with a float")]
    [InlineData("Static", "a static field that can change")]
    [InlineData("Generic", "a generic method or type without its type arguments")]
    [InlineData("Reference", "a reference, a pointer or a type parameter")]
    [InlineData("MayBeOne", "two references that may be to one place")]
    [InlineData("MayBeInside", "two references that may be to one place")]
    [InlineData("ArraysMayBeOne", "two references that may be to one place")]
    [InlineData("MayBeOfTheClassBelow", "two references that may be to one place")]
    [InlineData("MayBeOfTheClassAbove", "two references that may be to one place")]
    [InlineData("MayBeAFieldForAll", "two references that may be to one place")]
    [InlineData("MayBeAFieldForFriends", "two references that may be to one place")]
    [InlineData("CopiesWithItsArray", "a copy of a struct that has an array or object")]
    [InlineData("ChangesTheArrayOfACopy", "a copy of a struct that has an array or object")]
    [InlineData("ChangesBesideAnArray", "a change in a struct that has an array or object")]
    [InlineData("MayBeAnElement", "two references that may be to one place")]
    [InlineData("MayBeTheField", "two references that may be to one place")]
    [InlineData("KeepsAnother", "a field for an array or object that others have")]
    [InlineData("IsShared", "a field for an array or object that others have")]
    [InlineData("TwoDimensions", "a reference, a pointer or a type parameter")]
    [InlineData("Alternating", "a loop that changes which array or object a variable has")]
    [InlineData("Overlaid", "a type with a layout of its own")]
    [InlineData("Owner", "the field Owner (the type object)")]
    [InlineData("Written", "the instruction stind.ref")]
    [InlineData("Boxed", "the type object")]
    [InlineData("Native", "the type nint")]
    public void What_has_no_exact_model_is_refused_by_name(string method, string construct)
    {
        foreach (bool optimized in new[] { true, false })
        {
            var problem = Assert.Throws<NotModeledException>(() => ModelsOf(CompiledCodeSupport.Samples(optimized), "Diesis.Samples.Refused." + method));
            Assert.Equal(construct, problem.Construct);
            Assert.Contains(method, problem.Message, StringComparison.Ordinal);
        }
    }

    [Theory]
    [InlineData("SameObject", "a comparison of objects")]
    [InlineData("ByReference", "a comparison of objects")]
    [InlineData("Compared", "a comparison of objects")]
    [InlineData("Shared", "a method that the runtime replaces")]
    [InlineData("Interned", "a method that the runtime replaces")]
    [InlineData("ComparedToo", "the method System.String.CompareTo(string)")]
    [InlineData("WithoutCase", "the method System.String.Equals(string, string, System.StringComparison) with another comparison than StringComparison.Ordinal")]
    [InlineData("ByLanguage", "the method System.String.Equals(string, System.StringComparison) with another comparison than StringComparison.Ordinal")]
    [InlineData("BySomeRule", "the method System.String.Equals(string, string, System.StringComparison) with another comparison than StringComparison.Ordinal")]
    [InlineData("Starts", "the method System.String.StartsWith(string)")]
    [InlineData("StartsByLanguage", "the method System.String.StartsWith(string, System.StringComparison) with another comparison than StringComparison.Ordinal")]
    [InlineData("Upper", "the method System.String.ToUpper()")]
    [InlineData("UpperInvariant", "the method System.String.ToUpperInvariant()")]
    [InlineData("Repeated", "the method System.String.new(char[], int, int)")]
    [InlineData("UpperOfOne", "a type with a static constructor")]
    [InlineData("Hashed", "a call that may be of another method")]
    [InlineData("HashOf", "the method System.Collections.Generic.EqualityComparer<System.Type>.get_Default()")]
    [InlineData("Shown", "the method System.String.GetRawStringData()")]
    [InlineData("ByObject", "a call that may be of another method")]
    [InlineData("AsObject", "the type object")]
    [InlineData("IsText", "a test whether an object is a string")]
    [InlineData("FromObject", "a test whether an object is a string")]
    [InlineData("OfNumber", "a text that is not known")]
    public void What_a_model_cannot_say_about_texts_is_refused_by_name(string method, string construct)
    {
        // The code of .NET that makes the letters large is another one on Windows, with a buffer that is not cleared in its static constructor.
        if (OperatingSystem.IsWindows() && method == "UpperOfOne") construct = "a static constructor with memory that is not cleared";
        foreach (bool optimized in new[] { true, false })
            Assert.Equal(construct, Assert.Throws<NotModeledException>(() => ModelsOf(CompiledCodeSupport.Samples(optimized), "Diesis.Samples.RefusedTexts." + method)).Construct);
    }

    [Theory]
    [InlineData("Made")]
    [InlineData("LengthOfMade")]
    public void A_text_that_is_put_together_from_numbers_is_refused(string method)
    {
        foreach (bool optimized in new[] { true, false })
            Assert.Throws<NotModeledException>(() => ModelsOf(CompiledCodeSupport.Samples(optimized), "Diesis.Samples.RefusedTexts." + method));
    }

    [Theory]
    [InlineData("GivesEnumerator", "an enumerator that is given back")]
    [InlineData("PayOne", "a change of an object in an array")]
    [InlineData("SetOne", "a change in a list while a loop goes through it")]
    [InlineData("OneOfThem", "two references that may be to one place")]
    [InlineData("Keep", "an array or object that others have in a list or dictionary")]
    [InlineData("ReplacesARow", "a change in a list of objects that can change")]
    [InlineData("IsFirstThere", "a test whether a field is null")]
    [InlineData("WhileGoing", "a change in a list while a loop goes through it")]
    [InlineData("Twins", "two references that may be to one place")]
    [InlineData("TwinOfRows", "two references that may be to one place")]
    [InlineData("TwinOfArray", "two references that may be to one place")]
    [InlineData("Sorted", "the method System.Collections.Generic.List<System.Decimal>.Sort()")]
    [InlineData("SameSpot", "a comparison of objects")]
    [InlineData("Room", "a new array of objects")]
    [InlineData("Caught", "a call that can fail in a try block")]
    public void What_a_model_cannot_say_about_lists_is_refused_by_name(string method, string construct)
    {
        foreach (bool optimized in new[] { true, false })
            Assert.Equal(construct, Assert.Throws<NotModeledException>(() => ModelsOf(CompiledCodeSupport.Samples(optimized), "Diesis.Samples.RefusedLists." + method)).Construct);
    }

    [Theory]
    [InlineData("KeptNull", "a field for an array or object that others have")]
    [InlineData("KeptNullAsked", "a field for an array or object that others have")]
    [InlineData("CallsItselfWithNull", "a method that calls itself with a place, an array or an object")]
    [InlineData("OfNoFunction", "an argument that is null")]
    [InlineData("Turned", "two references that may be to one place")]
    [InlineData("ByReference", "a reference to a reference")]
    [InlineData("AskedInAnArray", "a new array of objects")]
    [InlineData("AskedTooEarly", "the use of a field that may be null")]
    [InlineData("AskedTooEarlyToo", "the field Things that is null")]
    [InlineData("AskedInAProperty", "a struct with an array or object that is cleared")]
    [InlineData("AskedInAMethod", "a struct with an array or object that is cleared")]
    [InlineData("UsedForNothing", "a struct with an array or object that is cleared")]
    [InlineData("Shared", "a field for an array or object that others have")]
    [InlineData("UnmarkedAny", "a test whether a field is null")]
    [InlineData("LastGiven", "a loop that gives a variable an object that may be null")]
    [InlineData("LastInAField", "a loop that gives a variable an object that may be null")]
    [InlineData("GoneAfterOne", "a loop that gives a variable an object that may be null")]
    [InlineData("LastOfTheInner", "a loop that gives a variable an object that may be null")]
    public void What_a_model_cannot_say_about_null_is_refused_by_name(string method, string construct)
    {
        foreach (bool optimized in new[] { true, false })
            Assert.Equal(construct, Assert.Throws<NotModeledException>(() => ModelsOf(CompiledCodeSupport.Samples(optimized), "Diesis.Samples.RefusedNulls." + method)).Construct);
    }

    [Theory]
    [InlineData("OneOfTwo")]
    [InlineData("ANewOneOrThis")]
    [InlineData("OneInAnArray")]
    [InlineData("AsItsBase")]
    public void A_result_that_may_be_one_of_several_is_refused_by_name(string method)
    {
        foreach (bool optimized in new[] { true, false })
            Assert.Equal("a result that the caller may have already", Assert.Throws<NotModeledException>(() => ModelsOf(CompiledCodeSupport.Samples(optimized), "Diesis.Samples.RefusedHandedBack." + method)).Construct);
    }

    [Theory]
    [InlineData("OfTwoTypes", "the instruction isinst")]
    [InlineData("IsText", "a test whether an object is a string")]
    [InlineData("IsArray", "a test whether an object is a int[]")]
    [InlineData("IsRules", "a test whether an object is a Diesis.Samples.IRules")]
    [InlineData("CastNumber", "the instruction unbox.any")]
    [InlineData("AreOne", "a comparison of objects")]
    [InlineData("OfUnknown", "an object of a type that is not known")]
    [InlineData("HandedOn", "an object of a type that is not known")]
    [InlineData("SameType", "the type object")]
    public void What_a_model_cannot_say_about_an_object_of_any_type_is_refused_by_name(string method, string construct)
    {
        foreach (bool optimized in new[] { true, false })
            Assert.Equal(construct, Assert.Throws<NotModeledException>(() => ModelsOf(CompiledCodeSupport.Samples(optimized), "Diesis.Samples.RefusedTested." + method)).Construct);
    }

    /// <summary>Null and an object of another type are one case, unless the method can tell them apart.</summary>
    [Theory]
    [InlineData("Mark.Equals(object)", "(obj : Option Compiled.Diesis.Samples.Mark)", "For `obj`, `none` is null or any object that is not of the type `Diesis.Samples.Mark`")]
    [InlineData("Tested.IsAbove", "(obj : Option (BitVec 32)) (limit : BitVec 32)", "For `obj`, `none` is null or any object that is not of the type `int`")]
    [InlineData("Tested.Which", "(obj : Option (Option Compiled.Diesis.Samples.Badge))", "For `obj`, `none` is null, and `some none` is any object that is not of the type `Diesis.Samples.Badge`")]
    [InlineData("Tested.CastMark", "(obj : Option (Option Compiled.Diesis.Samples.Mark))", "`some none` is any object that is not of the type `Diesis.Samples.Mark`")]
    public void A_model_says_which_objects_have_no_value_in_it(string method, string parameters, string remark)
    {
        foreach (bool optimized in new[] { true, false })
        {
            string text = ModelsOf(CompiledCodeSupport.Samples(optimized), "Diesis.Samples." + method).Write();
            Assert.Contains(parameters, text, StringComparison.Ordinal);
            Assert.Contains(remark, text, StringComparison.Ordinal);
        }
    }

    [Theory]
    [InlineData("IsOne")]
    [InlineData("AreTwo")]
    [InlineData("Below")]
    [InlineData("Compare")]
    [InlineData("SameWeight")]
    [InlineData("OnceMore")]
    public void A_question_about_one_object_whose_answer_matters_is_refused(string method)
    {
        foreach (bool optimized in new[] { true, false })
            Assert.Equal("a comparison of objects", Assert.Throws<NotModeledException>(() => ModelsOf(CompiledCodeSupport.Samples(optimized), "Diesis.Samples.RefusedEquality." + method)).Construct);
    }

    [Theory]
    [InlineData("OfFigures", "a call that may be of another method")]
    [InlineData("OfSquares", "a comparison of objects")]
    [InlineData("OfOpen", "a call that may be of another method")]
    [InlineData("WithOpen", "a call that may be of another method")]
    [InlineData("WithFriendly", "a call that may be of another method")]
    [InlineData("CountIfSame", "two references that may be to one place")]
    [InlineData("OfOdd", "a record that may not be equal to itself")]
    [InlineData("OfUnknownText", "a text that is not known")]
    [InlineData("OfReal", "the method System.Collections.Generic.EqualityComparer<double>.get_Default()")]
    [InlineData("WithAnArray", "the method System.Collections.Generic.EqualityComparer<int[]>.get_Default()")]
    [InlineData("WithAnObject", "the method System.Collections.Generic.EqualityComparer<Diesis.Samples.Envelope>.get_Default()")]
    [InlineData("OfAClassBelow", "the method System.Collections.Generic.EqualityComparer<Diesis.Samples.Farthing>.get_Default()")]
    [InlineData("UnderTheNameAbove", "a call that may be of another method")]
    [InlineData("MadeUnderTheNameAbove", "a call that may be of another method")]
    [InlineData("HandedOverUnderTheNameAbove", "a call that may be of another method")]
    [InlineData("WithAnOdd", "a record that may not be equal to itself")]
    public void What_a_model_cannot_say_about_a_record_is_refused_by_name(string method, string construct)
    {
        foreach (bool optimized in new[] { true, false })
        {
            string got = Assert.Throws<NotModeledException>(() => ModelsOf(CompiledCodeSupport.Samples(optimized), "Diesis.Samples.RefusedRecords." + method)).Construct;
            Assert.True(construct == got, got);
        }
    }

    [Theory]
    [InlineData("Turn", "a method that calls itself")]
    [InlineData("OfArray", "a method that calls itself with a place, an array or an object")]
    [InlineData("ByPlace", "a method that calls itself with a place, an array or an object")]
    [InlineData("Nothing", "a method that calls itself and does not return a plain value")]
    [InlineData("GivesArray", "a method that calls itself and does not return a plain value")]
    [InlineData("InLoop", "a method that calls itself in a loop or after one")]
    [InlineData("AfterLoop", "a method that calls itself in a loop or after one")]
    [InlineData("InTry", "a method that calls itself in a try block")]
    [InlineData("OfText", "a method that calls itself with a place, an array or an object")]
    [InlineData("OfObject", "a method that calls itself with a place, an array or an object")]
    [InlineData("OfAnotherObject", "a method that calls itself with a place, an array or an object")]
    [InlineData("CaughtAround", "a call that can fail in a try block")]
    public void What_a_model_cannot_say_about_a_method_that_calls_itself_is_refused_by_name(string method, string construct)
    {
        foreach (bool optimized in new[] { true, false })
        {
            string got = Assert.Throws<NotModeledException>(() => ModelsOf(CompiledCodeSupport.Samples(optimized), "Diesis.Samples.RefusedRecursions." + method)).Construct;
            Assert.True(construct == got, got);
        }
    }

    /// <summary>In .NET itself these are instructions of the processor, and their code says only that they are themselves. The .NET of another processor throws there.</summary>
    [Fact]
    public void A_method_of_dotnet_that_calls_itself_has_no_model()
    {
        using CodeLibrary library = CodeLibrary.Beside(CompiledCodeSupport.Samples(true));
        IReadOnlyList<CilMethod> found = CodeModels.Find(library.Open(CompiledCodeSupport.Samples(true)), RuntimeInformation.ProcessArchitecture == Architecture.Arm64
            ? "System.Runtime.Intrinsics.Arm.ArmBase.LeadingZeroCount, System.Private.CoreLib" : "System.Runtime.Intrinsics.X86.Bmi1.AndNot, System.Private.CoreLib");
        Assert.NotEmpty(found);
        // The one of Arm is there for numbers of the size of a pointer, too, and those have no model at all.
        Assert.All(found, static m => Assert.Equal(m.Parameters[0].Type.Text is ("nint" or "nuint") and var size ? "the type " + size : "a method that calls itself",
            Assert.Throws<NotModeledException>(() => new CodeModels().Add(m)).Construct));
        Assert.Contains(found, static m => m.Parameters[0].Type.Text is not ("nint" or "nuint"));
    }

    [Theory]
    [InlineData("CallsWhatFails", "a call that can fail in a try block")]
    [InlineData("CallsWhatChanges", "a call that can fail in a try block")]
    [InlineData("CallsThenFinally", "a call that can fail in a try block")]
    [InlineData("OfDecimal", "a call that can fail in a try block")]
    [InlineData("AnyLength", "a new array of any length where the end of the memory is caught")]
    [InlineData("AnyCapacity", "a new array of any length where the end of the memory is caught")]
    [InlineData("Number", "a reference that is not known")]
    [InlineData("InTheLast", "a try block in a finally block")]
    [InlineData("Locked", "a method that the runtime replaces")]
    public void What_a_model_cannot_say_about_a_caught_exception_is_refused_by_name(string method, string construct)
    {
        foreach (bool optimized in new[] { true, false })
        {
            string got = Assert.Throws<NotModeledException>(() => ModelsOf(CompiledCodeSupport.Samples(optimized), "Diesis.Samples.RefusedAttempts." + method)).Construct;
            Assert.True(construct == got, got);
        }
    }

    [Theory]
    [InlineData("OfTheCaller", "an array or object that others have in a list or dictionary")]
    [InlineData("TwoKeys", "an array or object that others have in a list or dictionary")]
    [InlineData("ChangedLater", "a change in an array or object that a list or dictionary has")]
    [InlineData("ChangedNextRound", "a loop that changes which array or object a variable has")]
    [InlineData("MaybeChangedLater", "a change in an array or object that a list or dictionary has")]
    [InlineData("ChangedByACall", "a change in an array or object that a list or dictionary has")]
    [InlineData("ChangedInAField", "a field for an array or object that others have")]
    [InlineData("Nothing", "a null in a list or dictionary")]
    [InlineData("KeyOfTheCaller", "a key that is no text written in the code")]
    [InlineData("EitherKey", "a key that is no text written in the code")]
    [InlineData("KeyOfTheRound", "a key that is no text written in the code")]
    [InlineData("KeyOfOneWay", "a key that is no text written in the code")]
    [InlineData("HalfALetter", "a key with half of a letter")]
    [InlineData("ByDouble", "a dictionary with keys of the type double")]
    [InlineData("IsThereBehindTheInterface", "the method System.Collections.Generic.IDictionary<string, int>.ContainsKey(string)")]
    [InlineData("GetBehindTheInterface", "the method System.Collections.Generic.IDictionary<string, int>.get_Item(string)")]
    [InlineData("AddOneBehindTheInterface", "the method System.Collections.Generic.IDictionary<string, int>.Add(string, int)")]
    [InlineData("GetByAnyKey", "a key that is no text written in the code")]
    [InlineData("GetFromAnArray", "an array or object that is found in a dictionary")]
    [InlineData("GetFromAnObject", "an array or object that is found in a dictionary")]
    [InlineData("GetFromAFixedObject", "an array or object that is found in a dictionary")]
    [InlineData("Take", "the method System.Collections.Generic.Dictionary<int, int>.Remove(int)")]
    [InlineData("NobodyToSayIt", "a dictionary that may have a comparer of its own")]
    [InlineData("OfAStaticField", "a static constructor with a result that the caller may have already")]
    [InlineData("All", "a call that may be of another method")]
    [InlineData("WithComparer", "a result that the caller may have already")]
    [InlineData("ChangesOneInside", "two references that may be to one place")]
    [InlineData("UsesWhatIsKept", "a result that the caller may have already")]
    [InlineData("RowChangedLater", "a change in an array or object that a list or dictionary has")]
    [InlineData("RowOfTheCaller", "an array or object that others have in a list or dictionary")]
    public void What_a_model_cannot_say_about_dictionaries_is_refused_by_name(string method, string construct)
    {
        foreach (bool optimized in new[] { true, false })
            Assert.Equal(construct, Assert.Throws<NotModeledException>(() => ModelsOf(CompiledCodeSupport.Samples(optimized), "Diesis.Samples.RefusedDictionaries." + method)).Construct);
    }

    [Theory]
    [InlineData("ToLonger", "a copy into an array of another type")]
    [InlineData("ToOtherSign", "a copy into an array of another type")]
    [InlineData("OfRows", "a new array of objects")]
    [InlineData("ByAName", "the method System.Array.Sort<string>(string[])")]
    [InlineData("WithLongNumbers", "the method System.Array.Copy(System.Array, System.Array, long)")]
    [InlineData("SortsDecimals", "the method System.Array.Sort<System.Decimal>(System.Decimal[])")]
    [InlineData("SortsDecimalsInASpan", "the method System.MemoryExtensions.Sort<System.Decimal>(System.Span<System.Decimal>)")]
    [InlineData("IntoTheCallers", "two references that may be to one place")]
    [InlineData("AddsRows", "an array or object that others have in a list or dictionary")]
    [InlineData("AddsSacks", "an array or object that others have in a list or dictionary")]
    [InlineData("FindsARow", "a new array of objects")]
    [InlineData("FindsMoney", "the method System.Array.IndexOf<Diesis.Samples.Money>(Diesis.Samples.Money[], Diesis.Samples.Money)")]
    [InlineData("FindsANumber", "the method System.Array.IndexOf<double>(double[], double)")]
    [InlineData("FindsAnObject", "the method System.Array.IndexOf(System.Array, object)")]
    [InlineData("FindsTheLastBefore", "the method System.Array.LastIndexOf<int>(int[], int, int)")]
    [InlineData("TurnsRows", "a new array of objects")]
    [InlineData("TurnsAListOfRows", "a change in a list of objects that can change")]
    [InlineData("ClearsRows", "a new array of objects")]
    [InlineData("HasASack", "a copy of a struct that has an array or object")]
    [InlineData("WhileWalking", "a change in a list while a loop goes through it")]
    public void What_a_method_of_an_array_does_that_has_no_exact_model_is_refused_by_name(string method, string construct)
    {
        foreach (bool optimized in new[] { true, false })
            Assert.Equal(construct, Assert.Throws<NotModeledException>(() => ModelsOf(CompiledCodeSupport.Samples(optimized), "Diesis.Samples.RefusedArrayMethods." + method)).Construct);
    }

    [Theory]
    [InlineData("RefusedFunctions.OfTheCaller", "a delegate")]
    [InlineData("RefusedFunctions.OutOfAField", "a static field whose value takes more than a calculation")]
    [InlineData("RefusedFunctions.KeptForLater", "a static field that can change")]
    [InlineData("RefusedFunctions.SharedByAll", "a static field that can change")]
    [InlineData("RefusedFunctions.Given", "a delegate that is given back")]
    [InlineData("RefusedFunctions.ChangesInTheLoop", "a loop that changes which array or object a variable has")]
    [InlineData("RefusedFunctions.WithAnArrayOfTheCaller", "a field for an array or object that others have")]
    [InlineData("RefusedFunctions.OfAStruct", "a delegate for a method of a struct or of no object")]
    [InlineData("Turner.Alternates", "two references that may be to one place")]
    [InlineData("Helpers.Into", "two references that may be to one place")]
    [InlineData("RefusedApart.OneArray", "two references that may be to one place")]
    [InlineData("RefusedApart.TwoOfTheCaller", "two references that may be to one place")]
    [InlineData("RefusedApart.AFieldAndAnArray", "two references that may be to one place")]
    [InlineData("RefusedApart.OneOfTwoFields", "two references that may be to one place")]
    [InlineData("RefusedApart.TwoFields", "two references that may be to one place")]
    [InlineData("RefusedApart.TheOldArray", "two references that may be to one place")]
    [InlineData("RefusedApart.OneVariable", "two references that may be to one place")]
    [InlineData("RefusedApart.TwoElements", "two references that may be to one place")]
    [InlineData("RefusedApart.ElementsOfANewArray", "two references that may be to one place")]
    [InlineData("RefusedApart.ANewArrayTwice", "two references that may be to one place")]
    [InlineData("RefusedApart.APartOfIt", "two references that may be to one place")]
    [InlineData("RefusedApart.WhileItIsWalked", "a change in a list while a loop goes through it")]
    public void A_method_that_does_not_know_its_delegate_or_whether_two_places_are_one_is_refused_by_name(string method, string construct)
    {
        foreach (bool optimized in new[] { true, false })
            Assert.Equal(construct, Assert.Throws<NotModeledException>(() => ModelsOf(CompiledCodeSupport.Samples(optimized), "Diesis.Samples." + method)).Construct);
    }

    [Theory]
    [InlineData("PlainSum", "a sum of whole numbers that .NET adds in another order on each kind of processor (Sum(x => x) goes from the first to the last)")]
    [InlineData("PlainSumOfAList", "a sum of whole numbers that .NET adds in another order on each kind of processor (Sum(x => x) goes from the first to the last)")]
    [InlineData("MeanOfLongs", "a sum of whole numbers that .NET adds in another order on each kind of processor (Sum(x => x) goes from the first to the last)")]
    [InlineData("AnySelected", "Any of a query with a lambda that can fail or change something, which LINQ does not always call")]
    [InlineData("LastThatCanFail", "Last of a query with a lambda that can fail or change something, which LINQ does not always call")]
    [InlineData("LastLetterThatCanFail", "Last of a query with a lambda that can fail or change something, which LINQ does not always call")]
    [InlineData("JoinedWords", "a LINQ pipeline that is used by something else than LINQ")]
    [InlineData("DifferentPrices", "System.Linq.Enumerable.Distinct<System.Decimal>(System.Collections.Generic.IEnumerable<System.Decimal>) of a type with an equality of its own")]
    [InlineData("LastThatCounts", "Last of a query with a lambda that can fail or change something, which LINQ does not always call")]
    [InlineData("PartOfWhatFails", "Sum of a query with a lambda that can fail or change something, which LINQ does not always call")]
    [InlineData("TwiceAPart", "Count of a query with a lambda that can fail or change something, which LINQ does not always call")]
    [InlineData("DifferentDeals", "System.Linq.Enumerable.Distinct<Diesis.Samples.Deal>(System.Collections.Generic.IEnumerable<Diesis.Samples.Deal>) of a type with an equality of its own")]
    [InlineData("Given", "a LINQ pipeline that is given back")]
    [InlineData("HandedOn", "a LINQ pipeline that is used by something else than LINQ")]
    [InlineData("WalkedByHand", "a LINQ pipeline that is used by something else than LINQ")]
    [InlineData("WithIndex", "the method System.Linq.Enumerable.Where<int>(System.Collections.Generic.IEnumerable<int>, System.Func<int, int, bool>)")]
    [InlineData("OrderedTexts", "an order of texts, which is another one for each culture")]
    [InlineData("OrderedByWhatFails", "ToArray of a query with an order and a lambda that can fail or change something, which LINQ calls in an order of its own")]
    [InlineData("FailsBehindAnOrder", "ToArray of a query with an order and a lambda that can fail or change something, which LINQ calls in an order of its own")]
    [InlineData("CountsKeys", "First of a query with an order and a lambda that can fail or change something, which LINQ calls in an order of its own")]
    [InlineData("OrderedByAComparer", "an interface")]
    [InlineData("OrderedByAStruct", "System.Linq.Enumerable.ThenBy<System.ValueTuple<int, Diesis.Samples.Line>, System.ValueTuple<int, int>>(System.Linq.IOrderedEnumerable<System.ValueTuple<int, Diesis.Samples.Line>>, System.Func<System.ValueTuple<int, Diesis.Samples.Line>, System.ValueTuple<int, int>>) with a key that has an order of its own")]
    [InlineData("OrderedAndGiven", "a LINQ pipeline that is given back")]
    [InlineData("OrderOfAnother", "an interface")]
    [InlineData("ChangesAfterAnOrder", "a new array of objects")]
    [InlineData("ChangesTheLowest", "a result that the caller may have already")]
    [InlineData("LargestRealOfAList", "the method System.Linq.Enumerable.Max(System.Collections.Generic.IEnumerable<double>)")]
    [InlineData("MadeOutsideOfTheLoop", "a loop that changes which array or object a variable has")]
    [InlineData("EitherOne", "a choice between objects")]
    [InlineData("CapturesAnArray", "a field for an array or object that others have")]
    [InlineData("ChangesItsList", "two references that may be to one place")]
    [InlineData("ChangesItsArray", "two references that may be to one place")]
    [InlineData("Unknown", "a delegate")]
    [InlineData("ChangesAnElement", "a result that the caller may have already")]
    [InlineData("ChangesAnElementOfTheCopy", "a change of an object in an array")]
    [InlineData("ChangesEachElement", "a change of an object in an array")]
    [InlineData("OfMaybe", "the method System.Linq.Enumerable.Sum(System.Collections.Generic.IEnumerable<System.Nullable<int>>)")]
    public void A_query_that_has_no_exact_model_is_refused_by_name(string method, string construct)
    {
        foreach (bool optimized in new[] { true, false })
            Assert.Equal(construct, Assert.Throws<NotModeledException>(() => ModelsOf(CompiledCodeSupport.Samples(optimized), "Diesis.Samples.RefusedQueries." + method)).Construct);
    }

    /// <summary>
    /// A lambda that gives back what it is given need not be called to know the order, and <c>Any</c> does not need what a <c>Select</c> gives. But it can ask on the way whether something is there, and .NET calls it.
    /// </summary>
    [Theory]
    [InlineData("RefusedQueries.OrderedWhileAFieldIsAsked", "the field Tag that is null")]
    [InlineData("RefusedQueries.OrderedAgainWhileAFieldIsAsked", "the field Tag that is null")]
    [InlineData("RefusedQueries.OrderedWhileAFieldIsRead", "the field Tag that is null")]
    [InlineData("RefusedQueries.AnyThatIsAsked", "a call of a method that asks whether something is there")]
    [InlineData("OrderedBeforeItIsWhole.new", "the field Sorted that is null")]
    public void A_lambda_that_asks_for_something_is_not_left_out(string method, string construct)
    {
        foreach (bool optimized in new[] { true, false })
            Assert.Equal(construct, Assert.Throws<NotModeledException>(() => ModelsOf(CompiledCodeSupport.Samples(optimized), "Diesis.Samples." + method)).Construct);
    }

    /// <summary>.NET says that a list was changed while something went through it, and sees what is written into the array. No model does.</summary>
    [Theory]
    [InlineData("ChangesItsOwnList")]
    [InlineData("ChangesItsOwnArray")]
    public void A_query_that_may_change_the_object_with_its_source_is_refused(string method)
    {
        foreach (bool optimized in new[] { true, false })
            Assert.Equal("two references that may be to one place", Assert.Throws<NotModeledException>(() => ModelsOf(CompiledCodeSupport.Samples(optimized), "Diesis.Samples.Busy." + method)).Construct);
    }

    /// <summary>.NET 11 asks a span, and .NET 10 asks LINQ.</summary>
    [Theory]
    [InlineData("LargestReal")]
    [InlineData("LargestAnswer")]
    public void The_largest_of_numbers_with_NaN_and_of_answers_is_refused(string method)
    {
        foreach (bool optimized in new[] { true, false })
            Assert.Contains(".Max", Assert.Throws<NotModeledException>(() => ModelsOf(CompiledCodeSupport.Samples(optimized), "Diesis.Samples.RefusedQueries." + method)).Construct, StringComparison.Ordinal);
    }

    /// <summary>A span that only reads is no reference through which anybody writes, unless somebody makes one of it.</summary>
    [Fact]
    public void A_table_that_is_read_through_a_span_has_its_values()
    {
        foreach (bool optimized in new[] { true, false })
            foreach (string name in new[] { "Whole", "Part", "InPlace", "Handed", "Bytes", "Letters", "Days", "Settled", "Pairs", "Helped", "Written", "Most" })
                Assert.Single(ModelsOf(CompiledCodeSupport.Samples(optimized), "Diesis.Samples.TablesInSpans.Of" + name).Methods);
    }

    /// <summary>The method that reads has no model, since another one writes, or lets the elements write to themselves. .NET shows that a model would be wrong.</summary>
    [Theory]
    [InlineData("Turned")]
    [InlineData("New")]
    [InlineData("InPlace")]
    [InlineData("Handed")]
    [InlineData("GivenBack")]
    [InlineData("AsBytes")]
    [InlineData("InATree")]
    [InlineData("Compared")]
    [InlineData("ComparedToo")]
    [InlineData("Sought")]
    [InlineData("SoughtFromTheEnd")]
    [InlineData("SoughtInHalves")]
    [InlineData("Asked")]
    [InlineData("ByAnybody")]
    [InlineData("Wrapped")]
    [InlineData("WrappedInHalves")]
    [InlineData("WrappedInASpan")]
    [InlineData("CastToWrapping")]
    [InlineData("Pretended")]
    [InlineData("CastToPretending")]
    [InlineData("Given")]
    [InlineData("GivenInHalves")]
    [InlineData("GivenAsNumbers")]
    [InlineData("GivenAsNumbersInHalves")]
    [InlineData("GivenAsNumbersAgain")]
    public void A_table_of_which_a_span_or_a_tree_gives_a_reference_can_change(string name)
    {
        foreach (bool optimized in new[] { true, false })
        {
            string path = CompiledCodeSupport.Samples(optimized);
            Assert.Equal("a static field for an array that other code can change", Assert.Throws<NotModeledException>(() => ModelsOf(path, "Diesis.Samples.RefusedTablesInSpans.Of" + name)).Construct);
            var context = LoadedCopies.New("tables");
            Type compiled = context.LoadFromAssemblyPath(path).GetType("Diesis.Samples.RefusedTablesInSpans")!;
            MethodInfo read = compiled.GetMethod("Of" + name)!;
            Assert.Equal(3, read.Invoke(null, [0]));
            compiled.GetMethod("Write" + name)!.Invoke(null, null);
            Assert.NotEqual(3, read.Invoke(null, [0]));
        }
    }

    [Theory]
    [InlineData("RefusedStatics.Writable", "a static field that can change")]
    [InlineData("RefusedStatics.Count", "a static field that can change")]
    [InlineData("RefusedStatics.OfOpen", "a static field for an array that other code can change")]
    [InlineData("RefusedStatics.OfChanged", "a static field for an array that other code can change")]
    [InlineData("RefusedStatics.Change", "a static field for an array that other code can change")]
    [InlineData("RefusedStatics.OfGiven", "a static field for an array that other code can change")]
    [InlineData("RefusedStatics.OfSorted", "a static field for an array that other code can change")]
    [InlineData("RefusedStatics.Sort", "a static field for an array that other code can change")]
    [InlineData("RefusedStatics.Keep", "a static field for an array that other code can change")]
    [InlineData("RefusedStatics.OfAList", "a static field for an array that other code can change")]
    [InlineData("RefusedStatics.Raise", "a static field for an array that other code can change")]
    [InlineData("RefusedStatics.OfElement", "a static field for an array that other code can change")]
    [InlineData("RefusedStatics.Pass", "a static field for an array that other code can change")]
    [InlineData("RefusedStatics.OfPassed", "a static field for an array that other code can change")]
    [InlineData("RefusedStatics.Rename", "a static field for an array that other code can change")]
    [InlineData("RefusedStatics.OfVariable", "a static field for an array that other code can change")]
    [InlineData("RefusedStatics.OfMoney", "a static field for an array that other code can change")]
    [InlineData("RefusedStatics.OfPlace", "a static field for an array that other code can change")]
    [InlineData("RefusedStatics.Increase", "a static field for an array that other code can change")]
    [InlineData("RefusedStatics.OfRaised", "a static field for an array that other code can change")]
    [InlineData("RefusedStatics.Keeps", "a static field for an array that other code can change")]
    [InlineData("RefusedStatics.OfTwice", "a static field for an array that other code can change")]
    [InlineData("RefusedStatics.CopyInto", "a static field for an array that other code can change")]
    [InlineData("RefusedStatics.OfTarget", "a static field for an array that other code can change")]
    [InlineData("RefusedTables.Change", "a static field for an array that other code can change")]
    [InlineData("RefusedTables.OfOne", "a static field for an array that other code can change")]
    [InlineData("RefusedTables.OfTwo", "a static field for an array that other code can change")]
    [InlineData("RefusedTables.Give", "a static field for an array that other code can change")]
    [InlineData("RefusedTables.OfThree", "a static field for an array that other code can change")]
    [InlineData("RefusedTables.Raise", "a static field for an array that other code can change")]
    [InlineData("RefusedTables.OfFour", "a static field for an array that other code can change")]
    [InlineData("RefusedTables.SortSome", "a static field for an array that other code can change")]
    [InlineData("RefusedTables.OfFive", "a static field for an array that other code can change")]
    [InlineData("RefusedTables.Place", "a static field for an array that other code can change")]
    [InlineData("RefusedTables.OfSix", "a static field for an array that other code can change")]
    [InlineData("RefusedTables.Twice", "a static field for an array that other code can change")]
    [InlineData("RefusedTables.OfSeven", "a static field for an array that other code can change")]
    [InlineData("RefusedConstructors.Thread.Of", "a static field whose value takes more than a calculation")]
    [InlineData("RefusedConstructors.Parses.Of", "a static constructor with an argument that is null")]
    [InlineData("RefusedConstructors.Parses.OfParsed", "a static constructor with an argument that is null")]
    [InlineData("RefusedConstructors.Divides.Of", "a static field whose value takes more than a calculation")]
    [InlineData("RefusedConstructors.DividesBig.Of", "a static field whose value takes more than a calculation")]
    [InlineData("RefusedConstructors.LongNumber.Of", "a static field whose value takes more than a calculation")]
    [InlineData("RefusedConstructors.FarShift.Of", "a static field whose value takes more than a calculation")]
    [InlineData("RefusedConstructors.ThirdOf.Of", "a static field whose value takes more than a calculation")]
    [InlineData("RefusedConstructors.Overflows.Of", "a static field whose value takes more than a calculation")]
    [InlineData("RefusedConstructors.Digits.Of", "a static constructor with the method System.Numerics.BigInteger.Parse(string, System.Globalization.NumberStyles) with something else than hexadecimal digits that stand in the code")]
    [InlineData("RefusedConstructors.Here.Of", "a static constructor with a static constructor with a method that calls itself")]
    [InlineData("RefusedConstructors.Shares.Of", "a static constructor with a static field for an array that other code can change")]
    [InlineData("RefusedConstructors.Capacity.Of", "a static field whose value takes more than a calculation")]
    [InlineData("RefusedConstructors.Endless.Of", "a static field whose value takes more than a calculation")]
    [InlineData("RefusedConstructors.LateProperty.Gets", "a type with a static constructor")]
    [InlineData("RefusedConstructors.LateProperty.Sets", "a type with a static constructor")]
    [InlineData("RefusedConstructors.LateProperty.IsNull", "a type with a static constructor")]
    [InlineData("RefusedConstructors.LateProperty.IsThere", "a type with a static constructor")]
    [InlineData("RefusedConstructors.LateProperty.MadeByCompiler", "a type with a static constructor")]
    [InlineData("RefusedConstructors.Reads.OfGeneric", "a static field of a generic type")]
    public void A_static_field_whose_value_is_not_known_is_refused_by_name(string method, string construct)
    {
        foreach (bool optimized in new[] { true, false })
        {
            string got = Assert.Throws<NotModeledException>(() => ModelsOf(CompiledCodeSupport.Samples(optimized), "Diesis.Samples." + method)).Construct;
            Assert.True(construct == got, got);
        }
    }

    [Theory]
    [InlineData("Diesis.Samples.RefusedObject.Name", "the field _owner (the type object)")]
    [InlineData("Diesis.Samples.RefusedObject.CallsOpen", "a call that may be of another method")]
    [InlineData("Diesis.Samples.DerivedObject.Named", "the type object")]
    [InlineData("Diesis.Samples.RefusedKeepers.NoLongerKept", "an array or object that a call may have replaced")]
    [InlineData("Diesis.Samples.RefusedKeepers.InTwoFields", "a field for an array or object that others have")]
    [InlineData("Diesis.Samples.RefusedKeepers.Sometimes", "a field for an array or object that others have")]
    [InlineData("Diesis.Samples.RefusedKeepers.NotForLong", "a field for an array or object that others have")]
    [InlineData("Diesis.Samples.RefusedKeepers.GivenBack", "a field for an array or object that others have")]
    [InlineData("Diesis.Samples.RefusedKeepers.WrittenByTheName", "a field for an array or object that others have")]
    [InlineData("Diesis.Samples.RefusedKeepers.WrittenByACall", "a field for an array or object that others have")]
    [InlineData("Diesis.Samples.RefusedDrawers.OfTheCaller", "a field for an array or object that others have")]
    [InlineData("Diesis.Samples.RefusedDrawers.OfAnother", "a field for an array or object that others have")]
    [InlineData("Diesis.Samples.RefusedDrawers.InTwoPlaces", "a field for an array or object that others have")]
    [InlineData("Diesis.Samples.RefusedDrawers.MayBeAnother", "a call that may be of another method")]
    [InlineData("Diesis.Samples.SharedReport.Write", "two references that may be to one place")]
    [InlineData("Diesis.Samples.ListedReport.Raise", "two references that may be to one place")]
    [InlineData("Diesis.Samples.RefusedDrawers.OneOfTwo", "two references that may be to one place")]
    [InlineData("Diesis.Samples.RefusedDrawers.MoreThanAField", "a field for an array or object that others have")]
    [InlineData("Diesis.Samples.RefusedDerived.Snapshot", "an object that can change in a variable of a class that cannot")]
    [InlineData("Diesis.Samples.RefusedDerived.Hash", "the type object")]
    [InlineData("Diesis.Samples.RefusedDerived.BothMayChange", "two references that may be to one place")]
    [InlineData("Diesis.Samples.RefusedLockers.MayBeInside", "two references that may be to one place")]
    [InlineData("Diesis.Samples.GenericPair`1.Get", "a generic method or type without its type arguments")]
    [InlineData("Diesis.Samples.Overlaid.Get", "a type with a layout of its own")]
    [InlineData("Diesis.Samples.HalfOverlaid.Get", "a type with a layout of its own")]
    [InlineData("Diesis.Samples.KeyOverlaid.Get", "a type with a layout of its own")]
    [InlineData("Diesis.Samples.MemoryOverlaid.Get", "a type with a layout of its own")]
    [InlineData("Diesis.Samples.ChangeableMemoryOverlaid.Get", "a type with a layout of its own")]
    [InlineData("Diesis.Samples.UnknownSize.Get", "a type with a layout of its own")]
    [InlineData("Diesis.Samples.FourNumbers.Get", "a type with a layout of its own")]
    [InlineData("Diesis.Samples.MoreRoom.Get", "a type with a layout of its own")]
    [InlineData("Diesis.Samples.BesideNumbers.Get", "a type with a layout of its own")]
    public void What_no_model_speaks_of_in_an_object_is_refused_by_name(string method, string construct)
        => Assert.Equal(construct, Assert.Throws<NotModeledException>(() => ModelsOf(CompiledCodeSupport.Samples(true), method)).Construct);

    /// <summary>A reference to a field sees the <c>Memory</c> that the field is given later. A copy keeps the old one, and has a model.</summary>
    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void A_reference_to_a_Memory_in_a_field_is_refused_and_a_copy_is_not(bool optimized)
    {
        const string Of = "Diesis.Samples.ReferencesToMemories.";
        foreach (string method in new[] { "GivenAnother", "Emptied", "ReadOnlyGivenAnother", "OfTheCaller", "InAStruct", "Twice" })
            Assert.Equal((method, "a reference to a Memory"), (method, Assert.Throws<NotModeledException>(() => ModelsOf(CompiledCodeSupport.Samples(optimized), Of + method)).Construct));
        Assert.Equal(3, ModelsOf(CompiledCodeSupport.Samples(optimized), $"{Of}Copied {Of}OfAVariable {Of}Part").Methods.Count(m => m.Name.Contains("ReferencesToMemories", StringComparison.Ordinal)));
    }

    /// <summary>
    /// A model says which pairs a method writes, and not what a dictionary makes of them. So it is right for one that takes "n" and "N" for the same key, too.
    /// </summary>
    [Theory]
    [InlineData("SameKey", new object[] { 21 })]
    [InlineData("Letters", new object[] { int.MaxValue })]
    [InlineData("StopsBetween", new object[] { 9, 4 })]
    [InlineData("StopsBetween", new object[] { 9, 0 })]
    public void The_pairs_of_a_model_make_the_same_dictionary_as_the_method(string method, object[] given)
    {
        MethodInfo compiled = Assembly.LoadFrom(CompiledCodeSupport.Samples(true)).GetType("Diesis.Samples.Dictionaries", throwOnError: true)!.GetMethod(method)!;
        var pairs = new WrittenPairs<string, int>();
        string? end = Run(pairs);
        foreach (StringComparer comparer in new[] { StringComparer.Ordinal, StringComparer.OrdinalIgnoreCase })
        {
            var written = new Dictionary<string, int>(comparer) { ["n"] = -1, ["other"] = 5 };
            var made = new Dictionary<string, int>(written, comparer);
            Assert.Equal(end, Run(written));
            foreach ((string key, int value) in pairs) made[key] = value;
            Assert.Equal(made, written);
        }

        string? Run(IDictionary<string, int> into)
        {
            try
            {
                compiled.Invoke(null, [into, .. given]);
                return null;
            }
            catch (TargetInvocationException thrown)
            {
                return thrown.InnerException!.GetType().Name;
            }
        }
    }

    /// <summary>The call throws a NullReferenceException. A model that returns would be wrong, although it could show everything that the method computes.</summary>
    [Theory]
    [InlineData("ReadsTooEarly", "the use of a field that may be null")]
    [InlineData("MayReadTooEarly", "the use of a field that may be null")]
    [InlineData("ReadsPropertyTooEarly", "the use of a field that may be null")]
    [InlineData("ReadsInNextRound", "a loop that gives a field the value null")]
    public void What_is_read_through_a_field_that_is_null_is_refused_though_nobody_uses_it(string type, string construct)
    {
        foreach (bool optimized in new[] { true, false })
            Assert.Equal(construct, Assert.Throws<NotModeledException>(() => ModelsOf(CompiledCodeSupport.Samples(optimized), $"Diesis.Samples.{type}.new")).Construct);
        ModelsOf(CompiledCodeSupport.Samples(true), "Diesis.Samples.WaitsWithItsArray.new");
    }

    /// <summary>A model that leaves a field out has to say so where a reader sees it.</summary>
    [Fact]
    public void A_structure_names_the_fields_that_it_leaves_out()
        => Assert.Contains("/-- `class Diesis.Samples.Register`. Nothing is said here about: Owner (the type object) -/",
            ModelsOf(CompiledCodeSupport.Samples(true), "Diesis.Samples.Register.Close").Write(), StringComparison.Ordinal);

    [Fact]
    public void An_object_has_the_fields_of_its_base_class_first()
    {
        string text = ModelsOf(CompiledCodeSupport.Samples(true), "Diesis.Samples.LevelGauge.Both Diesis.Samples.Stop.All").Write();
        Assert.Contains("structure Compiled.Diesis.Samples.LevelGauge where\n  _reads_of_Gauge : BitVec 32\n  _last : BitVec 32\n  Length : BitVec 32\n  Results : Array (BitVec 32)\n  _reads : BitVec 32\n  Step : BitVec 16\n",
            text, StringComparison.Ordinal);
        Assert.Contains("/-- `class Diesis.Samples.Stop`. Nothing is said here about: Next (an object that can lead back here) -/", text, StringComparison.Ordinal);
    }

    [Fact]
    public void A_method_is_refused_when_one_that_it_calls_is()
    {
        var problem = Assert.Throws<NotModeledException>(() => ModelsOf(CompiledCodeSupport.Samples(true), "Diesis.Samples.Refused.Stopped"));
        Assert.Contains("Environment", problem.Message, StringComparison.Ordinal);
    }

    [Fact]
    public void A_call_that_may_run_a_static_constructor_is_refused()
        => Assert.Equal("a type with a static constructor", Assert.Throws<NotModeledException>(
            () => ModelsOf(CompiledCodeSupport.Samples(true), "Diesis.Samples.WithStaticConstructor.One")).Construct);

    /// <summary>The operation codes are short numbers without a sign. The one for -1 comes before the one for 0.</summary>
    [Theory]
    [InlineData("Dense", "4294967295#32")]
    [InlineData("MinusOne", "18446744073709551615#64")]
    [InlineData("Smallest", "2147483648#32")]
    public void A_constant_keeps_all_its_bits(string method, string literal)
        => Assert.Contains(literal, ModelsOf(CompiledCodeSupport.Samples(true), $"{Integers}.{method}").Write(), StringComparison.Ordinal);

    [Fact]
    public void A_text_has_no_place_in_a_model_and_its_name_says_nothing()
    {
        string text = ModelsOf(CompiledCodeSupport.Samples(true), Integers + ".Named").Write();
        Assert.Contains("def Compiled.Diesis.Samples.Integers.Named (value : BitVec 32) :", text, StringComparison.Ordinal);
        Assert.Contains("int Diesis.Samples.Integers.Named(int value, string name)", text, StringComparison.Ordinal);
    }

    /// <summary>A damaged file may have a model or none, but the translator has to end, and to say which method it could not read.</summary>
    [Theory]
    [InlineData(3)]
    [InlineData(24)]
    public void Damaged_code_is_refused_and_never_ends_in_another_error(int seed)
    {
        byte[] whole = File.ReadAllBytes(CompiledCodeSupport.Samples(true));
        (string Type, int Start, int Length)[] bodies = BodiesOf(whole);
        var random = new Random(seed);
        // What is damaged is drawn here, so that it does not depend on which file is read first.
        (string Type, (int At, byte Value)[] Damage)[] rounds = [.. Enumerable.Range(0, 800).Select(round =>
        {
            (string type, int start, int length) = bodies[random.Next(bodies.Length)];
            return (type, Enumerable.Range(0, 1 + (round & 1)).Select(_ => (start + random.Next(length), (byte)random.Next(256))).ToArray());
        })];
        int refused = 0;
        Parallel.ForEach(rounds, new ParallelOptions { MaxDegreeOfParallelism = Math.Max(2, Environment.ProcessorCount) }, round =>
        {
            byte[] damaged = [.. whole];
            foreach ((int at, byte value) in round.Damage) damaged[at] = value;
            Interlocked.Add(ref refused, RefusedIn(damaged, round.Type));
        });
        Assert.True(refused > 1000, $"only {refused} refused");
    }

    /// <summary>For which type a method tests an object is read before anything else of its code. There may be no such type, or something that is none.</summary>
    [Fact]
    public void A_test_for_a_type_that_does_not_exist_is_refused()
    {
        const string type = "Diesis.Samples.Tested";
        byte[] whole = File.ReadAllBytes(CompiledCodeSupport.Samples(true));
        // isinst, castclass and unbox.any, each with a type of this file, of another one, or one that is put together.
        int[] places = [.. BodiesOf(whole).Where(static b => b.Type == type).SelectMany(static b => Enumerable.Range(b.Start, b.Length - 5))
            .Where(at => whole[at] is 0x74 or 0x75 or 0xA5 && whole[at + 4] is 0x01 or 0x02 or 0x1B).Select(static at => at + 1)];
        Assert.True(places.Length > 10, $"only {places.Length} tests");
        uint[] tokens = [0, 0x01000000, 0x02000000, 0x1B000000, 0x01FFFFFF, 0x02FFFFFF, 0x1BFFFFFF, 0x06000001, 0x0A000001, 0x11000001, 0x2B000001, 0x70000001, 0x72000001, 0x7F000001, 0x80000001, 0xFFFFFFFF];
        Assert.Equal(0, RefusedIn(whole, type));
        Parallel.ForEach(tokens, new ParallelOptions { MaxDegreeOfParallelism = Math.Max(2, Environment.ProcessorCount) }, token =>
        {
            byte[] damaged = [.. whole];
            foreach (int at in places) BinaryPrimitives.WriteUInt32LittleEndian(damaged.AsSpan(at), token);
            // Two of its methods call only one of another type. All others test an object, or call one here that does.
            Assert.Equal(16, RefusedIn(damaged, type));
        });
    }

    /// <summary>How many methods of a type have no model. Any other end than a refusal fails the test.</summary>
    private static int RefusedIn(byte[] file, string type)
    {
        int refused = 0;
        string path = Path.Combine(Path.GetTempPath(), $"diesis-{Guid.NewGuid():N}.dll");
        try
        {
            File.WriteAllBytes(path, file);
            using CodeLibrary library = CodeLibrary.Beside(path);
            CodeAssembly assembly = library.Open(path);
            foreach (CilMethod method in CodeModels.Find(assembly, type))
            {
                try
                {
                    _ = new CodeModels().Add(method);
                }
                catch (NotModeledException problem)
                {
                    refused++;
                    Assert.False(string.IsNullOrEmpty(problem.Construct));
                }
            }
        }
        finally
        {
            File.Delete(path);
        }
        return refused;
    }

    private static (string Type, int Start, int Length)[] BodiesOf(byte[] file)
    {
        using var reader = new PEReader(new MemoryStream(file));
        MetadataReader metadata = reader.GetMetadataReader();
        var bodies = new List<(string, int, int)>();
        foreach (MethodDefinitionHandle handle in metadata.MethodDefinitions)
        {
            MethodDefinition method = metadata.GetMethodDefinition(handle);
            int address = method.RelativeVirtualAddress;
            TypeDefinition type = metadata.GetTypeDefinition(method.GetDeclaringType());
            if (address == 0 || type.IsNested || metadata.GetString(type.Namespace) != "Diesis.Samples") continue;
            SectionHeader section = reader.PEHeaders.SectionHeaders[reader.PEHeaders.GetContainingSectionIndex(address)];
            bodies.Add(("Diesis.Samples." + metadata.GetString(type.Name), address - section.VirtualAddress + section.PointerToRawData, reader.GetMethodBody(address).Size));
        }
        return [.. bodies];
    }

    /// <summary>Reflection calls no method that is given a span or gives one. Its callers are compared.</summary>
    private static bool HasSpan(MethodModel model) => model.Method.Signature.ParameterTypes.Add(model.Method.Signature.ReturnType).Any(static p => p.Text.StartsWith("System.Span<", StringComparison.Ordinal) || p.Text.StartsWith("System.ReadOnlySpan<", StringComparison.Ordinal));

    internal static CodeModels ModelsOf(string path, string name) => ModelsOf(path, name, "");

    internal static CodeModels ModelsWithConditionsOf(string path, string name) => ModelsOf(path, "", name);

    /// <summary>The models of some methods, and of others that have one only under a condition. All come from one library, because a method of .NET that both call is one method then.</summary>
    private static CodeModels ModelsOf(string path, string name, string withConditions)
    {
        using CodeLibrary library = CodeLibrary.Beside(path);
        CodeAssembly assembly = library.Open(path);
        var models = new CodeModels();
        foreach (CilMethod method in Named(name)) models.Add(method);
        foreach (CilMethod method in Named(withConditions)) models.AddWithCondition(method);
        return models;

        IEnumerable<CilMethod> Named(string names)
        {
            foreach (string part in names.Split(' ', StringSplitOptions.RemoveEmptyEntries))
            {
                IReadOnlyList<CilMethod> methods = CodeModels.Find(assembly, part);
                Assert.NotEmpty(methods);
                foreach (CilMethod method in methods) yield return method;
            }
        }
    }
}
