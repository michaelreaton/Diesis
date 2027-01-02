// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Reflection.Emit;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using System.Text.RegularExpressions;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>Models with one memory for what ordinary libraries do, each beside its method: with numbers at the limits, with values that are no number, and with objects that are null, the same or of another class.</summary>
public sealed class OneMemoryTests : IDisposable
{
    /// <summary>With how many inputs a method runs at most.</summary>
    private const int MostInputs = 400;

    /// <summary>Methods whose model is lost on some inputs, with the reason. On all others it has to say what happens.</summary>
    private static readonly Dictionary<string, string> s_lost = new()
    {
        // The code only looks at the pointer, but nobody says what an address outside of an object is.
        [nameof(OneMemorySamples.SumOfSpan)] = "a pointer that leaves its object",
        // An array of characters where the field says that it has bytes. .NET does not look, and what it reads there nobody says.
        [nameof(OneMemorySamples.FirstOfAny)] = "an object of another type than its field",
        // The array can be a string[,], and .NET asks before it writes.
        // The model does not say which exception comes from a reference to nowhere.
        [nameof(OneMemorySamples.AsksForARow)] = "a reference to nowhere",
        [nameof(OneMemorySamples.AsksForTheFirst)] = "a reference to nowhere",
        [nameof(OneMemorySamples.IsBehindARow)] = "a reference that leaves its row",
        // Where an address leads nobody knows once it was a number in memory.
        [nameof(OneMemorySamples.ThroughTwoPointers)] = "a pointer that was in memory",
    };

    /// <summary>Methods that call something of which nobody knows what it does, with the reason. A run cannot say more than that then.</summary>
    private static readonly Dictionary<string, string> s_unknown = new()
    {
        [nameof(OneMemorySamples.FirstByType)] = ".NET orders the fields of a struct with references itself",
        [nameof(OneMemorySamples.IsFirstByPointer)] = "the same with a pointer",
        [nameof(OneMemorySamples.IsWhereItsFirstIs)] = "a struct in a variable beside one of its fields",
        [nameof(OneMemorySamples.IsWhereItsFirstIsInArray)] = "the same in an array",
        [nameof(OneMemorySamples.HasAddressOfItsFirst)] = "the same with numbers",
        [nameof(OneMemorySamples.WhereIs)] = "each object says itself what it is equal to",
        [nameof(OneMemorySamples.CallsByAddress)] = "the code at an address",
        [nameof(OneMemorySamples.CopiesIntoAny)] = "a copy into an array of a type that the code does not say",
        [nameof(OneMemorySamples.CopiesAsLong)] = "a copy that makes long numbers of short ones",
        [nameof(OneMemorySamples.ClearsAny)] = "an array of a type that the code does not say",
        [nameof(OneMemorySamples.IsAbove)] = "an expression tree is made by many methods of .NET",
        [nameof(OneMemorySamples.CatchesWhatAnotherMethodThrows)] = "any object says itself what its hash code is",
        [nameof(OneMemorySamples.ReadsValue)] = "an expression tree is made by many methods of .NET",
        [nameof(OneMemorySamples.ReadsSmall)] = "an expression tree is made by many methods of .NET",
        [nameof(OneMemorySamples.GoesAnywhere)] = "a jump into the middle of a loop",
        [nameof(OneMemorySamples.MissesAKey)] = "a key says itself how it is written",
        [nameof(OneMemorySamples.ThrowsAboutAType)] = "the name of a type",
        [nameof(OneMemorySamples.NamerOf)] = "each object says itself what its name is",
        [nameof(OneMemorySamples.HasTheSameHash)] = "the hash code of a type",
    };

    /// <summary>Models that are only about processors where a <c>Vector&lt;T&gt;</c> has 32 bytes.</summary>
    private static readonly string[] s_ofLongVectors = [nameof(OneMemorySamples.AddsLongVectors), nameof(OneMemorySamples.GivesPlaceOfLongVector)];

    private static bool IsUnknown(string name) => s_unknown.ContainsKey(name) || (System.Numerics.Vector<byte>.Count != 32 && s_ofLongVectors.Contains(name));

    private readonly Assembly _loaded = typeof(OneMemorySamples).Assembly;
    private readonly CodeLibrary _library = CodeLibrary.Beside(typeof(OneMemorySamples).Assembly.Location, System.IO.Path.GetDirectoryName(typeof(object).Assembly.Location));

    public void Dispose() => _library.Dispose();

    public static TheoryData<string> Names => [.. Methods().Select(static m => m.Name)];

    private static MethodInfo[] Methods() => typeof(OneMemorySamples).GetMethods(BindingFlags.Static | BindingFlags.Public | BindingFlags.DeclaredOnly);

    [Theory, MemberData(nameof(Names))]
    public void A_model_with_one_memory_does_what_the_method_does(string name)
    {
        MethodInfo method = Methods().Single(m => m.Name == name);
        MethodModel model = ModelOf(method);
        var call = new RealCall(method);
        var runs = new MemoryRuns(_library, _loaded);
        (int same, int lost, int unknown) = (0, 0, 0);
        foreach (Func<object?>[] input in Inputs([.. method.GetParameters().Select(static p => p.ParameterType)]))
        {
            object?[] given = [.. input.Select(static make => make())];
            (MemoryRunOutcome outcome, string about) = runs.Compare(model, call, given);
            string shown = $"{name}({string.Join(", ", given.Select(static g => g is null ? "null" : g is Array all ? $"[{string.Join(", ", all.Cast<object>())}]" : g.ToString()))}): {about}";
            Assert.False(outcome == MemoryRunOutcome.Different, shown);
            Assert.False(outcome == MemoryRunOutcome.NotRun && !IsUnknown(name), "not run: " + shown);
            if (outcome == MemoryRunOutcome.NotRun) unknown++;
            else if (outcome == MemoryRunOutcome.Lost) lost++;
            else same++;
            Assert.True(lost == 0 || s_lost.ContainsKey(name), "lost: " + shown);
        }
        Assert.True(same > 0 || s_lost.ContainsKey(name) || IsUnknown(name), "no input could be compared");
        // A reason that is not one any more leaves the list.
        Assert.True(lost > 0 || !s_lost.ContainsKey(name), "the model is lost no more");
        Assert.True(unknown > 0 || !IsUnknown(name), "the model knows it now");
    }

    /// <summary>What nobody knows of a call hangs on its name, and what a delegate calls is told by it. So two methods with one name would be one method.</summary>
    [Fact]
    public void Two_methods_that_are_written_in_the_same_way_have_two_names()
    {
        CodeAssembly assembly = _library.Open(_loaded.Location);
        CilType number = assembly.Types.GetPrimitiveType(PrimitiveTypeCode.Int32);
        CilMethod[] put = [.. MethodsOf(typeof(OneMemorySamples.Alike)).Where(static m => m.Name == "Put").Select(m => m.Signature.GenericParameterCount == 0 ? m : new CilMethod(m.Assembly, m.Handle, new CilContext([], [number])))];
        CilMethod[] conversions = [.. MethodsOf(typeof(OneMemorySamples.Amount)).Where(static m => m.Name == "op_Explicit")];

        Assert.Equal(put[0].NameInCode, put[1].NameInCode);
        Assert.Equal(3, put.Select(_library.NameOf).Distinct().Count());
        Assert.Equal(conversions[0].NameInCode, conversions[1].NameInCode);
        Assert.Equal(2, conversions.Select(_library.NameOf).Distinct().Count());
        // The first one keeps its name, and so does every method that nobody can mistake for another one.
        Assert.Equal([put[0].NameInCode, put[2].NameInCode, conversions[0].NameInCode], ((CilMethod[])[put[0], put[2], conversions[0]]).Select(_library.NameOf));
        Assert.All(((CilMethod[])[.. put, .. conversions]), m => Assert.Equal(m, _library.MethodNamed(_library.NameOf(m)!)));

        IEnumerable<CilMethod> MethodsOf(Type type) => CilMethod.OfType(assembly, MetadataTokens.TypeDefinitionHandle(type.MetadataToken));
    }

    [Theory]
    [InlineData(nameof(OneMemorySamples.CallsByAddress), "the code at an address, as int(int)")]
    [InlineData(nameof(OneMemorySamples.GoesAnywhere), "because of a jump into the middle of a loop")]
    [InlineData(nameof(OneMemorySamples.FirstByType), "because of the place of a struct with references as one of another type")]
    [InlineData(nameof(OneMemorySamples.IsFirstByPointer), "because of the place of a struct with references as one of another type")]
    [InlineData(nameof(OneMemorySamples.IsWhereItsFirstIs), "because of whether a struct and one of its fields stand at the same place")]
    [InlineData(nameof(OneMemorySamples.HasAddressOfItsFirst), "because of the address of a struct in a variable as a number")]
    public void Where_a_model_ends_it_says_why(string name, string reason)
    {
        var models = new CodeModels();
        models.AddInMemory(CompiledOf(Methods().Single(m => m.Name == name)));
        Assert.Contains(reason, models.Write(), StringComparison.Ordinal);
    }

    [Theory]
    [InlineData("LastOfARow", false)]
    [InlineData("BehindARow", true)]
    [InlineData("WritesARow", false)]
    [InlineData("WritesTwoOfOne", true)]
    [InlineData("WritesFiveOfFour", true)]
    [InlineData("ClearsAllOfFour", false)]
    [InlineData("ClearsFiveOfFour", true)]
    [InlineData("ReadsAsMuchAsAnother", true)]
    // A span that the code makes of a whole text or array is as long as that.
    [InlineData("ReadsAText", false)]
    [InlineData("WritesIntoAnArray", false)]
    [InlineData("WritesBytes", false)]
    [InlineData("ReadsBytesAsCharacters", true)]
    public void A_model_says_nothing_of_what_stands_behind_a_row(string name, bool isLost)
    {
        var models = new CodeModels();
        models.AddInMemory(CompiledOf(typeof(OneMemorySamples).GetMethod(name, BindingFlags.Static | BindingFlags.NonPublic)!));
        Assert.Equal(isLost, models.Write().Contains(".lost", StringComparison.Ordinal));
    }

    /// <summary>Whoever asks why a method of .NET has no model for itself follows all that the method calls, and for a task that is half of .NET. So a model of one method does not ask, and a handle is freed without that.</summary>
    [Theory]
    [InlineData("StartsATask")]
    [InlineData("FreesAHandle")]
    public void For_the_model_of_one_method_nobody_follows_all_that_it_calls(string name)
    {
        CodeModels.InMemoryOf(CompiledOf(typeof(OneMemorySamples).GetMethod(name, BindingFlags.Static | BindingFlags.NonPublic)!));
        Assert.Empty(_library.RefusedInMemory);
    }

    [Fact]
    public void A_handle_that_is_freed_is_known()
    {
        var models = new CodeModels();
        models.AddInMemory(CompiledOf(typeof(OneMemorySamples).GetMethod("FreesAHandle", BindingFlags.Static | BindingFlags.NonPublic)!));
        string text = models.Write();
        Assert.Contains("freeHandle", text, StringComparison.Ordinal);
        Assert.DoesNotContain("unknown", text, StringComparison.Ordinal);
    }

    /// <summary>How long a <c>Vector&lt;T&gt;</c> is, the processor decides. The model is about those where it has 32 bytes, and a proof has to say so.</summary>
    [Theory]
    [InlineData(nameof(OneMemorySamples.AddsLongVectors))]
    [InlineData(nameof(OneMemorySamples.GivesPlaceOfLongVector))]
    public void A_model_with_vectors_of_the_processor_asks_how_long_they_are(string name)
    {
        var models = new CodeModels();
        MethodModel model = CodeModels.InMemoryOf(CompiledOf(typeof(OneMemorySamples).GetMethod(name)!));
        models.AddInMemory(model.Method);
        Assert.True(model.HasLongVectors);
        Assert.Contains(": Dotnet.LongVectors)", models.Write(), StringComparison.Ordinal);
    }

    /// <summary>A pointer that was made from a number is this number, and nobody has to know where it leads.</summary>
    [Theory]
    [InlineData(nameof(OneMemorySamples.IsOneAddress))]
    [InlineData(nameof(OneMemorySamples.IsAddressBelow))]
    [InlineData(nameof(OneMemorySamples.BetweenAddresses))]
    public void A_model_compares_pointers_made_from_numbers_as_these_numbers(string name)
    {
        var models = new CodeModels();
        models.AddInMemory(CompiledOf(typeof(OneMemorySamples).GetMethod(name)!));
        Assert.DoesNotContain("addressOf", models.Write(), StringComparison.Ordinal);
    }

    /// <summary>A search goes through a text with two references to it, and compares how far they are. Behind a loop the model still knows that both lead to the same text, so where that stands does not matter.</summary>
    [Theory]
    [InlineData(nameof(OneMemorySamples.PlaceOf))]
    [InlineData(nameof(OneMemorySamples.LastPlaceOf))]
    [InlineData(nameof(OneMemorySamples.PlaceOfEither))]
    public void A_search_does_not_ask_where_the_text_stands(string name)
    {
        var models = new CodeModels();
        models.AddInMemory(CompiledOf(Methods().Single(m => m.Name == name)));
        Assert.DoesNotContain("addressOf", models.Write(), StringComparison.Ordinal);
    }

    /// <summary>An array keeps its length and its type. So an index that stands in the code needs no question after a call either, unless the array has another length on another way.</summary>
    [Theory]
    [InlineData(nameof(OneMemorySamples.LastOfThree), false)]
    [InlineData(nameof(OneMemorySamples.ThirdOfTwoOrThree), true)]
    [InlineData(nameof(OneMemorySamples.ThirdOfTwoOrThreeAfterAnother), true)]
    [InlineData(nameof(OneMemorySamples.FirstOfARow), false)]
    public void A_model_knows_how_long_an_array_is_that_was_made_in_it(string name, bool asks)
    {
        var models = new CodeModels();
        models.AddInMemory(CompiledOf(Methods().Single(m => m.Name == name)));
        string text = models.Write(), own = text[text.IndexOf($"OneMemorySamples.{name}.inMemory (m", StringComparison.Ordinal)..];
        Assert.Equal(asks, own.Contains("IndexOutOfRangeException", StringComparison.Ordinal));
        Assert.DoesNotContain("ArrayTypeMismatchException", own, StringComparison.Ordinal);
        Assert.DoesNotContain(".lost", own, StringComparison.Ordinal);
    }

    /// <summary>Two generic structs over each other have one shape only when .NET puts each field of both at the same place.</summary>
    [Fact]
    public void Structs_over_each_other_whose_fields_stand_in_another_order_have_no_model()
    {
        var problem = Assert.Throws<NotModeledException>(() => ModelOf(typeof(OneMemorySamples).GetMethod(nameof(OneMemorySamples.KeyOfOther), BindingFlags.Static | BindingFlags.NonPublic)!));
        Assert.Equal("a type with a layout of its own", problem.Construct);
    }

    /// <summary>C# warns of a pointer to such a struct. In the instructions it is a number that can lead to anything.</summary>
    [Theory]
    [InlineData(typeof(OneMemorySamples.Only), false)]
    [InlineData(typeof(OneMemorySamples.ObjectBehind), true)]
    public void A_pointer_to_a_struct_leads_to_its_first_field_only_when_there_is_no_other(Type type, bool ends)
    {
        string folder = Directory.CreateTempSubdirectory("diesis-pointer-").FullName;
        try
        {
            string path = Path.Combine(folder, "Written.dll");
            var assembly = new PersistedAssemblyBuilder(new AssemblyName("Written"), typeof(object).Assembly);
            TypeBuilder user = assembly.DefineDynamicModule("Written").DefineType("Written.User", TypeAttributes.Public);
            ILGenerator code = user.DefineMethod("First", MethodAttributes.Public | MethodAttributes.Static, typeof(object), [type]).GetILGenerator();
            code.Emit(OpCodes.Ldarga_S, (byte)0);
            code.Emit(OpCodes.Conv_U);
            code.Emit(OpCodes.Ldind_Ref);
            code.Emit(OpCodes.Ret);
            user.CreateType();
            assembly.Save(path);
            var models = new CodeModels();
            models.AddInMemory(Assert.Single(CodeModels.Find(_library.Open(path), "Written.User.First")));
            Assert.Equal(ends, models.Write().Contains("because of the place of a struct with references as one of another type", StringComparison.Ordinal));
        }
        finally
        {
            Directory.Delete(folder, recursive: true);
        }
    }

    /// <summary>The method with the call has other parameters than the code at the address, so what it can reach says nothing of what that code can.</summary>
    [Theory]
    [InlineData(nameof(ByAddressSamples.GivesMore))]
    [InlineData(nameof(ByAddressSamples.GivesLess))]
    public void Nothing_is_said_of_what_code_at_an_address_leaves_as_it_is(string name)
    {
        CilMethod method = CompiledOf(typeof(ByAddressSamples).GetMethod(name)!);
        CodeModels.InMemoryWithCallees(method);
        MemoryCallStep call = Assert.Single(CodeModels.InMemoryCallsOf(CodeModels.InMemoryOf(method)));
        Assert.StartsWith("the code at an address, as void(", call.Unknown, StringComparison.Ordinal);
        Assert.Empty(call.Untouched);
    }

    /// <summary>An answer that nobody knows is a function of the memory. Two methods begin with the same one, so what they ask has to be in it.</summary>
    [Theory]
    [InlineData(nameof(AskingSamples.Greets), nameof(AskingSamples.GreetsToo), true)]
    [InlineData(nameof(AskingSamples.Greets), nameof(AskingSamples.SaysGoodbye), false)]
    [InlineData(nameof(AskingSamples.Greets), nameof(AskingSamples.GreetsTheNext), false)]
    [InlineData(nameof(AskingSamples.Joins), nameof(AskingSamples.JoinsTheOtherWay), false)]
    [InlineData(nameof(AskingSamples.IsYes), nameof(AskingSamples.IsNot), false)]
    [InlineData(nameof(OneMemorySamples.SmallOf), nameof(OneMemorySamples.SmallOfHalf), false)]
    [InlineData(nameof(OneMemorySamples.NameOfClass), nameof(OneMemorySamples.LongNameOfClass), false)]
    [InlineData(nameof(OneMemorySamples.ReadsValue), nameof(OneMemorySamples.ReadsSmall), false)]
    public void Two_unknown_answers_are_one_only_when_the_same_was_asked(string first, string second, bool isOne)
    {
        // An answer is asked from the memory at this point. What it depends on stands before it.
        string[][] asked = [.. ((string[])[first, second]).Select(LinesOf)];
        Assert.Contains(asked[0], IsAsked);
        Assert.Equal(isOne, asked[0].SequenceEqual(asked[1]));

        string[] LinesOf(string name)
        {
            var models = new CodeModels();
            models.AddInMemory(CompiledOf(typeof(AskingSamples).GetMethod(name) ?? Methods().Single(m => m.Name == name)));
            string[] all = models.Write().Split('\n');
            // What is told, and what the names in it stand for. A name stands before the lines that use it.
            bool[] isPart = [.. all.Select(IsAsked)];
            for (int i = all.Length - 1; i >= 0; i--)
            {
                if (!isPart[i]) continue;
                foreach (Match used in Regex.Matches(all[i], @"\bv\d+\b"))
                {
                    int at = Array.FindLastIndex(all, i, line => line.Contains($"let {used.Value} :", StringComparison.Ordinal));
                    if (at >= 0) isPart[at] = true;
                }
            }
            return [.. all.Where((_, i) => isPart[i])];
        }

        // What is told before a question, or the question with all that it is given. The name of a type is an answer, too.
        static bool IsAsked(string line) => line.Contains(".tell", StringComparison.Ordinal) || line.Contains(".unknown ", StringComparison.Ordinal) || line.Contains("Dotnet.typeText ", StringComparison.Ordinal);
    }

    /// <summary>Which number an address of code is, nobody knows. The name of the method stands in the question.</summary>
    [Fact]
    public void Two_methods_have_two_addresses_to_ask_for()
        => Assert.All([(nameof(OneMemorySamples.AddressOfOne), "FloatOf(ulong)"), (nameof(OneMemorySamples.AddressOfAnother), "FloatOfShort(uint)")], asked =>
        {
            var models = new CodeModels();
            models.AddInMemory(CompiledOf(Methods().Single(m => m.Name == asked.Item1)));
            Assert.Contains($"m.answer64 \"the address of the code of Diesis.Proving.Tests.OneMemorySamples.{asked.Item2}\"", models.Write(), StringComparison.Ordinal);
        });

    /// <summary>.NET asks the condition before the <c>finally</c> block of the call has run, and what it saw then is not in the memory any more.</summary>
    [Fact]
    public void The_answer_of_a_condition_depends_on_what_was_there_at_the_beginning()
    {
        const string parameter = ".tellNumber (level.setWidth 64)", question = "whether the condition of a catch holds";
        var models = new CodeModels();
        models.AddInMemory(CompiledOf(Methods().Single(static m => m.Name == nameof(OneMemorySamples.SeesTheLevelInACall))));
        string text = models.Write();
        text = text[text.IndexOf(nameof(OneMemorySamples.SeesTheLevelInACall), StringComparison.Ordinal)..];
        int told = text.IndexOf(".tellMemory m", StringComparison.Ordinal), first = text.IndexOf(".write32", StringComparison.Ordinal);
        Assert.InRange(told, 0, first);
        Assert.Contains(parameter, text[told..first], StringComparison.Ordinal);
        Assert.Contains(question, text[first..], StringComparison.Ordinal);
    }

    /// <summary>A condition is asked at the time at which .NET asks it, before a <c>finally</c> of the method runs.</summary>
    [Theory]
    [InlineData(nameof(OneMemorySamples.AsksTheException))]
    [InlineData(nameof(OneMemorySamples.AsksATask))]
    [InlineData(nameof(OneMemorySamples.SeesTheLevel))]
    [InlineData(nameof(OneMemorySamples.CatchesWithALoop))]
    [InlineData(nameof(OneMemorySamples.WritesInACondition))]
    public void The_condition_of_a_catch_is_followed(string name)
    {
        var models = new CodeModels();
        models.AddInMemory(CompiledOf(Methods().Single(m => m.Name == name)));
        string text = models.Write();
        Assert.DoesNotContain("whether the condition of a catch holds", text, StringComparison.Ordinal);
        Assert.DoesNotContain("because of", text, StringComparison.Ordinal);
    }

    /// <summary>What the constructor of an exception keeps can be read where the exception is caught, and the runtime gives one that it makes itself a text that nobody knows.</summary>
    [Theory]
    [InlineData(nameof(OneMemorySamples.AsksTheException))]
    [InlineData(nameof(OneMemorySamples.WhatIsInWhatItThrows))]
    [InlineData(nameof(OneMemorySamples.WhatIsInWhatACallThrows))]
    [InlineData(nameof(OneMemorySamples.NumberOfWhatACallThrows))]
    [InlineData(nameof(OneMemorySamples.MarksWhatItCatches))]
    public void A_field_of_an_exception_is_never_lost(string name)
    {
        var models = new CodeModels();
        models.AddInMemory(CompiledOf(Methods().Single(m => m.Name == name)));
        // What a call that is lost leads to stands in brackets, and for each call it is the same.
        Assert.DoesNotContain(".lost", models.Write().Replace("(.value .lost)", "", StringComparison.Ordinal), StringComparison.Ordinal);
    }

    private MethodModel ModelOf(MethodInfo method)
    {
        CilMethod compiled = CompiledOf(method);
        CodeModels.InMemoryWithCallees(compiled);
        return CodeModels.InMemoryOf(compiled);
    }

    private CilMethod CompiledOf(MethodInfo method)
        => CilMethod.OfType(_library.Open(_loaded.Location), MetadataTokens.TypeDefinitionHandle(method.DeclaringType!.MetadataToken)).Single(m => MetadataTokens.GetToken(m.Handle) == method.MetadataToken);

    // ---- inputs ---------------------------------------------------------------------------

    /// <summary>The same numbers in an array of which each dimension begins at 1. C# makes none, but .NET does.</summary>
    private static int[,] FromOne(int[,] all)
    {
        var from = (int[,])Array.CreateInstance(typeof(int), [all.GetLength(0), all.GetLength(1)], [1, 1]);
        Array.Copy(all, from, all.Length);
        return from;
    }

    /// <summary>All combinations of the values for the parameters, or a part of them that stays the same from run to run.</summary>
    private static IEnumerable<Func<object?>[]> Inputs(Type[] parameters)
    {
        Func<object?>[][] values = [.. parameters.Select(ValuesOf)];
        long all = values.Aggregate(1L, static (n, v) => n * v.Length);
        var random = new Random(1);
        for (long i = 0; i < Math.Min(all, MostInputs); i++)
        {
            long rest = all <= MostInputs ? i : random.NextInt64(all);
            var one = new Func<object?>[values.Length];
            for (int p = 0; p < one.Length; p++)
            {
                one[p] = values[p][rest % values[p].Length];
                rest /= values[p].Length;
            }
            yield return one;
        }
    }

    private static readonly double[] s_doubles =
    [
        0, -0.0, 1, -1, 0.5, -0.5, 1.5, 2.5, 254.9, 255, 255.5, 256, -128, -128.9, -129, 127.9, 128, 32767, 32767.9, 32768, -32768, -32768.9, -32769, 65535, 65535.9, 65536,
        2147483647, 2147483647.9, 2147483648, -2147483648, -2147483648.9, -2147483649, 4294967295, 4294967295.9, 4294967296, 9223372036854774784, 9223372036854775808, -9223372036854775808, -9223372036854777856.0,
        18446744073709549568, 18446744073709551616.0, 1e300, -1e300, double.Epsilon, double.PositiveInfinity, double.NegativeInfinity, double.NaN, BitConverter.UInt64BitsToDouble(0x7ff0000000000001), BitConverter.UInt64BitsToDouble(0xfff8000000000123),
    ];

    private static readonly long[] s_numbers = [0, 1, 2, 3, 5, 7, -1, -2, 30, 31, 64, 97, 255, 256, 1023, int.MaxValue, int.MinValue, uint.MaxValue, long.MaxValue, long.MinValue, 0x0123456789abcdef, 0x7ff0000000000001,
        // As a float, one rounding gives something else than two.
        unchecked((long)0x8000008000000001)];

    private static readonly OneMemorySamples.Dog s_dog = new() { Legs = 4, Name = "Rex" };

    private static Func<object?>[] ValuesOf(Type type)
    {
        if (type == typeof(double)) return Given(s_doubles);
        if (type == typeof(float)) return Given(s_doubles.Select(static d => (float)d).Append(BitConverter.UInt32BitsToSingle(0x7f800001)));
        if (type == typeof(Int128)) return Given<Int128>([0, 1, -1, Int128.MaxValue, new Int128(0x0123456789abcdef, 0xfedcba9876543210)]);
        if (Nullable.GetUnderlyingType(type) is { } content) return [static () => null, .. ValuesOf(content)];
        if (type.IsEnum) return [.. Enumerable.Range(-1, 8).Select(n => (Func<object?>)(() => Enum.ToObject(type, n)))];
        if (type == typeof(nint)) return Given(s_numbers.Select(static n => (nint)n));
        if (type.IsPrimitive) return Given(s_numbers.Select(n => Type.GetTypeCode(type) switch
        {
            TypeCode.Boolean => (n & 1) != 0, TypeCode.Char => (char)n, TypeCode.SByte => (sbyte)n, TypeCode.Byte => (byte)n, TypeCode.Int16 => (short)n, TypeCode.UInt16 => (ushort)n,
            TypeCode.Int32 => (int)n, TypeCode.UInt32 => (uint)n, TypeCode.UInt64 => (ulong)n, _ => (object)n,
        }).Distinct());
        if (type == typeof(string)) return Given<object?>([null, "", "a", "ab", "abc", "b", "A", "\0a", "ß", "ss", new string(['a', 'b'])]);
        if (type == typeof(Type)) return Given<object?>([null, typeof(int), typeof(string), typeof(double), typeof(int[]), typeof(OneMemorySamples.Animal), typeof(OneMemorySamples.Dog), typeof(OneMemorySamples.Color), typeof(List<int>), typeof(IDisposable), typeof(object)]);
        if (type == typeof(object) || type == typeof(OneMemorySamples.Animal))
        {
            Func<object?>[] animals = [static () => null, static () => s_dog, static () => new OneMemorySamples.Dog { Legs = 3 }, static () => new OneMemorySamples.Cat { Weight = 4.5 }, static () => new OneMemorySamples.Animal { Legs = 6 }];
            return type != typeof(object) ? animals : [.. animals, static () => "a text", static () => 7, static () => new int[2], static () => OneMemorySamples.Color.Blue, static () => typeof(int)];
        }
        if (type == typeof(OneMemorySamples.Code)) return [static () => null, static () => new OneMemorySamples.Code()];
        if (type == typeof(OneMemorySamples.Only)) return [static () => default(OneMemorySamples.Only), static () => new OneMemorySamples.Only { It = s_dog }];
        if (type == typeof(OneMemorySamples.ObjectBehind)) return [static () => default(OneMemorySamples.ObjectBehind), static () => new OneMemorySamples.ObjectBehind { Struct = { It = s_dog }, Object = "behind" }];
        if (type == typeof(OneMemorySamples.LeftAndRight)) return [static () => default(OneMemorySamples.LeftAndRight), static () => new OneMemorySamples.LeftAndRight { Left = 3, Right = -4 }];
        if (type == typeof(OneMemorySamples.LeftAndRight[])) return [static () => null, static () => Array.Empty<OneMemorySamples.LeftAndRight>(), static () => new OneMemorySamples.LeftAndRight[3]];
        if (type == typeof(OneMemorySamples.HasObjectLast)) return [static () => null, static () => new OneMemorySamples.HasObjectLast { Before = 5, Last = { Number = 7, It = s_dog } }];
        if (type == typeof(OneMemorySamples.TwoNumbers)) return [static () => null, static () => new OneMemorySamples.TwoNumbers { First = 3 }];
        if (type == typeof(OneMemorySamples.ObjectLast[])) return [static () => null, static () => new OneMemorySamples.ObjectLast[3]];
        if (type == typeof(Memory<char>)) return [static () => default(Memory<char>), static () => new Memory<char>(new char[5], 1, 3)];
        if (type == typeof(System.Threading.Tasks.Task)) return [static () => null, static () => System.Threading.Tasks.Task.CompletedTask, static () => System.Threading.Tasks.Task.FromCanceled(new System.Threading.CancellationToken(canceled: true))];
        if (type == typeof(OneMemorySamples.Measure)) return [static () => null, static () => new OneMemorySamples.Measure { Value = 1.5, Small = -2, Maybe = 3 }];
        if (type == typeof(OneMemorySamples.Either)) return [static () => default(OneMemorySamples.Either), static () => new OneMemorySamples.Either { Name = "a", Double = -1.25, Tag = s_dog, Kind = 9 }];
        if (type == typeof(OneMemorySamples.Holder)) return [static () => null, static () => new OneMemorySamples.Holder(), static () => new OneMemorySamples.Holder { One = { Name = "b", Double = 1e300, Tag = "c" }, Two = { Real = 0.5f } }];
        if (type == typeof(int[,])) return [static () => null, static () => new int[0, 3], static () => new[,] { { 5, -6, 7 }, { 8, 9, 10 } }, static () => FromOne(new[,] { { 1, 2 }, { 3, 4 } }), static () => new[,] { { 9 }, { 8 }, { 7 } }];
        if (type == typeof(double[,])) return [static () => null, static () => new double[0, 0], static () => new[,] { { 1.5, double.NaN }, { -0.0, 2 } }];
        if (type == typeof(string[,])) return [static () => null, static () => new[,] { { "a", null }, { "b", "c" } }];
        if (type == typeof(object[,])) return [static () => null, static () => new object?[,] { { "a" }, { 1 } }, static () => new[,] { { "a" }, { "b" } }, static () => new object[1, 1]];
        if (type == typeof(long[,,])) return [static () => null, static () => new long[2, 3, 4], static () => new long[0, 1, 0]];
        if (type == typeof(OneMemorySamples.Parts)) return [static () => default(OneMemorySamples.Parts), static () => new OneMemorySamples.Parts { Bytes = new ArraySegment<byte>([5, 6, 7], 1, 2) }, static () => new OneMemorySamples.Parts { Characters = new ArraySegment<char>(['a', 'b'], 1, 1) }];
        if (type == typeof(OneMemorySamples.PartsHolder)) return [static () => null, static () => new OneMemorySamples.PartsHolder { Kind = 7 }, static () => new OneMemorySamples.PartsHolder { Kind = 1, Parts = { Bytes = new ArraySegment<byte>([5, 6, 7], 1, 2) } }, static () => new OneMemorySamples.PartsHolder { Kind = 2, Parts = { Characters = new ArraySegment<char>(['a', 'b'], 1, 1) } }];
        if (type == typeof(OneMemorySamples.Point[])) return [static () => null, static () => Array.Empty<OneMemorySamples.Point>(), static () => s_doubles.Select(static d => new OneMemorySamples.Point { X = d, Y = -d, Z = (float)d }).ToArray()];
        if (type == typeof(OneMemorySamples.Large[])) return [static () => null, static () => Larges(1), static () => Larges(3)];
        if (type == typeof(object[])) return [static () => null, static () => Array.Empty<object>(), static () => new object?[] { "a", null, s_dog }];
        if (type == typeof(double[])) return [static () => null, static () => Array.Empty<double>(), static () => new double[] { 1, 2 }, static () => (double[])s_doubles.Clone(), static () => s_doubles.Reverse().ToArray(), static () => s_doubles[..45]];
        if (type == typeof(float[])) return [static () => null, static () => new float[] { 1, 2 }];
        if (type == typeof(int[])) return [static () => null, static () => Array.Empty<int>(), static () => new[] { 1, -2, 0x01020304 }];
        if (type == typeof(Exception)) return [static () => null, static () => new InvalidOperationException("a")];
        if (type == typeof(Exception[])) return [static () => null, static () => Array.Empty<Exception>(), static () => new Exception?[] { new FormatException("a"), null }, static () => new Exception[] { new FormatException("a") }];
        if (type == typeof(Array)) return [static () => null, static () => new int[4], static () => new long[] { 1, 2, 3 }, static () => new[] { "a", "b" }, static () => new[,] { { 1, 2 }, { 3, 4 } }];
        if (type == typeof(char[])) return [static () => null, static () => Array.Empty<char>(), static () => new[] { 'a', 'b', '\u00df', 'b' }];
        if (type == typeof(long[])) return [static () => null, static () => Array.Empty<long>(), static () => new long[] { 1, -2, 3, 4 }];
        if (type == typeof(short[])) return [static () => null, static () => new short[] { 1, -2, 0x0102, 9, 8 }];
        if (type == typeof(byte[])) return [static () => null, static () => Array.Empty<byte>(), static () => new byte[] { 1 }, static () => Enumerable.Range(1, 40).Select(static n => (byte)n).ToArray()];
        if (type == typeof(ReadOnlySpan<char>)) return [static () => new RealSpan(null, 0, 0), static () => new RealSpan("abc".ToCharArray(), 0, 3), static () => new RealSpan("aab".ToCharArray(), 1, 2), static () => new RealSpan("a".ToCharArray(), 0, 1)];
        throw new NotSupportedException($"no inputs for {type}");
    }

    private static Func<object?>[] Given<T>(IEnumerable<T> values) => [.. values.Select(static v => (Func<object?>)(() => v))];

    private static OneMemorySamples.Large[] Larges(int count)
    {
        var all = new OneMemorySamples.Large[count];
        for (int i = 0; i < count; i++) (all[i].First, all[i].Last) = (i + 5, i - 5);
        return all;
    }

    /// <summary>Whoever changes an older memory forgets what was written since then. The translator says so itself, whatever step does it, and on each of several ways.</summary>
    [Fact]
    public void A_step_that_changes_an_older_memory_has_no_model()
    {
        var values = new ModelValues();
        ModelValue begin = values.Variable(ModelType.Memory, "m"), other = values.Variable(ModelType.Memory, "m"), isSo = values.Variable(ModelType.Bool, "b");
        ModelValue now = After(begin, 1), next = After(now, 2);
        foreach (ModelValue good in (ModelValue[])[now, next, values.Select(isSo, next, now), After(values.Select(isSo, now, next), 3), values.Select(isSo, After(values.Select(isSo, next, now), 4), next)])
        {
            MemoryState state = Now();
            state.Memory = good;
            Assert.Same(good, state.Memory);
        }
        foreach (ModelValue old in (ModelValue[])[begin, other, After(begin, 2), After(other, 1), values.Select(isSo, now, begin), values.Select(isSo, After(begin, 2), next), After(values.Select(isSo, next, After(begin, 3)), 4)])
        {
            MemoryState state = Now();
            Assert.Equal("a step that forgets what was written before it", Assert.Throws<NotModeledException>(() => state.Memory = old).Construct);
            Assert.Same(now, state.Memory);
            // A call, and the time at which a value was read, give another one.
            state.GoOnWith(old);
            Assert.Same(old, state.Memory);
        }

        MemoryState Now() => new(now, null, new MemoryVariables(0), []);
        ModelValue After(ModelValue memory, ulong number) => values.Calculate(RealFunction.OfMemory("freeBlock"), memory, values.Literal(64, number));
    }
}
