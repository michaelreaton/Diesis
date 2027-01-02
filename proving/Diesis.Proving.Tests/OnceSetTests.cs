// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Globalization;
using System.Linq;
using System.Reflection;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using System.Runtime.CompilerServices;
using Diesis.Samples.Calls;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>What a model says of a <c>readonly</c> static field that the static constructor has written in one place: it is a constant, also for a call of which nobody knows what it does.</summary>
public sealed class OnceSetTests : IDisposable
{
    private readonly Assembly _loaded = typeof(OnceSetSamples).Assembly;
    private readonly CodeLibrary _library = CodeLibrary.Beside(typeof(OnceSetSamples).Assembly.Location, System.IO.Path.GetDirectoryName(typeof(object).Assembly.Location));

    public void Dispose() => _library.Dispose();

    public static TheoryData<string> Names => [.. Methods().Select(static m => m.Name)];

    private static MethodInfo[] Methods() => typeof(OnceSetSamples).GetMethods(BindingFlags.Static | BindingFlags.Public | BindingFlags.DeclaredOnly);

    /// <summary>The models of these methods read nothing of it from the memory, so the call that nobody knows is the only thing that they do not say.</summary>
    [Theory, MemberData(nameof(Names))]
    public void A_field_that_is_written_once_is_a_constant(string name)
    {
        MethodInfo method = Methods().Single(m => m.Name == name);
        MethodModel model = ModelOf(method);
        Type[] parameters = [.. method.GetParameters().Select(static p => p.ParameterType)];
        string[] unknown = [.. MethodTranslator.EveryPlace(model.Root).Select(static p => p.Step).OfType<MemoryCallStep>().Select(static c => c.Unknown).OfType<string>().Distinct()];
        Assert.Equal(parameters is [var only] && only == typeof(Action) ? ["virtual void System.Action.Invoke()"] : [], unknown);
        Assert.DoesNotContain("staticsOf", TextOf(CompiledOf(method)), StringComparison.Ordinal);
        var runs = new MemoryRuns(_library, _loaded) { MayRun = static _ => true };
        foreach (Func<object?>[] input in Inputs(parameters))
        {
            (MemoryRunOutcome outcome, string about) = runs.CompareInPieces(model, new RealCall(method), () => [.. input.Select(static make => make())]);
            Assert.True(outcome == MemoryRunOutcome.Same, $"{name}: {outcome}, {about}");
        }
    }

    /// <summary>C# makes the object, writes into it, and only then puts it into the field.</summary>
    [Theory]
    [InlineData("s_primes", ILOpCode.Newarr)]
    [InlineData("s_names", ILOpCode.Newarr)]
    [InlineData("s_things", ILOpCode.Newarr)]
    [InlineData("s_set", ILOpCode.Newobj)]
    [InlineData("s_filled", ILOpCode.Newobj)]
    [InlineData("s_asObject", ILOpCode.Ldstr)]
    public void The_instruction_that_makes_the_object_is_found_behind_those_that_fill_it(string field, ILOpCode maker)
        => Assert.Equal(maker, Once(typeof(OnceSetSamples), field)!.Value!.Value.Operation);

    [Theory]
    [InlineData(typeof(NotOnceSetSamples.ByAChoice))]
    [InlineData(typeof(NotOnceSetSamples.OnOneWay))]
    [InlineData(typeof(NotOnceSetSamples.BesideACatch))]
    [InlineData(typeof(NotOnceSetSamples.Twice))]
    [InlineData(typeof(NotOnceSetSamples.ByItsReferenceToo))]
    [InlineData(typeof(NotOnceSetSamples.ByAMethod))]
    public void Of_a_field_that_can_be_empty_it_is_only_known_that_it_stays(Type type)
    {
        OnceSet known = Once(type, "Field")!;
        Assert.False(known.Value is { Operation: ILOpCode.Newobj or ILOpCode.Newarr or ILOpCode.Ldstr });
        Assert.False(known.IsAlone);
    }

    [Theory]
    [InlineData(typeof(NotOnceSetSamples.ThroughAReference))]
    [InlineData(typeof(NotOnceSetSamples.OfEachThread))]
    [InlineData(typeof(NotOnceSetSamples.NotReadOnly))]
    public void Nothing_is_said_of_a_field_that_can_be_written_later(Type type) => Assert.Null(Once(type, "Field"));

    /// <summary>The model says that the field has an object, and that holds only when the static constructor has come to its end. So the model asks for that.</summary>
    [Fact]
    public void A_method_that_can_come_too_early_asks_for_the_end_of_the_static_constructor()
    {
        Assert.False(TooEarlySamples.WasThere);
        Assert.True(TooEarlySamples.IsThere());
        MethodModel model = ModelOf(typeof(TooEarlySamples).GetMethod(nameof(TooEarlySamples.IsThere))!);
        Assert.Contains(model.Conditions(), static c => c.Kind == ConditionKind.StartedType);
        Assert.DoesNotContain(ModelOf(typeof(OnceSetSamples).GetMethod(nameof(OnceSetSamples.IsStillTheSame))!).Conditions(), static c => c.Kind == ConditionKind.StartedType);
    }

    /// <summary>While it runs, the field may still be empty. So the model asks the memory whether there is an object, and does not say that there is one.</summary>
    [Fact]
    public void The_static_constructor_itself_reads_the_field_from_the_memory()
    {
        CodeAssembly assembly = _library.Open(_loaded.Location);
        string text = TextOf(CilMethod.OfType(assembly, MetadataTokens.TypeDefinitionHandle(typeof(TooEarlySamples).MetadataToken), ".cctor").Single());
        Assert.DoesNotContain("onceSet", text, StringComparison.Ordinal);
        Assert.Contains("readObject", text, StringComparison.Ordinal);
    }

    /// <summary>The static constructor says how long the table is that it makes, so the model has the number and does not ask the memory.</summary>
    [Fact]
    public void The_length_of_a_table_is_a_number()
        => Assert.DoesNotContain(".length", TextOf(CompiledOf(typeof(OnceSetSamples).GetMethod(nameof(OnceSetSamples.OfTables))!)), StringComparison.Ordinal);

    private static string TextOf(CilMethod method)
    {
        var models = new CodeModels();
        models.AddInMemory(method);
        return models.Write();
    }

    private OnceSet? Once(Type type, string field)
    {
        CodeAssembly assembly = _library.Open(_loaded.Location);
        return _library.StaticFields.OnceIn(assembly, MetadataTokens.FieldDefinitionHandle(type.GetField(field, BindingFlags.Static | BindingFlags.Public | BindingFlags.NonPublic)!.MetadataToken));
    }

    private MethodModel ModelOf(MethodInfo method)
    {
        CilMethod compiled = CompiledOf(method);
        CodeModels.InMemoryWithCallees(compiled);
        return CodeModels.InMemoryOf(compiled);
    }

    private CilMethod CompiledOf(MethodInfo method)
        => CilMethod.OfType(_library.Open(_loaded.Location), MetadataTokens.TypeDefinitionHandle(method.DeclaringType!.MetadataToken)).Single(m => MetadataTokens.GetToken(m.Handle) == method.MetadataToken);

    private static IEnumerable<Func<object?>[]> Inputs(Type[] parameters) => parameters switch
    {
        [] => [[]],
        [var one] when one == typeof(int) => new[] { -3, -1, 0, 1, 2, 3, 100 }.Select(static n => (Func<object?>[])[() => n]),
        [var one] when one == typeof(OnceSetSamples.Pair) =>
            [[() => null], [() => new OnceSetSamples.Pair { First = "x", Second = 3 }], [() => new OnceSetSamples.Triple { First = new int[2], Second = 4, Third = 5 }]],
        _ => [[static () => (Action)(static () => { })], [OnceSetSamples.AddsToWhatChanges], [static () => (Action)(static () => throw new InvalidOperationException())]],
    };
}
