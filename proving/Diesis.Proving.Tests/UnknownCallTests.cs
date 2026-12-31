// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Buffers;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Reflection.Metadata.Ecma335;
using Xunit;
using static Diesis.Proving.Tests.UnknownCallSamples;

namespace Diesis.Proving.Tests;

/// <summary>Models with one memory for methods that call code of which nobody knows what it does. The real code runs in the middle of each run of a model, and does what it can to objects of which the model says that it cannot reach them.</summary>
public sealed class UnknownCallTests : IDisposable
{
    private readonly Assembly _loaded = typeof(UnknownCallSamples).Assembly;
    private readonly CodeLibrary _library = CodeLibrary.Beside(typeof(UnknownCallSamples).Assembly.Location, Path.GetDirectoryName(typeof(object).Assembly.Location));

    public void Dispose() => _library.Dispose();

    public static TheoryData<string> Names => [.. Methods().Select(static m => m.Name)];

    private static IEnumerable<MethodInfo> Methods() => typeof(UnknownCallSamples).GetMethods(BindingFlags.Static | BindingFlags.Public | BindingFlags.DeclaredOnly);

    [Theory, MemberData(nameof(Names))]
    public void A_model_goes_on_with_whatever_a_call_does_that_nobody_knows(string name)
    {
        MethodInfo method = Methods().Single(m => m.Name == name);
        MethodModel model = ModelOf(method);
        var call = new RealCall(method);
        int asked = 0;
        var runs = new MemoryRuns(_library, _loaded) { MayRun = static _ => true, Asked = names => asked += names.Count };
        foreach (Func<object?>[] input in Inputs([.. method.GetParameters().Select(static p => p.ParameterType)]))
        {
            object?[] Make()
            {
                Reset();
                return [.. input.Select(static make => make())];
            }

            (MemoryRunOutcome outcome, string about) = runs.CompareInPieces(model, call, Make);
            Assert.True(outcome == MemoryRunOutcome.Same, $"{name}: {outcome}, {about}");
        }
        Assert.True(asked > 0, "no call of this kind has run");
    }

    [Theory, MemberData(nameof(Names))]
    public void A_model_names_the_calls_that_nobody_knows_and_says_what_they_cannot_change(string name)
    {
        MethodInfo method = Methods().Single(m => m.Name == name);
        NobodyKnowsAttribute wanted = method.GetCustomAttribute<NobodyKnowsAttribute>()!;
        MemoryCallStep[] calls = UnknownIn(ModelOf(method));
        Assert.Equal(wanted.Calls.Order(StringComparer.Ordinal), calls.Select(static c => c.Unknown!).Order(StringComparer.Ordinal));
        Assert.Equal(wanted.Keeps, calls.Min(static c => c.Untouched.Count(static u => u.Count is null)));
    }

    [Fact]
    public void Two_calls_that_nobody_knows_are_never_said_to_give_the_same()
    {
        MethodModel model = ModelOf(Methods().Single(static m => m.Name == nameof(GivesTheSameTwice)));
        MemoryCallStep[] calls = UnknownIn(model);
        Assert.Equal(2, calls.Length);
        Assert.Equal(calls[0].Unknown, calls[1].Unknown);
        Assert.NotSame(calls[0].Arguments[0], calls[1].Arguments[0]);
        Assert.Contains(MethodTranslator.EveryPlace(model.Root), p => p.Step is ReturnStep { Result: { Operation: ModelOperation.EndValue } end } && end.Arguments[0] is { IsLiteral: false });
    }

    [Theory]
    [InlineData(nameof(WritesToAText), 1)]
    [InlineData(nameof(MakesAText), 1)]
    [InlineData(nameof(ReadsAText), 0)]
    [InlineData(nameof(KindOfAnswer), 0)]
    public void Only_a_call_that_can_write_to_a_text_changes_one(string name, int written)
        => Assert.Equal(written, Assert.Single(UnknownIn(ModelOf(Methods().Single(m => m.Name == name)))).Written!.Count);

    private static MemoryCallStep[] UnknownIn(MethodModel model) => [.. MethodTranslator.EveryPlace(model.Root).Select(static p => p.Step).OfType<MemoryCallStep>().Where(static c => c.Unknown is not null).Distinct()];

    private MethodModel ModelOf(MethodInfo method)
    {
        CodeAssembly assembly = _library.Open(_loaded.Location);
        CilMethod compiled = CilMethod.OfType(assembly, MetadataTokens.TypeDefinitionHandle(method.DeclaringType!.MetadataToken)).Single(m => MetadataTokens.GetToken(m.Handle) == method.MetadataToken);
        CodeModels.InMemoryWithCallees(compiled);
        return CodeModels.InMemoryOf(compiled);
    }

    // ---- inputs ---------------------------------------------------------------------------

    private static void Reset() => (Kept.Array, Kept.One, Kept.Count) = ([5, 6], null, 0);

    /// <summary>All combinations of the values for the parameters.</summary>
    private static IEnumerable<Func<object?>[]> Inputs(Type[] parameters)
        => parameters.Select(ValuesOf).Aggregate((IEnumerable<Func<object?>[]>)[[]], static (all, values) => all.SelectMany(_ => values, static (before, one) => (Func<object?>[])[.. before, one]));

    private static Func<object?>[] ValuesOf(Type type)
    {
        if (type == typeof(int)) return [static () => 0, static () => 1, static () => 7];
        // All code that is given from outside, and what it does to whatever it can reach.
        if (type == typeof(Action)) return Given<Action?>(null, Nothing, ChangeAll, TakeAway, static () => throw new InvalidOperationException("one"), static () => throw new ArgumentException("two", "name"), static () => throw new ArgumentException("three"), ChangeAndThrow);
        if (type == typeof(Func<int, int>)) return Given<Func<int, int>?>(null, static n => n + 1, static n => Kept.Count += n, static n => n == 7 ? throw new TimeoutException() : 1);
        if (type == typeof(Func<object?>)) return Given<Func<object?>>(static () => null, static () => "text", static () => 12, static () => new[] { 1, 2 }, static () => new int[1], static () => new List<int>(), static () => throw new Carrier([1]));
        if (type == typeof(Action<int[]>)) return Given<Action<int[]>>(static all => all[0] = 9, static all => Kept.Array = all, static _ => { });
        if (type == typeof(Action<int[][]>)) return Given<Action<int[][]>>(static all => all[0][0] = 9, static all => all[0] = [8]);
        if (type == typeof(Action<(int, int[])>)) return Given<Action<(int Number, int[] All)>>(static both => both.All[0] = both.Number + 8, static both => Kept.Array = both.All);
        if (type == typeof(Action<Action>)) return Given<Action<Action>>(static act => act(), static act => Kept.One = act);
        if (type == typeof(Action<Memory<int>>)) return Given<Action<Memory<int>>>(static all => all.Span[0] = 9, static all => Kept.One = all);
        if (type == typeof(Changer)) return Given<Changer>((ref n) => n += 5, (ref n) => n = n > 1 ? throw new InvalidOperationException() : 4);
        if (type == typeof(Filler)) return Given<Filler>(static to => to.Fill('b'), static to => to[1] = 'c', static _ => { });
        if (type == typeof(Reader)) return Given<Reader>(static from => from[1], static from => from.Length);
        if (type == typeof(SpanAction<char, int>)) return Given<SpanAction<char, int>>(static (to, n) => to.Fill((char)('a' + n)), static (to, n) => to[n] = 'x');
        if (type == typeof(IEnumerable<int>)) return [static () => null, static () => Array.Empty<int>(), static () => new List<int> { 1, 2, 3 }, static () => new HashSet<int> { 4, 5 }, static () => Enumerable.Range(1, 5).Select(static n => 12 / (4 - n))];
        if (type == typeof(IDictionary<int, int>)) return [static () => null, static () => new Dictionary<int, int> { [1] = 5 }, static () => new SortedList<int, int> { [7] = 8 }];
        if (type == typeof(IFormattable)) return [static () => null, static () => 255, static () => 1.5, static () => new DateTime(2)];
        if (type == typeof(object)) return [static () => null, static () => Kept.Array, static () => new int[3], static () => "text"];
        if (type == typeof(Node)) return [static () => null, static () => new Node(), static () => Kept.One = new Node()];
        throw new NotSupportedException($"no inputs for {type}");
    }

    private static Func<object?>[] Given<T>(params T[] values) => [.. values.Select(static v => (Func<object?>)(() => v))];

    private static void Nothing()
    {
    }

    /// <summary>Writes to everything that it can find.</summary>
    private static void ChangeAll()
    {
        Kept.Count += 3;
        if (Kept.Array is { } all) Array.Fill(all, 77);
        switch (Kept.One)
        {
            case Node node:
                node.Value = 66;
                if (node.Array is { } inside) Array.Fill(inside, 55);
                break;
            case Registered one:
                one.Value = 44;
                break;
            case Carrier carrier:
                carrier.Load[0] = 33;
                break;
            case Action act:
                act();
                break;
            case Memory<int> memory:
                memory.Span[0] = 22;
                break;
        }
    }

    private static void TakeAway() => (Kept.Array, Kept.One, Kept.Count) = (null, null, -1);

    private static void ChangeAndThrow()
    {
        ChangeAll();
        throw new Carrier([1, 2]);
    }
}
