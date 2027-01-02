// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Reflection.Emit;
using System.Reflection.Metadata.Ecma335;
using Diesis.Samples.Calls;
using Xunit;
using static Diesis.Samples.Calls.UnknownCallSamples;

namespace Diesis.Proving.Tests;

/// <summary>Models with one memory for methods that call code of which nobody knows what it does. The real code runs in the middle of each run of a model, and does what it can to objects of which the model says that it cannot reach them.</summary>
public sealed class UnknownCallTests : IDisposable
{
    private readonly Assembly _loaded = typeof(UnknownCallSamples).Assembly;
    private readonly CodeLibrary _library = CodeLibrary.Beside(typeof(UnknownCallSamples).Assembly.Location, Path.GetDirectoryName(typeof(object).Assembly.Location));

    public void Dispose() => _library.Dispose();

    public static TheoryData<string> Names => [.. Methods().Select(static m => m.Name)];

    private static MethodInfo[] Methods() => typeof(UnknownCallSamples).GetMethods(BindingFlags.Static | BindingFlags.Public | BindingFlags.DeclaredOnly);

    [Theory, MemberData(nameof(Names))]
    public void A_model_goes_on_with_whatever_a_call_does_that_nobody_knows(string name)
    {
        MethodInfo method = Methods().Single(m => m.Name == name);
        MethodModel model = ModelOf(method);
        var call = new RealCall(method);
        int asked = 0;
        var runs = new MemoryRuns(_library, _loaded) { MayRun = static _ => true, AsksWhoDecides = true, Asked = names => asked += names.Count };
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
        Assert.True(asked > 0 != IsKnownHere(method), $"{asked} calls of this kind have run");
    }

    [Theory, MemberData(nameof(Names))]
    public void A_model_names_the_calls_that_nobody_knows_and_says_what_they_cannot_change(string name)
    {
        MethodInfo method = Methods().Single(m => m.Name == name);
        NobodyKnowsAttribute wanted = method.GetCustomAttribute<NobodyKnowsAttribute>()!;
        MemoryCallStep[] calls = UnknownIn(ModelOf(method));
        if (IsKnownHere(method))
        {
            Assert.Empty(calls);
            return;
        }
        Assert.Equal(wanted.Calls.Order(StringComparer.Ordinal), calls.Select(static c => c.Unknown!).Order(StringComparer.Ordinal));
        Assert.All(calls, c => Assert.Equal(wanted.OnlyCalculates, c.KeepsAll));
        Assert.Equal(wanted.Keeps, calls.Min(static c => c.Untouched.Count(static u => u.Count is null)));
    }

    /// <summary>No file has code of .NET for these, so what they do is decided outside of all that a model could be made of.</summary>
    [Theory]
    [InlineData(nameof(CallsNativeCode), "what the function OfNoLibrary of diesis-has-no-such-library does, which is not written for .NET")]
    [InlineData(nameof(Advises), "what the function madvise of libc does, which is not written for .NET")]
    [InlineData(nameof(KeepsAnError), "what the function getppid of libc does, which is not written for .NET")]
    [InlineData(nameof(AsHexadecimal), null)]
    [InlineData(nameof(GivesTheSameTwice), null)]
    public void A_call_says_what_it_asks_outside_of_NET(string name, string? asks)
        => Assert.All(UnknownIn(ModelOf(Methods().Single(m => m.Name == name))), c => Assert.Equal(asks, c.Asks));

    /// <summary>.NET makes such methods itself, as for a compiled <c>Regex</c>. They belong to no type and have no name that a model could say.</summary>
    [Fact]
    public void A_run_says_of_a_delegate_for_a_method_made_at_run_time_that_no_model_knows_it()
    {
        var made = new DynamicMethod("Same", typeof(int), [typeof(int)]);
        ILGenerator code = made.GetILGenerator();
        code.Emit(OpCodes.Ldarg_0);
        code.Emit(OpCodes.Ret);
        var world = new RealMemory(_library, _loaded);
        Assert.Equal([null, null], new RunMemory(world).Find(world.NumberOf(made.CreateDelegate<Func<int, int>>()))!.Cells);
    }

    /// <summary>A model leaves out how .NET searches for the text of a message. What that search notes for itself is another thing behind each exception.</summary>
    [Fact]
    public void A_run_compares_nothing_that_the_search_for_the_texts_of_net_notes_for_itself()
    {
        var world = new RealMemory(_library, _loaded);
        object?[] cells = new RunMemory(world).Find(world.StaticsOf("System.SR"))!.Cells;
        string[] compared = [.. _library.MemoryLayouts.OfStatics(world.TypeOf(typeof(object).Assembly.GetType("System.SR")!)).Fields.Values.Where(f => cells[f.Cell] is not null).Select(static f => f.Name)];
        Assert.Contains("s_usingResourceKeys", compared);
        Assert.DoesNotContain("_currentlyLoading", compared);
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

    /// <summary>A reference to a variable is in the hands of a call only while it runs, unless it can put it somewhere.</summary>
    [Theory]
    [InlineData(nameof(KeptPlaceSamples.GivesNoReference), true)]
    [InlineData(nameof(KeptPlaceSamples.GivesAReferenceBack), false)]
    [InlineData(nameof(KeptPlaceSamples.GivesAReferenceInAPlace), false)]
    public void A_variable_stays_only_when_no_call_can_have_kept_a_reference_to_it(string name, bool stays)
    {
        MemoryCallStep[] calls = UnknownIn(ModelOf(typeof(KeptPlaceSamples).GetMethod(name)!));
        Assert.Equal(2, calls.Length);
        Assert.Equal(stays, calls[1].Untouched.Count > 0);
    }

    [Fact]
    public void An_object_of_a_method_stays_when_a_method_that_it_calls_runs_what_nobody_knows()
    {
        MethodModel model = ModelOf(typeof(UnknownInsideSamples).GetMethod(nameof(UnknownInsideSamples.KeepsItsOwnBesideAMethod))!);
        MemoryCallStep call = Assert.Single(MethodTranslator.EveryPlace(model.Root).Select(static p => p.Step).OfType<MemoryCallStep>());
        Assert.Null(call.Unknown);
        Assert.Null(Assert.Single(call.Untouched).Count);
    }

    [Theory]
    [InlineData(nameof(UnknownInsideSamples.Ends))]
    [InlineData(nameof(UnknownInsideSamples.Stops))]
    public void A_call_on_null_throws_before_anybody_is_asked(string name)
    {
        MethodInfo method = typeof(UnknownInsideSamples).GetMethod(name)!;
        MethodModel model = ModelOf(method);
        Assert.NotEmpty(UnknownIn(model));
        int asked = 0;
        (MemoryRunOutcome outcome, string about) = new MemoryRuns(_library, _loaded) { MayRun = static _ => true, Asked = names => asked += names.Count }.CompareInPieces(model, new RealCall(method), static () => [null]);
        Assert.True(outcome == MemoryRunOutcome.Same, $"{name}: {outcome}, {about}");
        Assert.Equal(0, asked);
        Assert.Contains("System.NullReferenceException", string.Concat(ModelWriter.Write(model).Select(static d => d.Write())), StringComparison.Ordinal);
    }

    [Theory]
    [InlineData(nameof(UnknownInsideSamples.KeepsACopyOfAStruct))]
    [InlineData(nameof(UnknownInsideSamples.KeepsWhatItCopiesFrom))]
    public void An_array_stays_when_a_struct_is_copied_into_it_or_out_of_it(string name)
    {
        MethodModel model = ModelOf(typeof(UnknownInsideSamples).GetMethod(name)!);
        Assert.Contains("overlaid", string.Concat(ModelWriter.Write(model).Select(static d => d.Write())), StringComparison.Ordinal);
        Assert.Null(Assert.Single(Assert.Single(UnknownIn(model)).Untouched).Count);
    }

    /// <summary>.NET copies a struct in pieces from where it was read, and that can lie partly over the place where it is written.</summary>
    [Theory]
    [InlineData(nameof(UnknownInsideSamples.PutsWhatItGets), true)]
    [InlineData(nameof(UnknownInsideSamples.PutsWhatItMakes), false)]
    public void A_struct_from_code_that_nobody_knows_is_whole_only_by_a_condition(string name, bool isAsked)
        => Assert.Equal(isAsked, ModelOf(typeof(UnknownInsideSamples).GetMethod(name)!).PassesStructs);

    [Fact]
    public void A_call_that_makes_a_text_of_a_number_does_more_than_calculate()
    {
        MemoryCallStep[] calls = UnknownIn(ModelOf(typeof(UnknownInsideSamples).GetMethod(nameof(UnknownInsideSamples.LengthAsText))!));
        Assert.NotEmpty(calls);
        Assert.All(calls, static c => Assert.False(c.KeepsAll));
    }

    [Theory]
    [InlineData(nameof(SystemSamples.KeepsAllBesideTheClock))]
    [InlineData(nameof(SystemSamples.KeepsAllBesideAStopwatch))]
    [InlineData(nameof(SystemSamples.IsOnOneThread))]
    [InlineData(nameof(SystemSamples.KeepsAllInALock))]
    public void The_clock_and_the_number_of_a_thread_are_asked_without_a_change(string name)
    {
        MethodInfo method = typeof(SystemSamples).GetMethod(name)!;
        MethodModel model = ModelOf(method);
        Assert.Empty(UnknownIn(model));
        (MemoryRunOutcome outcome, string about) = new MemoryRuns(_library, _loaded).Compare(model, new RealCall(method), [7]);
        Assert.True(outcome == MemoryRunOutcome.Same, $"{name}: {outcome}, {about}");
    }

    private static bool IsKnownHere(MethodInfo method) => method.GetCustomAttribute<NobodyKnowsAttribute>()!.From > Environment.Version.Major;

    private static MemoryCallStep[] UnknownIn(MethodModel model) => [.. MethodTranslator.EveryPlace(model.Root).Select(static p => p.Step).OfType<MemoryCallStep>().Where(static c => c.Unknown is not null).Distinct()];

    private MethodModel ModelOf(MethodInfo method)
    {
        CodeAssembly assembly = _library.Open(_loaded.Location);
        CilMethod compiled = CilMethod.OfType(assembly, MetadataTokens.TypeDefinitionHandle(method.DeclaringType!.MetadataToken)).Single(m => MetadataTokens.GetToken(m.Handle) == method.MetadataToken);
        CodeModels.InMemoryWithCallees(compiled);
        return CodeModels.InMemoryOf(CodeModels.Closest(compiled));
    }

    // ---- inputs ---------------------------------------------------------------------------

    private static void Reset() => (Kept.Array, Kept.One, Kept.Count) = ([5, 6], null, 0);

    /// <summary>All combinations of the values for the parameters.</summary>
    private static IEnumerable<Func<object?>[]> Inputs(Type[] parameters)
        => parameters.Select(ValuesOf).Aggregate((IEnumerable<Func<object?>[]>)[[]], static (all, values) => all.SelectMany(_ => values, static (before, one) => (Func<object?>[])[.. before, one]));

    private static Func<object?>[] ValuesOf(Type type)
    {
        if (type == typeof(int)) return [static () => 0, static () => 1, static () => 3, static () => 7];
        if (type == typeof(Half)) return [static () => Half.Zero, static () => Half.One, static () => (Half)(-1.5), static () => Half.NaN];
        if (type.IsAssignableTo(typeof(Delegate))) return [static () => null, .. OutsideFor(type)];
        if (type == typeof(IEnumerable<int>)) return [static () => null, static () => Array.Empty<int>(), static () => new List<int> { 1, 2, 3 }, static () => new HashSet<int> { 4, 5 }, static () => Enumerable.Range(1, 5).Select(static n => 12 / (4 - n))];
        if (type == typeof(IDictionary<int, int>)) return [static () => null, static () => new Dictionary<int, int> { [1] = 5 }, static () => new SortedList<int, int> { [7] = 8 }];
        if (type == typeof(IFormattable)) return [static () => null, static () => 255, static () => 1.5, static () => new DateTime(2)];
        if (type == typeof(object)) return [static () => null, static () => Kept.Array, static () => new int[3], static () => "text"];
        if (type == typeof(Holder)) return [static () => null, static () => new Holder(), static () => Kept.One = new Holder()];
        if (type == typeof(HasObjectLast)) return [static () => null, static () => new HasObjectLast { Before = 5, Last = { Number = 7, It = "text" } }];
        throw new NotSupportedException($"no inputs for {type}");
    }

    /// <summary>All methods outside that can be a delegate of a type. No code here makes one of them: a model follows those that the code of the assembly makes.</summary>
    private static Func<object?>[] OutsideFor(Type type)
    {
        Delegate[] all = [.. typeof(Outside).GetMethods(BindingFlags.Static | BindingFlags.Public | BindingFlags.DeclaredOnly).Select(m => Delegate.CreateDelegate(type, m, throwOnBindFailure: false)).OfType<Delegate>().Where(d => Fits(type, d.Method))];
        Assert.NotEmpty(all);
        return [.. all.Select(static d => (Func<object?>)(() => d))];
    }

    private static bool Fits(Type type, MethodInfo method)
    {
        MethodInfo wanted = type.GetMethod("Invoke")!;
        return wanted.ReturnType == method.ReturnType && wanted.GetParameters().Select(static p => p.ParameterType).SequenceEqual(method.GetParameters().Select(static p => p.ParameterType));
    }

    /// <summary>The code of which nobody knows what it does. It does what it can to all that it can reach.</summary>
    private static class Outside
    {
        public static void DoNothing()
        {
        }

        /// <summary>Writes to everything that it can find.</summary>
        public static void ChangeAll()
        {
            Kept.Count += 3;
            if (Kept.Array is { } all) Array.Fill(all, 77);
            switch (Kept.One)
            {
                case Holder holder:
                    holder.Value = 66;
                    if (holder.Array is { } inside) Array.Fill(inside, 55);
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

        public static Holder GiveWhatIsKept() => (Holder)(Kept.One = new Holder { Value = 7 });

        public static void TakeAway() => (Kept.Array, Kept.One, Kept.Count) = (null, null, -1);

        public static void ThrowOne() => throw new InvalidOperationException("one");

        public static void ThrowTwo() => throw new ArgumentOutOfRangeException("name", "two");

        public static void ChangeAndThrow()
        {
            ChangeAll();
            throw new Carrier([1, 2]);
        }

        public static int Next(int n) => n + 1;

        public static int Count(int n) => Kept.Count += n;

        public static int Refuse(int n) => n == 7 ? throw new TimeoutException() : 1;

        public static object? GiveNull() => null;

        public static object? GiveText() => Something(0);

        public static object? GiveNumber() => Something(1);

        public static object? GiveArray() => Something(2);

        public static object? GiveShortArray() => Something(3);

        public static object? GiveList() => Something(4);

        public static object? GiveNothing() => throw new Carrier([1]);

        private static object Something(int which) => which switch { 0 => "text", 1 => 12, 2 => new[] { 1, 2 }, 3 => new int[1], _ => new List<int>() };

        public static void Write(int[] all) => all[0] = 9;

        public static void Take(int[] all) => Kept.Array = all;

        public static void Leave(int[] all) => _ = all.Length;

        public static void Write(int[][] all) => all[0][0] = 9;

        public static void Replace(int[][] all) => all[0] = [8];

        public static void Write((int Number, int[] All) both) => both.All[0] = both.Number + 8;

        public static void Take((int Number, int[] All) both) => Kept.Array = both.All;

        public static void Run(Action act) => act();

        public static void Take(Action act) => Kept.One = act;

        public static void Write(Memory<int> all) => all.Span[0] = 9;

        public static void Take(Memory<int> all)
        {
            // It is one that can be written to.
            all.Span[..0].Clear();
            Kept.One = all;
        }

        public static void Add(ref int n) => n += 5;

        public static void WriteBoth(ref ObjectLast one) => (one.Number, one.It) = (one.Number + 9, one.It is null ? "other" : null);

        public static void WriteAndThrow(ref int n)
        {
            n += 4;
            if (n > 5) throw new InvalidOperationException();
        }

        public static void Fill(Span<char> to) => to.Fill('b');

        public static void Fill(Span<char> to, int n) => to.Fill((char)('a' + n));

        public static void FillOne(Span<char> to, int n) => to[n] = 'x';

        public static int Second(ReadOnlySpan<char> from) => from[1];

        public static int Length(ReadOnlySpan<char> from) => from.Length;
    }
}
