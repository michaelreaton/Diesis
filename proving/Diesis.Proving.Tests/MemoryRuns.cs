// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using System.Reflection.Emit;
using System.Reflection.Metadata.Ecma335;
using System.Runtime.CompilerServices;
using System.Runtime.InteropServices;
using System.Text.RegularExpressions;
using System.Threading;
using Microsoft.Win32.SafeHandles;

namespace Diesis.Proving.Tests;

/// <summary>What a method gets for a <c>ref</c>, and a method of a struct for <c>this</c>: an element of an array. For a pointer as well, and then the array stays where it is.</summary>
internal sealed record RealPlace(Array Array, int Index);

/// <summary>What a method gets for a span. Without an array it is the empty one.</summary>
internal sealed record RealSpan(Array? Array, int Start, int Length);

/// <summary>What a method gets for a <c>ref</c> or a span when it leads into an object that is there already.</summary>
/// <param name="Object">The object.</param>
/// <param name="Distance">So many bytes behind the beginning of the object.</param>
/// <param name="Length">How many elements a span has.</param>
internal sealed record RealSpot(object Object, nint Distance, int Length);

/// <summary>A place that a method returns, or the first one of a span: how far it is from the beginning of an object.</summary>
/// <param name="Distance">So many bytes. Null when no object was given, or when it is no place at all.</param>
/// <param name="Length">How many elements the span has, and 1 for a place.</param>
internal sealed record RealResult(nint? Distance, int Length);

/// <summary>Runs a method of .NET with objects, places and spans. Reflection itself has no way to give a method a span.</summary>
internal sealed class RealCall
{
    private readonly Func<object?[], object?, object?> _call;

    /// <summary>The types of what it is given, <c>this</c> first.</summary>
    public Type[] Given { get; }

    public Type Returns { get; }

    private static readonly Dictionary<string, MethodInfo> s_helpers = typeof(RealCall).GetMethods(BindingFlags.Static | BindingFlags.NonPublic).Where(static m => m.IsGenericMethodDefinition).ToDictionary(static m => m.Name);

    /// <param name="method">The method.</param>
    /// <param name="isNew">Whether it is a constructor that makes its object itself.</param>
    /// <param name="isOfAnyClass">Whether the class of the object decides which method runs.</param>
    /// <param name="on">The struct whose method runs, when the method is one of an interface or of <c>object</c>.</param>
    public RealCall(MethodBase method, bool isNew = false, bool isOfAnyClass = false, Type? on = null)
    {
        if (method.ContainsGenericParameters || method.DeclaringType!.ContainsGenericParameters) throw new NotSupportedException("a type parameter stands for no type");
        Returns = isNew ? method.DeclaringType! : method is MethodInfo { ReturnType: var returns } ? returns : typeof(void);
        Type[] parameters = [.. method.GetParameters().Select(static p => p.ParameterType)];
        Given = method.IsStatic || isNew ? parameters : [on is not null ? on.MakeByRefType() : method.DeclaringType.IsValueType ? method.DeclaringType.MakeByRefType() : method.DeclaringType, .. parameters];
        if (Given.Append(Returns).FirstOrDefault(static t => t.IsFunctionPointer || (t.HasElementType && t.GetElementType() is { } of && (of.IsByRefLike || of.IsPointer)) || (t.IsByRefLike && !IsSpan(t))) is { } without) throw new NotSupportedException($"a value of the type {without}");
        var made = new DynamicMethod("call", typeof(object), [typeof(object?[]), typeof(object)], typeof(RealCall).Module, skipVisibility: true);
        ILGenerator code = made.GetILGenerator();
        for (int i = 0; i < Given.Length; i++)
        {
            code.Emit(OpCodes.Ldarg_0);
            code.Emit(OpCodes.Ldc_I4, i);
            code.Emit(OpCodes.Ldelem_Ref);
            Type type = Given[i];
            if (type.IsByRef) code.Emit(OpCodes.Call, Helper(nameof(PlaceOf), type.GetElementType()!));
            else if (IsSpan(type)) code.Emit(OpCodes.Call, Helper(type.GetGenericTypeDefinition() == typeof(Span<>) ? nameof(SpanOf) : nameof(ReadOnlySpanOf), type.GetGenericArguments()[0]));
            else if (type.IsPointer) code.Emit(OpCodes.Call, Helper(nameof(AddressOf), BehindPointer(type)));
            else code.Emit(OpCodes.Unbox_Any, type);
        }
        // A place is measured at once, since the objects may move.
        if (method is ConstructorInfo constructor) code.Emit(isNew ? OpCodes.Newobj : OpCodes.Call, constructor);
        else if (on is not null)
        {
            code.Emit(OpCodes.Constrained, on);
            code.Emit(OpCodes.Callvirt, (MethodInfo)method);
        }
        else code.Emit(isOfAnyClass ? OpCodes.Callvirt : OpCodes.Call, (MethodInfo)method);
        if (Returns == typeof(void)) code.Emit(OpCodes.Ldnull);
        else if (Returns.IsByRef || IsSpan(Returns))
        {
            code.Emit(OpCodes.Ldarg_1);
            code.Emit(OpCodes.Call, Returns.IsByRef ? Helper(nameof(Measured), Returns.GetElementType()!) : Helper(Returns.GetGenericTypeDefinition() == typeof(Span<>) ? nameof(SpanMeasured) : nameof(ReadOnlySpanMeasured), Returns.GetGenericArguments()[0]));
        }
        else if (Returns.IsPointer)
        {
            code.Emit(OpCodes.Ldarg_1);
            code.Emit(OpCodes.Call, Helper(nameof(AddressMeasured), BehindPointer(Returns)));
        }
        else code.Emit(OpCodes.Box, Returns);
        code.Emit(OpCodes.Ret);
        _call = made.CreateDelegate<Func<object?[], object?, object?>>();
    }

    private static MethodInfo Helper(string name, Type type) => s_helpers[name].MakeGenericMethod(type);

    public static bool IsSpan(Type type) => type.IsGenericType && (type.GetGenericTypeDefinition() == typeof(Span<>) || type.GetGenericTypeDefinition() == typeof(ReadOnlySpan<>));

    /// <summary>The type of what a pointer leads to. Behind a <c>void*</c> there are bytes.</summary>
    public static Type BehindPointer(Type pointer) => pointer.GetElementType()! is var to && to == typeof(void) ? typeof(byte) : to;

    private static unsafe void* AddressOf<T>(object? place) => place is null ? null : Unsafe.AsPointer(ref PlaceOf<T>(place));

    private static unsafe RealResult AddressMeasured<T>(void* address, object? from) => Measured(ref Unsafe.AsRef<byte>(address), from);

    private static ref T PlaceOf<T>(object place)
    {
        if (place is RealSpot spot) return ref Unsafe.As<byte, T>(ref RealMemory.At(spot.Object, spot.Distance));
        if (place is RealSpan { Array: { } variables } there) return ref ((T[])variables)[there.Start];
        return ref ((T[])((RealPlace)place).Array)[((RealPlace)place).Index];
    }

    private static Span<T> SpanOf<T>(object span)
        => span is RealSpot spot ? MemoryMarshal.CreateSpan(ref PlaceOf<T>(spot), spot.Length) : span is RealSpan { Array: T[] array } of ? new Span<T>(array, of.Start, of.Length) : default;

    private static ReadOnlySpan<T> ReadOnlySpanOf<T>(object span)
        => span is RealSpot spot ? MemoryMarshal.CreateReadOnlySpan(ref PlaceOf<T>(spot), spot.Length) : span is RealSpan { Array: T[] array } of ? new ReadOnlySpan<T>(array, of.Start, of.Length) : default;

    private static RealResult Measured<T>(ref T place, object? from)
        => new RealResult(from is null || Unsafe.IsNullRef(ref place) ? null : RealMemory.DistanceTo(from, ref Unsafe.As<T, byte>(ref place)), 1);

    private static RealResult SpanMeasured<T>(Span<T> span, object? from) => Measured(ref MemoryMarshal.GetReference(span), from) with { Length = span.Length };

    private static RealResult ReadOnlySpanMeasured<T>(ReadOnlySpan<T> span, object? from) => Measured(ref MemoryMarshal.GetReference(span), from) with { Length = span.Length };

    /// <summary>What the method returns, and a <see cref="RealResult"/> for a place or a span. Or the exception that it throws.</summary>
    /// <param name="given">What it is given.</param>
    /// <param name="from">The object in which the place should be that it returns.</param>
    public (object? Result, Exception? Thrown) Run(object?[] given, object? from = null)
    {
        try
        {
            return (_call(given, from), null);
        }
        catch (Exception thrown)
        {
            return (null, thrown);
        }
    }
}

/// <summary>How a model and its method compare on one input.</summary>
internal enum MemoryRunOutcome
{
    Same,

    /// <summary>The model is lost, so it says nothing, and the method was not run.</summary>
    Lost,

    /// <summary>The model does not end within the steps, or asks for something that a run cannot know.</summary>
    NotRun,
    Different,
}

/// <summary>How a model and its method compare on all inputs that were tried.</summary>
/// <param name="Same">On how many both ended in one way and left the same behind.</param>
/// <param name="Throws">On how many of these with an exception.</param>
/// <param name="Lost">On how many the model says nothing.</param>
/// <param name="NotRun">On how many nothing could be compared.</param>
/// <param name="Difference">The first input on which they do not end in one way. Nothing was tried after that.</param>
/// <param name="Why">Why nothing could be compared, for the input that this happened with last.</param>
internal sealed record MemoryCheck(int Same, int Throws, int Lost, int NotRun, string? Difference, string? Why);

/// <summary>Runs a model with one memory, and then its method with the same objects, and compares all that both leave behind.</summary>
internal sealed class MemoryRuns(CodeLibrary library, Assembly loaded)
{
    /// <summary>A model that needs more steps than this has no end here, and the method does not run on that input: nothing is decided by the clock.</summary>
    public long MaxSteps { get; init; } = 200_000;

    /// <summary>How many objects are looked at before the call, so that a write to one of which the model knows nothing is seen.</summary>
    public int MostObjects { get; init; } = 2000;

    /// <summary>Is told what the model says before the method runs. That shows with what a method has ended the process.</summary>
    public Action<string>? Tells { get; init; }

    /// <summary>Which methods may run where the model says that nobody knows what they do.</summary>
    public Func<MethodBase, bool>? MayRun { get; init; }

    /// <summary>Whether the models ask the system itself, and not for any answer that it could give.</summary>
    public bool AsksSystem { get; init; }

    /// <summary>Whether each run also shows that it is right who decides an unknown call.</summary>
    public bool AsksWhoDecides { get; init; }

    private (MethodModel Model, IReadOnlyDictionary<MemoryCallStep, Decider> Deciders)? _deciders;

    private IReadOnlyDictionary<MemoryCallStep, Decider>? DecidersIn(MethodModel model)
    {
        if (!AsksWhoDecides) return null;
        if (_deciders is not { } known || known.Model != model) _deciders = known = (model, WhoDecides.Of(model.Method).ToDictionary(static c => c.Call, static c => c.Who));
        return known.Deciders;
    }

    /// <summary>Is told the names of the calls of which the model does not know what they do, after a run in which they ran.</summary>
    public Action<IReadOnlyList<string>>? Asked { get; init; }

    /// <summary>The places of the models that a run has come to which ended as the method did.</summary>
    public HashSet<StepPlace> Reached { get; } = [];

    /// <summary>The places at which a model said that it is lost.</summary>
    public HashSet<StepPlace> LostAt { get; } = [];

    /// <summary>Compares a method with its model on inputs that nobody chose.</summary>
    /// <param name="method">The method. It has a model, and so has all that it calls.</param>
    /// <param name="inputs">How many.</param>
    /// <param name="make">Makes them.</param>
    /// <exception cref="NotSupportedException">There is no input for the method, or no way to call it.</exception>
    public MemoryCheck Check(CilMethod method, int inputs, RealInputs make)
    {
        MethodBase compiled = CompiledOf(method);
        RealCall call = CallOf(compiled);
        MethodModel model = CodeModels.InMemoryOf(CodeModels.Closest(method));
        return Check(inputs, _ =>
        {
            object?[]? given = GivenBy(make, compiled, call);
            if (given is not null) Tells?.Invoke($"input: {string.Join(", ", given)}");
            return given is null ? null : Compare(model, call, given);
        });
    }

    /// <summary>The same for a method with calls of which nobody knows what they do. .NET runs these, and so each run has its own objects.</summary>
    /// <param name="method">The method. It has a model, and so has all that it calls.</param>
    /// <param name="inputs">How many.</param>
    /// <param name="make">Makes an input out of its number, and each time the same.</param>
    /// <exception cref="NotSupportedException">There is no input for the method, or no way to call it.</exception>
    public MemoryCheck CheckInPieces(CilMethod method, int inputs, Func<int, RealInputs> make)
    {
        MethodBase compiled = CompiledOf(method);
        RealCall call = CallOf(compiled);
        MethodModel model = CodeModels.InMemoryOf(CodeModels.Closest(method));
        return Check(inputs, i => GivenBy(make(i), compiled, call) is null ? null : CompareInPieces(model, call, () => GivenBy(make(i), compiled, call)!));
    }

    private static MemoryCheck Check(int inputs, Func<int, (MemoryRunOutcome, string)?> run)
    {
        int same = 0, throws = 0, lost = 0, notRun = 0;
        string? why = null;
        for (int i = 0; i < inputs; i++)
        {
            (MemoryRunOutcome outcome, string about) = run(i) ?? (MemoryRunOutcome.NotRun, "no object");
            switch (outcome)
            {
                case MemoryRunOutcome.Same:
                    same++;
                    if (about == "throws") throws++;
                    break;
                case MemoryRunOutcome.Lost:
                    lost++;
                    break;
                case MemoryRunOutcome.NotRun:
                    notRun++;
                    why = about;
                    break;
                default:
                    return new MemoryCheck(same, throws, lost, notRun, $"input {i}: {about}", why);
            }
        }
        return new MemoryCheck(same, throws, lost, notRun, null, why);
    }

    private static RealCall CallOf(MethodBase compiled) => IsNew(compiled) && compiled.DeclaringType!.IsAbstract ? throw new NotSupportedException("an abstract class") : new RealCall(compiled);

    private static bool IsNew(MethodBase compiled) => compiled is ConstructorInfo && !compiled.IsStatic && !compiled.DeclaringType!.IsValueType;

    /// <summary>What a method is given, or null when there is no object for it.</summary>
    private static object?[]? GivenBy(RealInputs make, MethodBase compiled, RealCall call)
    {
        make.Forget();
        bool isNew = IsNew(compiled);
        object?[] given = new object?[call.Given.Length];
        for (int p = 0; p < given.Length; p++)
        {
            given[p] = make.For(call.Given[p]);
            if (p == 0 && !compiled.IsStatic && !isNew) for (int t = 0; given[0] is null && t < 20; t++) given[0] = make.For(call.Given[0]);
        }
        if (isNew) given[0] = RealInputs.Unfinished(compiled.DeclaringType!);
        return compiled.IsStatic || given[0] is not null ? given : null;
    }

    /// <summary>The method that .NET has loaded, with the type arguments of the one in the file.</summary>
    private MethodBase CompiledOf(CilMethod method)
    {
        MethodBase compiled = loaded.ManifestModule.ResolveMethod(MetadataTokens.GetToken(method.Handle))!;
        if (method.Context.OfType.Count > 0) compiled = MethodBase.GetMethodFromHandle(compiled.MethodHandle, Named(MemoryCode.TypeOf(method)).TypeHandle)!;
        if (method.TypeArguments.Count == 0) return compiled;
        var open = (MethodInfo)compiled;
        return (open.IsGenericMethodDefinition ? open : open.GetGenericMethodDefinition()).MakeGenericMethod([.. method.TypeArguments.Select(Named)]);

        Type Named(CilType type) => RealMemory.TypeNamed(loaded, type.Text) ?? throw new NotSupportedException($"the type {type.Text}");
    }

    /// <param name="model">The model of the method.</param>
    /// <param name="call">The method.</param>
    /// <param name="given">What both are given: values, objects, <see cref="RealPlace"/> and <see cref="RealSpan"/>.</param>
    public (MemoryRunOutcome Outcome, string About) Compare(MethodModel model, RealCall call, object?[] given)
    {
        if (RunsOf(model, call, () => given, out int lost, out (MemoryRunOutcome, string) without) is not { } runs) return without;
        return CompareWith(runs, lost, null, call, given);
    }

    /// <summary>
    /// The same for a model with calls of which nobody knows what they do. In a run of the model .NET itself runs these, and so the run changes the objects that it is given: each one has its own, and the method too. All have to look the same.
    /// </summary>
    /// <param name="model">The model of the method.</param>
    /// <param name="call">The method.</param>
    /// <param name="make">Makes what both are given, and each time the same.</param>
    public (MemoryRunOutcome Outcome, string About) CompareInPieces(MethodModel model, RealCall call, Func<object?[]> make)
    {
        // No code runs before a model has said that it is not lost: with an impossible object the real method could write anywhere. What the first run puts into static fields is new to it, and the second one finds it there.
        (MemoryRunOutcome Outcome, string About) found = Once();
        if (found.Outcome == MemoryRunOutcome.Different) found = Once();
        if (found.Outcome != MemoryRunOutcome.Different) return found;
        // A method that itself does something else the next time says nothing about its model.
        var other = new RealMemory(library, loaded);
        object[] values = PartsOf(other, call, make());
        var memory = new RunMemory(other);
        LookAt(memory, values);
        RunEnd end = other.Do(call, memory, NumbersOf(other, values));
        (MemoryRunOutcome outcome, string changed) = CompareWithReal([new ModelRun(other, memory, end)], 0);
        return outcome == MemoryRunOutcome.Same ? found : (MemoryRunOutcome.NotRun, $"the method does not do the same each time: {changed}");

        (MemoryRunOutcome, string) Once()
        {
            if (RunsOf(model, call, make, out int lost, out (MemoryRunOutcome, string) without) is not { } runs) return without;
            (MemoryRunOutcome Outcome, string) one = CompareWithReal(runs, lost);
            return one.Outcome == MemoryRunOutcome.Different && runs.Any(static r => r.World.HasGivenUnknown) ? (MemoryRunOutcome.NotRun, "a call was given what the model does not know") : one;
        }

        (MemoryRunOutcome Outcome, string About) CompareWithReal(List<ModelRun> runs, int lost)
        {
            object?[] given = make();
            var world = new RealMemory(library, loaded);
            LookAt(new RunMemory(world), PartsOf(world, call, given));
            return CompareWith(runs, lost, world, call, given);
        }
    }

    private List<ModelRun>? RunsOf(MethodModel model, RealCall call, Func<object?[]> make, out int lost, out (MemoryRunOutcome Outcome, string About) without)
    {
        if (model.HasLongVectors && System.Numerics.Vector<byte>.Count != 32)
        {
            (lost, without) = (0, (MemoryRunOutcome.NotRun, "the model is about processors where a Vector<T> has 32 bytes"));
            return null;
        }
        // What the system says decides on the way, and .NET does not tell. So the model runs with each answer, and one of these runs has to be what .NET does.
        if (WhyNotStarted(model.Method) is { } failed)
        {
            (lost, without) = (0, (MemoryRunOutcome.NotRun, failed));
            return null;
        }
        var runs = new List<ModelRun>();
        var open = new Queue<bool[]>([[]]);
        string why = "";
        lost = 0;
        while (runs.Count + lost < MostAnswers && open.TryDequeue(out bool[]? answers))
        {
            ModelRun? run;
            try
            {
                run = Follow(model, call, make(), answers, 0, out why);
            }
            catch (NotSupportedException problem)
            {
                without = (MemoryRunOutcome.NotRun, problem.Message);
                return null;
            }
            without = (MemoryRunOutcome.NotRun, why);
            if (run is null) return null;
            for (int i = answers.Length; i < run.World.Said.Count; i++) open.Enqueue([.. run.World.Said.Take(i), !run.World.Said[i]]);
            if (run.End.Memory is null)
            {
                lost++;
                LostAt.UnionWith(run.Reached.Where(static p => p.Step is ReturnStep { Result.Operation: ModelOperation.EndLost }));
                continue;
            }
            if (run.End.Memory.Asked > 0)
            {
                // What differs between runs with other bytes in unwritten memory, nobody can compare. In two runs one byte can be the same by chance.
                var others = new List<ModelRun>();
                for (int i = 1; i <= 3; i++)
                {
                    ModelRun? other = Follow(model, call, make(), answers, i, out _);
                    without = (MemoryRunOutcome.NotRun, "it depends on memory that nobody has written");
                    // A model is lost with what .NET never gives, such as a block of memory that does not begin where it was asked to. Without this run more is compared, and not less.
                    if (other is { End.Memory: null }) continue;
                    if (other is null || other.End.IsThrown != run.End.IsThrown) return null;
                    others.Add(other);
                }
                if (others.Count < 2) return null;
                run = run with { Others = [.. others] };
                if (run.World.HasGivenNumbers)
                {
                    ModelRun[] ended = [.. s_otherSeeds.Select(seed => Follow(model, call, make(), answers, seed, out _)).OfType<ModelRun>().Where(static r => r.End.Memory is not null)];
                    run = run with { WithOtherNumbers = ended, IsDecidedByNumbers = ended.Length < s_otherSeeds.Length || ended.Any(o => !o.Reached.SetEquals(run.Reached)) };
                    // A result can be the same for three numbers and another one for the next, as the least of two is.
                    run = run with { Others = [.. others, .. ended.Where(o => o.End.IsThrown == run.End.IsThrown && o.Reached.SetEquals(run.Reached))] };
                }
            }
            runs.Add(run);
        }
        without = (MemoryRunOutcome.Lost, "");
        return runs.Count == 0 ? null : runs;
    }

    /// <summary>Runs the method, and looks whether one of the runs of the model has done the same.</summary>
    /// <param name="runs">The runs.</param>
    /// <param name="lost">With how many other answers of the system the model says nothing.</param>
    /// <param name="own">The objects of the method, when it is not given the same ones as the model.</param>
    /// <param name="call">The method.</param>
    /// <param name="given">What it is given.</param>
    private (MemoryRunOutcome Outcome, string About) CompareWith(List<ModelRun> runs, int lost, RealMemory? own, RealCall call, object?[] given)
    {
        Tells?.Invoke(runs[0].End.IsThrown ? "throws" : "returns");
        if (runs[0].World.Ran.Count > 0) Asked?.Invoke(runs[0].World.Ran);
        bool isPlace = call.Returns.IsByRef || call.Returns.IsPointer || RealCall.IsSpan(call.Returns);
        object? within = null;
        if (isPlace)
        {
            object?[] places = [.. runs.Where(static r => !r.End.IsThrown).Select(r => (own ?? r.World).TryFind((ulong)(UInt128)((object[])r.End.Result!)[0], out object? one) ? one : null).Distinct(ReferenceEqualityComparer.Instance)];
            if (places.Length > 1) return (MemoryRunOutcome.NotRun, "it depends on what the system says in which object the place is");
            within = places.FirstOrDefault();
        }
        (object? result, Exception? thrown) = call.Run(given, within);
        if (thrown is OutOfMemoryException or InsufficientExecutionStackException) return (MemoryRunOutcome.NotRun, thrown.GetType().Name);
        string? first = null;
        foreach (ModelRun run in runs)
        {
            if (Different(run, own ?? run.World, call, result, thrown, within is not null, out bool isOpen) is { } different) first ??= different;
            else
            {
                if (isOpen) return (MemoryRunOutcome.NotRun, "where it writes depends on memory that nobody has written");
                Reached.UnionWith(run.Reached);
                return (MemoryRunOutcome.Same, run.End.IsThrown ? "throws" : "returns");
            }
        }
        // The system may have given the answer with which the model says nothing.
        if (lost > 0)
        {
            Tells?.Invoke($"lost, and otherwise {first}");
            return (MemoryRunOutcome.Lost, "");
        }
        // A number that only the system knows can decide on the way. .NET had one of its own, perhaps the time.
        if (runs.Exists(static r => r.IsDecidedByNumbers))
        {
            ModelRun[] others = [.. runs.SelectMany(static r => r.WithOtherNumbers.Append(r))];
            foreach (ModelRun run in others)
            {
                // What differs between two runs that go the same way hangs on the number.
                ModelRun[] alike = [.. others.Where(o => o != run && o.End.IsThrown == run.End.IsThrown && o.Reached.SetEquals(run.Reached))];
                if (alike.Length == 0 || Different(run with { Others = alike }, own ?? run.World, call, result, thrown, within is not null, out bool isOpen) is not null || isOpen) continue;
                Reached.UnionWith(run.Reached);
                return (MemoryRunOutcome.Same, run.End.IsThrown ? "throws" : "returns");
            }
            return (MemoryRunOutcome.NotRun, "a number that only the system knows decides on the way");
        }
        return (MemoryRunOutcome.Different, runs.Count == 1 ? first! : $"{first} (also with {runs.Count - 1} other answers of the system)");
    }

    /// <summary>For a model that is for any class, what the classes are called that it runs for.</summary>
    public IReadOnlyList<string> Types { get; init; } = [];

    /// <summary>Runs the static constructors of which the model says that they have to have ended.</summary>
    /// <returns>Which one does not. Then the model says nothing.</returns>
    private string? WhyNotStarted(CilMethod method)
    {
        if (_notStarted.TryGetValue(method, out string? known)) return known;
        var world = new RealMemory(library, loaded, 0);
        // .NET runs a static constructor before anybody else can call it.
        foreach (string type in StartedFor(method))
        {
            try
            {
                world.StaticsOf(type);
            }
            catch (NotSupportedException problem)
            {
                known = problem.Message;
                break;
            }
        }
        _notStarted.Add(method, known);
        return known;
    }

    /// <summary>The types whose static constructors have to have run, with the types of this run in the place of the type parameters. Those of a method that it calls can stand for something else, and they are left out.</summary>
    private IEnumerable<string> StartedFor(CilMethod method)
    {
        IEnumerable<string> all = CodeModels.StartedTypesOf(method);
        if (method.IsStaticConstructor) all = all.Append(AnyClass.ForAll(MemoryCode.TypeOf(method).Text));
        string[] names = [.. AnyClass.ParametersOf(method).Select(AnyClass.NameOf)];
        return all.Select(t => Regex.Replace(t, @"\bany (\w+)", m => Array.IndexOf(names, m.Groups[1].Value) is >= 0 and var i ? Types[i] : m.Value)).Where(static t => !t.Contains("any ", StringComparison.Ordinal));
    }

    private readonly Dictionary<CilMethod, string?> _notStarted = [];

    /// <summary>
    /// The types whose static fields a method or one that it calls reads, when one of them calls something that no model knows. A run looks at them before it begins. Who first looks behind such a call finds what it has left there, and not what the model asks for.
    /// </summary>
    private string[] StaticsIn(CilMethod method)
    {
        if (_statics.TryGetValue(method, out string[]? known)) return known;
        MethodModel[] all = [.. CodeModels.InMemoryWithCallees(method).SelectMany(static g => g).Select(CodeModels.InMemoryOf)];
        known = all.Any(static m => CodeModels.InMemoryCallsOf(m).Any(static c => c.Unknown is not null)) ? [.. all.SelectMany(static m => ClaimSearch.ValuesIn(m.Root)).Select(TypeOfStatics).OfType<string>().Distinct(StringComparer.Ordinal)] : [];
        _statics.Add(method, known);
        return known;
    }

    private static string? TypeOfStatics(ModelValue value)
        => value.Operation == ModelOperation.Calculate && RealFunction.All[(int)value.Literal].Name is "Dotnet.staticsOf" or "Dotnet.onceSet" && value.Arguments[0] is { Operation: ModelOperation.Text, Name: { } name } ? name : null;

    private readonly Dictionary<CilMethod, string[]> _statics = [];

    /// <summary>With how many answers of the system a model runs at most.</summary>
    private const int MostAnswers = 12;

    /// <summary>With which other numbers of the system a model runs: those at the limits, the time that it is, and some more.</summary>
    private static readonly int[] s_otherSeeds = [-1, -2, -3, -4, -5, -6, 4, 5, 6];

    /// <summary>One run of a model.</summary>
    /// <param name="World">What the run began with.</param>
    /// <param name="Before">The memory with which it began.</param>
    /// <param name="End">How it ended.</param>
    private sealed record ModelRun(RealMemory World, RunMemory Before, RunEnd End)
    {
        /// <summary>The places of the models that it came to.</summary>
        public HashSet<StepPlace> Reached { get; init; } = [];

        /// <summary>The same run with other bytes where nobody has written.</summary>
        public ModelRun[] Others { get; init; } = [];

        /// <summary>Runs with other numbers where the model has asked the system for one.</summary>
        public ModelRun[] WithOtherNumbers { get; init; } = [];

        /// <summary>Whether the model goes another way with some of them, or says nothing.</summary>
        public bool IsDecidedByNumbers { get; init; }
    }

    private ModelRun? Follow(MethodModel model, RealCall call, object?[] given, bool[] answers, int seed, out string why)
    {
        var world = new RealMemory(library, loaded, seed) { Answers = answers, MayRun = MayRun, AsksSystem = AsksSystem, Deciders = DecidersIn(model) };
        object[] values = PartsOf(world, call, given);
        var memory = new RunMemory(world);
        // First what the method is given: the same objects have the same numbers in each run then.
        LookAt(memory, values);
        // Without such a call only the method itself can change them, and .NET keeps there what it has made for the program of this run.
        if (MayRun is not null) LookAt(memory, [.. StaticsIn(model.Method).Select(world.NumberOfStatics).OfType<ulong>().Select(static n => (object)(UInt128)n)]);
        object[] all = [memory, .. Types, .. NumbersOf(world, values)];
        // For a model for any class, whoever calls the method chooses the class.
        for (int i = 0; Types.Count == 0 && i < given.Length; i++) if (given[i] is { } one && call.Given[i] is { IsValueType: false, IsSealed: true, IsArray: false } type && !type.IsAssignableTo(typeof(Delegate))) world.GivenAsSealed.Add(world.NumberOf(one));
        var reached = new HashSet<StepPlace>();
        ModelEnd ended = new ModelRunner(new CodeModels()) { World = world, Reached = reached }.Follow(model, all, MaxSteps);
        why = ended.Ended ? "" : ended.Why ?? "the model does not end within the steps";
        return ended.Ended ? new ModelRun(world, memory, (RunEnd)ended.Result!) { Reached = reached } : null;
    }

    private static object[] PartsOf(RealMemory world, RealCall call, object?[] given) => [.. given.SelectMany((g, i) => ValuesOf(world, g, call.Given[i]))];

    private static object[] NumbersOf(RealMemory world, object[] values) => [.. values.Select(v => v is RealReference to ? (UInt128)world.NumberOf(to.Object) : v)];

    private void LookAt(RunMemory memory, object[] roots)
    {
        var of = (RealMemory)memory.World;
        // The number of an object, or that of the object in which a place is.
        IEnumerable<ulong> seen = RealMemory.LookAt(memory, roots.Select(r => r is RealReference to ? of.NumberOf(to.Object) : r is UInt128 number && of.TryFind((ulong)number, out _) ? (ulong)number : 0), MostObjects);
        // A method that ran before may have taken a lock and kept it. In the memory of the model this thread has none.
        foreach (ulong number in seen)
            if (of.TryFind(number, out object? one)) while (Monitor.IsEntered(one!)) Monitor.Exit(one!);
    }

    /// <summary>What a run of the model leaves behind that the method does not, or null.</summary>
    private static string? Different(ModelRun run, RealMemory world, RealCall call, object? result, Exception? thrown, bool isKnown, out bool isOpen)
    {
        isOpen = false;
        (RunEnd end, RunMemory after) = (run.End, run.End.Memory!);
        var comparison = new Comparison(run.World, world, run.Before, after, [.. run.Others.Select(static o => o.End.Memory!)]);
        if (thrown is not null != end.IsThrown)
            return $"the model {(end.IsThrown ? "throws " + after.Find((ulong)(UInt128)end.Result!)?.Type : "returns")}, the method {(thrown is null ? "returns" : "throws " + thrown.GetType() + ": " + thrown.Message + " " + thrown.StackTrace?.Split('\n').FirstOrDefault()?.Trim())}";
        if (after.Known.Any(n => after.Find(n)!.Type == "variables")) return "the model leaves variables of a method behind";
        string? different = thrown is not null ? comparison.Find([end.Result!], [new RealReference(thrown)], [], "the exception")
            : call.Returns.IsByRef || call.Returns.IsPointer || RealCall.IsSpan(call.Returns) ? PlaceOf(world, (object[])end.Result!, (RealResult)result!, call.Returns.GetElementType() ?? call.Returns.GetGenericArguments()[0], isKnown)
            : call.Returns == typeof(void) ? null
            : comparison.Find(PartsOf(end.Result), world.PartsOf(result, call.Returns), [.. run.Others.Select(static o => PartsOf(o.End.Result))], "the result");
        different ??= comparison.FindInOld();
        isOpen = comparison.IsOpen;
        return different;
    }

    private static object[] ValuesOf(RealMemory world, object? given, Type type)
    {
        switch (given)
        {
            case RealPlace place: return PlaceIn(world, place.Array, place.Index);
            case RealSpan { Array: { } array } span: return [.. PlaceIn(world, array, span.Start), (UInt128)(uint)span.Length];
            case RealSpan: return [(UInt128)0, (UInt128)0, (UInt128)0, (UInt128)0];
            case null when type.IsPointer: return [(UInt128)0, (UInt128)0, (UInt128)0];
            default: return world.PartsOf(given, type);
        }
    }

    private static object[] PlaceIn(RealMemory world, Array array, int index)
    {
        MemoryLayout element = world.LayoutOf(array.GetType().GetElementType()!);
        UInt128 number = world.NumberOf(array);
        return element.IsBytes ? [number, (UInt128)0, (UInt128)(uint)(index * element.Size)] : [number, (UInt128)(uint)(index * element.Cells.Length), (UInt128)0];
    }

    private static object[] PartsOf(object? result) => result as object[] ?? [result!];

    /// <summary>What is wrong with a place or a span that the method returns. What stands there is compared with the object.</summary>
    private static string? PlaceOf(RealMemory world, object[] model, RealResult real, Type to, bool isKnown)
    {
        (ulong number, ulong cell, ulong offset) = ((ulong)(UInt128)model[0], (ulong)(UInt128)model[1], (ulong)(UInt128)model[2]);
        int length = model.Length == 3 ? 1 : (int)(uint)(UInt128)model[3];
        if (length != real.Length) return $"the span of the model has {length} elements, that of the method {real.Length}";
        // Of a new object nobody knows yet which one it is.
        if (!isKnown) return null;
        nint? there = world.DistanceOf(number, cell, offset, to);
        return there is null || there == real.Distance ? null : $"the place of the model is {there} bytes behind the beginning of its object, that of the method {real.Distance}";
    }

    /// <summary>Goes through the objects of the model and of .NET together. Two that belong together stay so.</summary>
    /// <param name="ran">The objects that the run of the model began with, or that a call has left behind in it.</param>
    /// <param name="world">Those that the method was given. Often they are the same.</param>
    /// <param name="before">The memory with which the model began.</param>
    /// <param name="after">The one with which it ended.</param>
    /// <param name="others">That of the runs with other bytes where nobody has written.</param>
    private sealed class Comparison(RealMemory ran, RealMemory world, RunMemory before, RunMemory after, RunMemory[] others)
    {
        /// <summary>Whether the model writes to other places when other bytes stand where nobody has written. Then .NET can have written to one that no run has found.</summary>
        public bool IsOpen { get; private set; }

        private readonly Dictionary<ulong, object> _real = [];
        private readonly Dictionary<object, ulong> _numbers = new(ReferenceEqualityComparer.Instance);
        private readonly Queue<(ulong Number, object Real, string Path)> _open = [];

        public string? Find(object[] model, object[] real, object[][] second, string path)
        {
            for (int i = 0; i < real.Length; i++)
            {
                if (second.Any(s => !s[i].Equals(model[i]))) continue;
                if (real[i] is RealReference to)
                {
                    if (Match((ulong)(UInt128)model[i], to.Object, path) is { } wrong) return wrong;
                }
                else if (!real[i].Equals(model[i])) return $"{path}: the model gives {Shown(model[i])}, the method {Shown(real[i])} (part {i})";
            }
            return Rest();
        }

        /// <summary>A real number with its bits. Before .NET 11 none of them has the format <c>x</c>.</summary>
        private static string Shown(object part) => part switch
        {
            double number => $"{number:R} ({BitConverter.DoubleToUInt64Bits(number):x})",
            float number => $"{number:R} ({BitConverter.SingleToUInt32Bits(number):x})",
            _ => $"{part:x}",
        };

        /// <summary>The objects that were there before, and the static fields.</summary>
        public string? FindInOld()
        {
            foreach (ulong number in after.Known.Where(static n => n < RunMemory.FirstNew))
                // Who waits for something counts in its handle, and that is another thread.
                if (world.TryFind(number, out object? one) && one is not SafeWaitHandle && Contents(number, one!, RealMemory.NameOf(number, one!)) is { } wrong) return wrong;
            return Rest();
        }

        private string? Rest()
        {
            while (_open.TryDequeue(out (ulong Number, object Real, string Path) next))
                if (Contents(next.Number, next.Real, next.Path) is { } wrong) return wrong;
            return null;
        }

        private string? Match(ulong number, object? real, string path)
        {
            if (number == 0 || real is null) return number == 0 && real is null ? null : $"{path}: the model has {(number == 0 ? "null" : "an object")}, the method {(real is null ? "null" : "an object")}";
            if (after.Find(number) is not { } found) return $"{path}: the model has an object that is not there";
            // What hangs on a static field is one object for all runs.
            if (ran != world && ran.TryFind(number, out object? shared) && ReferenceEquals(shared, real)) return null;
            // Of a text that .NET makes nobody knows what it says, nor whether it is a new one.
            if (found.Type == RunMemory.UnknownText) return real is string ? null : $"{path}: the model has a text, the method {real.GetType()}";
            if (world.TryFind(number, out object? old)) return ReferenceEquals(old, real) ? null : $"{path}: the model has the object {number} that was there before, the method another one";
            if (world.TryFind(real, out ulong was)) return $"{path}: the model has a new object, the method the object {was} that was there before";
            if (_real.TryGetValue(number, out object? known)) return ReferenceEquals(known, real) ? null : $"{path}: one object in the model, two in the method";
            if (!_numbers.TryAdd(real, number)) return $"{path}: two objects in the model, one in the method";
            _real.Add(number, real);
            _open.Enqueue((number, real, path));
            return null;
        }

        private string? Contents(ulong number, object real, string path)
        {
            RunObject model = after.Find(number)!;
            (string type, uint length, object?[] cells) = world.Read(real);
            RunObject?[] second = [.. others.Select(o => o.Find(number))];
            // How long it is can hang on what nobody knows. Then the runs agree on how a text begins and ends, and on nothing of an array.
            if (model.Type == type && second.Any(s => s is not null && s.Length != model.Length)) return real is string text ? Ends([.. second.OfType<RunObject>().Append(model).Select(LettersOf)], text, path) : null;
            if (model.Type != type || model.Length != length) return $"{path}: the model has {model.Type} with {model.Length} elements, the method {type} with {length}";
            if (!model.Dimensions.AsSpan().SequenceEqual(RealMemory.DimensionsOf(real))) return $"{path}: the model has an array of {string.Join(", ", model.Dimensions)}, the method one of {string.Join(", ", RealMemory.DimensionsOf(real))}";
            if (model.Cells.Length < cells.Length) return $"{path}: the model has {model.Cells.Length} cells for a {type}, the method {cells.Length}";
            for (int i = 0; i < cells.Length; i++)
                if (!world.IsWrittenByRuntime(real, i) && Cell(model.Cells[i], cells[i], [.. second.Select(s => s is not null && i < s.Cells.Length ? s.Cells[i] : null)], $"{path}, cell {i} of a {type}") is { } wrong && !WritesElsewhere(number, i, model.Cells[i], second)) return wrong;
            return null;
        }

        private static string LettersOf(RunObject text) => new(MemoryMarshal.Cast<byte, char>((byte[])text.Cells[0]!)[..(int)text.Length]);

        /// <summary>Compares a text with what some others have in common at the beginning and at the end.</summary>
        private static string? Ends(string[] all, string real, string path)
        {
            int least = all.Min(static t => t.Length), begin = 0, end = 0;
            while (begin < least && all.All(t => t[begin] == all[0][begin])) begin++;
            while (end < least - begin && all.All(t => t[^(end + 1)] == all[0][^(end + 1)])) end++;
            (string first, string last) = (all[0][..begin], all[0][^end..]);
            return real.Length >= begin + end && real.StartsWith(first, StringComparison.Ordinal) && real.EndsWith(last, StringComparison.Ordinal) ? null
                : $"{path}: the model has a text that begins with '{first}' and ends with '{last}', the method '{real}'";
        }

        /// <summary>Whether one run has left bytes of an old cell as they were, to which another one has written.</summary>
        private bool WritesElsewhere(ulong number, int cell, object? model, RunObject?[] second)
        {
            if (number >= RunMemory.FirstNew || model is not byte[] bytes || others.Length == 0 || before.Find(number)?.Cells[cell] is not byte[] old) return false;
            byte[] was = [.. old];
            // The objects belong to the newest memory again.
            after.Find(number);
            byte[][] all = [bytes, .. second.Select(s => s!.Cells[cell]).OfType<byte[]>()];
            bool differs = Enumerable.Range(0, was.Length).Any(i => all.Any(a => a[i] == was[i]) && all.Any(a => a[i] != was[i]));
            IsOpen |= differs;
            return differs;
        }

        public string? Cell(object? model, object? real, object?[] second, string path)
        {
            switch (model)
            {
                case null: return null;
                // Where the runtime has something that only it can read, the model has another number each time, and no object has it.
                case ulong number when real is RealReference && number != 0 && after.Find(number) is null && second.Any(s => s is ulong other && other != number): return null;
                case ulong number when real is RealReference to: return Match(number, to.Object, path);
                case RunPlace { Object: 0 } when real is RunPlace { Object: 0 }: return null;
                case RunCode code when real is RunCode there: return code == there ? null : $"{path}: the model calls {code.Method}, the method {there.Method}";
                case byte[] bytes when real is byte[] there && bytes.Length == there.Length:
                    for (int i = 0; i < bytes.Length; i++)
                        if (bytes[i] != there[i] && second.All(s => s is not byte[] other || other[i] == bytes[i])) return $"{path}, byte {i}: the model has {bytes[i]:x2}, the method {there[i]:x2}";
                    return null;
                default: return $"{path}: the model has {model}, the method {real}";
            }
        }
    }
}
