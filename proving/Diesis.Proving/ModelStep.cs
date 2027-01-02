// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Collections.Immutable;

namespace Diesis.Proving;

/// <summary>A place in a model where one step stands. The steps below it are in places of their own.</summary>
internal sealed class StepPlace(StepPlace? above)
{
    public StepPlace? Above { get; private set; } = above;

    /// <summary>For the first place of a round, the loop that it belongs to.</summary>
    public LoopStep? Loop { get; init; }

    /// <summary>The first place of the method, or of the round, that this place is in.</summary>
    public StepPlace Root
    {
        get
        {
            StepPlace place = this;
            while (place.Above is { } above) place = above;
            return place;
        }
    }

    public int Depth { get; private set; } = above is null ? 0 : above.Depth + 1;

    public ModelStep Step
    {
        get => field ?? throw new InvalidOperationException("A place in the model was left empty.");
        set
        {
            field = value;
            IsWritten = true;
        }
    }

    /// <summary>Whether the way that leads here has been followed to a step.</summary>
    public bool IsWritten { get; private set; }

    public StepPlace Below() => new(this);

    /// <summary>Puts this place under another one, with everything below it.</summary>
    public void MoveUnder(StepPlace above)
    {
        Above = above;
        var open = new Stack<StepPlace>([this]);
        while (open.TryPop(out StepPlace? place))
        {
            place.Depth = place.Above!.Depth + 1;
            foreach (StepPlace next in place.Step.Places) open.Push(next);
        }
    }

    /// <summary>The lowest place that has all of these below it, or is one of them.</summary>
    public static StepPlace Common(StepPlace a, StepPlace b)
    {
        while (a != b)
        {
            if (a.Depth >= b.Depth) a = a.Above ?? throw new InvalidOperationException("Two places of different models.");
            else b = b.Above!;
        }
        return a;
    }
}

/// <summary>What a method does next, once its values are known.</summary>
internal abstract class ModelStep
{
    /// <summary>The places of the steps that can follow.</summary>
    public virtual IEnumerable<StepPlace> Places => [];

    /// <summary>The values this step itself uses, in the order they are written.</summary>
    public virtual IEnumerable<ModelValue> Values => [];
}

/// <summary>The method ends with a result.</summary>
internal sealed class ReturnStep(ModelValue? result) : ModelStep
{
    /// <summary>What the method returns, and after it what it leaves in the places it was given. Null when there is nothing of either.</summary>
    public ModelValue? Result { get; } = result;

    /// <summary>What is in the places when the method ends. Once it is known which of them it writes, this is part of <see cref="Result"/>.</summary>
    public ModelValue?[]? Left { get; init; }

    public override IEnumerable<ModelValue> Values => Result is null ? [] : [Result];
}

/// <summary>The method ends with an exception.</summary>
internal sealed class ThrowStep(string exception, (CodeAssembly Assembly, System.Reflection.Metadata.TypeDefinitionHandle Type)? type = null) : ModelStep
{
    /// <summary>The full name of its type.</summary>
    public string Exception { get; } = exception;

    /// <summary>The defining assembly and type handle of the exception, when known.</summary>
    public (CodeAssembly Assembly, System.Reflection.Metadata.TypeDefinitionHandle Type)? Type { get; } = type;

    /// <summary>Whether every method that calls this one has asked before, so that no call ends here.</summary>
    public bool IsAskedBefore { get; init; }
}

/// <summary>Nothing comes after this: the program is ended here, or the thread waits for ever. So the method has no result and no exception.</summary>
internal sealed class StopStep : ModelStep;

internal sealed class ChoiceStep(ModelValue condition, StepPlace first, StepPlace second) : ModelStep
{
    public ModelValue Condition { get; } = condition;

    public StepPlace First { get; } = first;

    public StepPlace Second { get; } = second;

    public override IEnumerable<StepPlace> Places => [First, Second];

    public override IEnumerable<ModelValue> Values => [Condition];
}

/// <summary>Another method is called. If it throws, so does this one.</summary>
internal sealed class CallStep(CilMethod? method, ModelValue[] arguments, ModelValue result, StepPlace rest) : ModelStep
{
    /// <summary>Null when it is a calculation of <see cref="Function"/>.</summary>
    public CilMethod? Method { get; } = method;

    /// <summary>A calculation with <c>decimal</c>, which can throw as well.</summary>
    public RealFunction? Function { get; init; }

    public IReadOnlyList<ModelValue> Arguments { get; } = arguments;

    /// <summary>The variable that has the result in the steps that follow.</summary>
    public ModelValue Result { get; } = result;

    public StepPlace Rest { get; } = rest;

    public override IEnumerable<StepPlace> Places => [Rest];

    public override IEnumerable<ModelValue> Values => Arguments;
}

/// <summary>Another method is called, and works in the memory. How it goes on depends on how the call ends.</summary>
internal sealed class MemoryCallStep(CilMethod method, ModelValue[] arguments, ModelValue result, ModelValue memory, StepPlace next, ModelValue exception, ModelValue memoryOfFailed, StepPlace failed) : ModelStep
{
    public CilMethod Method { get; } = method;

    /// <summary>The names of the classes that stand for its type parameters, where it has a model for any class. Then the memory, and then the parameters.</summary>
    public IReadOnlyList<ModelValue> Arguments { get; } = arguments;

    /// <summary>The variable for what the call returns.</summary>
    public ModelValue Result { get; } = result;

    /// <summary>The variable for the memory after it has returned.</summary>
    public ModelValue Memory { get; } = memory;

    public StepPlace Next { get; } = next;

    /// <summary>Whether the method runs only for objects of one class. When it has no model, nobody knows what the call does for these.</summary>
    public bool IsForOneClass { get; init; }

    /// <summary>Where the call is in the code.</summary>
    public CodeOrigin Origin { get; init; }

    /// <summary>For a method with a model for any class, the types that stand for its type parameters, as the caller has them.</summary>
    public IReadOnlyList<CilType> Types { get; init; } = [];

    /// <summary>For a method that runs only for objects of one class, that class.</summary>
    public CilType? ForClass { get; init; }

    /// <summary>For a method that runs only when a delegate calls it, the method as the delegate has it.</summary>
    public CilMethod? ForCode { get; init; }

    /// <summary>For an unknown call of which the object decides what runs, what the code has asked for before. Null for any other call.</summary>
    public AskedFor? Asked { get; init; }

    /// <summary>
    /// For an unknown call of a method of .NET that only hands on to objects that it is given, which of <see cref="Arguments"/> these are, each with the type behind which it stands: they decide what it does, and not the method that it is named after. Null for any other call.
    /// </summary>
    public IReadOnlyList<(int Argument, CilType? Type)>? DecidedBy { get; init; }

    /// <summary>What the call is named in a model when nobody knows what it does. Null for one of a method that has a model.</summary>
    public string? Unknown { get; set; }

    /// <summary>For an unknown call, what it asks outside of all code that can be read, in a few words. Null when that is not known of it, or when its code could be read.</summary>
    public string? Asks { get; init; }

    /// <summary>For an unknown call, the objects to which it gets references with which one can write. Only of these a text can say something else after it. Null when nobody knows them.</summary>
    public IReadOnlyList<ModelValue>? Written { get; init; } = [];

    /// <summary>For an unknown call, whether it makes a new object and gives that.</summary>
    public bool IsNew { get; init; }

    /// <summary>For an unknown call, whether it is no call of the code but all that comes from there on. It is given all that the method has then.</summary>
    public bool IsRest { get; init; }

    /// <summary>For an unknown call, whether it runs code that is no method: the code at an address, or the condition of a <c>catch</c>. Then the step has the method with it, whose parameters are not those of the code.</summary>
    public bool IsOfNoMethod { get; init; }

    /// <summary>For an unknown call, whether it runs the code at an address. This is the last thing that it is given.</summary>
    public bool IsByAddress { get; init; }

    /// <summary>For an unknown call, whether it only calculates: nobody knows what comes out, but all objects stay as they are.</summary>
    public bool KeepsAll { get; init; }

    /// <summary>The types of what the call is given, when these are not the ones of the parameters of its method. A call for a type that is not known is given the place of its struct.</summary>
    public IReadOnlyList<CilType>? GivenTypes { get; init; }

    /// <summary>Whether it is only said of something that the call cannot have changed it because nobody kept its address, when another call was given a reference to it before.</summary>
    public bool EndsAddresses { get; set; }

    /// <summary>What the call cannot have changed, though nobody knows all that it does.</summary>
    public IReadOnlyList<UntouchedCells> Untouched { get; set; } = [];

    /// <summary>The variable for the number of the exception that it throws.</summary>
    public ModelValue Exception { get; } = exception;

    /// <summary>The variable for the memory after it has thrown.</summary>
    public ModelValue MemoryOfFailed { get; } = memoryOfFailed;

    public StepPlace Failed { get; } = failed;

    /// <summary>Whether nothing is done with the exception but to leave it to the caller.</summary>
    public bool LeavesException => Failed.Step is ReturnStep { Result: { Operation: ModelOperation.EndThrows } end } && end.Arguments[0] == Exception && end.Arguments[1] == MemoryOfFailed;

    public override IEnumerable<StepPlace> Places => [Next, Failed];

    public override IEnumerable<ModelValue> Values => [.. Arguments, .. Written ?? [], .. Untouched.SelectMany(u => new[] { Arguments[0], u.Object })];
}

/// <summary>Several ways lead to the same steps, with different values.</summary>
internal sealed class JoinStep(StepPlace joined, StepPlace rest) : ModelStep
{
    /// <summary>The variables that differ from way to way.</summary>
    public List<ModelValue> Parameters { get; } = [];

    /// <summary>What all ways lead to.</summary>
    public StepPlace Joined { get; } = joined;

    /// <summary>Whether ways come out of rounds of loops below this step. The parameters are then all that <see cref="Joined"/> knows.</summary>
    public bool IsForRounds { get; init; }

    /// <summary>The ways. They end in a <see cref="GoStep"/> to this step.</summary>
    public StepPlace Rest { get; } = rest;

    public override IEnumerable<StepPlace> Places => [Joined, Rest];
}

/// <summary>Goes on at a <see cref="JoinStep"/>.</summary>
internal sealed class GoStep(JoinStep join, List<ModelValue> arguments) : ModelStep
{
    public JoinStep Join { get; } = join;

    public List<ModelValue> Arguments { get; } = arguments;

    public override IEnumerable<ModelValue> Values => Arguments;
}

/// <summary>Rounds that go on until one of them leaves. What comes after the loop is part of the round that leaves it, or stands in a <see cref="JoinStep"/> around the loop.</summary>
internal sealed class LoopStep : ModelStep
{
    public LoopStep(int first, StepPlace outside)
    {
        First = first;
        Outside = outside;
        Round = new StepPlace(null) { Loop = this };
    }

    /// <summary>The block of the code where each round begins.</summary>
    public int First { get; }

    /// <summary>The first place of the method, or of the round, that this loop is in.</summary>
    public StepPlace Outside { get; }

    /// <summary>What a round knows from outside, and which no round changes.</summary>
    public List<LoopVariable> Kept { get; } = [];

    /// <summary>What a round hands on to the next.</summary>
    public List<LoopVariable> State { get; } = [];

    /// <summary>The variables with a reference, which every round has to find as the first one did, and the place that each refers to. The path is empty but for the list of an enumerator.</summary>
    public List<(int Variable, ImmutableArray<int> Path, ModelValue Address)> References { get; } = [];

    /// <summary>For each variable in <see cref="Kept"/> that says which element of an array a reference is about, its value outside of the round.</summary>
    public Dictionary<ModelValue, ModelValue> Numbers { get; } = [];

    /// <summary>A round. It speaks only about its own variables, those of the two lists.</summary>
    public StepPlace Round { get; }

    public override IEnumerable<ModelValue> Values => [.. Kept.ConvertAll(static v => v.Value), .. State.ConvertAll(static v => v.Value)];
}

/// <param name="Variable">What stands for it in a round.</param>
/// <param name="Value">What it is before the first round, as the place of the loop has it.</param>
/// <param name="Number">Which variable of the code it is.</param>
/// <param name="Path">For a value with parts, which part.</param>
internal sealed record LoopVariable(ModelValue Variable, ModelValue Value, int Number, ImmutableArray<int> Path);

/// <summary>Begins the next round of a loop that this place is in.</summary>
internal sealed class NextStep(LoopStep loop, List<ModelValue> arguments) : ModelStep
{
    public LoopStep Loop { get; } = loop;

    /// <summary>The values of <see cref="LoopStep.State"/>.</summary>
    public List<ModelValue> Arguments { get; } = arguments;

    public override IEnumerable<ModelValue> Values => Arguments;
}

/// <summary>Goes on at a block of the code. No finished model has one.</summary>
internal sealed class JumpStep(int target, CodeState state) : ModelStep
{
    public int Target { get; } = target;

    public CodeState State { get; } = state;
}

/// <summary>What the variables and the evaluation stack hold at one point of the code.</summary>
internal sealed class CodeState(
    ModelValue?[] arguments, ModelValue?[] locals, ModelValue?[] places, List<ModelValue> stack,
    Dictionary<ModelValue, ModelValue?[]>? formatArrays = null, Dictionary<int, bool>? messageHandlers = null, bool[]? localHasEffect = null, bool[]? stackHasEffect = null)
{
    /// <summary>Null where a value is not used any more.</summary>
    public ModelValue?[] Arguments { get; } = arguments;

    public ModelValue?[] Locals { get; } = locals;

    /// <summary>For each argument that is a reference to a place, what is there.</summary>
    public ModelValue?[] Places { get; } = places;

    public List<ModelValue> Stack { get; } = stack;

    /// <summary>Non-escaping <c>object[]</c> arrays created on throw-only paths for <c>string.Format</c> or <c>FormattableString</c>.</summary>
    public Dictionary<ModelValue, ModelValue?[]>? FormatArrays { get; set; } = formatArrays;

    /// <summary>Live <c>DefaultInterpolatedStringHandler</c> locals on throw-only paths, mapped to whether the provider is <c>CultureInfo.InvariantCulture</c>.</summary>
    public Dictionary<int, bool>? MessageHandlers { get; set; } = messageHandlers;

    /// <summary>The local variables in which the constructor of an interpolated text has run on every way to here. With any other one nothing can be done.</summary>
    public ImmutableHashSet<int> BegunTexts { get; set; } = [];

    /// <summary>Whether the value in each local came from an effect since the last branch. The code of a value that is read from there counts as if it did the same.</summary>
    public bool[] LocalHasEffect { get; } = localHasEffect ?? new bool[locals.Length];

    /// <summary>How often an instruction on this way did more than to calculate: it wrote a step, or changed a variable that it does not name.</summary>
    public int Effects { get; set; }

    /// <summary>
    /// For each value on the stack, and for the next one, where on this way the code for it begins, and how many <see cref="Effects"/> there were before. So the difference of two of them is what the code between did,
    /// however it did that. An instruction begins the next value: whatever it takes off begins earlier.
    /// </summary>
    private readonly List<Beginning> _begins = [];

    /// <param name="Effects">The number at the last instruction that found so many values on the stack.</param>
    /// <param name="Place">Where the steps of that one are written.</param>
    /// <param name="First">The number when the value below was there for the first time. What was done since then belongs to the code of the next one, though the stack may have had no more values than that in between.</param>
    /// <param name="Below">That value.</param>
    private readonly record struct Beginning(int Effects, StepPlace? Place, int First, ModelValue? Below);

    /// <summary>
    /// For each value on the stack, whether something was done for it, at the end of a block and where ways have come together. What was done after it was there, before the next value was, counts for
    /// it and not for the next one, and what was done for a value that is gone by then does not count: with the end of a block, .NET has finished with all of them.
    /// </summary>
    public bool[] StackHasEffect => _begins.Count > Stack.Count ? [.. Enumerable.Range(1, Stack.Count).Reverse().Select(HasEffect)] : stackHasEffect ?? new bool[Stack.Count];

    /// <summary>How many values at the bottom of the stack are no operands. A copy of a <c>finally</c> block keeps the exception there that goes on behind it.</summary>
    public int KeptBelow { get; set; }

    /// <summary>The last place at which .NET had nothing left to do for a value on <see cref="Stack"/>. What is known only since then can come from one of these values. Null when it is not known.</summary>
    public StepPlace? BeforeOperands => _begins[KeptBelow].Place;

    /// <summary>Whether the code of a value on the stack did something, all but that of the operands of an instruction.</summary>
    /// <param name="operands">How many of these are still on the stack.</param>
    public bool HasEffectBelow(int operands = 0) => _begins[Stack.Count - operands].Effects != _begins[KeptBelow].Effects;

    /// <summary>Whether the code for a value on the stack did something. To be asked before the instruction takes any off.</summary>
    /// <param name="fromTop">Which one. The last is 1.</param>
    public bool HasEffect(int fromTop) => _begins[Stack.Count - fromTop + 1].Effects != _begins[Stack.Count - fromTop].Effects;

    /// <summary>Whether something was done since the value below the last one was there for the first time. To be asked for the two operands of an instruction, before it takes them off.</summary>
    /// <remarks>What is on the stack when a block begins counts as there from then on: .NET has finished with it.</remarks>
    public bool HasEffectSinceTheOneBelow => _begins[Stack.Count].Effects != _begins[Stack.Count - 1].First;

    /// <summary>Whether something was done for the value below the last one until it was there for the first time.</summary>
    public bool HasEffectOfTheOneBelow => _begins[Stack.Count - 1].First != _begins[Stack.Count - 2].Effects;

    /// <summary>How many values the last instruction left as they were.</summary>
    private int _untouched;

    /// <summary>An instruction begins.</summary>
    /// <param name="place">Where its steps are written.</param>
    /// <param name="takes">How many values it takes off the stack. It can put the same ones there again, and then they come from its code.</param>
    public void Begin(StepPlace? place, int takes = 0)
    {
        int first = Effects;
        if (_begins.Count > Stack.Count)
        {
            if (Stack.Count > 0 && Stack.Count <= _untouched && _begins[Stack.Count].Below == Stack[^1]) first = _begins[Stack.Count].First;
            _begins.RemoveRange(Stack.Count, _begins.Count - Stack.Count);
        }
        _untouched = Stack.Count - takes;
        while (_begins.Count <= Stack.Count) _begins.Add(new Beginning(Effects, place, _begins.Count == Stack.Count ? first : Effects, _begins.Count == 0 ? null : Stack[_begins.Count - 1]));
    }

    /// <summary>A block begins. .NET has finished with everything that is on the stack there, and a value still counts as one whose code did something.</summary>
    /// <param name="place">Where the steps of the block are written.</param>
    /// <param name="isSeen">False when .NET sees no beginning of a block there. Then nothing is known of the values on the stack.</param>
    public void BeginBlock(StepPlace? place, bool isSeen)
    {
        bool[] hasEffect = StackHasEffect;
        _begins.Clear();
        for (int i = 0; i < Stack.Count; i++)
        {
            _begins.Add(new Beginning(Effects, isSeen ? place : null, Effects, i == 0 ? null : Stack[i - 1]));
            if (hasEffect[i] || !isSeen) Effects++;
        }
        Begin(place);
    }

    public void ClearStack()
    {
        Stack.Clear();
        _begins.Clear();
        stackHasEffect = null;
        KeptBelow = 0;
    }

    public void ClearLocalEffects() => Array.Clear(LocalHasEffect);

    /// <summary>A variable by its number: the arguments first, then the locals, then the places.</summary>
    public ref ModelValue? Variable(int number)
    {
        if (number < Arguments.Length) return ref Arguments[number];
        number -= Arguments.Length;
        if (number < Locals.Length) return ref Locals[number];
        return ref Places[number - Locals.Length];
    }

    public int VariableCount => Arguments.Length + Locals.Length + Places.Length;

    /// <summary>
    /// Whether everything that is known in one state is known in the other, and nothing more, so that a way from here is a way from there. Only how many <see cref="Effects"/> there were, and where the code of each value
    /// begins, may be different: that is asked within one block, and at its end <see cref="StackHasEffect"/> is what is left of it.
    /// </summary>
    public bool IsSameAs(CodeState other)
        => Arguments.AsSpan().SequenceEqual(other.Arguments) && Locals.AsSpan().SequenceEqual(other.Locals) && Places.AsSpan().SequenceEqual(other.Places) && Stack.SequenceEqual(other.Stack)
            && KeptBelow == other.KeptBelow && LocalHasEffect.AsSpan().SequenceEqual(other.LocalHasEffect) && StackHasEffect.AsSpan().SequenceEqual(other.StackHasEffect)
            && BegunTexts.SetEquals(other.BegunTexts) && (MessageHandlers ?? []).Count == (other.MessageHandlers ?? []).Count && !(MessageHandlers ?? []).Except(other.MessageHandlers ?? []).Any()
            && (FormatArrays ?? []).Count == (other.FormatArrays ?? []).Count
            && (FormatArrays ?? []).All(a => other.FormatArrays!.TryGetValue(a.Key, out ModelValue?[]? items) && a.Value.AsSpan().SequenceEqual(items));

    /// <summary>The state where ways come together: what all of them know.</summary>
    /// <param name="states">The states at their ends, with as many values on the stack and as many of them <see cref="KeptBelow"/>.</param>
    /// <param name="arguments">What the variables and the stack hold then.</param>
    /// <param name="locals">The same for the local variables.</param>
    /// <param name="places">The same for the places.</param>
    /// <param name="stack">The same for the stack.</param>
    public static CodeState WhereTheyMeet(CodeState[] states, ModelValue?[] arguments, ModelValue?[] locals, ModelValue?[] places, List<ModelValue> stack)
        => new(arguments, locals, places, stack, MeetFormatArrays(states), MeetMessageHandlers(states),
            [.. Enumerable.Range(0, locals.Length).Select(i => states.Any(s => s.LocalHasEffect[i]))], [.. Enumerable.Range(0, stack.Count).Select(i => states.Any(s => s.StackHasEffect[i]))])
        {
            KeptBelow = states[0].KeptBelow,
            BegunTexts = states.Select(static s => s.BegunTexts).Aggregate(static (x, y) => x.Intersect(y)),
        };

    private static Dictionary<ModelValue, ModelValue?[]>? MeetFormatArrays(CodeState[] states)
    {
        if (states[0].FormatArrays is not { Count: > 0 } first) return null;
        Dictionary<ModelValue, ModelValue?[]>? joined = null;
        foreach ((ModelValue carrier, ModelValue?[] items) in first)
        {
            if (states.Skip(1).Any(s => s.FormatArrays is null || !s.FormatArrays.TryGetValue(carrier, out ModelValue?[]? other) || other.Length != items.Length))
                continue;
            var merged = new ModelValue?[items.Length];
            bool ok = true;
            for (int i = 0; i < items.Length; i++)
            {
                ModelValue? sample = items[i];
                if (states.Skip(1).All(s => s.FormatArrays![carrier][i] == sample)) merged[i] = sample;
                else { ok = false; break; }
            }
            if (ok) (joined ??= []).Add(carrier, merged);
        }
        return joined;
    }

    private static Dictionary<int, bool>? MeetMessageHandlers(CodeState[] states)
    {
        if (states[0].MessageHandlers is not { Count: > 0 } first) return null;
        Dictionary<int, bool>? joined = null;
        foreach ((int local, bool isInvariant) in first)
            if (states.Skip(1).All(s => s.MessageHandlers is not null && s.MessageHandlers.TryGetValue(local, out bool other) && other == isInvariant))
                (joined ??= []).Add(local, isInvariant);
        return joined;
    }

    public CodeState Copy()
    {
        var copy = new CodeState(
            [.. Arguments], [.. Locals], [.. Places], [.. Stack],
            FormatArrays is null ? null : FormatArrays.ToDictionary(static kv => kv.Key, static kv => (ModelValue?[])[.. kv.Value]),
            MessageHandlers is null ? null : new Dictionary<int, bool>(MessageHandlers), [.. LocalHasEffect], stackHasEffect) { Effects = Effects, KeptBelow = KeptBelow, _untouched = _untouched, BegunTexts = BegunTexts };
        copy._begins.AddRange(_begins);
        return copy;
    }
}
