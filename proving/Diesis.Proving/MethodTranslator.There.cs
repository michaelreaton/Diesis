// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Collections.Immutable;
using System.Linq;

namespace Diesis.Proving;

/// <summary>What has to be so for an object to be there: which parameters of the method are there, and whether each field that C# says is never null has something.</summary>
internal sealed class ThereWhen
{
    public SortedSet<int> Parameters { get; } = [];

    public bool Fields { get; set; }

    public bool IsAlways => Parameters.Count == 0 && !Fields;
}

/// <remarks>
/// C# does not always say whether an object may be missing: not in code without <c>#nullable</c>, not in a field of a type parameter, and not in an element of an array. The model of an object has no
/// null then, so a question whether it is there has an answer only when the value itself shows a reason: it was made here, it is a parameter, it is in a field that is never null of something whose
/// fields are known, a method that is called says so, or it is one of several values that all have such a reason. Whatever nobody has thought of is not known. So a new way for an object to get
/// somewhere can lose a model, but it cannot give a wrong one. For a parameter it is the caller who has to know.
/// </remarks>
internal sealed partial class MethodTranslator
{
    /// <summary>Why an object is there, or has something in each field that C# says is never null.</summary>
    /// <param name="There">These objects are there.</param>
    /// <param name="Whole">These values have something in each field that C# says is never null.</param>
    private sealed record Reason(ModelValue[] There, ModelValue[] Whole)
    {
        public static readonly Reason Always = new([], []);
    }

    /// <summary>A question that the model has answered with yes. At the end it is asked again, since a loop can have brought other values.</summary>
    private sealed record Answer(ModelValue[] There, ModelValue[] Whole, string Question, CilInstruction? Instruction);

    /// <summary>
    /// Why objects are there that do not show it themselves: new variables, and what was put together of its fields. All of the reasons have to hold, since the same value can come from two places. One that
    /// is null does not.
    /// </summary>
    private readonly Dictionary<ModelValue, List<Reason?>> _thereBecause = [];

    /// <summary>New variables, and parts of what a call gives, for which that says all. For anything else it is one more thing that has to hold.</summary>
    private readonly HashSet<ModelValue> _isExplained = [];

    /// <summary>The same for the fields of a new variable.</summary>
    private readonly Dictionary<ModelValue, List<Reason?>> _wholeBecause = [];

    /// <summary>The parameters, by their values.</summary>
    private readonly Dictionary<ModelValue, int> _parameterOf = [];

    /// <summary>What is put together of its fields in each round of a loop, and where it is. The next round has it from the one before.</summary>
    private readonly Dictionary<LoopStep, List<(int Number, ImmutableArray<int> Path, ModelValue Value)>> _wholesOfRounds = [];

    private readonly List<Answer> _answers = [];

    /// <summary>The objects that the method gives back.</summary>
    private readonly List<(ModelValue Value, CilInstruction Instruction)> _returned = [];

    /// <summary>What the method hands to itself: for each parameter the object, or null when it is there.</summary>
    private readonly List<(ModelValue?[] Given, ModelValue[] Contents)> _ownCalls = [];

    /// <summary>Whether values of a type have a field that C# says is never null somewhere in them.</summary>
    private readonly Dictionary<ModelType, bool> _hasPromise = [];

    private const string TestOfAnObject = "a test of an object", TestOfAField = "a test whether a field is null";

    // ---- questions ------------------------------------------------------------------------

    /// <summary>Whether a reference is to something. Where C# does not say so and nothing here shows it, there is no answer.</summary>
    private bool Exists(ModelValue value, CodeState state, CilInstruction instruction)
    {
        if (value == _null) return false;
        if (value.Place is { } place && IsOptionalAt(place, state)) throw Refuse(TestOfAnObject, instruction);
        Require(new Answer(ObjectsAt([value], state, instruction), [], value.Place is { Path.IsEmpty: false } ? TestOfAField : TestOfAnObject, instruction));
        return true;
    }

    /// <summary>What goes to a place where null has a case of its own counts as there from now on. So that has to be known.</summary>
    private void RequireThere(ModelValue value, CodeState? state, CilInstruction? instruction)
        => Require(new Answer(state is null ? [value] : ObjectsAt([value], state, instruction), [], "an object that may be missing where null has a case of its own", instruction));

    private void Require(Answer answer)
    {
        if (!Holds(answer.There, answer.Whole, new ThereWhen())) throw Refuse(answer.Question, answer.Instruction);
        _answers.Add(answer);
    }

    /// <summary>What the answers rest on, when every loop is known.</summary>
    private ThereWhen RequireAnswers()
    {
        var asked = new ThereWhen();
        // What a method asks, it asks again when it calls itself.
        for (int before = -1; before != asked.Parameters.Count + (asked.Fields ? 1 : 0);)
        {
            before = asked.Parameters.Count + (asked.Fields ? 1 : 0);
            foreach (Answer answer in _answers)
                if (!Holds(answer.There, answer.Whole, asked)) throw Refuse(answer.Question, answer.Instruction);
            foreach ((ModelValue?[] given, ModelValue[] contents) in _ownCalls)
                if (!Holds([.. asked.Parameters.Select(n => given[n]).OfType<ModelValue>()], asked.Fields ? contents : [], asked)) throw Refuse(asked.Fields ? TestOfAField : TestOfAnObject);
        }
        _followsFields |= asked.Fields;
        return asked;
    }

    /// <summary>Whether these objects are there, and those values have something in each field that C# says is never null.</summary>
    /// <param name="there">The objects.</param>
    /// <param name="whole">The values.</param>
    /// <param name="when">Gets what the answer rests on.</param>
    private bool Holds(IEnumerable<ModelValue> there, IEnumerable<ModelValue> whole, ThereWhen when)
    {
        var seen = new HashSet<(ModelValue, bool)>();
        var open = new Stack<(ModelValue Value, bool IsAboutFields)>();
        Open(there, false);
        Open(whole, true);
        while (open.TryPop(out (ModelValue Value, bool IsAboutFields) next))
        {
            // What a round has from the one before was there in that one, back to the first.
            if (!seen.Add(next)) continue;
            if (!(next.IsAboutFields ? HoldsForFields(next.Value) : HoldsFor(next.Value))) return false;
        }
        return true;

        bool HoldsFor(ModelValue value)
        {
            if (IsFunction(value) || IsKnownType(value) || value.Type.Kind == ModelTypeKind.Exception) return true;
            // A number or struct in a box, and an object that was found to be of another type.
            if ((_boxed.TryGetValue(value, out (ModelValue Value, KnownType Type) box) && !box.Type.IsNullable) || _ofOtherType.ContainsKey(value)) return true;
            // A net for code that is still to be written: today, whatever puts an object together says from what, or nobody asks about it. If something forgets that, this refuses it, also when the same fields are those of an object
            // that has a reason.
            if (!value.Type.CanBeNull || _values.OfUnknownOrigin.Contains(value)) return false;
            bool hasReason = _thereBecause.TryGetValue(value, out List<Reason?>? reasons);
            if (hasReason && !Follow(reasons!)) return false;
            switch (value.Operation)
            {
                case ModelOperation.Variable when _parameterOf.TryGetValue(value, out int number):
                    if (!_parameters[number].IsThis) when.Parameters.Add(number);
                    return true;
                case ModelOperation.Variable:
                    return _isExplained.Contains(value);
                case ModelOperation.Whole:
                    // The second net: whoever says that an object is explained, and gives no reason, has not explained it.
                    return hasReason;
                // What is in an Option is there. Whoever puts something into one has asked, and whoever takes it out as well.
                case ModelOperation.Content when value.Arguments[0].Operation != ModelOperation.None:
                // Arrays that a method of .NET calculates, or makes of a text.
                case ModelOperation.Calculate or ModelOperation.Units:
                // Arrays that an instruction makes, or that were used.
                case ModelOperation.NewArray or ModelOperation.EmptyArray or ModelOperation.Elements or ModelOperation.Constant or ModelOperation.SetElement or ModelOperation.Push or ModelOperation.Fill
                    or ModelOperation.Append or ModelOperation.Reverse or ModelOperation.Sort or ModelOperation.Copy:
                    return true;
                case ModelOperation.Select:
                    Open([value.Arguments[1], value.Arguments[2]], false);
                    return true;
                case ModelOperation.Part when value.Arguments[0].Type.Parts[(int)value.Literal].IsNeverNull:
                    Open([value.Arguments[0]], true);
                    return true;
                default:
                    return _isExplained.Contains(value);
            }
        }

        bool HoldsForFields(ModelValue value)
        {
            if (!HasPromise(value.Type)) return true;
            if (_wholeBecause.TryGetValue(value, out List<Reason?>? reasons)) return Follow(reasons);
            switch (value.Operation)
            {
                case ModelOperation.Variable:
                    // For what the method itself makes and gives to nobody, nobody can say it.
                    when.Fields |= _parameterOf.ContainsKey(value);
                    return _parameterOf.ContainsKey(value);
                case ModelOperation.EmptyArray or ModelOperation.None:
                    return true;
                case ModelOperation.Whole:
                    Open(value.Arguments, true);
                    Open(value.Arguments.Where((a, i) => value.Type.Parts[i].IsNeverNull && a.Type.CanBeNull), false);
                    return true;
                case ModelOperation.Part or ModelOperation.Element or ModelOperation.Content or ModelOperation.Some:
                    Open([value.Arguments[0]], true);
                    return true;
                case ModelOperation.Select:
                    Open([value.Arguments[1], value.Arguments[2]], true);
                    return true;
                // The other arguments are numbers.
                case ModelOperation.SetElement or ModelOperation.Push or ModelOperation.Append or ModelOperation.Reverse or ModelOperation.Sort or ModelOperation.Copy or ModelOperation.Fill or ModelOperation.Elements or ModelOperation.NewArray:
                    Open(value.Arguments, true);
                    return true;
                default:
                    return false;
            }
        }

        bool Follow(List<Reason?> reasons)
        {
            foreach (Reason? reason in reasons)
            {
                if (reason is null) return false;
                Open(reason.There, false);
                Open(reason.Whole, true);
            }
            return true;
        }

        void Open(IEnumerable<ModelValue> values, bool isAboutFields)
        {
            foreach (ModelValue value in values) open.Push((value, isAboutFields));
        }
    }

    private bool HasPromise(ModelType type)
    {
        if (_hasPromise.TryGetValue(type, out bool known)) return known;
        // For a type that has itself in it.
        _hasPromise[type] = true;
        return _hasPromise[type] = type.Parts.Any(p => (p.IsNeverNull && p.Type.CanBeNull) || HasPromise(p.Type)) || (type.Element is { } element && HasPromise(element));
    }

    private bool IsOptionalAt(ModelPlace place, CodeState state) => state.Variable(place.Variable) is { } whole && _values.At(whole, place.Path.AsSpan()).Type.IsOptional;

    /// <summary>The objects in some places.</summary>
    private ModelValue[] ObjectsAt(IEnumerable<ModelValue> values, CodeState state, CilInstruction? instruction) => [.. values.Select(v => ObjectAt(v, state, instruction)).OfType<ModelValue>()];

    /// <summary>
    /// The object that a value or a place has now, or null for a place that is no object. Only what is there says whether it is an object: the same place, and the same instruction, can have another one on another
    /// way.
    /// </summary>
    private ModelValue? ObjectAt(ModelValue value, CodeState state, CilInstruction? instruction)
    {
        if (value.Place is not { } place) return value;
        if (state.Variable(place.Variable) is not { } whole)
            // A constructor can write the first value of a struct there.
            return instruction is { } at && TypeOfValueAt(value, at) is { HasParts: true, CanBeNull: false } ? null : throw Refuse(Unwritten, instruction);
        ModelValue content = _values.At(whole, place.Path.AsSpan());
        // The place of a number or a struct is no object that could be missing.
        if (content.Type.IsBits || content.Type.Kind is ModelTypeKind.Bool or ModelTypeKind.Real || content.Type is { HasParts: true, CanBeNull: false }) return null;
        return content;
    }

    // ---- reasons --------------------------------------------------------------------------

    /// <summary>Another reason that has to hold for an object to be there. With null it is not known.</summary>
    private void ThereBecause(ModelValue value, Reason? reason) => Because(_thereBecause, value, reason);

    /// <summary>The same for each field of a value that C# says is never null.</summary>
    private void WholeBecause(ModelValue value, Reason? reason) => Because(_wholeBecause, value, reason);

    private static void Because(Dictionary<ModelValue, List<Reason?>> reasons, ModelValue value, Reason? reason)
    {
        // That says nothing.
        if (reason is { Whole: [], There.Length: > 0 } && reason.There.All(t => t == value)) return;
        if (!reasons.TryGetValue(value, out List<Reason?>? all)) reasons.Add(value, all = []);
        if (all.Count == 0 || all[^1] != reason) all.Add(reason);
    }

    /// <summary>A new variable that has one of these values. In the round of a loop it gets more of them later.</summary>
    private void StandsFor(ModelValue variable, params ReadOnlySpan<ModelValue> values)
    {
        ModelValue[] all = values.ToArray();
        _isExplained.Add(variable);
        if (variable.Type.CanBeNull) ThereBecause(variable, new Reason(all, []));
        if (HasPromise(variable.Type)) WholeBecause(variable, new Reason([], all));
    }

    /// <summary>A new variable that always has an object, if it has anything of the kind.</summary>
    private void HasObject(ModelValue variable)
    {
        _isExplained.Add(variable);
        if (variable.Type.CanBeNull) ThereBecause(variable, Reason.Always);
    }

    /// <summary>One of several objects, or the same one as another class sees it, put together of the fields: it is there when they all are.</summary>
    private ModelValue OneOf(ModelType type, ModelValue[] parts, params ReadOnlySpan<ModelValue> objects)
    {
        ModelValue made = _values.Explained(() => _values.Whole(type, parts));
        if (type.CanBeNull) ThereBecause(made, new Reason(objects.ToArray(), []));
        return made;
    }

    /// <summary>The same for a choice between two values, and for all that is in them.</summary>
    private void NoteChoice(ModelValue made, ModelValue a, ModelValue b)
    {
        if (made.Type.IsOptional)
        {
            if (made.Operation == ModelOperation.Some) NoteChoice(_values.Content(made), _values.Content(a), _values.Content(b));
            return;
        }
        // An array says itself what it was chosen from.
        if (!made.Type.HasParts) return;
        if (made.Type.CanBeNull) ThereBecause(made, new Reason([a, b], []));
        for (int i = 0; i < made.Type.Parts.Count; i++) NoteChoice(_values.Part(made, i), _values.Part(a, i), _values.Part(b, i));
    }

    /// <summary>After a write: an object on the way to the place has another field now, and is there when it was before.</summary>
    private void NoteWritten(ModelValue made, ModelValue before, ReadOnlySpan<PlaceStep> path)
    {
        for (int i = 0; i < path.Length; i++)
            if (_values.At(made, path[..i]) is { Type.CanBeNull: true } now) ThereBecause(now, new Reason([_values.At(before, path[..i])], []));
    }

    /// <summary>What another model has put together, made here again: why the object itself is there, and those in its fields that are never null. Of any other one in it nothing is known.</summary>
    /// <param name="made">What was made.</param>
    /// <param name="objects">The objects in it that were put together. The others are values of this model, and show themselves why they are there.</param>
    /// <param name="there">Why it is there, or null when that is not known.</param>
    /// <param name="whole">Why its fields have something, or null when that is not known.</param>
    private void NoteMadeAgain(ModelValue made, HashSet<ModelValue> objects, Reason? there, Reason? whole)
    {
        if (objects.Count == 0) return;
        var seen = new HashSet<(ModelValue, Reason?)>();
        ExplainIn(made, there);

        void ExplainIn(ModelValue value, Reason? why)
        {
            if (!seen.Add((value, why))) return;
            if (objects.Contains(value)) ThereBecause(value, why);
            // The last argument of these stands where nobody reads.
            int count = value.Operation is ModelOperation.Element or ModelOperation.Content ? value.Arguments.Count - 1 : value.Arguments.Count;
            for (int i = 0; i < count; i++) ExplainIn(value.Arguments[i], value.Operation == ModelOperation.Whole && value.Type.Parts[i].IsNeverNull ? whole : null);
        }
    }

    /// <summary>What the next round has where this one has put something together of the fields.</summary>
    private void NoteNextRound(LoopStep loop, CodeState state)
    {
        if (!_wholesOfRounds.TryGetValue(loop, out var wholes)) return;
        foreach ((int number, var path, ModelValue value) in wholes)
            ThereBecause(value, state.Variable(number) is { } now && _values.At(now, [.. path.Select(static p => new PlaceStep(p, null))]) is { } next && next.Type == value.Type ? new Reason([next], []) : null);
    }

    // ---- calls ----------------------------------------------------------------------------

    /// <summary>What a model rests on, said about what the method is given here. Null when it says nothing, or when null is given.</summary>
    private Reason? For(ThereWhen? callee, ModelValue?[] given, IEnumerable<ModelValue> arguments, CodeState state, CilInstruction instruction)
        => callee is null || callee.Parameters.Any(n => given[n] is null || given[n] == _null) ? null
            : new Reason(ObjectsAt(callee.Parameters.Select(n => given[n]!), state, instruction), callee.Fields ? [.. arguments.Where(a => a != _null)] : []);

    /// <summary>A method that is called has asked whether something is there. Its model has the answer that it is, so the caller has to know that.</summary>
    private void RequireAnswers(MethodModel model, ModelValue?[] given, ModelValue[] arguments, CodeState state, CilInstruction instruction)
    {
        if (model.Asked.Parameters.Any(n => given[n] == _null)) throw Refuse("an argument that is null", instruction);
        if (!model.Asked.IsAlways)
        {
            Reason? asked = For(model.Asked, given, arguments, state, instruction);
            string question = asked is not null && MissingIn(asked.Whole) is { } missing ? missing : "a call of a method that asks whether something is there";
            Require(asked is null ? throw Refuse(question, instruction) : new Answer(asked.There, asked.Whole, question, instruction));
        }
        for (int i = 0; i < given.Length; i++)
            if (model.Inputs[i] is { } input && given[i] is { Type.IsOptional: false } argument && !IsNoObjectOfType(argument) && (argument.Place is null ? input.Type.IsOptional : IsContentFor(input.Type, argument, state)))
                RequireThere(argument, state, instruction);
    }

    /// <summary>What an array or object in these values is called that is known to be missing, or null when there is none.</summary>
    private string? MissingIn(IEnumerable<ModelValue> values)
    {
        var seen = new HashSet<ModelValue>();
        var open = new Stack<ModelValue>(values);
        while (open.TryPop(out ModelValue? next))
        {
            if (!seen.Add(next)) continue;
            if (_nulls.ContainsKey(next) && _missing.TryGetValue(next, out string? construct)) return construct;
            foreach (ModelValue argument in next.Arguments) open.Push(argument);
        }
        return null;
    }

    private void NoteOwnCall(ModelValue?[] given, CodeState state, CilInstruction instruction)
        => _ownCalls.Add(([.. given.Select(g => g is null ? _null : ObjectAt(g, state, instruction))],
            [.. given.OfType<ModelValue>().Where(g => g != _null && !IsFunction(g)).Select(g => g.Place is null ? g : Read(state, g, instruction))]));

    // ---- results --------------------------------------------------------------------------

    private void NoteReturned(ModelValue result, CodeState state, CilInstruction instruction)
    {
        if (result.Place is null && !result.Type.CanBeNull) return;
        if (ObjectAt(result, state, instruction) is not { } value) return;
        _returned.Add((value, instruction));
        // Where null has a case of its own, the other ways count as there. Without this a static field would still be refused, since nothing can be calculated from an object that is missing, but not by this name.
        if (_method.Initializer is not null) Require(new Answer([value], [], "a static field for an object that may be missing", instruction));
    }

    /// <summary>When the object that the method gives back is there. Null when that is not known.</summary>
    private ThereWhen? ResultThere()
    {
        var when = new ThereWhen();
        bool isKnown = Holds(_returned.Select(static r => r.Value), [], when);
        if (_givesNull)
            foreach ((ModelValue value, CilInstruction instruction) in _returned) Require(new Answer([value], [], "a result that is null on one way and may be missing on another one", instruction));
        return isKnown ? when : null;
    }

    /// <summary>When each field that C# says is never null has something in it, in all that the method gives back and leaves.</summary>
    private ThereWhen? ResultWhole()
    {
        var when = new ThereWhen();
        return Holds([], Roots().SelectMany(PlacesUnder).Select(static p => p.Step).OfType<ReturnStep>().Select(static r => r.Result).OfType<ModelValue>(), when) ? when : null;
    }
}
