// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Collections.Immutable;
using System.Linq;

namespace Diesis.Proving;

/// <remarks>
/// A model can be right for different places only, and then whoever calls the method has to see that they are different. Here is the one place that decides what becomes of such a condition in the caller. There are three answers: it is
/// shown to hold, and <see cref="WhyApart"/> has the reason; the callers of this method have to see to it; or this method has no model. Nobody lets a condition go without one of these reasons: when nothing is known about a place, that is no
/// reason. What counts is where an array or object comes from. One that was made here is a reason for the object itself, and not for what is in its fields: they can have what the method was given.
/// </remarks>
internal sealed partial class MethodTranslator
{
    /// <summary>Why two places that a called method needs to be different are different.</summary>
    private enum WhyApart
    {
        /// <summary>One of the two is null, an object of another type than the method asks for, or a value that is only being made. None of these is a place that the method writes to or reads.</summary>
        NoPlace,

        /// <summary>They are parts of one array, and the one ends before the other begins.</summary>
        PartsOfOneArray,

        /// <summary>They are numbers, or structs without references, in two fields of one object or struct.</summary>
        TwoFields,

        /// <summary>None of the two objects can be of the type of the other one.</summary>
        OtherTypes,

        /// <summary>One of them is the number or struct in an <c>object</c>, and the other one is in an array or in an object of a class. These are two objects, whoever has them.</summary>
        TwoObjects,

        /// <summary>One of them is a variable of this method, and the other one is somewhere else.</summary>
        OwnVariable,

        /// <summary>One of them is an object that was made here, or is in one, and the other one is another object.</summary>
        MadeHere,

        /// <summary>One of them came out of a list, an array or a dictionary, and the other one was made here and never went into any.</summary>
        NeverInAContainer,

        /// <summary>One of them came out of a container that was made here, and everything in that was made here as well.</summary>
        OnlyNewOnesInTheContainer,

        /// <summary>One of them is a number or struct that was put into an <c>object</c> here. No reference leads there.</summary>
        NewBox,

        /// <summary>One of them is where nobody writes: in a static field, of which <see cref="StaticFields"/> has seen all that is done with it, in a text, in the bytes of the file, or in an object that does not change.</summary>
        NeverWritten,
    }

    /// <summary>What becomes of a condition of a called method. With neither of the two, the method has no model.</summary>
    /// <param name="Shown">Why it holds.</param>
    /// <param name="HandedOn">What the callers of this method have to see to.</param>
    private readonly record struct Settled(WhyApart? Shown, PlacesApart? HandedOn)
    {
        public static Settled NoModel => default;

        public static implicit operator Settled(WhyApart shown) => new(shown, null);
    }

    /// <summary>Where the array or object comes from that is at a place, or around it.</summary>
    private enum Source
    {
        /// <summary>Nobody has said it. So it can be everything.</summary>
        Unknown,

        /// <summary>The method was given it: it is what a parameter leads to, or in a field of that.</summary>
        Caller,

        /// <summary>The number or struct in an <c>object</c> that the method was given.</summary>
        BoxOfCaller,

        /// <summary>It was made here.</summary>
        Here,

        /// <summary>A number or struct was put into an <c>object</c> here.</summary>
        BoxMadeHere,

        /// <summary>There is none: the place is a variable of this method, or in a struct in one.</summary>
        Variable,

        /// <summary>A field had it before the field was given another one. Who else has it, nobody has asked.</summary>
        Replaced,

        /// <summary>It came out of a list, an array or a dictionary that is in a variable of this method or was made here.</summary>
        Container,

        /// <summary>It came out of one that the method was given.</summary>
        ContainerOfOthers,

        /// <summary>Nobody writes there.</summary>
        NeverWritten,
    }

    /// <summary>A place, and where that is from which it has what is there.</summary>
    /// <param name="Source">Where the array or object comes from.</param>
    /// <param name="Place">The place.</param>
    /// <param name="Object">How many steps lead to the last array or object on the way to the place. Below zero when there is none.</param>
    /// <param name="Content">What the variable of the place had at the call.</param>
    /// <param name="IsInItself">Whether this last one is an array or an object, with nothing around it, and no span or memory that shows something else.</param>
    /// <param name="Parameter">The number of the parameter that has the box. It has no place in a model.</param>
    private readonly record struct Traced(Source Source, ModelPlace Place, int Object, ModelValue? Content, bool IsInItself = false, int Parameter = 0)
    {
        /// <summary>Whether an array or object is at the place, and not a number or a struct in one.</summary>
        public bool IsObject => Object == Place.Path.Length;
    }

    /// <summary>What called methods need to be different, with the call. It is asked again when all the code is read: a loop can give a field something else further down.</summary>
    private readonly List<(Traced First, Traced Second, CilInstruction Call)> _askedApart = [];

    /// <summary>What called methods have changed in something that is not behind a parameter.</summary>
    private readonly List<(Traced Place, CilInstruction Call)> _changedByCalls = [];

    /// <summary>The places that have a copy of a part of an array, and the array. Who changes the array changes the part as well, so whatever is asked about the copy is asked about the array.</summary>
    private readonly List<(ModelPlace Copy, Traced Array)> _copiesOfParts = [];

    /// <summary>Whether such a copy is in a field, a list or a dictionary now, or the array of one. Then nobody can tell which array it is a part of. In a model in which a part is a place it has its name there, or is refused.</summary>
    private bool _hasMovedAPart;

    /// <summary>The boxes that are known: the number of the parameter that has one, or null for one that was made here.</summary>
    private readonly Dictionary<ModelValue, int?> _boxFrom = [];

    /// <summary>What a method needs that is called, and is not in its model. About a class that is not the one it says, <c>RequireClasses</c> asks, and about large numbers <c>NeedsBigIntegerLimit</c>, when all the code is read.</summary>
    private void TakeConditionsOf(CilMethod callee, MethodModel model, ModelValue?[] given, CodeState state, CilInstruction instruction)
    {
        foreach (PlacesApart asked in model.Apart) RequireApart(callee, asked, given, state, instruction);
        // These two are always for the callers.
        _restsOnInterfaces |= model.SteadyInterfaces.Count > 0;
        AskKeysOf(model, given);
    }

    /// <summary>Two arguments of a call have to be different places.</summary>
    /// <param name="callee">The method that is called. Null for one that has no model of its own, and no <c>object</c> either.</param>
    /// <param name="asked">What it needs.</param>
    /// <param name="given">The arguments.</param>
    /// <param name="state">What the variables and the stack hold.</param>
    /// <param name="instruction">The call.</param>
    private void RequireApart(CilMethod? callee, PlacesApart asked, ModelValue?[] given, CodeState state, CilInstruction instruction)
    {
        // A value that is being made is none of the arguments yet.
        if (given[asked.First] is not { } one || given[asked.Second] is not { } other || IsNoObjectOfType(one) || IsNoObjectOfType(other))
        {
            Take(WhyApart.NoPlace, instruction);
            return;
        }
        (Traced a, Traced b) = (Given(asked.First, asked.FirstPath), Given(asked.Second, asked.SecondPath));
        if (AreApartInOne(a.Place, b.Place))
        {
            Take(WhyApart.PartsOfOneArray, instruction);
            return;
        }
        // Any two other parts of one array can have an element in common.
        (a, b) = (Shown(a), Shown(b));
        // Two objects of which none can be of the type of the other one are two.
        if ((a.Source is Source.Container or Source.ContainerOfOthers || b.Source is Source.Container or Source.ContainerOfOthers)
            && a.IsObject && b.IsObject && TypeIn(a.Place, state) is { } type && TypeIn(b.Place, state) is { } second
            && !MayBeOneOrIn((ContentOf(type), TypeAt(_values.Address(a.Place), instruction)), (ContentOf(second), TypeAt(_values.Address(b.Place), instruction))))
        {
            Take(WhyApart.OtherTypes, instruction);
            return;
        }
        _askedApart.Add((a, b, instruction));
        Take(a, b, instruction, isEnd: false);

        Traced Given(int parameter, ImmutableArray<int> path)
        {
            ModelValue whole = given[parameter]!;
            if (callee is not null && IsBox(callee.Parameters[parameter])) return BoxGiven(whole);
            ModelPlace place = PlaceOf(whole, instruction);
            // The caller may have a place for what can be null. The path to what is there begins behind that question.
            ModelType? there = TypeIn(place, state);
            while (there is { IsOptional: true }) (path, there) = (path.Insert(0, 0), there.Element);
            foreach (int field in path)
            {
                // Only damaged code hands over an object that does not have the fields of the parameter's type.
                if (TypeIn(place, state) is { IsOptional: false } around && field >= around.Parts.Count) throw Refuse("a value of another type than its place", instruction);
                place = place.Below(field);
            }
            return TraceOf(place, state, instruction);
        }

        Traced Shown(Traced traced) => traced.Place.Shown == traced.Place ? traced : TraceOf(traced.Place.Shown, state, instruction);
    }

    /// <summary>Asks about all pairs of places once more, when everything is known that any field gets.</summary>
    private void RequireAllApart()
    {
        foreach ((Traced first, Traced second, CilInstruction call) in _askedApart) Take(first, second, call, isEnd: true);
    }

    /// <summary>Asks about each place from which the one or the other may have what is there.</summary>
    private void Take(Traced first, Traced second, CilInstruction call, bool isEnd)
    {
        Traced[] others = [.. TracesOf(second)];
        foreach (Traced one in TracesOf(first))
            foreach (Traced other in others) Take(AreApart(one, other, call, isEnd), call);
    }

    private void Take(Settled answer, CilInstruction call)
    {
        if (answer.Shown is not null) return;
        _apart.Add(answer.HandedOn ?? throw Refuse(OnePlace, call));
    }

    /// <summary>Which <c>object</c> a call hands on.</summary>
    private Traced BoxGiven(ModelValue box)
    {
        var nowhere = new ModelPlace(-1, []);
        if (!_boxFrom.TryGetValue(box, out int? number) && (number = TestedBehind(box)) is null) return new Traced(Source.Unknown, nowhere, -1, null);
        return number is { } parameter ? new Traced(Source.BoxOfCaller, nowhere, -1, null, Parameter: parameter) : new Traced(Source.BoxMadeHere, nowhere, -1, null);
    }

    /// <summary>The number of the parameter that is handed on before anybody has asked what is in it.</summary>
    private int? TestedBehind(ModelValue value)
    {
        for (int i = 0; i < _parameters.Count; i++)
            if (IsBox(_parameters[i]) && _given[i] == value) return i;
        if (_sameInRounds.TryGetValue(value, out ModelValue? outside)) return TestedBehind(outside);
        // After a question about null, what goes on is the object without the mark that says whether it is there.
        return value.Operation == ModelOperation.Content ? TestedBehind(value.Arguments[0]) : null;
    }

    /// <summary>Where the array or object comes from that is at a place, or around it, without what a field of it was given.</summary>
    private Traced TraceOf(ModelPlace place, CodeState state, CilInstruction instruction)
    {
        int from = place.Path.Length;
        ModelType? type = null;
        while (from >= 0 && (type = TypeIn(Whole(), state) ?? TypeOfPlace(Whole())) is not { IsReference: true }) from--;
        int variable = place.Variable, given = variable - _parameters.Count - _localTypes.Length;
        bool isGiven = variable < _parameters.Count || (given >= 0 && given < _parameters.Count);
        Source source = IsNeverWritten(variable, state) ? Source.NeverWritten
            : IsOutOfAContainer(place, state) ? isGiven ? Source.ContainerOfOthers : Source.Container
            : _aside.Contains(variable) ? Source.Replaced
            // What a reference parameter leads to is the caller's, whatever it is. A struct that is handed over is a copy, but an array in it is not.
            : given >= 0 && given < _parameters.Count ? Source.Caller
            : from < 0 && variable < _parameters.Count + _localTypes.Length ? Source.Variable
            : variable < _parameters.Count ? Source.Caller
            // What is made here, and what is in a field of it or of a struct in a variable: a field is only given what nobody else has, and the others are in the list of `TracesOf`.
            : state.Variable(variable) is not null ? Source.Here
            : Source.Unknown;
        return new Traced(source, place, from, state.Variable(variable), from >= 0 && GroundOf(isWithin: false, isInABox: false, type!, TypeAt(_values.Address(Whole()), instruction)).Ground == Ground.Itself);

        ModelPlace Whole() => place with { Path = place.Path[..from] };
    }

    /// <summary>Whether a variable is for something that nobody writes to, since <see cref="RequireWritable"/> refuses it. A part of an array that can change is none, also when another way through the method has a text there.</summary>
    private bool IsNeverWritten(int variable, CodeState state)
        => _staticFields.ContainsValue(variable) || _tables.Contains(variable) || (_immutableArrays.Contains(variable) && !_copiesOfParts.Any(c => c.Copy.Variable == variable))
            || (_readOnly.Contains(variable) && state.Variable(variable) is { Type.HoldsReference: false });

    /// <summary>Notes that a new variable has a copy of a part of an array.</summary>
    private void NoteCopyOfPart(int copy, ModelPlace? array, CodeState state, CilInstruction instruction)
        => _copiesOfParts.Add((new ModelPlace(copy, []), array is { } place ? TraceOf(place.Shown, state, instruction) : new Traced(Source.Unknown, new ModelPlace(-1, []), -1, null)));

    /// <summary>All from which a place may have what is there. A field of an object that was made here can have what the method was given, or what another field has, and a part of an array is a copy in some models.</summary>
    private List<Traced> TracesOf(Traced traced)
    {
        List<Traced> all = [traced];
        for (int i = 0; i < all.Count; i++)
        {
            Traced one = all[i];
            if (one.Source is not (Source.Here or Source.Caller)) continue;
            foreach ((ModelPlace copy, Traced array) in _copiesOfParts)
                if (one.Place.IsIn(copy) && !all.Any(o => o.Place == array.Place && o.Source == array.Source)) all.Add(array);
            foreach ((ModelPlace before, ModelPlace field, _) in _shared)
            {
                if (!one.Place.IsIn(field)) continue;
                ModelPlace there = before with { Path = before.Path.AddRange(one.Place.Path.Skip(field.Path.Length)) };
                if (all.Any(o => o.Place == there)) continue;
                // `NoteShared` lets nothing else into a field than what was given or made here, and nothing out of a container.
                all.Add(new Traced(GivenThrough(before) is not null ? Source.Caller : IsMadeHere(before) ? Source.Here : Source.Unknown, there, one.Object - field.Path.Length + before.Path.Length, null, one.IsInItself));
            }
        }
        return all;
    }

    /// <summary>Whether two places are different, each of which has what is there from one source.</summary>
    /// <param name="a">The one.</param>
    /// <param name="b">The other one.</param>
    /// <param name="call">The call that needs it.</param>
    /// <param name="isEnd">Whether all the code is read. Before that, nobody knows what comes into a container in the next round of a loop.</param>
    private Settled AreApart(Traced a, Traced b, CilInstruction call, bool isEnd)
    {
        if (_hasMovedAPart || a.Source is Source.Unknown or Source.Replaced || b.Source is Source.Unknown or Source.Replaced) return Settled.NoModel;
        // A condition is there because one of the two is written, and that is refused for these. So it is the other one, and nobody has a reference with which that would be this. Of two of them, which can be one, nothing is known.
        if (IsNotWritten(a) && IsNotWritten(b)) return Settled.NoModel;
        if (a.Source == Source.NeverWritten || b.Source == Source.NeverWritten) return WhyApart.NeverWritten;
        if (a.Source == Source.BoxMadeHere || b.Source == Source.BoxMadeHere) return WhyApart.NewBox;
        if ((a.Source == Source.BoxOfCaller && b.IsInItself) || (b.Source == Source.BoxOfCaller && a.IsInItself)) return WhyApart.TwoObjects;
        bool isSame = a.Place.Variable == b.Place.Variable && a.Source == b.Source;
        int same = 0;
        if (isSame && a.Source is not (Source.BoxOfCaller or Source.Container or Source.ContainerOfOthers))
        {
            while (same < a.Place.Path.Length && same < b.Place.Path.Length && a.Place.Path[same] == b.Place.Path[same]) same++;
            bool isWithin = same == a.Place.Path.Length || same == b.Place.Path.Length;
            // An object and one in a field of it are two when they were made here. When they were given, they can be one, and the callers have to say that they are not.
            if (isWithin && (a.Place.Path.Length == b.Place.Path.Length || !a.IsObject || !b.IsObject)) return Settled.NoModel;
            if (!isWithin && (a.Place.Path[same].Index is not null || b.Place.Path[same].Index is not null)) return Settled.NoModel;
            // Two fields are two places. Only what they refer to can be one thing.
            if (!isWithin && HasItsOwnPlace(a.Place, same, call) && HasItsOwnPlace(b.Place, same, call)) return WhyApart.TwoFields;
        }
        if (a.Source == Source.Variable || b.Source == Source.Variable) return isSame ? Settled.NoModel : WhyApart.OwnVariable;
        return (a.Source, b.Source) switch
        {
            (Source.Here, Source.Container or Source.ContainerOfOthers) => MayBeInAContainer(a) ? Settled.NoModel : WhyApart.NeverInAContainer,
            (Source.Container or Source.ContainerOfOthers, Source.Here) => MayBeInAContainer(b) ? Settled.NoModel : WhyApart.NeverInAContainer,
            // Two that are in containers can be one. The same object under two names would have one place, but for what `TracesOf` has found.
            (Source.Here, Source.Here) => WasGivenAway(a) && WasGivenAway(b) ? Settled.NoModel : WhyApart.MadeHere,
            (Source.Here, _) or (_, Source.Here) => WhyApart.MadeHere,
            // An object of the caller only comes into a container with all that another container has.
            (Source.Container, Source.Caller or Source.BoxOfCaller) => HasOnlyNew(a) ? WhyApart.OnlyNewOnesInTheContainer : Settled.NoModel,
            (Source.Caller or Source.BoxOfCaller, Source.Container) => HasOnlyNew(b) ? WhyApart.OnlyNewOnesInTheContainer : Settled.NoModel,
            (Source.Caller, Source.Caller) => a.Place.Path.Concat(b.Place.Path).Any(static s => s.Index is not null) ? Settled.NoModel : new Settled(null, new PlacesApart(ParameterOf(a), FieldsOf(a), ParameterOf(b), FieldsOf(b))),
            // Which part of an array or struct is meant, the callers cannot say. They can say it of the whole, and it is the whole of which `RequirePlacesApart` asks it.
            (Source.Caller, Source.BoxOfCaller) => new Settled(null, new PlacesApart(ParameterOf(a), FieldsOf(AsAWhole(a)), b.Parameter, [])),
            (Source.BoxOfCaller, Source.Caller) => new Settled(null, new PlacesApart(a.Parameter, [], ParameterOf(b), FieldsOf(AsAWhole(b)))),
            _ => Settled.NoModel,
        };

        static bool IsNotWritten(Traced one) => one.Source is Source.NeverWritten or Source.BoxMadeHere or Source.BoxOfCaller;

        bool WasGivenAway(Traced one) => _givenAway.Contains(one.Place.Variable);

        // An array of which a part was taken has the name that it had then, and can have gone into a list since.
        bool MayBeInAContainer(Traced one) => WasGivenAway(one) || _slicedFrom.Contains(one.Place.Variable);

        bool HasOnlyNew(Traced one) => !isEnd || HasOnlyNewObjects(one);

        int ParameterOf(Traced one) => one.Place.Variable < _parameters.Count ? one.Place.Variable : one.Place.Variable - _parameters.Count - _localTypes.Length;

        // The path to what is there begins behind the question whether it is null.
        ImmutableArray<int> FieldsOf(Traced one) => [.. one.Place.Path.Skip(PathToContent(ParameterOf(one)).Length).Select(static s => s.Field)];

        static Traced AsAWhole(Traced one) => one with { Place = one.Place with { Path = one.Place.Path[..Math.Max(one.Object, 0)] } };
    }

    /// <summary>Whether a value stands in the fields themselves, from one of them on, and has no reference in it.</summary>
    private bool HasItsOwnPlace(ModelPlace place, int from, CilInstruction instruction)
    {
        for (int i = from + 1; i <= place.Path.Length; i++)
            if (TypeAt(_values.Address(place with { Path = place.Path[..i] }), instruction).IsReference) return false;
        return !TypeOf(TypeAt(_values.Address(place), instruction), instruction).HasReferences;
    }

    /// <summary>Whether everything was made here that is in the container from which a place is.</summary>
    private bool HasOnlyNewObjects(Traced one) => one.Content is { } content && !_hasMovedAPart && HasOnlyNewObjects(content, []);

    /// <summary>
    /// A called method can change something and put the old value back, or end with an exception before that. When nobody but this method has it, that is nothing to anybody else. When the callers can have it, they have to know of it:
    /// what is behind a parameter is in <see cref="_writtenPlaces"/>, also when a field had it before. Which object of a list it was, nobody could tell them.
    /// </summary>
    private void RequireChangesKnown()
    {
        foreach ((Traced place, CilInstruction call) in _changedByCalls)
        {
            if (place.Source == Source.NeverWritten) throw Refuse("a change in an object that does not change", call);
            if (place.Source is Source.Unknown or Source.ContainerOfOthers || (place.Source == Source.Container && !HasOnlyNewObjects(place))) throw Refuse("a change of an object in an array", call);
        }
    }
}
