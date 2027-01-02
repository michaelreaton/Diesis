// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Collections.Immutable;
using System.Linq;
using System.Reflection;
using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <summary>Who decides what a call does of which a model says that nobody knows it.</summary>
internal enum Decider
{
    /// <summary>No way of the method leads there.</summary>
    Nobody,

    /// <summary>Whoever calls the method: the object came from outside, and can be of a class that they have written.</summary>
    Caller,

    /// <summary>The code that is there. It says more than the model.</summary>
    Code,

    /// <summary>It is a certain method, and the call is named after it, or the object comes from such a call. See <see cref="OpenCall.IsAsked"/>.</summary>
    Name,
}

/// <param name="Call">A call in a method, or in one that it calls.</param>
/// <param name="Who">Who decides what it does.</param>
/// <param name="Why">For <see cref="Decider.Code"/>, what the model does not see.</param>
internal sealed record OpenCall(MemoryCallStep Call, Decider Who, string? Why)
{
    /// <summary>For <see cref="Decider.Name"/>, the names of the calls after which it is named or that gave it its object.</summary>
    public IReadOnlyList<string> Names { get; init; } = [];

    /// <summary>Whether all these calls only ask the surroundings of the program, as a clock does, or run code of a library whose file is not there. No code that is there decides then, and no caller.</summary>
    public bool IsAsked { get; init; }
}

/// <summary>
/// Finds out for one method, with all that it calls, who decides what its unknown calls do. It follows each object back to where it comes from: through variables, arguments, results, fields and arrays. An object that came from outside can be of any
/// class that the caller has written. Any other one was made by code that is there, and then a model could say more.
/// </summary>
/// <remarks>
/// It works on finished models, as these say of each instruction, and of each method of .NET with a meaning of its own, what it writes where. The order of the steps is not looked at, and neither are conditions. So it can take an object to come
/// where it never does, but it does not miss one. What it cannot follow it says, and never takes it for something from outside.
/// </remarks>
internal sealed partial class WhoDecides
{
    /// <summary>With more numbers than this in one place it can be any.</summary>
    private const int MostNumbers = 24;

    /// <summary>How much is looked at for one method.</summary>
    private const int MostRounds = 400_000;

    /// <summary>A type with a longer text is not put in the place of a type parameter. Else a method that calls itself with a longer type each time would have no end.</summary>
    private const int LongestType = 300;

    // ---- what a value can be --------------------------------------------------------------

    /// <summary>One of the things that a value can be.</summary>
    private sealed class Thing
    {
        /// <summary>Which one it is of all that there are.</summary>
        public int Id { get; set; }

        /// <summary>Whether it is an object that came from outside, or anything that is in one.</summary>
        public bool IsOutside { get; init; }

        /// <summary>For such an object, the type behind which it came. Null where anything can stand.</summary>
        public CilType? Behind { get; init; }

        /// <summary>For an object of which nobody has looked from where it comes, or what it is, the reason.</summary>
        public string? Lost { get; init; }

        /// <summary>For what a call gave that is named after a method, or what it has written somewhere, the name.</summary>
        public string? Named { get; init; }

        /// <summary>A number, as that of a cell.</summary>
        public ulong? Number { get; init; }

        /// <summary>The object that the method was given for a parameter, whoever calls it.</summary>
        public int? Parameter { get; init; }

        /// <summary>For such an object, what the code knows of its class. See <see cref="ModelNotes.Seen"/>.</summary>
        public (CilType Type, bool IsExactly)? Seen { get; init; }

        /// <summary>For an object that is made in one place of the code, its class, and for a delegate the method that it calls.</summary>
        public (CilType Type, CilMethod? Runs)[] Classes { get; init; } = [];

        /// <summary>Whether it is an object. Any other thing is none of these.</summary>
        public bool IsObject { get; init; }

        /// <summary>Whether it was there before the method began. Others can have written to it.</summary>
        public bool IsShared { get; init; }

        /// <summary>Whether it stands for the static fields of a type.</summary>
        public bool IsStatics { get; init; }

        /// <summary>The type of which these are.</summary>
        public CilType? StaticsOf { get; init; }

        /// <summary>
        /// For an object that an object from outside has made for itself, whether all its type arguments are those that this one was given, as the array in a <c>List&lt;T&gt;</c>. What is in it of such a type came from whoever chose them.
        /// </summary>
        public bool HoldsTheirs { get; init; }

        /// <summary>For such an object, whether there is nothing else in it than numbers and what is of these types.</summary>
        public bool HasOnlyTheirs { get; init; }

        /// <summary>Whether code of .NET has made it, which has put into it what it wanted.</summary>
        public bool IsByNet { get; init; }

        /// <summary>Whether it is known only by the type behind which it stands. Then nobody knows who has made it.</summary>
        public bool IsByType { get; init; }

        /// <summary>The calls that made it, when it is known that it was one of these.</summary>
        public ClassesGiven.Maker[] Makers { get; init; } = [];

        /// <summary>For an array that stood in a field, this one.</summary>
        public FieldOfArray? StoodIn { get; init; }

        /// <summary>What nobody knows of its fields: what .NET itself has put there.</summary>
        public Thing? Blank { get; init; }

        /// <summary>Whether it can be an object of any class, as far as this looks at it.</summary>
        public bool IsUnclear => IsOutside || Lost is not null || Named is not null;
    }

    /// <summary>A field of a type with what stands for its type parameters, and whose the object with the field is.</summary>
    private sealed record FieldOfArray(CodeAssembly Assembly, FieldDefinitionHandle Field, CilType Owner, Holder Holder, bool IsByNet, ClassesGiven.Maker[] Makers)
    {
        public bool Equals(FieldOfArray? other) => other is not null && Assembly == other.Assembly && Field == other.Field && Owner.Text == other.Owner.Text && (Holder, IsByNet) == (other.Holder, other.IsByNet) && Makers.AsSpan().SequenceEqual(other.Makers);

        public override int GetHashCode() => HashCode.Combine(Assembly, Field, Owner.Text, Holder, IsByNet, Makers.Length);
    }

    private static readonly Thing s_outside = new() { IsOutside = true }, s_anyNumber = new() { Id = 1 };

    private readonly Dictionary<object, Thing> _things = [];

    private Thing NumberOf(ulong number) => Once(number, () => new Thing { Number = number });

    private Thing Parameter(int index) => Once(index, () => new Thing { Parameter = index });

    private Thing Lost(string why) => Once(why, () => new Thing { Lost = why });

    private Thing Named(string name) => Once(("named", name), () => new Thing { Named = name });

    /// <summary>An object that came from outside, where the code has a type for it.</summary>
    private Thing Outside(CilType? type) => type is null or { Kind: CilTypeKind.AnyClass } || type.Is(PrimitiveTypeCode.Object) || CodeTypes.IsStruct(type) ? s_outside : Once(("outside", type.Text), () => new Thing { IsOutside = true, Behind = type });

    /// <summary>What is known of an object from outside when no class that a caller has written can stand behind its type: a <c>string</c> is always the same one, and so is an object of a class that is <c>sealed</c>. What is in it is still theirs.</summary>
    private IEnumerable<Thing> Known(Thing one)
    {
        if (one is not { IsOutside: true, Behind: { IsPlace: false } type } || CodeTypes.IsOfCallers(type)) return [one];
        if (type.IsAnyArray) return [Theirs(type)];
        IReadOnlyList<CilType>? all = MemoryTranslator.IsSealed(type) ? [type] : ClassesBelow.AllBehind(type);
        return all is null ? [Lost($"the classes below {type.Text}, which only its own library has")] : all.Select(Theirs);
    }

    /// <summary>An object from outside of a class that is known.</summary>
    private Thing Theirs(CilType its) => Once(("theirs", its.Text), () => new Thing { IsObject = true, IsShared = true, Classes = [(its, null)], HoldsTheirs = true, HasOnlyTheirs = true, IsByType = its.IsAnyArray });

    private Thing Once(object key, Func<Thing> make)
    {
        if (_things.TryGetValue(key, out Thing? known)) return known;
        known = make();
        known.Id = _all.Count;
        _all.Add(known);
        _things.Add(key, known);
        if (known.Number is not null) _numbers.Add(known);
        if (known.IsObject) _objects.Add(known);
        return known;
    }

    /// <summary>An object of a class that other code has made.</summary>
    /// <param name="type">The class.</param>
    /// <param name="runs">For a delegate, the method that it calls.</param>
    /// <param name="for">When it stands in a field of an object from outside, or of one that holds what is theirs, the type of the field as the code has it.</param>
    /// <param name="isByNet">Whether code of .NET has made it.</param>
    /// <param name="isByType">Whether only its type is known.</param>
    /// <param name="stoodIn">The field from which it is.</param>
    /// <param name="makers">The calls that can have made it. None when that is not known.</param>
    private Thing Elsewhere(CilType type, CilMethod? runs = null, CilType? @for = null, bool isByNet = false, bool isByType = false, FieldOfArray? stoodIn = null, params ClassesGiven.Maker[] makers)
    {
        if (type.Kind != CilTypeKind.Array) stoodIn = null;
        bool isTheirs = @for is not null && IsOfParameters(@for) && @for.Kind == type.Kind && (type.Kind == CilTypeKind.Array || @for.Element?.Text == type.Element?.Text), isOnly = isTheirs && HasOnlyParameters(@for!);
        return Once(("elsewhere", type.Text, runs, isTheirs, isOnly, isByNet, (isByType, stoodIn, string.Join("; ", makers.AsEnumerable()))), () => new Thing { IsObject = true, IsShared = true, Classes = [(type, runs)], HoldsTheirs = isTheirs, HasOnlyTheirs = isOnly, IsByNet = isByNet, IsByType = isByType, StoodIn = stoodIn, Makers = makers });
    }

    // ---- places ---------------------------------------------------------------------------

    private enum NodeKind
    {
        /// <summary>A variable of a model, what it reads or chooses. It can have parameters in it.</summary>
        Value,

        /// <summary>What the callers of a method hand over.</summary>
        Parameter,

        /// <summary>What a method returns. It can have parameters in it.</summary>
        Returned,

        /// <summary>The exceptions with which a method ends.</summary>
        Thrown,

        /// <summary>What is written to a cell of an object.</summary>
        Cell,

        /// <summary>What is written to where nobody knows.</summary>
        Everywhere,

        /// <summary>The objects that code from outside gets.</summary>
        Given,

        /// <summary>These, and all that can be reached from them.</summary>
        InHands,

        /// <summary>Whether an unknown call runs code from outside, or something that is not followed.</summary>
        Runs,

        /// <summary>A change of the memory. It has nothing in it, but it writes to others.</summary>
        Change,

        /// <summary>A call. It has nothing in it, but it hands over arguments.</summary>
        Call,
    }

    /// <summary>Any cell, for who writes to one of which nobody knows the number. And all cells, for who reads from one.</summary>
    private const long AnyCell = -1, AllCells = -2;

    private readonly record struct Node(NodeKind Kind, Instance? In = null, object? Of = null, long Cell = 0, int Leaf = 0);

    private sealed class Place(Node node, ThingSet things)
    {
        public Node Node { get; } = node;

        public ThingSet Things { get; set; } = things;

        public HashSet<Place> AskedBy { get; } = [];

        public bool IsWaiting { get; set; }
    }

    private readonly Dictionary<Node, Place> _places = [];
    private readonly Queue<Place> _waiting = [];
    private Place? _now;

    private Place PlaceOf(Node node)
    {
        if (_places.TryGetValue(node, out Place? place)) return place;
        _places.Add(node, place = new Place(node, new ThingSet(_all)));
        if (node.Kind is not (NodeKind.Parameter or NodeKind.Cell or NodeKind.Everywhere or NodeKind.Given or NodeKind.Runs)) Wait(place);
        return place;
    }

    private void Wait(Place place)
    {
        if (place.IsWaiting) return;
        place.IsWaiting = true;
        _waiting.Enqueue(place);
    }

    /// <summary>What is in a place by now. Who asks is asked again when more comes.</summary>
    private ThingSet Ask(Node node)
    {
        Place place = PlaceOf(node);
        if (_now is { } now) place.AskedBy.Add(now);
        return place.Things;
    }

    private void Add(Node node, params IEnumerable<Thing> things) => Add(node, things as ThingSet ?? SetOf(things));

    private void Add(Node node, ThingSet things)
    {
        Place place = PlaceOf(node);
        // Where it can be any number, one of them says nothing more.
        if (place.Things.Contains(s_anyNumber) || things.Contains(s_anyNumber)) things = things.Without(_numbers);
        if (!place.Things.UnionWith(things)) return;
        if (place.Things.Count > MostNumbers && place.Things.And(_numbers).Count > MostNumbers)
        {
            place.Things = place.Things.Without(_numbers);
            place.Things.Add(s_anyNumber);
        }
        foreach (Place one in place.AskedBy) Wait(one);
    }

    // ---- the methods ----------------------------------------------------------------------

    /// <summary>A method with the types that stand for its type parameters in this program.</summary>
    private sealed class Instance(ModelSummary summary, Dictionary<string, CilType> types)
    {
        public ModelSummary Summary { get; } = summary;

        public Dictionary<string, CilType> Types { get; } = types;
    }

    private readonly Dictionary<(CilMethod Method, string Types), Instance> _instances = [];
    private readonly CodeLibrary _library;

    /// <summary>
    /// Whether a call is followed to what it runs also where the model does not ask for the class of the object that comes there. Then it is found out what a closer model has to ask for, and with what this brings to other calls.
    /// </summary>
    private readonly bool _isCloser;

    /// <summary>The method that is looked at, as it is for itself, and its type parameters for which any class can stand.</summary>
    private readonly CilMethod _user;
    private readonly IReadOnlyList<CilType> _ofUser;

    private WhoDecides(CilMethod method, bool isCloser)
    {
        (_library, _isCloser, _user, _ofUser) = (method.Assembly.Library, isCloser, method.With(null), AnyClass.ParametersOf(method.With(null)));
        (_numbers, _objects) = (new ThingSet(_all), new ThingSet(_all));
    }

    /// <summary>What was found out about a method.</summary>
    /// <param name="Calls">Its unknown calls and those of all that it calls.</param>
    /// <param name="Arriving">Which objects come to some of these of which the model could say what runs, but does not ask for them.</param>
    private sealed record Answer(IReadOnlyList<OpenCall> Calls, IReadOnlyDictionary<Arrivals.Call, Arrivals.Comers> Arriving)
    {
        public static readonly Answer Nothing = new([], new Dictionary<Arrivals.Call, Arrivals.Comers>());
    }

    /// <summary>The unknown calls of a method and of all that it calls, with who decides them.</summary>
    /// <exception cref="NotModeledException">The method has no model.</exception>
    public static IReadOnlyList<OpenCall> Of(CilMethod method)
    {
        CodeLibrary library = method.Assembly.Library;
        if (library.LastDecided is var (last, known) && last.Equals(method)) return known;
        IReadOnlyList<OpenCall> found = Find(method, isCloser: false).Calls;
        library.LastDecided = (method, found);
        return found;
    }

    /// <summary>Which objects come to the unknown calls of a method and of all that it calls, when a closer model asks for them.</summary>
    /// <exception cref="NotModeledException">The method has no model.</exception>
    public static IReadOnlyDictionary<Arrivals.Call, Arrivals.Comers> ArrivingIn(CilMethod method)
    {
        Answer found = Find(method, isCloser: true);
        // With nothing more to ask for, it is the same as without.
        if (found.Arriving.Count == 0) method.Assembly.Library.LastDecided = (method, found.Calls);
        return found.Arriving;
    }

    private static Answer Find(CilMethod method, bool isCloser)
    {
        CilMethod[] all = [.. CodeModels.InMemoryWithCallees(method).SelectMany(static g => g)];
        MemoryCallStep[] open = [.. all.SelectMany(static m => CodeModels.InMemoryCallsOf(CodeModels.InMemoryOf(m))).Where(static c => c.Unknown is not null)];
        if (open.Length == 0) return Answer.Nothing;
        var one = new WhoDecides(method, isCloser);
        return one.Follow(method, open);
    }

    private Answer Follow(CilMethod method, MemoryCallStep[] open)
    {
        Instance first = Reached(method, []);
        // The names of its types stand for themselves.
        for (int i = 0; i < first.Summary.Model.Parameters.Count; i++) if (first.Summary.Model.Parameters[i].Type == ModelType.Bits64) Add(new Node(NodeKind.Parameter, first, null, i), [Outside(first.Summary.Model.Notes!.Given.GetValueOrDefault(first.Summary.Model.Parameters[i]))]);
        int rounds = 0;
        while (_waiting.TryDequeue(out Place? place))
        {
            if (++rounds > MostRounds) return Answer.Nothing with { Calls = [.. open.Select(static c => new OpenCall(c, Decider.Code, "more than is followed"))] };
            place.IsWaiting = false;
            _now = place;
            Look(place.Node);
        }
        _now = null;
        var found = new Dictionary<MemoryCallStep, OpenCall>();
        var byCode = new HashSet<MemoryCallStep>();
        foreach (Instance one in _instances.Values)
        {
            foreach (MemoryCallStep call in one.Summary.Calls)
            {
                if (call.Unknown is null) continue;
                OpenCall its = Judged(one, call);
                if (its.Who == Decider.Code) byCode.Add(call);
                // Called with other types, it can be somebody else. What the code shows counts more than what the caller decides.
                found[call] = !found.TryGetValue(call, out OpenCall? before) ? its : (its.Who > before.Who ? its : before) with { Names = [.. before.Names.Union(its.Names)] };
            }
        }
        HashSet<string> asked = [CultureOfUser, .. open.Where(static c => c.Asks is not null).Select(static c => NameOf(c))];
        return new Answer([.. open.Select(c => found.TryGetValue(c, out OpenCall? its) ? its with { IsAsked = IsAsked(its) } : new OpenCall(c, Decider.Nobody, null))], _isCloser ? Arriving() : Answer.Nothing.Arriving);

        bool IsAsked(OpenCall its) => its.Who == Decider.Name && !byCode.Contains(its.Call) && its.Names.All(n => asked.Contains(n) || n.EndsWith(NotThere, StringComparison.Ordinal));
    }

    private Instance Reached(CilMethod method, Dictionary<string, CilType> types)
    {
        (CilMethod, string) key = (method, string.Join("; ", types.OrderBy(static t => t.Key, StringComparer.Ordinal).Select(static t => $"{t.Key} = {t.Value.Text}")));
        if (_instances.TryGetValue(key, out Instance? known)) return known;
        if (!_library.Summaries.TryGetValue(method, out ModelSummary? summary))
        {
            MethodModel model = CodeModels.InMemoryOf(method);
            // A call of a method without a model is named after it.
            _ = CodeModels.KnownCallsOf(model);
            _library.Summaries.Add(method, summary = new ModelSummary(model));
        }
        // A type parameter of the user has a name in each method, so that a closer model can ask for what has it in it.
        IReadOnlyList<CilType> names = NamesOfUserIn(method);
        for (int i = 0; i < names.Count; i++) types.TryAdd(names[i].Text, _ofUser[i]);
        _instances.Add(key, known = new Instance(summary, types));
        foreach (ModelValue change in summary.Changes) PlaceOf(new Node(NodeKind.Change, known, change));
        foreach (MemoryCallStep call in summary.Calls) PlaceOf(new Node(NodeKind.Call, known, call));
        return known;
    }

    /// <summary>The names of the type parameters of the user in another method.</summary>
    private IReadOnlyList<CilType> NamesOfUserIn(CilMethod method)
    {
        CilMethod plain = method.With(null);
        if (_ofUser.Count == 0 || plain.Equals(_user)) return [];
        if (!_namesOfUser.TryGetValue(plain, out IReadOnlyList<CilType>? known)) _namesOfUser.Add(plain, known = Arrivals.NamesIn(_ofUser, plain));
        return known;
    }

    private readonly Dictionary<CilMethod, IReadOnlyList<CilType>> _namesOfUser = [];

    private Instance Called(Instance by, MemoryCallStep call) => Called(by, call.Method, call.Types);

    private Instance Called(Instance by, CilMethod method, IReadOnlyList<CilType> given)
    {
        var types = new Dictionary<string, CilType>();
        IReadOnlyList<CilType> parameters = AnyClass.ParametersOf(method);
        for (int i = 0; i < given.Count && i < parameters.Count; i++)
            if (Put(given[i], by) is { Text.Length: <= LongestType } type) types.Add(parameters[i].Text, type);
        return Reached(method, types);
    }

    /// <summary>A type with what stands for the type parameters of a method.</summary>
    private static CilType Put(CilType type, Instance? @in)
    {
        if (@in is null || @in.Types.Count == 0 || !AnyClass.IsIn(type)) return type;
        return type switch
        {
            { Kind: CilTypeKind.AnyClass } => @in.Types.GetValueOrDefault(type.Text, type),
            { Kind: CilTypeKind.Array, Element: { } element } => @in.Summary.Model.Method.Assembly.Types.GetSZArrayType(Put(element, @in)),
            { Kind: CilTypeKind.Generic, Element: { } declared } => @in.Summary.Model.Method.Assembly.Types.GetGenericInstantiation(declared, [.. type.Arguments.Select(a => Put(a, @in))]),
            _ => type,
        };
    }

    private static CilMethod Put(CilMethod method, Instance? @in)
        => @in is null || @in.Types.Count == 0 || !AnyClass.IsIn(method) ? method : new CilMethod(method.Assembly, method.Handle, new CilContext([.. method.Context.OfType.Select(t => Put(t, @in))], [.. method.Context.OfMethod.Select(t => Put(t, @in))]));

    // ---- one place after the other --------------------------------------------------------

    private void Look(Node node)
    {
        var found = new ThingSet(_all);
        switch (node.Kind)
        {
            case NodeKind.Value:
                LookAtValue(node.In!, (ModelValue)node.Of!, node.Leaf, found);
                break;
            case NodeKind.Returned:
                foreach (ModelSummary.Used one in node.In!.Summary.Returned)
                {
                    var what = new ThingSet(_all);
                    Collect(node.In, one.Value, node.Leaf, what, one.Memory);
                    found.UnionWith(AsSeen(node.In, what, one.Place!, one.Value));
                }
                break;
            case NodeKind.Thrown:
                foreach (ModelSummary.Used one in node.In!.Summary.Thrown) Collect(node.In, one.Value, 0, found, one.Memory);
                break;
            case NodeKind.InHands:
                found.UnionWith(Ask(new Node(NodeKind.Given)));
                foreach (Thing one in Ask(node).ToArray()) for (int leaf = 0; leaf < 3; leaf++) found.UnionWith(Ask(new Node(NodeKind.Cell, null, one, AllCells, leaf)));
                found = found.And(_objects);
                break;
            case NodeKind.Change:
                Change(node.In!, (ModelValue)node.Of!);
                return;
            case NodeKind.Call:
                Call(node.In!, (MemoryCallStep)node.Of!);
                return;
        }
        Add(node, found);
    }

    private void LookAtValue(Instance @in, ModelValue value, int leaf, ThingSet found)
    {
        ModelSummary summary = @in.Summary;
        if (value.Operation == ModelOperation.Select)
        {
            Collect(@in, value.Arguments[1], leaf, found, null);
            Collect(@in, value.Arguments[2], leaf, found, null);
        }
        else if (value.Operation == ModelOperation.Calculate) Read(@in, value, leaf, found);
        else if (summary.Sources.TryGetValue(value, out List<ModelSummary.Used>? sources)) foreach (ModelSummary.Used source in sources) Collect(@in, source.Value, leaf, found, source.Memory);
        else if (summary.Results.TryGetValue(value, out MemoryCallStep? call)) Results(@in, call, NodeKind.Returned, leaf, found);
        else if (summary.Failures.TryGetValue(value, out MemoryCallStep? failed)) Results(@in, failed, NodeKind.Thrown, leaf, found);
        else found.Add(Lost("a value of which nobody says from where it is"));
    }

    /// <summary>What a call gives, or with what it ends.</summary>
    private void Results(Instance @in, MemoryCallStep call, NodeKind kind, int leaf, ThingSet found)
    {
        if (call.Unknown is not null)
        {
            if (kind == NodeKind.Returned && call.IsNew && call.Asked is null) found.Add(Once((@in, call), () => new Thing { IsObject = true, Classes = [(Put(MemoryCode.TypeOf(call.Method), @in), null)], Blank = Named(NameOf(call)) }));
            else if (call.KeepsAll && kind == NodeKind.Returned) found.Add(s_anyNumber);
            else found.UnionWith(Ask(new Node(NodeKind.Runs, @in, call)));
            foreach (Way way in Ways(@in, call))
            {
                foreach (Thing one in Ask(new Node(kind, way.Called, null, 0, leaf)).ToArray())
                {
                    if (one.Parameter is { } index) found.UnionWith(Given(@in, call, way, index).SelectMany(t => AsSeen(t, one.Seen)));
                    else found.Add(one);
                }
            }
            return;
        }
        foreach (Thing one in Ask(new Node(kind, Called(@in, call), null, 0, leaf)).ToArray())
        {
            if (one.Parameter is not { } index)
            {
                found.Add(one);
                continue;
            }
            var given = new ThingSet(_all);
            Collect(@in, call.Arguments[index], 0, given, call.Arguments[0]);
            found.UnionWith(AsSeen(@in, given, call, call.Arguments[index]).SelectMany(t => AsSeen(t, one.Seen)));
        }
    }

    // ---- values ---------------------------------------------------------------------------

    /// <summary>What a value can be, with the parameters of its method as such.</summary>
    /// <param name="in">The method.</param>
    /// <param name="value">The value.</param>
    /// <param name="leaf">For one with more parts, which.</param>
    /// <param name="found">Is given what it can be.</param>
    /// <param name="memory">The memory in which it is used.</param>
    private void Collect(Instance @in, ModelValue value, int leaf, ThingSet found, ModelValue? memory)
    {
        switch (value.Operation)
        {
            case ModelOperation.Literal or ModelOperation.CellNumber:
                found.Add(NumberOf((ulong)value.Literal));
                return;
            case ModelOperation.Variable when @in.Summary.Parameters.TryGetValue(value, out int index):
                found.Add(value.Type == ModelType.Bits64 ? Parameter(index) : s_anyNumber);
                return;
            case ModelOperation.Variable or ModelOperation.Select:
                found.UnionWith(Ask(new Node(NodeKind.Value, @in, value, 0, leaf)));
                return;
            case ModelOperation.Part:
                Collect(@in, value.Arguments[0], (int)value.Literal, found, memory);
                return;
            case ModelOperation.Whole:
                Collect(@in, value.Arguments[leaf], 0, found, memory);
                return;
            case ModelOperation.Add:
            {
                ThingSet a = Things(@in, memory, value.Arguments[0]), b = Things(@in, memory, value.Arguments[1]);
                if (a.Count * b.Count <= MostNumbers && a.Concat(b).All(static t => t.Number is not null)) foreach (Thing x in a) foreach (Thing y in b) found.Add(NumberOf(unchecked(x.Number!.Value + y.Number!.Value)));
                else found.Add(s_anyNumber);
                return;
            }
            case ModelOperation.Calculate:
                Calculated(@in, value, leaf, found, memory);
                return;
            case >= ModelOperation.Add and <= ModelOperation.Truncate:
                found.Add(s_anyNumber);
                return;
            default:
                found.Add(Lost($"a value that is made by {value.Operation}"));
                return;
        }
    }

    private void Calculated(Instance @in, ModelValue value, int leaf, ThingSet found, ModelValue? memory)
    {
        string name = ModelSummary.NameOf(value);
        switch (name)
        {
            case "readObject" or "readPlace":
                found.UnionWith(Ask(new Node(NodeKind.Value, @in, value, 0, leaf)));
                return;
            case "next" or "top":
                IReadOnlyList<ModelValue> all = @in.Summary.MadeAt(name, value.Arguments[0], memory);
                if (all.Count == 0) found.Add(Lost("a new object of which nobody says what it is"));
                foreach (ModelValue change in all)
                {
                    // A copy is taken for the object itself, as it has the same class and the same in it.
                    string by = ModelSummary.NameOf(change);
                    if (by is "addCopy" or "addCombined") Collect(@in, change.Arguments[1], 0, found, change.Arguments[0]);
                    else found.UnionWith(Made(@in, change));
                    // Whoever calls a delegate that is made of two calls them both.
                    if (by == "addCombined") Collect(@in, change.Arguments[2], 0, found, change.Arguments[0]);
                }
                return;
            case "withoutCalls" or "callAt":
                // What is left of a delegate, or one of those that it is made of.
                Collect(@in, value.Arguments[1], 0, found, value.Arguments[0]);
                return;
            case "staticsOf":
                string owner = TextOf(@in, value.Arguments[0]);
                found.Add(Once(("statics", owner), () => new Thing { IsObject = true, IsShared = true, IsStatics = true, StaticsOf = @in.Summary.Model.Notes!.Types.TryGetValue(value.Arguments[0], out CilType? of) ? Put(of, @in) : null }));
                return;
            case "onceSet":
                foreach (MemoryAccess by in @in.Summary.Model.Notes!.AccessesOf(value)) FromOthers(@in, value, by, Holder.Statics, found);
                return;
            case "literal" or "givenText" or "madeText" or "emptyText" or "numberText" or "keptNumber" or "enumText" or "keptName":
                found.Add(Elsewhere(Text));
                return;
            case "currentCulture":
                // Somebody can have a class of their own for it.
                found.Add(Named(CultureOfUser));
                return;
            case "numbersOf" or "currentNumbers" or "invariantNumbers":
                found.Add(Elsewhere(OfNet("System.Globalization.NumberFormatInfo")));
                return;
            case "datesOf" or "invariantDates":
                found.Add(Elsewhere(OfNet("System.Globalization.DateTimeFormatInfo")));
                return;
            case "lettersOf":
                found.Add(Elsewhere(OfNet("System.Globalization.TextInfo")));
                return;
            case "orderOf":
                found.Add(Elsewhere(OfNet("System.Globalization.CompareInfo")));
                return;
            case "typeOf" or "typeGives":
                found.Add(Elsewhere(OfNet("System.RuntimeType")));
                return;
            case "read8" or "read16" or "read32" or "read64" or "read128" or "length" or "addressOf" or "answer64" or "newHandle" or "bitsOfDouble" or "dataOf":
                found.Add(s_anyNumber);
                return;
            default:
                found.Add(value.Type == ModelType.Bits64 && !name.StartsWith("target", StringComparison.Ordinal) && !name.StartsWith("dependent", StringComparison.Ordinal) && !name.StartsWith("place", StringComparison.Ordinal) ? s_anyNumber : Lost($"what {name} gives"));
                return;
        }
    }

    private CilType Text => _library.Load("System.Private.CoreLib").Types.GetPrimitiveType(PrimitiveTypeCode.String);

    /// <summary>A class of .NET by its name. No other class is derived from it.</summary>
    private CilType OfNet(string name)
    {
        CodeAssembly core = _library.Load("System.Private.CoreLib");
        if (!core.TryFindType(name, out TypeDefinitionHandle type)) throw new NotModeledException($"the type {name}");
        return CodeTypes.AsInSignature(core.Types.GetTypeFromDefinition(core.Metadata, type, 0));
    }

    private static string TextOf(Instance @in, ModelValue name)
        => @in.Summary.Model.Notes!.Types.TryGetValue(name, out CilType? type) ? Put(type, @in).Text : name.Name ?? string.Concat(name.Arguments.Select(a => TextOf(@in, a)));

    /// <summary>What a change of a memory makes, and for a delegate of a virtual method, one for each class that its object can have. Who decides about that object also decides what the delegate runs.</summary>
    private ThingSet Made(Instance @in, ModelValue change)
    {
        if (VirtualAt(@in, change) is not { } code) return SetOf(MadeBy(@in, change));
        var found = new ThingSet(_all);
        foreach ((Thing one, CilType? type) in Holding(@in, change, code))
        {
            if (type is null) found.Add(one);
            else if (code.Asked is { } asked && IsAsked(@in, asked, type, null)) continue;
            else if (_isCloser && Next(@in, change, code.Method, type, null) is { } next) found.Add(Once((@in, change, type.Text), () => new Thing { IsObject = true, Classes = [(MadeBy(@in, change).Classes[0].Type, Put(next.Method, @in))] }));
            else found.Add(Lost($"a delegate of {code.Method.Display} on an object of {type.Text}"));
        }
        return found;
    }

    /// <summary>For a new delegate, the virtual method of which it is made, when nobody knows which one it runs.</summary>
    private static VirtualCodeNote? VirtualAt(Instance @in, ModelValue change)
        => ModelSummary.NameOf(change) == "addDelegate" ? @in.Summary.Model.Notes!.Virtual.GetValueOrDefault(change.Arguments[3]) : null;

    /// <summary>The objects that such a delegate can have, each with its class, or without one when nobody here knows it.</summary>
    private IEnumerable<(Thing One, CilType? Type)> Holding(Instance @in, ModelValue change, VirtualCodeNote code)
    {
        CilType behind = Put(MemoryCode.TypeOf(code.Method), @in);
        foreach (Thing one in Things(@in, change.Arguments[0], change.Arguments[2]).SelectMany(t => WithType(t, behind)))
        {
            if (one.IsUnclear) yield return (one, null);
            else if (one.IsObject && one.Classes.Length == 0) yield return (Lost("an object without a class"), null);
            else if (one.IsObject) foreach ((CilType type, _) in one.Classes) if (MayBe(type, behind)) yield return (one, type);
        }
    }

    /// <summary>The object that is made by a change of a memory. On two ways that part there, two objects have the same number, as a new one and the exception when there is none. They are two things, as no one has the class of both.</summary>
    private Thing MadeBy(Instance @in, ModelValue change) => Once((@in, change), () =>
    {
        string name = ModelSummary.NameOf(change);
        if (name is "addBlankText" or "giveText" or "addText") return new Thing { IsObject = true, Classes = [(Text, null)] };
        if (name == "addCallList") return new Thing { IsObject = true, Classes = [(_library.Load("System.Private.CoreLib").Types.GetSZArrayType(OfNet("System.Delegate")), null)] };
        if (name is "addBytes" or "addUnits") return new Thing { IsObject = true, Classes = [(Numbers(name == "addBytes" ? PrimitiveTypeCode.Byte : PrimitiveTypeCode.Char), null)] };
        if (name is not ("addObject" or "addObjectFrom" or "addNumbers" or "addArray" or "addThrown" or "addDelegate") || !@in.Summary.Model.Notes!.Types.TryGetValue(change.Arguments[1], out CilType? type)) return new Thing { IsObject = true };
        type = Put(type, @in);
        return new Thing { IsObject = true, Classes = [(type, name == "addDelegate" && @in.Summary.Model.Notes.Methods.TryGetValue(change.Arguments[3], out CilMethod? runs) ? Put(runs, @in) : null)], Blank = name == "addThrown" ? Lost($"what .NET has put into {type.Text}") : null };

        CilType Numbers(PrimitiveTypeCode of)
        {
            CilTypeReader types = _library.Load("System.Private.CoreLib").Types;
            return types.GetSZArrayType(types.GetPrimitiveType(of));
        }
    });

    /// <summary>What a value can be, with what the callers of its method hand over.</summary>
    /// <param name="in">The method.</param>
    /// <param name="memory">The memory in which it is used, as far as it says something of it.</param>
    /// <param name="value">The value.</param>
    /// <param name="leaf">For one with more parts, which.</param>
    private ThingSet Things(Instance @in, ModelValue? memory, ModelValue value, int leaf = 0)
    {
        var found = new ThingSet(_all);
        Collect(@in, value, leaf, found, memory);
        Thing[] parameters = [.. found.Where(static t => t.Parameter is not null)];
        if (parameters.Length == 0) return found;
        ThingSet all = found.Without(SetOf(parameters));
        foreach (Thing one in parameters)
        {
            ThingSet its = Ask(new Node(NodeKind.Parameter, @in, null, one.Parameter!.Value));
            if (one.Seen is null) all.UnionWith(its);
            else all.UnionWith(its.SelectMany(t => AsSeen(t, one.Seen)));
        }
        return all;
    }

    /// <summary>What an object can be that a call is given.</summary>
    private ThingSet Handed(Instance @in, MemoryCallStep call, int argument) => AsSeen(@in, Things(@in, call.Arguments[0], call.Arguments[argument]), call, call.Arguments[argument]);

    /// <summary>What an object can be where the code hands it on, when it knows something of its class there. A caller does not decide what an object of a class does that is known.</summary>
    private ThingSet AsSeen(Instance @in, ThingSet things, object place, ModelValue value)
    {
        if (!things.Any(static t => t.IsOutside || t.Parameter is not null) || !@in.Summary.Model.Notes!.Seen.TryGetValue((place, value), out (CilType Type, bool IsExactly) seen)) return things;
        CilType type = Put(seen.Type, @in);
        return type.Kind == CilTypeKind.AnyClass ? things : SetOf(things.SelectMany(one => AsSeen(one, (type, seen.IsExactly))));
    }

    private IEnumerable<Thing> AsSeen(Thing one, (CilType Type, bool IsExactly)? seen)
        => seen is not { } its ? [one]
            : one.Parameter is { } index ? [one.Seen is null ? Once((index, its.Type.Text, its.IsExactly), () => new Thing { Parameter = index, Seen = its }) : one]
            : one.IsOutside && its.IsExactly ? [Theirs(its.Type)] : Known(one, its.Type);

    // ---- what stands in objects -----------------------------------------------------------

    private void Read(Instance @in, ModelValue value, int leaf, ThingSet found)
    {
        ThingSet? cells = null, inHands = null;
        foreach (MemoryAccess by in @in.Summary.Model.Notes!.AccessesOf(value))
        {
            CilType? owner = by.Owner is { } type ? Put(type, @in) : null;
            foreach (Thing on in Things(@in, value.Arguments[0], value.Arguments[1]).SelectMany(t => WithType(t, owner is { IsAnyArray: false } ? owner : null)))
            {
                if (!CanBeIn(on, owner)) continue;
                if (on.IsOutside) FromOthers(@in, value, by, Holder.Outside, found, on);
                else if (on.IsUnclear) found.Add(on);
                else if (!on.IsObject)
                {
                    // Nobody reads from null.
                    if (on.Number != 0) found.Add(Lost("what stands at a number"));
                }
                else
                {
                    Holder holder = HolderOf(on);
                    bool isInHands = (inHands ??= Ask(new Node(NodeKind.InHands))).Contains(on);
                    foreach (Thing cell in cells ??= Things(@in, value.Arguments[0], value.Arguments[2]))
                    {
                        // A place that came from somewhere else. The class of the object says which field it is, and an array of structs has all fields of them.
                        foreach (FieldOf? at in by.Field is null ? FieldsIn(on, cell) : [null])
                        {
                            if (on.IsShared) FromOthers(@in, value, by, holder, found, on, at);
                            if (isInHands) FromOthers(@in, value, by, Holder.Outside, found, on, at);
                        }
                        if (CellOf(cell) is not AnyCell and var number)
                        {
                            found.UnionWith(Ask(new Node(NodeKind.Cell, null, on, number, leaf)));
                            found.UnionWith(Ask(new Node(NodeKind.Cell, null, on, AnyCell, leaf)));
                        }
                        else found.UnionWith(Ask(new Node(NodeKind.Cell, null, on, AllCells, leaf)));
                    }
                    if (on.Blank is { } blank) found.Add(blank);
                }
            }
        }
        // What is written to where nobody knows can stand in each of them.
        if (cells is not null) found.UnionWith(Ask(new Node(NodeKind.Everywhere)));
    }

    /// <summary>
    /// Whether an instruction can read from an object, or write to it, when it does that in a field of a type or in an element of an array. Objects of several classes can come to where the code asks for the class of each, and the value has one name
    /// for all of them.
    /// </summary>
    /// <param name="on">The object.</param>
    /// <param name="owner">The type with the field, or any array. Null when nobody knows it.</param>
    private bool CanBeIn(Thing on, CilType? owner)
    {
        if (owner is null || CodeTypes.IsStruct(owner)) return true;
        if (on.IsOutside) return on.Behind is not { IsPlace: false } behind || (owner.IsAnyArray ? behind.IsAnyArray || MemoryTranslator.CanBeInterface(behind) || MayBe(owner, behind) : MayMeet(behind, owner));
        return !on.IsObject || on.Classes.Length == 0 || on.Classes.Any(c => owner.IsAnyArray ? c.Type.IsAnyArray : MayBe(c.Type, owner));
    }

    /// <param name="Assembly">Where the field is declared.</param>
    /// <param name="Field">The field.</param>
    /// <param name="Owner">Its type, with what stands for the type parameters.</param>
    private readonly record struct FieldOf(CodeAssembly Assembly, FieldDefinitionHandle Field, CilType Owner);

    private readonly Dictionary<(string Owner, bool IsStatic, int Cell), FieldOf?> _fields = [];

    /// <summary>Which field of an object stands in a cell, or which static field of a type. Null when its class does not say that, as for an array.</summary>
    private FieldOf? FieldIn(Thing on, Thing cell)
    {
        long number = CellOf(cell);
        if (number == AnyCell || (on.StaticsOf ?? (on.Classes is [var (only, _)] ? only : null)) is not { Kind: CilTypeKind.Named or CilTypeKind.Generic } type) return null;
        (string, bool, int) key = (type.Text, on.IsStatics, (int)number);
        if (!_fields.TryGetValue(key, out FieldOf? known)) _fields.Add(key, known = Find());
        return known;

        FieldOf? Find()
        {
            try
            {
                MemoryLayout layout = on.IsStatics ? _library.MemoryLayouts.OfStatics(type) : _library.MemoryLayouts.OfObject(type);
                CilType owner = type;
                int left = (int)number;
                // A struct in a field has fields again.
                while (true)
                {
                    (CodeAssembly Assembly, FieldDefinitionHandle Field)[] fields = [.. layout.Fields.Where(f => f.Value.Cell <= left && left < f.Value.Cell + f.Value.Layout.Cells.Length).Select(static f => f.Key)];
                    // Two fields can stand in one place.
                    if (fields is not [var one]) return null;
                    MemoryField field = layout.Fields[one];
                    TypeDefinitionHandle home = one.Assembly.Metadata.GetFieldDefinition(one.Field).GetDeclaringType();
                    if (MemoryTranslator.AllAbove(owner, one.Assembly).FirstOrDefault(a => a.Home == (one.Assembly, home)) is not { } declared) return null;
                    if (!field.Layout.IsStruct) return new FieldOf(one.Assembly, one.Field, declared.Type);
                    (layout, owner, left) = (field.Layout, field.Layout.Type, left - field.Cell);
                }
            }
            catch (NotModeledException)
            {
                return null;
            }
        }
    }

    private static Holder HolderOf(Thing on) => on.IsStatics ? Holder.Statics : on.HasOnlyTheirs ? Holder.Outside : on.HoldsTheirs ? Holder.OfOutside : Holder.Code;

    private readonly Dictionary<string, FieldOf?[]> _parts = [];

    /// <summary>The fields of which one can stand in a cell. Null stands for what is no field, or for one that nobody knows.</summary>
    private FieldOf?[] FieldsIn(Thing on, Thing cell) => StructIn(on) is { } type ? PartsOf(type) : [FieldIn(on, cell)];

    /// <summary>The struct that stands in each element of an array.</summary>
    private static CilType? StructIn(Thing array) => array.Classes is [({ Kind: CilTypeKind.Array, Element: { } element }, _)] && CodeTypes.IsStructWithFields(element) ? element : null;

    /// <summary>All fields of a struct in which an object stands, also those of the structs in it. One of them is null when nobody knows them.</summary>
    private FieldOf?[] PartsOf(CilType type)
    {
        if (_parts.TryGetValue(type.Text, out FieldOf?[]? known)) return known;
        var found = new List<FieldOf?>();
        try
        {
            AddPartsOf(_library.MemoryLayouts.Of(type));
        }
        catch (NotModeledException)
        {
            found.Add(null);
        }
        _parts.Add(type.Text, known = [.. found]);
        return known;

        void AddPartsOf(MemoryLayout layout)
        {
            if (layout.IsUnknown) found.Add(null);
            foreach (((CodeAssembly assembly, FieldDefinitionHandle field), MemoryField its) in layout.Fields)
            {
                if (its.Layout.IsStruct) AddPartsOf(its.Layout);
                else if (its.Layout.IsObject) found.Add(new FieldOf(assembly, field, layout.Type));
                else if (its.Layout.IsPlace) found.Add(null);
            }
        }
    }

    /// <summary>What an object can be of which nobody has looked from where it comes, when there are no others behind its type than some classes.</summary>
    private IEnumerable<Thing> WithType(Thing one, CilType? type)
    {
        if (one.Lost is null || type is null || (_library.Origins.ByType(type) ?? ClassesGiven.ByProgram(type)) is not { } answer) return [one];
        IEnumerable<Thing> classes = answer.Classes.Select(c => Elsewhere(c, isByNet: answer.IsByNet, isByType: true));
        return answer.IsOutside ? classes.Prepend(Outside(type)) : classes;
    }

    /// <summary>What an object can be that stands behind a type at a call.</summary>
    private IEnumerable<Thing> Known(Thing one, CilType? type)
        => WithType(one, type).Where(t => t is not { IsOutside: true, Behind: { IsPlace: false } behind } || type is null || MayMeet(behind, type)).SelectMany(t => Known(t is { IsOutside: true } && type is { IsPlace: false } && !CodeTypes.IsOfCallers(type) && (t.Behind is null || CodeTypes.IsOfCallers(t.Behind)) ? Outside(type) : t));

    private bool MayBe(CilType type, CilType above)
    {
        if (!_library.CanStandBehind.TryGetValue(above, out Dictionary<CilType, bool>? all)) _library.CanStandBehind.Add(above, all = new(CodeLibrary.ByHome));
        if (!all.TryGetValue(type, out bool known)) all.Add(type, known = Find());
        return known;

        bool Find()
        {
            try
            {
                return CodeLibrary.IsOne(type, above) || MemoryTranslator.CanBe(type, above);
            }
            catch (NotModeledException)
            {
                return true;
            }
        }
    }

    /// <summary>Whether one object can stand behind two types. None is of two classes of which neither is derived from the other, and no array is of any class but <c>Array</c> and <c>object</c>.</summary>
    private bool MayMeet(CilType one, CilType other)
        => one.IsAnyArray ? MayBe(one, other) : other.IsAnyArray ? MayBe(other, one)
            : MemoryTranslator.CanBeInterface(one) || MemoryTranslator.CanBeInterface(other) || MayBe(one, other) || MayBe(other, one);

    private static long CellOf(Thing number) => number.Number is { } cell and < int.MaxValue ? (long)cell : AnyCell;

    /// <summary>Whose an object is that was there before the method began.</summary>
    private enum Holder
    {
        /// <summary>It came from outside.</summary>
        Outside,

        /// <summary>An object from outside has made it for itself, and for the types that it was given.</summary>
        OfOutside,

        /// <summary>It stands for the static fields of a type.</summary>
        Statics,

        /// <summary>Code that is there has made it. What came into it from a caller was the choice of that code.</summary>
        Code,
    }

    private readonly Dictionary<(Instance In, ModelValue Value, MemoryAccess By, Holder Holder, Thing? On, FieldOf? At), Thing[]> _fromOthers = [];

    /// <summary>The same, which is found out once.</summary>
    private void FromOthers(Instance @in, ModelValue value, MemoryAccess by, Holder holder, ThingSet found, Thing? on = null, FieldOf? at = null)
    {
        if (!_fromOthers.TryGetValue((@in, value, by, holder, on, at), out Thing[]? known))
        {
            var all = new ThingSet(_all);
            FindFromOthers(@in, value, by, holder, all, on, at);
            _fromOthers.Add((@in, value, by, holder, on, at), known = [.. all]);
        }
        found.UnionWith(known);
    }

    /// <summary>What others have put into an object.</summary>
    /// <param name="in">Who reads.</param>
    /// <param name="value">What is read.</param>
    /// <param name="by">What the instruction says that reads it.</param>
    /// <param name="holder">Whose the object is.</param>
    /// <param name="found">Is given what it can be.</param>
    /// <param name="on">The object.</param>
    /// <param name="at">The field, when the code that reads does not name it and the object says which one it is.</param>
    private void FindFromOthers(Instance @in, ModelValue value, MemoryAccess by, Holder holder, ThingSet found, Thing? on, FieldOf? at)
    {
        bool isByNet = on?.IsByNet == true;
        ModelNotes notes = @in.Summary.Model.Notes!;
        bool isField = by.Field is not null;
        (CodeAssembly Assembly, FieldDefinitionHandle Field, CilType Owner) field = by.Field is var (home, handle) ? (home, handle, by.Owner!) : default;
        // The class of an object has no type parameters of this method in it.
        Instance? terms = @in;
        if (!isField && at is { } place && !notes.Classes.ContainsKey(value)) (isField, field, terms) = (true, (place.Assembly, place.Field, place.Owner), null);
        // The type as the code of the field has it.
        CilType? declared = isField ? field.Assembly.Metadata.GetFieldDefinition(field.Field).DecodeSignature(field.Assembly.Types, CilContext.None) : null;
        bool isTheirs = holder is Holder.Outside or Holder.OfOutside;
        CilType? @for = isTheirs ? declared : null;
        if ((by.Classes ?? (notes.Classes.TryGetValue(value, out ImmutableArray<CilType> its) ? its : null)) is { } classes)
        {
            // Who made these is known only when nobody else can have put one of the same class there.
            AddAll(classes, by.Classes is not null ? by.Codes : notes.Codes.GetValueOrDefault(value, []), !isField || _library.ClassesGiven.In(field.Assembly, field.Field, field.Owner.Arguments).IsByNet, false, isField && StandsIn(field, holder, on, terms) is { Lost: null, IsOutside: false } all ? all : ClassesGiven.Answer.None, terms);
            return;
        }
        if (declared is null)
        {
            if (holder == Holder.Outside) found.Add(Outside(by.Type is { } part && !part.Is(PrimitiveTypeCode.Object) ? Put(part, terms) : ElementOf(on)));
            else found.UnionWith(ElementsOf(on));
            return;
        }
        // What stands in a field of a type parameter is what the user of the type has put there. Where anybody chooses the class, they alone have objects of it.
        CilType actual = Put(field.Assembly.Metadata.GetFieldDefinition(field.Field).DecodeSignature(field.Assembly.Types, new CilContext(field.Owner.Arguments, [])), terms);
        if (declared is { Kind: CilTypeKind.Other, Element: null } && (isTheirs || actual.Kind == CilTypeKind.AnyClass))
        {
            found.Add(Outside(actual));
            return;
        }
        string name = NameOf(field.Assembly, field.Field);
        ClassesGiven.Answer answer = StandsIn(field, holder, on, terms);
        // Whoever has made the object could put in it what they like. That some code there makes one with an object of its own does not take the choice from them.
        if (answer.IsChoice && holder == Holder.Outside)
        {
            found.Add(Outside(actual));
            return;
        }
        AddAll(answer.Classes, answer.Codes, answer.IsByNet, answer.IsByType, answer, null);
        if (answer.Lost is { } lost) found.Add(Lost($"{name}, from {lost}"));
        if (answer.IsOutside) found.Add(MakersOf(holder, on).Length > 0 || IsFromTheirs(holder, isByNet, field.Assembly) ? Outside(actual) : Lost($"{name} of an object that other code has made"));

        void AddAll(ImmutableArray<CilType> classes, ImmutableArray<CilMethod> codes, bool areByNet, bool areByType, ClassesGiven.Answer made, Instance? ofClasses)
        {
            FieldOfArray? @from = isField && !areByType ? new FieldOfArray(field.Assembly, field.Field, Put(field.Owner, terms), holder, isByNet || areByNet, MakersOf(holder, on)) : null;
            foreach (CilType type in classes)
            {
                CilType its = Put(type, ofClasses);
                // Where it is known who made the object, it is known as well whether that was code of .NET.
                if (codes.Length == 0 || !CodeTypes.IsDelegate(its)) found.Add(Elsewhere(its, null, @for, (isByNet && MakersOf(holder, on).Length == 0) || areByNet, areByType, @from, areByType ? [] : [.. made.MakersOf(its)]));
                else foreach (CilMethod code in codes) found.Add(Elsewhere(its, Put(code, ofClasses), @for, isByNet || areByNet, areByType));
            }
        }
    }

    /// <summary>The calls that can have made an object, so that only these are asked what they put into it. None when that is not known.</summary>
    private static ClassesGiven.Maker[] MakersOf(Holder holder, Thing? on) => holder is Holder.Code or Holder.OfOutside ? on?.Makers ?? [] : [];

    /// <summary>What stands in a field of an object, in the types of this program.</summary>
    /// <param name="field">The field.</param>
    /// <param name="holder">Whose the object is.</param>
    /// <param name="on">The object.</param>
    /// <param name="terms">The method in whose types the field is named.</param>
    private ClassesGiven.Answer StandsIn((CodeAssembly Assembly, FieldDefinitionHandle Field, CilType Owner) field, Holder holder, Thing? on, Instance? terms)
    {
        if (MakersOf(holder, on) is { Length: > 0 } makers) return ByAll(makers, maker => _library.Origins.In(field.Assembly, field.Field, Put(field.Owner, terms).Arguments, maker));
        ClassesGiven.Answer answer = _library.Origins.In(field.Assembly, field.Field, field.Owner.Arguments);
        return terms is null || terms.Types.Count == 0 ? answer : answer.With(t => Put(t, terms), m => Put(m, terms));
    }

    private static ClassesGiven.Answer ByAll(ClassesGiven.Maker[] makers, Func<ClassesGiven.Maker, ClassesGiven.Answer> ask) => makers.Aggregate(ClassesGiven.Answer.None, (all, one) => all.Or(ask(one), int.MaxValue));

    /// <summary>
    /// Whether what others have put into an object of which nobody knows who made it came from outside. What came into one that code of .NET has made was the choice of the code there, and of any object of a class of .NET other code of .NET can have
    /// got hold.
    /// </summary>
    private static bool IsFromTheirs(Holder holder, bool isByNet, CodeAssembly assembly) => holder != Holder.Code || (!isByNet && !assembly.IsPartOfDotnet);

    /// <summary>The type of the objects that stand in the elements of an array, or at a place. Null when nobody knows, and also for structs, as the objects in them have other types.</summary>
    private static CilType? ElementOf(Thing? of)
        => (of?.Behind ?? (of?.Classes is [var (only, _)] ? only : null)) is { } type && (type.Kind == CilTypeKind.Array || type.IsPlace) && type.Element is { } element && !CodeTypes.IsStructWithFields(element) ? element : null;

    private static string NameOf(CodeAssembly assembly, FieldDefinitionHandle field)
    {
        FieldDefinition its = assembly.Metadata.GetFieldDefinition(field);
        return $"{assembly.NameOf(its.GetDeclaringType())}.{assembly.Metadata.GetString(its.Name)}";
    }

    /// <summary>What others have put into the elements of an array.</summary>
    private IEnumerable<Thing> ElementsOf(Thing? array)
    {
        if (array is { Classes: [({ Kind: CilTypeKind.Array, Element: { } element }, _)] })
        {
            if (element.Kind == CilTypeKind.AnyClass) return [s_outside];
            if (element.Kind == CilTypeKind.Primitive && CodeTypes.IsStruct(element)) return [];
            FieldOfArray? field = array.StoodIn;
            ClassesGiven.Answer? answer = field is null ? _library.Origins.ByType(element)
                : field.Makers.Length > 0 ? ByAll(field.Makers, maker => _library.Origins.InElementsOf(field.Assembly, field.Field, field.Owner.Arguments, maker)) : _library.Origins.InElementsOf(field.Assembly, field.Field, field.Owner.Arguments);
            if (answer is { IsChoice: true } && field is { Holder: Holder.Outside }) return [Outside(element)];
            if (answer is { Lost: null } && (!answer.IsOutside || field is null || field.Makers.Length > 0 || IsFromTheirs(field.Holder, field.IsByNet, field.Assembly)))
                return [.. answer.Classes.SelectMany(c => (answer.Codes.Length == 0 || !CodeTypes.IsDelegate(c) ? [null] : answer.Codes.Select(static m => (CilMethod?)m)).Select(m => Elsewhere(c, m, isByNet: answer.IsByNet, isByType: answer.IsByType))), .. answer.IsOutside ? [Outside(element)] : Array.Empty<Thing>()];
            if (field is not null) return [Lost($"the elements of {NameOf(field.Assembly, field.Field)}{(answer?.Lost is { } lost ? $", from {lost}" : " of an object that other code has made")}")];
        }
        return [Lost($"what stands in an object{(array is { Classes: [(var type, _)] } ? $" of {type.Text}" : "")} that other code has made")];
    }

    /// <summary>Whether a type is made of type parameters and of types without type arguments of which there are no classes below, as <c>Entry&lt;TKey, int&gt;[]</c>.</summary>
    private static bool IsOfParameters(CilType type) => type switch
    {
        { Kind: CilTypeKind.Array, Element: { } element } => element is { Kind: CilTypeKind.Other, Element: null } || IsOfParameters(element),
        { Kind: CilTypeKind.Generic } => type.Arguments.All(static a => a is { Kind: CilTypeKind.Other, Element: null } || (a.Kind == CilTypeKind.Primitive && !a.Is(PrimitiveTypeCode.Object)) || IsOfParameters(a)),
        _ => false,
    };

    /// <summary>Whether all that stands in an object or a struct is numbers and what is of the types that stand for its type parameters.</summary>
    private static bool HasOnlyParameters(CilType type)
    {
        if (type.Kind == CilTypeKind.Array) return IsOnly(type.Element!);
        if (type.Kind != CilTypeKind.Generic) return false;
        (CodeAssembly assembly, TypeDefinitionHandle handle) = type.Element!.Assembly!.Resolve(type.Element.Handle);
        TypeDefinition definition = assembly.Metadata.GetTypeDefinition(handle);
        // What is above a class has fields as well.
        if (!CodeTypes.IsStruct(assembly, handle) && CodeTypes.BaseOf(assembly, definition) != "System.Object") return false;
        return definition.GetFields().Select(assembly.Metadata.GetFieldDefinition).Where(static f => (f.Attributes & FieldAttributes.Static) == 0).All(f => IsOnly(f.DecodeSignature(assembly.Types, CilContext.None)));

        static bool IsOnly(CilType one) => one is { Kind: CilTypeKind.Other, Element: null } || (one.Kind == CilTypeKind.Primitive && CodeTypes.IsStruct(one)) || (one.Kind == CilTypeKind.Generic && CodeTypes.IsStruct(one) && HasOnlyParameters(one));
    }

    private void Put(IEnumerable<Thing> targets, IReadOnlyCollection<Thing> cells, int leaf, params IEnumerable<Thing> things)
    {
        ThingSet all = things as ThingSet ?? SetOf(things);
        bool isGiven = false;
        foreach (Thing target in targets)
        {
            isGiven |= target.IsOutside || target.IsShared;
            if (!target.IsObject) continue;
            foreach (Thing cell in cells) Add(new Node(NodeKind.Cell, null, target, CellOf(cell), leaf), all);
            Add(new Node(NodeKind.Cell, null, target, AllCells, leaf), all);
        }
        if (isGiven) Add(new Node(NodeKind.Given), all.And(_objects));
    }

    private static bool IsNumber(ModelValue value) => value.Operation is ModelOperation.Literal or ModelOperation.CellNumber;

    /// <summary>The objects to which a change can write.</summary>
    private ThingSet Into(Instance @in, ModelValue change)
    {
        CilType?[] owners = [.. @in.Summary.Model.Notes!.AccessesOf(change).Select(b => b.Owner is { } type ? Put(type, @in) : null)];
        return SetOf(Things(@in, change.Arguments[0], change.Arguments[1]).Where(t => Array.Exists(owners, o => CanBeIn(t, o))));
    }

    private void Change(Instance @in, ModelValue change)
    {
        string name = ModelSummary.NameOf(change);
        switch (name)
        {
            case "writeObject" or "learnObject":
                Put(Into(@in, change), Things(@in, change.Arguments[0], change.Arguments[2]), 0, AsSeen(@in, Things(@in, change.Arguments[0], change.Arguments[3]), change, change.Arguments[3]));
                return;
            case "writePlace":
                for (int leaf = 0; leaf < 3; leaf++) Put(Into(@in, change), Things(@in, change.Arguments[0], change.Arguments[2]), leaf, Things(@in, change.Arguments[0], change.Arguments[3], leaf));
                return;
            case "copyCells":
            {
                ThingSet from = Things(@in, change.Arguments[0], change.Arguments[3]), to = Things(@in, change.Arguments[0], change.Arguments[1]);
                for (int leaf = 0; leaf < 3; leaf++)
                {
                    var found = new ThingSet(_all);
                    foreach (Thing on in from)
                    {
                        // What an array from outside has in it, others have put there.
                        if (on.IsOutside) found.Add(Outside(ElementOf(on)));
                        else if (on.IsUnclear) found.Add(on);
                        else if (!on.IsObject)
                        {
                            if (on.Number != 0) found.Add(Lost("what stands at a number"));
                        }
                        else
                        {
                            found.UnionWith(Ask(new Node(NodeKind.Cell, null, on, AllCells, leaf)));
                            if (on.Blank is { } blank) found.Add(blank);
                            if (on.IsShared && StructIn(on) is { } type) foreach (FieldOf? part in PartsOf(type)) FromOthers(@in, change, MemoryAccess.Unknown, HolderOf(on), found, on, part);
                            else if (on.IsShared) found.UnionWith(ElementsOf(on));
                            if (Ask(new Node(NodeKind.InHands)).Contains(on)) found.Add(Outside(ElementOf(on)));
                        }
                    }
                    Put(to, [s_anyNumber], leaf, found);
                }
                return;
            }
            case "addCallList":
                Put([MadeBy(@in, change)], [s_anyNumber], 0, Things(@in, change.Arguments[0], change.Arguments[1]));
                return;
            case "addDelegate":
                Put(Made(@in, change), [NumberOf(0)], 0, Things(@in, change.Arguments[0], change.Arguments[2]));
                return;
            case "forgetCells" or "forgetKept" or "forgetSome" or "overlaidCells":
            {
                Thing[] what = [Lost(name switch { "forgetKept" => "what stands in an array of the pool", "overlaidCells" => "what a struct has after a copy partly over itself", "forgetSome" => "what the system has written into a struct", _ => "what .NET has written into an object" })];
                bool isFew = name == "forgetCells" && IsNumber(change.Arguments[2]) && IsNumber(change.Arguments[3]) && change.Arguments[3].Literal <= MostNumbers;
                Thing[] cells = isFew ? [.. Enumerable.Range(0, (int)change.Arguments[3].Literal).Select(i => NumberOf((ulong)change.Arguments[2].Literal + (ulong)i))] : [s_anyNumber];
                for (int leaf = 0; leaf < 3; leaf++) Put(Things(@in, change.Arguments[0], change.Arguments[1]), cells, leaf, what);
                return;
            }
            default:
                Add(new Node(NodeKind.Everywhere), [Lost($"what {name} writes")]);
                return;
        }
    }

    // ---- calls ----------------------------------------------------------------------------

    private void Call(Instance @in, MemoryCallStep call)
    {
        if (call.Unknown is not null)
        {
            Answerers by = Receivers(@in, call);
            Thing[] others = [.. by.Names.Select(Named), .. by.Other is { } other ? [Lost(other)] : Array.Empty<Thing>()];
            Add(new Node(NodeKind.Runs, @in, call), by.IsOutside ? [Outside(Put(call.Method.Signature.ReturnType, @in)), .. others] : others);
            if (call.KeepsAll) return;
            foreach (ModelValue argument in call.Arguments.Where(static a => a.Type == ModelType.Bits64))
            {
                Thing[] objects = [.. Things(@in, call.Arguments[0], argument).Where(static t => t.IsObject)];
                if (by.IsOutside) Add(new Node(NodeKind.Given), objects);
                for (int leaf = 0; leaf < 3; leaf++) Put(objects, [s_anyNumber], leaf, others);
            }
            foreach (Way way in Ways(@in, call))
                for (int i = way.First; i < way.Called.Summary.Model.Parameters.Count; i++)
                    if (way.Called.Summary.Model.Parameters[i].Type == ModelType.Bits64) Add(new Node(NodeKind.Parameter, way.Called, null, i), Given(@in, call, way, i));
            return;
        }
        int self = 1 + call.Types.Count;
        ThingSet? on = null;
        if (call.ForClass is { } only)
        {
            CilType type = Put(only, @in);
            on = SetOf(Things(@in, call.Arguments[0], call.Arguments[self]).Where(t => t.IsOutside && t.Behind is { IsPlace: false } behind ? AnyClass.MayBeOne(type, behind) || MayBe(type, behind) : t.IsUnclear || (t.IsObject && (t.Classes.Length == 0 || t.Classes.Any(c => AnyClass.MayBeOne(c.Type, type) || (c.Type.IsAnyArray && type.IsAnyArray))))));
            // No object of this class has come here yet. What stands behind another type can be none.
            if (on.IsEmpty) return;
        }
        // A delegate runs the method only when it has come to this place.
        if (call.ForCode is { } code && @in.Summary.OpenAt(call.Origin) is { Count: > 0 } open
            && Put(code, @in) is var its && !open.Any(o => !o.Asked!.Codes.Contains(code) || Things(@in, o.Arguments[0], o.Arguments[1 + o.Types.Count]).Any(t => t.IsUnclear || (t.IsObject && (t.Classes.Length == 0 || t.Classes.Any(c => c.Runs is null || c.Runs.Equals(its))))))) return;
        Instance called = Called(@in, call);
        for (int i = 1; i < call.Arguments.Count; i++)
            if (call.Arguments[i].Type == ModelType.Bits64) Add(new Node(NodeKind.Parameter, called, null, i), i == self && on is not null ? on : Handed(@in, call, i));
    }

    /// <summary>Whether it is <c>new T()</c>, where whoever calls the method chooses the class.</summary>
    private static bool IsNewOfAny(Instance @in, MemoryCallStep call)
        => call is { Method: { Name: "CreateInstance", TypeName: "System.Activator", TypeArguments.Count: 1, Signature.ParameterTypes.Length: 0 }, Types: [var type] } && Put(type, @in).Kind == CilTypeKind.AnyClass;

    /// <summary>Whose code an unknown call can run.</summary>
    /// <param name="IsOutside">Whether code from outside can run.</param>
    /// <param name="Names">The calls that are named after a method and decide it: the call itself, or those that gave it its object.</param>
    /// <param name="Other">What else can run that the model does not say.</param>
    private readonly record struct Answerers(bool IsOutside, IReadOnlyCollection<string> Names, string? Other);

    /// <summary>The name of a call that is named after a method, or that runs the one that a class has.</summary>
    private static string NameOf(MemoryCallStep call, CilType? of = null)
        => of is not null ? $"{of.Text}.{call.Method.Name}{NotThere}" : call.Method.Assembly.IsMissing ? call.Unknown + NotThere : call.Unknown!;

    private const string CultureOfUser = "System.Globalization.CultureInfo.get_CurrentCulture";

    /// <summary>What the name of a method ends with that is in a library whose file is not there.</summary>
    public const string NotThere = ", whose file is not there";

    /// <summary>Goes through the objects that come to an unknown call.</summary>
    private Answerers Receivers(Instance @in, MemoryCallStep call)
    {
        if (call.IsRest) return new Answerers(false, [], call.Unknown);
        if (IsNewOfAny(@in, call)) return new Answerers(true, [], null);
        if (call is { Asked: null, IsByAddress: false, DecidedBy: null }) return new Answerers(false, [NameOf(call)], null);
        bool isOutside = false;
        string? other = null;
        var names = new SortedSet<string>(StringComparer.Ordinal);
        if (call.DecidedBy is { } by)
        {
            foreach (Thing one in by.SelectMany(b => Handed(@in, call, b.Argument).SelectMany(t => Known(t, b.Type is null ? null : Put(b.Type, @in)))))
            {
                if (!IsOfClasses(one)) continue;
                foreach ((CilType type, _) in one.Classes)
                {
                    if (MissingLibrary.Has(type)) names.Add(type.Text + NotThere);
                    // The model does not ask for a class there. These have only what .NET writes numbers and dates with, and nothing of their own runs.
                    else if (!MemoryTranslator.IsFormatOfNet(type)) Note($"an object of {type.Text}");
                }
            }
            return new Answerers(isOutside, names, other);
        }
        if (call.Asked is { } of && call.Method.IsStatic)
        {
            CilType type = Put(of.Type, @in);
            if (MissingLibrary.Has(type)) return new Answerers(false, [NameOf(call, type)], null);
            return type.Kind == CilTypeKind.AnyClass ? new Answerers(true, [], null) : new Answerers(false, [], $"what {type.Text} has for {call.Method.Display}");
        }
        foreach (Thing one in Things(@in, call.Arguments[0], call.IsByAddress ? call.Arguments[^1] : call.Arguments[1 + call.Types.Count]).SelectMany(t => Known(t, call.Asked is { } behind ? Put(behind.Type, @in) : null)))
        {
            if (!IsOfClasses(one)) continue;
            if (call.Asked is not { } asked) Note("code at an address");
            else
            {
                foreach ((CilType type, CilMethod? runs) in one.Classes)
                {
                    if (!MayBe(type, Put(asked.Type, @in))) continue;
                    if (IsAsked(@in, asked, type, runs) || (_isCloser && Next(@in, call, call.Method, type, runs) is { HasModel: true })) continue;
                    if (CodeTypes.IsDelegate(type))
                    {
                        Note(runs is null ? $"a {type.Text} of a method that nobody knows" : $"a {type.Text} that runs {runs.Display}");
                    }
                    else if (MissingLibrary.Has(type)) names.Add(NameOf(call, type));
                    else Note($"an object of {type.Text}");
                }
            }
        }
        return new Answerers(isOutside, names, other);

        // Whether its class says who decides. Of any other one it is kept who does.
        bool IsOfClasses(Thing one)
        {
            if (one.IsOutside) isOutside = true;
            else if (one.Named is { } name) names.Add(name);
            else if (one.Lost is { } lost) Note(lost);
            else if (!one.IsObject)
            {
                if (one.Number != 0) Note("a number in the place of an object");
            }
            else if (one.Classes.Length == 0) Note("an object without a class");
            else return true;
            return false;
        }

        void Note(string what)
        {
            if (other is null || string.CompareOrdinal(what, other) < 0) other = what;
        }
    }

    private OpenCall Judged(Instance @in, MemoryCallStep call)
    {
        Answerers by = Receivers(@in, call);
        return new OpenCall(call, by.Other is not null ? Decider.Code : by.Names.Count > 0 ? Decider.Name : by.IsOutside ? Decider.Caller : Decider.Nobody, by.Other) { Names = [.. by.Names] };
    }

    // ---- what a closer model could ask for ------------------------------------------------

    /// <summary>More classes than this are not asked for at one call.</summary>
    private const int MostComers = 16;

    /// <summary>What a closer model asks for at a call, for an object that comes there.</summary>
    /// <param name="Class">The class of the object as the code of the method has it. Null for a delegate.</param>
    /// <param name="Code">For a delegate, the method that it calls.</param>
    /// <param name="Method">The method that the object has.</param>
    /// <param name="Runs">The method with a model that runs then, and what stands for its type parameters.</param>
    /// <param name="Types">These.</param>
    /// <param name="HasModel">Whether it has one.</param>
    private sealed record Question(CilType? Class, CilMethod? Code, CilMethod Method, CilMethod Runs, IReadOnlyList<CilType> Types, bool HasModel);

    /// <summary>A method that an unknown call runs for some of the objects that come there.</summary>
    /// <param name="Called">The method.</param>
    /// <param name="On">What it is given as <c>this</c>, or as the first argument that a delegate has itself.</param>
    /// <param name="First">Which of its parameters this is, if it has one.</param>
    /// <param name="Leaves">How many parameters stand for it. A struct in an object is given as a place there.</param>
    private sealed record Way(Instance Called, IReadOnlyCollection<Thing> On, int First, int Leaves);

    private static bool CanBeAsked(Instance @in, MemoryCallStep call) => call is { Unknown: not null, Asked: not null, IsRest: false, IsByAddress: false, Method.IsStatic: false } && !IsNewOfAny(@in, call);

    private static bool IsAsked(Instance @in, AskedFor asked, CilType type, CilMethod? runs)
        // Who asks for an array asks for any one.
        => type.IsAnyArray ? asked.Classes.Any(static c => c.IsAnyArray)
            : CodeTypes.IsDelegate(type) ? runs is not null && asked.Codes.Any(c => Put(c, @in).Equals(runs)) : asked.Classes.Any(c => CodeLibrary.IsOne(Put(c, @in), type));

    private readonly Dictionary<(Instance In, object At, string Type, CilMethod? Runs), Question?> _next = [];

    /// <summary>What a closer model asks for when an object of a class comes to a call, or to where a delegate is made of it. Null when it cannot.</summary>
    private Question? Next(Instance @in, object at, CilMethod called, CilType type, CilMethod? runs)
    {
        if (at is MemoryCallStep call && !CanBeAsked(@in, call)) return null;
        (Instance, object, string, CilMethod?) key = (@in, at, type.Text, runs);
        if (!_next.TryGetValue(key, out Question? known)) _next.Add(key, known = Find());
        return known;

        Question? Find()
        {
            CilType? one = null;
            CilMethod? code = null, its;
            if (CodeTypes.IsDelegate(type)) its = code = runs is null ? null : InTermsOf(runs, @in);
            else its = (one = InTermsOf(type, @in)) is not null && MemoryCode.AsSeenBy(called, one) is { } seen ? MemoryCode.RunBy(seen, one) : null;
            if (its is null) return null;
            try
            {
                (CilMethod shared, IReadOnlyList<CilType> types) = AnyClass.Shared(its);
                return new Question(one, code, its, shared, types, CodeModels.WhyNotInMemory(shared) is null);
            }
            catch (NotModeledException)
            {
                return null;
            }
        }
    }

    /// <summary>What an unknown call runs for those objects for which a closer model asks.</summary>
    private List<Way> Ways(Instance @in, MemoryCallStep call)
    {
        var found = new List<Way>();
        if (!_isCloser || !CanBeAsked(@in, call)) return found;
        int count = call.Arguments.Count - 2 - call.Types.Count;
        foreach ((Thing one, CilType type, CilMethod? runs) in Coming(@in, call))
        {
            if (IsAsked(@in, call.Asked!, type, runs) || Next(@in, call, call.Method, type, runs) is not { HasModel: true } next) continue;
            Instance called = Called(@in, next.Runs, next.Types);
            int first = 1 + next.Types.Count, leaves = called.Summary.Model.Parameters.Count - first - count;
            if (leaves < 0) continue;
            IReadOnlyCollection<Thing> on = [one];
            if (next.Code is not null) on = [.. Ask(new Node(NodeKind.Cell, null, one, 0)), .. one.IsShared ? [Lost("what a delegate has that other code has made")] : Array.Empty<Thing>()];
            found.Add(new Way(called, on, first, leaves));
        }
        return found;
    }

    /// <summary>What such a method is given for a parameter.</summary>
    private IEnumerable<Thing> Given(Instance @in, MemoryCallStep call, Way way, int parameter)
    {
        int at = parameter - way.First;
        return at < 0 ? [] : at >= way.Leaves ? Handed(@in, call, 2 + call.Types.Count + at - way.Leaves) : at == 0 ? way.On : [NumberOf(0)];
    }

    /// <summary>The objects that come to a call, each with what it can be.</summary>
    private IEnumerable<(Thing One, CilType Type, CilMethod? Runs)> Coming(Instance @in, MemoryCallStep call)
    {
        CilType behind = Put(call.Asked!.Type, @in);
        return Things(@in, call.Arguments[0], call.Arguments[1 + call.Types.Count]).SelectMany(t => Known(t, behind)).Where(static t => t.IsObject).SelectMany(static t => t.Classes.Select(c => (t, c.Type, c.Runs))).Where(c => MayBe(c.Type, behind));
    }

    /// <summary>What comes to those calls to which at least one object comes that the model does not ask for, and of which it could say what runs. And the same for where delegates are made.</summary>
    private Dictionary<Arrivals.Call, Arrivals.Comers> Arriving()
    {
        var found = new Dictionary<Arrivals.Call, Arrivals.Comers>();
        foreach (Instance @in in _instances.Values.ToArray())
        {
            foreach (MemoryCallStep call in @in.Summary.Calls) if (CanBeAsked(@in, call)) Note(@in, call, call.Method, call.Origin, call.Asked, Coming(@in, call).Select(static c => (c.Type, c.Runs)));
            foreach (ModelValue change in @in.Summary.Changes)
                if (VirtualAt(@in, change) is { } code) Note(@in, change, code.Method, code.Origin, code.Asked, Holding(@in, change, code).Where(static o => o.Type is not null).Select(static o => (o.Type!, (CilMethod?)null)));
        }
        return found;

        void Note(Instance @in, object at, CilMethod called, CodeOrigin origin, AskedFor? asked, IEnumerable<(CilType Type, CilMethod? Runs)> coming)
        {
            (CilType Type, CilMethod? Runs)[] all = [.. coming.Distinct()];
            if (all.Length is 0 or > MostComers) return;
            CilMethod method = @in.Summary.Model.Method;
            var here = new Arrivals.Call(method.With(null), origin);
            Arrivals.Comers? before = method.Arrivals?.At(here.Method, here.Origin);
            Arrivals.Comers comers = Arrivals.Comers.None;
            bool isNew = false;
            foreach ((CilType type, CilMethod? runs) in all)
            {
                if (Next(@in, at, called, type, runs) is not { } next) continue;
                comers = comers.Or(new Arrivals.Comers(next.Class is { } one ? [one] : [], next.Code is { } code ? [code] : [], [next.Runs]));
                isNew |= !(asked is not null && IsAsked(@in, asked, type, runs)) && !(next.Class is { } its ? before?.Classes.Contains(its, CodeLibrary.ByHome) == true : before?.Codes.Contains(next.Code!) == true);
            }
            if (isNew) found[here] = found.TryGetValue(here, out Arrivals.Comers? others) ? others.Or(comers) : comers;
        }
    }

    /// <summary>A type as the code of a method has it, where a type parameter stands for the one with which it was called. Null when the method has no name for it.</summary>
    private CilType? InTermsOf(CilType type, Instance @in)
    {
        CilMethod method = @in.Summary.Model.Method;
        CilType[] names = [.. AnyClass.ParametersOf(method.With(null)).Concat(NamesOfUserIn(method))];
        CilType its = Named(type, isInside: false);
        return AnyClass.ParametersOf([its]).TrueForAll(p => names.Any(n => n.Text == p.Text)) ? its : null;

        CilType Named(CilType one, bool isInside)
        {
            if (isInside) foreach (CilType name in names) if (@in.Types.TryGetValue(name.Text, out CilType? stands) && CodeLibrary.IsOne(stands, one)) return name;
            return one switch
            {
                { Kind: CilTypeKind.Array, Element: { } element } => @in.Summary.Model.Method.Assembly.Types.GetSZArrayType(Named(element, true)),
                { Kind: CilTypeKind.Generic, Element: { } declared } => @in.Summary.Model.Method.Assembly.Types.GetGenericInstantiation(declared, [.. one.Arguments.Select(a => Named(a, true))]),
                _ => one,
            };
        }
    }

    private CilMethod? InTermsOf(CilMethod method, Instance @in)
    {
        CilType?[] ofType = [.. method.Context.OfType.Select(t => InTermsOf(@in.Summary.Model.Method.Assembly.Types.GetSZArrayType(t), @in)?.Element)], ofMethod = [.. method.Context.OfMethod.Select(t => InTermsOf(@in.Summary.Model.Method.Assembly.Types.GetSZArrayType(t), @in)?.Element)];
        return ofType.Contains(null) || ofMethod.Contains(null) ? null : new CilMethod(method.Assembly, method.Handle, new CilContext([.. ofType.Select(static t => t!)], [.. ofMethod.Select(static t => t!)]));
    }
}
