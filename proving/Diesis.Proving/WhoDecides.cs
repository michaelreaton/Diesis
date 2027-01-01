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

    /// <summary>It is a certain method, and the call is named after it, or the object comes from such a call. Whether that one only looks at the surroundings of the program, as at a clock, is not asked here.</summary>
    Name,
}

/// <param name="Call">A call in a method, or in one that it calls.</param>
/// <param name="Who">Who decides what it does.</param>
/// <param name="Why">For <see cref="Decider.Code"/>, what the model does not see.</param>
internal sealed record OpenCall(MemoryCallStep Call, Decider Who, string? Why)
{
    /// <summary>For <see cref="Decider.Name"/>, the names of the calls after which it is named or that gave it its object.</summary>
    public IReadOnlyList<string> Names { get; init; } = [];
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
        /// <summary>Whether it is an object that came from outside, or anything that is in one.</summary>
        public bool IsOutside { get; init; }

        /// <summary>For an object of which nobody has looked from where it comes, or what it is, the reason.</summary>
        public string? Lost { get; init; }

        /// <summary>For what a call gave that is named after a method, or what it has written somewhere, the name.</summary>
        public string? Named { get; init; }

        /// <summary>A number, as that of a cell.</summary>
        public ulong? Number { get; init; }

        /// <summary>The object that the method was given for a parameter, whoever calls it.</summary>
        public int? Parameter { get; init; }

        /// <summary>For an object that is made in one place of the code, its class, and for a delegate the method that it calls.</summary>
        public (CilType Type, CilMethod? Runs)[] Classes { get; init; } = [];

        /// <summary>Whether it is an object. Any other thing is none of these.</summary>
        public bool IsObject { get; init; }

        /// <summary>Whether it was there before the method began. Others can have written to it.</summary>
        public bool IsShared { get; init; }

        /// <summary>Whether it stands for the static fields of a type.</summary>
        public bool IsStatics { get; init; }

        /// <summary>
        /// For an object that an object from outside has made for itself, whether all its type arguments are those that this one was given, as the array in a <c>List&lt;T&gt;</c>. What is in it of such a type came from whoever chose them.
        /// </summary>
        public bool HoldsTheirs { get; init; }

        /// <summary>For such an object, whether there is nothing else in it than numbers and what is of these types.</summary>
        public bool HasOnlyTheirs { get; init; }

        /// <summary>Whether code of .NET has made it, which has put into it what it wanted.</summary>
        public bool IsByNet { get; init; }

        /// <summary>What nobody knows of its fields: what .NET itself has put there.</summary>
        public Thing? Blank { get; init; }

        /// <summary>Whether it can be an object of any class, as far as this looks at it.</summary>
        public bool IsUnclear => IsOutside || Lost is not null || Named is not null;
    }

    private static readonly Thing s_outside = new() { IsOutside = true }, s_anyNumber = new();

    private readonly Dictionary<object, Thing> _things = [];

    private Thing NumberOf(ulong number) => Once(number, () => new Thing { Number = number });

    private Thing Parameter(int index) => Once(index, () => new Thing { Parameter = index });

    private Thing Lost(string why) => Once(why, () => new Thing { Lost = why });

    private Thing Named(string name) => Once(("named", name), () => new Thing { Named = name });

    private Thing Once(object key, Func<Thing> make)
    {
        if (!_things.TryGetValue(key, out Thing? known)) _things.Add(key, known = make());
        return known;
    }

    /// <summary>An object of a class that other code has made.</summary>
    /// <param name="type">The class.</param>
    /// <param name="runs">For a delegate, the method that it calls.</param>
    /// <param name="for">When it stands in a field of an object from outside, or of one that holds what is theirs, the type of the field as the code has it.</param>
    /// <param name="isByNet">Whether code of .NET has made it.</param>
    private Thing Elsewhere(CilType type, CilMethod? runs = null, CilType? @for = null, bool isByNet = false)
    {
        bool isTheirs = @for is not null && IsOfParameters(@for) && @for.Kind == type.Kind && (type.Kind == CilTypeKind.Array || @for.Element?.Text == type.Element?.Text), isOnly = isTheirs && HasOnlyParameters(@for!);
        return Once(("elsewhere", type.Text, runs, isTheirs, isOnly, isByNet), () => new Thing { IsObject = true, IsShared = true, Classes = [(type, runs)], HoldsTheirs = isTheirs, HasOnlyTheirs = isOnly, IsByNet = isByNet });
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

    private sealed class Place
    {
        public HashSet<Thing> Things { get; } = [];

        public HashSet<Node> AskedBy { get; } = [];

        public bool IsWaiting { get; set; }
    }

    private readonly Dictionary<Node, Place> _places = [];
    private readonly Queue<Node> _waiting = [];
    private Node? _now;

    private Place PlaceOf(Node node)
    {
        if (_places.TryGetValue(node, out Place? place)) return place;
        _places.Add(node, place = new Place());
        if (node.Kind is not (NodeKind.Parameter or NodeKind.Cell or NodeKind.Everywhere or NodeKind.Given or NodeKind.Runs)) Wait(node, place);
        return place;
    }

    private void Wait(Node node, Place place)
    {
        if (place.IsWaiting) return;
        place.IsWaiting = true;
        _waiting.Enqueue(node);
    }

    /// <summary>What is in a place by now. Who asks is asked again when more comes.</summary>
    private HashSet<Thing> Ask(Node node)
    {
        Place place = PlaceOf(node);
        if (_now is { } now) place.AskedBy.Add(now);
        return place.Things;
    }

    private void Add(Node node, IEnumerable<Thing> things)
    {
        Place place = PlaceOf(node);
        bool isMore = false;
        foreach (Thing one in things) if (!(one.Number is not null && place.Things.Contains(s_anyNumber))) isMore |= place.Things.Add(one);
        if (!isMore) return;
        if (place.Things.Count > MostNumbers && place.Things.Count(static t => t.Number is not null) > MostNumbers)
        {
            place.Things.RemoveWhere(static t => t.Number is not null);
            place.Things.Add(s_anyNumber);
        }
        foreach (Node one in place.AskedBy) Wait(one, _places[one]);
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

    private WhoDecides(CodeLibrary library) => _library = library;

    /// <summary>The unknown calls of a method and of all that it calls, with who decides them.</summary>
    /// <exception cref="NotModeledException">The method has no model.</exception>
    public static IReadOnlyList<OpenCall> Of(CilMethod method)
    {
        CilMethod[] all = [.. CodeModels.InMemoryWithCallees(method).SelectMany(static g => g)];
        MemoryCallStep[] open = [.. all.SelectMany(static m => CodeModels.InMemoryCallsOf(CodeModels.InMemoryOf(m))).Where(static c => c.Unknown is not null)];
        if (open.Length == 0) return [];
        var one = new WhoDecides(method.Assembly.Library);
        return one.Follow(method, open);
    }

    private OpenCall[] Follow(CilMethod method, MemoryCallStep[] open)
    {
        Instance first = Reached(method, []);
        // The names of its types stand for themselves.
        for (int i = 0; i < first.Summary.Model.Parameters.Count; i++) if (first.Summary.Model.Parameters[i].Type == ModelType.Bits64) Add(new Node(NodeKind.Parameter, first, null, i), [s_outside]);
        int rounds = 0;
        while (_waiting.TryDequeue(out Node node))
        {
            if (++rounds > MostRounds) return [.. open.Select(static c => new OpenCall(c, Decider.Code, "more than is followed"))];
            _places[node].IsWaiting = false;
            _now = node;
            Look(node);
        }
        _now = null;
        var found = new Dictionary<MemoryCallStep, OpenCall>();
        foreach (Instance one in _instances.Values)
        {
            foreach (MemoryCallStep call in one.Summary.Calls)
            {
                if (call.Unknown is null) continue;
                OpenCall its = Judged(one, call);
                // Called with other types, it can be somebody else. What the code shows counts more than what the caller decides.
                found[call] = !found.TryGetValue(call, out OpenCall? before) ? its : (its.Who > before.Who ? its : before) with { Names = [.. before.Names.Union(its.Names)] };
            }
        }
        return [.. open.Select(c => found.GetValueOrDefault(c) ?? new OpenCall(c, Decider.Nobody, null))];
    }

    private Instance Reached(CilMethod method, Dictionary<string, CilType> types)
    {
        (CilMethod, string) key = (method, string.Join("; ", types.OrderBy(static t => t.Key, StringComparer.Ordinal).Select(static t => $"{t.Key} = {t.Value.Text}")));
        if (_instances.TryGetValue(key, out Instance? known)) return known;
        if (!_library.Summaries.TryGetValue(method, out ModelSummary? summary)) _library.Summaries.Add(method, summary = new ModelSummary(CodeModels.InMemoryOf(method)));
        _instances.Add(key, known = new Instance(summary, types));
        foreach (ModelValue change in summary.Changes) PlaceOf(new Node(NodeKind.Change, known, change));
        foreach (MemoryCallStep call in summary.Calls) PlaceOf(new Node(NodeKind.Call, known, call));
        return known;
    }

    private Instance Called(Instance by, MemoryCallStep call)
    {
        var types = new Dictionary<string, CilType>();
        IReadOnlyList<CilType> parameters = AnyClass.ParametersOf(call.Method);
        for (int i = 0; i < call.Types.Count && i < parameters.Count; i++)
            if (Put(call.Types[i], by) is { Text.Length: <= LongestType } type) types.Add(parameters[i].Text, type);
        return Reached(call.Method, types);
    }

    /// <summary>A type with what stands for the type parameters of a method.</summary>
    private static CilType Put(CilType type, Instance @in)
    {
        if (@in.Types.Count == 0 || !AnyClass.IsIn(type)) return type;
        return type switch
        {
            { Kind: CilTypeKind.AnyClass } => @in.Types.GetValueOrDefault(type.Text, type),
            { Kind: CilTypeKind.Array, Element: { } element } => @in.Summary.Model.Method.Assembly.Types.GetSZArrayType(Put(element, @in)),
            { Kind: CilTypeKind.Generic, Element: { } declared } => @in.Summary.Model.Method.Assembly.Types.GetGenericInstantiation(declared, [.. type.Arguments.Select(a => Put(a, @in))]),
            _ => type,
        };
    }

    // ---- one place after the other --------------------------------------------------------

    private void Look(Node node)
    {
        var found = new HashSet<Thing>();
        switch (node.Kind)
        {
            case NodeKind.Value:
                LookAtValue(node.In!, (ModelValue)node.Of!, node.Leaf, found);
                break;
            case NodeKind.Returned:
                foreach (ModelValue value in node.In!.Summary.Returned) Collect(node.In, value, node.Leaf, found);
                break;
            case NodeKind.Thrown:
                foreach (ModelValue value in node.In!.Summary.Thrown) Collect(node.In, value, 0, found);
                break;
            case NodeKind.InHands:
                found.UnionWith(Ask(new Node(NodeKind.Given)));
                foreach (Thing one in Ask(node).ToArray()) for (int leaf = 0; leaf < 3; leaf++) found.UnionWith(Ask(new Node(NodeKind.Cell, null, one, AllCells, leaf)).Where(static t => t.IsObject));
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

    private void LookAtValue(Instance @in, ModelValue value, int leaf, HashSet<Thing> found)
    {
        ModelSummary summary = @in.Summary;
        if (value.Operation == ModelOperation.Select)
        {
            Collect(@in, value.Arguments[1], leaf, found);
            Collect(@in, value.Arguments[2], leaf, found);
        }
        else if (value.Operation == ModelOperation.Calculate) Read(@in, value, leaf, found);
        else if (summary.Sources.TryGetValue(value, out List<ModelValue>? sources)) foreach (ModelValue source in sources) Collect(@in, source, leaf, found);
        else if (summary.Results.TryGetValue(value, out MemoryCallStep? call)) Results(@in, call, NodeKind.Returned, leaf, found);
        else if (summary.Failures.TryGetValue(value, out MemoryCallStep? failed)) Results(@in, failed, NodeKind.Thrown, leaf, found);
        else found.Add(Lost("a value of which nobody says from where it is"));
    }

    /// <summary>What a call gives, or with what it ends.</summary>
    private void Results(Instance @in, MemoryCallStep call, NodeKind kind, int leaf, HashSet<Thing> found)
    {
        if (call.Unknown is not null)
        {
            if (kind == NodeKind.Returned && call.IsNew && call.Asked is null) found.Add(Once((@in, call), () => new Thing { IsObject = true, Classes = [(Put(MemoryCode.TypeOf(call.Method), @in), null)], Blank = Named(NameOf(call)) }));
            else if (call.KeepsAll && kind == NodeKind.Returned) found.Add(s_anyNumber);
            else found.UnionWith(Ask(new Node(NodeKind.Runs, @in, call)));
            return;
        }
        foreach (Thing one in Ask(new Node(kind, Called(@in, call), null, 0, leaf)).ToArray())
        {
            if (one.Parameter is { } index) Collect(@in, call.Arguments[index], 0, found);
            else found.Add(one);
        }
    }

    // ---- values ---------------------------------------------------------------------------

    /// <summary>What a value can be, with the parameters of its method as such.</summary>
    private void Collect(Instance @in, ModelValue value, int leaf, HashSet<Thing> found)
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
                Collect(@in, value.Arguments[0], (int)value.Literal, found);
                return;
            case ModelOperation.Whole:
                Collect(@in, value.Arguments[leaf], 0, found);
                return;
            case ModelOperation.Add:
            {
                HashSet<Thing> a = Things(@in, value.Arguments[0]), b = Things(@in, value.Arguments[1]);
                if (a.Count * b.Count <= MostNumbers && a.Concat(b).All(static t => t.Number is not null)) foreach (Thing x in a) foreach (Thing y in b) found.Add(NumberOf(unchecked(x.Number!.Value + y.Number!.Value)));
                else found.Add(s_anyNumber);
                return;
            }
            case ModelOperation.Calculate:
                Calculated(@in, value, leaf, found);
                return;
            case >= ModelOperation.Add and <= ModelOperation.Truncate:
                found.Add(s_anyNumber);
                return;
            default:
                found.Add(Lost($"a value that is made by {value.Operation}"));
                return;
        }
    }

    private void Calculated(Instance @in, ModelValue value, int leaf, HashSet<Thing> found)
    {
        string name = ModelSummary.NameOf(value);
        switch (name)
        {
            case "readObject" or "readPlace":
                found.UnionWith(Ask(new Node(NodeKind.Value, @in, value, 0, leaf)));
                return;
            case "next" or "top":
                IReadOnlyList<ModelValue> all = @in.Summary.MadeAt((name, value.Arguments[0]));
                if (all.Count == 0) found.Add(Lost("a new object of which nobody says what it is"));
                foreach (ModelValue change in all)
                {
                    // A copy is taken for the object itself, as it has the same class and the same in it.
                    string by = ModelSummary.NameOf(change);
                    if (by is "addCopy" or "addCombined") Collect(@in, change.Arguments[1], 0, found);
                    else found.Add(MadeBy(@in, change));
                    // Whoever calls a delegate that is made of two calls them both.
                    if (by == "addCombined") Collect(@in, change.Arguments[2], 0, found);
                }
                return;
            case "withoutCalls" or "callAt":
                // What is left of a delegate, or one of those that it is made of.
                Collect(@in, value.Arguments[1], 0, found);
                return;
            case "staticsOf":
                string owner = TextOf(@in, value.Arguments[0]);
                found.Add(Once(("statics", owner), static () => new Thing { IsObject = true, IsShared = true, IsStatics = true }));
                return;
            case "onceSet":
                FromOthers(@in, value, Holder.Statics, found);
                return;
            case "literal" or "givenText" or "madeText" or "emptyText" or "numberText" or "keptNumber" or "enumText" or "keptName":
                found.Add(Elsewhere(Text));
                return;
            case "currentCulture":
                // Somebody can have a class of their own for it.
                found.Add(Named("System.Globalization.CultureInfo.get_CurrentCulture"));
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
        return CodeTypes.AsInSignature(core.Types.GetTypeFromDefinition(core.Metadata, type, (byte)SignatureTypeKind.Class));
    }

    private static string TextOf(Instance @in, ModelValue name)
        => @in.Summary.Model.Notes!.Types.TryGetValue(name, out CilType? type) ? Put(type, @in).Text : name.Name ?? string.Concat(name.Arguments.Select(a => TextOf(@in, a)));

    /// <summary>The object that is made by a change of a memory. On two ways that part there, two objects have the same number, as a new one and the exception when there is none. They are two things, as no one has the class of both.</summary>
    private Thing MadeBy(Instance @in, ModelValue change) => Once((@in, change), () =>
    {
        string name = ModelSummary.NameOf(change);
        if (name is "addBlankText" or "giveText" or "addText") return new Thing { IsObject = true, Classes = [(Text, null)] };
        if (name == "addCallList") return new Thing { IsObject = true, Classes = [(_library.Load("System.Private.CoreLib").Types.GetSZArrayType(OfNet("System.Delegate")), null)] };
        if (name is "addBytes" or "addUnits") return new Thing { IsObject = true, Classes = [(Numbers(name == "addBytes" ? PrimitiveTypeCode.Byte : PrimitiveTypeCode.Char), null)] };
        if (name is not ("addObject" or "addObjectFrom" or "addNumbers" or "addArray" or "addThrown" or "addDelegate") || !@in.Summary.Model.Notes!.Types.TryGetValue(change.Arguments[1], out CilType? type)) return new Thing { IsObject = true };
        type = Put(type, @in);
        return new Thing { IsObject = true, Classes = [(type, name == "addDelegate" ? @in.Summary.Model.Notes.Methods.GetValueOrDefault(change.Arguments[3]) : null)], Blank = name == "addThrown" ? Lost($"what .NET has put into {type.Text}") : null };

        CilType Numbers(PrimitiveTypeCode of)
        {
            CilTypeReader types = _library.Load("System.Private.CoreLib").Types;
            return types.GetSZArrayType(types.GetPrimitiveType(of));
        }
    });

    /// <summary>What a value can be, with what the callers of its method hand over.</summary>
    private HashSet<Thing> Things(Instance @in, ModelValue value, int leaf = 0)
    {
        var found = new HashSet<Thing>();
        Collect(@in, value, leaf, found);
        if (!found.Any(static t => t.Parameter is not null)) return found;
        var all = new HashSet<Thing>();
        foreach (Thing one in found)
        {
            if (one.Parameter is { } parameter) all.UnionWith(Ask(new Node(NodeKind.Parameter, @in, null, parameter)));
            else all.Add(one);
        }
        return all;
    }

    // ---- what stands in objects -----------------------------------------------------------

    private void Read(Instance @in, ModelValue value, int leaf, HashSet<Thing> found)
    {
        CilType? owner = @in.Summary.Model.Notes!.Fields.TryGetValue(value, out (CodeAssembly, FieldDefinitionHandle, CilType Owner) field) ? Put(field.Owner, @in) : null;
        foreach (Thing on in Things(@in, value.Arguments[1]))
        {
            if (on.IsOutside) FromOthers(@in, value, Holder.Outside, found);
            else if (on.IsUnclear) found.Add(on);
            else if (!on.IsObject)
            {
                // Nobody reads from null.
                if (on.Number != 0) found.Add(Lost("what stands at a number"));
            }
            else
            {
                if (owner is not null && !CodeTypes.IsStruct(owner) && on.Classes.Length > 0 && !on.Classes.Any(c => MayBe(c.Type, owner))) continue;
                foreach (Thing cell in Things(@in, value.Arguments[2]))
                {
                    if (CellOf(cell) is not AnyCell and var number)
                    {
                        found.UnionWith(Ask(new Node(NodeKind.Cell, null, on, number, leaf)));
                        found.UnionWith(Ask(new Node(NodeKind.Cell, null, on, AnyCell, leaf)));
                    }
                    else found.UnionWith(Ask(new Node(NodeKind.Cell, null, on, AllCells, leaf)));
                }
                found.UnionWith(Ask(new Node(NodeKind.Everywhere)));
                if (on.Blank is { } blank) found.Add(blank);
                if (on.IsShared) FromOthers(@in, value, on.IsStatics ? Holder.Statics : on.HasOnlyTheirs ? Holder.Outside : on.HoldsTheirs ? Holder.OfOutside : Holder.Code, found, on.IsByNet);
                if (Ask(new Node(NodeKind.InHands)).Contains(on)) FromOthers(@in, value, Holder.Outside, found);
            }
        }
    }

    private static bool MayBe(CilType type, CilType above)
    {
        try
        {
            return CodeLibrary.IsOne(type, above) || MemoryTranslator.MayBeBelow(type, above);
        }
        catch (NotModeledException)
        {
            return true;
        }
    }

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

    /// <summary>What others have put into an object.</summary>
    /// <param name="in">Who reads.</param>
    /// <param name="value">What is read.</param>
    /// <param name="holder">Whose the object is.</param>
    /// <param name="found">Is given what it can be.</param>
    /// <param name="isByNet">Whether code of .NET has made the object.</param>
    private void FromOthers(Instance @in, ModelValue value, Holder holder, HashSet<Thing> found, bool isByNet = false)
    {
        ModelNotes notes = @in.Summary.Model.Notes!;
        bool isField = notes.Fields.TryGetValue(value, out (CodeAssembly Assembly, FieldDefinitionHandle Field, CilType Owner) field);
        // The type as the code of the field has it.
        CilType? declared = isField ? field.Assembly.Metadata.GetFieldDefinition(field.Field).DecodeSignature(field.Assembly.Types, CilContext.None) : null;
        bool isTheirs = holder is Holder.Outside or Holder.OfOutside;
        CilType? @for = isTheirs ? declared : null;
        if (notes.Classes.TryGetValue(value, out ImmutableArray<CilType> classes))
        {
            AddAll(classes, notes.Codes.GetValueOrDefault(value, []), !isField || _library.ClassesGiven.In(field.Assembly, field.Field, field.Owner.Arguments).IsByNet);
            return;
        }
        if (declared is null)
        {
            found.Add(holder == Holder.Outside ? s_outside : Lost("what stands in an object that other code has made"));
            return;
        }
        // What stands in a field of a type parameter is what the user of the type has put there.
        if (isTheirs && declared is { Kind: CilTypeKind.Other, Element: null })
        {
            found.Add(s_outside);
            return;
        }
        string name = $"{field.Assembly.NameOf(field.Assembly.Metadata.GetFieldDefinition(field.Field).GetDeclaringType())}.{field.Assembly.Metadata.GetString(field.Assembly.Metadata.GetFieldDefinition(field.Field).Name)}";
        // An object that only code of the program has can have something from outside in it when this code puts it there.
        bool isHeld = holder is Holder.OfOutside or Holder.Code && !isByNet;
        ClassesGiven.Answer answer = _library.Origins.In(field.Assembly, field.Field, field.Owner.Arguments, isHeld);
        // Whoever has made the object could put in it what they like. That some code there makes one with an object of its own does not take the choice from them.
        if (answer.IsOutside && holder == Holder.Outside)
        {
            found.Add(s_outside);
            return;
        }
        AddAll(answer.Classes, answer.Codes, answer.IsByNet);
        if (answer.Lost is { } lost) found.Add(Lost($"{name}, from {lost}"));
        if (answer.IsOutside) found.Add(holder == Holder.Statics || isHeld ? s_outside : Lost($"{name} of an object that other code has made"));

        void AddAll(ImmutableArray<CilType> classes, ImmutableArray<CilMethod> codes, bool areByNet)
        {
            foreach (CilType type in classes)
            {
                CilType its = Put(type, @in);
                if (codes.Length == 0 || !CodeTypes.IsDelegate(its)) found.Add(Elsewhere(its, null, @for, isByNet || areByNet));
                else foreach (CilMethod code in codes) found.Add(Elsewhere(its, code, @for, isByNet || areByNet));
            }
        }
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

    private void Put(IEnumerable<Thing> targets, IReadOnlyCollection<Thing> cells, int leaf, IReadOnlyCollection<Thing> things)
    {
        foreach (Thing target in targets)
        {
            if (target.IsOutside || target.IsShared) Add(new Node(NodeKind.Given), things.Where(static t => t.IsObject));
            if (!target.IsObject) continue;
            foreach (Thing cell in cells) Add(new Node(NodeKind.Cell, null, target, CellOf(cell), leaf), things);
            Add(new Node(NodeKind.Cell, null, target, AllCells, leaf), things);
        }
    }

    private static bool IsNumber(ModelValue value) => value.Operation is ModelOperation.Literal or ModelOperation.CellNumber;

    private void Change(Instance @in, ModelValue change)
    {
        string name = ModelSummary.NameOf(change);
        switch (name)
        {
            case "writeObject" or "learnObject":
                Put(Things(@in, change.Arguments[1]), Things(@in, change.Arguments[2]), 0, Things(@in, change.Arguments[3]));
                return;
            case "writePlace":
                for (int leaf = 0; leaf < 3; leaf++) Put(Things(@in, change.Arguments[1]), Things(@in, change.Arguments[2]), leaf, Things(@in, change.Arguments[3], leaf));
                return;
            case "copyCells":
            {
                HashSet<Thing> from = Things(@in, change.Arguments[3]), to = Things(@in, change.Arguments[1]);
                for (int leaf = 0; leaf < 3; leaf++)
                {
                    var found = new HashSet<Thing>();
                    foreach (Thing on in from)
                    {
                        if (on.IsUnclear) found.Add(on);
                        else if (!on.IsObject)
                        {
                            if (on.Number != 0) found.Add(Lost("what stands at a number"));
                        }
                        else
                        {
                            found.UnionWith(Ask(new Node(NodeKind.Cell, null, on, AllCells, leaf)));
                            if (on.Blank is { } blank) found.Add(blank);
                            if (on.IsShared) found.Add(Lost("what stands in an object that other code has made"));
                            if (Ask(new Node(NodeKind.InHands)).Contains(on)) found.Add(s_outside);
                        }
                    }
                    Put(to, [s_anyNumber], leaf, found);
                }
                return;
            }
            case "addCallList":
                Put([MadeBy(@in, change)], [s_anyNumber], 0, Things(@in, change.Arguments[1]));
                return;
            case "addDelegate":
                Put([MadeBy(@in, change)], [NumberOf(0)], 0, Things(@in, change.Arguments[2]));
                return;
            case "forgetCells" or "forgetKept":
            {
                Thing[] what = [Lost(name == "forgetKept" ? "what stands in an array of the pool" : "what .NET has written into an object")];
                bool isFew = name == "forgetCells" && IsNumber(change.Arguments[2]) && IsNumber(change.Arguments[3]) && change.Arguments[3].Literal <= MostNumbers;
                Thing[] cells = isFew ? [.. Enumerable.Range(0, (int)change.Arguments[3].Literal).Select(i => NumberOf((ulong)change.Arguments[2].Literal + (ulong)i))] : [s_anyNumber];
                for (int leaf = 0; leaf < 3; leaf++) Put(Things(@in, change.Arguments[1]), cells, leaf, what);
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
            Add(new Node(NodeKind.Runs, @in, call), by.IsOutside ? [s_outside, .. others] : others);
            if (call.KeepsAll) return;
            foreach (ModelValue argument in call.Arguments.Where(static a => a.Type == ModelType.Bits64))
            {
                Thing[] objects = [.. Things(@in, argument).Where(static t => t.IsObject)];
                if (by.IsOutside) Add(new Node(NodeKind.Given), objects);
                for (int leaf = 0; leaf < 3; leaf++) Put(objects, [s_anyNumber], leaf, others);
            }
            return;
        }
        int self = 1 + call.Types.Count;
        HashSet<Thing>? on = null;
        if (call.ForClass is { } only)
        {
            CilType type = Put(only, @in);
            on = [.. Things(@in, call.Arguments[self]).Where(t => t.IsUnclear || (t.IsObject && (t.Classes.Length == 0 || t.Classes.Any(c => AnyClass.MayBeOne(c.Type, type)))))];
            // No object of this class has come here yet.
            if (on.Count == 0) return;
        }
        // A delegate runs the method only when it has come to this place.
        if (call.ForCode is { } code && @in.Summary.OpenAt(call.Origin) is { Count: > 0 } open
            && !open.Any(o => !o.Asked!.Codes.Contains(code) || Things(@in, o.Arguments[1 + o.Types.Count]).Any(t => t.IsUnclear || (t.IsObject && (t.Classes.Length == 0 || t.Classes.Any(c => c.Runs is null || c.Runs.Equals(code))))))) return;
        Instance called = Called(@in, call);
        for (int i = 1; i < call.Arguments.Count; i++)
            if (call.Arguments[i].Type == ModelType.Bits64) Add(new Node(NodeKind.Parameter, called, null, i), i == self && on is not null ? on : Things(@in, call.Arguments[i]));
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

    /// <summary>What the name of a method ends with that is in a library whose file is not there.</summary>
    public const string NotThere = ", whose file is not there";

    /// <summary>Goes through the objects that come to an unknown call.</summary>
    private Answerers Receivers(Instance @in, MemoryCallStep call)
    {
        if (call.IsRest) return new Answerers(false, [], call.Unknown);
        if (IsNewOfAny(@in, call)) return new Answerers(true, [], null);
        if (call is { Asked: null, IsByAddress: false }) return new Answerers(false, [NameOf(call)], null);
        bool isOutside = false;
        string? other = null;
        var names = new SortedSet<string>(StringComparer.Ordinal);
        if (call.Asked is { } of && call.Method.IsStatic)
        {
            CilType type = Put(of.Type, @in);
            if (MissingLibrary.Has(type)) return new Answerers(false, [NameOf(call, type)], null);
            return type.Kind == CilTypeKind.AnyClass ? new Answerers(true, [], null) : new Answerers(false, [], $"what {type.Text} has for {call.Method.Display}");
        }
        foreach (Thing one in Things(@in, call.IsByAddress ? call.Arguments[^1] : call.Arguments[1 + call.Types.Count]))
        {
            if (one.IsOutside)
            {
                if (call.Asked is null || CodeTypes.IsForOthers(Put(call.Asked.Type, @in))) isOutside = true;
                else Note($"the classes below {Put(call.Asked.Type, @in).Text}, which only its own library has");
            }
            else if (one.Named is { } name) names.Add(name);
            else if (one.Lost is { } lost) Note(lost);
            else if (!one.IsObject)
            {
                if (one.Number != 0) Note("a number in the place of an object");
            }
            else if (one.Classes.Length == 0) Note("an object without a class");
            else if (call.Asked is not { } asked) Note("code at an address");
            else
            {
                foreach ((CilType type, CilMethod? runs) in one.Classes)
                {
                    if (!MayBe(type, Put(asked.Type, @in))) continue;
                    if (CodeTypes.IsDelegate(type))
                    {
                        if (runs is null || !asked.Codes.Contains(runs)) Note(runs is null ? $"a {type.Text} of a method that nobody knows" : $"a {type.Text} that runs {runs.Display}");
                    }
                    else if (asked.Classes.Any(c => CodeLibrary.IsOne(Put(c, @in), type))) continue;
                    else if (MissingLibrary.Has(type)) names.Add(NameOf(call, type));
                    else Note($"an object of {type.Text}");
                }
            }
        }
        return new Answerers(isOutside, names, other);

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
}
