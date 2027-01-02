// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System.Collections.Generic;
using System.Collections.Immutable;
using System.Linq;
using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <summary>Cells of an object that a call cannot have changed.</summary>
/// <param name="Object">The number of the object.</param>
/// <param name="First">The first of the cells.</param>
/// <param name="Count">How many they are. Null for the whole object.</param>
internal readonly record struct UntouchedCells(ModelValue Object, int First, int? Count);

/// <summary>
/// Finds out which objects a call cannot have changed of which nobody knows what it does: those that the method has made itself, the ones with its variables among them, and whose number it has given to nobody.
/// </summary>
/// <remarks>
/// An object belongs to the method alone from the step that makes it. It no longer does as soon as its number goes anywhere but into the place where an instruction of the memory wants the object that it works on: into a cell, to a call, into
/// another number, or into a variable of which it is not sure that it has only this object. A call that is known to hand a parameter to nobody does no harm, and a <c>ref</c> to a variable is in the hands of a call only while it runs.
/// The call could keep the address behind the <c>ref</c>, though. What is said of a later call then has a condition.
/// </remarks>
internal sealed class UntouchedObjects
{
    /// <summary>What the callers of a method have to know about it.</summary>
    /// <param name="Keeps">For each part of the parameters, whether the method gives it to nobody.</param>
    /// <param name="Shows">For each part of the parameters, whether a call of which nobody knows what it does gets a reference to something in it.</param>
    /// <param name="ReturnsOwn">Whether it returns an object that it has made and that nobody else has.</param>
    /// <param name="HasUnknown">Whether there is a call in it, or in what it calls, of which nobody knows what it does.</param>
    public sealed record Manners(ImmutableArray<bool> Keeps, ImmutableArray<bool> Shows, bool ReturnsOwn, bool HasUnknown);

    /// <summary>An object that belongs to the method alone.</summary>
    /// <param name="Cells">How many cells it has, or null.</param>
    /// <param name="Parameter">The parameter that has its number, whatever variable has it now. A parameter is only taken for an object of the method, to see what becomes of it: its caller knows whether it is, and nothing is said of it here.</param>
    /// <param name="IsShown">Whether a call of which nobody knows what it does had a reference to something in it, and so could know its address.</param>
    private sealed record Own(int? Cells, ModelValue? Parameter = null, bool IsShown = false);

    /// <summary>What is true at one place of the model, beside what is known of each memory.</summary>
    /// <param name="Place">The place.</param>
    /// <param name="Given">The objects whose number went into another variable on the way here.</param>
    /// <param name="After">A loop whose rounds have been followed, or a join to which all ways have been.</param>
    private readonly record struct Way(StepPlace Place, ImmutableHashSet<ModelValue> Given, ModelStep? After = null);

    /// <summary>What comes together in front of a <see cref="JoinStep"/>.</summary>
    private sealed class Meeting
    {
        public ImmutableHashSet<ModelValue> Given { get; set; } = [];

        /// <summary>For each parameter that is a memory, the objects of the method in it on all ways so far.</summary>
        public Dictionary<ModelValue, ImmutableDictionary<ModelValue, Own>> Memories { get; } = [];
    }

    private static readonly ImmutableDictionary<ModelValue, Own> s_none = ImmutableDictionary<ModelValue, Own>.Empty;

    private readonly MethodModel _model;
    private readonly IReadOnlyDictionary<CilMethod, Manners> _known;
    private readonly MemoryLayouts _layouts;

    /// <summary>For each variable that is a memory, the objects of the method in it.</summary>
    private readonly Dictionary<ModelValue, ImmutableDictionary<ModelValue, Own>> _in = [];
    private readonly Dictionary<ModelValue, ImmutableDictionary<ModelValue, Own>> _found = [];
    private readonly Dictionary<JoinStep, Meeting> _meetings = [];

    /// <summary>The variables of loops of which it has turned out that they do not always have an object of the method alone, and all that never have one.</summary>
    private readonly HashSet<ModelValue> _shared;
    private readonly HashSet<ModelValue> _parameters;
    private readonly HashSet<ModelValue> _notKept = [];

    /// <summary>The variables of loops whose object an earlier round may have shown, and the parameters that have been shown anywhere.</summary>
    private readonly HashSet<ModelValue> _shown = [];
    private bool _returnsOwn = true, _returns, _hasUnknown;

    private UntouchedObjects(MethodModel model, IReadOnlyDictionary<CilMethod, Manners> known)
    {
        (_model, _known) = (model, known);
        _layouts = model.Method.Assembly.Library.MemoryLayouts;
        // Whoever asks the pool next has an array that was given back.
        _shared = [.. model.GivenBackToPool];
        _parameters = [.. model.Parameters.Skip(1).Where(static p => p.Type == ModelType.Bits64)];
    }

    /// <summary>Writes down at each call of a model what it cannot have changed.</summary>
    /// <param name="model">The model.</param>
    /// <param name="known">What is known of the methods that it calls. One that is not in here can do anything.</param>
    public static Manners Find(MethodModel model, IReadOnlyDictionary<CilMethod, Manners> known)
    {
        var one = new UntouchedObjects(model, known);
        one.Set(model.Parameters[0], one._parameters.ToImmutableDictionary(static p => p, static p => new Own(null, p)));
        one.Follow(new Way(model.Root, []));
        return new Manners([.. model.Parameters.Skip(1).Select(p => one._parameters.Contains(p) && !one._notKept.Contains(p))], [.. model.Parameters.Skip(1).Select(one._shown.Contains)], one._returns && one._returnsOwn, one._hasUnknown);
    }

    /// <summary>What is said of a method of which nobody has found out more: it can give everything away.</summary>
    public static Manners Unknown(MethodModel model) => new([.. model.Parameters.Skip(1).Select(static _ => false)], [.. model.Parameters.Skip(1).Select(static _ => true)], false, true);

    private void Follow(Way first)
    {
        // Whatever leads to a joined place, or to the end of a loop, is above it on the stack and comes first.
        var open = new Stack<Way>([first]);
        while (open.TryPop(out Way way))
        {
            if (way.After is LoopStep ended)
            {
                if (Changes == _changesAt[ended]) continue;
                // A round began with something that the one before has given away or shown.
                Begin(ended, way.Given);
                open.Push(way);
                open.Push(new Way(ended.Round, []));
                continue;
            }
            if (way.After is JoinStep met)
            {
                Meeting meeting = _meetings[met];
                foreach ((ModelValue memory, ImmutableDictionary<ModelValue, Own> own) in meeting.Memories) Set(memory, own);
                open.Push(new Way(met.Joined, meeting.Given));
                continue;
            }
            switch (way.Place.Step)
            {
                case ReturnStep { Result: { } result }:
                    Return(result, way.Given);
                    break;
                case ChoiceStep choice:
                    open.Push(way with { Place = choice.First });
                    open.Push(way with { Place = choice.Second });
                    break;
                case MemoryCallStep call:
                    ImmutableHashSet<ModelValue> given = Call(call, way.Given);
                    open.Push(new Way(call.Next, given));
                    open.Push(new Way(call.Failed, given));
                    break;
                case JoinStep join:
                    _meetings[join] = new Meeting();
                    open.Push(way with { After = join });
                    open.Push(way with { Place = join.Rest });
                    break;
                case GoStep go:
                    Go(go, way.Given);
                    break;
                case LoopStep loop:
                    Begin(loop, way.Given);
                    open.Push(way with { After = loop });
                    open.Push(new Way(loop.Round, []));
                    break;
                case NextStep next:
                    Next(next, way.Given);
                    break;
            }
        }
    }

    private readonly Dictionary<LoopStep, int> _changesAt = [];

    /// <summary>How much has been found out of the variables of loops.</summary>
    private int Changes => _shared.Count + _shown.Count;

    private void Set(ModelValue memory, ImmutableDictionary<ModelValue, Own> own)
    {
        own = own.RemoveRange(_shared);
        _in[memory] = own.SetItems(own.Where(o => !o.Value.IsShown && _shown.Contains(o.Key)).Select(static o => KeyValuePair.Create(o.Key, o.Value with { IsShown = true })));
        _found.Clear();
    }

    // ---- what a memory has ----------------------------------------------------------------

    /// <summary>The objects that belong to the method alone in a memory.</summary>
    private ImmutableDictionary<ModelValue, Own> In(ModelValue memory)
    {
        var after = new Stack<ModelValue>();
        ImmutableDictionary<ModelValue, Own>? own;
        while (!_found.TryGetValue(memory, out own))
        {
            if (memory.Operation == ModelOperation.Calculate && memory.Arguments.Count > 0 && memory.Arguments[0].Type == ModelType.Memory)
            {
                after.Push(memory);
                memory = memory.Arguments[0];
                continue;
            }
            own = memory.Operation switch
            {
                ModelOperation.Variable => _in.GetValueOrDefault(memory, s_none),
                ModelOperation.Select => Both(In(memory.Arguments[1]), In(memory.Arguments[2])),
                _ => s_none,
            };
            _found.Add(memory, own);
            break;
        }
        while (after.TryPop(out ModelValue? next)) _found.Add(next, own = After(next, own!));
        return own!;
    }

    private static ImmutableDictionary<ModelValue, Own> Both(ImmutableDictionary<ModelValue, Own> a, ImmutableDictionary<ModelValue, Own> b)
        => ReferenceEquals(a, b) ? a : a.Where(o => b.TryGetValue(o.Key, out Own? other) && IsOne(other, o.Value)).ToImmutableDictionary(static o => o.Key, o => o.Value with { IsShown = o.Value.IsShown || b[o.Key].IsShown });

    /// <summary>Whether the same is known of two objects, but for who could know their address.</summary>
    private static bool IsOne(Own a, Own b) => a.Cells == b.Cells && a.Parameter == b.Parameter;

    private static string NameOf(ModelValue calculation) => RealFunction.All[(int)calculation.Literal].Name;

    /// <summary>What a change of a memory makes of the objects in it.</summary>
    private ImmutableDictionary<ModelValue, Own> After(ModelValue change, ImmutableDictionary<ModelValue, Own> own)
    {
        ModelValue before = change.Arguments[0];
        string name = NameOf(change);
        // These work on the object behind the memory, and give its number to nobody. All else is taken for a gift.
        int spared = name switch
        {
            "Dotnet.Memory.write8" or "Dotnet.Memory.write16" or "Dotnet.Memory.write32" or "Dotnet.Memory.write64" or "Dotnet.Memory.write128" or "Dotnet.Memory.writeObject" or "Dotnet.Memory.writePlace" or "Dotnet.Memory.writeDouble" or "Dotnet.Memory.writeSingle" => 1,
            "Dotnet.Memory.forget" or "Dotnet.Memory.forgetCells" or "Dotnet.Memory.forgetSome" or "Dotnet.Memory.learnObject" or "Dotnet.Memory.learnNumber" or "Dotnet.Memory.clear" or "Dotnet.Memory.clearCells" or "Dotnet.Memory.fill" or "Dotnet.Memory.addCopy" or "Dotnet.Memory.freeBlock" => 1,
            "Dotnet.Memory.copy" or "Dotnet.Memory.copyCells" or "Dotnet.Memory.overlaid" or "Dotnet.Memory.overlaidCells" => 1,
            _ => 0,
        };
        for (int i = 1; i < change.Arguments.Count; i++)
        {
            // What a copy reads from stands in the middle.
            if (i == spared || (i == 4 && name is "Dotnet.Memory.copy" or "Dotnet.Memory.overlaid") || (i == 3 && name is "Dotnet.Memory.copyCells" or "Dotnet.Memory.overlaidCells")) continue;
            own = own.RemoveRange(NamedIn(change.Arguments[i], own));
        }
        switch (name)
        {
            // Finished texts and delegates stay as they are in any case.
            case "Dotnet.Memory.addObject" or "Dotnet.Memory.addObjectFrom" or "Dotnet.Memory.addNumbers" or "Dotnet.Memory.addArray" or "Dotnet.Memory.addArrayOf" or "Dotnet.Memory.addBytes" or "Dotnet.Memory.addUnits" or "Dotnet.Memory.addCopy" or "Dotnet.Memory.addThrown" or "Dotnet.Memory.addBlock" or "Dotnet.Memory.addBlankText" when Made("Dotnet.Memory.next", before) is { } made && !_shared.Contains(made):
                return own.SetItem(InOrder(made), new Own(null));
            case "Dotnet.Memory.push" when Made("Dotnet.Memory.top", before) is { } frame:
                return own.SetItem(InOrder(frame), new Own(change.Arguments[1].Name!.Split(' ', System.StringSplitOptions.RemoveEmptyEntries).Length));
            case "Dotnet.Memory.pushBytes" or "Dotnet.Memory.pushArray" when Made("Dotnet.Memory.top", before) is { } row:
                return own.SetItem(InOrder(row), new Own(null));
            case "Dotnet.Memory.pop" or "Dotnet.Memory.drop":
                return own.RemoveRange(own.Where(static o => o.Value.Parameter is null && o.Key.Operation == ModelOperation.Calculate && NameOf(o.Key) == "Dotnet.Memory.top").Select(static o => o.Key));
            default:
                return own;
        }
    }

    /// <summary>When an object of the method was met first. The text of a model goes by that, as the order in a dictionary is another one each time.</summary>
    private readonly Dictionary<ModelValue, int> _order = [];

    private ModelValue InOrder(ModelValue made)
    {
        _order.TryAdd(made, _order.Count);
        return made;
    }

    /// <summary>The number that a new object gets, when the model speaks of it anywhere.</summary>
    private ModelValue? Made(string question, ModelValue memory)
    {
        if (_numbers is null)
        {
            _numbers = [];
            var seen = new HashSet<ModelValue>();
            var open = new Stack<ModelValue>(MethodTranslator.EveryPlace(_model.Root).SelectMany(static p => p.Step.Values));
            while (open.TryPop(out ModelValue? value))
            {
                if (!seen.Add(value)) continue;
                foreach (ModelValue part in value.Arguments) open.Push(part);
                if (value.Operation == ModelOperation.Calculate && NameOf(value) is "Dotnet.Memory.next" or "Dotnet.Memory.top") _numbers.Add((NameOf(value), value.Arguments[0]), value);
            }
        }
        return _numbers.GetValueOrDefault((question, memory));
    }

    private Dictionary<(string, ModelValue), ModelValue>? _numbers;

    /// <summary>The objects of the method whose number a value has, or may be made of.</summary>
    /// <param name="value">The value.</param>
    /// <param name="own">These objects. Null for whatever could be the number of one.</param>
    private static List<ModelValue> NamedIn(ModelValue value, ImmutableDictionary<ModelValue, Own>? own)
    {
        var found = new List<ModelValue>();
        if (own is { IsEmpty: true }) return found;
        var seen = new HashSet<ModelValue>();
        var open = new Stack<ModelValue>([value]);
        while (open.TryPop(out ModelValue? part))
        {
            // Nobody finds an object by an answer of yes or no.
            if (part.Type == ModelType.Memory || part.Type == ModelType.Bool || !seen.Add(part)) continue;
            string? calculated = part.Operation == ModelOperation.Calculate ? NameOf(part) : null;
            if (own?.ContainsKey(part) ?? (part.Operation == ModelOperation.Variable || calculated is "Dotnet.Memory.next" or "Dotnet.Memory.top"))
            {
                found.Add(part);
                continue;
            }
            // What stands in an object is not its number.
            if (calculated is "Dotnet.Memory.read8" or "Dotnet.Memory.read16" or "Dotnet.Memory.read32" or "Dotnet.Memory.read64" or "Dotnet.Memory.read128" or "Dotnet.Memory.readObject" or "Dotnet.Memory.readPlace" or "Dotnet.Memory.length" or "Dotnet.Memory.unitsOf" or "Dotnet.Memory.unitsAt") continue;
            foreach (ModelValue inside in part.Arguments) open.Push(inside);
        }
        return found;
    }

    /// <summary>The objects that belong to the method alone at a place.</summary>
    private ImmutableDictionary<ModelValue, Own> At(ModelValue memory, ImmutableHashSet<ModelValue> given) => In(memory).RemoveRange(given);

    // ---- steps ----------------------------------------------------------------------------

    private void Return(ModelValue end, ImmutableHashSet<ModelValue> given)
    {
        if (end.Operation == ModelOperation.Select)
        {
            Return(end.Arguments[1], given);
            Return(end.Arguments[2], given);
            return;
        }
        if (end.Operation == ModelOperation.EndLost) return;
        ImmutableDictionary<ModelValue, Own> own = end.Operation is ModelOperation.EndValue or ModelOperation.EndThrows ? At(end.Arguments[^1], given) : s_none;
        if (end.Operation == ModelOperation.EndValue && end.Arguments.Count > 1)
        {
            _returns = true;
            _returnsOwn &= own.TryGetValue(end.Arguments[0], out Own? made) && made is { Parameter: null, IsShown: false };
        }
        foreach (ModelValue argument in end.Arguments.Take(end.Arguments.Count - 1)) own = own.RemoveRange(NamedIn(argument, own));
        _notKept.UnionWith(_parameters.Except(own.Values.Select(static o => o.Parameter).OfType<ModelValue>()));
    }

    private ImmutableHashSet<ModelValue> Call(MemoryCallStep call, ImmutableHashSet<ModelValue> given)
    {
        ImmutableDictionary<ModelValue, Own> own = At(call.Arguments[0], given);
        if (call.KeepsAll)
        {
            // It gets numbers and gives numbers.
            Set(call.MemoryOfFailed, own);
            Set(call.Memory, own);
            return given;
        }
        Manners? manners = call.Unknown is null ? _known.GetValueOrDefault(call.Method) : null;
        _hasUnknown |= manners is null or { HasUnknown: true };
        var named = new Dictionary<ModelValue, int>();
        for (int i = 1; i < call.Arguments.Count; i++)
            foreach (ModelValue one in NamedIn(call.Arguments[i], own)) named[one] = named.GetValueOrDefault(one) + 1;
        var gifts = new HashSet<ModelValue>(named.Keys);
        // The cells that the call has in its hands only while it runs.
        var shown = new Dictionary<ModelValue, List<(int First, int Count)>>();
        var seen = new HashSet<ModelValue>();
        if (manners is not null)
        {
            for (int i = 1; i < call.Arguments.Count; i++)
            {
                if (named.GetValueOrDefault(call.Arguments[i]) == 1 && manners.Keeps[i - 1]) gifts.Remove(call.Arguments[i]);
                if (manners.Shows[i - 1]) seen.Add(call.Arguments[i]);
            }
        }
        else if (call.Unknown is not null)
        {
            foreach ((ModelValue one, int first, int count) in PlacesOf(call))
            {
                if (!own.TryGetValue(one, out Own? its)) continue;
                if (!shown.TryGetValue(one, out List<(int First, int Count)>? cells)) shown.Add(one, cells = []);
                // Only of the object with the variables it is known how many cells it has.
                cells.Add(its.Cells is null ? (first, count) : WholeVariable(first, count));
            }
            gifts.RemoveWhere(g => shown.TryGetValue(g, out List<(int First, int Count)>? cells) && cells.Count == named[g]);
            seen.UnionWith(shown.Keys);
        }
        call.Untouched = manners is { HasUnknown: false } ? [] : [.. own.Where(static o => o.Value.Parameter is null).OrderBy(o => _order[o.Key]).SelectMany(o => gifts.Contains(o.Key) ? [] : !named.ContainsKey(o.Key) ? [new UntouchedCells(o.Key, 0, null)]
            : shown.TryGetValue(o.Key, out List<(int First, int Count)>? cells) && o.Value.Cells is { } all ? Beside(o.Key, cells, all) : [])];
        call.EndsAddresses = call.Untouched.Any(u => own[u.Object].IsShown);
        own = own.RemoveRange(gifts);
        foreach (ModelValue one in seen)
        {
            if (!own.TryGetValue(one, out Own? its)) continue;
            own = own.SetItem(one, its with { IsShown = true });
            if (its.Parameter is { } parameter) _shown.Add(parameter);
        }
        Set(call.MemoryOfFailed, own);
        Set(call.Memory, manners is { ReturnsOwn: true } && call.Result.Type == ModelType.Bits64 ? own.SetItem(InOrder(call.Result), new Own(null)) : own);
        return given;
    }

    /// <summary>The places that a call gets that nobody knows: only with these, and only while it runs, it can reach the objects that they are in.</summary>
    private IEnumerable<(ModelValue Object, int First, int Count)> PlacesOf(MemoryCallStep call)
    {
        // In both cases the method of the step is not the one that gets the arguments.
        if (call.IsRest || call.IsOfNoMethod) yield break;
        bool isNew = call.IsNew;
        CilType[] types = [.. (call.GivenTypes ?? MemoryCode.ParametersOf(call.Method).Skip(isNew ? 1 : 0).Select(static p => p.Type)).Select(MemoryLayouts.Unmarked)];
        MemoryLayout[] layouts = [.. types.Select(_layouts.Of)];
        // It can keep a reference in what it returns, and in a place that is for one.
        if (CanKeep(_layouts.Of(isNew ? MemoryCode.TypeOf(call.Method) : call.Method.Signature.ReturnType)) || layouts.Any(LeadsToKeeper)) yield break;
        // Between the memory and what the method is given stand the names of types.
        int at = 1 + call.Arguments.Skip(1).TakeWhile(static a => a.Type == ModelType.Text).Count();
        for (int i = 0; i < types.Length; i++)
        {
            if (types[i].IsPlace && !types[i].Text.EndsWith('*') && types[i].Element is { } element && call.Arguments[at + 1] is { Operation: ModelOperation.CellNumber or ModelOperation.Literal } cell)
                yield return (call.Arguments[at], (int)cell.Literal, _layouts.Of(element).Cells.Length);
            at += layouts[i].Leaves.Length;
        }

        // Of a struct whose file is not there, nobody knows what is in it.
        static bool CanKeep(MemoryLayout layout) => layout.HasPlaces || layout.IsUnknown;

        bool LeadsToKeeper(MemoryLayout layout)
            => layout.IsUnknown || Enumerable.Range(0, layout.Leaves.Length).Any(i => layout.Leaves[i].Kind == LeafKind.Place && (layout.TypeOf(i)?.Element is not { } element || (!element.Is(PrimitiveTypeCode.Void) && CanKeep(_layouts.Of(element)))));
    }

    /// <summary>A place among the variables of the method with all of the variable that it is in. From one part of a struct, code can go on to the next, and that is what an array in a struct is made for.</summary>
    private (int First, int Count) WholeVariable(int first, int count)
    {
        foreach ((int begin, int all) in _model.VariablesOfFrame)
            if (begin <= first && first < begin + all) return (begin, all);
        return (first, count);
    }

    /// <summary>The cells of an object that are not among some of them.</summary>
    private static IEnumerable<UntouchedCells> Beside(ModelValue of, List<(int First, int Count)> cells, int all)
    {
        int at = 0;
        foreach ((int first, int count) in cells.Order())
        {
            if (first > at) yield return new UntouchedCells(of, at, first - at);
            at = System.Math.Max(at, first + count);
        }
        if (at < all) yield return new UntouchedCells(of, at, all - at);
    }

    /// <summary>What becomes of the objects when values get other names. A variable has one alone when it gets the number of one, and nothing else does.</summary>
    /// <param name="own">The objects before.</param>
    /// <param name="names">The variables, and what each gets.</param>
    /// <param name="given">The objects that belong to nobody alone any more.</param>
    private Dictionary<ModelValue, Own> Renamed(ImmutableDictionary<ModelValue, Own> own, IEnumerable<(ModelValue Variable, ModelValue Value)> names, out HashSet<ModelValue> given)
    {
        var named = new Dictionary<ModelValue, int>();
        var direct = new List<(ModelValue Variable, ModelValue Value)>();
        foreach ((ModelValue variable, ModelValue value) in names)
        {
            foreach (ModelValue one in NamedIn(value, own)) named[one] = named.GetValueOrDefault(one) + 1;
            if (own.ContainsKey(value)) direct.Add((InOrder(variable), value));
        }
        given = [.. named.Keys];
        return direct.Where(d => named[d.Value] == 1).ToDictionary(static d => d.Variable, d => own[d.Value]);
    }

    private void Go(GoStep go, ImmutableHashSet<ModelValue> given)
    {
        Meeting meeting = _meetings[go.Join];
        (ModelValue Variable, ModelValue Value)[] all = [.. go.Join.Parameters.Zip(go.Arguments)];
        foreach ((ModelValue memory, ModelValue now) in all.Where(static a => a.Variable.Type == ModelType.Memory))
        {
            ImmutableDictionary<ModelValue, Own> own = At(now, given);
            Dictionary<ModelValue, Own> renamed = Renamed(own, all.Where(static a => a.Variable.Type != ModelType.Memory), out HashSet<ModelValue> gone);
            // Behind a loop, nobody knows the values from inside.
            ImmutableDictionary<ModelValue, Own> after = (go.Join.IsForRounds ? s_none : own.RemoveRange(gone)).SetItems(renamed);
            meeting.Memories[memory] = meeting.Memories.TryGetValue(memory, out ImmutableDictionary<ModelValue, Own>? others) ? Both(others, after) : after;
        }
        if (go.Join.IsForRounds) return;
        // In a memory that is the same on all ways, these objects have another name from here on.
        meeting.Given = meeting.Given.Union(given).Union(all.Where(static a => a.Variable.Type != ModelType.Memory).SelectMany(static a => NamedIn(a.Value, null)));
    }

    private void Begin(LoopStep loop, ImmutableHashSet<ModelValue> given)
    {
        _changesAt[loop] = Changes;
        (ModelValue Variable, ModelValue Value)[] all = [.. loop.Kept.Concat(loop.State).Select(static v => (v.Variable, v.Value))];
        foreach ((ModelValue memory, ModelValue now) in all.Where(static a => a.Variable.Type == ModelType.Memory))
        {
            Dictionary<ModelValue, Own> renamed = Renamed(At(now, given), all.Where(static a => a.Variable.Type != ModelType.Memory), out _);
            Set(memory, renamed.ToImmutableDictionary());
        }
    }

    private void Next(NextStep next, ImmutableHashSet<ModelValue> given)
    {
        LoopStep loop = next.Loop;
        (ModelValue Variable, ModelValue Value)[] state = [.. loop.State.Select((s, i) => (s.Variable, next.Arguments[i]))];
        (ModelValue Variable, ModelValue Value)[] all = [.. loop.Kept.Select(static k => (k.Variable, k.Variable)), .. state];
        foreach ((ModelValue memory, ModelValue now) in all.Where(static a => a.Variable.Type == ModelType.Memory))
        {
            Dictionary<ModelValue, Own> renamed = Renamed(At(now, given), all.Where(static a => a.Variable.Type != ModelType.Memory), out _);
            foreach ((ModelValue one, Own what) in _in[memory])
            {
                if (!renamed.TryGetValue(one, out Own? still) || !IsOne(still, what)) _shared.Add(one);
                else if (still.IsShown && !what.IsShown) _shown.Add(one);
            }
        }
    }
}
