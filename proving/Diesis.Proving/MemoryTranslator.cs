// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Collections.Immutable;
using System.Linq;
using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <summary>What a value on the evaluation stack is, as the runtime tells them apart.</summary>
internal enum StackKind
{
    Int32,
    Int64,

    /// <summary><c>nint</c> and <c>nuint</c>, 64 bits.</summary>
    Native,
    Real,

    /// <summary>An object or null.</summary>
    Object,

    /// <summary>A reference to a place, or a pointer.</summary>
    Place,
    Struct,

    /// <summary>What the translator knows and a model has no word for: a type, a method, a field with data.</summary>
    Known,
}

/// <summary>A place in a variable of the method that is no place in memory: from which leaf on, and what is there.</summary>
internal sealed record VariablePlace(int Variable, int First, MemoryLayout Layout);

/// <summary>
/// A reference that was moved, and of which nobody has asked yet whether it stayed in its object. .NET promises nothing of one that did not: it may end the program where the code only takes the address of a field. An access asks for
/// more than that. So the question stands alone only where there is none.
/// </summary>
/// <param name="From">Where it was after that: an offset in bytes, or the number of a cell of an array.</param>
/// <param name="Beyond">How many bytes or cells it is behind that, in a field of what stands there.</param>
/// <param name="Array">For an array with cells, its type and how many cells an element has.</param>
internal sealed record PlaceMove(ModelValue From, int Beyond, (ModelValue Name, int? Each)? Array);

/// <summary>
/// Where the value of a struct comes from. .NET leaves out the variables, and the calls of small methods, through which a value goes on its way, and copies it in pieces from the place where it was read to the one where it is written.
/// </summary>
/// <param name="Place">The place, when this method has read it there.</param>
/// <param name="Slot">The type of which .NET keeps a value there. Null when nobody knows it.</param>
internal sealed record ValueSource(MemorySlot? Place, MemoryLayout? Slot)
{
    /// <summary>The method has made the value itself, or on more than one way. It has then a place of its own before it is written.</summary>
    public static ValueSource Own { get; } = new(null, null);
}

/// <summary>A value with so many parts that the evaluation stack of a model does not have them: what stood at a place at some time. Nobody can change that any more.</summary>
/// <param name="Memory">The memory at that time.</param>
/// <param name="Place">Where it stood.</param>
/// <param name="Layout">Its type.</param>
internal sealed record LargeValue(ModelValue Memory, MemorySlot Place, MemoryLayout Layout);

/// <summary>A value in a variable or on the evaluation stack.</summary>
/// <param name="Kind">What it is.</param>
/// <param name="Leaves">Its parts. Null where nothing was written yet.</param>
internal sealed record MemorySlot(StackKind Kind, ModelValue?[] Leaves)
{
    /// <summary>For a struct, and for a value in a variable.</summary>
    public MemoryLayout? Layout { get; init; }

    /// <summary>For a reference to a variable that stands in no memory. There are no leaves then.</summary>
    public VariablePlace? Variable { get; init; }

    /// <summary>For a reference: what is known to be there, because .NET has checked it or because the runtime makes sure of it. Null when nobody knows.</summary>
    public MemoryLayout? Safe { get; init; }

    /// <summary>
    /// For a reference: the type of which .NET keeps a value there. Two places for values of one struct are the same one or lie apart. Null when the code does not say it: a reference that was given another type, or that was moved by
    /// bytes, can lead into the middle of a value.
    /// </summary>
    public MemoryLayout? Slot { get; init; }

    /// <summary>For a reference: whether only the one who has given it says that it leads to a <see cref="Slot"/>.</summary>
    public bool IsSlotGiven { get; init; }

    /// <summary>For a reference: whether it leads into an object, and not to a variable of some method.</summary>
    public bool IsInObject { get; init; }

    /// <summary>For a struct: where .NET takes it from when it is written somewhere. Null when nobody knows.</summary>
    public ValueSource? Source { get; init; }

    /// <summary>For a reference that may have left its object.</summary>
    public PlaceMove? Moved { get; init; }

    /// <summary>For a reference: whether the collector does not move what it leads to, so that it can be a pointer.</summary>
    public bool IsPinned { get; init; }

    /// <summary>For <see cref="StackKind.Known"/>.</summary>
    public object? Known { get; init; }

    public ModelValue Single => Leaves[0]!;

    /// <summary>Whether two values are the same one.</summary>
    public bool Same(MemorySlot other)
        => Kind == other.Kind && Leaves.AsSpan().SequenceEqual(other.Leaves) && Variable == other.Variable && Equals(Known, other.Known) && Moved == other.Moved;
}

/// <summary>What the variables, the evaluation stack and the memory hold at one point of the code.</summary>
internal sealed class MemoryState(ModelValue memory, ModelValue? frame, MemoryVariables variables, List<MemorySlot> stack)
{
    private ModelValue _memory = memory;

    /// <summary>The memory of now. Each new one comes out of it: whoever changes an older one forgets what was written since then.</summary>
    /// <exception cref="NotModeledException">The new one comes out of an older one. The model would say something wrong, so there is none.</exception>
    public ModelValue Memory
    {
        get => _memory;
        set => _memory = ComesOutOf(value, _memory, []) ? value : throw new NotModeledException("a step that forgets what was written before it");
    }

    /// <summary>Goes on with a memory that does not come out of the one of now: that after a call, that where two ways meet, or that of an earlier time in which a value is read.</summary>
    public void GoOnWith(ModelValue memory) => _memory = memory;

    /// <summary>Whether a memory comes out of another one, whichever way is taken.</summary>
    private static bool ComesOutOf(ModelValue memory, ModelValue before, HashSet<ModelValue> seen)
    {
        while (memory != before)
        {
            if (memory.Operation == ModelOperation.Select)
            {
                if (!seen.Add(memory)) return true;
                if (!ComesOutOf(memory.Arguments[1], before, seen)) return false;
                memory = memory.Arguments[2];
            }
            else if (memory.Arguments.Count > 0 && memory.Arguments[0].Type == ModelType.Memory) memory = memory.Arguments[0];
            else return false;
        }
        return true;
    }

    /// <summary>The number of the object with those variables that stand in memory. Null when there are none.</summary>
    public ModelValue? Frame { get; } = frame;

    /// <summary>The numbers of those variables that are arrays of their own.</summary>
    public ImmutableArray<ModelValue> Rows { get; init; } = [];

    /// <summary>The memory as the method got it. Null unless the method asks for the address of something that stays where it is.</summary>
    public ModelValue? Begin { get; init; }

    /// <summary>Null for a variable that nobody reads any more, or that stands in memory.</summary>
    public MemoryVariables Variables { get; } = variables;

    public List<MemorySlot> Stack { get; } = stack;

    /// <summary>The handles that were made here and are not freed yet, each with the object that it holds in its place.</summary>
    public ImmutableDictionary<ModelValue, ModelValue> Pins { get; set; } = ImmutableDictionary<ModelValue, ModelValue>.Empty;

    /// <summary>
    /// The classes of objects that were made on the way to here. Two objects that are made on two ways have the same number, so this belongs to the way and not to the number.
    /// </summary>
    public ImmutableDictionary<ModelValue, KnownClass> Classes { get; set; } = ImmutableDictionary<ModelValue, KnownClass>.Empty;

    /// <summary>The variables with a handler of <c>$"..."</c> of which there may be a copy.</summary>
    public ImmutableHashSet<int> Copied { get; set; } = [];

    /// <summary>
    /// What was written into the arrays of objects that were made here and since then stood nowhere but on the evaluation stack and in variables of the method, by the number of the element. No other code has such an array, so a call changes
    /// nothing in it. An element that is not named is null. The first instruction that gives the array to somebody ends this. An object of <c>FormattableStringFactory.Create</c> has its format here under 0 and its array under 1.
    /// </summary>
    public ImmutableDictionary<ModelValue, ImmutableDictionary<ulong, ModelValue>> Filled { get; set; } = ImmutableDictionary<ModelValue, ImmutableDictionary<ulong, ModelValue>>.Empty;

    public MemoryState Copy() => new(Memory, Frame, Variables.Copy(), [.. Stack]) { Rows = Rows, Begin = Begin, Pins = Pins, Classes = Classes, Copied = Copied, Filled = Filled };

    /// <summary>The arrays that have the same in them on both of two ways.</summary>
    public static ImmutableDictionary<ModelValue, ImmutableDictionary<ulong, ModelValue>> FilledOfBoth(ImmutableDictionary<ModelValue, ImmutableDictionary<ulong, ModelValue>> a, ImmutableDictionary<ModelValue, ImmutableDictionary<ulong, ModelValue>> b)
        => ReferenceEquals(a, b) ? a : a.Where(p => b.TryGetValue(p.Key, out ImmutableDictionary<ulong, ModelValue>? there) && there.Count == p.Value.Count && p.Value.All(e => there.GetValueOrDefault(e.Key) == e.Value)).ToImmutableDictionary();

    /// <summary>Forgets what is in some of these arrays, and in those inside of them: somebody else has them from now on.</summary>
    public void Forget(IEnumerable<ModelValue> arrays)
    {
        foreach (ModelValue array in arrays)
        {
            if (!Filled.TryGetValue(array, out ImmutableDictionary<ulong, ModelValue>? inside)) continue;
            Filled = Filled.Remove(array);
            Forget(inside.Values);
        }
    }

    /// <summary>Takes over what is known of such arrays on each of some ways that meet here.</summary>
    public void KeepFilled(MemoryState[] ways)
    {
        Filled = ways.Select(static w => w.Filled).Aggregate(FilledOfBoth);
        if (Filled.IsEmpty) return;
        // What stands at one place on one way, and not on all, has another name from now on. Under that it can be written to as well.
        Forget([.. ways.SelectMany(w => Enumerable.Range(0, Variables.Length).SelectMany(v => Renamed(w.Variables[v], Variables[v])).Concat(Enumerable.Range(0, Stack.Count).SelectMany(k => Renamed(w.Stack[k], Stack[k]))))]);

        static IEnumerable<ModelValue> Renamed(MemorySlot? before, MemorySlot? now)
            => before is null || now is null ? [] : before.Leaves.Where((leaf, i) => i >= now.Leaves.Length || leaf != now.Leaves[i]).OfType<ModelValue>();
    }

    /// <summary>The handles that are there on both of two ways.</summary>
    public static ImmutableDictionary<ModelValue, ModelValue> PinsOfBoth(ImmutableDictionary<ModelValue, ModelValue> a, ImmutableDictionary<ModelValue, ModelValue> b)
        => ReferenceEquals(a, b) ? a : a.Where(p => b.TryGetValue(p.Key, out ModelValue? held) && held == p.Value).ToImmutableDictionary();

    /// <summary>The classes that are the same on both of two ways.</summary>
    public static ImmutableDictionary<ModelValue, KnownClass> ClassesOfBoth(ImmutableDictionary<ModelValue, KnownClass> a, ImmutableDictionary<ModelValue, KnownClass> b)
        => ReferenceEquals(a, b) ? a : a.Select(p => (p.Key, Known: b.GetValueOrDefault(p.Key)?.With(p.Value))).Where(static p => p.Known is not null).ToImmutableDictionary(static p => p.Key, static p => p.Known!);
}

/// <summary>What is known of an object because it was made here.</summary>
/// <param name="Type">Its class.</param>
/// <param name="Runs">For a delegate, the method that it calls.</param>
/// <param name="OrNull">Whether there may be no object.</param>
/// <param name="IsStrict">For an encoding, whether it throws for what it does not have.</param>
/// <param name="Length">For an array or a text, how many elements it has.</param>
/// <param name="Units">For a text, its characters.</param>
/// <param name="IsBeingMade">For a text, whether .NET still writes to it. Nobody has it as a text until then.</param>
internal sealed record KnownClass(CilType Type, CilMethod? Runs = null, bool OrNull = false, ModelValue? IsStrict = null, ModelValue? Length = null, ModelValue? Units = null, bool IsBeingMade = false)
{
    /// <summary>What is known of an object that is this one on one way and another one on another way. Null when they have nothing in common.</summary>
    public KnownClass? With(KnownClass other)
        => CodeLibrary.IsOne(Type, other.Type) && Equals(Runs, other.Runs) && OrNull == other.OrNull && IsStrict == other.IsStrict ? this with { Length = Length == other.Length ? Length : null, Units = Units == other.Units ? Units : null, IsBeingMade = IsBeingMade || other.IsBeingMade } : null;
}

/// <summary>Goes on at a block of the code. No finished model has one.</summary>
internal sealed class MemoryJump(int target, MemoryState state) : ModelStep
{
    public int Target { get; } = target;

    public MemoryState State { get; } = state;
}

/// <summary>
/// Follows the instructions of a method with one memory that all objects stand in, and writes down what it does.
/// </summary>
/// <remarks>
/// <para>
/// The other translator gives each parameter a content of its own, and refuses a method where two names could lead to one thing. Here an object is a number and a reference is an object, a cell of it and an offset, so two names for one
/// thing are two equal values. What is not known to be inside of an object is asked for in the model, and leads to <c>lost</c> when it is not.
/// </para>
/// <para>
/// As there, only instructions with an exact meaning are followed, and everything else ends the translation with a <see cref="NotModeledException"/>. What is assumed of the memory at the beginning is listed in
/// <c>proving/docs/compiled-code.md</c>.
/// </para>
/// </remarks>
internal sealed partial class MemoryTranslator
{
    /// <summary>A variable has to stand in memory, since a reference to it leaves the method or is compared or chosen. The method is followed again then.</summary>
    private sealed class NeedsPlace(int variable) : Exception
    {
        public int Variable { get; } = variable;
    }

    /// <summary>The memory at the beginning has to be known everywhere. The method is followed again then.</summary>
    private sealed class NeedsBegin(Beginning what) : Exception
    {
        public Beginning What => what;
    }

    /// <summary>What a method does with the memory that it gets, before its first instruction.</summary>
    [Flags]
    private enum Beginning
    {
        Nothing = 0,

        /// <summary>It is there until the end.</summary>
        IsKept = 1,

        /// <summary>Every answer depends on it, and on what the method is given.</summary>
        IsTold = 2,

        /// <summary>Nothing. But the method makes an object that says itself which interfaces it has, so for an object of an unknown class nobody can rule that out.</summary>
        MakesOneThatSaysItself = 4,
    }

    /// <summary>The ways that lead to a block cannot be brought together there. The method is followed again then, and each of them ends there.</summary>
    private sealed class NeedsEnd(int block, NotModeledException reason) : Exception
    {
        public int Block { get; } = block;

        public NotModeledException Reason { get; } = reason;
    }

    /// <summary>A part of a variable in the rounds of the loop that begins with a block.</summary>
    private readonly record struct Turn(int Block, int Variable, int Leaf);

    private readonly CilMethod _method;
    private readonly MemoryCode _code;
    private readonly CodeBlocks _blocks;
    private readonly LayoutsOfMethod _layouts;

    /// <summary>The layouts of types, and the condition that goes with some of them.</summary>
    private readonly struct LayoutsOfMethod(MemoryLayouts all, HashSet<ConditionKind> conditions)
    {
        public MemoryLayout Of(CilType type) => Noted(all.Of(type));

        public MemoryLayout OfObject(CilType type) => Noted(all.OfObject(type));

        public MemoryLayout OfStatics(CilType type) => Noted(all.OfStatics(type));

        private MemoryLayout Noted(MemoryLayout layout)
        {
            if (layout.IsOfProcessor) conditions.Add(ConditionKind.LongVectors);
            return layout;
        }
    }
    private readonly ModelValues _values = new();
    private readonly StepPlace _root = new(null);
    private readonly MemoryLayout _returns;
    private readonly ModelType _result;

    /// <summary>For each variable that stands in memory, the number of its first cell.</summary>
    private readonly Dictionary<int, int> _homes = [];

    /// <summary>The cells of these variables.</summary>
    private readonly List<int> _cells = [];

    /// <summary>For each variable that is an array of its own, which one of them it is. Its cells do not stand among the others.</summary>
    private readonly Dictionary<int, int> _rows = [];

    /// <summary>For each variable of whose address the method makes a number, what stands at that place.</summary>
    private readonly Dictionary<int, MemoryLayout> _asNumbers = [];

    /// <summary>For each block that is still to be followed, the places that lead there.</summary>
    private readonly SortedDictionary<int, List<StepPlace>> _open = [];

    /// <summary>For each value that a loop hands on, where a round has it.</summary>
    private readonly Dictionary<LoopStep, List<Func<MemoryState, ModelValue?>>> _handedOn = [];

    private readonly HashSet<ConditionKind> _conditions = [];

    /// <summary>What is known to change from one round to the next. Of all other references it is taken that they stay in their cell, and at the end of a round that is looked at.</summary>
    private readonly IReadOnlySet<Turn> _turns;

    /// <summary>The references that lead to another object or another cell in the next round of a loop, as this run has found. The method is followed again then.</summary>
    private readonly HashSet<Turn> _moreTurns = [];

    /// <summary>The variables of which a reference is moved from one element to the next, as this run has found. Each has to be an array of its own, and the method is followed again then.</summary>
    private readonly HashSet<int> _moreRows = [];

    /// <summary>The variables that have to stand in memory, as this run has found. Each of them is put there at once, so that the run finds the others as well, and the method is followed again then.</summary>
    private readonly SortedSet<int> _morePlaces = [];

    /// <summary>Whether this run is only there to find more of these. Nothing else that it says counts.</summary>
    private bool HasMore => _moreTurns.Count + _moreRows.Count + _morePlaces.Count > 0;

    private readonly Beginning _begin;

    /// <summary>The arrays that the method gives back to an <c>ArrayPool</c>.</summary>
    private readonly HashSet<ModelValue> _givenBack = [];

    /// <summary>The blocks before which every way ends, with the reason. Null as long as a method has a model that says all of it, or none.</summary>
    private readonly IReadOnlyDictionary<int, NotModeledException>? _ends;

    private MemoryTranslator(MemoryCode code, CodeBlocks blocks, IEnumerable<int> homes, IReadOnlySet<int> rows, IReadOnlySet<Turn> turns, Beginning begin, IReadOnlyDictionary<int, NotModeledException>? ends, IReadOnlyDictionary<int, NotModeledException> stops)
    {
        _ends = ends;
        _stops = stops;
        _isAskedAbout = [.. code.Ordered.Values.SelectMany(static c => c.Operands.Append(c.Statement).Append(c.Call).Concat(c.Stored.Select(static s => s.Behind)))];
        _turns = turns;
        _begin = begin;
        _code = code;
        _blocks = blocks;
        _method = code.Method.With(code.Arrivals);
        _layouts = new LayoutsOfMethod(_method.Assembly.Library.MemoryLayouts, _conditions);
        _returns = _layouts.Of(_method.Signature.ReturnType);
        _result = ResultOf(_returns);
        _reserves = rows.Count > 0 || code.Instructions.Exists(static i => i.Operation == ILOpCode.Localloc);
        foreach (int variable in homes)
        {
            if (rows.Contains(variable))
            {
                _homes.Add(variable, 0);
                _rows.Add(variable, _rows.Count);
                continue;
            }
            _homes.Add(variable, _cells.Count);
            _cells.AddRange(LayoutOf(variable).Cells);
        }
    }

    /// <summary>The type of a value in a model: one number for each part.</summary>
    private static ModelType ResultOf(MemoryLayout layout) => ModelType.TupleOf([.. layout.Leaves.Select(static l => l.Type)]);

    /// <exception cref="NotModeledException">Something in the method has no exact model.</exception>
    public static MethodModel Translate(CilMethod method)
    {
        try
        {
            return Followed(method);
        }
        catch (Exception fault) when (fault is ArgumentException or InvalidOperationException or IndexOutOfRangeException or NullReferenceException or InvalidCastException or KeyNotFoundException)
        {
            // A fault of the translator is no reason to say nothing about the other methods. It has its own name, so that somebody looks for it.
            throw new NotModeledException($"a fault of the translator ({fault.GetType().Name})", method.Display);
        }
    }

    private static MethodModel Followed(CilMethod method)
    {
        MemoryCode code = MemoryCode.Read(method, HasMeaning);
        CodeBlocks blocks = Read();
        if (blocks.JumpIntoLoop is not null)
        {
            var copiedFrom = new Dictionary<int, int>();
            // When there are too many ways into it, a model ends where they meet.
            if (new LoopEntries(code.Instructions, copiedFrom, Handlers).MakeSingle()) code.Copied(copiedFrom);
            else code = MemoryCode.Read(method, HasMeaning);
            var ended = new HashSet<int>();
            for (blocks = Read(); blocks.JumpIntoLoop is { } entry; blocks = Read())
            {
                var why = new NotModeledException("a jump into the middle of a loop", method.Display);
                if (!method.Assembly.Library.IsOfProgram(method.Assembly) || !ended.Add(entry)) throw why;
                code.EndAt(entry, why);
            }
        }
        // Of what has very many parts there is only the place.
        var homes = new SortedSet<int>(Enumerable.Range(0, code.Variables.Count).Where(v => method.Assembly.Library.MemoryLayouts.IsOnlyPlace(code.Variables[v].Type)));
        var rows = new HashSet<int>();
        var turns = new HashSet<Turn>();
        Beginning begin = Beginning.Nothing;
        Dictionary<int, NotModeledException>? ends = null;
        var stops = new Dictionary<int, NotModeledException>();
        while (true)
        {
            var now = new MemoryTranslator(code, blocks, homes, rows, turns, begin, ends, stops);
            try
            {
                MethodModel model = now.Run();
                if (!now.HasMore) return model;
            }
            catch (Exception) when (now.HasMore)
            {
                // It can come from what was taken for known and is not so.
            }
            catch (NotModeledException) when (ends is null && method.Assembly.Library.IsOfProgram(method.Assembly))
            {
                // What the method does up to there can be said. Of a method of .NET that would be about the inside of one release.
                ends = [];
            }
            catch (NeedsEnd need)
            {
                if (!ends!.TryAdd(need.Block, need.Reason)) throw new InvalidOperationException("No way goes on at this block.");
            }
            catch (NeedsStop need)
            {
                if (need.Offset < 0 || !method.Assembly.Library.IsOfProgram(method.Assembly)) throw need.Reason;
                ends ??= [];
                if (!stops.TryAdd(need.Offset, need.Reason)) throw new InvalidOperationException("No way goes on at this instruction.");
            }
            catch (NeedsPlace need)
            {
                if (!homes.Add(need.Variable)) throw new InvalidOperationException("A variable that stands in memory has a place there.");
            }
            catch (NeedsBegin need)
            {
                if (begin.HasFlag(need.What)) throw new InvalidOperationException("This is known at the beginning.");
                begin |= need.What;
            }
            if (now._moreTurns.Overlaps(turns) || now._moreRows.Overlaps(rows) || now._morePlaces.Overlaps(homes)) throw new InvalidOperationException("A reference that changes is handed on, and a variable that stands in memory has a place there.");
            turns.UnionWith(now._moreTurns);
            homes.UnionWith(now._morePlaces);
            rows.UnionWith(now._moreRows);
        }

        int[] Handlers(int offset) => [.. code.StartsAt(offset)];

        CodeBlocks Read() => new(code.Instructions, 0, code.Variables.Count, 0, method.Display, code.HasHandlers ? Handlers : null);
    }

    private MethodModel Run()
    {
        ModelValue memory = _values.Variable(ModelType.Memory, "m");
        List<ModelValue> parameters = [memory, .. ParametersForTypes()];
        var given = new MemorySlot[_code.Parameters];
        for (int i = 0; i < given.Length; i++)
        {
            MemoryLayout layout = LayoutOf(i);
            string name = _code.Variables[i].Name ?? $"argument{i + 1}";
            ModelValue[] leaves = [.. layout.Leaves.Select(l => _values.Variable(l.Type, l.Name is null ? name : $"{name}_{l.Name.Replace('.', '_')}"))];
            parameters.AddRange(leaves);
            for (int leaf = 0; leaf < leaves.Length; leaf++) if (layout.Leaves[leaf].Kind is LeafKind.Object or LeafKind.Place && layout.TypeOf(leaf) is { } type) _notes.Given.TryAdd(leaves[leaf], type);
            given[i] = InVariable(layout, leaves) with { Source = new ValueSource(null, layout), Slot = ReferredBy(_code.Variables[i].Type), IsSlotGiven = true };
            // What a pointer leads to stays where it is, as long as the method runs.
            if (IsPointer(layout.Type)) _fixed.Add(leaves[0]);
            if (i == 0 && !_method.IsStatic && layout.IsObject) _this = leaves[0];
            if (layout.IsObject) _given.Add(leaves[0]);
        }
        if (HasTwoHandlers(Enumerable.Range(0, given.Length).Select(LayoutOf))) throw new NotModeledException(TwoHandlers, _method.Display);
        if (_begin.HasFlag(Beginning.IsTold))
        {
            var told = new MemoryState(memory, null, new MemoryVariables(0), []);
            Tell(memory, told);
            Tell(Name(_method.Assembly.Library.NameOf(_method) ?? throw new NotModeledException("a method that nobody can tell from others", _method.Display)), told);
            foreach (ModelValue parameter in parameters.Skip(1)) Tell(parameter, told);
            memory = told.Memory;
        }
        ModelValue? frame = null;
        if (_homes.Count > 0 || _reserves) frame = Of("top", memory);
        if (_homes.Count > _rows.Count) memory = Of("push", memory, _values.Cells(MemoryLayout.TextOf(_cells)));
        var rows = new List<ModelValue>();
        foreach (int variable in _rows.OrderBy(static r => r.Value).Select(static r => r.Key))
        {
            (CilType type, MemoryLayout element, int count) = RowIn(variable)!.Value;
            rows.Add(Of("top", memory));
            memory = Of("pushArray", memory, NameOf(type), _values.Cells(MemoryLayout.TextOf(element.Cells)), _values.Literal(32, (ulong)count));
        }
        var state = new MemoryState(memory, frame, new MemoryVariables(_code.Variables.Count), []) { Rows = [.. rows], Begin = _begin.HasFlag(Beginning.IsKept) ? parameters[0] : null };
        for (int i = 0; i < _code.Variables.Count; i++)
        {
            if (i < given.Length)
            {
                if (_homes.ContainsKey(i)) Write(state, HomeOf(state, i), LayoutOf(i), given[i].Leaves, given[i].Source);
                else state.Variables[i] = given[i];
                NoteSealed(given[i], state);
                continue;
            }
            // Of a local that nobody reads before it is written, the type does not matter.
            if (!_homes.ContainsKey(i) && !_blocks.IsLive(0, i)) continue;
            // The way ends where the method touches it.
            if (_ends is not null && !HasLayout(i)) continue;
            MemoryLayout layout = LayoutOf(i);
            if (!_homes.ContainsKey(i)) state.Variables[i] = layout.Type.Text == Interpolation ? InVariable(layout, NewHandler(Number(0))) with { Source = ValueSource.Own } : _code.Variables[i].IsZero ? InVariable(layout, Zeros(layout)) with { Source = ValueSource.Own } : InVariable(layout, Unwritten(layout)) with { Source = ValueSource.Own };
            else if (!_code.Variables[i].IsZero) Forget(state, i);
        }

        StepPlace first = _root;
        TakeOwnLock(_method.IsStatic ? null : given[0].Leaves[0], state, ref first);
        first.Step = new MemoryJump(0, state);
        _open.Add(0, [first]);
        while (_open.Count > 0)
        {
            (int target, List<StepPlace> places) = _open.First();
            _open.Remove(target);
            try
            {
                if (_ends is not null && _ends.TryGetValue(target, out NotModeledException? why)) EndBefore(target, places, why);
                else Follow(target, places);
            }
            catch (Exception fault) when (HasMore && fault is NotModeledException or NeedsPlace or NeedsEnd or NeedsStop)
            {
                // Other ways can show more.
            }
            catch (NotModeledException problem) when (_ends is not null)
            {
                throw new NeedsEnd(target, problem);
            }
        }
        AskOrderWhereNoWayCame();
        MoveWhatStays(_root);
        MethodTranslator.OrderParameters(_root);
        HandNamesOn();
        return new MethodModel(_method, parameters, ModelType.EndOf(_result), _root, [.. parameters.Select(static p => (ModelValue?)p)], [], false, false, [], []) { IsInMemory = true, GivenBackToPool = _givenBack, IsForOneThread = _conditions.Contains(ConditionKind.OneThread), RentsArrays = _conditions.Contains(ConditionKind.ReturnedArrays), PassesStructs = _conditions.Contains(ConditionKind.StructsApart), KeepsOperands = _conditions.Contains(ConditionKind.OperandsKept), HasLongVectors = _conditions.Contains(ConditionKind.LongVectors), AsksCulture = _conditions.Contains(ConditionKind.PlainCulture), AsksForInterfaces = _conditions.Contains(ConditionKind.InterfacesByClass), ShowsAddresses = _conditions.Contains(ConditionKind.AddressesEnd), VariablesOfFrame = [.. _homes.Where(h => !_rows.ContainsKey(h.Key)).Select(h => (h.Value, LayoutOf(h.Key).Cells.Length))], StartedTypes = _started, Notes = _notes };
    }

    private NotModeledException Refuse(string construct, CilInstruction instruction)
    {
        CodeOrigin origin = _code.OriginOf(instruction);
        return new NotModeledException(construct, origin.Method.Display, origin.Offset);
    }

    // ---- values ---------------------------------------------------------------------------

    private readonly Dictionary<int, MemoryLayout> _variableLayouts = [];

    /// <summary>Whether it is known how a variable stands in memory.</summary>
    private bool HasLayout(int variable)
    {
        try
        {
            LayoutOf(variable);
            return true;
        }
        catch (NotModeledException)
        {
            return false;
        }
    }

    private MemoryLayout LayoutOf(int variable)
    {
        if (!_variableLayouts.TryGetValue(variable, out MemoryLayout? layout)) _variableLayouts.Add(variable, layout = _layouts.Of(_code.Variables[variable].Type));
        return layout;
    }

    private readonly ModelNotes _notes = new();

    private ModelValue Of(string function, params ModelValue[] arguments)
    {
        ModelValue value = _values.Calculate(RealFunction.OfMemory(function), arguments);
        // An instruction can read or write the same, and say of it in which field it is.
        if (function is "readObject" or "readPlace" or "writeObject" or "writePlace") _notes.Add(value, MemoryAccess.Unknown);
        return value;
    }

    /// <summary>Reads or writes an object or a place where the instruction says it, and notes what it says.</summary>
    /// <param name="function">What is done.</param>
    /// <param name="layout">The type of all that the instruction reads or writes.</param>
    /// <param name="leaf">Which part of it this is.</param>
    /// <param name="arguments">The memory, where in it, and what is written.</param>
    private ModelValue Noted(string function, MemoryLayout layout, int leaf, params ModelValue[] arguments)
    {
        ModelValue value = _values.Calculate(RealFunction.OfMemory(function), arguments);
        _notes.Add(value, AccessBy(_now, layout, leaf));
        return value;
    }

    private MemoryAccess AccessBy(CilInstruction instruction, MemoryLayout layout, int leaf)
    {
        switch (instruction.Operation)
        {
            case ILOpCode.Ldfld or ILOpCode.Stfld or ILOpCode.Ldsfld or ILOpCode.Stsfld:
            {
                (CilType owner, CodeAssembly assembly, FieldDefinitionHandle field, _) = FieldAt(instruction);
                if (!layout.IsObject) return new MemoryAccess(owner, null, layout.Leaves[leaf].Kind == LeafKind.Object ? layout.TypeOf(leaf) : null);
                ClassesGiven.Answer answer = assembly.Library.ClassesGiven.In(assembly, field, owner.Arguments);
                return new MemoryAccess(owner, (assembly, field)) { Classes = answer.IsKnown ? answer.Classes : null, Codes = answer.IsKnown ? answer.Codes : [] };
            }
            case (>= ILOpCode.Ldelem_i1 and <= ILOpCode.Ldelem_ref) or ILOpCode.Ldelem or (>= ILOpCode.Stelem_i and <= ILOpCode.Stelem_ref) or ILOpCode.Stelem:
                return new MemoryAccess(AnyArray);
            default:
                return MemoryAccess.Unknown;
        }
    }

    /// <summary>Stands for an array of any type.</summary>
    private CilType AnyArray => field ??= _method.Assembly.Types.GetSZArrayType(_method.Assembly.Types.GetPrimitiveType(PrimitiveTypeCode.Object));

    private ModelValue Number(ulong number) => _values.Literal(64, number);

    private ModelValue Zero(MemoryLeaf leaf) => leaf.Kind == LeafKind.Real ? _values.Real(leaf.Type, 0) : _values.Literal(leaf.Width, 0);

    private ModelValue?[] Zeros(MemoryLayout layout) => [.. layout.Leaves.Select(Zero)];

    /// <summary>What a variable has that .NET does not clear. References are always cleared.</summary>
    private ModelValue?[] Unwritten(MemoryLayout layout) => [.. layout.Leaves.Select(l => l.Kind is LeafKind.Object or LeafKind.Place ? Zero(l) : null)];

    /// <summary>A value as a variable of its type holds it.</summary>
    private static MemorySlot InVariable(MemoryLayout layout, ModelValue?[] leaves) => new(KindOf(layout), leaves) { Layout = layout };

    private static StackKind KindOf(MemoryLayout layout)
        => layout.IsStruct ? StackKind.Struct : layout.IsObject ? StackKind.Object : layout.IsPlace ? StackKind.Place
            : layout.Leaves is not [var leaf] ? StackKind.Struct : leaf.Kind == LeafKind.Real ? StackKind.Real : leaf.Width < 64 ? StackKind.Int32
            : layout.Type.Primitive is PrimitiveTypeCode.IntPtr or PrimitiveTypeCode.UIntPtr ? StackKind.Native : StackKind.Int64;

    /// <summary>A value of a type as it is on the stack, where every number has 32 or 64 bits.</summary>
    private MemorySlot OnStack(MemoryLayout layout, ModelValue?[] leaves, CilInstruction instruction)
    {
        StackKind kind = KindOf(layout);
        if (kind != StackKind.Struct && leaves.Contains(null)) throw Refuse("a variable that is read before it is written", instruction);
        return new MemorySlot(kind, kind == StackKind.Int32 ? [Widen(leaves[0]!, layout.IsSigned)] : leaves) { Layout = layout };
    }

    /// <summary>A short number with 32 bits. A choice between two known numbers is one between the longer ones.</summary>
    private ModelValue Widen(ModelValue value, bool signed)
        => value.Operation == ModelOperation.Select && value.Type.Width < 32 && IsKnownChoice(value)
            ? _values.Select(value.Arguments[0], Widen(value.Arguments[1], signed), Widen(value.Arguments[2], signed)) : _values.Resize(value, 32, signed);

    private static bool IsKnownChoice(ModelValue value) => value.IsLiteral || (value.Operation == ModelOperation.Select && IsKnownChoice(value.Arguments[1]) && IsKnownChoice(value.Arguments[2]));

    /// <summary>A value from the stack as a variable, a field or an element of a type holds it.</summary>
    private ModelValue?[] Narrow(MemorySlot value, MemoryLayout layout, CilInstruction instruction)
    {
        StackKind into = KindOf(layout);
        if (value.Kind == StackKind.Known) throw Refuse(KnownText(value), instruction);
        if (value.Variable is { } variable) throw new NeedsPlace(variable.Variable);
        // A variable that .NET does not clear stays without a value until somebody writes it.
        if (into == value.Kind && value.Leaves.Contains(null) && into != StackKind.Struct) return value.Leaves;
        if (layout is { IsStruct: true, IsUnknown: true } && value.Kind is StackKind.Int32 or StackKind.Int64) return [_values.Resize(value.Single, 64, signed: true)];
        if (IsOfMissing(value) && into is StackKind.Int32 or StackKind.Int64 && value.Leaves[0] is { } number) value = new MemorySlot(into, [_values.Resize(number, into == StackKind.Int32 ? 32 : 64, signed: false)]);
        // `(void*)0`
        if (into == StackKind.Place && value.Kind == StackKind.Native && IsNumber(value.Single) && value.Single.Literal == 0) return NullPlace().Leaves;
        // A native number and an int are one another's: .NET makes the longer one of the shorter.
        if (into == StackKind.Native && value.Kind == StackKind.Int32) return [_values.Resize(value.Single, 64, signed: true)];
        if (into == StackKind.Native && value.Kind == StackKind.Int64) return value.Leaves;
        if (into == StackKind.Int64 && value.Kind == StackKind.Native) return value.Leaves;
        if (into != value.Kind) throw Refuse(value.Kind == StackKind.Place ? "a reference as a number" : "a value of another type than its variable", instruction);
        if (into == StackKind.Struct && !layout.BeginsWith(value.Layout!, 0)) throw Refuse("a struct of another type than its variable", instruction);
        if (into == StackKind.Real && value.Single.Type != layout.Leaves[0].Type) throw Refuse("a calculation with a float and a double", instruction);
        return into == StackKind.Int32 ? [_values.Resize(value.Single, layout.Leaves[0].Width, signed: false)] : value.Leaves;
    }

    /// <summary>Whether it is a value of a struct of a library whose file is not there. Where the code calculates with it, it is an enum.</summary>
    private static bool IsOfMissing(MemorySlot value) => value is { Kind: StackKind.Struct, Layout: { IsUnknown: true, IsStruct: true } };

    /// <summary>Such an enum as the number that an instruction takes. How long it is, only the other number says.</summary>
    private MemorySlot NumberOfEnum(MemorySlot value, StackKind like, MemoryState state, CilInstruction instruction)
        => !IsOfMissing(value) ? value : Written(value.Leaves, state, instruction)[0] is var number && like == StackKind.Int32 ? new MemorySlot(StackKind.Int32, [_values.Resize(number, 32, signed: false)]) : new MemorySlot(StackKind.Int64, [number]);

    /// <summary>The struct of a library whose file is not there to which a reference leads. For an enum, the instruction says only how long its number is.</summary>
    private MemoryLayout? MissingAt(MemorySlot place)
        => place.Variable is { Layout: { IsUnknown: true, IsStruct: true } own } ? own : place.Safe is { IsUnknown: true, IsStruct: true } safe ? safe
            : place.Layout?.Type is { Element: { } to } from && (from.IsPlace || IsPointer(from)) && ReferredBy(from) is { IsUnknown: true, IsStruct: true } said ? said : null;

    private static string KnownText(MemorySlot value) => value.Known switch
    {
        CilType => "a type as a value",
        CilMethod or VirtualCode => "the address of a method",
        LargeValue => "a value with more than 256 parts",
        SeenAs => AsAnotherClass,
        _ => "a value of which no model speaks",
    };

    private ModelValue Plus(ModelValue a, ModelValue b)
    {
        if (a.IsLiteral && b.IsLiteral) return _values.Literal(a.Type.Width, a.Literal + b.Literal);
        if (a.IsLiteral && a.Literal == 0) return b;
        return b.IsLiteral && b.Literal == 0 ? a : _values.Binary(ModelOperation.Add, a, b);
    }

    private ModelValue Times(ModelValue a, ulong b)
        => a.IsLiteral ? _values.Literal(a.Type.Width, a.Literal * b) : b == 1 ? a : _values.Binary(ModelOperation.Multiply, a, _values.Literal(a.Type.Width, b));

    /// <summary>The number of a cell some cells further on.</summary>
    private ModelValue CellAfter(ModelValue cell, int more, string? name = null)
        => cell.Operation == ModelOperation.CellNumber ? more == 0 && name is null ? cell : _values.CellNumber((ulong)cell.Literal + (ulong)more, name is null ? cell.Name! : $"{cell.Name}.{name}")
            : Plus(cell, Number((ulong)more));

    // ---- places ---------------------------------------------------------------------------

    /// <param name="object">The object.</param>
    /// <param name="cell">One of its cells.</param>
    /// <param name="offset">How many bytes behind the beginning of that.</param>
    /// <param name="safe">The type of the field, element or variable that .NET has there. Null when nobody knows it.</param>
    private static MemorySlot PlaceAt(ModelValue @object, ModelValue cell, ModelValue offset, MemoryLayout? safe) => new(StackKind.Place, [@object, cell, offset]) { Safe = safe, Slot = safe };

    private MemorySlot NullPlace() => PlaceAt(Number(0), Number(0), Number(0), null) with { IsPinned = true };

    /// <summary>Where a variable stands in memory.</summary>
    private MemorySlot HomeOf(MemoryState state, int variable)
        => PlaceAt(_rows.TryGetValue(variable, out int row) ? state.Rows[row] : state.Frame!, _values.CellNumber((ulong)_homes[variable], _code.Variables[variable].Name ?? "a value"), Number(0), LayoutOf(variable));

    /// <summary>Gives a variable a place in memory from here on, in a run that only looks for what else has to have one.</summary>
    /// <returns>False when the run cannot do that.</returns>
    private bool PutInPlace(int variable, MemoryState state)
    {
        if (state.Frame is null || !_homes.TryAdd(variable, _cells.Count)) return false;
        _cells.AddRange(LayoutOf(variable).Cells);
        _morePlaces.Add(variable);
        PutInPlace(state);
        return true;
    }

    /// <summary>Moves what a state has in such variables to their places.</summary>
    private void PutInPlace(MemoryState state)
    {
        if (_morePlaces.Count == 0) return;
        foreach (int variable in _morePlaces)
        {
            if (state.Variables[variable] is not { } value) continue;
            state.Variables[variable] = null;
            if (value.Variable is null && value.Kind != StackKind.Known) Write(state, HomeOf(state, variable), LayoutOf(variable), value.Leaves, value.Source);
        }
        for (int v = 0; v < state.Variables.Length; v++) if (Moved(state.Variables[v]) is { } there) state.Variables[v] = there;
        for (int k = 0; k < state.Stack.Count; k++) if (Moved(state.Stack[k]) is { } there) state.Stack[k] = there;

        MemorySlot? Moved(MemorySlot? value)
        {
            if (value?.Variable is not { } place || !_morePlaces.Contains(place.Variable)) return null;
            MemorySlot home = HomeOf(state, place.Variable);
            MemoryLayout all = LayoutOf(place.Variable);
            return PlaceAt(home.Leaves[0]!, place.First == 0 || place.First >= all.Leaves.Length ? home.Leaves[1]! : CellAfter(home.Leaves[1]!, all.Leaves[place.First].Cell), Number(0), place.Layout) with { Layout = value.Layout };
        }
    }

    /// <summary>What a variable is as an array: the elements of an <c>[InlineArray]</c>, or only itself.</summary>
    /// <returns>Null for one that is only bytes, in which a reference can be moved anyhow, and for one that no array can have in it.</returns>
    private (CilType Array, MemoryLayout Element, int Count)? RowIn(int variable)
    {
        MemoryLayout layout = LayoutOf(variable);
        if (layout.IsBytes || layout.HasPlaces) return null;
        (MemoryLayout element, int count) = layout.Times is { } times ? (layout.Fields.Values.Single().Layout, times) : (layout, 1);
        return (_method.Assembly.Types.GetSZArrayType(MemoryLayouts.Unmarked(element.Type)), element, count);
    }

    /// <summary>How many cells there are in a variable that is an array of a type. Null when the object is no such variable.</summary>
    private int? CellsInRow(ModelValue on, CilType array, MemoryState state)
    {
        int row = state.Rows.IndexOf(on);
        return row >= 0 && RowIn(_rows.First(r => r.Value == row).Key) is var (type, element, count) && type.SameAs(array) ? element.Cells.Length * count : null;
    }

    /// <summary>Makes a variable an array of its own, when a place leads to an element of it. Then it is known where the row ends.</summary>
    private void AskForRow(ModelValue on, ModelValue cell, MemoryState state)
    {
        if (on != state.Frame || !(cell.IsLiteral || cell.Operation == ModelOperation.CellNumber)) return;
        foreach ((int variable, int first) in _homes)
        {
            if (_rows.ContainsKey(variable) || cell.Literal < (ulong)first || RowIn(variable) is not var (_, element, count)) continue;
            int at = (int)(cell.Literal - (ulong)first);
            if (at < element.Cells.Length * count && at % element.Cells.Length == 0) _moreRows.Add(variable);
        }
    }

    private void Forget(MemoryState state, int variable)
    {
        MemoryLayout layout = LayoutOf(variable);
        for (int i = 0; i < layout.Cells.Length; i++)
            if (layout.Cells[i] > 0)
                state.Memory = Of("forget", state.Memory, HomeOf(state, variable).Leaves[0]!, _values.CellNumber((ulong)(_homes[variable] + i), _code.Variables[variable].Name ?? "a value"), Number(0), Number((ulong)layout.Cells[i]));
    }

    /// <summary>What stands at a place. A place of which nobody knows that it is inside of an object is asked for first.</summary>
    private ModelValue?[] Read(MemoryState state, MemorySlot place, MemoryLayout layout, ref StepPlace? at)
    {
        if (place.Variable is { } variable)
        {
            if (!variable.Layout.BeginsWith(layout, 0)) throw new NeedsPlace(variable.Variable);
            MemorySlot there = state.Variables[variable.Variable]!;
            // A variable can have what a model has no word for, or a reference to another variable.
            if (there.Kind == StackKind.Known) throw new NotModeledException(KnownText(there), _method.Display);
            if (there.Variable is { } other) throw new NeedsPlace(other.Variable);
            ModelValue?[] own = there.Leaves[variable.First..(variable.First + layout.Leaves.Length)];
            return own.Contains(null) && KindOf(layout) != StackKind.Struct ? throw new NeedsPlace(variable.Variable) : own;
        }
        if (!Ask(state, place, layout, ref at)) return Zeros(layout);
        return ReadAt(state.Memory, place, layout);
    }

    private ModelValue?[] ReadAt(ModelValue memory, MemorySlot place, MemoryLayout layout)
    {
        (ModelValue on, ModelValue cell, ModelValue offset) = (place.Leaves[0]!, place.Leaves[1]!, place.Leaves[2]!);
        var leaves = new ModelValue?[layout.Leaves.Length];
        for (int i = 0; i < leaves.Length; i++)
        {
            MemoryLeaf leaf = layout.Leaves[i];
            ModelValue own = CellAfter(cell, leaf.Cell, leaf.Cell == 0 ? null : leaf.Name);
            switch (leaf.Kind)
            {
                case LeafKind.Object:
                    leaves[i] = Noted("readObject", layout, i, memory, on, own);
                    break;
                case LeafKind.Place:
                    ModelValue whole = Noted("readPlace", layout, i, memory, on, own);
                    for (int k = 0; k < 3; k++) leaves[i + k] = _values.Part(whole, k);
                    if (layout.TypeOf(i) is { } type && IsPointer(type)) _readAsPointer.Add(leaves[i]!);
                    i += 2;
                    break;
                default:
                    ModelValue number = Of("read" + leaf.Width.ToString(System.Globalization.CultureInfo.InvariantCulture), memory, on, own, Plus(offset, Number((ulong)leaf.Offset)));
                    leaves[i] = leaf.Kind == LeafKind.Real ? _values.Calculate(RealFunction.Of(leaf.Type, "ofBits"), number) : number;
                    break;
            }
        }
        return leaves;
    }

    private void Write(MemoryState state, MemorySlot place, MemoryLayout layout, ModelValue?[] leaves, ValueSource? source)
    {
        StepPlace? at = null;
        if (place.Safe is null) throw new InvalidOperationException("Somebody has to ask before this is written.");
        Write(state, place, layout, leaves, source, null, ref at);
    }

    /// <summary>Writes a value to a place.</summary>
    /// <param name="state">The state before, and then the one after it.</param>
    /// <param name="place">Where to.</param>
    /// <param name="layout">The type of the value.</param>
    /// <param name="leaves">The value.</param>
    /// <param name="source">For a struct, where it comes from.</param>
    /// <param name="instruction">Who writes.</param>
    /// <param name="at">The place in the model.</param>
    /// <returns>False when the way ends here.</returns>
    private bool Write(MemoryState state, MemorySlot place, MemoryLayout layout, ModelValue?[] leaves, ValueSource? source, CilInstruction? instruction, ref StepPlace? at)
    {
        leaves = AsKeptIn(place, leaves, state);
        BeginAnew(place, layout, state);
        if (place.Variable is { } variable)
        {
            if (!variable.Layout.BeginsWith(layout, 0)) throw new NeedsPlace(variable.Variable);
            MemorySlot before = state.Variables[variable.Variable]!;
            // A part alone has made the variable a place of its own.
            MemoryLayout all = LayoutOf(variable.Variable);
            bool isAll = all.IsBytes && layout.IsBytes && all.Size == layout.Size;
            ValueSource? from = !isAll || source == ValueSource.Own ? ValueSource.Own : source is { } whole ? whole with { Slot = whole.Slot == layout ? all : null } : null;
            if (before.Kind == StackKind.Known || before.Variable is not null)
            {
                if (leaves.Length != all.Leaves.Length) throw new NotModeledException("a part of a variable that has a reference", _method.Display);
                state.Variables[variable.Variable] = InVariable(all, leaves) with { Source = from };
                return true;
            }
            ModelValue?[] after = [.. before.Leaves];
            leaves.CopyTo(after, variable.First);
            state.Variables[variable.Variable] = before with { Leaves = after, Source = from };
            return true;
        }
        if (!Ask(state, place, layout, ref at)) return false;
        (ModelValue on, ModelValue cell, ModelValue offset) = (place.Leaves[0]!, place.Leaves[1]!, place.Leaves[2]!);
        if (Holds || !IsOfMethod(on, state)) AskForEnd(layout, leaves, state);
        for (int i = 0; i < leaves.Length; i++)
        {
            MemoryLeaf leaf = layout.Leaves[i];
            ModelValue own = CellAfter(cell, leaf.Cell, leaf.Cell == 0 ? null : leaf.Name);
            if (leaf.Kind != LeafKind.Place && leaves[i] is null)
            {
                // A copy of a struct has in this field whatever was there.
                state.Memory = Of("forget", state.Memory, on, own, Plus(offset, Number((ulong)leaf.Offset)), Number((ulong)leaf.Bytes));
                continue;
            }
            switch (leaf.Kind)
            {
                case LeafKind.Object:
                    if (on != state.Frame) AskForFinished(leaves[i]!, state);
                    state.Memory = Noted("writeObject", layout, i, state.Memory, on, own, leaves[i]!);
                    break;
                case LeafKind.Place:
                    state.Memory = Noted("writePlace", layout, i, state.Memory, on, own, _values.Tuple([leaves[i]!, leaves[i + 1]!, leaves[i + 2]!])!);
                    i += 2;
                    break;
                case LeafKind.Real:
                    WriteReal(state, on, own, Plus(offset, Number((ulong)leaf.Offset)), leaves[i]!);
                    break;
                default:
                    state.Memory = Of("write" + leaf.Width.ToString(System.Globalization.CultureInfo.InvariantCulture), state.Memory, on, own, Plus(offset, Number((ulong)leaf.Offset)), leaves[i]!);
                    break;
            }
        }
        ForgetGaps(state, place, layout);
        Overlay(state, place, source, layout);
        return true;
    }

    /// <summary>Whether .NET copies what lies between the fields is not said anywhere.</summary>
    private void ForgetGaps(MemoryState state, MemorySlot place, MemoryLayout layout)
    {
        foreach ((int cell, int gap, int size) in layout.AllGaps) state.Memory = Of("forget", state.Memory, place.Leaves[0]!, CellAfter(place.Leaves[1]!, cell), Plus(place.Leaves[2]!, Number((ulong)gap)), Number((ulong)size));
    }

    /// <summary>Writes a value with very many parts to a place.</summary>
    /// <returns>False when the way ends here.</returns>
    private bool WriteLarge(MemoryState state, MemorySlot into, MemoryLayout layout, LargeValue value, CilInstruction instruction, ref StepPlace? at)
    {
        if (into.Variable is { } variable) throw new NeedsPlace(variable.Variable);
        if (value.Layout != layout || value.Memory != state.Memory) throw Refuse("a value with more than 256 parts that is written later than it is read", instruction);
        if (!Ask(state, into, layout, ref at)) return false;
        (MemorySlot from, ValueSource? source) = (value.Place, SourceAt(state, value.Place, layout));
        state.Memory = layout.IsBytes
            ? Of("copy", state.Memory, into.Leaves[0]!, into.Leaves[1]!, into.Leaves[2]!, from.Leaves[0]!, from.Leaves[1]!, from.Leaves[2]!, Number((ulong)layout.Size))
            : Of("copyCells", state.Memory, into.Leaves[0]!, into.Leaves[1]!, from.Leaves[0]!, from.Leaves[1]!, Number((ulong)layout.Cells.Length));
        ForgetGaps(state, into, layout);
        Overlay(state, into, source, layout);
        return true;
    }

    /// <summary>
    /// Notes that a struct was copied from one place to another that may lie partly over it. .NET copies it in pieces then, and not as a whole as the instructions say.
    /// </summary>
    /// <remarks>
    /// A struct with references stands in whole cells. It can lie partly over another one only where the code has taken a reference for one of another type, as with a part of an array in a struct. A reference that the method is given is taken for
    /// what its type says, when there are references behind it.
    /// </remarks>
    private void Overlay(MemoryState state, MemorySlot into, ValueSource? source, MemoryLayout layout)
    {
        if (source == ValueSource.Own || !IsCopiedInPieces(layout)) return;
        if (into.Slot == layout && source?.Slot == layout)
        {
            if (source.Place is not { } given || !layout.IsBytes || !(into.IsSlotGiven || given.IsSlotGiven)) return;
        }
        // Who reads a variable, or a place that may be one, takes the value from where it was before.
        else if (source?.Place is not { } from || !from.IsInObject || (!into.IsInObject && source.Slot != layout))
        {
            _conditions.Add(ConditionKind.StructsApart);
        }
        if (source?.Place is not { } first || (first.Leaves[0] == state.Frame) != (into.Leaves[0] == state.Frame)) return;
        ModelValue[] to = [.. into.Leaves.Select(static l => l!)], of = [.. first.Leaves.Select(static l => l!)];
        // Two cells of one object, or one place.
        if (to[1].Operation == ModelOperation.CellNumber && of[1].Operation == ModelOperation.CellNumber && to[1].Literal != of[1].Literal && (layout.IsBytes || UInt128.Max(to[1].Literal, of[1].Literal) - UInt128.Min(to[1].Literal, of[1].Literal) >= (UInt128)layout.Cells.Length)) return;
        if (to[1] == of[1] && to[2] == of[2]) return;
        state.Memory = layout.IsBytes ? Of("overlaid", [state.Memory, .. to, .. of, Number((ulong)layout.Size)]) : Of("overlaidCells", state.Memory, to[0], to[1], of[0], of[1], Number((ulong)layout.Cells.Length));
    }

    /// <summary>Notes that a value goes on to somebody who takes it for one that had a place of its own, or stood where .NET keeps one of its type. The same for a reference to such a value.</summary>
    private void PassOn(MemorySlot value, MemoryLayout layout)
    {
        bool isApart = layout.IsPlace ? ReferredBy(layout.Type) is not { } to || !IsCopiedInPieces(to) || value.Slot == to || value.Variable is not null || IsNull(value)
            : !IsCopiedInPieces(layout) || value.Source == ValueSource.Own || value.Source?.Slot == layout;
        if (!isApart) _conditions.Add(ConditionKind.StructsApart);
    }

    /// <summary>The type of the values that a reference leads to. Null for everything else.</summary>
    private MemoryLayout? ReferredBy(CilType type)
    {
        try
        {
            return type is { IsPlace: true, Element: { } element } ? _layouts.Of(element) : null;
        }
        catch (NotModeledException)
        {
            return null;
        }
    }

    /// <summary>Where a part of a struct comes from.</summary>
    private ValueSource? PartOf(ValueSource? source, MemoryLayout whole, int first, MemoryLayout part)
    {
        if (source is null || source == ValueSource.Own || part.Leaves.Length == 0) return source;
        MemoryLayout? slot = source.Slot == whole && !whole.IsRaw ? part : null;
        if (source.Place is not { } place) return new ValueSource(null, slot);
        int cell = whole.Leaves[first].Cell - part.Leaves[0].Cell, offset = whole.Leaves[first].Offset - part.Leaves[0].Offset;
        return new ValueSource(PlaceAt(place.Leaves[0]!, cell == 0 ? place.Leaves[1]! : CellAfter(place.Leaves[1]!, cell), Plus(place.Leaves[2]!, Number((ulong)offset)), null) with { Slot = slot, IsSlotGiven = place.IsSlotGiven, IsInObject = place.IsInObject }, slot);
    }

    /// <summary>Where a struct comes from that is read at a place.</summary>
    private ValueSource? SourceAt(MemoryState state, MemorySlot place, MemoryLayout layout)
        => !layout.IsStruct ? null : place.Variable is not { } variable ? new ValueSource(place, place.Slot == layout ? layout : null) : PartOf(state.Variables[variable.Variable]!.Source, LayoutOf(variable.Variable), variable.First, layout);

    /// <summary>A number goes through one register, and so do 128 bits of a vector.</summary>
    private static bool IsCopiedInPieces(MemoryLayout layout)
        => layout.IsStruct && (layout.IsBytes ? (!layout.HasLeaves || layout.Leaves.Length > 1 || layout.Size > 8) && layout.Type.Element?.Text is not "System.Runtime.Intrinsics.Vector128`1" : layout.Cells.Length > 1);

    /// <summary>Asks whether a value of a type stands at a place, unless it is known.</summary>
    /// <returns>False when the way ends here.</returns>
    private bool Ask(MemoryState state, MemorySlot place, MemoryLayout layout, ref StepPlace? at)
    {
        if (place.Safe is { } safe && Covers(safe, layout)) return true;
        // With a field of what a moved reference leads to, the reference itself is inside, too.
        ModelValue inside = place.Moved is { Array: null } moved && layout.IsBytes ? Of("holds", WithoutNumbers(state.Memory), place.Leaves[0]!, place.Leaves[1]!, moved.From, Number((ulong)(moved.Beyond + layout.Size)))
            : Inside(state.Memory, place, layout);
        return Require(inside, ref at, static (t, _, there) => there.Step = new ReturnStep(t._values.EndLost(t._result)), state);
    }

    /// <summary>Asks whether a reference that was moved is still in its object, or right behind the last byte or element.</summary>
    /// <returns>Null when the way ends here.</returns>
    private MemorySlot? Sure(MemorySlot value, MemoryState state, ref StepPlace? at)
    {
        if (value.Moved is not { } moved) return value;
        (ModelValue on, ModelValue cell) = (value.Leaves[0]!, value.Leaves[1]!);
        ModelValue inside = moved.Array is { } array
            ? HoldsElements(WithoutWrites(state.Memory), on, array.Name, moved.From, value.Leaves[2]!, Number((ulong)moved.Beyond), array.Each)
            : Of("holds", WithoutNumbers(state.Memory), on, cell, moved.From, Number((ulong)moved.Beyond));
        // With an empty array or span, `fixed` gives a null pointer. Nothing added to it is null again, and so the end of what is empty is its beginning.
        if (moved is { Array: null, Beyond: 0 } && (!IsNumber(cell) || IsNullOnAWay(on))) inside = _values.Or(inside, IsNullPlace(value));
        return Require(inside, ref at, Lost, state) ? value with { Moved = null } : null;
    }

    private static bool IsNullOnAWay(ModelValue on) => on.IsLiteral ? on.Literal == 0 : on.Operation == ModelOperation.Select && (IsNullOnAWay(on.Arguments[1]) || IsNullOnAWay(on.Arguments[2]));

    /// <summary>The same for all references that go on to a block where ways meet, or to the next round of a loop.</summary>
    /// <returns>False when the way ends here.</returns>
    private bool Settle(MemoryState state, int target, ref StepPlace? at)
    {
        for (int v = 0; v < state.Variables.Length; v++)
        {
            if (state.Variables[v] is not { Moved: not null } value || !IsNeeded(target, v)) continue;
            if (Sure(value, state, ref at) is not { } sure) return false;
            state.Variables[v] = sure;
        }
        for (int k = 0; k < state.Stack.Count; k++)
        {
            if (Sure(state.Stack[k], state, ref at) is not { } sure) return false;
            state.Stack[k] = sure;
        }
        return true;
    }

    /// <summary>Whether a value of one type has one of another at its beginning.</summary>
    private static bool Covers(MemoryLayout safe, MemoryLayout layout)
        => safe == layout || (safe.IsBytes && layout.IsBytes ? layout.Size <= safe.Size : layout.Cells.Length <= safe.Cells.Length && safe.Cells.AsSpan()[..layout.Cells.Length].SequenceEqual(layout.Cells.AsSpan()));

    private ModelValue Inside(ModelValue memory, MemorySlot place, MemoryLayout layout)
    {
        (ModelValue on, ModelValue cell, ModelValue offset) = (place.Leaves[0]!, place.Leaves[1]!, place.Leaves[2]!);
        ModelValue inside = _values.True;
        for (int i = 0; i < layout.Cells.Length; i++)
        {
            ModelValue own = CellAfter(cell, i, i == 0 || !layout.HasLeaves ? null : layout.Leaves.FirstOrDefault(l => l.Cell == i).Name);
            inside = _values.And(inside, layout.Cells[i] switch
            {
                MemoryLayout.ObjectCell => Of("holdsObject", memory, on, own, offset),
                MemoryLayout.PlaceCell => Of("holdsPlace", memory, on, own, offset),
                int size => Of("holds", WithoutNumbers(memory), on, own, offset, Number((ulong)size)),
            });
        }
        return inside;
    }

    /// <summary>The functions that only write numbers, and those that change something that is in no cell.</summary>
    private static readonly HashSet<string> _writesNumbers = [.. new[] { "enter", "exit", "setHandle", "freeHandle", "write8", "write16", "write32", "write64", "write128", "writeDouble", "writeSingle", "writeUnits", "writeBytes", "fill", "clear", "copy", "forget" }.Select(static n => "Dotnet.Memory." + n)];

    /// <summary>What <see cref="WithoutNumbers"/> found for a memory that depends on a question. Such memories stand in each other, and without this each one doubles the work.</summary>
    private readonly Dictionary<ModelValue, ModelValue> _beforeNumbers = [];

    /// <summary>The memory before numbers were written to it. That changes no cell but for the numbers in it.</summary>
    private ModelValue WithoutNumbers(ModelValue memory)
    {
        while (true)
        {
            if (memory.Operation == ModelOperation.Calculate && RealFunction.All[(int)memory.Literal].Name is var name && (IsQuestion(name) || _writesNumbers.Contains(name)))
            {
                memory = memory.Arguments[0];
                continue;
            }
            if (memory.Operation != ModelOperation.Select) return memory;
            if (_beforeNumbers.TryGetValue(memory, out ModelValue? found)) return found;
            // Two ways that only write numbers have the same cells.
            ModelValue before = WithoutNumbers(memory.Arguments[1]);
            return _beforeNumbers[memory] = before == WithoutNumbers(memory.Arguments[2]) ? before : memory;
        }
    }

    /// <summary>Whether a function only counts a question.</summary>
    private static bool IsQuestion(string name) => name is "Dotnet.Memory.ask" or "Dotnet.Memory.askUnless" || name.StartsWith("Dotnet.Memory.tell", StringComparison.Ordinal);

    /// <summary>The memory before anything was written to its objects. No write changes the type or the length of one.</summary>
    private static ModelValue WithoutWrites(ModelValue memory)
    {
        while (memory.Operation == ModelOperation.Calculate && RealFunction.All[(int)memory.Literal].Name is var name && (IsQuestion(name) || name is "Dotnet.Memory.enter" or "Dotnet.Memory.exit" or "Dotnet.Memory.setHandle" or "Dotnet.Memory.freeHandle" or "Dotnet.Memory.learnObject" or "Dotnet.Memory.learnNumber" || name.StartsWith("Dotnet.Memory.write", StringComparison.Ordinal))) memory = memory.Arguments[0];
        return memory;
    }

    // ---- what nobody knows ----------------------------------------------------------------

    /// <summary>The answer of the system or the runtime to a question. Asked again, it can be another one.</summary>
    private ModelValue Says(string question, MemoryState state)
    {
        if (_asking is { Given.Length: > 0 }) TellCall(state);
        ModelValue answer = Of("says", state.Memory, _values.Text(ModelType.Text, question));
        state.Memory = Of("ask", state.Memory);
        return answer;
    }

    /// <summary>The same for a number.</summary>
    private ModelValue Answer(string question, MemoryState state)
    {
        if (_asking is { Given.Length: > 0 }) TellCall(state);
        ModelValue answer = Of("answer64", state.Memory, _values.Text(ModelType.Text, question));
        state.Memory = Of("ask", state.Memory);
        return answer;
    }

    /// <summary>The call that has a meaning of its own and is looked at now. Null as soon as the memory knows what it is given.</summary>
    private MemoryCall? _asking;

    /// <summary>
    /// Has the next answer depend on a value. An answer is a function of the memory, and so nobody has to know it. But two answers from one memory are the same one, and where they are about two things that says more than anybody knows.
    /// </summary>
    private void Tell(ModelValue what, MemoryState state)
    {
        state.Memory = what.Type == ModelType.Memory ? Of("tellMemory", state.Memory, what)
            : what.Type == ModelType.Text ? Of("tellName", state.Memory, what)
            : what.Type == ModelType.Double ? Of("tellDouble", state.Memory, what)
            : what.Type == ModelType.Single ? Of("tellSingle", state.Memory, what)
            : what.Type.Width > 64 ? Of("tellWide", state.Memory, what)
            : Of("tellNumber", state.Memory, _values.Resize(what, 64, signed: false));
    }

    /// <summary>The same for all parts of a value. Of a reference to a variable that stands in no memory, it is also what the variable has.</summary>
    private void Tell(MemorySlot value, CilInstruction instruction, MemoryState state)
    {
        switch (value.Known)
        {
            case CilMethod method:
                Tell(NameIn(method, instruction), state);
                return;
            case VirtualCode code:
                Tell(NameIn(code.Method, instruction), state);
                Tell(code.Object, state);
                return;
            case FieldToken field:
                Tell(NameIn(field, instruction), state);
                return;
            case not null:
                throw Refuse(KnownText(value), instruction);
        }
        if (value.Variable is { } place)
        {
            Tell(Number((ulong)place.Variable), state);
            Tell(Number((ulong)place.First), state);
            if (state.Variables[place.Variable] is { } there) Tell(there, instruction, state);
        }
        foreach (ModelValue? leaf in value.Leaves.Append(value.Moved?.From))
            if (leaf is not null) Tell(leaf, state);
    }

    /// <summary>Has the next answer depend on the method that is called, and on all that it is given.</summary>
    private void TellCall(MemoryState state)
    {
        if (_asking is not { } call) return;
        _asking = null;
        Tell(NameIn(call.Method, call.Instruction), state);
        foreach (MemorySlot given in call.Given) Tell(given, call.Instruction, state);
    }

    // ---- questions ------------------------------------------------------------------------

    /// <summary>Goes on only where a condition holds.</summary>
    /// <param name="condition">The condition.</param>
    /// <param name="at">Where steps are written. Null afterwards when it never holds.</param>
    /// <param name="otherwise">Writes what is done where it does not.</param>
    /// <param name="state">What the memory is there.</param>
    /// <returns>False when it never holds.</returns>
    private bool Require(ModelValue condition, ref StepPlace? at, Action<MemoryTranslator, MemoryState, StepPlace> otherwise, MemoryState state)
    {
        if (condition == _values.True) return true;
        if (at is null) throw new InvalidOperationException("A question where no step can be written.");
        condition = Known(condition, at);
        if (condition == _values.True) return true;
        if (condition == _values.False)
        {
            otherwise(this, state, at);
            at = null;
            return false;
        }
        StepPlace holds = at.Below(), fails = at.Below();
        at.Step = condition.Operation == ModelOperation.BoolNot ? new ChoiceStep(condition.Arguments[0], fails, holds) : new ChoiceStep(condition, holds, fails);
        otherwise(this, state, fails);
        at = holds;
        return true;
    }

    /// <summary>Ends the way with an exception that the runtime makes, where a condition holds.</summary>
    /// <returns>False when it always holds.</returns>
    private bool Fails(ModelValue condition, string exception, MemoryState state, ref StepPlace? at)
        => Require(_values.Not(condition), ref at, (t, s, there) => t.Raise(exception, s, there), state);

    private void Raise(string exception, MemoryState state, StepPlace at) => Raise(CoreType(exception), state, at);

    private void Raise(CilType exception, MemoryState state, StepPlace at) => Throw(Of("next", state.Memory), Of("addThrown", state.Memory, NameIn(exception, _now)), state, at, exception);

    /// <summary>Goes on where a <c>catch</c> or <c>finally</c> takes an exception, or ends the method with it.</summary>
    /// <param name="exception">Its number.</param>
    /// <param name="memory">The memory with it.</param>
    /// <param name="state">What the variables have.</param>
    /// <param name="at">Where steps are written.</param>
    /// <param name="type">Its class, when that is known.</param>
    /// <param name="isOfCall">Whether it comes out of a method that is called here.</param>
    private void Throw(ModelValue exception, ModelValue memory, MemoryState state, StepPlace at, CilType? type = null, bool isOfCall = false)
    {
        foreach ((CilType? caught, int start) in _code.HandlersAt(_now.Offset, isOfCall))
        {
            var there = new MemoryState(memory, state.Frame, state.Variables.Copy(), [OnObject(caught ?? _method.Assembly.Types.GetPrimitiveType(PrimitiveTypeCode.Object), exception)])
            {
                Rows = state.Rows, Begin = state.Begin, Pins = state.Pins, Copied = state.Copied, Classes = type is null ? state.Classes : state.Classes.SetItem(exception, new KnownClass(type)),
            };
            ModelValue takes = caught is null ? _values.True : type is not null && (IsBelow(type, caught) || !MayBeBelow(type, caught)) ? _values.Bool(IsBelow(type, caught)) : Known(IsKind(there, exception, caught, _now), at);
            if (takes == _values.False) continue;
            if (takes == _values.True)
            {
                Jump(at, _blocks.BlockAt(start), there);
                return;
            }
            StepPlace first = at.Below(), second = at.Below();
            at.Step = new ChoiceStep(takes, first, second);
            Jump(first, _blocks.BlockAt(start), there);
            at = second;
        }
        if (_lock is not null)
        {
            // The other way goes on with the same state.
            state = state.Copy();
            state.GoOnWith(memory);
            LeaveOwnLock(state, ref at);
            memory = state.Memory;
        }
        at.Step = new ReturnStep(_values.EndThrows(_result, exception, WithoutFrame(memory, state)));
    }

    /// <summary>The object whose method it is. Null for a static method, and for that of a struct.</summary>
    private ModelValue? _this;

    /// <summary>The instruction that is followed now.</summary>
    private CilInstruction _now;

    /// <summary>Ends the way with a <c>NullReferenceException</c> when an object is null.</summary>
    private bool AskForObject(ModelValue number, MemoryState state, ref StepPlace? at)
    {
        if ((number.IsLiteral && number.Literal != 0) || IsNew(number)) return true;
        if (_isAskedAbout.Count > 0 && at is not null) _askedForNull[at] = (number, state.Memory, state.Variables.Copy());
        if (!Fails(_values.Equal(number, Number(0)), "System.NullReferenceException", state, ref at)) return false;
        if (state.Classes.TryGetValue(number, out KnownClass? known) && known.OrNull) state.Classes = state.Classes.SetItem(number, known with { OrNull = false });
        return true;
    }

    /// <summary>The numbers of objects that are there for sure, most of them because they were made here. None is 0.</summary>
    private readonly HashSet<ModelValue> _new = [];

    private bool IsNew(ModelValue number) => _new.Contains(number);

    /// <summary>A condition, or its answer when a step above has asked for it.</summary>
    private ModelValue Known(ModelValue condition, StepPlace place)
    {
        if (condition.Operation == ModelOperation.BoolNot) return _values.Not(Known(condition.Arguments[0], place));
        if (condition == _values.True || condition == _values.False) return condition;
        if (condition.Operation == ModelOperation.BoolAnd) return _values.And(Known(condition.Arguments[0], place), Known(condition.Arguments[1], place));
        for (StepPlace below = place; below.Above is { } above; below = above)
            if (above.IsWritten && above.Step is ChoiceStep choice && (choice.First == below || choice.Second == below) && AnswerIn(choice.Condition, choice.First == below) is { } answer) return _values.Bool(answer);
        return condition;

        bool? AnswerIn(ModelValue asked, bool holds)
            => asked == condition ? holds : asked.Operation switch
            {
                ModelOperation.BoolNot => AnswerIn(asked.Arguments[0], !holds),
                ModelOperation.BoolAnd when holds => AnswerIn(asked.Arguments[0], true) ?? AnswerIn(asked.Arguments[1], true),
                ModelOperation.BoolOr when !holds => AnswerIn(asked.Arguments[0], false) ?? AnswerIn(asked.Arguments[1], false),
                _ => null,
            };
    }

    // ---- ways that meet -------------------------------------------------------------------

    private void Jump(StepPlace place, int target, MemoryState state)
    {
        for (LoopStep? loop = place.Root.Loop; loop is not null; loop = loop.Outside.Loop)
        {
            if (loop.First != target) continue;
            StepPlace? at = place;
            if (Settle(state = state.Copy(), target, ref at)) at!.Step = Next(loop, state);
            return;
        }
        place.Step = new MemoryJump(target, state.Copy());
        if (!_open.TryGetValue(target, out List<StepPlace>? places)) _open.Add(target, places = []);
        places.Add(place);
    }

    private void Choose(ModelValue condition, int whenTrue, int whenFalse, MemoryState state, StepPlace place)
    {
        condition = Known(condition, place);
        if (condition.Operation == ModelOperation.BoolNot) (condition, whenTrue, whenFalse) = (condition.Arguments[0], whenFalse, whenTrue);
        if (whenTrue == whenFalse || condition == _values.True)
        {
            Jump(place, whenTrue, state);
            return;
        }
        if (condition == _values.False)
        {
            Jump(place, whenFalse, state);
            return;
        }
        StepPlace first = place.Below(), second = place.Below();
        place.Step = new ChoiceStep(condition, first, second);
        Jump(first, whenTrue, state);
        Jump(second, whenFalse, state);
        FoldTests(place);
    }

    /// <summary>Two tests one after the other, of which each can lead to the same block with the same values, are one test with <c>and</c> or <c>or</c>.</summary>
    private void FoldTests(StepPlace place)
    {
        while (place.Above is { Step: ChoiceStep outer } above && place.Step is ChoiceStep inner && (outer.First == place || outer.Second == place))
        {
            bool isFirst = outer.First == place;
            StepPlace other = isFirst ? outer.Second : outer.First;
            if (!other.IsWritten || other.Step is not MemoryJump away) return;
            // Where the inner test is asked, and what it has to say for the way that is not the other one.
            ModelValue reached = isFirst ? outer.Condition : _values.Not(outer.Condition);
            StepPlace kept;
            ModelValue goesOn;
            if (IsSameJump(inner.First, away)) (kept, goesOn) = (inner.Second, _values.And(reached, _values.Not(inner.Condition)));
            else if (IsSameJump(inner.Second, away)) (kept, goesOn) = (inner.First, _values.And(reached, inner.Condition));
            else return;
            StepPlace go = above.Below(), leave = above.Below();
            above.Step = goesOn.Operation == ModelOperation.BoolNot ? new ChoiceStep(goesOn.Arguments[0], leave, go) : new ChoiceStep(goesOn, go, leave);
            Move(kept, go);
            Move(other, leave);
            place = above;
        }

        static bool IsSameJump(StepPlace place, MemoryJump other)
            => place.IsWritten && place.Step is MemoryJump jump && jump.Target == other.Target && jump.State.Memory == other.State.Memory && jump.State.Stack.Count == other.State.Stack.Count
                && jump.State.Stack.Zip(other.State.Stack).All(static p => p.First.Same(p.Second)) && jump.State.Variables.Zip(other.State.Variables).All(static p => p.First is null ? p.Second is null : p.Second is not null && p.First.Same(p.Second));

        void Move(StepPlace from, StepPlace to)
        {
            to.Step = from.Step;
            foreach (StepPlace next in from.Step.Places) next.MoveUnder(to);
            if (from.Step is MemoryJump jump && _open.TryGetValue(jump.Target, out List<StepPlace>? places))
            {
                places.Remove(from);
                places.Add(to);
            }
        }
    }

    private static MemoryState StateAt(StepPlace place) => ((MemoryJump)place.Step).State;

    /// <summary>Goes on at a block, from every place that leads there.</summary>
    private void Follow(int target, List<StepPlace> places)
    {
        List<StepPlace> all = [.. places.Where(p => IsThere(p) && p.Step is MemoryJump jump && jump.Target == target).Distinct()];
        foreach (StepPlace place in all) PutInPlace(StateAt(place));
        while (all.Find(p => p.Above is { Step: ChoiceStep { First: var a, Second: var b } } && a != b && all.Contains(a) && all.Contains(b) && Chosen(p.Above!) is not null) is { } one)
        {
            StepPlace above = one.Above!;
            var choice = (ChoiceStep)above.Step;
            above.Step = new MemoryJump(target, Chosen(above)!);
            all.Remove(choice.First);
            all.Remove(choice.Second);
            all.Add(above);
        }
        if (all.Count == 0) return;
        // The end of the method is no meeting place.
        bool isEnd = all.Count == 1 || IsPlainEnd(target);
        if (!isEnd)
        {
            for (int i = all.Count - 1; i >= 0; i--)
            {
                MemoryState state = StateAt(all[i]);
                StepPlace? at = all[i];
                if (!Settle(state, target, ref at))
                {
                    all.RemoveAt(i);
                    continue;
                }
                if (at == all[i]) continue;
                at!.Step = new MemoryJump(target, state);
                all[i] = at;
            }
            isEnd = all.Count <= 1;
        }
        if (isEnd) foreach (StepPlace place in all) Enter(target, StateAt(place).Copy(), place);
        else Join(target, all);
    }

    private static bool IsThere(StepPlace place)
    {
        for (; place.Above is { } above; place = above)
            if (!above.Step.Places.Contains(place)) return false;
        return true;
    }

    /// <summary>The state behind a choice of which both ways lead to one block: the values are chosen, and not the way. Null when that cannot be said.</summary>
    private MemoryState? Chosen(StepPlace place)
    {
        var choice = (ChoiceStep)place.Step;
        MemoryState a = StateAt(choice.First), b = StateAt(choice.Second);
        if (a.Stack.Count != b.Stack.Count) return null;
        ImmutableDictionary<ModelValue, KnownClass> classes = MemoryState.ClassesOfBoth(a.Classes, b.Classes);
        var variables = new MemoryVariables(a.Variables.Length);
        for (int i = 0; i < variables.Length; i++)
        {
            if (a.Variables[i] is not { } x || b.Variables[i] is not { } y) continue;
            if (Either(x, y) is not { } chosen) return null;
            variables[i] = chosen;
        }
        var stack = new List<MemorySlot>();
        for (int i = 0; i < a.Stack.Count; i++)
        {
            if (Either(a.Stack[i], b.Stack[i]) is not { } chosen) return null;
            stack.Add(chosen);
        }
        var both = new MemoryState(_values.Select(choice.Condition, a.Memory, b.Memory), a.Frame, variables, stack) { Rows = a.Rows, Begin = a.Begin, Pins = MemoryState.PinsOfBoth(a.Pins, b.Pins), Classes = classes, Copied = a.Copied.Union(b.Copied) };
        both.KeepFilled([a, b]);
        return both;

        MemorySlot? Either(MemorySlot x, MemorySlot y)
        {
            if (x.Same(y)) return x with { Safe = x.Safe == y.Safe ? x.Safe : null, Slot = x.Slot == y.Slot ? x.Slot : null, IsSlotGiven = x.IsSlotGiven || y.IsSlotGiven, IsInObject = x.IsInObject && y.IsInObject, Source = x.Source == y.Source ? x.Source : ValueSource.Own, Layout = OneLayout(x, y) };
            if ((x.Moved ?? y.Moved) is not null || x.Kind != y.Kind || x.Kind == StackKind.Known || x.Variable is not null || y.Variable is not null || x.Leaves.Length != y.Leaves.Length) return null;
            var leaves = new ModelValue?[x.Leaves.Length];
            for (int i = 0; i < leaves.Length; i++)
            {
                if (x.Leaves[i] is not { } first || y.Leaves[i] is not { } second) continue;
                if (first.Type != second.Type) return null;
                leaves[i] = _values.Select(choice.Condition, first, second);
                if (x.Kind == StackKind.Object && !leaves[i]!.IsLiteral && !classes.ContainsKey(leaves[i]!) && OneClass([first, second], [a, b]) is { } known) classes = classes.SetItem(leaves[i]!, known);
            }
            return x with { Leaves = leaves, Safe = x.Safe == y.Safe ? x.Safe : null, Slot = x.Slot == y.Slot ? x.Slot : null, IsSlotGiven = x.IsSlotGiven || y.IsSlotGiven, IsInObject = x.IsInObject && y.IsInObject, Source = ValueSource.Own, Layout = OneLayout(x, y) };
        }
    }

    /// <summary>The class of an object that comes on some ways, when it is the same on all. Null is of every class.</summary>
    private KnownClass? OneClass(ModelValue[] ways, MemoryState[] states)
    {
        KnownClass? one = null;
        bool orNull = false;
        for (int i = 0; i < ways.Length; i++)
        {
            if (ways[i] is { IsLiteral: true, Literal: var number } && number == 0)
            {
                orNull = true;
                continue;
            }
            if (ClassOf(ways[i], states[i]) is not { } there) return null;
            one = one is null ? there : there.With(one with { OrNull = there.OrNull });
            if (one is null) return null;
            orNull |= there.OrNull;
        }
        return one is null ? null : one with { OrNull = orNull };
    }

    /// <summary>The type of a value that comes on two ways. For objects of two classes the code does not say one. Null is of every class.</summary>
    private static MemoryLayout? OneLayout(MemorySlot a, MemorySlot b)
        => a.Kind != StackKind.Object || (a.Layout is { } x && b.Layout is { } y && x.Type.SameAs(y.Type)) || IsNullOfCode(b) ? a.Layout : IsNullOfCode(a) ? b.Layout : null;

    private static bool IsNullOfCode(MemorySlot value) => value is { Kind: StackKind.Object, Leaves: [{ IsLiteral: true } number] } && number.Literal == 0;

    /// <summary>Whether a block does nothing but return a value that it has.</summary>
    private bool IsPlainEnd(int block)
    {
        for (int steps = 0; steps < 8; steps++)
        {
            if (_blocks.BeginsLoop(block)) return false;
            int? next = null;
            foreach (CilInstruction instruction in _blocks.Instructions(block))
            {
                switch (instruction.Operation)
                {
                    case ILOpCode.Ret:
                        return true;
                    case ILOpCode.Br or ILOpCode.Br_s:
                        next = (int)instruction.Operand;
                        break;
                    case ILOpCode.Nop or ILOpCode.Ldloc or ILOpCode.Stloc or (>= ILOpCode.Ldc_i4_m1 and <= ILOpCode.Ldc_i4) or ILOpCode.Ldc_i8 or ILOpCode.Ldnull:
                        next = instruction.Next;
                        break;
                    default:
                        return false;
                }
            }
            block = _blocks.BlockAt(next!.Value);
        }
        return false;
    }

    /// <summary>The innermost loop around a place that a block is in as well.</summary>
    private LoopStep? ScopeOf(StepPlace place, int block)
    {
        LoopStep? loop = place.Root.Loop;
        while (loop is not null && !_blocks.IsInLoop(loop.First, block)) loop = loop.Outside.Loop;
        return loop;
    }

    /// <summary>The first place of the definition that a place will be in.</summary>
    private static StepPlace DefinitionOf(StepPlace place)
    {
        while (place.Above is { } above && !(above.Step is JoinStep { IsForRounds: true } join && join.Joined == place)) place = above;
        return place;
    }

    /// <summary>For each loop, the place where it stands.</summary>
    private readonly Dictionary<LoopStep, StepPlace> _standsAt = [];

    /// <summary>The place in the rounds of a loop, or outside of all, where the loop stands that another place is in.</summary>
    private StepPlace PlaceIn(LoopStep? scope, StepPlace place)
    {
        while (place.Root.Loop is { } loop && loop != scope) place = _standsAt[loop];
        return place;
    }

    /// <summary>Whether a variable has to be known at a block. One that holds an object in its place does so without anybody reading it.</summary>
    private bool IsNeeded(int block, int variable) => _blocks.IsLive(block, variable) || IsHeld(variable);

    private void Join(int target, List<StepPlace> places)
    {
        bool isForRounds = places.Exists(p => DefinitionOf(p) != DefinitionOf(places[0]));
        StepPlace[] outside = isForRounds ? [.. places.Select(p => PlaceIn(ScopeOf(p, target), p))] : [.. places];
        StepPlace common = outside[0];
        foreach (StepPlace place in outside) common = StepPlace.Common(common, place);
        MemoryState[] states = [.. places.Select(StateAt)];
        if (states.Any(s => s.Stack.Count != states[0].Stack.Count)) throw new NotModeledException("a stack of different heights", _method.Display);
        // A reference to one variable on one way, and to another one on another.
        while (TwoPlaces() is { } variable)
        {
            if (!PutInPlace(variable, states[0])) throw new NeedsPlace(variable);
            foreach (MemoryState state in states) PutInPlace(state);
        }

        // What stands at the common place moves one place down, under the new step.
        ModelStep before = common.Step;
        var join = new JoinStep(common.Below(), common.Below()) { IsForRounds = isForRounds };
        join.Rest.Step = before;
        foreach (StepPlace next in before.Places) next.MoveUnder(join.Rest);
        if (before is LoopStep moved) _standsAt[moved] = join.Rest;
        if (before is MemoryJump) places = [.. places.Select(p => p == common ? join.Rest : p)];
        common.Step = join;

        var arguments = new List<ModelValue>[places.Count];
        for (int i = 0; i < arguments.Length; i++) arguments[i] = [];
        ImmutableDictionary<ModelValue, KnownClass> classes = states.Select(static s => s.Classes).Aggregate(MemoryState.ClassesOfBoth);
        // Behind loops, the values of the ways have other names.
        if (isForRounds) classes = ClosedOf(classes);
        ModelValue memory = One([.. states.Select(static s => s.Memory)], "m");
        ModelValue? frame = states[0].Frame is null ? null : One([.. states.Select(static s => s.Frame!)], "frame"), begin = states[0].Begin is null ? null : One([.. states.Select(static s => s.Begin!)], "m");
        ImmutableArray<ModelValue> rows = [.. states[0].Rows.Select((_, r) => One([.. states.Select(s => s.Rows[r])], "row"))];
        var variables = new MemoryVariables(states[0].Variables.Length);
        for (int v = 0; v < variables.Length; v++)
            if (IsNeeded(target, v) && states.All(s => s.Variables[v] is not null)) variables[v] = Meet([.. states.Select(s => s.Variables[v]!)], _code.Variables[v].Name);
        var stack = new List<MemorySlot>();
        for (int k = 0; k < states[0].Stack.Count; k++) stack.Add(Meet([.. states.Select(s => s.Stack[k])], null));
        for (int i = 0; i < places.Count; i++) places[i].Step = new GoStep(join, arguments[i]);
        ImmutableDictionary<ModelValue, ModelValue> pins = isForRounds ? states[0].Pins.Clear() : states.Select(static s => s.Pins).Aggregate(MemoryState.PinsOfBoth);
        var joined = new MemoryState(memory, frame, variables, stack) { Rows = rows, Begin = begin, Pins = pins, Classes = classes, Copied = [.. states.SelectMany(static s => s.Copied)] };
        if (!isForRounds) joined.KeepFilled(states);
        Enter(target, joined, join.Joined);

        int? TwoPlaces()
        {
            for (int v = 0; v < states[0].Variables.Length; v++)
                if (Two(s => s.Variables[v]) is { } two && IsNeeded(target, v)) return two;
            for (int k = 0; k < states[0].Stack.Count; k++)
                if (Two(s => s.Stack[k]) is { } two) return two;
            return null;
        }

        int? Two(Func<MemoryState, MemorySlot?> way)
        {
            VariablePlace? first = null;
            bool areTwo = false;
            for (int i = 0; i < states.Length; i++)
            {
                if (way(states[i]) is not { } value) return null;
                areTwo |= i > 0 && value.Variable != first;
                first ??= value.Variable;
            }
            return areTwo ? first!.Variable : null;
        }

        MemorySlot Meet(MemorySlot[] ways, string? name)
        {
            // `(void*)0` where another way has a pointer.
            if (ways.Any(static w => w.Kind == StackKind.Place)) ways = [.. ways.Select((w, i) => w is { Kind: StackKind.Native, Leaves: [{ } number] } ? PointerTo(number, states[i]) : w)];
            MemorySlot first = ways[0];
            if (first.Variable is not null) return first;
            if (first.Kind == StackKind.Known) return ways.All(w => w.Kind == StackKind.Known && Equals(w.Known, first.Known)) ? first : throw new NotModeledException($"a choice of {KnownText(first)}", _method.Display);
            if (ways.Any(w => w.Kind != first.Kind || w.Leaves.Length != first.Leaves.Length)) throw new NotModeledException("a choice between values of different types", _method.Display);
            var leaves = new ModelValue?[first.Leaves.Length];
            for (int i = 0; i < leaves.Length; i++)
                if (ways.All(w => w.Leaves[i] is not null)) leaves[i] = One(AsCharacters([.. ways.Select(w => w.Leaves[i]!)]), name);
            return first with { Leaves = leaves, Safe = ways.All(w => w.Safe == first.Safe) ? first.Safe : null, Slot = ways.All(w => w.Slot == first.Slot) ? first.Slot : null, IsSlotGiven = ways.Any(static w => w.IsSlotGiven), IsInObject = ways.All(static w => w.IsInObject), Source = ValueSource.Own, Layout = ways.Aggregate(first, static (a, b) => a with { Layout = OneLayout(a, b) }).Layout };
        }

        // A text that is being made is characters in a variable. Before the first part, or when it comes from somewhere else, it is a text there.
        ModelValue[] AsCharacters(ModelValue[] ways) => ways.Any(static w => w.Type == CharactersOfText) ? [.. ways.Select((w, i) => w.Type == CharactersOfText ? w : UnitsOf(w, states[i]))] : ways;

        ModelValue One(ModelValue[] ways, string? name)
        {
            // Behind loops, only the parameters are known.
            if (ways.All(w => w == ways[0]) && (!isForRounds || IsClosed(ways[0]))) return ways[0];
            if (ways.Any(w => w.Type != ways[0].Type)) throw new NotModeledException("a choice between values of different types", _method.Display);
            ModelValue?[] bools = [.. ways.Select(_values.AsBool)];
            bool isBool = !bools.Contains(null) && ways[0].Type == ModelType.Bits32;
            ModelValue[] given = isBool ? [.. bools.Select(static b => b!)] : ways;
            // Two variables that are the same on each way are so behind them. Two references then lead to one object, and nobody has to ask for its address.
            for (int p = 0; p < join.Parameters.Count; p++)
                if (Enumerable.Range(0, given.Length).All(i => arguments[i][p] == given[i])) return isBool ? _values.FromBool(join.Parameters[p]) : join.Parameters[p];
            ModelValue parameter = _values.Variable(isBool ? ModelType.Bool : ways[0].Type, name);
            join.Parameters.Add(parameter);
            for (int i = 0; i < ways.Length; i++) arguments[i].Add(given[i]);
            if (ways.All(IsNew)) _new.Add(parameter);
            if (ways.All(_fixed.Contains)) _fixed.Add(parameter);
            if (ways[0].Type == ModelType.Bits64 && ways.Select((w, i) => StaysAlways(w, states[i])).All(static s => s)) _readAsPointer.Add(parameter);
            if (ways[0].Type == ModelType.Bits64 && ways.Select((w, i) => IsException(w, states[i])).All(static e => e)) _exceptions.Add(parameter);
            if (OneClass(ways, states) is { } known) classes = classes.SetItem(parameter, isForRounds ? ClosedOf(known) : known);
            return isBool ? _values.FromBool(parameter) : parameter;
        }
    }

    private readonly Dictionary<ModelValue, bool> _closed = [];

    /// <summary>Whether a value has no variable in it. The names of types do not count: every part of the method gets them.</summary>
    private bool IsClosed(ModelValue value)
    {
        if (_closed.TryGetValue(value, out bool known)) return known;
        return _closed[value] = (value.Operation != ModelOperation.Variable || value.Type == ModelType.Text) && value.Arguments.All(IsClosed);
    }

    /// <summary>What is known of an object in a part of the method in which the variables have other names.</summary>
    private KnownClass ClosedOf(KnownClass known) => known with { IsStrict = Closed(known.IsStrict), Length = Closed(known.Length), Units = Closed(known.Units) };

    private ImmutableDictionary<ModelValue, KnownClass> ClosedOf(ImmutableDictionary<ModelValue, KnownClass> classes) => classes.Where(c => IsClosed(c.Key)).ToImmutableDictionary(static c => c.Key, c => ClosedOf(c.Value));

    private ModelValue? Closed(ModelValue? value) => value is not null && IsClosed(value) ? value : null;

    // ---- loops ----------------------------------------------------------------------------

    private void Enter(int block, MemoryState state, StepPlace place)
    {
        if (!_blocks.BeginsLoop(block))
        {
            FollowBlock(block, state, place);
            return;
        }
        StepPlace? before = place;
        if (!Settle(state, block, ref before)) return;
        place = before!;
        var loop = new LoopStep(block, place.Root);
        var handedOn = new List<Func<MemoryState, ModelValue?>>();
        _handedOn.Add(loop, handedOn);
        _standsAt.Add(loop, place);
        var kept = new Dictionary<ModelValue, ModelValue>();
        ImmutableDictionary<ModelValue, KnownClass> classes = ClosedOf(state.Classes);
        ModelValue memory = Changing(state.Memory, "m", static s => s.Memory);
        ModelValue? frame = state.Frame is null ? null : Kept(state.Frame, "frame"), begin = state.Begin is null ? null : Kept(state.Begin, "m");
        ImmutableArray<ModelValue> rows = [.. state.Rows.Select(r => Kept(r, "row"))];
        var variables = new MemoryVariables(state.Variables.Length);
        for (int v = 0; v < variables.Length; v++)
        {
            if (state.Variables[v] is not { } value || !IsNeeded(block, v)) continue;
            int number = v;
            variables[v] = InRound(value, _code.Variables[v].Name, _blocks.ChangesInLoop(block, v), s => s.Variables[number], v);
        }
        var stack = new List<MemorySlot>();
        for (int k = 0; k < state.Stack.Count; k++)
        {
            int number = k;
            stack.Add(InRound(state.Stack[k], null, true, s => s.Stack[number], null));
        }
        _stackIn.Add(loop, stack.Count);
        place.Step = loop;
        FollowBlock(block, new MemoryState(memory, frame, variables, stack) { Rows = rows, Begin = begin, Classes = classes, Copied = CopiedInLoop(block, state.Copied) }, loop.Round);

        MemorySlot InRound(MemorySlot value, string? name, bool changes, Func<MemoryState, MemorySlot?> now, int? variableNumber)
        {
            if (value.Variable is { } variable)
            {
                if (changes) _sameIn.Add((loop, value, now));
                return value;
            }
            if (value.Kind == StackKind.Known)
            {
                _sameIn.Add((loop, value, now));
                return value;
            }
            var leaves = new ModelValue?[value.Leaves.Length];
            for (int i = 0; i < leaves.Length; i++)
            {
                if (value.Leaves[i] is not { } leaf) continue;
                int number = i;
                if (changes && variableNumber is { } at && IsObjectOrCell(value.Layout, i) && new Turn(block, at, i) is var turn && !_turns.Contains(turn))
                {
                    ModelValue stays = leaves[i] = Kept(leaf, name);
                    _staysIn.Add((loop, turn, s => now(s)?.Leaves.ElementAtOrDefault(number) == stays));
                    continue;
                }
                leaves[i] = changes ? Changing(leaf, name, s => now(s)?.Leaves.ElementAtOrDefault(number)) : Kept(leaf, name);
            }
            return value with { Leaves = leaves, Safe = changes ? null : value.Safe, Slot = changes ? null : value.Slot, IsInObject = !changes && value.IsInObject, Source = ValueSource.Own };
        }

        ModelValue Changing(ModelValue value, string? name, Func<MemoryState, ModelValue?> now)
        {
            ModelValue variable = _values.Variable(value.Type, name);
            loop.State.Add(new LoopVariable(variable, value, loop.State.Count, []));
            handedOn.Add(now);
            return variable;
        }

        ModelValue Kept(ModelValue value, string? name)
        {
            if (IsClosed(value)) return value;
            if (kept.TryGetValue(value, out ModelValue? same)) return same;
            ModelValue variable = _values.Variable(value.Type, name);
            loop.Kept.Add(new LoopVariable(variable, value, loop.Kept.Count, []));
            if (IsNew(value)) _new.Add(variable);
            if (_fixed.Contains(value)) _fixed.Add(variable);
            if (_exceptions.Contains(value)) _exceptions.Add(variable);
            if (ClassOf(value, state) is { } known) classes = classes.SetItem(variable, ClosedOf(known));
            kept.Add(value, variable);
            return variable;
        }
    }

    /// <summary>What has to be the same in each round: a reference to a variable, and what the translator knows.</summary>
    private readonly List<(LoopStep Loop, MemorySlot Value, Func<MemoryState, MemorySlot?> Now)> _sameIn = [];

    /// <summary>The references of which it is taken that they lead to the same cell in each round.</summary>
    private readonly List<(LoopStep Loop, Turn Turn, Func<MemoryState, bool> Stays)> _staysIn = [];

    /// <summary>Whether a part of a value is the object or the cell of a reference.</summary>
    private static bool IsObjectOrCell(MemoryLayout? layout, int leaf)
    {
        if (layout is null || leaf >= layout.Leaves.Length || layout.Leaves[leaf].Kind != LeafKind.Place) return false;
        int first = leaf;
        while (first > 0 && layout.Leaves[first - 1].Kind == LeafKind.Place) first--;
        return (leaf - first) % 3 < 2;
    }

    private readonly Dictionary<LoopStep, int> _stackIn = [];

    private NextStep Next(LoopStep loop, MemoryState state)
    {
        if (state.Stack.Count != _stackIn[loop]) throw new NotModeledException("a stack of different heights", _method.Display);
        foreach ((LoopStep of, MemorySlot value, Func<MemoryState, MemorySlot?> now) in _sameIn)
        {
            if (of != loop || (now(state) is { } same && same.Same(value))) continue;
            if (value.Variable is { } other && _morePlaces.Contains(other.Variable)) continue;
            throw value.Variable is { } variable ? new NeedsPlace(variable.Variable) : new NotModeledException($"a loop that changes {KnownText(value)}", _method.Display);
        }
        foreach ((LoopStep of, Turn turn, Func<MemoryState, bool> stays) in _staysIn)
            if (of == loop && !stays(state)) _moreTurns.Add(turn);
        var given = new List<ModelValue>();
        for (int i = 0; i < loop.State.Count; i++)
        {
            ModelValue? value = _handedOn[loop][i](state);
            if (value is null && _morePlaces.Count > 0)
            {
                // It can be one that stands in memory by now.
                given.Add(loop.State[i].Variable);
                continue;
            }
            if (value is null)
            {
                foreach (MemorySlot? slot in state.Variables.Concat(state.Stack))
                    if (slot?.Variable is { } variable) throw new NeedsPlace(variable.Variable);
                throw WithoutValue(state) is { } unwritten ? new NeedsPlace(unwritten) : new NotModeledException("a variable that is read before it is written", _method.Display);
            }
            if (value.Type != loop.State[i].Variable.Type) throw new NotModeledException("a loop that gives a variable a value of another type", _method.Display);
            given.Add(value);
        }
        return new NextStep(loop, given);
    }

    /// <summary>What no round changes is known to each of them from outside.</summary>
    private static void MoveWhatStays(StepPlace root)
    {
        foreach (StepPlace place in MethodTranslator.EveryPlace(root).ToArray())
        {
            if (place.Step is not LoopStep loop) continue;
            NextStep[] rounds = [.. MethodTranslator.EveryPlace(loop.Round).Select(static p => p.Step).OfType<NextStep>().Where(n => n.Loop == loop)];
            for (int i = loop.State.Count - 1; i >= 0; i--)
            {
                if (rounds.Any(r => r.Arguments[i] != loop.State[i].Variable)) continue;
                loop.Kept.Add(loop.State[i]);
                loop.State.RemoveAt(i);
                foreach (NextStep round in rounds) round.Arguments.RemoveAt(i);
            }
        }
    }
}
