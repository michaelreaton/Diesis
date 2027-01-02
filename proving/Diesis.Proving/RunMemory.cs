// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Collections.Immutable;
using System.Globalization;
using System.Linq;
using System.Numerics;
using System.Runtime.InteropServices;
using System.Text;

namespace Diesis.Proving;

/// <summary>An object in the memory of a run.</summary>
/// <param name="type">The full name of its type.</param>
/// <param name="length">How many elements or characters it has.</param>
/// <param name="cells">What stands in it: a <c>byte[]</c>, the number of an object as <see cref="ulong"/>, a <see cref="RunPlace"/>, a <see cref="RunCode"/>, or null where nothing is known.</param>
internal sealed class RunObject(string type, uint length, object?[] cells)
{
    public string Type { get; } = type;

    public uint Length { get; } = length;

    public object?[] Cells { get; } = cells;

    /// <summary>The number of its first cell. It is another one than 0 for the object of a class that is derived from one whose file is not there.</summary>
    public ulong Begin { get; init; }

    /// <summary>Where a cell stands in <see cref="Cells"/>. Behind the last one for a cell that it does not have.</summary>
    public int Place(ulong cell) => cell >= Begin && cell - Begin < (ulong)Cells.Length ? (int)(cell - Begin) : Cells.Length;

    /// <summary>For an array with several dimensions, how many elements each of them has, and its first index.</summary>
    public (uint Count, uint First)[] Dimensions { get; init; } = [];
}

/// <summary>A reference to a place.</summary>
internal readonly record struct RunPlace(ulong Object, ulong Cell, ulong Offset);

/// <summary>What a delegate calls.</summary>
internal readonly record struct RunCode(string Method);

/// <summary>How a call ends that works in a memory. The model is lost when there is no memory.</summary>
/// <param name="Result">What it returns, or the number of its exception.</param>
/// <param name="IsThrown">Whether it throws.</param>
/// <param name="Memory">The memory after it.</param>
internal sealed record RunEnd(object? Result, bool IsThrown, RunMemory? Memory);

/// <summary>What a run asks of the objects that were there before it, and of what the library of the models leaves open.</summary>
internal interface IRunWorld
{
    /// <summary>An object by its number. Null when there is none.</summary>
    RunObject? Load(ulong number);

    /// <summary>The number of the object with the static fields of a type.</summary>
    ulong StaticsOf(string type);

    /// <summary>The number of the object in a static field that is written once.</summary>
    /// <param name="type">The type with the field.</param>
    /// <param name="cell">The cell of the field.</param>
    ulong OnceSet(string type, ulong cell);

    /// <summary>The number of a text in the code of an assembly.</summary>
    ulong Literal(string assembly, string text);

    /// <summary>The number of the text that .NET keeps for a small number.</summary>
    ulong KeptNumber(ulong number);

    /// <summary>A new array of a type that is given by its object.</summary>
    /// <param name="type">The number of the object.</param>
    /// <param name="length">How many elements it has.</param>
    RunObject NewArray(ulong type, uint length);

    /// <summary>The number of the culture that the thread has.</summary>
    ulong CurrentCulture { get; }

    /// <summary>The number of an object that a culture has: how it writes numbers and dates, which letters are small and large, and the order of texts.</summary>
    /// <param name="culture">The number of the culture.</param>
    /// <param name="property">The property of <c>CultureInfo</c>.</param>
    ulong PartOf(ulong culture, string property);

    /// <summary>What the system says of the letters of a text in a culture, which is given by its <c>TextInfo</c>. Null for the invariant one.</summary>
    string InCase(ulong? letters, bool isLarge, string text);

    /// <summary>Whether the program runs without the library of the system for cultures.</summary>
    bool HasNoCultures { get; }

    /// <summary>Whether a culture, which is given by its <c>TextInfo</c>, has the letters of ASCII as the invariant one has them.</summary>
    bool HasPlainLetters(ulong letters);

    /// <summary>What the tables say that go by the numbers of the characters.</summary>
    string OrdinalInCase(bool isLarge, string text);

    /// <summary>What the tables say that are a part of .NET.</summary>
    uint UnicodeLetter(bool isLarge, uint letter);

    /// <summary>What the system says of two texts in a culture, which is given by its <c>CompareInfo</c>.</summary>
    int CompareTexts(ulong order, uint options, string a, string b);

    /// <summary>The place of a text in another one.</summary>
    /// <param name="order">The number of the <c>CompareInfo</c>.</param>
    /// <param name="options">The <c>CompareOptions</c>.</param>
    /// <param name="fromEnd">Whether the last place is wanted.</param>
    /// <param name="isAtEdge">Whether it has to be the beginning, or the end.</param>
    /// <param name="a">The text in which it is looked for.</param>
    /// <param name="b">The other one.</param>
    /// <returns>-1 when it is nowhere.</returns>
    (int Index, int Length) IndexInCulture(ulong order, uint options, bool fromEnd, bool isAtEdge, string a, string b);

    /// <summary>The same for the invariant culture, as its own property gives it.</summary>
    ulong InvariantFormat(bool isForDates);

    /// <summary>How far the clock of the machine is from UTC at a point in time, in ticks.</summary>
    long LocalZone(ulong time);

    /// <summary>What .NET writes for a point in time with a <c>DateTimeFormatInfo</c>.</summary>
    /// <param name="dates">The number of that object.</param>
    /// <param name="format">The format. It can be empty.</param>
    /// <param name="time">The bits of a <c>DateTime</c>.</param>
    /// <param name="zone">How far the clock is from UTC in ticks. The smallest number when the time has none of its own.</param>
    /// <returns>A status and the text. 1 is a format that is none, and 2 a day that the calendar does not have.</returns>
    (uint Status, string Text) DateInCulture(ulong dates, string format, ulong time, long zone);

    /// <summary>The text that .NET keeps for a name of an enum.</summary>
    ulong KeptName(string type, string name);

    /// <summary>The number of the object that bytes in the file of an assembly are.</summary>
    ulong DataOf(string name);

    /// <summary>How many bytes a value of a type takes.</summary>
    int BytesOf(string type);

    /// <summary>Whether a type is another one or below it.</summary>
    bool IsBelow(string type, string above);

    /// <summary>A byte that nobody has written.</summary>
    byte Leftover(ulong question);

    /// <summary>The number of an object in a cell that has one, when nobody knows which: 0, or one that no object has.</summary>
    ulong LeftObject(ulong question) => Leftover(question) % 2 == 0 ? 0UL : RunMemory.NoObject;

    /// <summary>What the system or the runtime says to a question.</summary>
    /// <param name="question">The question.</param>
    /// <param name="time">How much was asked before. The same question at the same time has the same answer.</param>
    bool Says(string question, ulong time);

    /// <summary>Whether the processor has a group of instructions, by the name of the class that stands for them.</summary>
    bool HasInstructions(string group);

    /// <summary>A number that only the system or the runtime knows.</summary>
    ulong Answer(string question, ulong time);

    /// <summary>A part of what the next answer is about: the name of what is called, or something that it is given.</summary>
    /// <param name="what">A name, a number or a memory.</param>
    /// <param name="memory">The memory in which it is asked.</param>
    void Told(object what, RunMemory memory) { }

    /// <summary>The number of the object that .NET has for a type.</summary>
    ulong TypeOf(string type);

    /// <summary>What .NET says of a type.</summary>
    /// <param name="type">The number of its object.</param>
    /// <param name="question">The name of a property or a method of <c>Type</c>.</param>
    /// <param name="other">The number of what the method is given, or 0.</param>
    bool TypeSays(ulong type, string question, ulong other);

    /// <summary>What belongs to a type: the number of an object, or a number.</summary>
    ulong TypeGives(ulong type, string question);

    /// <summary>What .NET says of a type as a text: a property of <c>Type</c>, or <c>ToString</c>. Null when it has none: a model asks for the text also there, and does not use it.</summary>
    string? TypeText(ulong type, string question);

    /// <summary>The object of this text that .NET gives now.</summary>
    ulong KeptTypeText(ulong type, string question);

    /// <summary>The name of the method that a class has for a virtual one.</summary>
    string CodeFor(string type, string method);

    /// <summary>What <c>RuntimeHelpers.GetHashCode</c> gives for an object.</summary>
    int IdentityHash(ulong number);

    /// <summary>What <c>GetHashCode</c> gives for a delegate.</summary>
    int HashOfDelegate(ulong number) => throw new NotSupportedException("the hash code of a delegate");

    /// <summary>Where a cell of an object stands.</summary>
    ulong AddressOf(ulong number, ulong cell);

    /// <summary>The two objects of a <c>DependentHandle</c> that was there before the run. Null when there is none with this number.</summary>
    (ulong Target, ulong Dependent)? HandleOf(ulong number);

    /// <summary>What a call does of which the model says that nobody knows it. A run that does not find it out ends here.</summary>
    /// <param name="call">The call.</param>
    /// <param name="memory">The memory before it.</param>
    /// <param name="given">What it is given behind the memory.</param>
    /// <param name="written">The texts that it may write to. Null for any.</param>
    RunEnd Unknown(MemoryCallStep call, RunMemory memory, object[] given, IReadOnlyList<ulong>? written) => throw new NotSupportedException($"Nobody knows what {call.Unknown} does.");
}

/// <summary>
/// The memory of a model in a run, as <c>Dotnet.Memory</c> says it. Each change gives another one, and the one before stays what it was: the newest has the objects, and each older one knows what to undo.
/// </summary>
/// <remarks>What Lean makes of an access outside of a cell is not repeated here. A model has asked before, so such an access is a fault of the model, and the run ends with an error.</remarks>
internal sealed class RunMemory
{
    /// <summary>The first number for a new object, and the first one for variables. An object that was there before has a lower one.</summary>
    public const ulong FirstNew = 1UL << 40, FirstTop = ulong.MaxValue;

    /// <summary>The type of a text of which nobody knows what it says. In the memory of a model it is a <c>string</c>.</summary>
    public const string UnknownText = "a text of .NET";

    /// <summary>The type of a text that .NET has not finished yet.</summary>
    public const string TextBeingMade = "a text that is being made";

    /// <summary>The type of a block that the system gives outside of all objects of .NET.</summary>
    public const string Block = "memory of the system";

    /// <summary>The assembly in which the text without a character is.</summary>
    public const string CoreLibrary = "System.Private.CoreLib";

    /// <summary>The number of an object of which nobody knows anything.</summary>
    public const ulong NoObject = 1UL << 62;

    private sealed class Store(IRunWorld world)
    {
        public IRunWorld World { get; } = world;

        public Dictionary<ulong, RunObject?> Objects { get; } = [];

        /// <summary>The cells of which somebody has the address as a number.</summary>
        public HashSet<(ulong Number, ulong Cell)> WithAddress { get; } = [];

        public RunObject? Find(ulong number)
        {
            if (Objects.TryGetValue(number, out RunObject? known)) return known;
            RunObject? found = number is 0 or >= FirstNew ? null : World.Load(number);
            Objects.Add(number, found);
            return found;
        }
    }

    /// <summary>One change of the objects. It gives what takes it back.</summary>
    private abstract record Change
    {
        public abstract Change Do(Store store);
    }

    private sealed record NewObject(ulong Number, RunObject? Object) : Change
    {
        public override Change Do(Store store)
        {
            RunObject? before = store.Objects.GetValueOrDefault(Number);
            store.Objects[Number] = Object;
            return new NewObject(Number, before);
        }
    }

    private sealed record NewBytes(ulong Number, ulong Cell, int Offset, byte[] Bytes) : Change
    {
        public override Change Do(Store store)
        {
            RunObject one = store.Objects[Number]!;
            Span<byte> at = ((byte[])one.Cells[one.Place(Cell)]!).AsSpan(Offset, Bytes.Length);
            byte[] before = at.ToArray();
            Bytes.CopyTo(at);
            return new NewBytes(Number, Cell, Offset, before);
        }
    }

    private sealed record NewCells(ulong Number, ulong First, object?[] Cells) : Change
    {
        public override Change Do(Store store)
        {
            RunObject one = store.Objects[Number]!;
            Span<object?> at = one.Cells.AsSpan(one.Place(First), Cells.Length);
            object?[] before = at.ToArray();
            Cells.CopyTo(at);
            return new NewCells(Number, First, before);
        }
    }

    /// <summary>Several changes, one after the other.</summary>
    private sealed record Several(Change[] All) : Change
    {
        public override Change Do(Store store) => new Several([.. All.Select(c => c.Do(store)).ToArray().Reverse()]);
    }

    private readonly Store _store;
    private RunMemory? _newer;
    private Change? _undo;

    public ulong Next { get; private init; } = FirstNew;

    public ulong Top { get; private init; } = FirstTop;

    /// <summary>How often nobody knew what stands somewhere.</summary>
    public ulong Asked { get; private init; }

    /// <summary>How often the thread has entered the lock of an object. Before a run it has none.</summary>
    private ImmutableDictionary<ulong, int> Locks { get; init; } = ImmutableDictionary<ulong, int>.Empty;

    /// <summary>The handles that the run has made or changed, and null for those that it has freed.</summary>
    private ImmutableDictionary<ulong, (ulong Target, ulong Dependent)?> Handles { get; init; } = ImmutableDictionary<ulong, (ulong Target, ulong Dependent)?>.Empty;

    private (ulong Target, ulong Dependent)? HandleOf(ulong number) => Handles.TryGetValue(number, out (ulong, ulong)? known) ? known : _store.World.HandleOf(number);

    public RunMemory(IRunWorld world) => _store = new Store(world);

    private RunMemory(Store store) => _store = store;

    public IRunWorld World => _store.World;

    /// <summary>The numbers of all objects that the run has looked at or made, and that are there in this memory.</summary>
    public IEnumerable<ulong> Known
    {
        get
        {
            Return();
            return [.. _store.Objects.Where(static o => o.Value is not null).Select(static o => o.Key)];
        }
    }

    /// <summary>Makes this memory the one that has the objects.</summary>
    private void Return()
    {
        if (_newer is null) return;
        var way = new Stack<RunMemory>();
        for (RunMemory one = this; one._newer is not null; one = one._newer) way.Push(one);
        while (way.TryPop(out RunMemory? next))
        {
            RunMemory from = next._newer!;
            (from._undo, from._newer) = (next._undo!.Do(_store), next);
            (next._undo, next._newer) = (null, null);
        }
    }

    private RunMemory With(Change? change, ulong? next = null, ulong? top = null, ulong? asked = null, ImmutableDictionary<ulong, int>? locks = null, ImmutableDictionary<ulong, (ulong Target, ulong Dependent)?>? handles = null)
    {
        Return();
        var made = new RunMemory(_store) { Next = next ?? Next, Top = top ?? Top, Asked = asked ?? Asked, Locks = locks ?? Locks, Handles = handles ?? Handles };
        // Without a change of the objects both have the same ones, and one of them has to know that the other has them.
        (_undo, _newer) = (change?.Do(_store) ?? new Nothing(), made);
        return made;
    }

    /// <summary>The memory after a call that no model knows.</summary>
    /// <param name="contents">What stands in the objects now that the run has seen.</param>
    public RunMemory AfterUnknown(IReadOnlyDictionary<ulong, RunObject> contents) => With(new Several([.. contents.Select(static o => new NewObject(o.Key, o.Value))]), asked: Asked + 1);

    /// <summary>Whether some cells of an object are what they were before a call. What nobody knew before, nobody asks for.</summary>
    /// <param name="before">The memory before the call.</param>
    /// <param name="number">The object.</param>
    /// <param name="first">The first cell.</param>
    /// <param name="count">How many. Null for the whole object.</param>
    public bool HasKept(RunMemory before, ulong number, int first, int? count)
    {
        if (before.Find(number) is not { } was) return true;
        (string type, uint length, object?[] cells) = (was.Type, was.Length, [.. was.Cells.Select(Own)]);
        if (Find(number) is not { } now || now.Type != type || now.Length != length || now.Begin != was.Begin) return false;
        for (int i = first; i < (count is { } some ? first + some : Math.Min(cells.Length, now.Cells.Length)); i++)
            if (cells[i] is not null && !(cells[i] is byte[] bytes ? now.Cells[i] is byte[] others && bytes.AsSpan().SequenceEqual(others) : cells[i]!.Equals(now.Cells[i]))) return false;
        return true;
    }

    /// <summary>Whether everything that was there is as it was.</summary>
    /// <param name="before">The memory before the call.</param>
    public bool HasKeptAll(RunMemory before) => before.Known.ToArray().All(o => HasKept(before, o, 0, null));

    private sealed record Nothing : Change
    {
        public override Change Do(Store store) => this;
    }

    public RunObject? Find(ulong number)
    {
        Return();
        return _store.Find(number);
    }

    // ---- delegates ------------------------------------------------------------------------

    /// <summary>The delegates that one is made of.</summary>
    private ulong[] Calls(ulong @delegate) => Find(@delegate) is { Length: > 0 } several ? [.. several.Cells.Skip(2).Select(static c => (ulong)c!)] : [@delegate];

    private bool IsSameCall(ulong a, ulong b) => CellAt(a, 1) is RunCode first && CellAt(b, 1) is RunCode second && first == second && Equals(CellAt(a, 0), CellAt(b, 0));

    private RunMemory AddCalls(ulong like, ulong[] calls) => Add(new RunObject(TypeNameOf(like), (uint)calls.Length, [CellAt(calls[^1], 0), new RunCode(""), .. calls.Select(static c => (object?)c)]));

    /// <summary>What is left without the last place where all of another one stands.</summary>
    private ulong[] CallsWithout(ulong from, ulong which)
    {
        ulong[] all = Calls(from), some = Calls(which);
        for (int i = all.Length - some.Length; i >= 0; i--)
            if (all.Skip(i).Zip(some).All(p => IsSameCall(p.First, p.Second))) return [.. all[..i], .. all[(i + some.Length)..]];
        return all;
    }

    /// <summary>The type of the elements of an array is what stands before its last brackets.</summary>
    private bool CanHold(ulong array, ulong value) => value == 0 || (TypeNameOf(array) is var type && _store.World.IsBelow(TypeNameOf(value), type[..type.LastIndexOf('[')]));

    private string TypeNameOf(ulong number) => Find(number) is { } one ? TypeOf(one) : "";

    private object? CellAt(ulong number, ulong cell) => Find(number) is { } found && found.Place(cell) is var at && at < found.Cells.Length ? found.Cells[at] : null;

    /// <summary>Where a number leads that was calculated from the address of a cell. Null for any other. The end of one cell can be the beginning of another.</summary>
    private RunPlace? PlaceAt(ulong address)
    {
        RunPlace? end = null;
        foreach ((ulong number, ulong cell) in _store.WithAddress)
        {
            if (number == 0 || CellAt(number, cell) is not byte[] all) continue;
            ulong offset = address - _store.World.AddressOf(number, cell);
            if (offset > (ulong)all.Length) continue;
            if (offset < (ulong)all.Length) return new RunPlace(number, cell, offset);
            end = new RunPlace(number, cell, offset);
        }
        return end;
    }

    private Span<byte> BytesAt(ulong number, ulong cell, ulong offset, ulong size)
        => CellAt(number, cell) is byte[] all && offset <= (ulong)all.Length && size <= (ulong)all.Length - offset ? all.AsSpan((int)offset, (int)size)
            : throw new InvalidOperationException($"The model reads or writes {size} bytes at {number}:{cell}:{offset} ({Find(number)?.Type}), where they are not, and has not asked.");

    /// <summary>The memory with other bytes there, which nobody knows.</summary>
    private RunMemory Forget(ulong number, ulong cell, ulong offset, ulong size)
    {
        var unknown = new byte[BytesAt(number, cell, offset, size).Length];
        for (int i = 0; i < unknown.Length; i++) unknown[i] = _store.World.Leftover((Asked << 20) + (ulong)i);
        return With(new NewBytes(number, cell, (int)offset, unknown), asked: Asked + 1);
    }

    /// <summary>Each cell still has something of its kind. An object that nobody knows has a number that no object has: what asks for it finds nothing.</summary>
    private RunMemory ForgetSome(ulong number, ulong first, ulong count)
    {
        if (count == 0) return With(null, asked: Asked + 1);
        return With(new NewCells(number, first, [.. CellsAt(number, first, count).ToArray().Select((c, i) => c switch
        {
            ulong => _store.World.LeftObject((Asked << 20) + (ulong)i),
            RunPlace => new RunPlace(_store.World.LeftObject((Asked << 20) + (ulong)i), 0, 0),
            byte[] bytes => bytes.Select((_, k) => _store.World.Leftover((Asked << 20) + (ulong)(i * 16) + (ulong)k)).ToArray(),
            _ => c,
        })]), asked: Asked + 1);
    }

    private static object?[] Cells(string cells)
        => [.. cells.Split(' ', StringSplitOptions.RemoveEmptyEntries).Select(static c => c switch { "o" => (object?)0UL, "p" => default(RunPlace), _ => BytesOf(c) })];

    private static byte[] BytesOf(string cell)
    {
        int at = cell.IndexOf('=', StringComparison.Ordinal);
        var bytes = new byte[int.Parse(at < 0 ? cell : cell.AsSpan(0, at), NumberStyles.None, CultureInfo.InvariantCulture)];
        if (at >= 0) BigInteger.Parse(cell.AsSpan(at + 1), NumberStyles.None, CultureInfo.InvariantCulture).TryWriteBytes(bytes, out _, isUnsigned: true);
        return bytes;
    }

    private RunMemory Add(RunObject made) => With(new NewObject(Next, made), next: Next + 1);

    /// <summary>What a function of the library gives.</summary>
    /// <param name="function">Its name behind <c>Dotnet.Memory.</c>.</param>
    /// <param name="a">What it is given behind the memory.</param>
    public object Calculate(string function, object[] a)
    {
        switch (function)
        {
            case "read8" or "read16" or "read32" or "read64" or "read128":
            {
                Span<byte> from = BytesAt(U(0), U(1), U(2), ulong.Parse(function.AsSpan(4), NumberStyles.None, CultureInfo.InvariantCulture) / 8);
                UInt128 got = 0;
                for (int i = from.Length - 1; i >= 0; i--) got = got << 8 | from[i];
                return got;
            }
            case "write8" or "write16" or "write32" or "write64" or "write128":
            {
                var bytes = new byte[int.Parse(function.AsSpan(5), NumberStyles.None, CultureInfo.InvariantCulture) / 8];
                var value = (UInt128)a[3];
                for (int i = 0; i < bytes.Length; i++) bytes[i] = (byte)(value >> (8 * i));
                BytesAt(U(0), U(1), U(2), (ulong)bytes.Length);
                return With(new NewBytes(U(0), U(1), (int)U(2), bytes));
            }
            case "writeDouble" or "writeSingle":
            {
                byte[] bytes = BitsOf(a[3], out bool isNone);
                BytesAt(U(0), U(1), U(2), (ulong)bytes.Length);
                return With(new NewBytes(U(0), U(1), (int)U(2), bytes), asked: isNone ? Asked + 1 : null);
            }
            case "bitsOfDouble": return (UInt128)BitConverter.ToUInt64(BitsOf(a[0], out _));
            case "bitsOfSingle": return (UInt128)BitConverter.ToUInt32(BitsOf(a[0], out _));
            case "readObject": return (UInt128)(CellAt(U(0), U(1)) is ulong number ? number : throw Outside("an object"));
            case "writeObject":
                if (CellAt(U(0), U(1)) is not ulong) throw Outside("an object");
                return With(new NewCells(U(0), U(1), [U(2)]));
            case "readPlace": return CellAt(U(0), U(1)) is RunPlace place ? Parts(place) : throw Outside("a reference");
            case "writePlace":
            {
                if (CellAt(U(0), U(1)) is not RunPlace) throw Outside("a reference");
                var parts = (object[])a[2];
                return With(new NewCells(U(0), U(1), [new RunPlace((ulong)(UInt128)parts[0], (ulong)(UInt128)parts[1], (ulong)(UInt128)parts[2])]));
            }
            case "holds": return CellAt(U(0), U(1)) is byte[] there && (UInt128)U(2) + U(3) <= (UInt128)there.Length;
            case "holdsObject": return CellAt(U(0), U(1)) is ulong && U(2) == 0;
            case "holdsPlace": return CellAt(U(0), U(1)) is RunPlace && U(2) == 0;
            case "forget": return Forget(U(0), U(1), U(2), U(3));
            case "overlaid":
                if (U(0) != U(3) || U(1) != U(4) || U(2) == U(5)) return this;
                (ulong after, ulong before) = (U(2) - U(5), U(5) - U(2));
                return after < U(6) ? Forget(U(0), U(1), U(2) + after, U(6) - after) : before < U(6) ? Forget(U(0), U(1), U(2), U(6) - before) : this;
            case "overlaidCells":
            {
                if (U(0) != U(2) || U(1) == U(3)) return this;
                (ulong behind, ulong ahead) = (U(1) - U(3), U(3) - U(1));
                return behind < U(4) ? ForgetSome(U(0), U(1) + behind, U(4) - behind) : ahead < U(4) ? ForgetSome(U(0), U(1), U(4) - ahead) : this;
            }
            case "forgetSome": return ForgetSome(U(0), U(1), U(2));
            case "forgetKept": return ForgetSome(U(0), Find(U(0))!.Begin, (ulong)Find(U(0))!.Cells.Length);
            case "ask": return With(null, asked: Asked + 1);
            case "tellNumber" or "tellWide" or "tellDouble" or "tellSingle" or "tellName" or "tellMemory":
            {
                RunMemory told = With(null, asked: Asked + 1);
                _store.World.Told(a[0], told);
                return told;
            }
            case "askUnless": return (bool)a[0] ? this : With(null, asked: Asked + 1);
            case "says": return _store.World.Says((string)a[0], Asked);
            case "answer64": return (UInt128)_store.World.Answer((string)a[0], Asked);
            case "addressOf":
                _store.WithAddress.Add((U(0), U(1)));
                return (UInt128)(U(0) == 0 ? 0 : _store.World.AddressOf(U(0), U(1)));
            case "forgetCells":
            {
                // Of cells that the object does not have, or that nobody knows, there is nothing to forget.
                RunObject forgotten = Find(U(0))!;
                ulong from = Math.Max(U(1), forgotten.Begin), end = Math.Min(U(1) + U(2), forgotten.Begin + (ulong)forgotten.Cells.Length);
                return from >= end ? this : With(new NewCells(U(0), from, new object?[end - from]));
            }
            case "learnObject" or "learnNumber":
            {
                if (CellAt(U(0), U(1)) is not null) return this;
                if (Find(U(0)) is not { } learned || learned.Place(U(1)) == learned.Cells.Length) throw new NotSupportedException("a field of a class whose file is not there");
                return With(new NewCells(U(0), U(1), [function == "learnObject" ? U(2) : BitConverter.GetBytes(U(3))[..(int)U(2)]]));
            }
            case "copy" when U(6) == 0: return this;
            case "clear" when U(3) == 0: return this;
            case "sameBytes" when U(6) == 0: return true;
            case "copyCells" when U(4) == 0: return this;
            case "clearCells" when U(2) == 0: return this;
            case "copy":
            {
                byte[] bytes = BytesAt(U(3), U(4), U(5), U(6)).ToArray();
                BytesAt(U(0), U(1), U(2), U(6));
                return With(new NewBytes(U(0), U(1), (int)U(2), bytes));
            }
            case "clear": return With(new NewBytes(U(0), U(1), (int)U(2), new byte[BytesAt(U(0), U(1), U(2), U(3)).Length]));
            case "sameBytes": return BytesAt(U(0), U(1), U(2), U(6)).ToArray().AsSpan().SequenceEqual(BytesAt(U(3), U(4), U(5), U(6)));
            case "holdsCells": return Find(U(0)) is { } array && TypeOf(array) == (string)a[1] && U(3) == 0 && (UInt128)U(2) + U(4) <= (UInt128)array.Length * U(5);
            case "copyCells":
            {
                object?[] cells = CellsAt(U(2), U(3), U(4)).ToArray();
                CellsAt(U(0), U(1), U(4));
                return With(new NewCells(U(0), U(1), [.. cells.Select(Own)]));
            }
            case "clearCells":
            {
                CellsAt(U(0), U(1), U(2));
                var one = (string)a[3];
                int each = Cells(one).Length;
                return With(new NewCells(U(0), U(1), [.. Enumerable.Range(0, (int)U(2) / Math.Max(each, 1)).SelectMany(_ => Cells(one))]));
            }
            case "sameText":
            {
                (ulong x, ulong y) = (U(0), U(1));
                if (x == y) return true;
                if (x == 0 || y == 0) return false;
                (RunObject first, RunObject second) = (Find(x)!, Find(y)!);
                if (first.Type == UnknownText || second.Type == UnknownText) throw new NotSupportedException("a text of .NET is compared");
                return first.Length == second.Length && Characters(first).SequenceEqual(Characters(second));
            }
            case "isKind":
            {
                if (Find(U(0)) is not { } one) return false;
                return TypeOf(one) == (string)a[1] || Names(2).Contains(TypeOf(one)) || (!Names(3).Contains(TypeOf(one)) && _store.World.IsBelow(TypeOf(one), (string)a[1]));
            }
            case "length": return (UInt128)(Find(U(0)) is { } measured ? measured.Type == UnknownText ? throw new NotSupportedException("the length of a text of .NET") : measured.Length : throw Outside("a length"));
            case "isOf": return Find(U(0)) is { } asked && TypeOf(asked) == (string)a[1];
            case "placeAt": return U(0) == 0 ? Parts(default) : Parts(PlaceAt(U(0)) ?? throw new NotSupportedException("where an address leads"));
            case "typeOf": return (UInt128)(Find(U(0)) is { } typed ? _store.World.TypeOf(TypeOf(typed)) : 0);
            case "isSameType": return Find(U(0)) is { } left && Find(U(1)) is { } right && TypeOf(left) == TypeOf(right);
            case "next": return (UInt128)Next;
            case "top": return (UInt128)Top;
            case "givenText": return (UInt128)Next;
            case "giveText": return Add(new RunObject(UnknownText, 0, []));
            case "addText": return Add(TextOf((string)a[0]));
            case "madeText": return (UInt128)(Units(0).Length == 0 ? _store.World.Literal(CoreLibrary, "") : Next);
            case "makeText": return Units(0).Length == 0 ? this : Add(TextOf(Units(0)));
            case "unitsOf": return U(0) == 0 ? [] : UnitsAt(Find(U(0)) ?? throw Outside("a text"));
            case "unitsAt" when U(3) == 0: return Array.Empty<object>();
            case "unitsAt": return UnitsIn(BytesAt(U(0), U(1), U(2), 2 * U(3)));
            case "bytesAt" when U(3) == 0: return Array.Empty<object>();
            case "bytesAt": return BytesAt(U(0), U(1), U(2), U(3)).ToArray().Select(static b => (object)(UInt128)b).ToArray();
            case "writeBytes" when ((object[])a[3]).Length == 0: return this;
            case "writeBytes": return With(new NewBytes(U(0), U(1), (int)U(2), BytesIn(3)));
            case "addBytes": return Add(new RunObject("byte[]", (uint)BytesIn(0).Length, [BytesIn(0)]));
            case "addUnits": return Add(new RunObject("char[]", (uint)Units(0).Length, [MemoryMarshal.AsBytes(Units(0).AsSpan()).ToArray()]));
            case "writeUnits" when Units(3).Length == 0: return this;
            case "writeUnits": return With(new NewBytes(U(0), U(1), (int)U(2), MemoryMarshal.AsBytes(Units(3).AsSpan()).ToArray()));
            case "unknownText":
            {
                // Nobody compares what depends on it. Of two worlds with opposite numbers, one has an even number here and the other an odd one. So the two texts differ in their length, in the first character and in the last one.
                ulong any = _store.World.Answer("the characters of a text", Asked);
                char end = any % 2 == 0 ? 'e' : 'o';
                return end + new string('.', (int)(any % 50)) + any.ToString("D20", CultureInfo.InvariantCulture) + end;
            }
            case "withText" when U(0) == 0: throw Outside("a text");
            case "withText": return this;
            case "keptTypeText": return (UInt128)_store.World.KeptTypeText(U(0), (string)a[1]);
            case "keptName": return (UInt128)_store.World.KeptName((string)a[0], Units(1));
            case "enumText": return (UInt128)(Rows(1).FirstOrDefault(r => r.Value == U(4)).Name is { } kept ? _store.World.KeptName((string)a[0], kept) : (bool)a[3] && U(4) == 0 ? _store.World.Literal(CoreLibrary, "0")
                : EnumNames.Of(Rows(1), (bool)a[3], U(4)) is null && U(5) < 300 ? _store.World.KeptNumber(U(5)) : Next);
            case "makeEnumText" when Rows(1).Any(r => r.Value == U(4)): return With(null, asked: Asked + 1);
            case "makeEnumText": return ((bool)a[3] && U(4) == 0) || (EnumNames.Of(Rows(1), (bool)a[3], U(4)) is null && U(5) < 300) ? this : Add(TextOf(Units(6)));
            case "makeWrittenNumber": return U(0) < 300 ? this : Add(TextOf(Units(1)));
            case "numberText": return (UInt128)(U(0) < 300 ? _store.World.KeptNumber(U(0)) : Next);
            case "makeNumberText": return U(0) < 300 ? this : Add(TextOf(U(0).ToString(CultureInfo.InvariantCulture)));
            case "currentCulture": return (UInt128)_store.World.CurrentCulture;
            case "currentNumbers": return (UInt128)_store.World.PartOf(_store.World.CurrentCulture, "NumberFormat");
            case "numbersOf": return (UInt128)_store.World.PartOf(U(0), "NumberFormat");
            case "datesOf": return (UInt128)_store.World.PartOf(U(0), "DateTimeFormat");
            case "localZone": return (UInt128)(ulong)_store.World.LocalZone(U(0));
            case "dateInCulture":
            {
                (uint status, string text) = _store.World.DateInCulture(U(0), Units(1), U(2), (long)U(3));
                return new object[] { (UInt128)status, ModelRunner.UnitsOf(text) };
            }
            case "lettersOf": return (UInt128)_store.World.PartOf(U(0), "TextInfo");
            case "orderOf": return (UInt128)_store.World.PartOf(U(0), "CompareInfo");
            case "inCase": return UnitsOfText(_store.World.InCase(U(0), (bool)a[1], Units(2)));
            case "hasPlainLetters": return _store.World.HasPlainLetters(U(0));
            case "isInCase": return Units(2) is var units && (units.Length == 0 || ((_store.World.HasNoCultures || (Ascii.IsValid(units) && _store.World.HasPlainLetters(U(0)))) && _store.World.InCase(U(0), (bool)a[1], units) == units));
            case "letterInCase": return (UInt128)_store.World.InCase(U(0), (bool)a[1], ((char)U(2)).ToString())[0];
            case "compareTexts": return (UInt128)(uint)_store.World.CompareTexts(U(0), (uint)U(1), Units(2), Units(3));
            case "beginsWith": return _store.World.IndexInCulture(U(0), (uint)U(1), (bool)a[2], isAtEdge: true, Units(3), Units(4)).Index >= 0;
            case "indexInCulture": return (UInt128)(uint)_store.World.IndexInCulture(U(0), (uint)U(1), (bool)a[2], isAtEdge: false, Units(3), Units(4)).Index;
            case "lengthInCulture": return (UInt128)(uint)_store.World.IndexInCulture(U(0), (uint)U(1), (bool)a[3], (bool)a[2], Units(4), Units(5)).Length;
            case "addBlankText": return Add(new RunObject(TextBeingMade, (uint)U(0), [new byte[Bounded(2 * (U(0) + 1))]]));
            case "finishText": return Find(U(0)) is { Type: TextBeingMade } made ? With(new NewObject(U(0), new RunObject("string", made.Length, made.Cells))) : this;
            case "addObject": return Add(new RunObject((string)a[0], 0, Cells((string)a[1])));
            case "addNumbers": return Add(new RunObject((string)a[0], (uint)U(2), [new byte[Bounded(U(1) * (uint)U(2))]]));
            case "addArray": return Add(ArrayOf());
            case "addArrayOf":
                Bounded(U(1) * 8);
                return Add(_store.World.NewArray(U(0), (uint)U(1)));
            case "pushArray": return With(new NewObject(Top, ArrayOf()), top: Top - 1);
            case "addObjectFrom": return Add(new RunObject((string)a[0], 0, Cells((string)a[2])) { Begin = U(1) });
            case "addThrown": return Add(new RunObject((string)a[0], 0, new object?[64]));
            case "push": return With(new NewObject(Top, new RunObject("variables", 0, Cells((string)a[0]))), top: Top - 1);
            case "pushBytes": return With(new NewObject(Top, new RunObject("variables", 0, [new byte[Bounded(U(0))]])), top: Top - 1);
            case "addBlock": return Add(new RunObject(Block, 0, [new byte[Bounded(U(0))]]));
            case "freeBlock" when U(0) == 0: return this;
            case "freeBlock": return With(new NewObject(U(0), new RunObject(Find(U(0))?.Type ?? "", 0, [])));
            case "sizeOfBlock": return (UInt128)(CellAt(U(0), 0) is byte[] block ? (ulong)block.Length : 0);
            case "drop":
            {
                ulong last = U(0);
                Return();
                return With(new Several([.. _store.Objects.Where(o => o.Value is not null && o.Key > Top && o.Key <= last).Select(static o => new NewObject(o.Key, null))]));
            }
            case "withData": return With(new NewObject(_store.World.DataOf((string)a[0]), new RunObject("a table in a file", 0, Cells((string)a[1]))));
            case "addCopy": return Find(U(0)) is { } copied ? Add(new RunObject(copied.Type, copied.Length, [.. copied.Cells.Select(Own)]) { Dimensions = copied.Dimensions, Begin = copied.Begin }) : throw Outside("a copy");
            case "setDimension":
            {
                RunObject grown = Find(U(0)) ?? throw Outside("an array");
                (uint, uint)[] dimensions = [.. grown.Dimensions];
                Array.Resize(ref dimensions, Math.Max(dimensions.Length, (int)U(1) + 1));
                dimensions[(int)U(1)] = ((uint)U(2), 0);
                return With(new NewObject(U(0), new RunObject(grown.Type, grown.Length, grown.Cells) { Dimensions = dimensions, Begin = grown.Begin }));
            }
            // The run of the model and that of the method are on one thread.
            case "threadNumber": return (UInt128)(uint)Environment.CurrentManagedThreadId;
            case "dimension": return (UInt128)(Find(U(0))?.Dimensions is { } counts && U(1) < (ulong)counts.Length ? counts[(int)U(1)].Count : throw Outside("a dimension"));
            case "firstIndex": return (UInt128)(Find(U(0))?.Dimensions is { } firsts && U(1) < (ulong)firsts.Length ? firsts[(int)U(1)].First : throw Outside("a dimension"));
            case "addDelegate": return Add(new RunObject((string)a[0], 0, [U(1), new RunCode((string)a[2])]));
            case "virtualCode": return Find(U(0)) is { } self ? _store.World.CodeFor(TypeOf(self), (string)a[1]) : throw Outside("a virtual method");
            case "isCode": return CellAt(U(0), 1) is RunCode code && code.Method == (string)a[1];
            case "callsOne": return Find(U(0)) is not { Length: > 0 };
            case "callAt": return (UInt128)(U(1) < (ulong)Calls(U(0)).Length ? Calls(U(0))[(int)U(1)] : 0);
            case "isSameDelegate": return TypeNameOf(U(0)) == TypeNameOf(U(1)) && Calls(U(0)) is var ones && Calls(U(1)) is var others && ones.Length == others.Length && ones.Zip(others).All(p => IsSameCall(p.First, p.Second));
            case "addCombined": return AddCalls(U(0), [.. Calls(U(0)), .. Calls(U(1))]);
            case "withoutCalls": return (UInt128)(CallsWithout(U(0), U(1)) switch { [] => 0, [ulong one] => one, var several => several.Length == Calls(U(0)).Length ? U(0) : Next });
            case "removeCalls": return CallsWithout(U(0), U(1)) is [_, _, ..] rest && rest.Length < Calls(U(0)).Length ? AddCalls(U(0), rest) : this;
            case "addCallList": return Add(new RunObject("System.Delegate[]", (uint)Calls(U(0)).Length, [.. Calls(U(0)).Select(static c => (object?)c)]));
            case "hashOfDelegate": return (UInt128)(uint)_store.World.HashOfDelegate(U(0));
            case "canHold": return CanHold(U(0), U(1));
            case "fitting": return (UInt128)(ulong)Enumerable.Range(0, Bounded(U(3))).TakeWhile(i => CanHold(U(0), CellAt(U(1), U(2) + (ulong)i) as ulong? ?? 0)).Count();
            case "isBelowTypeOf": return _store.World.IsBelow(TypeNameOf(U(0)), TypeNameOf(U(1)));
            case "holdsObjects": return Find(U(0)) is { } objects && (TypeOf(objects) == (string)a[1] || _store.World.IsBelow(TypeOf(objects), (string)a[1])) && U(3) == 0 && (UInt128)U(2) + U(4) <= objects.Length;
            case "enter": return With(null, locks: Locks.SetItem(U(0), Locks.GetValueOrDefault(U(0)) + 1));
            case "exit": return With(null, locks: Locks.SetItem(U(0), Math.Max(0, Locks.GetValueOrDefault(U(0)) - 1)));
            case "isEntered": return Locks.GetValueOrDefault(U(0)) > 0;
            // As other numbers of which nobody knows anything. None is that of a handle that was there before.
            case "newHandle": return (UInt128)(_store.World.Answer("the number of a new handle", Asked) | 1);
            case "newGCHandle": return (UInt128)(((_store.World.Answer("the number of a new handle", Asked) & 0xff_ffff_ffff_ffff) + 1) << 3);
            case "setHandle": return U(0) == 0 ? this : With(null, handles: Handles.SetItem(U(0), (U(1), U(2))));
            case "freeHandle": return With(null, handles: Handles.SetItem(U(0), null));
            case "isHandle": return HandleOf(U(0)) is not null;
            case "targetOf": return (UInt128)(HandleOf(U(0))?.Target ?? 0);
            case "dependentOf": return (UInt128)(HandleOf(U(0))?.Dependent ?? 0);
            case "fill" when U(5) == 0: return this;
            case "fill":
            {
                var filled = new byte[BytesAt(U(0), U(1), U(2), U(4) * U(5)).Length];
                for (int i = 0; i < filled.Length; i++) filled[i] = (byte)(U(3) >> (8 * (i % (int)U(4))));
                return With(new NewBytes(U(0), U(1), (int)U(2), filled));
            }
            case "pop": return With(new NewObject(U(0), null));
            default: throw new InvalidOperationException($"No function {function} of a memory.");
        }

        ulong U(int i) => (ulong)(UInt128)a[i];
        static object[] UnitsOfText(string text) => [.. text.Select(static c => (object)(UInt128)c)];
        (ulong Value, string Name)[] Rows(int i) => EnumNames.Rows(Units(i), a[i + 1]);

        byte[] BytesIn(int i) => [.. ((object[])a[i]).Select(static b => (byte)(UInt128)b)];

        string Units(int i) => new([.. ((object[])a[i]).Select(static c => (char)(UInt128)c)]);

        static RunObject TextOf(string text)
        {
            var bytes = new byte[2 * (text.Length + 1)];
            MemoryMarshal.AsBytes(text.AsSpan()).CopyTo(bytes);
            return new RunObject("string", (uint)text.Length, [bytes]);
        }

        static object[] UnitsAt(RunObject text) => text.Type == UnknownText ? throw new NotSupportedException("the characters of a text of .NET") : UnitsIn(Characters(text));
        static object[] UnitsIn(Span<byte> bytes) => [.. MemoryMarshal.Cast<byte, char>(bytes).ToArray().Select(static c => (object)(UInt128)c)];

        // Of a type, with so many elements that have these cells.
        RunObject ArrayOf()
        {
            Bounded(U(2) * 8);
            return new RunObject((string)a[0], (uint)U(2), [.. Enumerable.Range(0, (int)U(2)).SelectMany(_ => Cells((string)a[1]))]);
        }
        string[] Names(int i) => (string[])a[i];
        // Without the zero behind the last one.
        static Span<byte> Characters(RunObject text) => ((byte[])text.Cells[0]!).AsSpan(0, 2 * (int)text.Length);
        InvalidOperationException Outside(string what) => new($"The model reads or writes {what} at {U(0)} ({Find(U(0))?.Type}), where it is not, and has not asked.");
    }

    /// <summary>The bits of a real number. What is no number has some of the many patterns for that, with another seed another one.</summary>
    private byte[] BitsOf(object real, out bool isNone)
    {
        isNone = real is double.NaN or float.NaN;
        byte[] bytes = real is double number ? BitConverter.GetBytes(number) : BitConverter.GetBytes((float)real);
        if (!isNone) return bytes;
        for (int i = 0; i < bytes.Length; i++) bytes[i] = _store.World.Leftover((Asked << 20) + (ulong)i);
        // All bits of the exponent are ones, and the first one behind them says that nobody has to be told of it.
        bytes[^1] |= 0x7f;
        bytes[^2] |= (byte)(bytes.Length == 8 ? 0xf8 : 0xc0);
        return bytes;
    }

    /// <summary>The most bytes that a run may take for one array.</summary>
    private const ulong MostBytes = 1 << 28;

    private static int Bounded(ulong bytes) => bytes <= MostBytes ? (int)bytes : throw new NotSupportedException("an array that is too long for a run");

    /// <summary>Two cells never have one array of bytes.</summary>
    private static object? Own(object? cell) => cell is byte[] bytes ? bytes.Clone() : cell;

    private static string TypeOf(RunObject one) => one.Type == UnknownText ? "string" : one.Type;

    private Span<object?> CellsAt(ulong number, ulong first, ulong count)
        => Find(number) is { Begin: 0 } found && (UInt128)first + count <= (UInt128)found.Cells.Length ? found.Cells.AsSpan((int)first, (int)count) : throw new InvalidOperationException($"The model reads or writes {count} cells at {number}:{first}, where they are not, and has not asked.");

    /// <summary>What a cell has as a value of a model.</summary>
    public static object[] Parts(RunPlace place) => [(UInt128)place.Object, (UInt128)place.Cell, (UInt128)place.Offset];
}
