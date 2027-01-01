// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System.Collections.Generic;
using System.Collections.Immutable;
using System.Linq;
using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <summary>Handles of objects, of which <c>GCHandle</c> and the weak references are made, and blocks of bytes that the system gives outside of all objects.</summary>
internal sealed partial class MemoryTranslator
{
    // ---- handles --------------------------------------------------------------------------

    private static Meaning? MeaningOfHandle(CilMethod called, int count) => (called.Name, count) switch
    {
        ("InternalAlloc", 2) => MakeHandle,
        ("InternalFree", 1) => FreeHandle,
        ("InternalGet", 1) => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) =>
        {
            if (t.AskForHandle(c, s, ref at)) Push(s, t.OnObject(c.Method.Signature.ReturnType, t.HeldBy(c.Given[0].Single, s)));
        },
        ("InternalSet", 2) => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) =>
        {
            if (t.AskForHandle(c, s, ref at)) t.SetHeld(c.Given[0].Single, t.ObjectIn(c, 1), s);
        },
        ("InternalCompareExchange", 3) => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) =>
        {
            if (!t.AskForHandle(c, s, ref at)) return;
            ModelValue before = t.HeldBy(c.Given[0].Single, s);
            t.SetHeld(c.Given[0].Single, t._values.Select(t._values.Equal(before, t.ObjectIn(c, 2)), t.ObjectIn(c, 1), before), s);
            Push(s, t.OnObject(c.Method.Signature.ReturnType, before));
        },
        // It reads what the handle has, and does nothing with it.
        ("CheckUninitialized", 1) => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) =>
        {
            if (t.Fails(t._values.Equal(t.NativeIn(c, 0), t.Number(0)), "System.NullReferenceException", s, ref at)) t.AskForHandle(c, s, ref at);
        },
        _ => null,
    };

    /// <summary>A new handle. With one that is not weak, the collector leaves the object there, and with one that pins, it stays where it is until the handle is freed.</summary>
    private static void MakeHandle(MemoryTranslator t, MemoryCall call, MemoryState state, ref StepPlace? at)
    {
        ModelValue kind = call.Given[1].Single, number = t.Of("newGCHandle", state.Memory), on = t.ObjectIn(call);
        state.Memory = t.Of("ask", state.Memory);
        // GCHandleType.Weak, WeakTrackResurrection
        ModelValue isWeak = kind.IsLiteral ? t._values.Bool(kind.Literal < 2) : t.UnsignedLess(kind, t._values.Literal(32, 2));
        state.Memory = t.Of("setHandle", state.Memory, number, on, t._values.Select(isWeak, t.Number(0), t.Number(1)));
        // GCHandleType.Pinned
        if (kind is { IsLiteral: true } && kind.Literal == 3) state.Pins = state.Pins.SetItem(number, on);
        Push(state, StackKind.Native, number);
    }

    private static void FreeHandle(MemoryTranslator t, MemoryCall call, MemoryState state, ref StepPlace? at)
    {
        if (!t.AskForHandle(call, state, ref at)) return;
        ModelValue handle = call.Given[0].Single;
        state.Memory = t.Of("freeHandle", state.Memory, handle);
        ImmutableDictionary<ModelValue, ModelValue> others = state.Pins.Remove(handle);
        // When nobody knows which one it was, it can be any of them.
        state.Pins = others.Count < state.Pins.Count ? others : others.Clear();
    }

    /// <summary>Forgets what is pinned where a call may free the handle: one that has its number, or finds it in an object.</summary>
    private static void KeepPins(CilMethod called, List<ModelValue> arguments, MemoryState state)
    {
        if (state.Pins.IsEmpty || called is { TypeName: "System.Runtime.InteropServices.GCHandle", Name: "get_Target" or "AddrOfPinnedObject" or "get_IsAllocated" }) return;
        var seen = new HashSet<ModelValue>();
        var open = new Stack<ModelValue>(arguments.Skip(1));
        ModelValue memory = state.Memory;
        for (; memory.Operation == ModelOperation.Calculate && memory.Arguments.Count > 0 && memory.Arguments[0].Type == ModelType.Memory; memory = memory.Arguments[0])
            // The handle itself stands in no object by that.
            if (RealFunction.All[(int)memory.Literal].Name != "Dotnet.Memory.setHandle") foreach (ModelValue written in memory.Arguments.Skip(1)) open.Push(written);
        // Of two ways that met, nobody has looked at what each has written.
        if (memory.Operation == ModelOperation.Select) state.Pins = state.Pins.Clear();
        while (!state.Pins.IsEmpty && open.TryPop(out ModelValue? value))
        {
            if (!seen.Add(value) || value.Type == ModelType.Memory) continue;
            state.Pins = state.Pins.Remove(value);
            foreach (ModelValue part in value.Arguments) open.Push(part);
        }
    }

    /// <summary>What a handle has now. The collector may have taken it when the handle is weak.</summary>
    private ModelValue HeldBy(ModelValue handle, MemoryState state)
    {
        (ModelValue target, ModelValue isKept) = SetBefore(handle, state.Memory) ?? (Of("targetOf", state.Memory, handle), Of("dependentOf", state.Memory, handle));
        ModelValue isWeak = _values.Equal(isKept, Number(0));
        return isWeak == _values.False ? target : _values.Select(_values.And(isWeak, Says(IsTaken, state)), Number(0), target);
    }

    private void SetHeld(ModelValue handle, ModelValue target, MemoryState state)
        => state.Memory = Of("setHandle", state.Memory, handle, target, SetBefore(handle, state.Memory)?.Dependent ?? Of("dependentOf", state.Memory, handle));

    /// <summary>What was written into a handle before, when it is a new one and nobody else can have changed it since then. Null when that is not known.</summary>
    private static (ModelValue Target, ModelValue Dependent)? SetBefore(ModelValue handle, ModelValue memory)
    {
        if (!IsNewHandle(handle)) return null;
        while (memory.Operation == ModelOperation.Calculate && memory.Arguments.Count > 0 && RealFunction.All[(int)memory.Literal].Name is var name && name != "Dotnet.Memory.freeHandle")
        {
            if (name == "Dotnet.Memory.setHandle" && memory.Arguments[1] == handle) return (memory.Arguments[2], memory.Arguments[3]);
            // Two new handles are two numbers, but of any other one nobody knows that.
            if (name == "Dotnet.Memory.setHandle" && !IsNewHandle(memory.Arguments[1])) return null;
            memory = memory.Arguments[0];
        }
        return null;
    }

    private static bool IsNewHandle(ModelValue number) => number.Operation == ModelOperation.Calculate && RealFunction.All[(int)number.Literal].Name == "Dotnet.Memory.newGCHandle";

    /// <summary>A part of the number of a new handle. Its last three bits are 0, and .NET writes something of its own there.</summary>
    /// <returns>Null for another number, and for other bits.</returns>
    private ModelValue? PartOfHandle(ModelValue number, ulong bits)
    {
        const ulong Free = 7;
        ulong marks = 0;
        if (number is { Operation: ModelOperation.Or, Arguments: [{ } handle, { IsLiteral: true } mark] } && mark.Literal <= Free) (number, marks) = (handle, (ulong)mark.Literal);
        if (!IsNewHandle(number)) return null;
        marks &= bits;
        if ((bits & ~Free) == 0) return Number(marks);
        return (bits | Free) != ulong.MaxValue ? null : marks == 0 ? number : _values.Binary(ModelOperation.Or, number, Number(marks));
    }

    /// <summary>Whether an object may be pinned: one without references in it, or none at all.</summary>
    private static void IsPinnable(MemoryTranslator t, MemoryCall call, MemoryState state, ref StepPlace? at)
    {
        ModelValue on = t.ObjectIn(call);
        ModelValue hasObjects = t.ExactOf(on, state) is { } exact && t.HasObjects(exact) is { } known ? t._values.Bool(known) : t.SaysOf(t.IsType(t.Of("typeOf", WithoutWrites(state.Memory), on)), HasReferences);
        t.PushBool(state, t._values.Or(t.IsNull(on), t._values.Not(hasObjects)));
    }

    private const string HasReferences = "ContainsGCPointers";

    /// <summary>Whether the collector finds references in the objects of a class. Null when nobody can say it.</summary>
    private bool? HasObjects(CilType type)
    {
        if (type.Is(PrimitiveTypeCode.String)) return false;
        try
        {
            MemoryLayout layout = type.Kind == CilTypeKind.Array ? _layouts.Of(type.Element!) : CodeTypes.IsStruct(type) ? _layouts.Of(type) : _layouts.OfObject(type);
            return layout.IsUnknown || layout.Begin != 0 ? null : layout.Cells.Contains(MemoryLayout.ObjectCell);
        }
        catch (NotModeledException)
        {
            // Then the model asks for it.
            return null;
        }
    }

    // ---- memory of the system -------------------------------------------------------------

    private static Meaning? MeaningOfSystemMemory(string name, int count) => (name, count) switch
    {
        ("SystemNative_Malloc", 1) => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? _) => t.GiveBlock(t.NativeIn(c, 0), isCleared: false, t._values.False, s),
        ("SystemNative_AlignedAlloc", 2) => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) =>
        {
            ModelValue hasNone = t.GiveBlock(t.NativeIn(c, 1), isCleared: false, t._values.False, s), last = t.Plus(t.NativeIn(c, 0), t.Number(ulong.MaxValue));
            // That is what the function is for.
            if (t.AddressOf(s.Stack[^1], s, ref at) is { } address) t.Require(t._values.Or(hasNone, t._values.Equal(t._values.Binary(ModelOperation.And, address, last), t.Number(0))), ref at, Lost, s);
        },
        ("SystemNative_Calloc", 2) => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? _) =>
        {
            // For a product that has more than 64 bits there is no room.
            ModelValue each = t.NativeIn(c, 0), times = t.NativeIn(c, 1), all = t._values.Binary(ModelOperation.Multiply, each, times);
            ModelValue isTooLong = t._values.And(t._values.Not(t._values.Equal(each, t.Number(0))), t.UnsignedLess(t._values.Binary(ModelOperation.UnsignedDivide, t.Number(ulong.MaxValue), each), times));
            t.GiveBlock(all, isCleared: true, isTooLong, s);
        },
        ("SystemNative_Free" or "SystemNative_AlignedFree", 1) => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) => t.TakeBlock(c, s, ref at),
        ("SystemNative_Realloc", 2) => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) => t.MoveBlock(c, t.NativeIn(c, 1), s, ref at),
        ("SystemNative_AlignedRealloc", 3) => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) => t.MoveBlock(c, t.NativeIn(c, 2), s, ref at),
        _ => null,
    };

    /// <summary>The objects that are blocks of the system and were made in this method. Their addresses stay as they are.</summary>
    private readonly HashSet<ModelValue> _ofSystem = [];

    /// <summary>A new block, or null when the system has no room.</summary>
    /// <param name="size">How many bytes it has.</param>
    /// <param name="isCleared">Whether all of them are 0. Otherwise nobody knows them.</param>
    /// <param name="isTooLong">When there is no room in any case.</param>
    /// <param name="state">What there is before, and then after.</param>
    private ModelValue GiveBlock(ModelValue size, bool isCleared, ModelValue isTooLong, MemoryState state)
    {
        ModelValue hasNone = _values.Or(isTooLong, Says("whether the system has no room", state)), number = Of("next", state.Memory);
        // One that nobody gets is there as well, and nobody can find it.
        state.Memory = Of("addBlock", state.Memory, size);
        if (!isCleared) state.Memory = Of("forget", state.Memory, number, Number(0), Number(0), size);
        ModelValue given = _values.Select(hasNone, Number(0), number);
        _ofSystem.Add(given);
        _fixed.Add(given);
        Push(state, PlaceAt(given, Number(0), Number(0), size is { IsLiteral: true } && size.Literal > 0 && size.Literal < int.MaxValue ? BytesOf((int)size.Literal) : null) with { IsPinned = true });
        return hasNone;
    }

    /// <summary>A block goes back to the system. For null nothing happens, and what happens with anything else is not said anywhere.</summary>
    /// <returns>The block. Null when the way ends here.</returns>
    private ModelValue? TakeBlock(MemoryCall call, MemoryState state, ref StepPlace? at, bool isFreed = true)
    {
        MemorySlot place = call.Given[0].Kind == StackKind.Place ? PlaceIn(call, 0) : PointerTo(NativeIn(call, 0), state);
        ModelValue on = place.Leaves[0]!, isBlock = _values.And(Of("isOf", WithoutWrites(state.Memory), on, _values.Text(ModelType.Text, RunMemory.Block)), Of("holds", WithoutNumbers(state.Memory), on, Number(0), Number(0), Number(0)));
        ModelValue isBegin = _values.And(_values.Equal(place.Leaves[1]!, Number(0)), _values.Equal(place.Leaves[2]!, Number(0)));
        if (!Require(_values.Or(IsNull(on), _values.And(isBegin, isBlock)), ref at, Lost, state)) return null;
        if (isFreed) state.Memory = Of("freeBlock", state.Memory, on);
        return on;
    }

    /// <summary><c>realloc</c>: a new block that begins with what the old one has. When there is no room for it, the old one stays.</summary>
    private void MoveBlock(MemoryCall call, ModelValue size, MemoryState state, ref StepPlace? at)
    {
        if (TakeBlock(call, state, ref at, isFreed: false) is not { } old) return;
        ModelValue most = Of("sizeOfBlock", state.Memory, old), hasNone = GiveBlock(size, isCleared: false, _values.False, state), before = state.Memory;
        ModelValue number = state.Stack[^1].Leaves[0]!.Arguments[2], count = _values.Select(UnsignedLess(most, size), most, size);
        state.Memory = _values.Select(hasNone, before, Of("freeBlock", Of("copy", before, number, Number(0), Number(0), old, Number(0), Number(0), count), old));
    }
}
