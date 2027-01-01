// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <summary>What the runtime knows of threads, and of objects that the collector may take while somebody still asks for them.</summary>
internal sealed partial class MemoryTranslator
{
    // ---- threads --------------------------------------------------------------------------

    private static Meaning? MeaningOfThread(CilMethod called, int count) => (called.Name, count) switch
    {
        ("InitializeCurrentThread", 0) => ObjectOfThread,
        ("SleepInternal", 1) => Sleep,
        // These only let time go by.
        ("SpinWait", 1) or ("UninterruptibleSleep0", 0) => Nothing,
        ("Yield", 0) => static (MemoryTranslator t, MemoryCall _, MemoryState s, ref StepPlace? _) =>
        {
            t._conditions.Add(ConditionKind.OneThread);
            t.PushBool(s, t.Says("whether another thread runs in between", s));
        },
        ("Initialize", 0) when !called.IsStatic => NewThread,
        ("get_OptimalMaxSpinWaitsPerSpinIteration", 0) => static (MemoryTranslator t, MemoryCall _, MemoryState s, ref StepPlace? _) => Push(s, StackKind.Int32, t._values.Resize(t.Answer("how often a thread that waits goes around", s), 32, signed: false)),
        ("JoinInternal", 1) => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? _) => t.PushBool(s, t.EndsInTime(c.Given[1].Single, s)),
        _ => null,
    };

    /// <summary>Whether another thread ends while this one waits for it.</summary>
    private ModelValue EndsInTime(ModelValue milliseconds, MemoryState state)
    {
        _conditions.Add(ConditionKind.OneThread);
        // Timeout.Infinite
        ModelValue isPatient = _values.Equal(milliseconds, _values.Literal(32, uint.MaxValue));
        return isPatient == _values.True ? isPatient : _values.Or(isPatient, Says("whether a thread ends in time", state));
    }

    /// <summary>The constructors of <c>Thread</c> have the runtime make a thread for the object. It writes the address of what it has made, a number and the usual priority, and leaves the other fields as they are.</summary>
    private static void NewThread(MemoryTranslator t, MemoryCall call, MemoryState state, ref StepPlace? at)
    {
        t._conditions.Add(ConditionKind.OneThread);
        ModelValue on = t.ObjectIn(call);
        if (!t.AskForObject(on, state, ref at)) return;
        MemoryLayout layout = t.ObjectLayout(MemoryCode.TypeOf(call.Method), call.Instruction);
        (MemoryField inside, MemoryField number, MemoryField priority) = (Field("_DONT_USE_InternalThread"), Field("_managedThreadId"), Field("_priority"));
        if (t.Read(state, Place(inside), inside.Layout, ref at) is not [{ } before] || !t.Require(t._values.Equal(before, t.Number(0)), ref at, Lost, state)) return;
        ModelValue made = t.Answer("where the runtime has what it knows of a new thread", state);
        Write(inside, StackKind.Native, t._values.Select(t._values.Equal(made, t.Number(0)), t.Number(1), made), ref at);
        Write(number, StackKind.Int32, t._values.Resize(t.Answer("the number of a new thread", state), 32, signed: false), ref at);
        Write(priority, StackKind.Int32, t._values.Literal(32, 2), ref at);

        MemoryField Field(string name) => layout.Fields.Values.Single(f => f.Name == name);

        MemorySlot Place(MemoryField field) => PlaceAt(on, t.Number((ulong)field.Cell), t.Number(0), null);

        void Write(MemoryField field, StackKind kind, ModelValue value, ref StepPlace? at)
        {
            if (at is not null) t.Store(Place(field), field.Layout, new MemorySlot(kind, [value]), call.Instruction, state, ref at);
        }
    }

    /// <summary>
    /// The object of this thread stands in a field as soon as anybody has asked for it. The first time the runtime looks whether it has made one before, as it has for a thread that was started by code, and makes one if not. Nobody
    /// knows which it is.
    /// </summary>
    private static void ObjectOfThread(MemoryTranslator t, MemoryCall call, MemoryState state, ref StepPlace? at)
    {
        CilType type = call.Method.Signature.ReturnType;
        CodeAssembly core = call.Method.Assembly;
        FieldDefinitionHandle field = core.Metadata.GetTypeDefinition(call.Method.DeclaringType).GetFields().Single(f => core.Metadata.StringComparer.Equals(core.Metadata.GetFieldDefinition(f).Name, "t_currentThread"));
        ModelValue name = t.NameIn(type, call.Instruction), isThere = t.Says("whether the runtime has an object for this thread already", state), old = t.Answer("the object of this thread", state);
        // An answer that is no such object stands for none.
        isThere = t._values.And(isThere, t.Of("isOf", WithoutWrites(state.Memory), old, name));
        // Where there was one before, nobody ever sees the new one.
        MemoryLayout layout = t.ObjectLayout(type, call.Instruction);
        ModelValue made = t.New(state);
        t._conditions.Add(ConditionKind.OneThread);
        state.Memory = t.Of("addObject", state.Memory, name, t._values.Cells(MemoryLayout.TextOf(layout.Cells)));
        t.ForgetNumbers(made, layout, state, ref at);
        MemorySlot one = t.OnObject(type, t._values.Select(isThere, old, made));
        t.Store(t.PlaceOfStatic(MemoryCode.TypeOf(call.Method), core, field, call.Instruction, state), t.LayoutOf(type, call.Instruction), one, call.Instruction, state, ref at);
        if (at is not null) Push(state, one);
    }

    /// <summary>For what is so rare that a model may leave it open: the model is lost there, and names the method.</summary>
    private static void SaysNothing(MemoryTranslator t, MemoryCall call, MemoryState state, ref StepPlace? at)
        => t.CallUnknown(ProgramBorder.NameOf(call.Method, isNew: false, isOfAnyClass: false), call.Method, call.Given, call.Instruction, state, ref at);

    /// <summary>For code of a lock that only runs while another thread has it or waits for it. With no other thread, a lock is free or this thread has it, and nobody waits.</summary>
    private static void OnlyWithOthers(MemoryTranslator t, MemoryCall call, MemoryState state, ref StepPlace? at)
    {
        t._conditions.Add(ConditionKind.OneThread);
        Lost(t, state, at!);
        at = null;
    }

    // ---- the collector --------------------------------------------------------------------

    /// <summary>What <c>GC.GetGCMemoryInfo</c> asks for: numbers about the last collection, written into all fields of an object.</summary>
    private static void NumbersOfCollector(MemoryTranslator t, MemoryCall call, MemoryState state, ref StepPlace? at)
    {
        ModelValue into = t.ObjectIn(call);
        MemoryLayout layout = t.ObjectLayout(call.Method.Signature.ParameterTypes[0], call.Instruction);
        if (layout.Cells.Any(static c => c <= 0)) throw t.Refuse($"the method {call.Method.Display}", call.Instruction);
        t.ForgetNumbers(into, layout, state, ref at);
    }

    /// <summary>Forgets every number that an object has. What it leads to stays.</summary>
    private void ForgetNumbers(ModelValue into, MemoryLayout layout, MemoryState state, ref StepPlace? at)
    {
        if (!AskForObject(into, state, ref at)) return;
        for (int i = 0; i < layout.Cells.Length; i++)
            if (layout.Cells[i] > 0) state.Memory = Of("forget", state.Memory, into, Number((ulong)i), Number(0), Number((ulong)layout.Cells[i]));
    }

    // ---- weak references ------------------------------------------------------------------

    private const string IsTaken = "whether the collector has taken the target of a handle";

    /// <summary>A <c>DependentHandle</c> has two objects, and keeps the second one as long as the first is there. A <c>ConditionalWeakTable</c> is made of them, and its own code is followed.</summary>
    private static Meaning? MeaningOfDependentHandle(CilMethod called, int count) => (called.Name, count) switch
    {
        ("InternalAlloc" or "InternalAllocWithGCTransition", 2) => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? _) =>
        {
            ModelValue number = t.Of("newHandle", s.Memory);
            s.Memory = t.Of("ask", s.Memory);
            // The first of the two gives 0 when it has no room, and then the code asks the other one.
            if (c.Method.Name == "InternalAlloc") number = t._values.Select(t.Says("whether there is no room for a handle", s), t.Number(0), number);
            s.Memory = t.Of("setHandle", s.Memory, number, t.ObjectIn(c), t.ObjectIn(c, 1));
            Push(s, StackKind.Native, number);
        },
        ("InternalGetTarget", 1) => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) =>
        {
            if (!t.AskForHandle(c, s, ref at)) return;
            ModelValue target = t.Of("targetOf", s.Memory, c.Given[0].Single);
            Push(s, t.OnObject(c.Method.Signature.ReturnType, t._values.Select(t.Says(IsTaken, s), t.Number(0), target)));
        },
        ("InternalGetDependent", 1) => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) =>
        {
            if (t.AskForHandle(c, s, ref at)) Push(s, t.OnObject(c.Method.Signature.ReturnType, t.DependentOf(c, t.Says(IsTaken, s), s)));
        },
        ("InternalGetTargetAndDependent", 2) => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) =>
        {
            if (!t.AskForHandle(c, s, ref at)) return;
            ModelValue isTaken = t.Says(IsTaken, s), target = t._values.Select(isTaken, t.Number(0), t.Of("targetOf", s.Memory, c.Given[0].Single));
            if (t.Write(s, t.PlaceIn(c, 1), t.LayoutOf(c.Method.Signature.ReturnType, c.Instruction), [t.DependentOf(c, isTaken, s)], ValueSource.Own, c.Instruction, ref at)) Push(s, t.OnObject(c.Method.Signature.ReturnType, target));
        },
        ("InternalSetDependent", 2) => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) =>
        {
            if (t.AskForHandle(c, s, ref at)) s.Memory = t.Of("setHandle", s.Memory, c.Given[0].Single, t.Of("targetOf", s.Memory, c.Given[0].Single), t.ObjectIn(c, 1));
        },
        ("InternalSetTargetToNull", 1) => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) =>
        {
            if (t.AskForHandle(c, s, ref at)) s.Memory = t.Of("setHandle", s.Memory, c.Given[0].Single, t.Number(0), t.Of("dependentOf", s.Memory, c.Given[0].Single));
        },
        // The first of the two says when it could not do it, and then the code asks the other one.
        ("InternalFree", 1) => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) =>
        {
            if (!t.AskForHandle(c, s, ref at)) return;
            ModelValue isDone = t.Says("whether a handle is freed right away", s);
            s.Memory = t._values.Select(isDone, t.Of("freeHandle", s.Memory, c.Given[0].Single), s.Memory);
            t.PushBool(s, isDone);
        },
        ("InternalFreeWithGCTransition", 1) => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) =>
        {
            if (t.AskForHandle(c, s, ref at)) s.Memory = t.Of("freeHandle", s.Memory, c.Given[0].Single);
        },
        _ => null,
    };

    /// <summary>What .NET does with a number that is no handle, or was freed before, is not said anywhere.</summary>
    private bool AskForHandle(MemoryCall call, MemoryState state, ref StepPlace? at)
        => call.Given[0].Kind == StackKind.Native ? Require(Of("isHandle", state.Memory, call.Given[0].Single), ref at, Lost, state) : throw Refuse("a handle of another type", call.Instruction);

    /// <summary>The second object of a handle. When the code has taken the first one away, the collector takes the second at any time.</summary>
    private ModelValue DependentOf(MemoryCall call, ModelValue isTaken, MemoryState state)
    {
        ModelValue handle = call.Given[0].Single, target = Of("targetOf", state.Memory, handle), dependent = Of("dependentOf", state.Memory, handle);
        ModelValue isGone = _values.And(IsNull(target), Says("whether the collector has taken what a handle without a target has", state));
        return _values.Select(_values.Or(isTaken, isGone), Number(0), dependent);
    }

    /// <summary>The hash code of an object as <c>RuntimeHelpers.GetHashCode</c> gives it, if .NET has one for it yet, and 0 if not.</summary>
    private static void HashCodeIfAny(MemoryTranslator t, MemoryCall call, MemoryState state, ref StepPlace? at)
    {
        ModelValue on = t.ObjectIn(call);
        ModelValue hasNone = t._values.Or(t.IsNull(on), t.Says("whether an object has no hash code yet", state));
        Push(state, StackKind.Int32, t._values.Select(hasNone, t._values.Literal(32, 0), t._values.Calculate(RealFunction.Named("Dotnet.identityHash"), on)));
    }

    // ---- structs for the system -----------------------------------------------------------

    /// <summary>Whether the functions of the system see a value as .NET has it: a whole number, or a struct whose fields stand in their order and are all whole numbers.</summary>
    private static bool IsSameForSystem(CilType type)
    {
        if (type.Kind == CilTypeKind.Primitive) return IsWholeNumber(type) && !type.Is(PrimitiveTypeCode.Char);
        if (type.Kind != CilTypeKind.Named || !CodeTypes.IsStruct(type)) return false;
        (CodeAssembly assembly, TypeDefinitionHandle handle) = type.Assembly!.Resolve(type.Handle);
        TypeDefinition definition = assembly.Metadata.GetTypeDefinition(handle);
        if (!CodeTypes.IsStruct(assembly, handle) || (definition.Attributes & TypeAttributes.LayoutMask) == TypeAttributes.AutoLayout) return false;
        bool hasFields = false;
        foreach (FieldDefinitionHandle one in definition.GetFields())
        {
            FieldDefinition field = assembly.Metadata.GetFieldDefinition(one);
            if ((field.Attributes & FieldAttributes.Static) != 0) continue;
            CilType of = CodeTypes.AsInSignature(field.DecodeSignature(assembly.Types, CilContext.None)), under = CodeTypes.Underlying(of);
            if ((field.Attributes & FieldAttributes.HasFieldMarshal) != 0 || !IsSameForSystem(under)) return false;
            hasFields = true;
        }
        return hasFields;
    }

    private static void SizeForSystem(MemoryTranslator t, MemoryCall call, MemoryState state, ref StepPlace? at) => Push(state, StackKind.Int32, t._values.Literal(32, t.SizeOf(call.TypeArgument, call.Instruction)));

    // ---- texts ----------------------------------------------------------------------------

    /// <summary>A new text with zeros. The method of .NET that asks for it writes to it, or lets other code write to it, and then gives it back as a text.</summary>
    private static void BlankText(MemoryTranslator t, MemoryCall call, MemoryState state, ref StepPlace? at)
    {
        if (!MemoryCode.MakesText(t._code.OriginOf(call.Instruction).Method)) throw t.Refuse("a new text that is not given back", call.Instruction);
        ModelValue length = t.NativeIn(call, 0);
        // None is longer.
        if (!t.Fails(t._values.Not(t.UnsignedLess(length, t.Number(0x3fff_ffe0))), "System.OutOfMemoryException", state, ref at)) return;
        ModelValue made = t.New(state);
        CilType text = call.Method.Signature.ReturnType;
        state.Classes = state.Classes.SetItem(made, new KnownClass(text, Length: t._values.Resize(length, 32, signed: false), IsBeingMade: true));
        state.Memory = t.Of("addBlankText", state.Memory, t._values.Resize(length, 32, signed: false));
        Push(state, t.OnObject(text, made));
    }

    /// <summary>A method of .NET that makes texts gives one back. From here on nobody changes it.</summary>
    /// <param name="text">The text. It can be another one than the one that was made, as when there is nothing to do.</param>
    /// <param name="state">What there is.</param>
    private void FinishText(ModelValue text, MemoryState state)
    {
        // These are finished: a text of the code, null, and one that the method was given.
        if (text.IsLiteral || KnownTextOf(text) is not null || _given.Contains(text)) return;
        if (state.Classes.GetValueOrDefault(text) is { } known)
        {
            if (!known.IsBeingMade && known.Units is not null) return;
            state.Classes = state.Classes.SetItem(text, known with { IsBeingMade = false });
        }
        state.Memory = Of("finishText", state.Memory, text);
    }

    /// <summary>The objects that the method was given.</summary>
    private readonly HashSet<ModelValue> _given = [];

    private void AskForFinished(MemorySlot[] given, MemoryState state)
    {
        foreach (MemorySlot one in given) if (one is { Kind: StackKind.Object, Leaves: [{ } number] }) AskForFinished(number, state);
    }

    /// <summary>A text that is being made stands in no object as a text, and goes to no method that could give it back or that nobody knows.</summary>
    private void AskForFinished(ModelValue number, MemoryState state)
    {
        if (state.Classes.GetValueOrDefault(number) is { IsBeingMade: true }) throw new NotModeledException("a text that is given away before it is finished", _method.Display);
    }
}
