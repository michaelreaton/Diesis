// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <summary>Delegates that are made of others, as <c>+=</c> and <c>-=</c> of an event make them, and what a delegate says of itself.</summary>
/// <remarks>The fields in which .NET has all this are others in each version. What the methods do with them is the same, and the library of the models has it. Nobody changes a delegate, so it does not matter what was written before.</remarks>
internal sealed partial class MemoryTranslator
{
    private static Meaning? MeaningOfDelegate(CilMethod called, int count) => (called.Name, count) switch
    {
        ("get_HasSingleTarget", 0) => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) =>
        {
            if (t.AskForDelegate(c, s, ref at) is { } on) t.PushBool(s, t.OfDelegate("callsOne", s, on));
        },
        ("get_Target" or "GetTarget", 0) => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) =>
        {
            if (t.AskForDelegate(c, s, ref at) is { } on) Push(s, t.OnObject(c.Method.Signature.ReturnType, t.OfDelegate("readObject", s, on, t.Number(0))));
        },
        ("TryGetAt", 1) => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) =>
        {
            if (t.AskForDelegate(c, s, ref at) is { } on) Push(s, t.OnObject(c.Method.Signature.ReturnType, t.OfDelegate("callAt", s, on, c.Given[1].Single)));
        },
        ("Equals", 1) => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) =>
        {
            if (t.AskForDelegate(c, s, ref at) is { } on) t.PushBool(s, t.OfDelegate("isSameDelegate", s, on, t.ObjectIn(c, 1)));
        },
        // C# writes the call of one of these for `==`, and they ask the object by its virtual method, which for every delegate is the one above.
        ("op_Equality" or "op_Inequality", 2) => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? _) =>
        {
            ModelValue first = t.ObjectIn(c), second = t.ObjectIn(c, 1), areOne = t._values.Or(t._values.Equal(first, second), t.OfDelegate("isSameDelegate", s, first, second));
            t.PushBool(s, c.Method.Name == "op_Equality" ? areOne : t._values.Not(areOne));
        },
        ("GetHashCode", 0) => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) =>
        {
            if (t.AskForDelegate(c, s, ref at) is { } on) Push(s, StackKind.Int32, t.OfDelegate("hashOfDelegate", s, on));
        },
        // Only this one is called with null, too.
        ("CombineImpl", 1) => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) =>
        {
            if (t.AskForDelegate(c, s, ref at) is not { } first) return;
            ModelValue second = t.ObjectIn(c, 1), hasNone = t.IsNull(second);
            if (!t.Fails(t._values.Not(t._values.Or(hasNone, t.OfDelegate("isSameType", s, first, second))), "System.ArgumentException", s, ref at)) return;
            ModelValue combined = t._values.Select(hasNone, first, t.Of("next", s.Memory));
            t._new.Add(combined);
            if (t.ExactOf(first, s) is { } type) t.IsOfClass(combined, type, s);
            s.Memory = t._values.Select(hasNone, s.Memory, t.Of("addCombined", s.Memory, first, second));
            Push(s, t.OnObject(c.Method.Signature.ReturnType, combined));
        },
        // Here .NET has asked for the types before.
        ("RemoveImpl", 1) => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) =>
        {
            if (t.AskForDelegate(c, s, ref at) is not { } first) return;
            ModelValue second = t.ObjectIn(c, 1), left = t.Of("withoutCalls", s.Memory, first, second);
            s.Memory = t.Of("removeCalls", s.Memory, first, second);
            Push(s, t.OnObject(c.Method.Signature.ReturnType, left));
        },
        ("GetInvocationList", 0) => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) =>
        {
            if (t.AskForDelegate(c, s, ref at) is not { } on) return;
            ModelValue list = t.New(s);
            t.IsOfClass(list, c.Method.Signature.ReturnType, s);
            s.Memory = t.Of("addCallList", s.Memory, on);
            Push(s, t.OnObject(c.Method.Signature.ReturnType, list));
        },
        _ => null,
    };

    private ModelValue OfDelegate(string function, MemoryState state, params ModelValue[] given) => Of(function, [WithoutWrites(state.Memory), .. given]);

    /// <summary>The delegate that a method is called on. Null when the way ends here because there is none.</summary>
    private ModelValue? AskForDelegate(MemoryCall call, MemoryState state, ref StepPlace? at)
    {
        ModelValue on = ObjectIn(call);
        return AskForObject(on, state, ref at) ? on : null;
    }
}
