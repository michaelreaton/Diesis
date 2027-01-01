// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Collections.Immutable;
using System.Linq;
using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <remarks>
/// An <c>out</c> parameter, a local variable that .NET does not clear, and the struct that a constructor makes begin with something that nobody knows. It need not even be a value of its type: a <c>bool</c> can be neither
/// true nor false. The code can write a struct field by field, and each field that it has not written yet stands for something unknown. A model that has this in it is refused. But what a method reads does not always show in
/// its model: a number can be dropped or compared with itself, and of some calls only a text or an exception is left. So each instruction is asked what it does with each value that it takes. It may move a struct,
/// read one field of it, or write there. Everything else counts as a use of all that is in it.
/// </remarks>
internal sealed partial class MethodTranslator
{
    private const string Unwritten = "a variable that is read before it is written";

    /// <summary>What stands for the fields that are not written yet.</summary>
    private readonly HashSet<ModelValue> _notWritten = [];

    /// <summary>The variables that begin like that and are no struct that can be written field by field. They have no value before they are written as a whole.</summary>
    private readonly HashSet<int> _withoutValue = [];

    /// <summary>In a method with any of these, everything that an instruction uses.</summary>
    private readonly HashSet<ModelValue> _used = [];

    /// <summary>Values in which there is no address.</summary>
    private readonly HashSet<ModelValue> _withoutAddress = [];

    /// <summary>What a variable has that the method has to write first. Null for everything but a struct that has only numbers in it: this has no value before it is written as a whole.</summary>
    private ModelValue? NotWritten(ModelType? type, int variable)
    {
        if (type is not null && HasOnlyNumbers(type)) return NotWritten(type, Unwritten);
        _withoutValue.Add(variable);
        return null;
    }

    /// <param name="type">The type of a struct.</param>
    /// <param name="construct">What the method is refused for when its model has one of the fields in it.</param>
    private ModelValue NotWritten(ModelType type, string construct)
    {
        // A struct without fields has one value, whatever lies there.
        if (IsEmpty(type)) return Nothing(type);
        ModelValue unknown = Missing(type, construct);
        _notWritten.Add(unknown);
        ModelValue content = unknown;
        foreach ((ImmutableArray<PlaceStep> path, ModelType empty) in EmptyIn(type, [])) content = _values.With(content, path.AsSpan(), Nothing(empty));
        return content;

        static bool IsEmpty(ModelType type) => type.Record is { IsObject: false, IsInterface: false, LeftOut.Count: 0, Definition: not null } && type.Parts.All(static p => IsEmpty(p.Type));

        static IEnumerable<(ImmutableArray<PlaceStep> Path, ModelType Type)> EmptyIn(ModelType type, ImmutableArray<PlaceStep> before)
            => type.Record is not { IsObject: false, IsInterface: false } ? []
                : type.Parts.SelectMany((p, i) => IsEmpty(p.Type) ? [(before.Add(new PlaceStep(i, null)), p.Type)] : EmptyIn(p.Type, before.Add(new PlaceStep(i, null))));
    }

    /// <summary>Whether a type is a struct of which each field is known, and is a number, a <c>bool</c> or such a struct itself.</summary>
    private static bool HasOnlyNumbers(ModelType type)
        => type.Record is { IsObject: false, IsInterface: false, LeftOut.Count: 0, Definition: not null } && type.Parts.All(static p => p.Type.Kind is ModelTypeKind.Bits or ModelTypeKind.Bool or ModelTypeKind.Real || HasOnlyNumbers(p.Type));

    /// <summary>The type of a local variable. Null for one without a model: that matters only where the code uses the variable, and there it is refused.</summary>
    private static ModelType? TypeOfLocal(CilType local)
    {
        if (local.IsPlace || local.IsReference) return null;
        try
        {
            return CodeTypes.Of(local);
        }
        catch (NotModeledException)
        {
            return null;
        }
    }

    /// <summary>Before an instruction: notes what it takes from the stack, and what of that it uses.</summary>
    private void Begin(CilInstruction instruction, CodeState state, StepPlace? place)
    {
        int takes = CilStack.Of(_assembly, instruction).Takes;
        state.Begin(place, takes);
        if (_notWritten.Count == 0 && _withoutValue.Count == 0) return;
        // What `ret` takes is what the method gives.
        int count = instruction.Operation == ILOpCode.Ret ? (_method.Signature.ReturnType.Is(PrimitiveTypeCode.Void) ? 0 : 1) : takes;
        int first = Math.Max(0, state.Stack.Count - count);
        for (int i = first; i < state.Stack.Count; i++)
            if (!IsOnlyMoved(instruction, state.Stack[i], i - first)) NoteUse(state.Stack[i], state, instruction);
    }

    /// <summary>Whether an instruction uses nothing of what is in a value, or behind an address: it puts it somewhere else, takes one field, or writes there. <see cref="Push"/> looks at the number that comes out of it.</summary>
    /// <param name="instruction">The instruction.</param>
    /// <param name="given">What it takes.</param>
    /// <param name="number">Which one of these it is. The first one lies deepest.</param>
    private bool IsOnlyMoved(CilInstruction instruction, ModelValue given, int number) => instruction.Operation switch
    {
        ILOpCode.Dup or ILOpCode.Pop or ILOpCode.Ldfld => true,
        var store when CilStack.IsStore(store) => true,
        ILOpCode.Ldflda or ILOpCode.Ldobj or ILOpCode.Initobj or (>= ILOpCode.Ldind_i1 and <= ILOpCode.Ldind_ref) => given.Place is not null,
        ILOpCode.Stfld or ILOpCode.Stobj or ILOpCode.Stind_i or (>= ILOpCode.Stind_ref and <= ILOpCode.Stind_r8) => number == 0 && given.Place is not null,
        ILOpCode.Call or ILOpCode.Callvirt or ILOpCode.Newobj => given.Place is not null && IsWrittenBy(instruction, number),
        _ => false,
    };

    /// <summary>Whether a method that is called does not read what is behind an argument: <c>out</c>, and the struct for a constructor, whose own models have been asked about that, and for a method that only writes or gives one field. <see cref="Push"/> looks at what such a method gives.</summary>
    private bool IsWrittenBy(CilInstruction instruction, int number)
    {
        try
        {
            CilMethod callee = _constrained is { } type ? CilMethod.ResolveIn(type, _assembly, Token(instruction), _method.Context) : CilMethod.Resolve(_assembly, Token(instruction), _method.Context);
            if (callee.IsStatic) return callee.Parameters[number].IsOnlyWritten;
            if (instruction.Operation == ILOpCode.Newobj) number++;
            return number == 0 ? callee.IsConstructor || OnlyMovesAField(callee) : callee.Parameters[number].IsOnlyWritten;
        }
        catch (NotModeledException)
        {
            return false;
        }
    }

    /// <summary>
    /// Whether a method of a struct writes what it is given to a field, or gives what is in one, and does nothing else, as the accessors that the compiler makes for <c>{ get; set; }</c>. A constructor calls them before each
    /// field has a value: <c>Start = start; End = Start + length;</c>.
    /// </summary>
    private static bool OnlyMovesAField(CilMethod callee)
        => !callee.IsStatic && callee.Address != 0 && CodeTypes.IsStruct(callee.Assembly, callee.DeclaringType)
            && callee.CodeToFollow() is var code && (FieldGivenBy(code) ?? FieldSetBy(code)) is not null;

    /// <summary>The instruction that reads the field, for a method that does nothing but give what is in a field of its object. Null for any other. Without optimization the result goes through a variable.</summary>
    private static CilInstruction? FieldGivenBy(CilInstruction[] code) => code switch
    {
        [{ Operation: ILOpCode.Ldarg_0 }, { Operation: ILOpCode.Ldfld } read, { Operation: ILOpCode.Ret }] => read,
        [{ Operation: ILOpCode.Ldarg_0 }, { Operation: ILOpCode.Ldfld } read, { Operation: ILOpCode.Stloc_0 }, { Operation: ILOpCode.Br_s } jump, { Operation: ILOpCode.Ldloc_0 } result, { Operation: ILOpCode.Ret }]
            when jump.Operand == result.Offset => read,
        _ => null,
    };

    /// <summary>The instruction that writes the field, for a method that does nothing but put what it is given into a field of its object. Null for any other.</summary>
    private static CilInstruction? FieldSetBy(CilInstruction[] code)
        => code is [{ Operation: ILOpCode.Ldarg_0 }, { Operation: ILOpCode.Ldarg_1 }, { Operation: ILOpCode.Stfld } written, { Operation: ILOpCode.Ret }] ? written : null;

    /// <summary>Notes that all of a value is used, and all that is behind the addresses in it.</summary>
    private void NoteUse(ModelValue given, CodeState state, CilInstruction instruction)
    {
        if (_notWritten.Count == 0 && _withoutValue.Count == 0) return;
        var seen = new HashSet<ModelValue>();
        var open = new Stack<ModelValue>([given]);
        while (open.TryPop(out ModelValue? value))
        {
            if (!seen.Add(value)) continue;
            if (value.Place is { } place)
            {
                if (state.Variable(place.Variable) is { } whole) open.Push(_values.At(whole, place.Path.AsSpan()));
                else if (_withoutValue.Contains(place.Variable)) throw Refuse(Unwritten, instruction);
                continue;
            }
            _used.Add(value);
            foreach (ModelValue address in AddressesIn(value)) open.Push(address);
        }
    }

    private List<ModelValue> AddressesIn(ModelValue value)
    {
        var found = new List<ModelValue>();
        var seen = new HashSet<ModelValue>();
        var open = new Stack<ModelValue>([value]);
        while (open.TryPop(out ModelValue? next))
        {
            if (_withoutAddress.Contains(next) || !seen.Add(next)) continue;
            if (next.Place is not null) found.Add(next);
            foreach (ModelPlace place in next.Pipeline?.Places ?? []) found.Add(_values.Address(place));
            foreach (ModelValue argument in next.Arguments) open.Push(argument);
        }
        if (found.Count == 0) _withoutAddress.UnionWith(seen);
        return found;
    }

    /// <summary>Refuses a method that uses something that was not written before. What a variable of a round or of joined ways has can come from each of its ways.</summary>
    private void RequireWrittenBefore()
    {
        if (_notWritten.Count == 0) return;
        Dictionary<ModelValue, List<ModelValue>> sources = SourcesOf([.. EveryPlace(_root)]);
        var seen = new HashSet<ModelValue>();
        var open = new Stack<ModelValue>(_used);
        while (open.TryPop(out ModelValue? value))
        {
            if (!seen.Add(value)) continue;
            if (_notWritten.Contains(value)) throw Refuse(Unwritten);
            foreach (ModelValue from in value.Arguments.Concat(sources.GetValueOrDefault(value, [])).Concat(_standsFor.GetValueOrDefault(value, []))) open.Push(from);
        }
    }
}
