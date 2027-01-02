// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <remarks>
/// A field whose type has a <c>?</c> in C# may be null, and its model is an <c>Option</c>. Wherever the code reads such a field, the model goes two ways at once: one with null and one with the
/// array or object. So each way knows which it has, every later test is answered, and only a use of null fails, as in .NET. The same goes for a parameter with a <c>?</c>, and for what a method
/// gives back when that is null on some way.
/// </remarks>
internal sealed partial class MethodTranslator
{
    /// <summary>The type of what the last call gave when that may be null.</summary>
    private CilType? _givenType;

    /// <summary>Whether some way through the method gives null back.</summary>
    private bool _givesNull;

    /// <summary>What an instruction has just put on the stack, if it may be null and nothing has asked yet.</summary>
    private ModelValue? PerhapsNull(CilInstruction instruction, CodeState state)
    {
        if (!(instruction.Operation is ILOpCode.Ldfld or ILOpCode.Call or ILOpCode.Callvirt || IsLoadOfArgument(instruction.Operation)) || state.Stack.Count == 0) return null;
        ModelValue top = state.Stack[^1];
        if (top.Type.IsOptional) return top;
        return top.Place is { } place && state.Variable(place.Variable) is { } whole && _values.At(whole, place.Path.AsSpan()) is { Type.IsOptional: true } content ? content : null;
    }

    /// <summary>Puts null or the array or object in the place of what may be either.</summary>
    private void Decide(bool isNull, CilInstruction instruction, CodeState state)
    {
        ModelValue top = Pop(state, instruction);
        if (TestedAt(instruction) is { } tested)
        {
            DecideTested(tested, top, top.Place is { } at ? _values.At(state.Variable(at.Variable)!, at.Path.AsSpan()).Type : top.Type, isNull, state);
        }
        else if (isNull)
        {
            Push(state, _null);
        }
        else if (top.Place is { } place)
        {
            Push(state, _values.Address(place.Below(0)));
        }
        else if (_givenBack is { } back)
        {
            Push(state, _values.Address(back));
        }
        else if (_values.Content(top) is { Type.IsReference: true } content)
        {
            Make(content, _givenType ?? throw Refuse("an array or object in a copied struct", instruction), instruction, state);
        }
        else
        {
            Push(state, _values.Content(top));
        }
    }

    private bool IsLoadOf(CilInstruction instruction, Func<CodeParameter, bool> parameter)
        => LoadedBy(instruction) is { } number && parameter(_parameters[number]);

    /// <summary>The number of the parameter that an instruction loads.</summary>
    private static int? LoadedBy(CilInstruction instruction)
        => !IsLoadOfArgument(instruction.Operation) ? null : instruction.Operation is ILOpCode.Ldarg or ILOpCode.Ldarg_s ? (int)instruction.Operand : instruction.Operation - ILOpCode.Ldarg_0;

    private static bool IsLoadOfArgument(ILOpCode operation) => operation is ILOpCode.Ldarg or ILOpCode.Ldarg_s or (>= ILOpCode.Ldarg_0 and <= ILOpCode.Ldarg_3);

    /// <summary>Whether a parameter may be null in the model.</summary>
    private bool IsOptional(CodeParameter parameter)
        => parameter.IsTested || parameter is { MayBeNull: true, Function: null, KnownType: null } && CodeTypes.ElementOfMemory(parameter.Type) is null && CodeTypes.ElementOfSpan(parameter.Type) is null && !IsText(parameter.Type) && !parameter.Type.Is(PrimitiveTypeCode.Object) && !CodeTypes.IsDelegate(parameter.Type)
            && !IsTypeSlot(parameter.Type) && !IsExceptionType(parameter.Type) && HasNull(parameter.Type);

    /// <summary>Whether a type has a model with null in it. One without a model is refused by its name where the parameter is used.</summary>
    private bool HasNull(CilType type)
    {
        try
        {
            return TypeOf(type, null).CanBeNull;
        }
        catch (NotModeledException)
        {
            return false;
        }
    }

    /// <summary>The type of a parameter in the model.</summary>
    private ModelType TypeOfParameter(CodeParameter parameter) => parameter.IsTested ? TypeOfTested(parameter) : IsOptional(parameter) ? ModelType.OptionalOf(TypeOf(parameter.Type, null)) : TypeOf(parameter.Type, null);

    /// <summary>
    /// Whether a parameter, a field or a result that may be null, and was just put on the stack, only goes on to another one or into a field that may be null as well. Then nobody asks here, and the way need not go apart.
    /// </summary>
    /// <param name="code">The instructions of the block.</param>
    /// <param name="at">The one that has put it there.</param>
    /// <param name="value">What was put there.</param>
    /// <param name="content">The type of the array or object.</param>
    private bool GoesOn(CilInstruction[] code, int at, ModelValue value, ModelType content)
    {
        // An array, or an object that can change.
        bool isPlace = value.Place is not null;
        if (_open is not null || (!IsLoadOfArgument(code[at].Operation) && (isPlace || content.IsReference))) return false;
        int above = 0;
        foreach (CilInstruction next in code.Skip(at + 1))
        {
            switch (next.Operation)
            {
                case ILOpCode.Nop:
                    continue;
                case ILOpCode.Ldnull or ILOpCode.Ldstr or ILOpCode.Ldc_i8 or ILOpCode.Ldc_r4 or ILOpCode.Ldc_r8 or (>= ILOpCode.Ldc_i4_m1 and <= ILOpCode.Ldc_i4) or ILOpCode.Ldloc or ILOpCode.Ldloc_s or (>= ILOpCode.Ldloc_0 and <= ILOpCode.Ldloc_3):
                case { } load when IsLoadOfArgument(load):
                    above++;
                    continue;
                case ILOpCode.Stfld when above == 0 && !isPlace:
                    (CodeAssembly assembly, FieldDefinitionHandle field) = CodeTypes.FieldOf(_assembly, Token(next));
                    return assembly.NullMarkOf(field) == 2;
                case ILOpCode.Call or ILOpCode.Callvirt or ILOpCode.Newobj:
                    CilMethod callee = CilMethod.Resolve(_assembly, Token(next), _method.Context);
                    if (callee.Assembly.Name.StartsWith("System", StringComparison.Ordinal) || (isPlace && callee.Name.StartsWith("set_", StringComparison.Ordinal))) return false;
                    int number = callee.Signature.ParameterTypes.Length - 1 - above;
                    return number >= 0 && callee.Parameters[number + (callee.IsStatic ? 0 : 1)] is { MayBeNull: true } parameter && IsOptional(parameter) && TypeOf(parameter.Type, null) == content
                        && (!parameter.IsTested || IsLoadOf(code[at], p => p.Type.SameAs(parameter.Type)));
                default:
                    return false;
            }
        }
        return false;
    }

    /// <summary>Whether a call hands over null, or something of which nobody has asked yet, for a parameter that has a <c>?</c>.</summary>
    private bool IsPerhapsNull(CodeParameter parameter, ModelValue argument) => IsPerhapsNull(argument) && parameter.MayBeNull;

    private bool IsPerhapsNull(ModelValue argument) => argument == _null || argument.Type.IsOptional;

    /// <summary>The same, for a parameter that is known.</summary>
    private ModelValue HandedOver(ModelValue value, CodeParameter parameter, ModelType type, List<ModelType> handed, CilInstruction instruction)
        => parameter.IsTested ? HandedOverToTest(value, parameter.Type, type, handed, instruction) : HandedOver(value, type, handed, instruction);

    /// <summary>What a call hands over, as the model of the method takes it.</summary>
    private ModelValue HandedOver(ModelValue value, ModelType type, List<ModelType> handed, CilInstruction instruction)
    {
        if (value.Type == type) return value;
        if (type.IsOptional && value == _null) return _values.None(type);
        ModelType content = type.IsOptional ? type.Element! : type;
        if (value.Type != content) value = AsBase(value, content, instruction, handed) ?? throw Refuse(value == _null ? ArgumentNull : "a value of another type than its place", instruction);
        return type.IsOptional ? _values.Some(value) : value;
    }

    /// <summary>Whether a call hands over an array or object that is there, for a parameter that may be null. The place in the model of the method is then one step above that of the caller.</summary>
    private bool IsContentFor(ModelType type, ModelValue given, CodeState state)
        => type.IsOptional && given.Place is { } place && state.Variable(place.Variable) is { } whole && !_values.At(whole, place.Path.AsSpan()).Type.IsOptional;

    /// <summary>Where ways meet, one may have asked already whether a parameter is null and another may not.</summary>
    private void Lift(ModelValue[] ways)
    {
        if (ways.FirstOrDefault(static w => w.Type.IsOptional) is not { Type: var type }) return;
        for (int i = 0; i < ways.Length; i++)
        {
            if (ways[i].Type != type.Element) continue;
            RequireThere(ways[i], null, null);
            ways[i] = _values.Some(ways[i]);
        }
    }

    private bool Lift(ref ModelValue a, ref ModelValue b)
    {
        ModelValue[] ways = [a, b];
        Lift(ways);
        (a, b) = (ways[0], ways[1]);
        return true;
    }

    /// <summary>Whether an instruction needs what is behind a reference, and finds null: then it ends with an exception, and does nothing before.</summary>
    /// <returns>Null when it does not.</returns>
    private bool? UseOfNull(CilInstruction instruction, CodeState state, ref StepPlace? place)
    {
        int above = instruction.Operation switch
        {
            ILOpCode.Ldfld or ILOpCode.Ldflda or ILOpCode.Ldlen => 0,
            ILOpCode.Stfld or ILOpCode.Ldelema or ILOpCode.Ldelem or (>= ILOpCode.Ldelem_i1 and <= ILOpCode.Ldelem_ref) => 1,
            ILOpCode.Stelem or (>= ILOpCode.Stelem_i and <= ILOpCode.Stelem_ref) => 2,
            _ => -1,
        };
        if (above < 0 || !IsNullAt(above, state)) return null;
        // An instruction for the fields of an object may name a static field, too. .NET does not look at the object then.
        if (instruction.Operation is ILOpCode.Ldfld or ILOpCode.Ldflda or ILOpCode.Stfld && CodeTypes.FieldOf(_assembly, Token(instruction)) is var (home, field)
            && (home.Metadata.GetFieldDefinition(field).Attributes & FieldAttributes.Static) != 0) throw Refuse("a static field that is used as one of an object", instruction);
        if (place is not null && instruction.Operation is ILOpCode.Ldfld or ILOpCode.Ldflda)
        {
            RequireNullFirst(1, instruction, state, null);
            _usesNull = true;
        }
        return Fails(_values.True, "System.NullReferenceException", ref place);
    }

    /// <summary>Refuses a use of null when something behind it can fail, too, and it is not certain which of the two exceptions comes. See <see cref="NullBesideOthers"/>.</summary>
    /// <param name="takes">How many values the instruction takes from the stack.</param>
    /// <param name="instruction">The one that uses null or hands it over.</param>
    /// <param name="state">What is on the stack before it.</param>
    /// <param name="callee">The method that runs, when it is a call and that is known.</param>
    private void RequireNullFirst(int takes, CilInstruction instruction, CodeState state, CilMethod? callee)
    {
        bool?[] stack = [.. state.Stack.Select(v => IsNull(v, state))];
        if (stack.TakeLast(takes).Any(static v => v is not null)) RequireNullFirst(instruction, stack, state, false, callee);
    }

    /// <param name="instruction">The use of null, or the call of a method that finds it.</param>
    /// <param name="stack">Whether each value on the stack before it is null. See <see cref="IsNull"/>.</param>
    /// <param name="state">What the variables hold.</param>
    /// <param name="isFromWithin">Whether the method that is called finds the null itself.</param>
    /// <param name="callee">The method that runs, when it is a call and that is known.</param>
    private void RequireNullFirst(CilInstruction instruction, bool?[] stack, CodeState state, bool isFromWithin, CilMethod? callee)
    {
        if (NullNotFirst(instruction, stack, state, isFromWithin, callee) is { } refusal) throw refusal;
    }

    /// <summary>What <see cref="RequireNullFirst(CilInstruction, bool?[], CodeState, bool, CilMethod?)"/> throws. Null when it is certain which exception comes.</summary>
    private NotModeledException? NullNotFirst(CilInstruction instruction, bool?[] stack, CodeState state, bool isFromWithin, CilMethod? callee)
    {
        bool?[] variables = [.. state.Arguments.Concat(state.Locals).Select(v => IsNull(v, state))];
        string key = $"{instruction.Offset} {isFromWithin} {callee?.Display} {string.Concat(stack.Concat(variables).Select(static v => v switch { true => 'n', false => 'p', null => '-' }))}";
        if (!_nullIsFirst.TryGetValue(key, out bool isFirst)) _nullIsFirst.Add(key, isFirst = NullBesideOthers.IsCertain(_method, _blocks.Code, _localTypes, instruction.Offset, stack, variables, isFromWithin, callee));
        return isFirst ? null : Refuse("an object that is null where something else can fail, too", instruction);
    }

    /// <summary>Whether a value is null (true), may be null (false), or is something else (null).</summary>
    private bool? IsNull(ModelValue? value, CodeState state)
        => value is null ? null : value == _null ? true : value.Type.IsOptional || (value.Place is { } at && state.Variable(at.Variable) is { } whole && _values.At(whole, at.Path.AsSpan()).Type.IsOptional) ? false : null;

    private readonly Dictionary<string, bool> _nullIsFirst = [];

    /// <summary>Why there is no model, should the method use an object that is null: it calls itself where another exception could come first.</summary>
    private NotModeledException? _unlessItUsesNull;

    /// <summary>Whether the method uses an object that is null, and ends there.</summary>
    private bool _usesNull;

    /// <summary>Whether null stands on the stack below so many other values.</summary>
    private bool IsNullAt(int above, CodeState state) => state.Stack.Count > above && state.Stack[^(above + 1)] == _null;
}
