// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Collections.Immutable;
using System.Linq;
using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <summary>
/// Whether every array, <c>Span&lt;T&gt;</c> and <c>Memory&lt;T&gt;</c> of a method goes only where one of its type belongs. In a model all of them are an array, and .NET does not ask either: it takes the bytes of a span
/// for a reference to an array, when the code says so. No compiler writes such code.
/// </summary>
internal sealed class OperandTypes
{
    private readonly CilMethod _method;
    private readonly CilType[] _locals;
    private readonly List<CilInstruction> _code;
    private readonly CodeAssembly _assembly;
    private readonly Dictionary<int, int> _at = [];
    private readonly Dictionary<int, ImmutableArray<Operand>> _before = [];
    private readonly Stack<int> _open = new();

    /// <summary>What is known of a value on the stack: its type, or that it is <c>null</c>. Neither when two ways bring different ones.</summary>
    private readonly record struct Operand(CilType? Type, bool IsNull = false);

    private static readonly Operand Null = new(null, true);

    private OperandTypes(CilMethod method, CilType[] locals, List<CilInstruction> code) => (_method, _locals, _code, _assembly) = (method, locals, code, method.Assembly);

    /// <summary>The first instruction that is given one of another type. Null when there is none.</summary>
    /// <param name="method">The method.</param>
    /// <param name="locals">The types of its variables.</param>
    /// <param name="body">Its blocks for exceptions.</param>
    /// <param name="code">Its instructions.</param>
    public static CilInstruction? FindOther(CilMethod method, CilType[] locals, MethodBodyBlock body, List<CilInstruction> code)
    {
        // A damaged method can have no code. That is refused elsewhere.
        if (code.Count == 0) return null;
        var types = new OperandTypes(method, locals, code);
        for (int i = 0; i < code.Count; i++) types._at.Add(code[i].Offset, i);
        types.Come(code[0].Offset, []);
        foreach (ExceptionRegion region in body.ExceptionRegions)
        {
            types.Come(region.HandlerOffset, region.Kind is ExceptionRegionKind.Catch or ExceptionRegionKind.Filter ? [default] : []);
            if (region.Kind == ExceptionRegionKind.Filter) types.Come(region.FilterOffset, [default]);
        }
        while (types._open.TryPop(out int at))
            if (!types.Follow(at)) return code[at];
        return null;
    }

    /// <summary>What another way brings to an instruction is put together with what was there. A jump out of the part of a method that is looked at leads nowhere.</summary>
    private void Come(int offset, ImmutableArray<Operand> stack)
    {
        if (!_at.TryGetValue(offset, out int at)) return;
        if (_before.TryGetValue(at, out ImmutableArray<Operand> known))
        {
            // That the depths are different is refused elsewhere.
            if (known.Length != stack.Length) return;
            ImmutableArray<Operand> both = [.. known.Zip(stack, Both)];
            if (both.SequenceEqual(known)) return;
            stack = both;
        }
        _before[at] = stack;
        _open.Push(at);
    }

    private static Operand Both(Operand one, Operand other)
        => one == other || other.IsNull ? one : one.IsNull ? other : one.Type is { } a && other.Type is { } b && (a.SameAs(b) || (IsArrayOfReferences(a) && IsArrayOfReferences(b))) ? one : default;

    /// <summary>An array of one class may stand where one of another class belongs: .NET asks what it is when something is written into it.</summary>
    private static bool IsArrayOfReferences(CilType type) => type.Kind == CilTypeKind.Array && type.Element is { } element && (element.IsReference || element.Is(PrimitiveTypeCode.String) || element.Is(PrimitiveTypeCode.Object));

    private static bool IsShown(CilType? type) => type is not null && (CodeTypes.ElementOfSpan(type) is not null || CodeTypes.ElementOfMemory(type) is not null);

    /// <summary>Whether a value may be put where one of a type belongs. For all other types than these three that is asked where the value is used.</summary>
    private static bool Fits(Operand value, CilType to)
    {
        to = WithoutMark(to);
        if (to.IsPlace && value.Type is { IsPlace: true })
        {
            CilType? there = to.Element, given = value.Type.Element;
            return !(IsLookedAt(there) || IsLookedAt(given)) || (there is not null && given is not null && Fits(new Operand(given), there) && Fits(new Operand(there), given));
        }
        // Where only one of them is a place, it is asked elsewhere as long as the other is none of the three.
        if (to.IsPlace) return !IsLookedAt(to.Element) && !IsLookedAt(value.Type);
        if (value.Type is { IsPlace: true }) return !IsLookedAt(value.Type.Element) && !IsLookedAt(to);
        if (IsShown(to) || IsShown(value.Type)) return value.Type is { } type && type.SameAs(to);
        if (to.Kind != CilTypeKind.Array) return true;
        return value.IsNull || (value.Type is { Kind: CilTypeKind.Array } from && (from.SameAs(to) || (IsArrayOfReferences(from) && IsArrayOfReferences(to))));

        static bool IsLookedAt(CilType? type) => type is { Kind: CilTypeKind.Array } || IsShown(type);
    }

    /// <summary>What an instruction makes of the stack. False when it is given a value that does not belong there.</summary>
    private bool Follow(int at)
    {
        CilInstruction instruction = _code[at];
        ImmutableArray<Operand> before = _before[at];
        ILOpCode operation = instruction.Operation;
        if (operation is ILOpCode.Calli or ILOpCode.Jmp) return true;
        // A part of a static constructor ends with the value of a field.
        if (operation == ILOpCode.Ret) return before.Length == 0 || _method.Initializer is not null || Fits(before[^1], _method.Signature.ReturnType);

        (int takes, int puts) = CilStack.Of(_assembly, instruction);
        // That there is less than it takes is refused elsewhere.
        if (takes > before.Length) return true;
        ImmutableArray<Operand> given = before[^takes..], rest = before[..^takes];
        if (!Accepts(instruction, given, at)) return false;
        Operand made = puts == 0 ? default : MadeBy(instruction, given);
        ImmutableArray<Operand> after = operation is ILOpCode.Leave or ILOpCode.Leave_s ? [] : operation == ILOpCode.Dup ? before.Add(before[^1]) : puts == 0 ? rest : rest.Add(made);
        if (instruction.IsBranch) Come((int)instruction.Operand, after);
        foreach (int target in instruction.Targets) Come(target, after);
        if (instruction.FallsThrough) Come(instruction.Next, after);
        return true;
    }

    private bool Accepts(CilInstruction instruction, ImmutableArray<Operand> given, int at)
    {
        switch (instruction.Operation)
        {
            case var store when CilStack.IsStore(store):
                return Fits(given[0], CilStack.LocalOf(instruction) is { } variable ? _locals[variable] : ArgumentAt(CilStack.ArgumentOf(instruction)!.Value));
            case ILOpCode.Stfld:
                return Try(() => TypeOfField(instruction)) is not { } field || Fits(given[1], field);
            case ILOpCode.Stsfld:
                return Try(() => TypeOfField(instruction)) is not { } shared || Fits(given[0], shared);
            case ILOpCode.Stobj:
                return Try(() => Named(instruction)) is not { } written || (Fits(given[0], PlaceOf(written)) && Fits(given[1], written));
            case ILOpCode.Ldobj or ILOpCode.Initobj:
                return Try(() => Named(instruction)) is not { } read || Fits(given[0], PlaceOf(read));
            case ILOpCode.Stind_ref:
                return given[0].Type is { IsPlace: true, Element: { } there } ? Fits(given[1], there) : !(given[1].Type is { Kind: CilTypeKind.Array } || IsShown(given[1].Type));
            case ILOpCode.Ldlen or (>= ILOpCode.Ldelema and <= ILOpCode.Ldelem_ref) or ILOpCode.Ldelem or (>= ILOpCode.Stelem_i and <= ILOpCode.Stelem_ref) or ILOpCode.Stelem:
                return given[0] is { IsNull: true } or { Type.Kind: CilTypeKind.Array };
            case ILOpCode.Call or ILOpCode.Callvirt or ILOpCode.Newobj:
                if (Try(() => Called(instruction)) is not { } called) return true;
                int first = given.Length - called.Signature.ParameterTypes.Length;
                for (int i = first; i < given.Length; i++)
                    if (!Fits(given[i], called.Signature.ParameterTypes[i - first])) return false;
                // `constrained.` has the place of a value for a method of its base class or interface.
                if (first != 1 || instruction.Operation == ILOpCode.Newobj || CilStack.TypeBefore(_code, at) is not null || Try(called.Owner) is not { } owner) return true;
                return Fits(given[0], owner.IsValueType || owner.Element is { IsValueType: true } ? PlaceOf(owner) : owner);
            default:
                return true;
        }
    }

    private Operand MadeBy(CilInstruction instruction, ImmutableArray<Operand> given)
    {
        CilType? type = instruction.Operation switch
        {
            _ when CilStack.LocalOf(instruction) is { } local => instruction.Operation is ILOpCode.Ldloca or ILOpCode.Ldloca_s ? PlaceOf(_locals[local]) : WithoutMark(_locals[local]),
            _ when CilStack.ArgumentOf(instruction) is { } argument => instruction.Operation is ILOpCode.Ldarga or ILOpCode.Ldarga_s ? PlaceOf(ArgumentAt(argument)) : ArgumentAt(argument),
            ILOpCode.Ldnull => null,
            ILOpCode.Ldfld or ILOpCode.Ldsfld => Try(() => TypeOfField(instruction)),
            ILOpCode.Ldflda or ILOpCode.Ldsflda => Try(() => TypeOfField(instruction)) is { } field ? PlaceOf(field) : null,
            ILOpCode.Newarr => Try(() => Named(instruction)) is { } element ? _assembly.Types.GetSZArrayType(element) : null,
            ILOpCode.Ldelema or ILOpCode.Unbox => Try(() => Named(instruction)) is { } there ? PlaceOf(there) : null,
            ILOpCode.Ldelem or ILOpCode.Ldobj or ILOpCode.Castclass or ILOpCode.Isinst or ILOpCode.Unbox_any => Try(() => Named(instruction)),
            ILOpCode.Ldelem_ref => given[0].Type is { Kind: CilTypeKind.Array } array ? array.Element : null,
            ILOpCode.Ldind_ref => given[0].Type is { IsPlace: true } place ? place.Element : null,
            ILOpCode.Newobj => Try(() => Called(instruction))?.Owner(),
            ILOpCode.Call or ILOpCode.Callvirt => Try(() => Called(instruction))?.Signature.ReturnType,
            _ => _assembly.Types.GetPrimitiveType(PrimitiveTypeCode.Int32),
        };
        return instruction.Operation == ILOpCode.Ldnull ? Null : new Operand(type is null ? null : WithoutMark(type));
    }

    /// <summary>What the signature of a parameter says. An object of a method is a reference to it, or to the place of a struct.</summary>
    private CilType ArgumentAt(int argument)
    {
        if (_method.IsStatic) return WithoutMark(_method.Signature.ParameterTypes[argument]);
        if (argument > 0) return WithoutMark(_method.Signature.ParameterTypes[argument - 1]);
        CilType type = _method.Parameters[0].Type;
        return type.IsValueType || type.Element is { IsValueType: true } ? PlaceOf(type) : type;
    }

    private CilType PlaceOf(CilType type) => _assembly.Types.GetByReferenceType(WithoutMark(type));

    /// <summary>The type without what a signature says beside it, such as that a caller may not write there, or that the object stays where it is.</summary>
    private static CilType WithoutMark(CilType type)
    {
        while (type.Element is { } marked && (type.Modifier is not null || (type.Kind == CilTypeKind.Other && type.Text.StartsWith("pinned ", StringComparison.Ordinal)))) type = marked;
        return type;
    }

    private CilType Named(CilInstruction instruction) => CodeTypes.AsInSignature(CilMethod.TypeAt(_assembly, CilStack.TokenOf(instruction), _method.Context));

    private CilType TypeOfField(CilInstruction instruction)
    {
        EntityHandle token = CilStack.TokenOf(instruction);
        if (token.Kind == HandleKind.FieldDefinition) return WithoutMark(_assembly.Metadata.GetFieldDefinition((FieldDefinitionHandle)token).DecodeSignature(_assembly.Types, _method.Context));
        MemberReference reference = ReferenceAt(token);
        return WithoutMark(reference.DecodeFieldSignature(_assembly.Types, new CilContext(CilMethod.TypeAt(_assembly, reference.Parent, _method.Context).Arguments, [])));
    }

    /// <summary>The signature of a called method with the types that stand for its type parameters, and the type that it belongs to.</summary>
    private sealed record CalledMethod(MethodSignature<CilType> Signature, Func<CilType> Owner);

    private CalledMethod Called(CilInstruction instruction)
    {
        EntityHandle token = CilStack.TokenOf(instruction);
        IReadOnlyList<CilType> ofMethod = [];
        if (token.Kind == HandleKind.MethodSpecification)
        {
            MethodSpecification specification = _assembly.Metadata.GetMethodSpecification((MethodSpecificationHandle)token);
            (ofMethod, token) = (specification.DecodeSignature(_assembly.Types, _method.Context), specification.Method);
        }
        if (token.Kind == HandleKind.MethodDefinition)
        {
            MethodDefinition definition = _assembly.Metadata.GetMethodDefinition((MethodDefinitionHandle)token);
            return new CalledMethod(definition.DecodeSignature(_assembly.Types, new CilContext(_method.Context.OfType, ofMethod)), () => CodeTypes.AsInSignature(CilMethod.TypeAt(_assembly, definition.GetDeclaringType(), _method.Context)));
        }
        MemberReference reference = ReferenceAt(token);
        if (reference.Parent.Kind == HandleKind.MethodDefinition) throw new NotModeledException("a method with a variable number of arguments");
        CilType owner = CilMethod.TypeAt(_assembly, reference.Parent, _method.Context);
        return new CalledMethod(reference.DecodeMethodSignature(_assembly.Types, new CilContext(owner.Arguments, ofMethod)), () => CodeTypes.AsInSignature(owner));
    }

    /// <summary>In damaged code, a token can be one of anything.</summary>
    private MemberReference ReferenceAt(EntityHandle token)
        => token.Kind == HandleKind.MemberReference ? _assembly.Metadata.GetMemberReference((MemberReferenceHandle)token) : throw new NotModeledException("code that cannot be read");

    /// <summary>A type that cannot be read is no type here. Where the translator comes to the instruction, it says so.</summary>
    private static T? Try<T>(Func<T> read) where T : class
    {
        try
        {
            return read();
        }
        catch (NotModeledException)
        {
            return null;
        }
    }
}
