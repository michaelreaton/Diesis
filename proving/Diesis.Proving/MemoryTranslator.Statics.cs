// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System.Collections.Generic;
using System.Linq;
using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <summary>
/// A <c>readonly</c> static field has one value from the end of the static constructor on. So it is a constant of the program, as a text in the code is, and a call of which nobody knows what it does leaves it as it is. Where the
/// code of the constructor tells it, the class of the object is known as well.
/// </summary>
internal sealed partial class MemoryTranslator
{
    /// <summary>How long an array is that stands in a field which is written once. What is known of an object that the method makes belongs to the way, see <see cref="MemoryState.Classes"/>.</summary>
    private readonly Dictionary<ModelValue, ModelValue> _lengths = [];

    /// <summary>Reads a field that has been written once.</summary>
    /// <returns>Whether it is such a field.</returns>
    private bool LoadOnce(CilType owner, CodeAssembly assembly, FieldDefinitionHandle field, MemorySlot place, CilInstruction instruction, MemoryState state)
    {
        TypeDefinitionHandle type = assembly.Metadata.GetFieldDefinition(field).GetDeclaringType();
        // While the constructor itself runs, the field may still be empty.
        if (_method.IsStaticConstructor && _method.Assembly == assembly && _method.DeclaringType == type) return false;
        if (assembly.Library.StaticFields.OnceIn(assembly, field) is not { } once) return false;
        var context = new CilContext(owner.Arguments, []);
        MemoryLayout layout = FieldLayout(instruction);
        if (layout.IsObject)
        {
            ModelValue number = once.Value is { Operation: ILOpCode.Ldstr } text ? LiteralOf(assembly, text) : _values.Calculate(RealFunction.Named("Dotnet.onceSet"), place.Leaves[0]!.Arguments[0], place.Leaves[1]!);
            if (once.Value is { Operation: ILOpCode.Newobj or ILOpCode.Newarr }) NoteMade(number, assembly, context, once, state);
            Push(state, OnStack(layout, [number], instruction));
        }
        else
        {
            if (once.Value is not { } value || NumberIn(value, once.Before) is not { } constant || constant.Kind != KindOf(layout)) return false;
            Push(state, OnStack(layout, Narrow(constant, layout, instruction), instruction));
        }
        // A method of the program that the constructor calls can come to the field before it is written.
        if (!assembly.IsPartOfDotnet && !once.IsAlone) _started.Add(AnyClass.ForAll(owner.Text));
        return true;
    }

    /// <summary>Notes the class of the object that the constructor has made, and what a delegate calls or how long an array is.</summary>
    private void NoteMade(ModelValue number, CodeAssembly assembly, CilContext context, OnceSet once, MemoryState state)
    {
        CilInstruction value = once.Value!.Value;
        EntityHandle token = CilStack.TokenOf(value);
        _new.Add(number);
        try
        {
            if (value.Operation == ILOpCode.Newarr)
            {
                CilType array = assembly.Types.GetSZArrayType(CodeTypes.AsInSignature(CilMethod.TypeAt(assembly, token, context)));
                IsOfClass(number, array, state);
                _notes.Classes.TryAdd(number, [array]);
                if (once.Before is { } count && NumberIn(count, null) is { Kind: StackKind.Int32, Single: { IsLiteral: true } length } && length.Literal <= int.MaxValue) _lengths[number] = length;
                return;
            }
            CilMethod made = CilMethod.Resolve(assembly, token, context);
            CilType type = MemoryCode.TypeOf(made);
            if (type.Kind is not (CilTypeKind.Named or CilTypeKind.Generic) || type.Text == "System.String") return;
            bool isOfMethod = once.Before is { Operation: ILOpCode.Ldftn } && CodeTypes.IsDelegate(made.Assembly, made.DeclaringType);
            CilType? whose = isOfMethod && once.Whose is { } named ? CodeTypes.AsInSignature(CilMethod.TypeAt(assembly, CilStack.TokenOf(named), context)) : null;
            CilMethod? runs = isOfMethod ? CilMethod.ResolveForDelegate(whose, assembly, CilStack.TokenOf(once.Before!.Value), context) : null;
            IsOfClass(number, type, state, runs);
            _notes.Classes.TryAdd(number, [type]);
            if (runs is not null) _notes.Codes.TryAdd(number, [runs]);
            // The last thing that the constructor of an encoding is given says whether it throws.
            MemorySlot? last = once.Before is { } before ? NumberIn(before, null) : null;
            if ((made.Signature.ParameterTypes.Length < 2 || last is { Kind: StackKind.Int32, Single.IsLiteral: true }) && StrictBy(made, [.. made.Signature.ParameterTypes.Select(_ => last ?? new MemorySlot(StackKind.Int32, [_values.Literal(32, 0)]))]) is { } isStrict)
                state.Classes = state.Classes.SetItem(number, new KnownClass(type, IsStrict: isStrict));
        }
        catch (NotModeledException)
        {
            // Then it is any object.
        }
    }

    /// <summary>The number that a constant of the code is.</summary>
    private MemorySlot? NumberIn(CilInstruction value, CilInstruction? before) => value.Operation switch
    {
        // The difference of two of these has 16 bits in C#, and a -1 would be 65535.
        >= ILOpCode.Ldc_i4_m1 and <= ILOpCode.Ldc_i4_8 => new MemorySlot(StackKind.Int32, [_values.Literal(32, (uint)((int)value.Operation - (int)ILOpCode.Ldc_i4_0))]),
        ILOpCode.Ldc_i4 or ILOpCode.Ldc_i4_s => new MemorySlot(StackKind.Int32, [_values.Literal(32, (uint)value.Operand)]),
        ILOpCode.Ldc_i8 => new MemorySlot(StackKind.Int64, [_values.Literal(64, (ulong)value.Operand)]),
        ILOpCode.Ldc_r8 => new MemorySlot(StackKind.Real, [_values.Real(ModelType.Double, (ulong)value.Operand)]),
        ILOpCode.Ldc_r4 => new MemorySlot(StackKind.Real, [_values.Real(ModelType.Single, (uint)value.Operand)]),
        // C# writes a small `long` as an `int` that grows.
        ILOpCode.Conv_i8 or ILOpCode.Conv_u8 when before is { } small && NumberIn(small, null) is { Kind: StackKind.Int32 } number
            => new MemorySlot(StackKind.Int64, [_values.Resize(number.Single, 64, signed: value.Operation == ILOpCode.Conv_i8)]),
        _ => null,
    };

    /// <summary>The text that stands in the code.</summary>
    private ModelValue LiteralOf(CodeAssembly from, CilInstruction instruction)
        => LiteralOf(from, from.Metadata.GetUserString(System.Reflection.Metadata.Ecma335.MetadataTokens.UserStringHandle((int)instruction.Operand & 0xffffff)));

    private ModelValue LiteralOf(CodeAssembly from, string text)
    {
        ModelValue number = _values.Calculate(RealFunction.Named("Dotnet.literal"), _values.Text(ModelType.Text, from.Name), _values.Text(ModelType.Characters, text));
        _new.Add(number);
        return number;
    }
}
