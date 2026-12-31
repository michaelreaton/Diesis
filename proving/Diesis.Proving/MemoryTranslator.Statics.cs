// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System.Collections.Generic;
using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <summary>
/// A <c>readonly</c> static field has one value from the end of the static constructor on. So it is a constant of the program, as a text in the code is, and a call of which nobody knows what it does leaves it as it is. The code of the
/// constructor tells of what class the object is that it has made.
/// </summary>
internal sealed partial class MemoryTranslator
{
    /// <summary>The arrays of which it is known how long they are. No array ever changes its length.</summary>
    private readonly Dictionary<ModelValue, ModelValue> _lengths = [];

    /// <summary>Reads a field that has been written once.</summary>
    /// <returns>Whether it is such a field.</returns>
    private bool LoadOnce(CilType owner, CodeAssembly assembly, FieldDefinitionHandle field, MemorySlot place, CilInstruction instruction, MemoryState state)
    {
        TypeDefinitionHandle type = assembly.Metadata.GetFieldDefinition(field).GetDeclaringType();
        // While the constructor itself runs, the field may still be empty.
        if (_method.IsStaticConstructor && _method.Assembly == assembly && _method.DeclaringType == type) return false;
        if (assembly.Library.StaticFields.OnceIn(assembly, field) is not { } once) return false;
        var constructor = new CilMethod(assembly, once.Constructor, new CilContext(owner.Arguments, []));
        MemoryLayout layout = FieldLayout(instruction);
        if (layout.IsObject)
        {
            if (once.Value.Operation is not (ILOpCode.Newobj or ILOpCode.Newarr or ILOpCode.Ldstr)) return false;
            ModelValue number = once.Value.Operation == ILOpCode.Ldstr ? LiteralOf(assembly, once.Value) : _values.Calculate(RealFunction.Named("Dotnet.onceSet"), place.Leaves[0]!.Arguments[0], place.Leaves[1]!);
            if (once.Value.Operation != ILOpCode.Ldstr) NoteMade(number, constructor, once, state);
            _new.Add(number);
            Push(state, OnStack(layout, [number], instruction));
        }
        else
        {
            if (NumberIn(once) is not { } constant || constant.Kind != KindOf(layout)) return false;
            Push(state, OnStack(layout, Narrow(constant, layout, instruction), instruction));
        }
        // A method of the program that the constructor calls can come to the field before it is written.
        if (!assembly.IsPartOfDotnet && !once.IsAlone) _started.Add(AnyClass.ForAll(owner.Text));
        return true;
    }

    /// <summary>Notes the class of the object that the constructor has made, and what a delegate calls or how long an array is.</summary>
    private void NoteMade(ModelValue number, CilMethod constructor, OnceSet once, MemoryState state)
    {
        CodeAssembly assembly = constructor.Assembly;
        EntityHandle token = CilStack.TokenOf(once.Value);
        try
        {
            if (once.Value.Operation == ILOpCode.Newarr)
            {
                IsOfClass(number, assembly.Types.GetSZArrayType(CodeTypes.AsInSignature(CilMethod.TypeAt(assembly, token, constructor.Context))), state);
                if (once.Before is { } count && NumberIn(new OnceSet(once.Constructor, count, null, false)) is { Kind: StackKind.Int32, Single: { IsLiteral: true } length } && length.Literal <= int.MaxValue) _lengths[number] = length;
                return;
            }
            CilMethod made = CilMethod.Resolve(assembly, token, constructor.Context);
            CilType type = MemoryCode.TypeOf(made);
            if (type.Kind is not (CilTypeKind.Named or CilTypeKind.Generic) || type.Text == "System.String") return;
            bool isOfMethod = once.Before is { Operation: ILOpCode.Ldftn } && CodeTypes.IsDelegate(made.Assembly, made.DeclaringType);
            IsOfClass(number, type, state, isOfMethod ? CilMethod.Resolve(assembly, CilStack.TokenOf(once.Before!.Value), constructor.Context) : null);
        }
        catch (NotModeledException)
        {
            // Then it is any object.
        }
    }

    /// <summary>The number that a constant of the code is.</summary>
    private MemorySlot? NumberIn(OnceSet once)
    {
        CilInstruction value = once.Value;
        return value.Operation switch
        {
            >= ILOpCode.Ldc_i4_m1 and <= ILOpCode.Ldc_i4_8 => new MemorySlot(StackKind.Int32, [_values.Literal(32, (uint)(value.Operation - ILOpCode.Ldc_i4_0))]),
            ILOpCode.Ldc_i4 or ILOpCode.Ldc_i4_s => new MemorySlot(StackKind.Int32, [_values.Literal(32, (uint)value.Operand)]),
            ILOpCode.Ldc_i8 => new MemorySlot(StackKind.Int64, [_values.Literal(64, (ulong)value.Operand)]),
            ILOpCode.Ldc_r8 => new MemorySlot(StackKind.Real, [_values.Real(ModelType.Double, (ulong)value.Operand)]),
            ILOpCode.Ldc_r4 => new MemorySlot(StackKind.Real, [_values.Real(ModelType.Single, (uint)value.Operand)]),
            // C# writes a small `long` as an `int` that grows.
            ILOpCode.Conv_i8 or ILOpCode.Conv_u8 when once.Before is { } small && NumberIn(new OnceSet(once.Constructor, small, null, false)) is { Kind: StackKind.Int32 } number
                => new MemorySlot(StackKind.Int64, [_values.Resize(number.Single, 64, signed: value.Operation == ILOpCode.Conv_i8)]),
            _ => null,
        };
    }

    /// <summary>The text that stands in the code.</summary>
    private ModelValue LiteralOf(CodeAssembly from, CilInstruction instruction)
    {
        string text = from.Metadata.GetUserString(System.Reflection.Metadata.Ecma335.MetadataTokens.UserStringHandle((int)instruction.Operand & 0xffffff));
        ModelValue number = _values.Calculate(RealFunction.Named("Dotnet.literal"), _values.Text(ModelType.Text, from.Name), _values.Text(ModelType.Characters, text));
        _new.Add(number);
        return number;
    }
}
