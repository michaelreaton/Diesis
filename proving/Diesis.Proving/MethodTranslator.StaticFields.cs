// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Collections.Immutable;
using System.Linq;
using System.Reflection;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;

namespace Diesis.Proving;

/// <remarks>
/// A <c>static readonly</c> field has a value that is known, see <see cref="StaticFields"/>. A number, a struct or a text stands in the model as if it stood in the code. An array gets a
/// definition of its own, so that a table is there once. Nothing may write to it, and nothing may hand it to anybody who could.
/// </remarks>
internal sealed partial class MethodTranslator
{
    /// <summary>For each static field with an array or object that this method reads, the variable for it. Two instructions that read one field find one array.</summary>
    private readonly Dictionary<(CodeAssembly Assembly, FieldDefinitionHandle Field), int> _staticFields = [];

    /// <summary>For what stands on the stack for bytes of the file, the field that has them.</summary>
    private readonly Dictionary<ModelValue, FieldDefinitionHandle> _data = [];

    private void RequireNoEffect(TypeDefinitionHandle type)
    {
        try
        {
            _assembly.Library.StaticFields.RequireNoEffect(_assembly, type, _models);
        }
        catch (NotModeledException)
        {
            throw Refuse("a type with a static constructor");
        }
    }

    private void ReadStatic(CilInstruction instruction, CodeState state)
    {
        try
        {
            (CodeAssembly home, FieldDefinitionHandle field) = CodeTypes.FieldOf(_assembly, Token(instruction));
            FieldDefinition definition = home.Metadata.GetFieldDefinition(field);
            bool isPlace = instruction.Operation == ILOpCode.Ldsflda;
            // The runtime writes this one itself.
            if (!isPlace && home.Library.StaticFields.IsEmptyText(home, field))
            {
                Push(state, _values.Characters(""));
                return;
            }
            // The bytes of a span that the compiler writes down.
            if (isPlace && home == _assembly && (definition.Attributes & FieldAttributes.HasFieldRVA) != 0)
            {
                ReadData(instruction, state);
                return;
            }
            CilType type = definition.DecodeSignature(home.Types, CilContext.None);
            if (!isPlace && IsForComparer(type) && home.Library.StaticFields.IgnoresCase(home, field, _method) is { } ignoresCase)
            {
                Push(state, ignoresCase ? _ignoringCase : _ordinal);
                return;
            }
            (ModelValue known, CilMethod? initializer) = home.Library.StaticFields.ValueOf(home, field, _method, _models);
            MixAll(known.Type);
            _makesOfBits |= HasNumberOfBits(known);
            if (isPlace)
            {
                if (type.IsReference || known.Type.CanBeNull) throw Refuse("a reference to a reference", instruction);
                _readOnly.Add(MadeAt(instruction, state));
                Make(OfStatic(), type, instruction, state);
                return;
            }
            if (!known.Type.CanBeNull)
            {
                ModelValue made = OfStatic();
                Push(state, IsAnyText(made) ? made : Widen(made, type, instruction));
                return;
            }
            if (known.Type.HasReferences || initializer is null || (known.Type.Kind != ModelTypeKind.Array && known.Type.Record is not { IsFixed: true })) throw Refuse("a static field for an object that can change", instruction);
            if (!_staticFields.TryGetValue((home, field), out int variable))
            {
                _staticFields.Add((home, field), variable = PlaceMadeAt(instruction));
                _madeTypes[variable] = type;
                _givenAway.Add(variable);
            }
            state.Variable(variable) = known.Type.Kind == ModelTypeKind.Array ? _values.Constant(initializer, known) : OfStatic();
            Push(state, _values.Address(new ModelPlace(variable, [])));

            // The object is there: a field that may be null has no value.
            ModelValue OfStatic()
            {
                HashSet<ModelValue> objects = [];
                ModelValue value = _values.Explained(() => Known(known), objects);
                if (objects.Count > 0) NoteMadeAgain(value, objects, Reason.Always, initializer?.Initializer is { IsWhole: true } || (initializer is not null && _models(initializer).ResultWhole is { IsAlways: true }) ? Reason.Always : null);
                return value;
            }
        }
        catch (NotModeledException problem)
        {
            throw Refuse(problem.Construct, instruction);
        }
    }

    /// <summary>Whether a static constructor has made a number of bits that may stand for no number. A constant in it that is a signalling NaN is refused where its code is read.</summary>
    private static bool HasNumberOfBits(ModelValue value) => value.Type.Kind == ModelTypeKind.Array && value.Type.Element!.IsBits ? false : value.Operation switch
    {
        ModelOperation.Calculate when RealFunction.All[(int)value.Literal].Name is "Dotnet.Double.ofBits" or "Dotnet.Single.ofBits" => MayBeNoNumber(value.Type, value.Arguments[0]),
        _ => value.Arguments.Any(HasNumberOfBits),
    };

    /// <summary>A value of <see cref="StaticFields"/> as one of this model.</summary>
    private ModelValue Known(ModelValue value)
        => StaticFields.Calculated(_values, value, [.. value.Arguments.Select(Known)]) ?? throw new InvalidOperationException("A static field has a value that is not known.");

    // ---- arrays that begin with bytes of the file -----------------------------------------

    private void ReadData(CilInstruction instruction, CodeState state)
    {
        if (Token(instruction) is not { Kind: HandleKind.FieldDefinition } token || (_assembly.Metadata.GetFieldDefinition((FieldDefinitionHandle)token).Attributes & FieldAttributes.HasFieldRVA) == 0) throw Refuse("the instruction ldtoken", instruction);
        ModelValue data = _values.Variable(ModelType.Opaque, null);
        _data.Add(data, (FieldDefinitionHandle)token);
        Push(state, data);
    }

    private void InitializeArray(CilInstruction instruction, CodeState state)
    {
        ModelValue data = Pop(state, instruction);
        ModelValue array = Pop(state, instruction);
        ModelValue content = Read(state, array, instruction);
        if (!_data.TryGetValue(data, out FieldDefinitionHandle field) || content is not { Operation: ModelOperation.NewArray, Arguments: [{ IsLiteral: true } length, _] } || length.Literal > StaticFields.MostElements)
            throw Refuse("an array with a long text of numbers", instruction);
        ModelValue[] elements = ElementsAt(field, TypeAt(array, instruction).Element!, content.Type.Element!, (int)length.Literal, instruction);
        Write(state, array, _values.Elements(content.Type.Element!, elements), instruction);
    }

    /// <summary>How many bytes of the file an element of an array has.</summary>
    private int SizeOf(ModelType element, CilType listed, CilInstruction instruction)
    {
        CilType type = CodeTypes.Underlying(listed);
        return element == ModelType.Bool ? 1 : element.IsFloating ? element.Width / 8 : type.Kind == CilTypeKind.Primitive && element.IsBits ? element.Width / 8 : throw Refuse("an array with bytes of the file", instruction);
    }

    /// <summary>The numbers that begin at a field with bytes of the file.</summary>
    private ModelValue[] ElementsAt(FieldDefinitionHandle field, CilType listed, ModelType element, int length, CilInstruction instruction)
    {
        int size = SizeOf(element, listed, instruction);
        ImmutableArray<byte> bytes = _assembly.DataAt(_assembly.Metadata.GetFieldDefinition(field).GetRelativeVirtualAddress(), length * size);
        if (bytes.Length < length * size || length > StaticFields.MostElements) throw Refuse("code that cannot be read", instruction);
        var elements = new ModelValue[length];
        for (int i = 0; i < elements.Length; i++)
        {
            ulong number = 0;
            for (int k = size - 1; k >= 0; k--) number = number << 8 | bytes[i * size + k];
            elements[i] = element.IsFloating ? NumberInCode(element, number, instruction)
                : element == ModelType.Bool ? number <= 1 ? _values.Bool(number == 1) : throw Refuse("code that cannot be read", instruction) : _values.Literal(size * 8, number);
        }
        return elements;
    }
}
