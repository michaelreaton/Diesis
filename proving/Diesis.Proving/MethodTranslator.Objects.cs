// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System.Collections.Generic;
using System.Collections.Immutable;
using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <remarks>
/// A parameter of the type <c>object</c> that the method tests for one type, as <c>Equals(object)</c> does. Its model is an <c>Option</c> of that type: <c>none</c> stands for null and for every
/// object of another type, because the method cannot tell them apart. When it asks for null as well, the model is an <c>Option</c> of that: <c>none</c> for null, and <c>some none</c> for an object of
/// another type.
/// </remarks>
internal sealed partial class MethodTranslator
{
    /// <summary>Whether the method asks which of the two it has: null, or an object of another type.</summary>
    private bool _asksForNull;

    /// <summary>What stands for an object of another type than the one that the parameter with this number is tested for.</summary>
    private readonly Dictionary<ModelValue, int> _ofOtherType = [];

    /// <summary>What stands for null or such an object, while nobody has asked which.</summary>
    private readonly Dictionary<ModelValue, int> _nullOrOther = [];

    /// <summary>The objects that were found to be of the type, with it. Those that can change are known by their place.</summary>
    private readonly Dictionary<ModelValue, CilType> _foundToBe = [];

    /// <summary>The boxes in which the numbers and structs of such parameters are.</summary>
    private readonly Dictionary<ModelValue, ModelValue> _boxOf = [];

    /// <summary>The type of a tested parameter in the model.</summary>
    private ModelType TypeOfTested(CodeParameter parameter)
    {
        ModelType content = TypeOf(parameter.Type, null);
        bool isObject = content.Record is { IsObject: true, IsInterface: false };
        if (!isObject && (parameter.Type.IsReference || KnownType.TryFrom(_assembly, parameter.Type) is not { IsValueType: true, IsNullable: false }
            || content.Kind is not (ModelTypeKind.Bits or ModelTypeKind.Bool or ModelTypeKind.Real or ModelTypeKind.Record) || content.HasReferences || content.BeginsWithNull))
            throw Refuse($"a test whether an object is a {parameter.Type.Text}");
        return ModelType.OptionalOf(_asksForNull ? ModelType.OptionalOf(content) : content);
    }

    /// <summary>Which tested parameter an instruction has put on the stack, when it may still be null or of another type.</summary>
    private int? TestedAt(CilInstruction instruction) => LoadedBy(instruction) is { } number && _parameters[number].IsTested ? number : null;

    /// <summary>Puts null, an object of another type or the object itself in the place of a tested parameter, or what is left to ask.</summary>
    /// <param name="number">The number of the parameter.</param>
    /// <param name="top">What was loaded. In a loop, that is a variable of the loop.</param>
    /// <param name="type">The type that this has in the model.</param>
    /// <param name="isNone">The answer.</param>
    /// <param name="state">What the variables and the stack hold. It is changed.</param>
    private void DecideTested(int number, ModelValue top, ModelType type, bool isNone, CodeState state)
    {
        // Of the two questions that a model with null has, this is the first one.
        bool isFirst = type.Element!.IsOptional;
        if (isNone)
        {
            Push(state, !_asksForNull ? OneFor(_nullOrOther) : isFirst ? _null : OneFor(_ofOtherType));
            return;
        }
        if (top.Place is { } place)
        {
            Push(state, _values.Address(place.Below(0)));
            return;
        }
        ModelValue content = _values.Content(top);
        if (!content.Type.IsOptional && KnownType.TryFrom(_assembly, _parameters[number].Type) is { IsValueType: true } known)
        {
            if (!_boxOf.TryGetValue(content, out ModelValue? box))
            {
                _boxOf.Add(content, box = _values.Variable(ModelType.Opaque, null));
                _boxed.Add(box, (content, known));
                _boxFrom.Add(box, number);
            }
            content = box;
        }
        else if (!content.Type.IsOptional)
        {
            _foundToBe[content] = _parameters[number].Type;
        }
        Push(state, content);

        ModelValue OneFor(Dictionary<ModelValue, int> all)
        {
            foreach ((ModelValue one, int parameter) in all)
                if (parameter == number) return one;
            ModelValue made = _values.Variable(ModelType.Opaque, null);
            all.Add(made, number);
            return made;
        }
    }

    /// <summary><c>obj is T</c> and <c>obj as T</c>.</summary>
    private void TestType(CilInstruction instruction, CodeState state)
    {
        CilType type = TypeIn(instruction);
        ModelValue value = Pop(state, instruction);
        if (value.Type.Kind == ModelTypeKind.Exception)
        {
            if (!IsExceptionOfType(value, type, instruction)) value = _null;
        }
        else if (value != _null)
        {
            if (IsNotOfType(value, type)) value = _null;
            else if (!IsOfType(value, type)) throw Refuse("the instruction isinst", instruction);
        }
        Push(state, value);
    }

    /// <summary><c>(T)obj</c> for a class.</summary>
    private bool CastObject(CilInstruction instruction, CodeState state, ref StepPlace? place)
    {
        CilType type = TypeIn(instruction);
        ModelValue value = Pop(state, instruction);
        if (value.Type.Kind == ModelTypeKind.Exception)
        {
            if (!IsExceptionOfType(value, type, instruction)) return Fails(_values.True, "System.InvalidCastException", ref place);
        }
        else if (value != _null)
        {
            if (_ofOtherType.ContainsKey(value) && IsNotOfType(value, type)) return Fails(_values.True, "System.InvalidCastException", ref place);
            if (!IsOfType(value, type)) throw Refuse("the instruction castclass", instruction);
        }
        Push(state, value);
        return true;
    }

    /// <summary><c>(T)obj</c> for a number or a struct, when there is no box of that type. Null when it cannot be told.</summary>
    private bool? CastBox(ModelValue value, CilType type, ref StepPlace? place)
    {
        if (!IsTakenOutOfABox(type) || KnownType.TryFrom(_assembly, type) is not { IsValueType: true, IsNullable: false } known) return null;
        if (value == _null) return Fails(_values.True, "System.NullReferenceException", ref place);
        // An enum in a box can be taken out as its number, and a number as the enum, though "is" says no to both.
        return _ofOtherType.ContainsKey(value) && IsNotOfType(value, type) && !known.IsEnum && !known.IsPrimitive ? Fails(_values.True, "System.InvalidCastException", ref place) : null;
    }

    /// <summary>Whether an exception is of a type or of one derived from it. Of an exception that was made or caught here the type is known, and so the answer is, for every class.</summary>
    private bool IsExceptionOfType(ModelValue exception, CilType type, CilInstruction instruction)
    {
        if (type.Is(PrimitiveTypeCode.Object)) return true;
        if (type.Kind != CilTypeKind.Named || !IsExceptionType(type)) throw Refuse("a test of an exception for a type that is no exception", instruction);
        return IsOrDerivesFrom(exception.Type.Name!, type.Assembly!.Resolve(type.Handle), instruction);
    }

    private CilType TypeIn(CilInstruction instruction)
    {
        try
        {
            return CodeTypes.AsInSignature(CilMethod.TypeAt(_assembly, Token(instruction), _method.Context));
        }
        catch (NotModeledException problem)
        {
            throw Refuse(problem.Construct, instruction);
        }
    }

    /// <summary>Whether a value is known to be null or an object of another type.</summary>
    private bool IsNotOfType(ModelValue value, CilType type)
        => ((_ofOtherType.TryGetValue(value, out int number) || _nullOrOther.TryGetValue(value, out number)) && _parameters[number].Type.SameAs(type))
            || (_boxed.TryGetValue(value, out (ModelValue Value, KnownType Type) box) && !type.IsReference && KnownType.TryFrom(_assembly, type) is { IsValueType: true, IsNullable: false } known && !known.Equals(box.Type));

    /// <summary>Whether a value is known to be an object of a type, or of one derived from it.</summary>
    private bool IsOfType(ModelValue value, CilType type)
    {
        if (_boxed.TryGetValue(value, out (ModelValue Value, KnownType Type) box)) return !type.IsReference && KnownType.TryFrom(_assembly, type) is { } known && known.Equals(box.Type);
        if (_foundToBe.TryGetValue(value, out CilType? found) && found.SameAs(type)) return true;
        for (int i = 0; i < _parameters.Count; i++)
            if (_parameters[i].Type.SameAs(type) && IsParameter(value, i)) return true;
        return false;
    }

    /// <summary>Whether one of two references is to an object of a type, and the other one is null or to an object that is not of this type. Then they are not to one object.</summary>
    private bool AreOfOtherTypes(ModelValue a, ModelValue b)
    {
        return Is(a, b) || Is(b, a);

        bool Is(ModelValue other, ModelValue known)
            => (_ofOtherType.TryGetValue(other, out int number) || _nullOrOther.TryGetValue(other, out number)) && _parameters[number].Type is { IsReference: true } type && IsOfType(known, type);
    }

    /// <summary>What a call hands over for a tested parameter. An object that nothing can change any more is a value from here on, as it is for a parameter of its own type.</summary>
    private ModelValue ToTest(CodeState state, ModelValue argument, CodeParameter parameter, CilInstruction instruction)
        => argument.Place is null || parameter.IsPlace ? argument : parameter.Type.IsReference ? Narrow(state, argument, parameter.Type, instruction) : throw Refuse("an object of a type that is not known", instruction);

    /// <summary>What a call hands over for a tested parameter, as the model of the method takes it.</summary>
    /// <param name="value">What stands on the stack.</param>
    /// <param name="tested">For which type the method tests it.</param>
    /// <param name="type">The type of the parameter in the model.</param>
    /// <param name="handed">Gets the tested type when the object is of a class below it.</param>
    /// <param name="instruction">The call.</param>
    private ModelValue HandedOverToTest(ModelValue value, CilType tested, ModelType type, List<ModelType> handed, CilInstruction instruction)
    {
        bool asksForNull = type.Element!.IsOptional;
        if (value == _null) return _values.None(type);
        if (IsNotOfType(value, tested))
        {
            if (!asksForNull) return _values.None(type);
            return _nullOrOther.ContainsKey(value) ? throw Refuse("an object of a type that is not known", instruction) : _values.Some(_values.None(type.Element));
        }
        if (_boxed.TryGetValue(value, out (ModelValue Value, KnownType Type) box)) value = IsOfType(value, tested) ? box.Value : throw Refuse("an object of a type that is not known", instruction);
        // It goes on without a question. Its type in the model is not enough: an `int` and a `uint` have one.
        else if (value.Type == type && (tested.IsReference || IsTestedFor(value, tested))) return value;
        else if (tested.IsReference) value = AsBase(value, ContentOf(type), instruction, handed) ?? throw Refuse("an object of a type that is not known", instruction);
        else throw Refuse("an object of a type that is not known", instruction);
        return asksForNull ? _values.Some(_values.Some(value)) : _values.Some(value);
    }

    /// <summary>Whether a value is what the method was given for a parameter that it tests for this type itself, and nobody has asked yet.</summary>
    private bool IsTestedFor(ModelValue value, CilType type)
    {
        for (int i = 0; i < _parameters.Count; i++)
            if (_parameters[i].IsTested && _parameters[i].Type.SameAs(type) && _given[i] == value) return true;
        if (_sameInRounds.TryGetValue(value, out ModelValue? outside)) return IsTestedFor(outside, type);
        // After a question about null, what goes on is the object without the mark that says whether it is there.
        return value.Operation == ModelOperation.Content && value.Type.IsOptional && IsTestedFor(value.Arguments[0], type);
    }

    /// <summary>What a variable of a round has in each one, since no round changes it.</summary>
    private readonly Dictionary<ModelValue, ModelValue> _sameInRounds = [];

    /// <summary>Whether what a call hands over has no place that the method could change.</summary>
    private bool IsNoObjectOfType(ModelValue given) => given == _null || _ofOtherType.ContainsKey(given) || _nullOrOther.ContainsKey(given);

    /// <summary>What is behind each <c>Option</c>.</summary>
    private static ModelType ContentOf(ModelType type) => type.IsOptional ? ContentOf(type.Element!) : type;

    private ModelValue ContentOf(ModelValue value) => value.Type.IsOptional ? ContentOf(_values.Content(value)) : value;

    /// <summary>The path from a parameter to what is behind each <c>Option</c>.</summary>
    private ImmutableArray<PlaceStep> PathToContent(int parameter) => _given[parameter] is { } given ? PathToContent(given.Type) : [];

    private static ImmutableArray<PlaceStep> PathToContent(ModelType type) => type.IsOptional ? [new PlaceStep(0, null), .. PathToContent(type.Element!)] : [];
}
