// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Globalization;
using System.Linq;
using System.Numerics;

namespace Diesis.Proving;

/// <summary>How two keys are compared, as <c>Comparer&lt;T&gt;.Default</c> does it.</summary>
internal enum KeyOrder
{
    /// <summary>Whole numbers with a sign.</summary>
    Signed,

    /// <summary>Whole numbers without a sign, and characters.</summary>
    Unsigned,
    Bool,
    Double,
    Single,
    Decimal,
}

/// <summary>What a value is made by. No operation here can fail; what can is a step of <see cref="ModelStep"/>.</summary>
internal enum ModelOperation
{
    Variable,
    Literal,
    True,
    False,

    Add,
    Subtract,
    Multiply,
    SignedDivide,
    UnsignedDivide,
    SignedRemainder,
    UnsignedRemainder,
    And,
    Or,
    Xor,
    Complement,
    Negate,
    ShiftLeft,
    SignedShiftRight,
    UnsignedShiftRight,

    /// <summary>To more bits, with copies of the highest.</summary>
    SignExtend,

    /// <summary>To more bits, with zeros.</summary>
    ZeroExtend,

    /// <summary>The lowest bits.</summary>
    Truncate,

    Equal,
    SignedLess,
    UnsignedLess,
    SignedAddOverflows,
    UnsignedAddOverflows,
    SignedSubtractOverflows,
    UnsignedSubtractOverflows,
    SignedMultiplyOverflows,
    UnsignedMultiplyOverflows,
    SignedDivideOverflows,

    BoolNot,
    BoolAnd,
    BoolOr,

    /// <summary>One of two values, by a bool.</summary>
    Select,

    /// <summary>One part of a value that has parts. Its number is the literal.</summary>
    Part,

    /// <summary>A value made of its parts.</summary>
    Whole,

    /// <summary>One element of an array. The last argument is the value that there would be outside of the array.</summary>
    Element,

    /// <summary>An array with another value at one place.</summary>
    SetElement,

    /// <summary>The length of an array.</summary>
    Length,

    /// <summary>Whether an array has an element of this number.</summary>
    InRange,

    /// <summary>An array of so many equal values.</summary>
    NewArray,

    /// <summary>An array without elements.</summary>
    EmptyArray,

    /// <summary>An array by its elements.</summary>
    Elements,

    /// <summary>The array of a static field, by the name that it has in Lean.</summary>
    Constant,

    /// <summary>An array with one more element at its end.</summary>
    Push,

    /// <summary>An array of the same length with one value everywhere.</summary>
    Fill,

    /// <summary>The elements of one array and then those of another.</summary>
    Append,

    /// <summary>An array with its elements in the other order.</summary>
    Reverse,

    /// <summary>
    /// The elements of an array in the order of their keys, which are in an array of the same length. Those with equal keys stay as they stand. The literal is a <see cref="KeyOrder"/> and, for the largest first, one
    /// more bit.
    /// </summary>
    Sort,

    /// <summary>An array into which a part of another was copied: that one, the number of the first element there, the array, the number of the first element here, and how many.</summary>
    Copy,

    /// <summary>A <c>double</c>, <c>float</c> or <c>decimal</c> that stands in the code: its bits, the highest 64 last.</summary>
    Real,

    /// <summary>
    /// A text that stands in the code. It is the name of the value, and null has none. Its type is <see cref="ModelType.Characters"/>, and <see cref="ModelType.Text"/> as a key.
    /// </summary>
    Text,

    /// <summary>Whether a text is null.</summary>
    IsNull,

    /// <summary>The characters of a text as an array. Those of null are none.</summary>
    Units,

    /// <summary>The text with the characters of an array.</summary>
    TextOf,

    /// <summary>The null of a type with one.</summary>
    None,

    /// <summary>An array or object where there might be null.</summary>
    Some,

    /// <summary>Whether it is null.</summary>
    IsNone,

    /// <summary>The array or object that is there. The last argument is the value that there would be in place of null.</summary>
    Content,

    /// <summary>What a dictionary has for a key: the value of the last pair that was written with it, or null. The arguments are the pairs and the key.</summary>
    Lookup,

    /// <summary>What a calculation with such numbers gives. Which one it is, the literal says: its place in <see cref="RealFunction.All"/>.</summary>
    Calculate,

    /// <summary>A place where a value is. No finished model has one.</summary>
    Address,

    /// <summary>A delegate, or the address of the code of a method. No finished model has one.</summary>
    Function,

    /// <summary>The number of a cell of an object, with the name of the field for a reader.</summary>
    CellNumber,

    /// <summary>The cells of a new object. The literal text says which.</summary>
    Cells,

    /// <summary>The names of some types. The literal text has one in each line.</summary>
    Names,

    /// <summary>Two texts one behind the other, as in the name of <c>List&lt;T&gt;</c> where <c>T</c> can be any class.</summary>
    JoinedText,

    /// <summary>A call that works in a memory has ended with a value: the value, unless there is none, and the memory.</summary>
    EndValue,

    /// <summary>It has ended with an exception: the number of the object, and the memory.</summary>
    EndThrows,

    /// <summary>It has read or written where nothing is.</summary>
    EndLost,
}

/// <summary>One value. Equal values are one object, so a repeated calculation is seen as such.</summary>
internal sealed class ModelValue
{
    internal ModelValue(ModelOperation operation, ModelType type, ModelValue[] arguments, UInt128 literal, string? name, int id)
    {
        Operation = operation;
        Type = type;
        Arguments = arguments;
        Literal = literal;
        Name = name;
        Id = id;
    }

    public ModelOperation Operation { get; }

    public ModelType Type { get; }

    public IReadOnlyList<ModelValue> Arguments { get; }

    public UInt128 Literal { get; }

    /// <summary>The name a variable has in the code, if it has one, and a text itself.</summary>
    public string? Name { get; }

    public int Id { get; }

    /// <summary>For an address, the place.</summary>
    public ModelPlace? Place { get; init; }

    /// <summary>For a delegate, the method that it runs. The object that it runs it on is its argument.</summary>
    public CilMethod? Function { get; init; }

    /// <summary>For a LINQ pipeline that nothing has walked yet, its source and its steps. No finished model has one.</summary>
    public LinqPipeline? Pipeline { get; init; }

    /// <summary>For the array of a static field, its elements. They are values of <see cref="StaticFields"/>, and the part of the static constructor that made them is <see cref="Function"/>.</summary>
    public ModelValue? Content { get; init; }

    public bool IsLiteral => Operation == ModelOperation.Literal;
}

/// <summary>
/// Makes values, and simplifies while doing so.
/// </summary>
/// <remarks>
/// Every rule here is part of what has to be trusted. There are only rules that make the model of a method
/// independent of how the compiler wrote it down: a comparison that went through a variable,
/// a test turned round, a conversion there and back, a calculation with two literals or a question about them.
/// Nothing is calculated beyond that. Each rule is a true equation about the operations, and
/// <c>CompiledCodeRuleTests</c> has each of them proved by the kernel.
/// </remarks>
internal sealed partial class ModelValues
{
    private readonly Dictionary<Key, ModelValue> _known = [];
    private readonly List<ModelValue> _variables = [];
    private readonly Dictionary<(ModelRecord Record, string Parts), ModelValue> _wholes = [];
    private readonly Dictionary<string, ModelValue> _addresses = [];
    private readonly Dictionary<(ModelType Element, string Values), ModelValue> _lists = [];
    private readonly Dictionary<CilMethod, ModelValue> _constants = [];
    private readonly Dictionary<string, ModelValue> _pipelines = [];
    private readonly Dictionary<(ModelType Type, string? Text), ModelValue> _texts = [];
    private readonly Dictionary<(ModelType Type, CilMethod Method, ModelValue? On), ModelValue> _functions = [];

    private readonly Dictionary<(ModelOperation Operation, UInt128 Number, string Text), ModelValue> _named = [];
    private readonly Dictionary<(ModelOperation Operation, ModelType Type, string Arguments), ModelValue> _long = [];

    private readonly record struct Key(ModelOperation Operation, ModelType Type, UInt128 Literal, int A, int B, int C, int D, int E);

    public ModelValues()
    {
        True = Make(ModelOperation.True, ModelType.Bool);
        False = Make(ModelOperation.False, ModelType.Bool);
    }

    public ModelValue True { get; }

    public ModelValue False { get; }

    /// <summary>A new variable, different from every other.</summary>
    public ModelValue Variable(ModelType type, string? name)
    {
        var variable = new ModelValue(ModelOperation.Variable, type, [], 0, name, NextId);
        _variables.Add(variable);
        return variable;
    }

    public ModelValue Literal(int width, UInt128 value)
        => Make(ModelOperation.Literal, ModelType.Bits(width), Mask(width, value));

    public ModelValue Binary(ModelOperation operation, ModelValue a, ModelValue b)
    {
        Require(a.Type.IsBits && a.Type == b.Type);
        return Make(operation, a.Type, 0, a, b);
    }

    /// <summary>A shift by a value of 32 bits. The caller has made sure that it is less than the number of bits.</summary>
    public ModelValue Shift(ModelOperation operation, ModelValue value, ModelValue by)
    {
        Require(value.Type.IsBits && by.Type == ModelType.Bits32);
        return Make(operation, value.Type, 0, value, by);
    }

    public ModelValue Unary(ModelOperation operation, ModelValue a)
    {
        Require(a.Type.IsBits);
        // A negative constant is written as a positive one and its negation only by a person.
        if (a.IsLiteral && operation == ModelOperation.Negate) return Literal(a.Type.Width, 0 - a.Literal);
        return Make(operation, a.Type, 0, a);
    }

    /// <summary>The same number of more or fewer bits.</summary>
    public ModelValue Resize(ModelValue a, int width, bool signed)
    {
        Require(a.Type.IsBits);
        int from = a.Type.Width;
        if (width == from) return a;
        if (width > from)
        {
            if (a.IsLiteral) return Literal(width, signed ? SignExtend(from, a.Literal) : a.Literal);
            return Make(signed ? ModelOperation.SignExtend : ModelOperation.ZeroExtend, ModelType.Bits(width), 0, a);
        }

        if (a.IsLiteral) return Literal(width, a.Literal);
        if (a.Operation is ModelOperation.SignExtend or ModelOperation.ZeroExtend)
        {
            ModelValue inner = a.Arguments[0];
            // The low bits of a longer number are those it was made from.
            if (inner.Type.Width == width) return inner;
            if (inner.Type.Width > width) return Resize(inner, width, signed: false);
        }
        if (a.Operation == ModelOperation.Truncate) return Resize(a.Arguments[0], width, signed: false);
        if (a.Operation == ModelOperation.Select)
            return Select(a.Arguments[0], Resize(a.Arguments[1], width, signed: false), Resize(a.Arguments[2], width, signed: false));
        return Make(ModelOperation.Truncate, ModelType.Bits(width), 0, a);
    }

    public ModelValue Equal(ModelValue a, ModelValue b)
    {
        Require(a.Type == b.Type && a.Type.Kind is ModelTypeKind.Bits or ModelTypeKind.Bool or ModelTypeKind.Characters or ModelTypeKind.Text);
        if (a == b) return True;
        if (a.IsLiteral && b.IsLiteral) return False;
        if (a.Type == ModelType.Text && a.Operation == ModelOperation.Text && b.Operation == ModelOperation.Text) return False;
        if (a.Type == ModelType.Characters) return EqualTexts(a, b);
        if (a == True || a == False) (a, b) = (b, a);
        if (b == True) return a;
        if (b == False) return Not(a);
        // A comparison with a constant has the constant last.
        return a.IsLiteral ? Make(ModelOperation.Equal, ModelType.Bool, 0, b, a) : Make(ModelOperation.Equal, ModelType.Bool, 0, a, b);
    }

    /// <summary>A question about two numbers: which is less, or whether an operation leaves the range.</summary>
    public ModelValue Compare(ModelOperation operation, ModelValue a, ModelValue b)
    {
        Require(a.Type.IsBits && a.Type == b.Type);
        ModelValue compared = Make(operation, ModelType.Bool, 0, a, b);
        return a.IsLiteral && b.IsLiteral ? StaticFields.Calculated(this, compared, [a, b]) ?? compared : compared;
    }

    public ModelValue Bool(bool value) => value ? True : False;

    public ModelValue Not(ModelValue a)
    {
        Require(a.Type == ModelType.Bool);
        if (a == True) return False;
        if (a == False) return True;
        return a.Operation == ModelOperation.BoolNot ? a.Arguments[0] : Make(ModelOperation.BoolNot, ModelType.Bool, 0, a);
    }

    public ModelValue And(ModelValue a, ModelValue b)
    {
        Require(a.Type == ModelType.Bool && b.Type == ModelType.Bool);
        if (a == False || b == False) return False;
        if (a == True) return b;
        if (b == True) return a;
        // One form for each condition, however its tests were written: nested to the right, and the first test never negated.
        if (a.Operation == ModelOperation.BoolAnd) return And(a.Arguments[0], And(a.Arguments[1], b));
        return a.Operation == ModelOperation.BoolNot ? Not(Or(a.Arguments[0], Not(b))) : Make(ModelOperation.BoolAnd, ModelType.Bool, 0, a, b);
    }

    public ModelValue Or(ModelValue a, ModelValue b)
    {
        Require(a.Type == ModelType.Bool && b.Type == ModelType.Bool);
        if (a == True || b == True) return True;
        if (a == False) return b;
        if (b == False) return a;
        if (a.Operation == ModelOperation.BoolOr) return Or(a.Arguments[0], Or(a.Arguments[1], b));
        return a.Operation == ModelOperation.BoolNot ? Not(And(a.Arguments[0], Not(b))) : Make(ModelOperation.BoolOr, ModelType.Bool, 0, a, b);
    }

    public ModelValue Select(ModelValue condition, ModelValue a, ModelValue b)
    {
        Require(condition.Type == ModelType.Bool && a.Type == b.Type);
        if (a == b || condition == True) return a;
        if (condition == False) return b;
        if (condition.Operation == ModelOperation.BoolNot) return Select(condition.Arguments[0], b, a);
        // The choice is made for each part. So a part that is the same on both sides has none.
        if (a.Type.HasParts) return Whole(a.Type, [.. a.Type.Parts.Select((_, i) => Select(condition, Part(a, i), Part(b, i)))]);
        if (a.Type == ModelType.Bool)
        {
            if (b == False) return And(condition, a);
            if (a == True) return Or(condition, b);
            if (a == False) return And(Not(condition), b);
            if (b == True) return Or(Not(condition), a);
        }
        // Null where it is null, and else what it has, is the value itself.
        if (condition.Operation == ModelOperation.IsNone && a.Operation == ModelOperation.None && b is { Operation: ModelOperation.Some, Arguments: [{ Operation: ModelOperation.Content } content] }
            && content.Arguments[0] == condition.Arguments[0]) return condition.Arguments[0];
        // Something in place of null, and else what it has, is always something.
        if (condition.Operation == ModelOperation.IsNone && a.Operation == ModelOperation.Some && b == condition.Arguments[0]) return Some(Select(condition, a.Arguments[0], Content(b)));
        return Make(ModelOperation.Select, a.Type, 0, condition, a, b);
    }

    /// <summary>A bool on the evaluation stack, where it is a number: 1 for true and 0 for false.</summary>
    public ModelValue FromBool(ModelValue a) => Select(a, Literal(32, 1), Literal(32, 0));

    /// <summary>
    /// The bool of which a number on the evaluation stack is the 1 or 0, or null when it is not seen to be made of one.
    /// </summary>
    public ModelValue? AsBool(ModelValue a)
    {
        if (a.Type == ModelType.Bool) return a;
        if (a.IsLiteral) return a.Literal == 0 ? False : a.Literal == 1 ? True : null;
        if (a.Operation != ModelOperation.Select) return null;
        return AsBool(a.Arguments[1]) is { } first && AsBool(a.Arguments[2]) is { } second ? Select(a.Arguments[0], first, second) : null;
    }

    // ---- parts ----------------------------------------------------------------------------

    public ModelValue Part(ModelValue whole, int number)
    {
        Require(number < whole.Type.Parts.Count);
        return whole.Operation == ModelOperation.Whole ? whole.Arguments[number]
            : Make(ModelOperation.Part, whole.Type.Parts[number].Type, (ulong)number, whole);
    }

    public ModelValue Whole(ModelType type, ModelValue[] parts)
    {
        Require(type.HasParts && parts.Select(static p => p.Type).SequenceEqual(type.Parts.Select(static p => p.Type)));
        // All parts of one value are this value.
        if (parts.Length > 0 && parts[0].Operation == ModelOperation.Part && parts[0].Arguments[0] is var from && from.Type == type
            && parts.Select((p, i) => p.Operation == ModelOperation.Part && p.Arguments[0] == from && p.Literal == (ulong)i).All(static same => same))
            return from;
        (ModelRecord, string) key = (type.Record!, string.Join(' ', parts.Select(static p => p.Id)));
        if (!_wholes.TryGetValue(key, out ModelValue? made)) _wholes.Add(key, made = new ModelValue(ModelOperation.Whole, type, [.. parts], 0, null, NextId));
        if (type.CanBeNull) (_explained ?? OfUnknownOrigin).Add(made);
        return made;
    }

    private HashSet<ModelValue>? _explained;

    /// <summary>
    /// Objects that were put together of their fields by code that did not say from what. The same fields can be those of an object that was made and of one that may be missing, so nobody knows whether
    /// one of these is there.
    /// </summary>
    public HashSet<ModelValue> OfUnknownOrigin { get; } = [];

    /// <summary>Makes values, and whoever calls this says for each object that was put together why it is there, or that nobody knows.</summary>
    /// <param name="make">Makes them.</param>
    /// <param name="objects">Gets the objects that were put together.</param>
    public T Explained<T>(Func<T> make, HashSet<ModelValue>? objects = null)
    {
        HashSet<ModelValue>? before = _explained;
        _explained = objects ?? [];
        try
        {
            return make();
        }
        finally
        {
            _explained = before;
        }
    }

    /// <summary>Several values as one. One value is itself.</summary>
    public ModelValue? Tuple(IReadOnlyList<ModelValue> parts)
        => parts.Count switch { 0 => null, 1 => parts[0], _ => Whole(ModelType.TupleOf([.. parts.Select(static p => p.Type)]), [.. parts]) };

    // ---- arrays ---------------------------------------------------------------------------

    public ModelValue Element(ModelValue array, ModelValue index)
    {
        Require(array.Type.Kind == ModelTypeKind.Array && index.Type == ModelType.Bits32);
        return Make(ModelOperation.Element, array.Type.Element!, 0, array, index, Unread(array.Type.Element!));
    }

    public ModelValue SetElement(ModelValue array, ModelValue index, ModelValue value)
    {
        Require(array.Type.Kind == ModelTypeKind.Array && index.Type == ModelType.Bits32 && value.Type == array.Type.Element);
        return Make(ModelOperation.SetElement, array.Type, 0, array, index, value);
    }

    public ModelValue Length(ModelValue array)
    {
        Require(array.Type.Kind == ModelTypeKind.Array);
        array = OfTheSameLength(array);
        return array.Operation switch
        {
            ModelOperation.EmptyArray => Literal(32, 0),
            ModelOperation.NewArray => array.Arguments[0],
            _ => Make(ModelOperation.Length, ModelType.Bits32, 0, array),
        };
    }

    public ModelValue InRange(ModelValue index, ModelValue array)
    {
        Require(array.Type.Kind == ModelTypeKind.Array && index.Type == ModelType.Bits32);
        array = OfTheSameLength(array);
        return array.Operation == ModelOperation.NewArray ? Compare(ModelOperation.UnsignedLess, index, array.Arguments[0]) : Make(ModelOperation.InRange, ModelType.Bool, 0, index, array);
    }

    /// <summary>An array keeps its length when something is written into it.</summary>
    private static ModelValue OfTheSameLength(ModelValue array)
    {
        while (true)
        {
            if (array.Operation is ModelOperation.SetElement) array = array.Arguments[0];
            else if (array.Operation is ModelOperation.Copy) array = array.Arguments[2];
            else return array;
        }
    }

    public ModelValue NewArray(ModelType element, ModelValue length)
    {
        Require(length.Type == ModelType.Bits32);
        return Make(ModelOperation.NewArray, ModelType.ArrayOf(element), 0, length, Zero(element));
    }

    /// <summary>The array with a value in every place.</summary>
    public ModelValue Fill(ModelValue array, ModelValue value)
    {
        Require(array.Type.Element == value.Type);
        // What was there before does not matter, only how long it is.
        return array.Operation is ModelOperation.NewArray ? Make(ModelOperation.NewArray, array.Type, 0, array.Arguments[0], value)
            : array.Operation is ModelOperation.Fill ? Fill(array.Arguments[0], value) : Make(ModelOperation.Fill, array.Type, 0, array, value);
    }

    public ModelValue Append(ModelValue array, ModelValue other)
    {
        Require(array.Type.Kind == ModelTypeKind.Array && array.Type == other.Type);
        return other.Operation == ModelOperation.EmptyArray ? array : array.Operation == ModelOperation.EmptyArray ? other : Make(ModelOperation.Append, array.Type, 0, array, other);
    }

    public ModelValue Reverse(ModelValue array)
    {
        Require(array.Type.Kind == ModelTypeKind.Array);
        return Make(ModelOperation.Reverse, array.Type, 0, array);
    }

    /// <summary>The elements of an array in the order of their keys. Those with equal keys stay as they stand.</summary>
    /// <param name="order">How two keys are compared.</param>
    /// <param name="isDown">Whether the largest one is the first.</param>
    /// <param name="keys">The key of each element. The caller has made sure that there are as many as elements.</param>
    /// <param name="array">The elements.</param>
    public ModelValue Sort(KeyOrder order, bool isDown, ModelValue keys, ModelValue array)
    {
        Require(array.Type.Kind == ModelTypeKind.Array && keys.Type.Kind == ModelTypeKind.Array && order switch
        {
            KeyOrder.Signed or KeyOrder.Unsigned => keys.Type.Element!.IsBits,
            KeyOrder.Bool => keys.Type.Element == ModelType.Bool,
            KeyOrder.Double => keys.Type.Element == ModelType.Double,
            KeyOrder.Single => keys.Type.Element == ModelType.Single,
            _ => keys.Type.Element == ModelType.Decimal,
        });
        return Make(ModelOperation.Sort, array.Type, ((uint)order << 1) + (isDown ? 1u : 0), keys, array);
    }

    /// <summary>An array after a part of another was copied into it. The caller has made sure that both have that many elements there.</summary>
    public ModelValue Copy(ModelValue source, ModelValue start, ModelValue into, ModelValue place, ModelValue count)
    {
        Require(source.Type.Kind == ModelTypeKind.Array && source.Type == into.Type && start.Type == ModelType.Bits32 && place.Type == ModelType.Bits32 && count.Type == ModelType.Bits32);
        return Make(ModelOperation.Copy, into.Type, 0, source, start, into, place, count);
    }

    /// <summary>A number by its bits. For a <c>double</c> or <c>float</c> that is no number there is one value, since no calculation tells one from another. Only <c>Math.Pow</c> does that with those that are called signalling, and no code has them as a constant.</summary>
    public ModelValue Real(ModelType type, UInt128 bits)
    {
        Require(type.Kind == ModelTypeKind.Real && type != ModelType.BigInteger);
        if (type == ModelType.Double && double.IsNaN(BitConverter.UInt64BitsToDouble((ulong)bits))) bits = BitConverter.DoubleToUInt64Bits(double.NaN);
        if (type == ModelType.Single && float.IsNaN(BitConverter.UInt32BitsToSingle((uint)bits))) bits = BitConverter.SingleToUInt32Bits(float.NaN);
        return Make(ModelOperation.Real, type, 0, Literal(64, bits), Literal(64, bits >> 64));
    }

    /// <summary>A <c>BigInteger</c>: whether it is below zero, then the lowest 64 bits of the number without its sign, and what is above them as another such value.</summary>
    public ModelValue Big(BigInteger number)
    {
        BigInteger size = BigInteger.Abs(number);
        ModelValue lowest = Literal(64, (ulong)(size & ulong.MaxValue));
        UInt128 sign = number.Sign < 0 ? 1U : 0U;
        return size >> 64 is { IsZero: false } rest ? Make(ModelOperation.Real, ModelType.BigInteger, sign, lowest, Big(rest)) : Make(ModelOperation.Real, ModelType.BigInteger, sign, lowest);
    }

    /// <summary>The number that <see cref="Big"/> has made a value of.</summary>
    public static BigInteger BigOf(ModelValue value)
    {
        BigInteger size = (ulong)value.Arguments[0].Literal;
        if (value.Arguments.Count > 1) size += BigOf(value.Arguments[1]) << 64;
        return value.Literal == 0 ? size : -size;
    }

    public ModelValue Calculate(RealFunction function, params ModelValue[] arguments)
    {
        Require(!function.CanFail && arguments.Select(static a => a.Type).SequenceEqual(function.Arguments));
        return Make(ModelOperation.Calculate, function.Result, (ulong)RealFunction.All.IndexOf(function), arguments);
    }

    public ModelValue EmptyArray(ModelType element) => Make(ModelOperation.EmptyArray, ModelType.ArrayOf(element));

    /// <summary>An array by its elements.</summary>
    public ModelValue Elements(ModelType element, ModelValue[] values)
    {
        Require(values.All(v => v.Type == element));
        if (values.Length == 0) return EmptyArray(element);
        (ModelType, string) key = (element, string.Join(' ', values.Select(static v => v.Id)));
        if (!_lists.TryGetValue(key, out ModelValue? known)) _lists.Add(key, known = new ModelValue(ModelOperation.Elements, ModelType.ArrayOf(element), [.. values], 0, null, NextId));
        return known;
    }

    /// <summary>The array of a static field.</summary>
    /// <param name="initializer">The part of the static constructor that makes it.</param>
    /// <param name="content">Its elements.</param>
    public ModelValue Constant(CilMethod initializer, ModelValue content)
    {
        if (!_constants.TryGetValue(initializer, out ModelValue? known))
            _constants.Add(initializer, known = new ModelValue(ModelOperation.Constant, content.Type, [], 0, null, NextId) { Function = initializer, Content = content });
        return known;
    }

    public ModelValue Push(ModelValue array, ModelValue value)
    {
        Require(array.Type.Kind == ModelTypeKind.Array && value.Type == array.Type.Element);
        return Make(ModelOperation.Push, array.Type, 0, array, value);
    }

    /// <summary>A text that stands in the code.</summary>
    /// <param name="type"><see cref="ModelType.Characters"/>, or <see cref="ModelType.Text"/> for a key.</param>
    /// <param name="text">Its letters, or null.</param>
    public ModelValue Text(ModelType type, string? text)
    {
        if (!_texts.TryGetValue((type, text), out ModelValue? known)) _texts.Add((type, text), known = new ModelValue(ModelOperation.Text, type, [], 0, text, NextId));
        return known;
    }

    /// <summary>Several texts one behind the other. Those that are known and stand beside each other are one text.</summary>
    public ModelValue Joined(params IEnumerable<ModelValue> parts)
    {
        ModelValue? made = null, last = null;
        foreach (ModelValue part in parts)
        {
            Require(part.Type == ModelType.Text);
            if (last is not { Operation: ModelOperation.Text } || part.Operation != ModelOperation.Text)
            {
                if (last is not null) made = Behind(made, last);
                last = part;
            }
            else last = Text(ModelType.Text, last.Name + part.Name);
        }
        return last is null ? Text(ModelType.Text, "") : Behind(made, last);

        ModelValue Behind(ModelValue? before, ModelValue part) => before is null ? part : Make(ModelOperation.JoinedText, ModelType.Text, 0, before, part);
    }

    /// <summary>A delegate for a method, or the address of the code that one is made of, which has the type <see cref="ModelType.Opaque"/>.</summary>
    /// <param name="type">Which of the two.</param>
    /// <param name="method">The method.</param>
    /// <param name="on">The object that it runs the method on, if any.</param>
    public ModelValue Function(ModelType type, CilMethod method, ModelValue? on)
    {
        if (!_functions.TryGetValue((type, method, on), out ModelValue? known))
            _functions.Add((type, method, on), known = new ModelValue(ModelOperation.Function, type, on is null ? [] : [on], 0, null, NextId) { Function = method });
        return known;
    }

    /// <summary>A value that others have made, made here, with other values in place of some.</summary>
    public ModelValue Copy(ModelValue value, Dictionary<ModelValue, ModelValue> known)
    {
        if (known.TryGetValue(value, out ModelValue? there)) return there;
        ModelValue made = value.Operation switch
        {
            ModelOperation.Variable => Variable(value.Type, value.Name),
            ModelOperation.Literal => Literal(value.Type.Width, value.Literal),
            ModelOperation.True or ModelOperation.False => Bool(value.Operation == ModelOperation.True),
            ModelOperation.Text => Text(value.Type, value.Name),
            ModelOperation.CellNumber => CellNumber((ulong)value.Literal, value.Name!),
            ModelOperation.Cells => Cells(value.Name!),
            ModelOperation.Names => Names(value.Name!.Split('\n', StringSplitOptions.RemoveEmptyEntries)),
            ModelOperation.Constant => Constant(value.Function!, Copy(value.Content!, known)),
            _ => Again(value, [.. value.Arguments.Select(a => Copy(a, known))]),
        };
        known.Add(value, made);
        return made;
    }

    /// <summary>What a value is with other arguments, simplified as if it had been made with them.</summary>
    public ModelValue Again(ModelValue value, ModelValue[] arguments)
        => value.Operation switch
        {
            ModelOperation.Variable or ModelOperation.Address or ModelOperation.Text or ModelOperation.Constant or ModelOperation.CellNumber or ModelOperation.Cells or ModelOperation.Names => value,
            ModelOperation.Function => Function(value.Type, value.Function!, arguments.Length == 0 ? null : arguments[0]),
            ModelOperation.Elements => Elements(value.Type.Element!, arguments),
            ModelOperation.Negate => Unary(value.Operation, arguments[0]),
            ModelOperation.SignExtend or ModelOperation.ZeroExtend or ModelOperation.Truncate => Resize(arguments[0], value.Type.Width, value.Operation == ModelOperation.SignExtend),
            ModelOperation.Equal => Equal(arguments[0], arguments[1]),
            ModelOperation.JoinedText => Joined(arguments),
            ModelOperation.BoolNot => Not(arguments[0]),
            ModelOperation.BoolAnd => And(arguments[0], arguments[1]),
            ModelOperation.BoolOr => Or(arguments[0], arguments[1]),
            ModelOperation.Select => Select(arguments[0], arguments[1], arguments[2]),
            ModelOperation.Part => Part(arguments[0], (int)value.Literal),
            ModelOperation.Whole => Whole(value.Type, arguments),
            ModelOperation.Length => Length(arguments[0]),
            ModelOperation.InRange => InRange(arguments[0], arguments[1]),
            ModelOperation.IsNull => IsNull(arguments[0]),
            ModelOperation.Units => Units(arguments[0]),
            ModelOperation.TextOf => TextOf(arguments[0]),
            ModelOperation.Some => Some(arguments[0]),
            ModelOperation.IsNone => IsNone(arguments[0]),
            ModelOperation.Content => Content(arguments[0]),
            ModelOperation.Lookup => Lookup(arguments[0], arguments[1]),
            _ => Make(value.Operation, value.Type, value.Literal, arguments),
        };

    // ---- one memory -----------------------------------------------------------------------

    /// <summary>The number of a cell.</summary>
    /// <param name="number">Which one it is in its object.</param>
    /// <param name="field">The name of the field.</param>
    public ModelValue CellNumber(ulong number, string field) => Named(ModelOperation.CellNumber, ModelType.Bits64, number, field);

    /// <summary>The cells of a new object, one after the other: how many bytes, <c>o</c> for an object and <c>p</c> for a reference to a place. Behind <c>=</c> stands what the bytes are as one number.</summary>
    public ModelValue Cells(string cells) => Named(ModelOperation.Cells, ModelType.Cells, 0, cells);

    /// <summary>The names of some types.</summary>
    public ModelValue Names(IEnumerable<string> names) => Named(ModelOperation.Names, ModelType.Names, 0, string.Join('\n', names));

    private ModelValue Named(ModelOperation operation, ModelType type, UInt128 number, string text)
    {
        if (!_named.TryGetValue((operation, number, text), out ModelValue? known)) _named.Add((operation, number, text), known = new ModelValue(operation, type, [], number, text, NextId));
        return known;
    }

    /// <summary>A call ends with a value, or with nothing but the memory.</summary>
    public ModelValue EndValue(ModelType result, ModelValue? value, ModelValue memory)
    {
        Require(memory.Type == ModelType.Memory && (value?.Type ?? ModelType.Unit) == result);
        return value is null ? Make(ModelOperation.EndValue, ModelType.EndOf(result), 0, memory) : Make(ModelOperation.EndValue, ModelType.EndOf(result), 0, value, memory);
    }

    public ModelValue EndThrows(ModelType result, ModelValue exception, ModelValue memory)
    {
        Require(memory.Type == ModelType.Memory && exception.Type == ModelType.Bits64);
        return Make(ModelOperation.EndThrows, ModelType.EndOf(result), 0, exception, memory);
    }

    public ModelValue EndLost(ModelType result) => Make(ModelOperation.EndLost, ModelType.EndOf(result));

    // ---- places ---------------------------------------------------------------------------

    /// <summary>The part at the end of a path.</summary>
    public ModelValue At(ModelValue whole, ReadOnlySpan<int> path)
    {
        foreach (int number in path) whole = Below(whole, number);
        return whole;
    }

    /// <summary>What is in a place, seen from the value of its variable.</summary>
    public ModelValue At(ModelValue whole, ReadOnlySpan<PlaceStep> path)
    {
        foreach (PlaceStep step in path) whole = step.Index is not { } index ? Below(whole, step.Field) : step.Count is { } count ? PartOf(whole, index, count) : Element(whole, index);
        return whole;
    }

    /// <summary>A field of a value. The only step into one that may be null leads to the array or object itself.</summary>
    private ModelValue Below(ModelValue whole, int number) => whole.Type.IsOptional ? Content(whole) : Part(whole, number);

    /// <summary>The same value with another one at the end of a path.</summary>
    public ModelValue With(ModelValue whole, ReadOnlySpan<PlaceStep> path, ModelValue value)
    {
        if (path.Length == 0) return value;
        if (path[0] is { Index: { } start, Count: { } count }) return WithPart(whole, start, count, value);
        if (path[0].Index is { } index) return SetElement(whole, index, With(Element(whole, index), path[1..], value));
        if (whole.Type.IsOptional) return Some(With(Content(whole), path[1..], value));
        var parts = new ModelValue[whole.Type.Parts.Count];
        for (int i = 0; i < parts.Length; i++) parts[i] = Part(whole, i);
        int field = path[0].Field;
        parts[field] = With(parts[field], path[1..], value);
        return Whole(whole.Type, parts);
    }

    /// <summary>
    /// Some value of a type: zeros, and arrays without elements. For a number or a struct of numbers it is what a variable holds before it is written. An object never begins like this:
    /// for one it only stands where a model needs a value that nobody reads.
    /// </summary>
    public ModelValue Zero(ModelType type)
        => type.Kind == ModelTypeKind.Array ? EmptyArray(type.Element!) : type.IsOptional ? None(type)
            : type.HasParts ? Whole(type, [.. type.Parts.Select(p => Zero(p.Type))]) : type == ModelType.Bool ? False : type == ModelType.Text ? Text(type, "") : type == ModelType.Characters ? Text(type, null) : type == ModelType.BigInteger ? Big(0) : type.Kind == ModelTypeKind.Real ? Real(type, 0) : Literal(type.Width, 0);

    /// <summary>The same where a model needs a value that nobody reads.</summary>
    private ModelValue Unread(ModelType type) => Explained(() => Zero(type));

    /// <summary>A part of an array as an array of its own. The caller has made sure that it is one.</summary>
    public ModelValue PartOf(ModelValue array, ModelValue start, ModelValue count) => Copy(array, start, NewArray(array.Type.Element!, count), Literal(32, 0), count);

    /// <summary>
    /// The array with something else in a part of it. What is known of the part only as elements that were written, or as something that was copied into it, is written into the array itself: the code has made sure
    /// that both are inside of the part.
    /// </summary>
    public ModelValue WithPart(ModelValue array, ModelValue start, ModelValue count, ModelValue value)
    {
        ModelValue before = PartOf(array, start, count);
        return Into(value) ?? Copy(value, Literal(32, 0), array, start, count);

        ModelValue? Into(ModelValue part)
            => part == before ? array
                : part.Operation == ModelOperation.SetElement && Into(part.Arguments[0]) is { } around ? SetElement(around, Sum(start, part.Arguments[1]), part.Arguments[2])
                : part.Operation == ModelOperation.Copy && Into(part.Arguments[2]) is { } into ? Copy(part.Arguments[0], part.Arguments[1], into, Sum(start, part.Arguments[3]), part.Arguments[4])
                : part.Operation == ModelOperation.Select && Into(part.Arguments[1]) is { } one && Into(part.Arguments[2]) is { } other ? Select(part.Arguments[0], one, other)
                : null;
    }

    /// <summary>The place of an element. One of a part is an element of the array.</summary>
    public ModelPlace ElementOf(ModelPlace array, ModelValue index)
        => array.Shown.Below(new PlaceStep(0, array.Path is [.., { IsPart: true, Index: { } start }] ? Sum(start, index) : index));

    /// <summary>The place of a part of an array. A part of a part is a part of the array.</summary>
    public ModelPlace PartOf(ModelPlace array, ModelValue start, ModelValue count)
        => array.Shown.Below(new PlaceStep(0, array.Path is [.., { IsPart: true, Index: { } before }] ? Sum(before, start) : start, count));

    /// <summary>Where something is in an array that is in a part of it. The caller has made sure that it is in the array, so there is no sum that is too large.</summary>
    public ModelValue Sum(ModelValue start, ModelValue index)
        => start.IsLiteral && start.Literal == 0 ? index : index.IsLiteral && index.Literal == 0 ? start : start.IsLiteral && index.IsLiteral ? Literal(32, start.Literal + index.Literal) : Binary(ModelOperation.Add, start, index);

    public ModelValue Address(ModelPlace place)
    {
        string key = $"{place.Variable}{(place.IsReadOnly ? " read" : "")}: {string.Join(' ', place.Path.Select(static s => s.Index is { } i ? $"[{i.Id}{(s.Count is { } count ? $"+{count.Id}" : "")}]" : s.Field.ToString(CultureInfo.InvariantCulture)))}";
        if (!_addresses.TryGetValue(key, out ModelValue? address))
            _addresses.Add(key, address = new ModelValue(ModelOperation.Address, ModelType.Address, [], 0, null, NextId) { Place = place });
        return address;
    }

    /// <summary>A LINQ pipeline. As an address it is no value that a model could speak of.</summary>
    public ModelValue Pipeline(LinqPipeline pipeline)
    {
        string key = string.Join(' ', pipeline.Steps.Select(static s => $"{s.Kind}{s.Argument?.Id}").Prepend(pipeline.Source.Id.ToString(CultureInfo.InvariantCulture)).Concat(pipeline.Types.Concat(pipeline.Keys).Select(static t => t.Key)));
        if (!_pipelines.TryGetValue(key, out ModelValue? known))
            _pipelines.Add(key, known = new ModelValue(ModelOperation.Address, ModelType.Opaque, [], 0, null, NextId) { Pipeline = pipeline });
        return known;
    }

    private int NextId => _pipelines.Count + _known.Count + _variables.Count + _wholes.Count + _addresses.Count + _texts.Count + _functions.Count + _lists.Count + _constants.Count + _named.Count + _long.Count;

    private ModelValue Make(ModelOperation operation, ModelType type, UInt128 literal = default, params ModelValue[] arguments)
    {
        // The key has room for five.
        if (arguments.Length > 5)
        {
            var many = (operation, type, $"{literal}: {string.Join(' ', arguments.Select(static a => a.Id))}");
            if (!_long.TryGetValue(many, out ModelValue? there)) _long.Add(many, there = new ModelValue(operation, type, [.. arguments], literal, null, NextId));
            return there;
        }
        var key = new Key(operation, type, literal, IdAt(arguments, 0), IdAt(arguments, 1), IdAt(arguments, 2), IdAt(arguments, 3), IdAt(arguments, 4));
        if (_known.TryGetValue(key, out ModelValue? known)) return known;
        var made = new ModelValue(operation, type, [.. arguments], literal, null, NextId);
        _known.Add(key, made);
        return made;
    }

    private static int IdAt(ModelValue[] arguments, int place) => place < arguments.Length ? arguments[place].Id : -1;

    private static UInt128 Mask(int width, UInt128 value) => width == 128 ? value : value & ((UInt128.One << width) - 1);

    private static UInt128 SignExtend(int width, UInt128 value) => (UInt128)((Int128)(value << (128 - width)) >> (128 - width));

    private static void Require(bool holds)
    {
        if (!holds) throw new InvalidOperationException("The translator combined values of types that do not fit.");
    }
}
