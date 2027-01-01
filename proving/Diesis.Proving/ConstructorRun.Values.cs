// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Collections.Immutable;
using System.Linq;
using System.Numerics;
using System.Reflection;
using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <remarks>
/// What a run knows about a value. An <c>int</c>, <c>long</c>, <c>float</c>, <c>double</c>, text and null stand for themselves, and the smaller numbers are an <c>int</c>, as on the stack of .NET.
/// </remarks>
internal sealed partial class ConstructorRun
{
    /// <summary>A number of the size of an address: the length of an array.</summary>
    private readonly record struct Size(long Value);

    private enum NumberKind
    {
        Int,
        Long,
        Float,
        Double,
    }

    /// <summary>A number of which only the type is known. What is calculated with it cannot fail, and nothing may be decided by it.</summary>
    private sealed record SomeNumber(NumberKind Kind);

    /// <summary>A <c>decimal</c> or <c>BigInteger</c> that is known.</summary>
    private sealed record Exactly(ModelValue Value);

    /// <summary>An object of .NET of which only the type is known, if that.</summary>
    private sealed class Other(KnownType? type)
    {
        public KnownType? Type { get; } = type;

        /// <summary>For a comparer, and for a collection that has one, whose code it is.</summary>
        public StaticFields.Comparing? Comparing { get; init; }
    }

    /// <summary>A dictionary, of which only the keys are known. Without a comparer they are compared as .NET compares numbers and texts.</summary>
    private sealed class Keys(KnownType type, CilType ofKeys, bool ignoresCase)
    {
        private readonly HashSet<string> _texts = new(ignoresCase ? StringComparer.OrdinalIgnoreCase : StringComparer.Ordinal);
        private readonly HashSet<object> _numbers = [];

        public KnownType Type { get; } = type;

        /// <summary>Adds a key.</summary>
        /// <returns>Whether it is a new one. Null when that is not known.</returns>
        public bool? Add(object? key) => key switch
        {
            // Which letters differ only by their case may change with .NET.
            string text when !ignoresCase || text.All(char.IsAscii) => _texts.Add(text),
            int or long when !ofKeys.Is(PrimitiveTypeCode.String) => _numbers.Add(Fitted(key, ofKeys)!),
            _ => null,
        };
    }

    /// <summary>One of the two comparers for texts that know no language.</summary>
    private sealed record OfTexts(bool IgnoresCase);

    /// <summary><c>typeof</c> of a type that is known, and what <c>ldtoken</c> gives for it.</summary>
    private sealed record OfType(KnownType Type);

    /// <summary>A number or struct in an object of its own.</summary>
    private sealed record Boxed(object? Value, KnownType Type);

    /// <summary>A method for a delegate.</summary>
    private sealed record Code(CilMethod Method);

    /// <summary>What is in a variable that nobody has written, or whose type a run does not know.</summary>
    private sealed class Unset
    {
        public static readonly Unset Value = new();
    }

    /// <summary>A field of an object or struct.</summary>
    private sealed class Slot(CilType type, bool isFixed)
    {
        public CilType Type { get; } = type;

        /// <summary>Whether it is <c>readonly</c>, so that nobody changes it when the constructor of the object has ended.</summary>
        public bool IsFixed { get; } = isFixed;

        public object? Value { get; set; }
    }

    /// <summary>An object of a class of which every field is known, or a struct.</summary>
    private sealed class Thing(KnownType type, bool isObject)
    {
        public KnownType Type { get; } = type;

        public bool IsObject { get; } = isObject;

        public Dictionary<(CodeAssembly Assembly, FieldDefinitionHandle Field), Slot> Fields { get; } = [];
    }

    private sealed class Items(CilType element, object?[] all)
    {
        public CilType Element { get; } = element;

        public object?[] All { get; } = all;

        /// <summary>How often it was put into a field or element. It never becomes less, so that one means one.</summary>
        public int Holders { get; set; }

        /// <summary>Whether something else has it, of which nobody knows what it does with it.</summary>
        public bool IsGivenAway { get; set; }

        /// <summary>Whether it is in one field or element only, and so are the arrays in it.</summary>
        public bool HasOneHolder => !IsGivenAway && Holders == 1 && All.All(static i => i is not Items below || below.HasOneHolder);
    }

    /// <summary>A reference to a variable, field or element.</summary>
    /// <param name="Type">What is there.</param>
    /// <param name="Read">Gives it, and not a copy of it.</param>
    /// <param name="Write">Puts something there.</param>
    /// <param name="Owner">The object or array it is in, or null for a variable.</param>
    /// <param name="Within">What changes with it: the static field, object or array it is in, or null for a variable.</param>
    private sealed record Place(CilType Type, Func<object?> Read, Action<object?> Write, object? Owner, object? Within = null);

    // ---- what a variable has --------------------------------------------------------------

    /// <summary>The type as a signature has it, and the number type for an enum.</summary>
    private static CilType Plain(CilType type) => CodeTypes.Underlying(CodeTypes.AsInSignature(type));

    private static bool IsForObjects(CilType type) => Plain(type) switch
    {
        { Kind: CilTypeKind.Array } => true,
        { Kind: CilTypeKind.Primitive } one => one.Primitive is PrimitiveTypeCode.String or PrimitiveTypeCode.Object,
        { Kind: CilTypeKind.Named } one => !one.IsValueType,
        { Kind: CilTypeKind.Generic } one => !CodeTypes.AsInSignature(one.Element!).IsValueType,
        // An array with several dimensions. The others are pointers, references and type parameters.
        { Element: { } element, IsPlace: false } one when one.Text.StartsWith($"{element.Text}[", StringComparison.Ordinal) => true,
        _ => throw Refuse($"the type {type.Text}"),
    };

    /// <summary>The zeros or the null with which every field and element begins.</summary>
    private object? ZeroOf(CilType declared)
    {
        CilType type = Plain(declared);
        if (IsForObjects(type)) return null;
        if (type.Kind == CilTypeKind.Primitive)
            return type.Primitive switch
            {
                // Without the first `object`, C# makes one type of all of them.
                >= PrimitiveTypeCode.Boolean and <= PrimitiveTypeCode.UInt32 => (object)0,
                PrimitiveTypeCode.Int64 or PrimitiveTypeCode.UInt64 => 0L,
                PrimitiveTypeCode.Single => 0f,
                PrimitiveTypeCode.Double => 0d,
                _ => throw Refuse($"the type {type.Text}"),
            };
        KnownType known = KnownType.TryFrom(home, type) ?? throw Refuse($"the type {type.Text}");
        if (known.IsByRefLike) throw Refuse("a span");
        if (known.IsCore("System.Decimal")) return new Exactly(fields.ConstantOf(ModelType.Decimal, 0m));
        if (known.Assembly!.Name == "System.Runtime.Numerics" && known.Display == "System.Numerics.BigInteger") return new Exactly(fields.ConstantOf(ModelType.BigInteger, BigInteger.Zero));
        return NewThing(known, isObject: false);
    }

    private Thing NewThing(KnownType type, bool isObject)
    {
        var made = new Thing(type, isObject);
        if (isObject) _made.Add(made);
        // The runtime would call it later, at a time of its own.
        if (isObject && type.Assembly!.HasFinalizer(type.Handle)) throw Refuse("an object with a finalizer");
        for (KnownType? level = type; level is not null; level = isObject ? BaseOf(level) : null)
        {
            CodeAssembly assembly = level.Assembly!;
            // Two fields could share their bytes, also in a class.
            if (((level.Definition.Attributes & TypeAttributes.LayoutMask) == TypeAttributes.ExplicitLayout || assembly.HasAttributeOfDotnet(level.Definition.GetCustomAttributes(), "System.Runtime.CompilerServices.InlineArrayAttribute")))
                throw Refuse("a type with a layout of its own");
            var context = new CilContext([.. level.Arguments.Select(static a => a.ToCilType())], []);
            foreach (FieldDefinitionHandle field in level.Definition.GetFields())
            {
                FieldDefinition one = assembly.Metadata.GetFieldDefinition(field);
                if ((one.Attributes & FieldAttributes.Static) != 0) continue;
                CilType declared = one.DecodeSignature(assembly.Types, context);
                made.Fields.Add((assembly, field), new Slot(declared, (one.Attributes & FieldAttributes.InitOnly) != 0 && !assembly.Library.StaticFields.MayBeWritten(assembly, field)) { Value = ZeroOf(declared) });
            }
        }
        return made;
    }

    private KnownType? BaseOf(KnownType type) => type.TryGetBaseType(home, out KnownType? below) ? below : throw Refuse("a class with a base class that is not there");

    /// <summary>What a variable has after a value is written there: a small number loses the bits for which it has no place.</summary>
    private static object? Fitted(object? value, CilType declared)
    {
        if (value is Thing { IsObject: false } or Exactly or Unset) return value;
        CilType type = Plain(declared);
        if (type.Kind != CilTypeKind.Primitive) return IsNumber(value) ? throw Refuse($"a number for {type.Text}") : value;
        return (type.Primitive, value) switch
        {
            // In CIL a bool can have another number than 0 and 1, and .NET keeps it.
            (PrimitiveTypeCode.Boolean, int n) when (byte)n > 1 => throw Refuse("a number that is used as a bool"),
            (PrimitiveTypeCode.Boolean or PrimitiveTypeCode.Byte, int n) => (int)(byte)n,
            (PrimitiveTypeCode.SByte, int n) => (int)(sbyte)n,
            (PrimitiveTypeCode.Int16, int n) => (int)(short)n,
            (PrimitiveTypeCode.UInt16 or PrimitiveTypeCode.Char, int n) => (int)(ushort)n,
            (PrimitiveTypeCode.Int32 or PrimitiveTypeCode.UInt32, int) => value,
            (PrimitiveTypeCode.Int64 or PrimitiveTypeCode.UInt64, long) => value,
            (PrimitiveTypeCode.Single, float) => value,
            (PrimitiveTypeCode.Double, double) => value,
            (PrimitiveTypeCode.Double, float n) => (double)n,
            (PrimitiveTypeCode.Single, double n) => (float)n,
            (>= PrimitiveTypeCode.Boolean and <= PrimitiveTypeCode.UInt32, SomeNumber { Kind: NumberKind.Int }) => value,
            (PrimitiveTypeCode.Int64 or PrimitiveTypeCode.UInt64, SomeNumber { Kind: NumberKind.Long }) => value,
            (PrimitiveTypeCode.Single, SomeNumber { Kind: NumberKind.Float or NumberKind.Double }) => new SomeNumber(NumberKind.Float),
            (PrimitiveTypeCode.Double, SomeNumber { Kind: NumberKind.Float or NumberKind.Double }) => new SomeNumber(NumberKind.Double),
            (PrimitiveTypeCode.String or PrimitiveTypeCode.Object, _) when !IsNumber(value) => value,
            _ => throw Refuse($"another value for the type {type.Text}"),
        };
    }

    private static bool IsNumber(object? value) => value is int or long or float or double or Size or SomeNumber;

    /// <summary>A value on its way: a struct is copied. An array in it has one more holder then.</summary>
    private static object? Copied(object? value)
    {
        if (value is not Thing { IsObject: false } from) return value;
        var copy = new Thing(from.Type, false);
        foreach (((CodeAssembly, FieldDefinitionHandle) field, Slot slot) in from.Fields)
        {
            Count(slot.Value);
            copy.Fields.Add(field, new Slot(slot.Type, slot.IsFixed) { Value = Copied(slot.Value) });
        }
        return copy;
    }

    private static void Count(object? value)
    {
        if (value is Items items) items.Holders++;
    }

    /// <summary>What a variable has when a value is written there. A struct is written into the place of the old one, which others may refer to.</summary>
    private static object? Written(object? old, object? value)
    {
        if (old is not Thing { IsObject: false } into || value is not Thing { IsObject: false } from) return value;
        if (!into.Type.Equals(from.Type)) throw Refuse("a struct for another one");
        foreach (((CodeAssembly, FieldDefinitionHandle) field, Slot slot) in from.Fields) into.Fields[field].Value = Written(into.Fields[field].Value, Copied(slot.Value));
        return into;
    }

    private static object? Known(object? value) => value is Unset ? throw Refuse("a value that is not known") : value;

    /// <summary>Whether a branch takes a value for true.</summary>
    private static bool IsTrue(object? value) => value switch
    {
        null => false,
        int number => number != 0,
        long number => number != 0,
        Size size => size.Value != 0,
        string or Items or Thing { IsObject: true } or Other or Keys or OfTexts or OfType or Boxed => true,
        _ => throw Refuse("a question about a value that is not known"),
    };

    // ---- a value for a model ---------------------------------------------------------------

    /// <summary>What a static field of the type has when the constructor has ended. Null when a model cannot say it, or when something else could have changed it since then.</summary>
    /// <exception cref="NotModeledException">
    /// The field has a type without a model. Or a method has read it while the constructor was running, and found something else there: then what a model says of this method is not so for that call.
    /// </exception>
    public ModelValue? ModelOf(FieldDefinitionHandle field)
    {
        Slot slot = StaticOf(home, field, arguments);
        _lastChange = _changed.GetValueOrDefault(slot);
        ModelValue? value = ModelOf(slot.Value, slot.Type);
        return _readEarly.TryGetValue(slot, out int read) && _lastChange > read ? throw Refuse(ReadEarly) : value;
    }

    /// <summary>Whether the comparer that a static field of the type has when the constructor has ended is <c>StringComparer.OrdinalIgnoreCase</c> and not <c>StringComparer.Ordinal</c>. Null when it has neither.</summary>
    /// <exception cref="NotModeledException">A method has read it before it had its value.</exception>
    public bool? IgnoresCase(FieldDefinitionHandle field)
    {
        Slot slot = StaticOf(home, field, arguments);
        if (slot.Value is not OfTexts comparer) return null;
        return _readEarly.TryGetValue(slot, out int read) && _changed.GetValueOrDefault(slot) > read ? throw Refuse(ReadEarly) : comparer.IgnoresCase;
    }

    /// <summary>Why a field has no value when a method finds something else in it while the static constructor runs.</summary>
    public const string ReadEarly = "a static field that a method reads before it has its value";

    /// <summary>When something was changed last of what <see cref="ModelOf(object?, CilType)"/> has looked at.</summary>
    private int _lastChange;

    private ModelValue? ModelOf(object? value, CilType declared)
    {
        ModelType type = CodeTypes.Of(declared);
        ModelValues values = fields.Values;
        if (value is Items or Thing) _lastChange = Math.Max(_lastChange, _changed.GetValueOrDefault(value));
        switch (value)
        {
            case int number when type == ModelType.Bool: return values.Bool(number != 0);
            case int number when type.IsBits && type.Width <= 32: return values.Literal(type.Width, (uint)number & (uint.MaxValue >> (32 - type.Width)));
            case long number when type == ModelType.Bits64: return values.Literal(64, (ulong)number);
            case double number when type == ModelType.Double: return values.Real(type, BitConverter.DoubleToUInt64Bits(number));
            case float number when type == ModelType.Single: return values.Real(type, BitConverter.SingleToUInt32Bits(number));
            case string text when type == ModelType.Characters: return values.Characters(text);
            case Exactly known when known.Value.Type == type: return known.Value;
            // Nobody else has it. That nobody writes to it is asked by whoever reads the field.
            case Items items when type.Kind == ModelTypeKind.Array && items.HasOneHolder && _made.Contains(items) && items.All.Length <= StaticFields.MostElements && !type.Element!.HoldsReference && !type.Element.BeginsWithNull:
            {
                ModelValue?[] all = [.. items.All.Select(i => ModelOf(i, items.Element))];
                return all.Contains(null) || all.Any(v => v!.Type != type.Element) ? null : values.Elements(type.Element, all!);
            }
            // A struct, or an object that never changes.
            case Thing thing when type.Record is { LeftOut.Count: 0 } record && (record.IsFixed || !record.IsObject) && !type.HasReferences && record.Definition == (thing.Type.Assembly, thing.Type.Handle)
                && CilContext.AreSame(record.Arguments, [.. thing.Type.Arguments.Select(static a => a.ToCilType())]):
            {
                var parts = new List<ModelValue>();
                foreach (ModelField part in record.Fields)
                {
                    if (!thing.Fields.TryGetValue((part.Home!, part.Handle), out Slot? slot) || ModelOf(slot.Value, slot.Type) is not { } known || known.Type != part.Type) return null;
                    parts.Add(known);
                }
                return values.Whole(type, [.. parts]);
            }
            default: return null;
        }
    }

    // ---- numbers --------------------------------------------------------------------------

    /// <summary>The comparisons in the order in which the branches with them are numbered.</summary>
    private enum Comparison
    {
        Equal,
        GreaterOrEqual,
        Greater,
        LessOrEqual,
        Less,
        NotEqual,
        GreaterOrEqualUnsigned,
        GreaterUnsigned,
        LessOrEqualUnsigned,
        LessUnsigned,
    }

    private static bool Compare(Comparison question, object? left, object? right)
    {
        switch (left, right)
        {
            case (int a, int b): return Ordered(a, b, (uint)a, (uint)b);
            case (long a, long b): return Ordered(a, b, (ulong)a, (ulong)b);
            case (Size a, Size b): return Ordered(a.Value, b.Value, (ulong)a.Value, (ulong)b.Value);
            case (float or double, float or double):
            {
                double a = RealOf(left), b = RealOf(right);
                return question switch
                {
                    Comparison.Equal => a == b,
                    Comparison.GreaterOrEqual => a >= b,
                    Comparison.Greater => a > b,
                    Comparison.LessOrEqual => a <= b,
                    Comparison.Less => a < b,
                    // For these the answer is yes, too, when one of them is no number.
                    Comparison.NotEqual => !(a == b),
                    Comparison.GreaterOrEqualUnsigned => !(a < b),
                    Comparison.GreaterUnsigned => !(a <= b),
                    Comparison.LessOrEqualUnsigned => !(a > b),
                    _ => !(a >= b),
                };
            }
        }
        if (left is null || right is null)
        {
            // `x != null` can be the question whether x is greater than null.
            if (question is not (Comparison.Equal or Comparison.NotEqual or Comparison.GreaterUnsigned) || IsNumber(left) || IsNumber(right)) throw Refuse("a comparison with null");
            bool isLeftThere = IsTrue(left), isRightThere = IsTrue(right);
            return question switch { Comparison.Equal => isLeftThere == isRightThere, Comparison.NotEqual => isLeftThere != isRightThere, _ => isLeftThere && !isRightThere };
        }
        if (left is Thing { IsObject: true } or Items && right is Thing { IsObject: true } or Items && question is Comparison.Equal or Comparison.NotEqual) return ReferenceEquals(left, right) == (question == Comparison.Equal);
        throw Refuse("a comparison of values that are not known");

        bool Ordered<TSigned, TUnsigned>(TSigned a, TSigned b, TUnsigned ua, TUnsigned ub) where TSigned : INumber<TSigned> where TUnsigned : INumber<TUnsigned> => question switch
        {
            Comparison.Equal => a == b,
            Comparison.GreaterOrEqual => a >= b,
            Comparison.Greater => a > b,
            Comparison.LessOrEqual => a <= b,
            Comparison.Less => a < b,
            Comparison.NotEqual => a != b,
            Comparison.GreaterOrEqualUnsigned => ua >= ub,
            Comparison.GreaterUnsigned => ua > ub,
            Comparison.LessOrEqualUnsigned => ua <= ub,
            _ => ua < ub,
        };
    }

    private static double RealOf(object? value) => value is float single ? single : (double)value!;

    private static object Calculated(ILOpCode operation, object? left, object? right)
    {
        if (operation is ILOpCode.Shl or ILOpCode.Shr or ILOpCode.Shr_un)
            return (left, right) switch
            {
                (int n, int by and >= 0 and < 32) => (object)(operation == ILOpCode.Shl ? n << by : operation == ILOpCode.Shr ? n >> by : (int)((uint)n >> by)),
                (long n, int by and >= 0 and < 64) => operation == ILOpCode.Shl ? n << by : operation == ILOpCode.Shr ? n >> by : (long)((ulong)n >> by),
                _ => throw Refuse("a shift by more bits than there are"),
            };
        switch (left, right)
        {
            case (int a, int b): return (int)OfWhole(a, b, (uint)a, (uint)b, int.MinValue, int.MaxValue);
            case (long a, long b): return (long)OfWhole(a, b, (ulong)a, (ulong)b, long.MinValue, long.MaxValue);
            case (float a, float b) when IsOfReals(operation): return OrSome(operation switch { ILOpCode.Add => a + b, ILOpCode.Sub => a - b, ILOpCode.Mul => a * b, _ => a / b });
            case (float or double, float or double) when IsOfReals(operation):
            {
                double a = RealOf(left), b = RealOf(right);
                return OrSome(operation switch { ILOpCode.Add => a + b, ILOpCode.Sub => a - b, ILOpCode.Mul => a * b, _ => a / b });
            }
        }
        // None of these can fail, whatever the numbers are. A division of integers can.
        return (KindOf(left), KindOf(right)) switch
        {
            (NumberKind.Int, NumberKind.Int) when IsOfBits(operation) => new SomeNumber(NumberKind.Int),
            (NumberKind.Long, NumberKind.Long) when IsOfBits(operation) => new SomeNumber(NumberKind.Long),
            (NumberKind.Float, NumberKind.Float) when IsOfReals(operation) || operation == ILOpCode.Rem => new SomeNumber(NumberKind.Float),
            (NumberKind.Float or NumberKind.Double, NumberKind.Float or NumberKind.Double) when IsOfReals(operation) || operation == ILOpCode.Rem => new SomeNumber(NumberKind.Double),
            _ => throw Refuse("a calculation with values that are not known"),
        };

        Int128 OfWhole(Int128 a, Int128 b, UInt128 ua, UInt128 ub, Int128 least, Int128 most)
        {
            if (b == 0 && operation is ILOpCode.Div or ILOpCode.Div_un or ILOpCode.Rem or ILOpCode.Rem_un) throw Refuse("a division by zero");
            // Not every processor ends the remainder of these two with an exception.
            if (a == least && b == -1 && operation is ILOpCode.Div or ILOpCode.Rem) throw Refuse("a division that overflows");
            Int128 result = operation switch
            {
                ILOpCode.Add or ILOpCode.Add_ovf => a + b,
                ILOpCode.Sub or ILOpCode.Sub_ovf => a - b,
                ILOpCode.Mul or ILOpCode.Mul_ovf => a * b,
                ILOpCode.Div => a / b,
                ILOpCode.Rem => a % b,
                ILOpCode.Div_un => (Int128)(ua / ub),
                ILOpCode.Rem_un => (Int128)(ua % ub),
                ILOpCode.And => a & b,
                ILOpCode.Or => a | b,
                ILOpCode.Xor => a ^ b,
                _ => throw Refuse($"the instruction {CilInstruction.NameOf(operation)}"),
            };
            if (operation is ILOpCode.Add_ovf or ILOpCode.Sub_ovf or ILOpCode.Mul_ovf && (result < least || result > most)) throw Refuse("a calculation that overflows");
            // Back into the bits that there are.
            Int128 size = most - least + 1;
            result &= size - 1;
            return result > most ? result - size : result;
        }
    }

    private static bool IsOfReals(ILOpCode operation) => operation is ILOpCode.Add or ILOpCode.Sub or ILOpCode.Mul or ILOpCode.Div;

    private static bool IsOfBits(ILOpCode operation) => operation is ILOpCode.Add or ILOpCode.Sub or ILOpCode.Mul or ILOpCode.And or ILOpCode.Or or ILOpCode.Xor;

    private static NumberKind? KindOf(object? value) => value switch
    {
        int => NumberKind.Int,
        long => NumberKind.Long,
        float => NumberKind.Float,
        double => NumberKind.Double,
        SomeNumber some => some.Kind,
        _ => null,
    };

    /// <summary>What is no number has bits that differ between processors.</summary>
    private static object OrSome(float value) => float.IsNaN(value) ? new SomeNumber(NumberKind.Float) : value;

    private static object OrSome(double value) => double.IsNaN(value) ? new SomeNumber(NumberKind.Double) : value;

    private static object Negated(object? value) => value switch
    {
        int n => unchecked(-n),
        long n => unchecked(-n),
        float n => -n,
        double n => -n,
        SomeNumber => value,
        _ => throw Refuse("the opposite of a value that is not known"),
    };

    private static object Complement(object? value) => value switch
    {
        int n => ~n,
        long n => ~n,
        SomeNumber { Kind: NumberKind.Int or NumberKind.Long } => value,
        _ => throw Refuse("the bits of a value that is not known"),
    };

    private static object Converted(ILOpCode operation, object? value)
    {
        // Between these a `double` has every whole number, so that nothing is rounded twice.
        const long Exact = 1L << 53;
        if (value is SomeNumber)
            return operation switch
            {
                ILOpCode.Conv_r4 => new SomeNumber(NumberKind.Float),
                ILOpCode.Conv_r8 or ILOpCode.Conv_r_un => new SomeNumber(NumberKind.Double),
                ILOpCode.Conv_i8 or ILOpCode.Conv_u8 => new SomeNumber(NumberKind.Long),
                ILOpCode.Conv_i1 or ILOpCode.Conv_i2 or ILOpCode.Conv_i4 or ILOpCode.Conv_u1 or ILOpCode.Conv_u2 or ILOpCode.Conv_u4 => new SomeNumber(NumberKind.Int),
                _ => throw Refuse("a conversion that may fail"),
            };
        if (value is float or double)
        {
            double real = RealOf(value);
            return operation switch
            {
                ILOpCode.Conv_r8 => real,
                ILOpCode.Conv_r4 => (float)real,
                // Beyond the least and the largest number the processors differ.
                ILOpCode.Conv_i4 => real is >= int.MinValue and <= int.MaxValue ? (int)real : new SomeNumber(NumberKind.Int),
                ILOpCode.Conv_i8 => real is >= -Exact and <= Exact ? (long)real : new SomeNumber(NumberKind.Long),
                ILOpCode.Conv_i1 or ILOpCode.Conv_i2 or ILOpCode.Conv_u1 or ILOpCode.Conv_u2 or ILOpCode.Conv_u4 => new SomeNumber(NumberKind.Int),
                ILOpCode.Conv_u8 => new SomeNumber(NumberKind.Long),
                _ => throw Refuse("a conversion that may fail"),
            };
        }
        (long signed, ulong unsigned) = value switch
        {
            int n => (n, (uint)n),
            long n => (n, (ulong)n),
            Size size => (size.Value, (ulong)size.Value),
            _ => throw Refuse("a conversion of a value that is not known"),
        };
        return operation switch
        {
            ILOpCode.Conv_i1 => (int)(sbyte)signed,
            ILOpCode.Conv_i2 => (int)(short)signed,
            ILOpCode.Conv_i4 or ILOpCode.Conv_u4 => (int)signed,
            ILOpCode.Conv_i8 => signed,
            ILOpCode.Conv_u8 => (long)unsigned,
            ILOpCode.Conv_u1 => (int)(byte)signed,
            ILOpCode.Conv_u2 => (int)(ushort)signed,
            ILOpCode.Conv_r4 => signed is >= -Exact and <= Exact ? (float)signed : new SomeNumber(NumberKind.Float),
            ILOpCode.Conv_r8 => (double)signed,
            ILOpCode.Conv_r_un => unsigned <= Exact ? (double)unsigned : new SomeNumber(NumberKind.Double),
            ILOpCode.Conv_i or ILOpCode.Conv_ovf_i or ILOpCode.Conv_u or ILOpCode.Conv_ovf_u or ILOpCode.Conv_ovf_i_un or ILOpCode.Conv_ovf_u_un when signed is >= 0 and <= int.MaxValue => new Size(signed),
            ILOpCode.Conv_ovf_i1 when signed is >= sbyte.MinValue and <= sbyte.MaxValue => (int)signed,
            ILOpCode.Conv_ovf_i2 when signed is >= short.MinValue and <= short.MaxValue => (int)signed,
            ILOpCode.Conv_ovf_i4 when signed is >= int.MinValue and <= int.MaxValue => (int)signed,
            ILOpCode.Conv_ovf_i8 => signed,
            ILOpCode.Conv_ovf_u1 when signed is >= 0 and <= byte.MaxValue => (int)signed,
            ILOpCode.Conv_ovf_u2 when signed is >= 0 and <= ushort.MaxValue => (int)signed,
            ILOpCode.Conv_ovf_u4 when signed is >= 0 and <= uint.MaxValue => (int)(uint)signed,
            ILOpCode.Conv_ovf_u8 when signed >= 0 => signed,
            ILOpCode.Conv_ovf_i1_un when unsigned <= (ulong)sbyte.MaxValue => (int)unsigned,
            ILOpCode.Conv_ovf_i2_un when unsigned <= (ulong)short.MaxValue => (int)unsigned,
            ILOpCode.Conv_ovf_i4_un when unsigned <= int.MaxValue => (int)unsigned,
            ILOpCode.Conv_ovf_i8_un when unsigned <= long.MaxValue => (long)unsigned,
            ILOpCode.Conv_ovf_u1_un when unsigned <= byte.MaxValue => (int)unsigned,
            ILOpCode.Conv_ovf_u2_un when unsigned <= ushort.MaxValue => (int)unsigned,
            ILOpCode.Conv_ovf_u4_un when unsigned <= uint.MaxValue => (int)(uint)unsigned,
            ILOpCode.Conv_ovf_u8_un => (long)unsigned,
            _ => throw Refuse("a conversion that overflows"),
        };
    }

    /// <summary>What an instruction for elements or places of one type makes of what is there. An instruction for a size that the place does not have is refused.</summary>
    private static object? ReadAs(ILOpCode operation, object? value, CilType declared)
    {
        CilType type = Plain(declared);
        int bytes = type.Kind != CilTypeKind.Primitive ? 0 : type.Primitive switch
        {
            PrimitiveTypeCode.Boolean or PrimitiveTypeCode.SByte or PrimitiveTypeCode.Byte => 1,
            PrimitiveTypeCode.Char or PrimitiveTypeCode.Int16 or PrimitiveTypeCode.UInt16 => 2,
            PrimitiveTypeCode.Int32 or PrimitiveTypeCode.UInt32 => 4,
            PrimitiveTypeCode.Int64 or PrimitiveTypeCode.UInt64 => 8,
            PrimitiveTypeCode.Single => -4,
            PrimitiveTypeCode.Double => -8,
            _ => 0,
        };
        (int asked, CilType? small) = operation switch
        {
            ILOpCode.Ldelem_i1 or ILOpCode.Ldind_i1 => (1, Number(PrimitiveTypeCode.SByte)),
            ILOpCode.Ldelem_u1 or ILOpCode.Ldind_u1 => (1, Number(PrimitiveTypeCode.Byte)),
            ILOpCode.Ldelem_i2 or ILOpCode.Ldind_i2 => (2, Number(PrimitiveTypeCode.Int16)),
            ILOpCode.Ldelem_u2 or ILOpCode.Ldind_u2 => (2, Number(PrimitiveTypeCode.UInt16)),
            ILOpCode.Ldelem_i4 or ILOpCode.Ldind_i4 or ILOpCode.Ldelem_u4 or ILOpCode.Ldind_u4 => (4, null),
            ILOpCode.Ldelem_i8 or ILOpCode.Ldind_i8 => (8, null),
            ILOpCode.Ldelem_r4 or ILOpCode.Ldind_r4 => (-4, null),
            ILOpCode.Ldelem_r8 or ILOpCode.Ldind_r8 => (-8, (CilType?)null),
            ILOpCode.Ldelem_ref or ILOpCode.Ldind_ref => (0, null),
            // The one that names its type.
            _ => (bytes, null),
        };
        if (asked != bytes) throw Refuse("bytes that are read as another type");
        return small is null || value is not int ? value : Fitted(value, small);

        static CilType Number(PrimitiveTypeCode code) => new(CilTypeKind.Primitive, "") { Primitive = code };
    }

    /// <summary>What an array has that begins with bytes of the file.</summary>
    private static void Fill(CodeAssembly from, Items items, FieldDefinitionHandle field)
    {
        CilType element = Plain(items.Element);
        int size = element.Kind != CilTypeKind.Primitive ? 0 : element.Primitive switch
        {
            PrimitiveTypeCode.Boolean or PrimitiveTypeCode.Byte or PrimitiveTypeCode.SByte => 1,
            PrimitiveTypeCode.Char or PrimitiveTypeCode.Int16 or PrimitiveTypeCode.UInt16 => 2,
            PrimitiveTypeCode.Int32 or PrimitiveTypeCode.UInt32 or PrimitiveTypeCode.Single => 4,
            PrimitiveTypeCode.Int64 or PrimitiveTypeCode.UInt64 or PrimitiveTypeCode.Double => 8,
            _ => 0,
        };
        ImmutableArray<byte> bytes = size == 0 ? [] : from.DataAt(from.Metadata.GetFieldDefinition(field).GetRelativeVirtualAddress(), items.All.Length * size);
        if (bytes.Length < items.All.Length * size || size == 0) throw Refuse("an array with bytes of the file");
        for (int i = 0; i < items.All.Length; i++)
        {
            ulong number = 0;
            for (int k = size - 1; k >= 0; k--) number = number << 8 | bytes[i * size + k];
            items.All[i] = element.Primitive switch
            {
                PrimitiveTypeCode.Single => OrSome(BitConverter.UInt32BitsToSingle((uint)number)),
                PrimitiveTypeCode.Double => OrSome(BitConverter.UInt64BitsToDouble(number)),
                PrimitiveTypeCode.Int64 or PrimitiveTypeCode.UInt64 => (long)number,
                PrimitiveTypeCode.Boolean when number > 1 => throw Refuse("an array with bytes of the file"),
                _ => Fitted((int)(uint)number, element),
            };
        }
    }
}
