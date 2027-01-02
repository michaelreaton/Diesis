// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Globalization;
using System.Linq;
using System.Numerics;
using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <remarks>
/// A <c>BigInteger</c> is a value that nothing can change, so its model is the number itself. The Lean library says what each calculation gives, and that a result with too many bits ends
/// with an <c>OverflowException</c>. Where two versions of .NET differ, near the largest size, it says nothing. What is not in the list here is refused by name: other texts than constants, <c>double</c>, hash codes.
/// </remarks>
internal sealed partial class MethodTranslator
{
    /// <summary>A longer text would be a longer number than anybody wants to read.</summary>
    private const int MostDigits = 2048;

    /// <summary>The largest number of magnitude bits covered by <c>Dotnet.BigInteger</c>.</summary>
    private const int MostBigIntegerBits = 2147483584;

    /// <summary>The largest byte array length guaranteed to fit within <see cref="MostBigIntegerBits"/>.</summary>
    private const int MostBigIntegerBytes = 268435448;

    /// <summary>Why a method that may build a <c>BigInteger</c> past the limit has no unconditioned model.</summary>
    public const string BigIntegerMayExceedLimit = "a BigInteger that may have more than 2147483584 bits";

    private static bool IsBigInteger(CilMethod method) => method.TypeName == "System.Numerics.BigInteger" && method.Assembly.Name == "System.Runtime.Numerics";

    private ModelValue CalculateBig(string name, params ModelValue[] arguments) => _values.Calculate(RealFunction.Of(ModelType.BigInteger, name), arguments);

    private ModelValue PopBig(CodeState state, CilInstruction instruction)
        => Pop(state, instruction) is var value && value.Type == ModelType.BigInteger ? value : throw Refuse("a value of another type than its place", instruction);

    /// <summary>A number from a shorter one, or from bytes.</summary>
    private bool NewBigInteger(CilMethod constructor, CilInstruction instruction, CodeState state, ref StepPlace? place)
    {
        CilType[] types = [.. constructor.Signature.ParameterTypes];
        if (types is [{ Kind: CilTypeKind.Array, Element: { } only8 }] && only8.Is(PrimitiveTypeCode.Byte))
        {
            if (place is null) return false;
            return CalculateBig("ofBytes", [BytesIn(state, instruction), _values.False, _values.False], instruction, state, ref place);
        }
        if (types is [var span, var third, var fourth] && IsSpanOfBytes(span) && third.Is(PrimitiveTypeCode.Boolean) && fourth.Is(PrimitiveTypeCode.Boolean))
        {
            // The compiler writes the values that a caller leaves out.
            if (place is null) return false;
            ModelValue isBigEndian = PopAnswer(constructor, instruction, state), isUnsigned = PopAnswer(constructor, instruction, state);
            return CalculateBig("ofBytes", [BytesIn(state, instruction), isUnsigned, isBigEndian], instruction, state, ref place);
        }
        if (constructor.Signature.ParameterTypes is not [var only] || !IsShorter(only)) throw Refuse($"the method {constructor.Display}", instruction);
        Push(state, ToBig(Pop(state, instruction), only, instruction));
        return true;
    }

    private static bool IsSpanOfBytes(CilType type) => CodeTypes.ElementOfSpan(type) is { } element && element.Is(PrimitiveTypeCode.Byte);

    /// <summary>The bytes of the array or span on the stack.</summary>
    private ModelValue BytesIn(CodeState state, CilInstruction instruction)
        => Read(state, SpanOf(Pop(state, instruction), state, instruction), instruction) is var bytes && bytes.Type.Element == ModelType.Bits(8) ? bytes : throw Refuse("a value of another type than its place", instruction);

    private ModelValue PopAnswer(CilMethod callee, CilInstruction instruction, CodeState state)
        => Pop(state, instruction) is var answer && _values.AsBool(answer) is { } known ? known : throw Refuse($"the method {callee.Display} with a question that has no answer yet", instruction);

    /// <summary>Whether it is a whole number of 8 to 128 bits.</summary>
    private static bool IsShorter(CilType type) => IsWideType(type) || (type.Kind == CilTypeKind.Primitive && type.Primitive is >= PrimitiveTypeCode.Char and <= PrimitiveTypeCode.UInt64);

    private static bool HasSignOf(CilType type) => type.Kind == CilTypeKind.Named ? type.Text == "System.Int128" : IsSigned(type);

    private static bool IsBigIntegerType(CilType type) => type.Kind == CilTypeKind.Named && type.Text == "System.Numerics.BigInteger" && CodeTypes.Of(type) == ModelType.BigInteger;

    private ModelValue ToBig(ModelValue number, CilType from, CilInstruction instruction)
    {
        if (!number.Type.IsBits) throw Refuse("a value of another type than its place", instruction);
        bool signed = HasSignOf(from);
        int width = IsWideType(from) ? 128 : 64;
        ModelValue whole = _values.Resize(number, width, signed);
        if (whole.IsLiteral) return _values.Big(!signed ? whole.Literal : width == 128 ? (BigInteger)(System.Int128)whole.Literal : (long)(ulong)whole.Literal);
        return CalculateBig((signed ? "ofInt" : "ofUInt") + (width == 128 ? "128" : "64"), whole);
    }

    /// <summary>A call of a method of <c>BigInteger</c>. Null when it is anything else.</summary>
    private bool? CallOfBigInteger(CilMethod callee, CilInstruction instruction, CodeState state, ref StepPlace? place)
    {
        if (!IsBigInteger(callee)) return null;
        CilType[] types = [.. callee.Signature.ParameterTypes];
        if (callee.Name is "op_Implicit" or "op_Explicit" && types is [var from])
        {
            CilType to = callee.Signature.ReturnType;
            if (IsShorter(from) && IsBigIntegerType(to))
            {
                Push(state, ToBig(Pop(state, instruction), from, instruction));
                return true;
            }
            if (!IsBigIntegerType(from) || !IsShorter(to)) throw Refuse($"the conversion of {from.Text} to {to.Text}", instruction);
            if (place is null) return false;
            int width = CodeTypes.Of(to).Width;
            bool signed = HasSignOf(to);
            if (!CalculateBig($"to{(signed ? "" : "U")}Int{width}", [PopBig(state, instruction)], instruction, state, ref place)) return false;
            Push(state, _values.Resize(Pop(state, instruction), System.Math.Max(width, 32), signed));
            return true;
        }
        if (callee.IsStatic && types.Length == 0 && callee.Name switch { "get_Zero" => 0, "get_One" => 1, "get_MinusOne" => -1, _ => (int?)null } is { } constant)
        {
            Push(state, _values.Big(constant));
            return true;
        }
        if (!callee.IsStatic && types.Length == 0 && callee.Name is "get_IsZero" or "get_IsOne" or "get_IsEven" or "get_Sign")
        {
            ModelValue self = This();
            Push(state, callee.Name switch
            {
                "get_IsZero" => _values.FromBool(CalculateBig("eq", self, _values.Big(0))),
                "get_IsOne" => _values.FromBool(CalculateBig("eq", self, _values.Big(1))),
                "get_IsEven" => _values.FromBool(CalculateBig("isEven", self)),
                _ => CalculateBig("sign", self),
            });
            return true;
        }
        if (!callee.IsStatic && types.Length == 0 && callee.Name == "GetBitLength")
        {
            Push(state, CalculateBig("getBitLength", This()));
            return true;
        }
        if (!callee.IsStatic && callee.Name == "GetByteCount" && types is [var withoutSign] && withoutSign.Is(PrimitiveTypeCode.Boolean))
        {
            // The compiler writes the value that a caller leaves out.
            ModelValue isUnsigned = Pop(state, instruction);
            if (_values.AsBool(isUnsigned) is var asked && asked != _values.True && asked != _values.False) throw Refuse($"the method {callee.Display} with a question that is not answered in the code", instruction);
            if (_values.AsBool(isUnsigned) == _values.True) return CalculateBig("getUnsignedByteCount", [This()], instruction, state, ref place);
            Push(state, CalculateBig("getByteCount", This()));
            return true;
        }
        if (!callee.IsStatic && callee.Name == "ToByteArray" && types.All(static t => t.Is(PrimitiveTypeCode.Boolean)) && types.Length is 0 or 2)
        {
            if (WriteBytes(types.Length == 0 ? _values.False : null, ref place) is not { } bytes) return false;
            // .NET has no number with so many bytes that they would not fit into an array.
            NeedsNoRoom();
            Make(bytes, callee.Signature.ReturnType, instruction, state);
            return true;
        }
        if (!callee.IsStatic && callee.Name == "TryWriteBytes" && types is [var into, { IsPlace: true } written, var second, var last] && IsSpanOfBytes(into) && written.Element!.Is(PrimitiveTypeCode.Int32)
            && second.Is(PrimitiveTypeCode.Boolean) && last.Is(PrimitiveTypeCode.Boolean))
        {
            ModelValue isBigEndian = PopAnswer(callee, instruction, state), isUnsigned = Pop(state, instruction), count = Pop(state, instruction);
            ModelValue target = SpanOf(Pop(state, instruction), state, instruction), before = Read(state, target, instruction);
            Push(state, isUnsigned);
            Push(state, _values.FromBool(isBigEndian));
            if (WriteBytes(null, ref place) is not { } bytes) return false;
            // Without room for all of them none is written.
            ModelValue length = _values.Length(bytes), zero = _values.Literal(32, 0), hasRoom = _values.Not(_values.Compare(ModelOperation.UnsignedLess, _values.Length(before), length));
            Write(state, target, _values.Select(hasRoom, _values.Copy(bytes, zero, before, zero, length), before), instruction);
            Write(state, count, _values.Select(hasRoom, length, zero), instruction);
            Push(state, _values.FromBool(hasRoom));
            return true;
        }
        if (callee.IsStatic && callee.Name == "DivRem" && types is [var divided, var divisor, ..] && IsBigIntegerType(divided) && IsBigIntegerType(divisor) && (types.Length == 2 || types is [_, _, { IsPlace: true }]))
        {
            if (place is null) return false;
            ModelValue? rest = types.Length == 3 ? Pop(state, instruction) : null;
            ModelValue by = PopBig(state, instruction), whole = PopBig(state, instruction);
            if (!CalculateBig("div", [whole, by], instruction, state, ref place) || !CalculateBig("rem", [whole, by], instruction, state, ref place)) return false;
            ModelValue remainder = Pop(state, instruction), quotient = Pop(state, instruction);
            if (rest is null)
            {
                Push(state, _values.Whole(TypeOf(callee.Signature.ReturnType, instruction), [quotient, remainder]));
                return true;
            }
            Write(state, rest, remainder, instruction);
            Push(state, quotient);
            return true;
        }
        if (callee.IsStatic && callee.Name == "Parse" && types is [var letters, var styles] && letters.Is(PrimitiveTypeCode.String) && styles.Text == "System.Globalization.NumberStyles")
        {
            // What the other styles read depends on the culture.
            ModelValue style = Pop(state, instruction), text = Pop(state, instruction);
            if (!style.IsLiteral || (NumberStyles)(int)style.Literal is not (NumberStyles.AllowHexSpecifier or NumberStyles.HexNumber) || text is not { Operation: ModelOperation.Text, Name: { Length: > 0 and <= MostDigits } digits } || !digits.All(char.IsAsciiHexDigit))
                throw Refuse($"the method {callee.Display} with something else than hexadecimal digits that stand in the code", instruction);
            Push(state, _values.Big(BigInteger.Parse(digits, NumberStyles.AllowHexSpecifier, CultureInfo.InvariantCulture)));
            return true;
        }
        if (callee.IsStatic && callee.Name == "GreatestCommonDivisor" && types.Length == 2 && types.All(IsBigIntegerType))
        {
            ModelValue other = PopBig(state, instruction);
            Push(state, CalculateBig("gcd", PopBig(state, instruction), other));
            return true;
        }
        if (callee.IsStatic && callee.Name is "Pow" or "op_LeftShift" or "op_RightShift" && types is [var number, var exponent] && IsBigIntegerType(number) && exponent.Is(PrimitiveTypeCode.Int32))
        {
            if (place is null) return false;
            ModelValue by = PopNumber(state, instruction);
            if (by.Type != ModelType.Bits32) throw Refuse("a value of another type than its place", instruction);
            return CalculateBig(callee.Name switch { "Pow" => "pow", "op_LeftShift" => "shl", _ => "shr" }, [PopBig(state, instruction), by], instruction, state, ref place);
        }
        if (callee.IsStatic && callee.Name == "ModPow" && types.Length == 3 && types.All(IsBigIntegerType))
        {
            if (place is null) return false;
            ModelValue modulus = PopBig(state, instruction);
            ModelValue power = PopBig(state, instruction);
            return CalculateBig("modPow", [PopBig(state, instruction), power, modulus], instruction, state, ref place);
        }
        if (callee.IsStatic && types is [var only] && IsBigIntegerType(only))
        {
            switch (callee.Name)
            {
                case "op_UnaryPlus":
                    Push(state, PopBig(state, instruction));
                    return true;
                case "op_UnaryNegation" or "Negate" or "Abs":
                    Push(state, CalculateBig(callee.Name == "Abs" ? "abs" : "neg", PopBig(state, instruction)));
                    return true;
                case "TrailingZeroCount":
                    Push(state, CalculateBig("trailingZeroCount", PopBig(state, instruction)));
                    return true;
                case "op_OnesComplement":
                    if (place is null) return false;
                    return CalculateBig("not", [PopBig(state, instruction)], instruction, state, ref place);
                case "op_Increment" or "op_Decrement":
                    if (place is null) return false;
                    return CalculateBig(callee.Name == "op_Increment" ? "add" : "sub", [PopBig(state, instruction), _values.Big(1)], instruction, state, ref place);
            }
            throw Refuse($"the method {callee.Display}", instruction);
        }

        bool isQuestion = callee.IsStatic ? types.Length == 2 : types.Length == 1;
        if (!isQuestion || !types.All(static t => IsBigIntegerType(t) || t.Is(PrimitiveTypeCode.Int64) || t.Is(PrimitiveTypeCode.UInt64))) throw Refuse($"the method {callee.Display}", instruction);
        string? calculation = callee.IsStatic && types.All(IsBigIntegerType) ? callee.Name switch
        {
            "op_Addition" or "Add" => "add",
            "op_Subtraction" or "Subtract" => "sub",
            "op_Multiply" or "Multiply" => "mul",
            "op_Division" or "Divide" => "div",
            "op_Modulus" or "Remainder" => "rem",
            "op_BitwiseAnd" => "and",
            "op_BitwiseOr" => "or",
            "op_ExclusiveOr" => "xor",
            _ => null,
        } : null;
        bool isKnown = calculation is not null || (callee.IsStatic
            ? callee.Name is "op_Equality" or "op_Inequality" or "op_LessThan" or "op_LessThanOrEqual" or "op_GreaterThan" or "op_GreaterThanOrEqual" or "Compare" or "Max" or "Min"
            : callee.Name is "Equals" or "CompareTo");
        if (!isKnown) throw Refuse($"the method {callee.Display}", instruction);
        if (calculation is not null && place is null) return false;
        ModelValue b = Given(types[^1]);
        ModelValue a = callee.IsStatic ? Given(types[0]) : This();
        if (calculation is not null) return CalculateBig(calculation, [a, b], instruction, state, ref place);
        Push(state, callee.Name switch
        {
            "op_Equality" or "Equals" => _values.FromBool(CalculateBig("eq", a, b)),
            "op_Inequality" => _values.FromBool(_values.Not(CalculateBig("eq", a, b))),
            "op_LessThan" => _values.FromBool(CalculateBig("lt", a, b)),
            "op_GreaterThan" => _values.FromBool(CalculateBig("lt", b, a)),
            "op_LessThanOrEqual" => _values.FromBool(_values.Not(CalculateBig("lt", b, a))),
            "op_GreaterThanOrEqual" => _values.FromBool(_values.Not(CalculateBig("lt", a, b))),
            "Max" => _values.Select(CalculateBig("lt", a, b), b, a),
            "Min" => _values.Select(CalculateBig("lt", b, a), b, a),
            _ => _values.Select(CalculateBig("lt", a, b), _values.Literal(32, uint.MaxValue), _values.Select(CalculateBig("lt", b, a), _values.Literal(32, 1), _values.Literal(32, 0))),
        });
        return true;

        // The number is on the stack, and above it are the two answers if the caller gives some.
        ModelValue? WriteBytes(ModelValue? both, ref StepPlace? place)
        {
            ModelValue isBigEndian = both ?? PopAnswer(callee, instruction, state), isUnsigned = both ?? PopAnswer(callee, instruction, state);
            if (isUnsigned == _values.False) return CalculateBig("toBytes", This(), isBigEndian);
            if (isUnsigned != _values.True) throw Refuse($"the method {callee.Display} with a question that is not answered in the code", instruction);
            return CalculateBig("toUnsignedBytes", [This(), isBigEndian], instruction, state, ref place) ? Pop(state, instruction) : null;
        }

        ModelValue Given(CilType type) => IsBigIntegerType(type) ? PopBig(state, instruction) : ToBig(Pop(state, instruction), type, instruction);

        // A method of a struct is given the place where the struct is.
        ModelValue This() => Pop(state, instruction) is { } self && (self.Type == ModelType.Address ? Read(state, self, instruction) : self) is { } number && number.Type == ModelType.BigInteger
            ? number : throw Refuse("a value of another type than its place", instruction);
    }

    /// <summary>A calculation that can end with an exception.</summary>
    private bool CalculateBig(string name, ModelValue[] arguments, CilInstruction instruction, CodeState state, ref StepPlace? place)
    {
        if (place is null) return false;
        RequireNothingCaught(OfCalculations, instruction);
        RealFunction function = RealFunction.Of(ModelType.BigInteger, name);
        ModelValue given = _values.Variable(function.Result, null);
        // When the calculation ends, it has a result.
        HasObject(given);
        StepPlace rest = place.Below();
        place.Step = new CallStep(null, arguments, given, rest) { Function = function };
        place = rest;
        Push(state, given);
        return true;
    }

    /// <summary>
    /// Whether this method or one that it calls may make a <c>BigInteger</c> of more than <see cref="MostBigIntegerBits"/> bits from bytes or by shifting.
    /// Constants known to exceed the limit, and parameterless methods that cannot be conditioned, are refused by name.
    /// </summary>
    private bool NeedsBigIntegerLimit(ModelValue?[] inputs)
    {
        bool needsLimit = NeedsBigIntegerLimitIn(_root, _models, _method, refuseOversized: true);
        if (needsLimit && inputs.All(static i => i is null)) throw Refuse(BigIntegerMayExceedLimit);
        return needsLimit;
    }

    /// <summary>Whether any step under <paramref name="root"/> (or in a called method) may produce a <c>BigInteger</c> past <see cref="MostBigIntegerBits"/> bits.</summary>
    internal static bool NeedsBigIntegerLimitIn(StepPlace root, Func<CilMethod, MethodModel> models, CilMethod? currentMethod = null, bool refuseOversized = false)
    {
        List<StepPlace> places = [.. EveryPlace(root)];
        HashSet<ModelValue> fromToUnsignedBytes = [];
        foreach (StepPlace place in places)
            if (place.Step is CallStep { Function.Name: "Dotnet.BigInteger.toUnsignedBytes" } call)
                fromToUnsignedBytes.Add(call.Result);

        bool needsLimit = false;
        foreach (StepPlace place in places)
        {
            if (place.Step is not CallStep call) continue;
            if (call.Method is { } callee)
            {
                if (!callee.Equals(currentMethod) && models(callee).NeedsBigIntegerLimit) needsLimit = true;
                continue;
            }
            if (call.Function is not { } function) continue;
            if (function.Name == "Dotnet.BigInteger.ofBytes")
            {
                if (!BytesStayWithinLimit(call.Arguments[0], call.Arguments[1], call.Arguments[2], place, fromToUnsignedBytes, currentMethod, refuseOversized))
                    needsLimit = true;
            }
            else if (function.Name is "Dotnet.BigInteger.shl" or "Dotnet.BigInteger.shr")
            {
                if (!ShiftStaysWithinLimit(function.Name == "Dotnet.BigInteger.shl", call.Arguments[0], call.Arguments[1], place, currentMethod, refuseOversized))
                    needsLimit = true;
            }
        }
        return needsLimit;
    }

    private static bool BytesStayWithinLimit(ModelValue bytes, ModelValue isUnsigned, ModelValue isBigEndian, StepPlace place, HashSet<ModelValue> fromToUnsignedBytes, CilMethod? currentMethod, bool refuseOversized)
    {
        if (bytes.Operation == ModelOperation.Select)
            return BytesStayWithinLimit(bytes.Arguments[1], isUnsigned, isBigEndian, place, fromToUnsignedBytes, currentMethod, refuseOversized)
                && BytesStayWithinLimit(bytes.Arguments[2], isUnsigned, isBigEndian, place, fromToUnsignedBytes, currentMethod, refuseOversized);
        // Writing a fitting BigInteger as signed bytes and reading back with the same sign and byte order reproduces that value.
        if (isUnsigned.Operation == ModelOperation.False && bytes.Operation == ModelOperation.Calculate
            && RealFunction.All[(int)bytes.Literal].Name == "Dotnet.BigInteger.toBytes" && bytes.Arguments[1] == isBigEndian)
            return true;
        if (KnownExactByteLength(bytes) is >= 0 and long exact)
        {
            if (exact <= MostBigIntegerBytes) return true;
            if (refuseOversized) throw new NotModeledException("a BigInteger made from more than 268435448 bytes", currentMethod?.Display);
            return false;
        }
        return KnownMaxByteLength(bytes, place, fromToUnsignedBytes) is long max && max <= MostBigIntegerBytes;
    }

    private static bool ShiftStaysWithinLimit(bool isLeft, ModelValue number, ModelValue by, StepPlace place, CilMethod? currentMethod, bool refuseOversized)
    {
        if (number.Operation == ModelOperation.Real && ModelValues.BigOf(number).IsZero) return true;
        (long minBy, long maxBy) = KnownSignedRange(by, place, nonNegative: false);
        long maxShiftUp = isLeft ? Math.Max(0L, maxBy) : minBy == long.MinValue ? long.MaxValue : Math.Max(0L, -minBy);
        if (maxShiftUp == 0) return true;
        long minShiftUp = isLeft ? Math.Max(0L, minBy) : maxBy == long.MinValue ? long.MaxValue : Math.Max(0L, -maxBy);
        if (number.Operation == ModelOperation.Real)
        {
            BigInteger magnitude = BigInteger.Abs(ModelValues.BigOf(number));
            long exactLog2 = magnitude.GetBitLength() - 1;
            if (minShiftUp >= MostBigIntegerBits || exactLog2 >= MostBigIntegerBits - minShiftUp)
            {
                if (refuseOversized) throw new NotModeledException("a BigInteger shift past the largest size", currentMethod?.Display);
                return false;
            }
        }
        long maxBits = KnownMaxBigBits(number, place);
        return maxBits == 0 || (maxShiftUp <= MostBigIntegerBits && maxBits <= MostBigIntegerBits - maxShiftUp);
    }

    private static long? KnownExactByteLength(ModelValue bytes) => bytes.Operation switch
    {
        ModelOperation.EmptyArray => 0,
        ModelOperation.Elements => bytes.Arguments.Count,
        ModelOperation.Constant => bytes.Content is not null ? KnownExactByteLength(bytes.Content) : null,
        ModelOperation.NewArray when bytes.Arguments[0].IsLiteral => (int)(uint)bytes.Arguments[0].Literal,
        ModelOperation.SetElement or ModelOperation.Fill or ModelOperation.Reverse => KnownExactByteLength(bytes.Arguments[0]),
        ModelOperation.Copy => KnownExactByteLength(bytes.Arguments[2]),
        ModelOperation.Push => KnownExactByteLength(bytes.Arguments[0]) is >= 0 and < long.MaxValue and long prior ? prior + 1 : null,
        ModelOperation.Append => KnownExactByteLength(bytes.Arguments[0]) is >= 0 and long a && KnownExactByteLength(bytes.Arguments[1]) is >= 0 and long b && a <= long.MaxValue - b ? a + b : null,
        _ => null,
    };

    private static long? KnownMaxByteLength(ModelValue bytes, StepPlace place, HashSet<ModelValue> fromToUnsignedBytes)
    {
        long? structural = bytes.Operation switch
        {
            ModelOperation.EmptyArray => 0,
            ModelOperation.Elements => bytes.Arguments.Count,
            ModelOperation.Constant => bytes.Content is not null ? KnownMaxByteLength(bytes.Content, place, fromToUnsignedBytes) : null,
            ModelOperation.NewArray => KnownSignedRange(bytes.Arguments[0], place, nonNegative: true).Max,
            ModelOperation.SetElement or ModelOperation.Fill or ModelOperation.Reverse => KnownMaxByteLength(bytes.Arguments[0], place, fromToUnsignedBytes),
            ModelOperation.Copy => KnownMaxByteLength(bytes.Arguments[2], place, fromToUnsignedBytes),
            ModelOperation.Push => KnownMaxByteLength(bytes.Arguments[0], place, fromToUnsignedBytes) is >= 0 and < long.MaxValue and long prior ? prior + 1 : null,
            ModelOperation.Append => KnownMaxByteLength(bytes.Arguments[0], place, fromToUnsignedBytes) is >= 0 and long a && KnownMaxByteLength(bytes.Arguments[1], place, fromToUnsignedBytes) is >= 0 and long b && a <= long.MaxValue - b ? a + b : null,
            ModelOperation.Select => KnownMaxByteLength(bytes.Arguments[1], place, fromToUnsignedBytes) is long a && KnownMaxByteLength(bytes.Arguments[2], place, fromToUnsignedBytes) is long b ? Math.Max(a, b) : null,
            _ when fromToUnsignedBytes.Contains(bytes) => MostBigIntegerBytes,
            _ => null,
        };
        ModelValue baseArray = bytes;
        while (baseArray.Operation is ModelOperation.SetElement or ModelOperation.Fill or ModelOperation.Reverse) baseArray = baseArray.Arguments[0];
        long guardMax = KnownGuardRange(v => v.Operation == ModelOperation.Length && v.Arguments[0] == baseArray, place, 0, int.MaxValue).Max;
        long? bounded = guardMax < int.MaxValue ? guardMax : null;
        return structural is long s && bounded is long g ? Math.Min(s, g) : structural ?? bounded;
    }

    /// <summary>Upper bound on <c>natAbs.log2 + 1</c> (0 for zero) for a <c>BigInteger</c> value reaching <paramref name="place"/>.</summary>
    private static long KnownMaxBigBits(ModelValue number, StepPlace place)
    {
        long maxBits = MostBigIntegerBits;
        switch (number.Operation)
        {
            case ModelOperation.Real:
                return BigInteger.Abs(ModelValues.BigOf(number)).GetBitLength();
            case ModelOperation.Calculate:
                switch (RealFunction.All[(int)number.Literal].Name)
                {
                    case "Dotnet.BigInteger.ofInt64" or "Dotnet.BigInteger.ofUInt64":
                        maxBits = 64;
                        break;
                    case "Dotnet.BigInteger.ofInt128" or "Dotnet.BigInteger.ofUInt128":
                        maxBits = 128;
                        break;
                    case "Dotnet.BigInteger.neg" or "Dotnet.BigInteger.abs":
                        maxBits = KnownMaxBigBits(number.Arguments[0], place);
                        break;
                    case "Dotnet.BigInteger.gcd":
                        maxBits = Math.Max(KnownMaxBigBits(number.Arguments[0], place), KnownMaxBigBits(number.Arguments[1], place));
                        break;
                    case "Dotnet.BigInteger.trailingZeroCount":
                        maxBits = 32;
                        break;
                }
                break;
            case ModelOperation.Select:
                maxBits = Math.Max(KnownMaxBigBits(number.Arguments[1], place), KnownMaxBigBits(number.Arguments[2], place));
                break;
        }
        long bitLengthMax = KnownGuardRange(
            v => v.Operation == ModelOperation.Calculate && RealFunction.All[(int)v.Literal].Name == "Dotnet.BigInteger.getBitLength" && v.Arguments[0] == number,
            place, 0, long.MaxValue).Max;
        if (bitLengthMax is >= 0 and < MostBigIntegerBits) maxBits = Math.Min(maxBits, bitLengthMax + 1);
        long byteCountMax = KnownGuardRange(
            v => v.Operation == ModelOperation.Calculate && RealFunction.All[(int)v.Literal].Name == "Dotnet.BigInteger.getByteCount" && v.Arguments[0] == number,
            place, 1, int.MaxValue).Max;
        if (byteCountMax is >= 1 and <= MostBigIntegerBytes) maxBits = Math.Min(maxBits, 8L * byteCountMax);
        return maxBits;
    }

    private static (long Min, long Max) KnownSignedRange(ModelValue value, StepPlace place, bool nonNegative)
    {
        if (value.Type != ModelType.Bits32 && value.Type != ModelType.Bits64)
            return (nonNegative ? 0 : long.MinValue, long.MaxValue);
        bool is32 = value.Type == ModelType.Bits32;
        long defaultMin = nonNegative ? 0 : (is32 ? int.MinValue : long.MinValue);
        long defaultMax = is32 ? int.MaxValue : long.MaxValue;

        (long min, long max) = (defaultMin, defaultMax);
        switch (value.Operation)
        {
            case ModelOperation.Literal:
            {
                long literal = SignedLiteral(value);
                return (literal, literal);
            }
            case ModelOperation.SignExtend:
            {
                int width = value.Arguments[0].Type.Width;
                if (width < 32) (min, max) = (-(1L << (width - 1)), (1L << (width - 1)) - 1);
                else (min, max) = KnownSignedRange(value.Arguments[0], place, nonNegative);
                break;
            }
            case ModelOperation.ZeroExtend:
            {
                int width = value.Arguments[0].Type.Width;
                if (width < 32) (min, max) = (0, (1L << width) - 1);
                else if (width == 32 && !is32)
                {
                    (long innerMin, long innerMax) = KnownSignedRange(value.Arguments[0], place, nonNegative: false);
                    (min, max) = innerMin >= 0 ? (innerMin, innerMax) : (0, uint.MaxValue);
                }
                break;
            }
            case ModelOperation.And:
                if (value.Arguments[0].IsLiteral && SignedLiteral(value.Arguments[0]) is >= 0 and long m0) (min, max) = (0, m0);
                else if (value.Arguments[1].IsLiteral && SignedLiteral(value.Arguments[1]) is >= 0 and long m1) (min, max) = (0, m1);
                break;
            case ModelOperation.UnsignedShiftRight when value.Arguments[1].IsLiteral && value.Arguments[1].Literal >= 1 && value.Arguments[1].Literal < (UInt128)value.Type.Width:
                (min, max) = (0, is32 ? (long)(uint.MaxValue >> (int)value.Arguments[1].Literal) : (long)(ulong.MaxValue >> (int)value.Arguments[1].Literal));
                break;
            case ModelOperation.Length:
                (min, max) = (0, int.MaxValue);
                break;
            case ModelOperation.Subtract when is32 && IsKnownUnsignedLessFalse(value.Arguments[0], value.Arguments[1], place):
            {
                (long aMin, long aMax) = KnownSignedRange(value.Arguments[0], place, nonNegative: false);
                if (aMin >= 0) (min, max) = (0, aMax);
                break;
            }
            case ModelOperation.Select:
            {
                (long firstMin, long firstMax) = KnownSignedRange(value.Arguments[1], place, nonNegative);
                (long secondMin, long secondMax) = KnownSignedRange(value.Arguments[2], place, nonNegative);
                (min, max) = (Math.Min(firstMin, secondMin), Math.Max(firstMax, secondMax));
                break;
            }
        }
        if (nonNegative && min < 0) min = 0;
        return KnownGuardRange(v => v == value, place, min, max);
    }

    private static (long Min, long Max) KnownGuardRange(Func<ModelValue, bool> matches, StepPlace place, long min, long max)
    {
        for (StepPlace below = place; below.Above is { } above; below = above)
        {
            if (above.Step is ChoiceStep choice)
                Refine(choice.Condition, choice.First == below);
        }
        return (min, max);

        void Refine(ModelValue condition, bool holds)
        {
            switch (condition.Operation)
            {
                case ModelOperation.BoolNot:
                    Refine(condition.Arguments[0], !holds);
                    return;
                case ModelOperation.BoolAnd when holds:
                    Refine(condition.Arguments[0], true);
                    Refine(condition.Arguments[1], true);
                    return;
                case ModelOperation.BoolOr when !holds:
                    Refine(condition.Arguments[0], false);
                    Refine(condition.Arguments[1], false);
                    return;
                case ModelOperation.Equal when holds && matches(condition.Arguments[0]) && condition.Arguments[1].IsLiteral:
                {
                    long c = SignedLiteral(condition.Arguments[1]);
                    min = Math.Max(min, c);
                    max = Math.Min(max, c);
                    return;
                }
                case ModelOperation.SignedLess:
                    if (matches(condition.Arguments[0]) && condition.Arguments[1].IsLiteral)
                    {
                        long c = SignedLiteral(condition.Arguments[1]);
                        if (holds) { if (c > long.MinValue) max = Math.Min(max, c - 1); }
                        else min = Math.Max(min, c);
                    }
                    else if (condition.Arguments[0].IsLiteral && matches(condition.Arguments[1]))
                    {
                        long c = SignedLiteral(condition.Arguments[0]);
                        if (holds) { if (c < long.MaxValue) min = Math.Max(min, c + 1); }
                        else max = Math.Min(max, c);
                    }
                    return;
                case ModelOperation.UnsignedLess:
                    if (matches(condition.Arguments[0]) && condition.Arguments[1].IsLiteral && SignedLiteral(condition.Arguments[1]) is >= 0 and long cRight)
                    {
                        if (holds)
                        {
                            min = Math.Max(min, 0);
                            max = Math.Min(max, cRight - 1);
                        }
                        else if (min >= 0)
                        {
                            min = Math.Max(min, cRight);
                        }
                    }
                    else if (condition.Arguments[0].IsLiteral && matches(condition.Arguments[1]) && SignedLiteral(condition.Arguments[0]) is >= 0 and long cLeft)
                    {
                        if (!holds)
                        {
                            min = Math.Max(min, 0);
                            max = Math.Min(max, cLeft);
                        }
                        else if (min >= 0 && cLeft < long.MaxValue)
                        {
                            min = Math.Max(min, cLeft + 1);
                        }
                    }
                    return;
            }
        }
    }

    private static bool IsKnownUnsignedLessFalse(ModelValue a, ModelValue b, StepPlace place)
    {
        for (StepPlace below = place; below.Above is { } above; below = above)
            if (above.Step is ChoiceStep choice && ImpliesFalse(choice.Condition, choice.First == below)) return true;
        return false;

        bool ImpliesFalse(ModelValue condition, bool holds) => condition.Operation switch
        {
            ModelOperation.BoolNot => ImpliesFalse(condition.Arguments[0], !holds),
            ModelOperation.BoolAnd when holds => ImpliesFalse(condition.Arguments[0], true) || ImpliesFalse(condition.Arguments[1], true),
            ModelOperation.BoolOr when !holds => ImpliesFalse(condition.Arguments[0], false) || ImpliesFalse(condition.Arguments[1], false),
            ModelOperation.UnsignedLess when !holds => condition.Arguments[0] == a && condition.Arguments[1] == b,
            _ => false,
        };
    }

    private static long SignedLiteral(ModelValue value)
        => value.Type == ModelType.Bits32 ? (int)(uint)value.Literal : (long)(ulong)value.Literal;
}
