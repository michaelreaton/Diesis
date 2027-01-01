// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <summary>The calculations with <c>double</c> and <c>float</c> that the runtime or the processor does itself.</summary>
internal sealed partial class MemoryTranslator
{
    /// <summary>The number of a type parameter, or null when a method takes or gives anything but one type of real numbers.</summary>
    private static ModelType? RealTypeOf(CilMethod called)
    {
        if (!called.IsStatic || called.Assembly.Name != "System.Private.CoreLib" || called.Assembly.NameOf(called.DeclaringType) is not ("System.Math" or "System.MathF" or "System.Double" or "System.Single")) return null;
        CilType[] types = [.. called.Signature.ParameterTypes];
        return types.Length is 0 or > 3 ? null : types.All(static t => t.Is(PrimitiveTypeCode.Double)) ? ModelType.Double : types.All(static t => t.Is(PrimitiveTypeCode.Single)) ? ModelType.Single : null;
    }

    /// <summary>The function that a method is, with all that it is given. Null when there is none, or when it has a meaning of its own.</summary>
    private static string? FunctionOfMath(string name, int count) => name switch
    {
        "Pow" => null,
        "FusedMultiplyAdd" when count == 3 => "fma",
        _ => RealFunction.OfMath(name, count),
    };

    private static Meaning? MeaningOfMath(CilMethod called)
    {
        if (called.Name == "BigMul" && called.IsStatic && called.Signature.ParameterTypes is [var x, var y, { IsPlace: true }] && called.Signature.ReturnType is { Kind: CilTypeKind.Primitive, Primitive: PrimitiveTypeCode.Int64 or PrimitiveTypeCode.UInt64 } half
            && x.Is(half.Primitive) && y.Is(half.Primitive)) return LongProduct;
        if (RealTypeOf(called) is null) return null;
        if (MeaningOfOpen(called) is { } open) return open;
        int count = called.Signature.ParameterTypes.Length;
        if (FunctionOfMath(called.Name, count) is not null && called.Signature.ReturnType.Is(called.Signature.ParameterTypes[0].Primitive))
            return static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? _) => Push(s, StackKind.Real, t.Real(FunctionOfMath(c.Method.Name, c.Given.Length)!, [.. c.Given.Select((_, i) => t.RealIn(c, i))]));
        return (called.Name, count) switch
        {
            ("IsFinite", 1) => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? _) => t.PushBool(s, t.Real("isFinite", t.RealIn(c, 0))),
            ("IsInfinity", 1) => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? _) => t.PushBool(s, t._values.Not(t._values.Or(t.Real("isFinite", t.RealIn(c, 0)), t.IsNoNumber(t.RealIn(c, 0))))),
            ("IsNaN", 1) => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? _) => t.PushBool(s, t.IsNoNumber(t.RealIn(c, 0))),
            ("Pow", 2) => PowerOf,
            ("CopySign", 2) => WithSignOf,
            _ => null,
        };
    }

    /// <summary>A calculation. Of numbers that the code names, it is the number that it gives.</summary>
    private ModelValue Real(string name, params ModelValue[] arguments)
    {
        ModelValue result = _values.Calculate(RealFunction.Of(arguments[0].Type, name), arguments);
        return result.Type == ModelType.Bool && IsClosed(result) ? _values.Bool((bool)ModelRunner.OfConstant(result)) : result;
    }

    /// <summary>What a method is given, as a number of the type that it takes.</summary>
    private ModelValue RealIn(MemoryCall call, int number)
        => Narrow(call.Given[number], LayoutOf(call.Method.Signature.ParameterTypes[number], call.Instruction), call.Instruction)[0] ?? throw Refuse("arithmetic with something that is no number", call.Instruction);

    private ModelValue RealNumber(ModelType type, double number)
        => _values.Real(type, type == ModelType.Double ? BitConverter.DoubleToUInt64Bits(number) : BitConverter.SingleToUInt32Bits((float)number));

    /// <summary>
    /// <c>Math.Pow</c>. A value that is no number to the power of zero is 1, and so is 1 to the power of such a value, but not for all the patterns of bits that such a value can have. Which one it has, nobody knows.
    /// </summary>
    private static void PowerOf(MemoryTranslator t, MemoryCall call, MemoryState state, ref StepPlace? at)
    {
        (ModelValue number, ModelValue power) = (t.RealIn(call, 0), t.RealIn(call, 1));
        ModelValue isOpen = t._values.Or(t._values.And(t.IsNoNumber(number), t.Real("eq", power, t.RealNumber(power.Type, 0))), t._values.And(t.Real("eq", number, t.RealNumber(number.Type, 1)), t.IsNoNumber(power)));
        ModelValue result = t.Real("pow", number, power);
        if (isOpen != t._values.False)
        {
            // The sum is no number either.
            ModelValue some = t._values.Select(t.Says("whether the power of a value that is no number is 1", state), t.RealNumber(number.Type, 1), t.Real("add", number, power));
            result = t._values.Select(isOpen, some, result);
        }
        Push(state, StackKind.Real, result);
    }

    /// <summary><c>Math.CopySign</c>. Of a value that is no number, nobody knows the sign.</summary>
    private static void WithSignOf(MemoryTranslator t, MemoryCall call, MemoryState state, ref StepPlace? at)
    {
        (ModelValue number, ModelValue sign) = (t.RealIn(call, 0), t.RealIn(call, 1));
        ModelValue zero = t.RealNumber(sign.Type, 0);
        // The two zeros are equal, and one through each is not.
        ModelValue isNegative = t._values.Or(t.Real("lt", sign, zero), t._values.And(t.Real("eq", sign, zero), t.Real("lt", t.Real("div", t.RealNumber(sign.Type, 1), sign), zero)));
        ModelValue isOpen = t.IsNoNumber(sign);
        if (isOpen != t._values.False) isNegative = t._values.Select(isOpen, t.Says("whether a value that is no number has a sign", state), isNegative);
        ModelValue size = t.Real("abs", number);
        Push(state, StackKind.Real, t._values.Select(isNegative, t.Real("neg", size), size));
    }

    /// <summary><c>Math.BigMul</c> with a place for the lower half of the product. The upper one is the result.</summary>
    private static void LongProduct(MemoryTranslator t, MemoryCall call, MemoryState state, ref StepPlace? at)
    {
        CilType half = call.Method.Signature.ReturnType;
        bool isSigned = half.Is(PrimitiveTypeCode.Int64);
        ModelValue product = t._values.Binary(ModelOperation.Multiply, t._values.Resize(call.Given[0].Single, 128, isSigned), t._values.Resize(call.Given[1].Single, 128, isSigned));
        t.Store(call.Given[2], t.LayoutOf(half, call.Instruction), new MemorySlot(StackKind.Int64, [t._values.Resize(product, 64, signed: false)]), call.Instruction, state, ref at);
        if (at is not null) Push(state, StackKind.Int64, t._values.Resize(t._values.Shift(ModelOperation.UnsignedShiftRight, product, t._values.Literal(32, 64)), 64, signed: false));
    }

    /// <summary>Whether .NET cannot find that an operand is no number while it reads the code.</summary>
    /// <remarks>
    /// What stands in a local variable or in memory it does not know at that time, and what is on the stack when a block begins it has put into a variable. Everything else counts as known: a parameter can be, when .NET puts the method in the place of a call.
    /// </remarks>
    /// <param name="value">The operand.</param>
    /// <param name="begin">The first of the instructions that make it.</param>
    /// <param name="end">The first one behind them.</param>
    private bool IsHidden(MemorySlot value, int begin, int end)
    {
        if (value.Kind != StackKind.Real) return false;
        if (BitsOf(value.Single) is not null) return true;
        List<CilInstruction> code = [.. _blocks.Code.SkipWhile(i => i.Offset != begin).TakeWhile(i => i.Offset != end)];
        if (!code.TrueForAll(i => _before.ContainsKey(i.Offset))) return false;
        // Whole numbers only say where something stands, unless one of them becomes a real one.
        bool converts = code.Exists(i => i.Operation is ILOpCode.Conv_r4 or ILOpCode.Conv_r8 or ILOpCode.Conv_r_un && !_before[i.Offset].IsOnReal);
        // One number of the code with something that .NET does not know gives nothing that it knows. Two could be 0 and 0, divided.
        int named = code.Count(static i => i.Operation is ILOpCode.Ldc_r4 or ILOpCode.Ldc_r8);
        return named <= 1 && code.TrueForAll(i => i.Operation switch
        {
            ILOpCode.Ldloc => _code.Variables[(int)i.Operand].Type is var type && ((i.Operand >= _code.Parameters && i.Operand < _code.OwnVariables && _code.OriginOf(i).Method.Equals(_method)) || !(converts || type.Is(PrimitiveTypeCode.Double) || type.Is(PrimitiveTypeCode.Single))),
            // Of a method in the place of its call, this puts away what it is given.
            ILOpCode.Stloc => !converts && !_before[i.Offset].IsOnReal,
            ILOpCode.Nop or ILOpCode.Br => true,
            ILOpCode.Ckfinite => i.Operand == MemoryCode.AskForObject,
            ILOpCode.Ldfld or ILOpCode.Ldflda or ILOpCode.Ldelema or ILOpCode.Ldobj or (>= ILOpCode.Ldelem_i1 and <= ILOpCode.Ldelem_ref) or ILOpCode.Ldelem or (>= ILOpCode.Ldind_i1 and <= ILOpCode.Ldind_ref) => true,
            ILOpCode.Ldc_r8 => double.IsFinite(BitConverter.Int64BitsToDouble(i.Operand)),
            ILOpCode.Ldc_r4 => float.IsFinite(BitConverter.Int32BitsToSingle((int)i.Operand)),
            ILOpCode.Conv_r4 or ILOpCode.Conv_r8 => true,
            ILOpCode.Add or ILOpCode.Sub or ILOpCode.Mul or ILOpCode.Div or ILOpCode.Neg => _before[i.Offset].IsOnReal || !converts,
            ILOpCode.Ldlen or (>= ILOpCode.Ldc_i4_m1 and <= ILOpCode.Ldc_i8) or ILOpCode.Conv_i or ILOpCode.Conv_i4 or ILOpCode.Conv_i8 or ILOpCode.Conv_u or ILOpCode.Conv_u4 or ILOpCode.Conv_u8 => !converts,
            ILOpCode.Call => named == 0 && _code.MethodAt(i) is { } called && RealTypeOf(called) is not null && FunctionOfMath(called.Name, called.Signature.ParameterTypes.Length) is not (null or "max" or "min"),
            _ => false,
        });
    }
}
