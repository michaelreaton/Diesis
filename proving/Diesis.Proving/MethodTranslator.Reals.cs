// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <remarks>
/// Of a <c>double</c>, a <c>float</c> and a <c>decimal</c> the model says which calculations are made with them, and in which order. What a calculation with a <c>double</c> or <c>float</c> gives is an unknown
/// function of its operands: the same numbers give the same result, and nothing else is known. What most calculations with a <c>decimal</c> give is written out in the Lean library.
/// Nothing here is simplified, not even <c>x == x</c>. By the standard a <c>float</c> may be longer on the stack until <c>conv.r4</c> cuts it. .NET calculates each step with the size of the operands, so that
/// instruction does nothing to a <c>float</c> here.
/// </remarks>
internal sealed partial class MethodTranslator
{
    private ModelValue CompareReals(ILOpCode question, ModelValue a, ModelValue b)
    {
        return question switch
        {
            ILOpCode.Ceq => Ask("eq", a, b),
            ILOpCode.Clt => Ask("lt", a, b),
            ILOpCode.Cgt => Ask("lt", b, a),
            // These are also true when one of the two is not a number. So "not greater" is asked with them, and never as "not less" the other way around.
            ILOpCode.Clt_un => _values.Or(Ask("lt", a, b), Ask("unordered", a, b)),
            _ => _values.Or(Ask("lt", b, a), Ask("unordered", a, b)),
        };

        ModelValue Ask(string function, ModelValue x, ModelValue y) => _values.Calculate(RealFunction.Of(a.Type, function), x, y);
    }

    private ModelValue Calculate(ModelType type, string name, CilInstruction instruction, params ModelValue[] arguments)
    {
        RealFunction function = RealFunction.Of(type, name);
        return arguments.Select(static a => a.Type).SequenceEqual(function.Arguments) ? _values.Calculate(function, arguments) : throw Refuse("a value of another type than its place", instruction);
    }

    private void CalculateReal(ILOpCode operation, CodeState state, CilInstruction instruction)
    {
        ModelValue b = Pop(state, instruction);
        if (operation == ILOpCode.Neg)
        {
            Push(state, _values.Calculate(RealFunction.Of(b.Type, "neg"), b));
            return;
        }
        ModelValue a = Pop(state, instruction);
        if (a.Type != b.Type) throw Refuse("arithmetic with numbers of two sizes", instruction);
        Push(state, _values.Calculate(RealFunction.Of(a.Type, operation switch
        {
            ILOpCode.Add => "add",
            ILOpCode.Sub => "sub",
            ILOpCode.Mul => "mul",
            ILOpCode.Div => "div",
            _ => "rem",
        }), a, b));
    }

    /// <summary>What <c>conv.r4</c>, <c>conv.r8</c> and <c>conv.r.un</c> make of a number.</summary>
    private ModelValue ToReal(ModelValue number, CilInstruction instruction)
    {
        bool isUnsigned = instruction.Operation == ILOpCode.Conv_r_un;
        // There is no instruction that makes a float of a number without a sign. Compilers write two, conv.r.un and conv.r4, and .NET takes them as one: it rounds once, not first to a double and then again.
        bool isShort = instruction.Operation == ILOpCode.Conv_r4;
        if (isUnsigned && _blocks.Following(instruction.Offset) is ({ Operation: ILOpCode.Conv_r4 }, var isEntered))
        {
            // It does so even where another way leads to the second one. No compiler writes that.
            if (isEntered) throw Refuse("a jump into a conversion to a float", instruction);
            isShort = true;
        }
        ModelType to = isShort ? ModelType.Single : ModelType.Double;
        if (number.Type.IsFloating && !isUnsigned) return number.Type == to ? number : _values.Calculate(RealFunction.Of(to, isShort ? "ofDouble" : "ofSingle"), number);
        if (!number.Type.IsBits || number.Type.Width > 64) throw Refuse("arithmetic with objects", instruction);
        return _values.Calculate(RealFunction.Of(to, isUnsigned ? "ofUInt64" : "ofInt64"), _values.Resize(number, 64, !isUnsigned));
    }

    /// <summary>A <c>double</c> or <c>float</c> that stands in the code or in the bytes of the file. C# writes none with the bits that <c>Math.Pow</c> tells from other ones.</summary>
    private ModelValue NumberInCode(ModelType type, ulong bits, CilInstruction? instruction)
        => IsSignalling(type, bits) ? throw Refuse("a constant that is a signalling NaN", instruction) : _values.Real(type, bits);

    private static bool IsSignalling(ModelType type, ulong bits) => double.IsNaN(NumberOf(type, bits)) && (bits & (type == ModelType.Double ? 0x0008000000000000UL : 0x00400000)) == 0;

    private static bool MayBeNoNumber(ModelType type, ModelValue bits) => !bits.IsLiteral || double.IsNaN(NumberOf(type, (ulong)bits.Literal));

    /// <summary>The number with these bits. A <c>float</c> is a <c>double</c> with the same value.</summary>
    public static double NumberOf(ModelType type, ulong bits) => type == ModelType.Double ? BitConverter.UInt64BitsToDouble(bits) : BitConverter.UInt32BitsToSingle((uint)bits);

    /// <summary>The operands of <c>Math.Max</c> and <c>Math.Min</c> where the code of one of the two does something.</summary>
    private readonly List<ModelValue> _besideEffects = [];

    /// <summary>The operands of each such call that a way comes to. On another way, one of them can always fail.</summary>
    private readonly List<(int Offset, ModelValue[] Operands)> _compared = [];

    private const string LeavesOut = "Math.Min or Math.Max with NaN and an operand that has an effect";

    private bool _hasPower, _makesOfBits;

    /// <summary>Refuses a method in which .NET may leave out an operand of <c>Math.Max</c> or <c>Math.Min</c> with all that it does.</summary>
    /// <returns>What a caller has to look at again, with what it hands over. Null when there is nothing.</returns>
    private OperandsLeftOut? RequireAllOperands(ModelValue?[] inputs)
    {
        List<StepPlace> places = [.. EveryPlace(_root)];
        CallStep[] calls = [.. places.Select(static p => p.Step).OfType<CallStep>()];
        MethodModel[] called = [.. calls.Select(static c => c.Method).OfType<CilMethod>().Where(m => !m.Equals(_method)).Distinct().Select(m => _models(m))];
        // The bits of a constant are looked at while .NET compiles, and there Math.Pow can give another result for them than at run time.
        _hasPower |= called.Any(static m => m.HasPower);
        _makesOfBits |= called.Any(static m => m.MakesOfBits);
        if (_hasPower && _makesOfBits) throw Refuse("Math.Pow in a method that makes a number of bits, which may stand for no number");
        foreach (CilInstruction call in _ended.SelectMany(end => _blocks.WhileOnStack(end.Key, end.Value, i => CilStack.Of(_assembly, i)).Where(static c => c.Lowest > c.Depth - 2).Select(static c => c.Instruction)))
            _besideEffects.AddRange(_compared.Where(c => c.Offset == call.Offset).SelectMany(static c => c.Operands));
        if (_besideEffects.Count == 0 && called.All(static m => m.LeftOut is null)) return null;
        var leftOut = new OperandsLeftOut(_besideEffects, SourcesOf(places), calls);
        var own = new OperandsLeftOut.Followed(_method, [.. inputs.OfType<ModelValue>()], _root, leftOut);
        if (OperandsLeftOut.MayHappen(own, Called)) throw Refuse(LeavesOut);
        return leftOut;

        OperandsLeftOut.Followed Called(CilMethod method) => method.Equals(_method) ? own : _models(method) is var model ? new(method, model.Parameters, model.Root, model.LeftOut) : own;
    }

    // ---- decimal --------------------------------------------------------------------------

    private static bool IsDecimal(CilMethod method) => method.TypeName == "System.Decimal" && method.Assembly.Name == "System.Private.CoreLib";

    private static UInt128 BitsOf(decimal number)
    {
        int[] parts = decimal.GetBits(number);
        return new UInt128(((ulong)(uint)parts[3] << 32) | (uint)parts[2], ((ulong)(uint)parts[1] << 32) | (uint)parts[0]);
    }

    private bool NewDecimal(CilMethod constructor, CilInstruction instruction, CodeState state)
    {
        if (constructor.Signature.ParameterTypes is [var only])
        {
            Push(state, ToDecimal(Pop(state, instruction), only, instruction));
            return true;
        }
        var parts = new ModelValue[constructor.Signature.ParameterTypes.Length];
        for (int i = parts.Length - 1; i >= 0; i--) parts[i] = PopNumber(state, instruction);
        // So the compiler writes a constant: the digits in three parts, the sign, and the scale.
        if (parts.Length != 5 || !parts.All(static p => p.IsLiteral) || parts[4].Literal > 28) throw Refuse($"the method {constructor.Display}", instruction);
        Push(state, _values.Real(ModelType.Decimal, BitsOf(new decimal((int)parts[0].Literal, (int)parts[1].Literal, (int)parts[2].Literal, parts[3].Literal != 0, (byte)parts[4].Literal))));
        return true;
    }

    private ModelValue ToDecimal(ModelValue number, CilType from, CilInstruction instruction)
    {
        if (!number.Type.IsBits || from.Kind != CilTypeKind.Primitive || from.Primitive is not (>= PrimitiveTypeCode.Char and <= PrimitiveTypeCode.UInt64)) throw Refuse($"the conversion of {from.Text} to decimal", instruction);
        ModelValue whole = _values.Resize(number, 64, IsSigned(from));
        bool isUnsigned = from.Is(PrimitiveTypeCode.UInt64);
        if (whole.IsLiteral) return _values.Real(ModelType.Decimal, BitsOf(isUnsigned ? new decimal((ulong)whole.Literal) : new decimal((long)whole.Literal)));
        return _values.Calculate(RealFunction.Of(ModelType.Decimal, isUnsigned ? "ofUInt64" : "ofInt64"), whole);
    }

    /// <summary>A call of a method that is a calculation with <c>double</c>, <c>float</c> or <c>decimal</c>. Null when it is anything else.</summary>
    private bool? CallOfReals(CilMethod callee, CilInstruction instruction, CodeState state, ref StepPlace? place)
    {
        bool isOfDecimal = IsDecimal(callee);
        if (!callee.IsStatic || (!isOfDecimal && (callee.TypeName is not ("System.Math" or "System.MathF" or "System.Double" or "System.Single") || callee.Assembly.Name != "System.Private.CoreLib"))) return null;
        CilType[] types = [.. callee.Signature.ParameterTypes];
        if (isOfDecimal && callee.Name == "op_Implicit" && types[0].Kind == CilTypeKind.Primitive)
        {
            Push(state, ToDecimal(Pop(state, instruction), types[0], instruction));
            return true;
        }
        if (types.Length == 0 || TypeOrNull(types[0]) is not { Kind: ModelTypeKind.Real } type) return isOfDecimal ? throw Refuse($"the method {callee.Display}", instruction) : null;
        if (type.IsFloating && types.Length == 1 && callee.Name is "IsNaN" or "IsFinite" or "IsInfinity" or "IsPositiveInfinity" or "IsNegativeInfinity" or "IsInteger")
        {
            ModelValue asks = Pop(state, instruction);
            Push(state, _values.FromBool(callee.Name switch
            {
                "IsNaN" => Calculate(type, "unordered", instruction, asks, asks),
                "IsFinite" => Calculate(type, "isFinite", instruction, asks),
                "IsInteger" => _values.And(Calculate(type, "isFinite", instruction, asks), Calculate(type, "eq", instruction, asks, Calculate(type, "truncate", instruction, asks))),
                "IsInfinity" => _values.Not(_values.Or(Calculate(type, "isFinite", instruction, asks), Calculate(type, "unordered", instruction, asks, asks))),
                _ => Calculate(type, "eq", instruction, asks, _values.Real(type, Infinity(callee.Name == "IsNegativeInfinity"))),
            }));
            return true;
        }
        bool isPair = types.Length == 2 && TypeOrNull(types[1]) == type;
        if (type.IsFloating && isPair && callee.Name is "op_LessThanOrEqual" or "op_GreaterThanOrEqual")
        {
            // Both are false when one of the two is not a number: what the compiler writes for a <= b asks whether a > b does not hold, with the comparison that is true there.
            ModelValue right = Pop(state, instruction);
            ModelValue left = Pop(state, instruction);
            if (left.Type != type || right.Type != type) throw Refuse("a value of another type than its place", instruction);
            Push(state, _values.FromBool(_values.Not(CompareReals(callee.Name == "op_LessThanOrEqual" ? ILOpCode.Cgt_un : ILOpCode.Clt_un, left, right))));
            return true;
        }
        (string Name, bool Turned, bool Negated)? asked = (callee.Name, types.Length) switch
        {
            ("op_Addition" or "Add", 2) when isPair => ("add", false, false),
            ("op_Subtraction" or "Subtract", 2) when isPair => ("sub", false, false),
            ("op_Multiply" or "Multiply", 2) when isPair => ("mul", false, false),
            ("op_Division" or "Divide", 2) when isPair => ("div", false, false),
            ("op_Modulus" or "Remainder", 2) when isPair => ("rem", false, false),
            ("op_UnaryNegation" or "Negate", 1) => ("neg", false, false),
            ("op_Equality" or "Equals", 2) when isPair => ("eq", false, false),
            ("op_Inequality", 2) when isPair => ("eq", false, true),
            ("op_LessThan", 2) when isPair => ("lt", false, false),
            ("op_GreaterThan", 2) when isPair => ("lt", true, false),
            // A decimal is always a number. Those of a double and a float are above.
            ("op_LessThanOrEqual", 2) when isPair && isOfDecimal => ("lt", true, true),
            ("op_GreaterThanOrEqual", 2) when isPair && isOfDecimal => ("lt", false, true),
            ("op_Explicit" or "ToInt32", 1) when callee.Signature.ReturnType.Is(PrimitiveTypeCode.Int32) => ("toInt32", false, false),
            ("op_Explicit" or "ToInt64", 1) when callee.Signature.ReturnType.Is(PrimitiveTypeCode.Int64) => ("toInt64", false, false),
            ("Abs", 1) => ("abs", false, false),
            ("Sqrt", 1) => ("sqrt", false, false),
            ("Floor", 1) => ("floor", false, false),
            ("Ceiling", 1) => ("ceiling", false, false),
            ("Truncate", 1) => ("truncate", false, false),
            ("Round", 1) => ("round", false, false),
            ("Round", 2) when types[1].Is(PrimitiveTypeCode.Int32) => ("roundTo", false, false),
            ("Exp", 1) => ("exp", false, false),
            ("Log", 1) => ("log", false, false),
            ("Log10", 1) => ("log10", false, false),
            ("Pow", 2) when isPair => ("pow", false, false),
            ("Sin" or "Cos" or "Tan" or "Asin" or "Acos" or "Atan" or "Sinh" or "Cosh" or "Tanh" or "Cbrt" or "Log2", 1) when type.IsFloating => (callee.Name.ToLowerInvariant(), false, false),
            ("Atan2", 2) when isPair => ("atan2", false, false),
            ("Max" or "Min", 2) when isPair => (callee.Name == "Max" ? "max" : "min", false, false),
            _ => null,
        };
        if (asked is null && RoundWithMode(callee, type, types, instruction, state, ref place) is { } withMode) return withMode;
        // What is not in this list has code of its own, such as Clamp, or is refused where that is read. The fields of a decimal have no model, so its methods have none either.
        if (asked is not var (name, turned, negated)) return isOfDecimal ? throw Refuse($"the method {callee.Display}", instruction) : null;

        if (type == ModelType.Decimal && name is "max" or "min")
        {
            // For two equal numbers, which may have two scales, the larger is the first and the smaller is the second.
            ModelValue second = Pop(state, instruction);
            ModelValue first = Pop(state, instruction);
            ModelValue isLess = Calculate(type, "lt", instruction, first, second);
            Push(state, name == "max" ? _values.Select(isLess, second, first) : _values.Select(isLess, first, second));
            return true;
        }
        RealFunction function = RealFunction.Of(type, name);
        var arguments = new ModelValue[types.Length];
        if (type.IsFloating && name is "min" or "max" && state.Stack.Count >= 2)
        {
            ModelValue[] operands = [.. state.Stack.TakeLast(2)];
            if (state.HasEffectOfTheOneBelow) _besideEffects.Add(operands[1]);
            if (state.HasEffectSinceTheOneBelow) _besideEffects.Add(operands[0]);
            _compared.Add((instruction.Offset, operands));
        }
        for (int i = arguments.Length - 1; i >= 0; i--) arguments[i] = Pop(state, instruction);
        if (turned) Array.Reverse(arguments);
        _hasPower |= type.IsFloating && name == "pow";
        if (!arguments.Select(static a => a.Type).SequenceEqual(function.Arguments)) throw Refuse("a value of another type than its place", instruction);
        if (!function.CanFail)
        {
            ModelValue result = _values.Calculate(function, arguments);
            Push(state, result.Type == ModelType.Bool ? _values.FromBool(negated ? _values.Not(result) : result) : result);
            return true;
        }
        if (place is null) return false;
        RequireNothingCaught(OfCalculations, instruction);
        ModelValue given = _values.Variable(function.Result, null);
        StepPlace rest = place.Below();
        place.Step = new CallStep(null, arguments, given, rest) { Function = function };
        place = rest;
        Push(state, given);
        return true;

        UInt128 Infinity(bool isNegative) => type == ModelType.Double ? BitConverter.DoubleToUInt64Bits(isNegative ? double.NegativeInfinity : double.PositiveInfinity)
            : BitConverter.SingleToUInt32Bits(isNegative ? float.NegativeInfinity : float.PositiveInfinity);

        static ModelType? TypeOrNull(CilType type)
        {
            try
            {
                return CodeTypes.Of(type);
            }
            catch (NotModeledException)
            {
                return null;
            }
        }
    }
}
