// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Collections.Immutable;
using System.Globalization;
using System.Linq;
using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <summary>
/// Instructions of x86 for vectors. Each is written as its manual says it, and was run beside a processor that has it. An instruction that no such run has seen has no meaning here. Where the code does not say a number that
/// has to stand in the instruction, .NET takes a longer way, and there is no meaning either.
/// </summary>
internal sealed partial class MemoryTranslator
{
    /// <summary>The numbers in a vector, which may be real ones.</summary>
    /// <param name="Blocks">How many blocks of 64 bits the vector has.</param>
    /// <param name="Width">How many bits each number has.</param>
    /// <param name="IsSigned">Whether whole numbers have a sign.</param>
    /// <param name="IsReal">Whether they are <c>float</c> or <c>double</c>.</param>
    private readonly record struct Shape(int Blocks, int Width, bool IsSigned, bool IsReal)
    {
        public int InBlock => 64 / Width;

        public int Count => Blocks * InBlock;

        /// <summary>How many of them stand in 128 bits.</summary>
        public int InPart => 2 * InBlock;

        public Lane Lane => new(Width, IsSigned);

        public ModelType Real => Width == 64 ? ModelType.Double : ModelType.Single;
    }

    /// <summary>What an instruction does where the processor has it.</summary>
    private delegate void InstructionMeaning(MemoryTranslator t, MemoryCall call, MemoryState state);

    /// <summary>The groups of instructions that runs beside a processor have seen.</summary>
    private static readonly ImmutableHashSet<string> s_compared =
        ["Sse", "Sse2", "Sse3", "Ssse3", "Sse41", "Sse42", "Avx", "Avx2", "Avx512F", "Avx512BW", "Avx512CD", "Avx512DQ", "Aes", "Pclmulqdq", "Fma", "Bmi1"];

    private static (int Width, bool IsSigned, bool IsReal)? ElementKindOf(CilType? type)
        => LaneOf(type) is { } whole ? (whole.Width, whole.IsSigned, false)
            : type is { Kind: CilTypeKind.Primitive, Primitive: PrimitiveTypeCode.Single } ? (32, true, true)
            : type is { Kind: CilTypeKind.Primitive, Primitive: PrimitiveTypeCode.Double } ? (64, true, true) : null;

    private static Shape? ShapeOf(CilType type)
        => type.Kind != CilTypeKind.Generic || type.Arguments.Length != 1 || ElementKindOf(type.Arguments[0]) is not { } number ? null
            : type.Element!.Text == LongVectors + "`1" ? new Shape(MemoryLayout.BytesOfVector / 8, number.Width, number.IsSigned, number.IsReal)
            : type.Text.StartsWith(Vectors, StringComparison.Ordinal) && int.TryParse(type.Text.AsSpan(Vectors.Length, 3).TrimEnd('<'), NumberStyles.None, CultureInfo.InvariantCulture, out int bits)
                ? new Shape(bits / 64, number.Width, number.IsSigned, number.IsReal) : null;

    private static Meaning? MeaningOfVectorInstruction(CilMethod called, string group, int count)
    {
        string[] names = group.Split('.');
        if (!s_compared.Contains(names[0]) || names.Any(static n => n is "V256" or "V512")) return null;
        // Whether whole lanes of the mask count or each of their bytes is not the same in each version of .NET.
        if (called.Name == "BlendVariable" && names.Contains("VL")) return null;
        CilType[] given = [.. called.Signature.ParameterTypes];
        if (MeaningOfMove(called, given) is { } move) return move;
        InstructionMeaning? what = WithVectors(called, names[0], given, count);
        return what is null ? null : (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) =>
        {
            if (t.AskForInstructions(c, s, ref at)) what(t, c, s);
        };
    }

    private static InstructionMeaning? WithVectors(CilMethod called, string group, CilType[] given, int count)
    {
        string name = called.Name;
        CilType gives = called.Signature.ReturnType;
        if (group == "Bmi1") return name == "BitFieldExtract" ? BitField : null;
        // The order in which threads see what others write, and hints for the processor.
        if (count == 0) return name is "StoreFence" or "LoadFence" or "MemoryFence" or "Pause" ? static (t, _, _) => t._conditions.Add(ConditionKind.OneThread) : null;
        if (group == "Sse" && name.StartsWith("Prefetch", StringComparison.Ordinal)) return static (_, _, _) => { };
        Shape?[] shapes = [.. given.Select(ShapeOf)];
        Shape? made = ShapeOf(gives);
        if (made is { } from && shapes[0] is null) return ElementKindOf(given[0]) is { } one && !given[0].IsPlace && count == 1 && name.StartsWith("ConvertScalarToVector128", StringComparison.Ordinal) && one.Width == from.Width ? ScalarAlone : null;
        if (shapes[0] is not { } a) return null;
        int vectors = shapes.TakeWhile(s => s == a).Count();
        if (made is not { } to) return ToNumber(name, a, gives, count, vectors);
        InstructionMeaning? known = group switch
        {
            "Aes" => OfAes(name),
            "Pclmulqdq" => name == "CarrylessMultiply" ? CarrylessMultiply : null,
            "Fma" => a.IsReal && vectors == 3 && count == 3 ? Fused(name, a) : null,
            "Avx512CD" => name switch
            {
                "LeadingZeroCount" => (t, c, s) => t.PushLanesFrom(c, s, numbers => i => t._values.Resize(t._values.Calculate(RealFunction.OfBits("leadingZeros", a.Width), numbers[i]), a.Width, signed: false)),
                // Each lane has a bit for each one before it that is the same.
                "DetectConflicts" => (t, c, s) => t.PushLanesFrom(c, s, numbers => i => Enumerable.Range(0, i)
                    .Select(j => t._values.Select(t._values.Equal(numbers[i], numbers[j]), t._values.Literal(a.Width, UInt128.One << j), t._values.Literal(a.Width, 0))).Aggregate(t._values.Literal(a.Width, 0), t.Or)),
                _ => null,
            },
            _ => null,
        };
        if (known is not null || group is "Aes" or "Pclmulqdq" or "Fma" or "Avx512CD") return known;
        if (to == a && vectors == count)
        {
            if (count == 2 && OfTwoVectors(name, a) is { } two) return (t, c, s) => t.PushBlocks(c, s, two);
            if (count == 2 && a.IsReal && OfTwoReals(name, a) is { } reals) return reals;
            if (count == 1 && a.IsReal && OfOneReal(name) is { } function) return (t, c, s) => t.PushReals(c, s, i => t._values.Calculate(RealFunction.Of(a.Real, function), t.RealIn(c, 0, i)));
            if (count == 2 && a.IsReal && name.StartsWith("CompareScalar", StringComparison.Ordinal)) return OnlyFirst("Compare" + name["CompareScalar".Length..], a);
            if (count == 3 && a.IsReal && name.StartsWith("Fused", StringComparison.Ordinal)) return Fused(name["Fused".Length..], a);
            // The first number of the second vector, and the others of the first.
            if (count == 2 && a.IsReal && name.EndsWith("Scalar", StringComparison.Ordinal) && OnlyFirst(name[..^"Scalar".Length], a) is { } only) return only;
            if (count == 1 && a.IsReal && name.EndsWith("Scalar", StringComparison.Ordinal) && OfOneReal(name[..^"Scalar".Length]) is { } first)
                return (t, c, s) => t.PushFirst(c, s, a, t.BitsNow(t._values.Calculate(RealFunction.Of(a.Real, first), t.RealIn(c, 0, 0)), s));
        }
        // The first number is made of another one, and the others are those of the first vector.
        if (to == a && a.IsReal && count == 2 && name.StartsWith("ConvertScalarToVector128", StringComparison.Ordinal))
        {
            if (ElementKindOf(given[1]) is { IsReal: false } whole && !given[1].IsPlace)
                return (t, c, s) => t.PushFirst(c, s, a, t.BitsNow(t._values.Calculate(RealFunction.Of(a.Real, whole.Width == 64 && !whole.IsSigned ? "ofUInt64" : "ofInt64"), t._values.Resize(t.NumberIn(c, 1), 64, whole.IsSigned)), s));
            if (shapes[1] is { IsReal: true } other && other.Width != a.Width)
                return (t, c, s) => t.PushFirst(c, s, a, t.BitsNow(t._values.Calculate(RealFunction.Of(a.Real, other.Width == 64 ? "ofDouble" : "ofSingle"), t.RealIn(c, 1, 0)), s));
        }
        // 32 questions. The upper 16 are the lower ones once more, and differ only in when the processor notes that there was no number.
        if (to == a && a.IsReal && vectors == 2 && count == 3 && name is "Compare" or "CompareScalar" && given[2].Text == "System.Runtime.Intrinsics.X86.FloatComparisonMode")
            return (t, c, s) =>
            {
                int mode = t.ConstantIn(c, 2) & 31;
                if (name == "Compare") t.PushLanes(c, s, i => Compared(i));
                else t.PushFirst(c, s, a, Compared(0));

                ModelValue Compared(int i)
                {
                    (ModelValue x, ModelValue y) = (t.RealIn(c, 0, i), t.RealIn(c, 1, i));
                    ModelValue less = t.Real("lt", x, y), same = t.Real("eq", x, y), none = t.Real("unordered", x, y), known = t._values.Not(none);
                    ModelValue so = (mode & 7) switch { 0 => same, 1 => less, 2 => t._values.Or(less, same), 3 => none, 4 => t._values.Not(same), 5 => t._values.Not(less), 6 => t._values.Not(t._values.Or(less, same)), _ => known };
                    // From 8 on the answer is the other one where there is no number. Where that is the question itself, it is always no or always yes.
                    if ((mode & 8) != 0) so = (mode & 7) switch { 3 => t._values.False, 7 => t._values.True, 0 or 1 or 2 => t._values.Or(none, (mode & 7) == 0 ? same : (mode & 7) == 1 ? less : t._values.Or(less, same)), _ => t._values.And(known, so) };
                    return t._values.Select(so, t._values.Literal(a.Width, UInt128.MaxValue), t._values.Literal(a.Width, 0));
                }
            };
        return OfOrder(name, group, a, to, shapes, given, count, vectors) ?? OfShift(name, a, to, shapes, given, count) ?? OfWidth(name, a, to, count, vectors) ?? OfSums(name, a, to, count, vectors);
    }

    // ---- lane by lane ---------------------------------------------------------------------

    /// <summary>What is done with two vectors block by block. For real numbers only what does not look at the numbers.</summary>
    private static BlockMeaning? OfTwoVectors(string name, Shape of)
    {
        switch (name)
        {
            case "And": return OfTwo("BitwiseAnd", of.Lane);
            case "Or": return OfTwo("BitwiseOr", of.Lane);
            case "Xor": return OfTwo("Xor", of.Lane);
            // Here the first one is turned round, and with the vectors of all processors it is the second.
            case "AndNot": return static (t, _, a, b) => t._values.Binary(ModelOperation.And, t._values.Unary(ModelOperation.Complement, a), b);
        }
        if (of.IsReal) return null;
        switch (name)
        {
            case "Add" or "Subtract" or "Min" or "Max": return OfTwo(name, of.Lane);
            case "MultiplyLow": return OfTwo("Multiply", of.Lane);
            case "CompareEqual": return OfTwo("Equals", of.Lane);
            case "CompareNotEqual": return static (t, lane, a, b) => t._values.Unary(ModelOperation.Complement, t.Each("eq", lane, a, b));
            case "CompareGreaterThan" or "CompareGreaterThanOrEqual" or "CompareLessThan" or "CompareLessThanOrEqual": return OfTwo(name["Compare".Length..], of.Lane);
            case "AddSaturate" when !of.IsSigned: return OfTwo(name, of.Lane);
            case "SubtractSaturate" when !of.IsSigned:
                return static (t, lane, a, b) => t._values.Binary(ModelOperation.And, t.Each("sub", lane, a, b), t._values.Unary(ModelOperation.Complement, t.Each("ult", lane, a, b)));
            case "AddSaturate" or "SubtractSaturate":
                return (t, lane, a, b) =>
                {
                    ModelValue result = t.Each(name == "AddSaturate" ? "add" : "sub", lane, a, b), zero = t._values.Literal(64, 0);
                    // A sum of two numbers with the same sign has that sign, and so has a difference of two with different ones.
                    ModelValue signs = t._values.Binary(ModelOperation.Xor, a, b);
                    if (name == "AddSaturate") signs = t._values.Unary(ModelOperation.Complement, signs);
                    ModelValue isWrong = t.Each("slt", lane, t._values.Binary(ModelOperation.And, signs, t._values.Binary(ModelOperation.Xor, a, result)), zero);
                    ModelValue nearest = t._values.Binary(ModelOperation.Xor, t.Each("slt", lane, a, zero), t.Everywhere(t._values.Literal(lane.Width, (UInt128.One << lane.Width - 1) - 1)));
                    return t.Choose(isWrong, nearest, result);
                };
            // Half of the sum, and up where it is odd.
            case "Average":
                return static (t, lane, a, b) => t.Each("sub", lane, t.Or(a, b), t.Shifted("ushr", lane, t._values.Binary(ModelOperation.Xor, a, b), t._values.Literal(32, 1)));
            case "Sign":
                return static (t, lane, a, b) =>
                {
                    ModelValue zero = t._values.Literal(64, 0);
                    ModelValue with = t.Choose(t.Each("slt", lane, b, zero), t.Each("sub", lane, zero, a), a);
                    return t._values.Binary(ModelOperation.And, with, t._values.Unary(ModelOperation.Complement, t.Each("eq", lane, b, zero)));
                };
            case "MultiplyHigh" when of.Width == 16: return static (t, lane, a, b) => t.HighProducts(lane, a, b, isRounded: false);
            case "MultiplyHighRoundScale" when of.Width == 16: return static (t, lane, a, b) => t.HighProducts(lane, a, b, isRounded: true);
            default: return null;
        }
    }

    /// <summary>The upper halves of the products of 16 bits. The rounded ones have a bit more of the product, and the nearest number.</summary>
    private ModelValue HighProducts(Lane lane, ModelValue a, ModelValue b, bool isRounded)
    {
        var wide = new Lane(32, lane.IsSigned);
        return Joined(Half(0), Half(32), 16);

        ModelValue Half(int from)
        {
            ModelValue product = Each("mul", wide, Spread(a, lane, from), Spread(b, lane, from));
            if (!isRounded) return Shifted("ushr", wide, product, _values.Literal(32, 16));
            return Shifted("ushr", wide, Each("add", wide, product, Everywhere(_values.Literal(32, 0x4000))), _values.Literal(32, 15));
        }
    }

    private static string? OfOneReal(string name) => name switch
    {
        "Sqrt" => "sqrt",
        "Floor" or "RoundToNegativeInfinity" => "floor",
        "Ceiling" or "RoundToPositiveInfinity" => "ceiling",
        "RoundToZero" => "truncate",
        // A process of .NET has the way of rounding that each thread begins with.
        "RoundToNearestInteger" or "RoundCurrentDirection" => "round",
        _ => null,
    };

    private static string? OfTwoReals(string name) => name switch { "Add" => "add", "Subtract" => "sub", "Multiply" => "mul", "Divide" => "div", _ => null };

    private static InstructionMeaning? OfTwoReals(string name, Shape of)
    {
        if (OfTwoReals(name) is { } function) return (t, c, s) => t.PushReals(c, s, i => t._values.Calculate(RealFunction.Of(of.Real, function), t.RealIn(c, 0, i), t.RealIn(c, 1, i)));
        if (name is "AddSubtract") return (t, c, s) => t.PushReals(c, s, i => t._values.Calculate(RealFunction.Of(of.Real, i % 2 == 0 ? "sub" : "add"), t.RealIn(c, 0, i), t.RealIn(c, 1, i)));
        if (QuestionOf(name, of) is { } question)
            return (t, c, s) =>
            {
                ModelValue[] a = [.. t.LanesIn(c, 0)], b = [.. t.LanesIn(c, 1)];
                t.PushLanes(c, s, i => question(t, a[i], b[i]));
            };
        return null;
    }

    /// <summary>A comparison of two real numbers, or the less or greater of them, each given and made as bits.</summary>
    private static Func<MemoryTranslator, ModelValue, ModelValue, ModelValue>? QuestionOf(string name, Shape of)
    {
        ModelType real = of.Real;
        // Where they are equal or one is no number, it is the second one, bit for bit.
        if (name is "Min") return (t, a, b) => t._values.Select(Calculated(t, "lt", a, b), a, b);
        if (name is "Max") return (t, a, b) => t._values.Select(Calculated(t, "lt", b, a), a, b);
        Func<MemoryTranslator, ModelValue, ModelValue, ModelValue>? so = name switch
        {
            "CompareEqual" => (t, a, b) => Calculated(t, "eq", a, b),
            "CompareNotEqual" => (t, a, b) => t._values.Not(Calculated(t, "eq", a, b)),
            "CompareLessThan" => (t, a, b) => Calculated(t, "lt", a, b),
            "CompareGreaterThan" => (t, a, b) => Calculated(t, "lt", b, a),
            "CompareLessThanOrEqual" => (t, a, b) => t._values.Or(Calculated(t, "lt", a, b), Calculated(t, "eq", a, b)),
            "CompareGreaterThanOrEqual" => (t, a, b) => t._values.Or(Calculated(t, "lt", b, a), Calculated(t, "eq", a, b)),
            "CompareNotLessThan" => (t, a, b) => t._values.Not(Calculated(t, "lt", a, b)),
            "CompareNotGreaterThan" => (t, a, b) => t._values.Not(Calculated(t, "lt", b, a)),
            "CompareNotLessThanOrEqual" => (t, a, b) => t._values.Not(t._values.Or(Calculated(t, "lt", a, b), Calculated(t, "eq", a, b))),
            "CompareNotGreaterThanOrEqual" => (t, a, b) => t._values.Not(t._values.Or(Calculated(t, "lt", b, a), Calculated(t, "eq", a, b))),
            "CompareOrdered" => (t, a, b) => t._values.Not(Calculated(t, "unordered", a, b)),
            "CompareUnordered" => (t, a, b) => Calculated(t, "unordered", a, b),
            _ => null,
        };
        return so is null ? null : (t, a, b) => t._values.Select(so(t, a, b), t._values.Literal(of.Width, UInt128.MaxValue), t._values.Literal(of.Width, 0));

        ModelValue Calculated(MemoryTranslator t, string function, ModelValue a, ModelValue b) => t._values.Calculate(RealFunction.Of(real, function), t.RealOfBits(real, a), t.RealOfBits(real, b));
    }

    /// <summary>An instruction that calculates only with the first numbers. The others are those of the first vector.</summary>
    private static InstructionMeaning? OnlyFirst(string name, Shape of)
    {
        if (OfTwoReals(name) is { } function) return (t, c, s) => t.PushFirst(c, s, of, t.BitsNow(t._values.Calculate(RealFunction.Of(of.Real, function), t.RealIn(c, 0, 0), t.RealIn(c, 1, 0)), s));
        return QuestionOf(name, of) is { } question ? (t, c, s) => t.PushFirst(c, s, of, question(t, t.LanesIn(c, 0).First(), t.LanesIn(c, 1).First()))
            : OfOneReal(name) is { } one ? (t, c, s) => t.PushFirst(c, s, of, t.BitsNow(t._values.Calculate(RealFunction.Of(of.Real, one), t.RealIn(c, 1, 0)), s)) : null;
    }

    private static InstructionMeaning? Fused(string name, Shape of)
    {
        bool isScalar = name.EndsWith("Scalar", StringComparison.Ordinal);
        if (isScalar) name = name[..^"Scalar".Length];
        // Whether the product and the third number change their sign, in the lanes with an even number and in the others.
        (bool Product, bool Even, bool Odd)? signs = name switch
        {
            "MultiplyAdd" => (false, false, false),
            "MultiplyAddNegated" => (true, false, false),
            "MultiplySubtract" => (false, true, true),
            "MultiplySubtractNegated" => (true, true, true),
            "MultiplyAddSubtract" => (false, true, false),
            "MultiplySubtractAdd" => (false, false, true),
            _ => null,
        };
        if (signs is not { } change) return null;
        return (t, c, s) =>
        {
            if (isScalar) t.PushFirst(c, s, of, t.BitsNow(At(0), s));
            else t.PushReals(c, s, At);

            ModelValue At(int i) => t._values.Calculate(RealFunction.Of(of.Real, "fma"), Signed(change.Product, t.RealIn(c, 0, i)), t.RealIn(c, 1, i), Signed(i % 2 == 0 ? change.Even : change.Odd, t.RealIn(c, 2, i)));
            ModelValue Signed(bool isOther, ModelValue number) => isOther ? t._values.Calculate(RealFunction.Of(of.Real, "neg"), number) : number;
        };
    }

    // ---- where the lanes stand ------------------------------------------------------------

    private static InstructionMeaning? OfOrder(string name, string group, Shape a, Shape to, Shape?[] shapes, CilType[] given, int count, int vectors)
    {
        bool isSame = to == a;
        bool byConstant = count == vectors + 1 && given[^1].Is(PrimitiveTypeCode.Byte);
        switch (name)
        {
            case "UnpackLow" or "UnpackHigh" when count == 2 && vectors == 2 && isSame:
                return (t, c, s) =>
                {
                    ModelValue[] x = t.BlocksIn(c, 0), y = t.BlocksIn(c, 1);
                    int half = name == "UnpackLow" ? 0 : 1;
                    t.PushVector(c, s, i =>
                    {
                        ModelValue one = x[(i & ~1) + half], other = y[(i & ~1) + half];
                        if (a.Width == 64) return i % 2 == 0 ? one : other;
                        var plain = new Lane(a.Width, false);
                        return t.Or(t.Spread(one, plain, 32 * (i % 2)), t.Up(t.Spread(other, plain, 32 * (i % 2)), a.Width));
                    });
                };
            case "MoveHighToLow" when count == 2 && vectors == 2: return static (t, c, s) => t.PushVector(c, s, i => t.BlocksIn(c, 1 - i)[1]);
            case "MoveLowToHigh" when count == 2 && vectors == 2: return static (t, c, s) => t.PushVector(c, s, i => t.BlocksIn(c, i)[0]);
            case "MoveScalar" when count == 2 && vectors == 2: return (t, c, s) => t.PushFirst(c, s, a, t.LanesIn(c, 1).First());
            case "MoveScalar" when count == 1 && a.Width == 64: return static (t, c, s) => t.PushVector(c, s, i => i == 0 ? t.BlocksIn(c, 0)[0] : t._values.Literal(64, 0));
            case "MoveAndDuplicate" or "MoveLowAndDuplicate" or "DuplicateEvenIndexed" when count == 1 && isSame: return static (t, c, s) => t.PushLanesFrom(c, s, static numbers => i => numbers[i & ~1]);
            case "MoveHighAndDuplicate" or "DuplicateOddIndexed" when count == 1 && isSame: return static (t, c, s) => t.PushLanesFrom(c, s, static numbers => i => numbers[i | 1]);
            case "BroadcastScalarToVector128" or "BroadcastScalarToVector256" or "BroadcastScalarToVector512" when count == 1 && to with { Blocks = a.Blocks } == a:
                return static (t, c, s) =>
                {
                    ModelValue all = t.Everywhere(t.LanesIn(c, 0).First());
                    t.PushVector(c, s, _ => all);
                };
            case "BroadcastPairScalarToVector128" or "BroadcastPairScalarToVector256" or "BroadcastPairScalarToVector512" when count == 1 && a.Width == 32:
                return static (t, c, s) =>
                {
                    ModelValue pair = t.BlocksIn(c, 0)[0];
                    t.PushVector(c, s, _ => pair);
                };
            case "Permute4x64" when count == 2 && byConstant && a.Width == 64: return static (t, c, s) => t.PushChosen(c, s, 1, static (which, i) => (i & ~3) + (which >> (2 * (i & 3)) & 3));
            // The numbers in the vectors of all processors, and each 128 bits by themselves.
            case "Shuffle" when count == 2 && byConstant && a.Width == 32: return static (t, c, s) => t.PushChosen(c, s, 1, static (which, i) => (i & ~3) + (which >> (2 * (i & 3)) & 3));
            case "ShuffleLow" when count == 2 && byConstant && a.Width == 16: return static (t, c, s) => t.PushChosen(c, s, 1, static (which, i) => (i & 7) < 4 ? (i & ~3) + (which >> (2 * (i & 3)) & 3) : i);
            case "ShuffleHigh" when count == 2 && byConstant && a.Width == 16: return static (t, c, s) => t.PushChosen(c, s, 1, static (which, i) => (i & 7) >= 4 ? (i & ~3) + (which >> (2 * (i & 3)) & 3) : i);
            case "Permute" or "Permute4x32" when count == 2 && byConstant && a.IsReal && a.Width == 32: return static (t, c, s) => t.PushChosen(c, s, 1, static (which, i) => (i & ~3) + (which >> (2 * (i & 3)) & 3));
            case "Permute" or "Permute2x64" when count == 2 && byConstant && a.IsReal && a.Width == 64: return static (t, c, s) => t.PushChosen(c, s, 1, static (which, i) => (i & ~1) + (which >> i & 1));
            case "Shuffle" when count == 3 && byConstant && a is { IsReal: true, Width: 32 }:
                return (t, c, s) => t.PushChosen(c, s, 2, (which, i) => ((i & 3) < 2 ? 0 : a.Count) + (i & ~3) + (which >> (2 * (i & 3)) & 3));
            case "Shuffle" when count == 3 && byConstant && a is { IsReal: true, Width: 64 }:
                return (t, c, s) => t.PushChosen(c, s, 2, (which, i) => ((i & 1) == 0 ? 0 : a.Count) + (i & ~1) + (which >> i & 1));
            // Parts of 128 bits: the lower half of the result has some of the first vector, and the upper half some of the second.
            case "Shuffle4x128" or "Shuffle2x128" when count == 3 && byConstant && a.Blocks >= 4:
                return (t, c, s) =>
                {
                    int which = t.ConstantIn(c, 2), parts = a.Blocks / 2, bits = parts / 2;
                    ModelValue[] x = t.BlocksIn(c, 0), y = t.BlocksIn(c, 1);
                    t.PushVector(c, s, i => (i / 2 < parts / 2 ? x : y)[(2 * (which >> (bits * (i / 2)) & parts - 1)) + (i & 1)]);
                };
            case "Permute2x128" when count == 3 && byConstant && a.Blocks == 4:
                return static (t, c, s) =>
                {
                    int which = t.ConstantIn(c, 2);
                    ModelValue[] from = [.. t.BlocksIn(c, 0), .. t.BlocksIn(c, 1)];
                    t.PushVector(c, s, i =>
                    {
                        // Four bits say what each half is: one of the four halves that are given, or 0.
                        int half = which >> (i / 2 * 4) & 15;
                        return (half & 8) != 0 ? t._values.Literal(64, 0) : from[((half & 3) * 2) + (i % 2)];
                    });
                };
            case "Blend" when count == 3 && byConstant: return (t, c, s) => t.PushChosen(c, s, 2, (which, i) => (which >> (i & 7) & 1) != 0 ? a.Count + i : i);
            case "BlendVariable" when count == 3 && given.All(g => ShapeOf(g) is { } shape && shape.Blocks == a.Blocks && shape.Width == a.Width):
                return (t, c, s) =>
                {
                    // With whole numbers each byte of the mask counts by itself. The instructions of AVX-512 look at whole lanes.
                    var lane = new Lane(a.IsReal || group.StartsWith("Avx512", StringComparison.Ordinal) ? a.Width : 8, true);
                    ModelValue[] no = t.BlocksIn(c, 0), yes = t.BlocksIn(c, 1), mask = t.BlocksIn(c, 2);
                    t.PushVector(c, s, i => t.Choose(t.Each("slt", lane, mask[i], t._values.Literal(64, 0)), yes[i], no[i]));
                };
            case "ExtractVector128" or "ExtractVector256" when count == 2 && byConstant && to with { Blocks = a.Blocks } == a:
                return (t, c, s) =>
                {
                    int part = t.ConstantIn(c, 1) % (a.Blocks / to.Blocks);
                    ModelValue[] from = t.BlocksIn(c, 0);
                    t.PushVector(c, s, i => from[(part * to.Blocks) + i]);
                };
            case "InsertVector128" or "InsertVector256" when count == 3 && given[2].Is(PrimitiveTypeCode.Byte) && shapes[1] is { } inner && inner with { Blocks = a.Blocks } == a && isSame:
                return (t, c, s) =>
                {
                    int part = t.ConstantIn(c, 2) % (a.Blocks / inner.Blocks);
                    ModelValue[] from = t.BlocksIn(c, 0), other = t.BlocksIn(c, 1);
                    t.PushVector(c, s, i => i / inner.Blocks == part ? other[i % inner.Blocks] : from[i]);
                };
            case "Insert" when count == 3 && given[2].Is(PrimitiveTypeCode.Byte) && ElementKindOf(given[1]) is { IsReal: false }:
                return (t, c, s) =>
                {
                    int at = t.ConstantIn(c, 2) % a.Count;
                    ModelValue number = t._values.Resize(t.NumberIn(c, 1), a.Width, signed: false);
                    t.PushLanesFrom(c, s, numbers => i => i == at ? number : numbers[i]);
                };
            // The lower lanes of a vector that is the second one, and above it the first, from one of its lanes on.
            case "AlignRight32" or "AlignRight64" when count == 3 && byConstant:
                return (t, c, s) => t.PushChosen(c, s, 2, (which, i) => (i + (which & a.Count - 1) + a.Count) % (2 * a.Count));
            case "AlignRight" when count == 3 && byConstant:
                return static (t, c, s) =>
                {
                    int from = 8 * t.ConstantIn(c, 2);
                    ModelValue[] high = t.BlocksIn(c, 0), low = t.BlocksIn(c, 1);
                    t.PushVector(c, s, i => t.BitsAt([low[i & ~1], low[i | 1], high[i & ~1], high[i | 1]], from + (64 * (i & 1))));
                };
            case "TernaryLogic" when count == 4 && vectors == 3 && given[3].Is(PrimitiveTypeCode.Byte):
                return static (t, c, s) =>
                {
                    int which = t.ConstantIn(c, 3);
                    ModelValue[][] all = [t.BlocksIn(c, 0), t.BlocksIn(c, 1), t.BlocksIn(c, 2)];
                    t.PushVector(c, s, i => t.ByTable(which, [all[0][i], all[1][i], all[2][i]]));
                };
            case "Shuffle" when count == 2 && vectors == 2 && a.Width == 8:
                return static (t, c, s) =>
                {
                    // Each 128 bits by themselves. A number of 128 or more gives 0, and of the others the four lowest bits count.
                    ModelValue[] from = t.BlocksIn(c, 0), numbers = t.BlocksIn(c, 1);
                    ModelValue bits = t.Everywhere(t._values.Literal(8, 0x8f));
                    t.PushVector(c, s, i => t.Picked(from.AsSpan(i & ~1, 2), t._values.Binary(ModelOperation.And, numbers[i], bits)));
                };
        }
        if (!name.StartsWith("PermuteVar", StringComparison.Ordinal) || !isSame) return null;
        string[] sizes = name["PermuteVar".Length..].Split('x');
        // The lanes of two vectors, by numbers that stand between them.
        if (sizes is [var of, _, "2"] && count == 3 && shapes[2] == a && IsIndex(shapes[1]) && of == a.Count.ToString(CultureInfo.InvariantCulture))
            return (t, c, s) =>
            {
                ModelValue[] from = [.. t.BlocksIn(c, 0), .. t.BlocksIn(c, 2)], numbers = [.. t.LanesIn(c, 1)];
                t.PushLanes(c, s, i => t.LaneAt(from, a.Lane, t.LowestOf(numbers[i], 2 * a.Count)));
            };
        if (count != 2 || !IsIndex(shapes[1])) return null;
        if (sizes is [var all, _] && all == a.Count.ToString(CultureInfo.InvariantCulture) && name is not ("PermuteVar4x32" or "PermuteVar2x64"))
            return (t, c, s) =>
            {
                ModelValue[] from = t.BlocksIn(c, 0), numbers = [.. t.LanesIn(c, 1)];
                t.PushLanes(c, s, i => t.LaneAt(from, a.Lane, t.LowestOf(numbers[i], a.Count)));
            };
        if (!a.IsReal || name is not ("PermuteVar" or "PermuteVar4x32" or "PermuteVar2x64")) return null;
        // Each 128 bits by themselves. With 64 bits it is the second bit that counts.
        return (t, c, s) =>
        {
            ModelValue[] from = t.BlocksIn(c, 0), numbers = [.. t.LanesIn(c, 1)];
            t.PushLanes(c, s, i => t.LaneAt(from[(i / a.InPart * 2)..((i / a.InPart * 2) + 2)], a.Lane, t.LowestOf(a.Width == 64 ? t._values.Shift(ModelOperation.UnsignedShiftRight, numbers[i], t._values.Literal(32, 1)) : numbers[i], a.InPart)));
        };

        bool IsIndex(Shape? shape) => shape is { IsReal: false } index && index.Blocks == a.Blocks && index.Width == a.Width;
    }

    // ---- shifts ---------------------------------------------------------------------------

    private static InstructionMeaning? OfShift(string name, Shape a, Shape to, Shape?[] shapes, CilType[] given, int count)
    {
        if (to != a || count != 2 || a.IsReal) return null;
        string? function = name switch
        {
            "ShiftLeftLogical" or "ShiftLeftLogicalVariable" => "shl",
            "ShiftRightLogical" or "ShiftRightLogicalVariable" => "ushr",
            "ShiftRightArithmetic" or "ShiftRightArithmeticVariable" => "sshr",
            _ => null,
        };
        // Here a number that is too large moves all bits out. So each lane is 0, or its sign.
        if (function is not null && !name.EndsWith("Variable", StringComparison.Ordinal) && (given[1].Is(PrimitiveTypeCode.Byte) || shapes[1] is { Blocks: 2 }))
            return (t, c, s) =>
            {
                // The lowest 64 bits of a vector are one number.
                ModelValue by = shapes[1] is null ? t.NumberIn(c, 1) : t.BlocksIn(c, 1)[0], most = t._values.Literal(by.Type.Width, (ulong)(a.Width - 1));
                ModelValue isAbove = t.UnsignedLess(most, by), bits = t._values.Resize(by, 32, signed: false);
                ModelValue[] from = t.BlocksIn(c, 0);
                if (function == "sshr")
                {
                    bits = t._values.Select(isAbove, t._values.Literal(32, (ulong)(a.Width - 1)), bits);
                    t.PushVector(c, s, i => t.Shifted(function, a.Lane, from[i], bits));
                }
                else
                    t.PushVector(c, s, i => t._values.Select(isAbove, t._values.Literal(64, 0), t.Shifted(function, a.Lane, from[i], bits)));
            };
        if (function is not null && name.EndsWith("Variable", StringComparison.Ordinal) && shapes[1] is { IsReal: false } counts && counts.Width == a.Width && counts.Blocks == a.Blocks)
            return (t, c, s) =>
            {
                ModelValue[] from = [.. t.LanesIn(c, 0)], by = [.. t.LanesIn(c, 1)];
                ModelValue most = t._values.Literal(a.Width, (ulong)(a.Width - 1));
                t.PushLanes(c, s, i =>
                {
                    ModelValue isAbove = t.UnsignedLess(most, by[i]), bits = t._values.Resize(by[i], 32, signed: false);
                    return function == "sshr" ? t._values.Shift(ModelOperation.SignedShiftRight, from[i], t._values.Select(isAbove, t._values.Literal(32, (ulong)(a.Width - 1)), bits))
                        : t._values.Select(isAbove, t._values.Literal(a.Width, 0), t._values.Shift(function == "shl" ? ModelOperation.ShiftLeft : ModelOperation.UnsignedShiftRight, from[i], bits));
                });
            };
        switch (name)
        {
            case "RotateLeft" or "RotateRight" when given[1].Is(PrimitiveTypeCode.Byte) && a.Width >= 32:
                return (t, c, s) =>
                {
                    ModelValue by = t._values.Resize(t.NumberIn(c, 1), 32, signed: false), back = by.IsLiteral ? t._values.Literal(32, 0 - by.Literal) : t._values.Unary(ModelOperation.Negate, by);
                    (ModelValue left, ModelValue right) = name == "RotateLeft" ? (by, back) : (back, by);
                    ModelValue[] from = t.BlocksIn(c, 0);
                    t.PushVector(c, s, i => t.Or(t.Shifted("shl", a.Lane, from[i], left), t.Shifted("ushr", a.Lane, from[i], right)));
                };
            case "RotateLeftVariable" or "RotateRightVariable" when shapes[1] is { IsReal: false } numbers && numbers.Width == a.Width && numbers.Blocks == a.Blocks:
                return (t, c, s) =>
                {
                    ModelValue[] from = [.. t.LanesIn(c, 0)], by = [.. t.LanesIn(c, 1).Select(n => t._values.Resize(n, 32, signed: false))];
                    t.PushLanes(c, s, i =>
                    {
                        ModelValue bits = t.LowestOf(by[i], a.Width), back = t.LowestOf(t._values.Unary(ModelOperation.Negate, by[i]), a.Width);
                        (ModelValue left, ModelValue right) = name == "RotateLeftVariable" ? (bits, back) : (back, bits);
                        return t.Or(t._values.Shift(ModelOperation.ShiftLeft, from[i], left), t._values.Shift(ModelOperation.UnsignedShiftRight, from[i], right));
                    });
                };
            case "ShiftLeftLogical128BitLane" or "ShiftRightLogical128BitLane" when given[1].Is(PrimitiveTypeCode.Byte):
                return (t, c, s) =>
                {
                    int by = 8 * t.ConstantIn(c, 1);
                    if (name == "ShiftLeftLogical128BitLane") by = -by;
                    ModelValue[] from = t.BlocksIn(c, 0);
                    t.PushVector(c, s, i => t.BitsAt([from[i & ~1], from[i | 1]], (64 * (i & 1)) + by));
                };
            default: return null;
        }
    }

    // ---- numbers with more bits, or fewer ---------------------------------------------------

    private static InstructionMeaning? OfWidth(string name, Shape a, Shape to, int count, int vectors)
    {
        if (count == 1 && name == "Abs" && !a.IsReal)
            return (t, c, s) => t.PushBlocks(c, s, (t, _, number, _) =>
            {
                ModelValue isNegative = t.Each("slt", a.Lane, number, t._values.Literal(64, 0));
                return t.Each("sub", a.Lane, t._values.Binary(ModelOperation.Xor, number, isNegative), isNegative);
            });
        // Each 128 bits have some numbers of either vector.
        if (count == 2 && vectors == 2 && !a.IsReal && !to.IsReal && name is "PackSignedSaturate" or "PackUnsignedSaturate")
            return (t, c, s) =>
            {
                ModelValue[] x = [.. t.BlocksIn(c, 0).Select(b => t.Nearest(b, a.Lane, to.Lane))], y = [.. t.BlocksIn(c, 1).Select(b => t.Nearest(b, a.Lane, to.Lane))];
                t.PushVector(c, s, i => i % 2 == 0 ? t.Joined(x[i], x[i + 1], to.Width) : t.Joined(y[i - 1], y[i], to.Width));
            };
        // The product of the lower one of each two lanes.
        if (count == 2 && vectors == 2 && name == "Multiply" && a.Width == 32 && !a.IsReal && to.Width == 64)
            return (t, c, s) =>
            {
                ModelValue[] x = t.BlocksIn(c, 0), y = t.BlocksIn(c, 1);
                t.PushVector(c, s, i => t._values.Binary(ModelOperation.Multiply, Low(x[i]), Low(y[i])));
                ModelValue Low(ModelValue block) => t._values.Resize(t._values.Resize(block, 32, signed: false), 64, a.IsSigned);
            };
        // The same number for all lanes of a longer vector has another name.
        if (count != 1 || !name.StartsWith("ConvertToVector", StringComparison.Ordinal)) return null;
        bool isNearest = name.EndsWith("WithSaturation", StringComparison.Ordinal), isCut = name.EndsWith("WithTruncation", StringComparison.Ordinal);
        if (!a.IsReal && !to.IsReal)
        {
            if (isNearest && a.IsSigned != to.IsSigned) return null;
            if (isNearest && a.Width > to.Width)
                return (t, c, s) =>
                {
                    ModelValue[] shorter = [.. t.BlocksIn(c, 0).SelectMany(b => Enumerable.Range(0, a.InBlock).Select(i => (Block: t.Nearest(b, a.Lane, to.Lane), i))).Select(l => t.LaneOfBlock(l.Block, a.Lane, l.i))];
                    t.PushLanes(c, s, i => i < shorter.Length ? t._values.Resize(shorter[i], to.Width, signed: false) : t._values.Literal(to.Width, 0));
                };
            return isNearest || a.Width == to.Width ? null : static (t, c, s) =>
            {
                Shape from = ShapeOf(c.Method.Signature.ParameterTypes[0])!.Value, to = ShapeOf(c.Method.Signature.ReturnType)!.Value;
                ModelValue[] numbers = [.. t.LanesIn(c, 0)];
                // Where the result has more lanes, the others are 0.
                t.PushLanes(c, s, i => i < numbers.Length ? t._values.Resize(numbers[i], to.Width, from.IsSigned) : t._values.Literal(to.Width, 0));
            };
        }
        if (isNearest) return null;
        if (!a.IsReal)
            return (t, c, s) => t.PushReals(c, s, i => i >= a.Count ? null : t._values.Calculate(RealFunction.Of(to.Real, a.Width == 64 && !a.IsSigned ? "ofUInt64" : "ofInt64"), t._values.Resize(t.LaneIn(c, 0, i), 64, a.IsSigned)));
        if (to.IsReal)
            return a.Width == to.Width ? null : (t, c, s) => t.PushReals(c, s, i => i >= a.Count ? null : t._values.Calculate(RealFunction.Of(to.Real, a.Width == 64 ? "ofDouble" : "ofSingle"), t.RealIn(c, 0, i)));
        return (t, c, s) => t.PushLanes(c, s, i => i >= a.Count ? t._values.Literal(to.Width, 0) : t.WholeOfLane(t.RealIn(c, 0, i), to.Width, to.IsSigned, isCut));
    }

    /// <summary>A real number as the nearest whole one, or without its fraction. A number that the type does not have gives the least one of a type with a sign, and the greatest one of a type without.</summary>
    private ModelValue WholeOfLane(ModelValue real, int width, bool isSigned, bool isCut)
        => WholeOf(Real(isCut ? "truncate" : "round", real), width, isSigned, _values.Literal(width, isSigned ? UInt128.One << width - 1 : UInt128.MaxValue));

    /// <summary>The lanes of a block, each as the nearest number that a shorter lane has.</summary>
    private ModelValue Nearest(ModelValue block, Lane from, Lane to)
    {
        ModelValue most = Everywhere(_values.Literal(from.Width, to.IsSigned ? (UInt128.One << to.Width - 1) - 1 : (UInt128.One << to.Width) - 1));
        ModelValue high = Choose(Each(Less(from), from, most, block), most, block);
        if (!from.IsSigned) return high;
        ModelValue least = Everywhere(_values.Literal(from.Width, to.IsSigned ? 0 - (UInt128.One << to.Width - 1) : 0));
        ModelValue isBelow = Each("slt", from, high, least);
        return to.IsSigned ? Choose(isBelow, least, high) : _values.Binary(ModelOperation.And, high, _values.Unary(ModelOperation.Complement, isBelow));
    }

    // ---- sums of lanes ----------------------------------------------------------------------

    private static InstructionMeaning? OfSums(string name, Shape a, Shape to, int count, int vectors)
    {
        if (count != 2) return null;
        if (name == "MultiplyAddAdjacent" && a.Width is 8 or 16 && to.Width == 2 * a.Width) return OfBlocks(a.Width == 8 ? "sumsOfBytes" : "sumsOfWords");
        if (name == "SumAbsoluteDifferences" && a.Width == 8 && vectors == 2) return OfBlocks("distances");
        if (!name.StartsWith("Horizontal", StringComparison.Ordinal) || vectors != 2 || to != a) return null;
        bool isSum = name.StartsWith("HorizontalAdd", StringComparison.Ordinal), isNearest = name.EndsWith("Saturate", StringComparison.Ordinal);
        // Each 128 bits have the sums of each two lanes of the first vector, and then those of the second.
        (int Vector, int Lane) From(int i) => (i % a.InPart < a.InPart / 2 ? 0 : 1, (i / a.InPart * a.InPart) + (2 * (i % (a.InPart / 2))));
        if (a.IsReal)
            return (t, c, s) => t.PushReals(c, s, i => From(i) is var (vector, lane) ? t._values.Calculate(RealFunction.Of(a.Real, isSum ? "add" : "sub"), t.RealIn(c, vector, lane), t.RealIn(c, vector, lane + 1)) : null);
        return (t, c, s) =>
        {
            ModelValue[][] numbers = [[.. t.LanesIn(c, 0)], [.. t.LanesIn(c, 1)]];
            t.PushLanes(c, s, i =>
            {
                (int vector, int lane) = From(i);
                ModelOperation operation = isSum ? ModelOperation.Add : ModelOperation.Subtract;
                if (!isNearest) return t._values.Binary(operation, numbers[vector][lane], numbers[vector][lane + 1]);
                ModelValue all = t._values.Binary(operation, t._values.Resize(numbers[vector][lane], 32, signed: true), t._values.Resize(numbers[vector][lane + 1], 32, signed: true));
                ModelValue most = t._values.Literal(32, 32767), least = t._values.Literal(32, 0xffff8000);
                return t._values.Resize(t._values.Select(t.Less(ModelOperation.SignedLess, most, all), most, t._values.Select(t.Less(ModelOperation.SignedLess, all, least), least, all)), a.Width, signed: false);
            });
        };

        static InstructionMeaning OfBlocks(string function) => (t, c, s) =>
        {
            ModelValue[] x = t.BlocksIn(c, 0), y = t.BlocksIn(c, 1);
            t.PushVector(c, s, i => t._values.Calculate(RealFunction.Named(ProcessorInstructions.Names + function), x[i], y[i]));
        };
    }

    // ---- to one number ----------------------------------------------------------------------

    private static InstructionMeaning? ToNumber(string name, Shape a, CilType gives, int count, int vectors)
    {
        if (gives.Is(PrimitiveTypeCode.Boolean) && count == 2 && vectors == 2)
        {
            if (name is "TestZ" or "TestC" or "TestNotZAndNotC")
                return (t, c, s) =>
                {
                    ModelValue[] x = t.BlocksIn(c, 0), y = t.BlocksIn(c, 1);
                    // Of real numbers only the signs count.
                    if (a.IsReal) (x, y) = ([t.SignsOf(x, a.Lane)], [t.SignsOf(y, a.Lane)]);
                    ModelValue none = IsNothing(static (_, n) => n), noOther = IsNothing(static (t, n) => t._values.Unary(ModelOperation.Complement, n));
                    t.PushBool(s, name switch { "TestZ" => none, "TestC" => noOther, _ => t._values.And(t._values.Not(none), t._values.Not(noOther)) });

                    ModelValue IsNothing(Func<MemoryTranslator, ModelValue, ModelValue> first)
                        => x.Zip(y, (p, q) => t._values.Equal(t._values.Binary(ModelOperation.And, first(t, p), q), t._values.Literal(64, 0))).Aggregate(t._values.And);
                };
            // The comparison of the first numbers, as a result that the code can ask.
            if (!a.IsReal || !name.StartsWith("CompareScalarOrdered", StringComparison.Ordinal) && !name.StartsWith("CompareScalarUnordered", StringComparison.Ordinal)) return null;
            string question = name[(name.StartsWith("CompareScalarOrdered", StringComparison.Ordinal) ? "CompareScalarOrdered" : "CompareScalarUnordered").Length..];
            return QuestionOf("Compare" + question, a) is not { } asks ? null
                : (t, c, s) => t.PushBool(s, t._values.Not(t._values.Equal(asks(t, t.LaneIn(c, 0, 0), t.LaneIn(c, 1, 0)), t._values.Literal(a.Width, 0))));
        }
        if (ElementKindOf(gives) is not { } number) return null;
        return name switch
        {
            "MoveMask" when count == 1 && !number.IsReal => (t, c, s) => t.PushNumber(c, s, t.SignsOf(t.BlocksIn(c, 0), a.Lane)),
            "ConvertToInt32" or "ConvertToUInt32" or "ConvertToInt64" or "ConvertToUInt64" when count == 1 && !a.IsReal && number.Width == a.Width => static (t, c, s) => t.PushNumber(c, s, t.BlocksIn(c, 0)[0]),
            "ConvertToInt32" or "ConvertToUInt32" or "ConvertToInt64" or "ConvertToUInt64" or "ConvertToInt32WithTruncation" or "ConvertToUInt32WithTruncation" or "ConvertToInt64WithTruncation" or "ConvertToUInt64WithTruncation" when count == 1 && a.IsReal && !number.IsReal
                => (t, c, s) => t.PushNumber(c, s, t.WholeOfLane(t.RealIn(c, 0, 0), number.Width, number.IsSigned, name.EndsWith("WithTruncation", StringComparison.Ordinal))),
            "Extract" when count == 2 => (t, c, s) =>
            {
                ModelValue lane = t.LaneIn(c, 0, t.ConstantIn(c, 1) % a.Count);
                if (number.IsReal) Push(s, StackKind.Real, t.RealOfBits(a.Real, lane));
                else t.PushNumber(c, s, lane);
            },
            _ => null,
        };
    }

    private static void BitField(MemoryTranslator t, MemoryCall call, MemoryState state)
    {
        ModelValue number = call.Given[0].Single, control = t._values.Resize(call.Given[1].Single, 32, signed: false);
        int width = number.Type.Width;
        bool isOne = call.Given.Length == 2;
        ModelValue from = t.LowestOf(control, 256), length = t.LowestOf(isOne ? t._values.Shift(ModelOperation.UnsignedShiftRight, control, t._values.Literal(32, 8)) : t._values.Resize(call.Given[2].Single, 32, signed: false), 256);
        ModelValue most = t._values.Literal(32, (ulong)width), zero = t._values.Literal(width, 0);
        ModelValue rest = t._values.Select(t.UnsignedLess(from, most), t._values.Shift(ModelOperation.UnsignedShiftRight, number, from), zero);
        ModelValue others = t._values.Shift(ModelOperation.ShiftLeft, t._values.Literal(width, UInt128.MaxValue), length);
        Push(state, call.Given[0].Kind, t._values.Select(t.UnsignedLess(length, most), t._values.Binary(ModelOperation.And, rest, t._values.Unary(ModelOperation.Complement, others)), rest));
    }

    private static void ScalarAlone(MemoryTranslator t, MemoryCall call, MemoryState state)
    {
        ModelValue given = t.NumberIn(call, 0), only = t._values.Resize(given.Type.IsBits ? given : t.BitsNow(given, state), 64, signed: false);
        t.PushVector(call, state, i => i == 0 ? only : t._values.Literal(64, 0));
    }

    // ---- AES and products without a carry ---------------------------------------------------

    private static InstructionMeaning? OfAes(string name) => name switch
    {
        "Encrypt" or "EncryptLast" or "Decrypt" or "DecryptLast" => (t, c, s) =>
        {
            ModelValue[] key = t.BlocksIn(c, 1);
            ModelValue state = t._values.Calculate(RealFunction.Named(ProcessorInstructions.Names + "aes" + name), t.Together(t.BlocksIn(c, 0)));
            t.PushVector(c, s, i => t._values.Binary(ModelOperation.Xor, t.BlockOf(state, i), key[i]));
        },
        "InverseMixColumns" => static (t, c, s) =>
        {
            ModelValue state = t._values.Calculate(RealFunction.Named(ProcessorInstructions.Names + "aesInverseMix"), t.Together(t.BlocksIn(c, 0)));
            t.PushVector(c, s, i => t.BlockOf(state, i));
        },
        "KeygenAssist" => static (t, c, s) =>
        {
            ModelValue key = t._values.Calculate(RealFunction.Named(ProcessorInstructions.Names + "aesKeygen"), t.Together(t.BlocksIn(c, 0)), t._values.Resize(c.Given[1].Single, 8, signed: false));
            t.PushVector(c, s, i => t.BlockOf(key, i));
        },
        _ => null,
    };

    private static void CarrylessMultiply(MemoryTranslator t, MemoryCall call, MemoryState state)
    {
        int which = t.ConstantIn(call, 2);
        ModelValue product = t._values.Calculate(RealFunction.Named(ProcessorInstructions.Names + "carryless"), t.BlocksIn(call, 0)[which & 1], t.BlocksIn(call, 1)[which >> 4 & 1]);
        t.PushVector(call, state, i => t.BlockOf(product, i));
    }

    /// <summary>Two blocks as one number of 128 bits.</summary>
    private ModelValue Together(ModelValue[] blocks)
        => Or(_values.Resize(blocks[0], 128, signed: false), _values.Shift(ModelOperation.ShiftLeft, _values.Resize(blocks[1], 128, signed: false), _values.Literal(32, 64)));

    private ModelValue BlockOf(ModelValue number, int i) => _values.Resize(i == 0 ? number : _values.Shift(ModelOperation.UnsignedShiftRight, number, _values.Literal(32, 64)), 64, signed: false);

    // ---- parts ------------------------------------------------------------------------------

    /// <summary>A number that has to stand in the instruction. Where the code does not say it, .NET goes another way.</summary>
    private int ConstantIn(MemoryCall call, int number) => call.Given[number].Single is { IsLiteral: true } constant ? (int)(constant.Literal & 255) : throw Refuse("a choice of lanes that is not known", call.Instruction);

    private ModelValue Up(ModelValue block, int bits) => bits == 0 ? block : _values.Shift(ModelOperation.ShiftLeft, block, _values.Literal(32, (ulong)bits));

    private ModelValue Down(ModelValue block, int bits) => bits == 0 ? block : _values.Shift(ModelOperation.UnsignedShiftRight, block, _values.Literal(32, (ulong)bits));

    /// <summary>64 bits of some blocks from a bit on. Outside of the blocks all are 0.</summary>
    private ModelValue BitsAt(ModelValue[] blocks, int bit)
    {
        int block = bit >> 6, inside = bit & 63;
        ModelValue none = _values.Literal(64, 0), low = Block(block), high = Block(block + 1);
        return inside == 0 ? low : Or(low == none ? none : Down(low, inside), high == none ? none : Up(high, 64 - inside));

        ModelValue Block(int number) => number >= 0 && number < blocks.Length ? blocks[number] : none;
    }

    /// <summary>Each bit from a table of 2, 4 or 8 entries. The bits of some blocks say which entry, those of the first one the highest.</summary>
    private ModelValue ByTable(int table, ReadOnlySpan<ModelValue> blocks)
    {
        int half = 1 << blocks.Length - 1, all = (1 << half) - 1;
        if (blocks.IsEmpty) return _values.Literal(64, table != 0 ? ulong.MaxValue : 0);
        (int low, int high) = (table & all, table >> half & all);
        if (low == high) return ByTable(low, blocks[1..]);
        ModelValue by = blocks[0];
        if (low == 0) return high == all ? by : _values.Binary(ModelOperation.And, by, ByTable(high, blocks[1..]));
        if (high == all) return Or(by, ByTable(low, blocks[1..]));
        if (high == (~low & all)) return low == all ? _values.Unary(ModelOperation.Complement, by) : _values.Binary(ModelOperation.Xor, by, ByTable(low, blocks[1..]));
        return Choose(by, ByTable(high, blocks[1..]), ByTable(low, blocks[1..]));
    }

    /// <summary>A number of 32 bits without all but the lowest bits, as a number below a power of two.</summary>
    private ModelValue LowestOf(ModelValue number, int below)
    {
        ModelValue bits = _values.Resize(number, 32, signed: false);
        return bits.IsLiteral ? _values.Literal(32, bits.Literal & (uint)(below - 1)) : _values.Binary(ModelOperation.And, bits, _values.Literal(32, (ulong)(below - 1)));
    }

    private ModelValue LaneIn(MemoryCall call, int vector, int lane)
    {
        Shape shape = ShapeOf(call.Method.Signature.ParameterTypes[vector])!.Value;
        return LaneOfBlock(BlocksIn(call, vector)[lane / shape.InBlock], shape.Lane, lane % shape.InBlock);
    }

    /// <summary>A lane of a vector of real numbers.</summary>
    private ModelValue RealIn(MemoryCall call, int vector, int lane) => RealOfBits(ShapeOf(call.Method.Signature.ParameterTypes[vector])!.Value.Real, LaneIn(call, vector, lane));

    /// <summary>Pushes a vector of real numbers. Where none is given it is 0.</summary>
    private void PushReals(MemoryCall call, MemoryState state, Func<int, ModelValue?> number)
    {
        Shape to = ShapeOf(call.Method.Signature.ReturnType)!.Value;
        ModelValue[] bits = [.. Enumerable.Range(0, to.Count).Select(i => number(i) is { } real ? BitsNow(real, state) : _values.Literal(to.Width, 0))];
        PushLanes(call, state, i => bits[i]);
    }

    /// <summary>Pushes the first vector that is given with another first number.</summary>
    private void PushFirst(MemoryCall call, MemoryState state, Shape shape, ModelValue first)
    {
        ModelValue[] from = BlocksIn(call, 0);
        ModelValue block = shape.Width == 64 ? first : Or(_values.Binary(ModelOperation.And, from[0], _values.Literal(64, ulong.MaxValue << shape.Width)), _values.Resize(first, 64, signed: false));
        PushVector(call, state, i => i == 0 ? block : from[i]);
    }

    private void PushLanesFrom(MemoryCall call, MemoryState state, Func<ModelValue[], Func<int, ModelValue>> number) => PushLanes(call, state, number([.. LanesIn(call, 0)]));

    /// <summary>Pushes a vector whose lanes are some of one or two that are given. Those of the second one come after those of the first.</summary>
    /// <param name="call">The call.</param>
    /// <param name="state">What the method has.</param>
    /// <param name="vectors">How many vectors there are. The number that says which lanes are taken stands behind them.</param>
    /// <param name="lane">Which one is taken, when it is asked with that number and with the lane of the result.</param>
    private void PushChosen(MemoryCall call, MemoryState state, int vectors, Func<int, int, int> lane)
    {
        int which = ConstantIn(call, vectors);
        Shape shape = ShapeOf(call.Method.Signature.ReturnType)!.Value;
        ModelValue[] blocks = [.. Enumerable.Range(0, vectors).SelectMany(v => BlocksIn(call, v))];
        PushVector(call, state, i =>
        {
            int[] from = [.. Enumerable.Range(i * shape.InBlock, shape.InBlock).Select(j => lane(which, j))];
            // Lanes that were beside each other stay together.
            return from[0] % shape.InBlock == 0 && from.Select(f => f - from[0]).SequenceEqual(Enumerable.Range(0, shape.InBlock)) ? blocks[from[0] / shape.InBlock]
                : from.Select((f, j) => Up(_values.Resize(LaneOfBlock(blocks[f / shape.InBlock], shape.Lane, f % shape.InBlock), 64, signed: false), j * shape.Width)).Aggregate(Or);
        });
    }

    // ---- memory -----------------------------------------------------------------------------

    /// <summary>Instructions that move vectors between memory and the registers.</summary>
    private static Meaning? MeaningOfMove(CilMethod called, CilType[] given)
    {
        string name = called.Name;
        if (given.Length == 1 && IsPlaceOfNumbers(given[0]) && ShapeOf(called.Signature.ReturnType) is { } read)
        {
            string bits = (64 * read.Blocks).ToString(CultureInfo.InvariantCulture);
            if (name == $"LoadVector{bits}" || name == $"LoadDquVector{bits}" || name == $"LoadAlignedVector{bits}" || name == $"LoadAlignedVector{bits}NonTemporal")
                return static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) =>
                {
                    if (t.AskForInstructions(c, s, ref at)) t.LoadLanes(c, 0, c.Method.Name.StartsWith("LoadAligned", StringComparison.Ordinal), s, ref at);
                };
        }
        if (given.Length == 2 && IsPlaceOfNumbers(given[0]) && ShapeOf(given[1]) is { } written && (name is "Store" or "StoreAligned" or "StoreAlignedNonTemporal" || (name == "StoreScalar" && written.Width == 64)))
            return static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) =>
            {
                if (t.AskForInstructions(c, s, ref at)) t.StoreLanes(c, 1, 0, c.Method.Name.StartsWith("StoreAligned", StringComparison.Ordinal), c.Method.Name == "StoreScalar", s, ref at);
            };
        if (given.Length == 2 && IsPlaceOfNumbers(given[0]) && name == "StoreNonTemporal" && ElementKindOf(given[1]) is not null)
            return static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) =>
            {
                if (t.AskForInstructions(c, s, ref at)) t.Store(t.PlaceIn(c, 0), t.LayoutOf(c.Method.Signature.ParameterTypes[1], c.Instruction), c.Given[1], c.Instruction, s, ref at);
            };
        // A part of a vector goes to memory.
        if (given.Length == 2 && IsPlaceOfNumbers(given[0]) && ShapeOf(given[1]) is { Blocks: 2 } half && name is "StoreScalar" or "StoreLow" or "StoreHigh")
            return (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) =>
            {
                if (!t.AskForInstructions(c, s, ref at)) return;
                ModelValue block = t.BlocksIn(c, 1)[name == "StoreHigh" ? 1 : 0];
                int width = name == "StoreScalar" ? half.Width : 64;
                t.Store(t.PlaceIn(c, 0), t.LayoutOfBits(width, c.Instruction), new MemorySlot(width == 64 ? StackKind.Int64 : StackKind.Int32, [t._values.Resize(block, width, signed: false)]), c.Instruction, s, ref at);
            };
        // Some bytes come from memory, and the vector is made of them.
        if (ShapeOf(called.Signature.ReturnType) is { } to && given is [.., var last] && IsPlaceOfNumbers(last) && ElementKindOf(last.Element) is { } element)
        {
            bool isWider = name.StartsWith("ConvertToVector", StringComparison.Ordinal) && !element.IsReal && !to.IsReal && element.Width < to.Width;
            int bits = given.Length == 1 && (name is "LoadScalarVector128" or "LoadAndDuplicateToVector128" || name.StartsWith("BroadcastScalarToVector", StringComparison.Ordinal)) && element.Width == to.Width ? element.Width
                : given.Length == 1 && name.StartsWith("BroadcastVector128ToVector", StringComparison.Ordinal) ? 128
                : given.Length == 1 && isWider ? to.Count * element.Width
                : given.Length == 2 && name is "LoadLow" or "LoadHigh" && ShapeOf(given[0]) == to ? 64 : 0;
            if (bits > 0)
                return (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) =>
                {
                    if (!t.AskForInstructions(c, s, ref at) || t.BlocksAt(t.PlaceIn(c, c.Given.Length - 1), bits, c.Instruction, s, ref at) is not { } blocks) return;
                    if (isWider) t.PushLanes(c, s, i => t._values.Resize(t.LaneOfBlock(blocks[i * element.Width / 64], new Lane(element.Width, element.IsSigned), i % (64 / element.Width)), to.Width, element.IsSigned));
                    else if (name is "LoadLow" or "LoadHigh")
                    {
                        ModelValue[] from = t.BlocksIn(c, 0);
                        t.PushVector(c, s, i => i == (name == "LoadLow" ? 0 : 1) ? blocks[0] : from[i]);
                    }
                    else if (name == "LoadScalarVector128") t.PushVector(c, s, i => i == 0 ? blocks[0] : t._values.Literal(64, 0));
                    else
                    {
                        if (bits < 64) blocks = [t.Everywhere(t._values.Resize(blocks[0], bits, signed: false))];
                        t.PushVector(c, s, i => blocks[i % blocks.Length]);
                    }
                };
        }
        // Each lane from a place of its own.
        if (given.Length == 3 && name.StartsWith("GatherVector", StringComparison.Ordinal) && IsPlaceOfNumbers(given[0]) && ShapeOf(given[1]) is { IsReal: false } index && given[2].Is(PrimitiveTypeCode.Byte) && ShapeOf(called.Signature.ReturnType) is { } made)
            return (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) =>
            {
                if (!t.AskForInstructions(c, s, ref at)) return;
                int scale = t.ConstantIn(c, 2);
                if (scale is not (1 or 2 or 4 or 8)) throw t.Refuse("a choice of lanes that is not known", c.Instruction);
                MemorySlot place = t.PlaceIn(c, 0);
                ModelValue[] numbers = [.. t.LanesIn(c, 1)], lanes = new ModelValue[Math.Min(made.Count, index.Count)];
                for (int i = 0; i < lanes.Length; i++)
                {
                    if (t.Moved(place, t.Times(t._values.Resize(numbers[i], 64, signed: true), (ulong)scale), false, s, ref at) is not { } there || t.BlocksAt(there, made.Width, c.Instruction, s, ref at) is not { } read) return;
                    lanes[i] = t._values.Resize(read[0], made.Width, signed: false);
                }
                t.PushLanes(c, s, i => i < lanes.Length ? lanes[i] : t._values.Literal(made.Width, 0));
            };
        return null;
    }

    private MemoryLayout LayoutOfBits(int width, CilInstruction instruction)
        => LayoutOf(_method.Assembly.Types.GetPrimitiveType(width switch { 8 => PrimitiveTypeCode.Byte, 16 => PrimitiveTypeCode.UInt16, 32 => PrimitiveTypeCode.UInt32, _ => PrimitiveTypeCode.UInt64 }), instruction);

    /// <summary>Some bits from a place on, as blocks. The last one has zeros behind them.</summary>
    /// <returns>Null when the way ends here.</returns>
    private ModelValue[]? BlocksAt(MemorySlot place, int bits, CilInstruction instruction, MemoryState state, ref StepPlace? at)
    {
        var blocks = new ModelValue[(bits + 63) / 64];
        for (int i = 0; i < blocks.Length; i++)
        {
            if (i > 0)
            {
                if (Moved(place, Number(8), false, state, ref at) is not { } next) return null;
                place = next;
            }
            ModelValue?[] read = Read(state, place, LayoutOfBits(Math.Min(64, bits - (64 * i)), instruction), ref at);
            if (at is null) return null;
            blocks[i] = _values.Resize(read[0]!, 64, signed: false);
        }
        return blocks;
    }

    private static bool IsPlaceOfNumbers(CilType type) => (type.IsPlace || IsPointer(type)) && ElementKindOf(type.Element) is not null;
}
