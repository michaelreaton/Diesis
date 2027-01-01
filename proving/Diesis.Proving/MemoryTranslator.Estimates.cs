// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Linq;
using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <summary>
/// Methods of which .NET says itself that a part of the result is left to the processor. What is the same everywhere is calculated, and the rest is an answer that nobody knows: how good an estimate is, whether a product is rounded before something
/// is added to it, and what the methods with the name <c>Native</c> do with numbers that have no good result.
/// </summary>
internal sealed partial class MemoryTranslator
{
    private const string LeftToProcessor = "what .NET leaves to the processor";

    /// <summary>A method for the lanes of vectors, or for single numbers.</summary>
    private static Meaning? MeaningOfOpen(CilMethod called)
    {
        string name = called.Name;
        if (!name.EndsWith("Estimate", StringComparison.Ordinal) && !name.EndsWith("Native", StringComparison.Ordinal)) return null;
        CilType[] given = [.. called.Signature.ParameterTypes];
        if (given.Length == 0) return null;
        CilType gives = called.Signature.ReturnType;
        Shape? vector = ShapeOf(given[0]), to = ShapeOf(gives);
        // A single number is a lane alone.
        if ((vector is null ? ElementKindOf(given[0]) : (vector.Value.Width, vector.Value.IsSigned, vector.Value.IsReal)) is not { } of) return null;
        bool areAlike = given.All(g => vector is null ? ElementKindOf(g) == of : ShapeOf(g) == vector), isSame = vector is null ? ElementKindOf(gives) == of : to == vector;
        switch (name)
        {
            case "MultiplyAddEstimate" when given.Length == 3 && areAlike && isSame && of.IsReal:
                return static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? _) =>
                {
                    ModelValue isOne = t.Says("whether the processor adds to a product before it is rounded", s);
                    t.PushEach(c, s, (i, _) =>
                    {
                        ModelValue a = t.RealAt(c, 0, i), b = t.RealAt(c, 1, i), more = t.RealAt(c, 2, i);
                        return t._values.Select(isOne, t.Real("fma", a, b, more), t.Real("add", t.Real("mul", a, b), more));
                    });
                };
            case "ReciprocalEstimate" or "ReciprocalSqrtEstimate" when given.Length == 1 && isSame && of.IsReal:
                return static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? _) => t.PushEach(c, s, (_, width) => t._values.Resize(t.Answer(LeftToProcessor, s), width, signed: false));
            case "MinNative" or "MaxNative" when given.Length == 2 && areAlike && isSame:
                if (!of.IsReal) return vector is null ? null : (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? _) => t.PushBlocks(c, s, OfTwo(name[..3], vector.Value.Lane)!);
                return static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? _) => t.PushEach(c, s, (i, width) =>
                {
                    ModelValue a = t.RealAt(c, 0, i), b = t.RealAt(c, 1, i);
                    // Which of two zeros it is, and what there is where one is no number, is not said.
                    ModelValue isOpen = t._values.Or(t.Real("unordered", a, b), t._values.And(t.Real("eq", a, b), t.Real("eq", a, t.RealNumber(a.Type, 0))));
                    return t._values.Select(isOpen, t.RealOfBits(a.Type, t._values.Resize(t.Answer(LeftToProcessor, s), width, signed: false)), t._values.Select(c.Method.Name == "MinNative" ? t.Real("lt", a, b) : t.Real("lt", b, a), a, b));
                });
            case "ConvertToIntegerNative" or "ConvertToInt32Native" or "ConvertToUInt32Native" or "ConvertToInt64Native" or "ConvertToUInt64Native" when given.Length == 1 && of.IsReal:
                if ((to is null ? ElementKindOf(gives) : (to.Value.Width, to.Value.IsSigned, to.Value.IsReal)) is not { IsReal: false, Width: 32 or 64 } whole || (to is null) != (vector is null) || to?.Count != vector?.Count) return null;
                return (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? _) => t.PushEach(c, s, (i, width) =>
                    t.WholeOf(t.Real("truncate", t.RealAt(c, 0, i)), width, whole.IsSigned, t._values.Resize(t.Answer(LeftToProcessor, s), width, signed: false)));
            case "ShuffleNative" when given.Length == 2 && isSame && vector is { } lanes && ShapeOf(given[1]) is { IsReal: false } numbers && numbers.Width == lanes.Width && numbers.Blocks == lanes.Blocks:
                return (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? _) =>
                {
                    ModelValue[] from = t.BlocksIn(c, 0), which = t.BlocksIn(c, 1);
                    if (lanes.Width == 8)
                    {
                        ModelValue end = t.Everywhere(t._values.Literal(8, (ulong)lanes.Count));
                        t.PushVector(c, s, i => t.Choose(t.Each("ult", new Lane(8, false), which[i], end), t.Picked(from, which[i]), t.Answer(LeftToProcessor, s)));
                        return;
                    }
                    ModelValue[] wanted = [.. t.LanesIn(c, 1)];
                    t.PushLanes(c, s, i => t._values.Select(t.UnsignedLess(wanted[i], t._values.Literal(lanes.Width, (ulong)lanes.Count)), t.LaneAt(from, lanes.Lane, t._values.Resize(wanted[i], 32, signed: false)),
                        t._values.Resize(t.Answer(LeftToProcessor, s), lanes.Width, signed: false)));
                };
            default: return null;
        }
    }

    /// <summary>A lane of a vector that is given, or a single number.</summary>
    private ModelValue RealAt(MemoryCall call, int number, int lane) => ShapeOf(call.Method.Signature.ParameterTypes[number]) is null ? RealIn(call, number) : RealIn(call, number, lane);

    /// <summary>Pushes a vector, or a single number, of which each lane is given as a real number or as bits.</summary>
    private void PushEach(MemoryCall call, MemoryState state, Func<int, int, ModelValue> lane)
    {
        CilType gives = call.Method.Signature.ReturnType;
        if (ShapeOf(gives) is { } shape)
        {
            ModelValue[] bits = [.. Enumerable.Range(0, shape.Count).Select(i => lane(i, shape.Width) is var number && number.Type.IsBits ? number : BitsNow(number, state))];
            PushLanes(call, state, i => bits[i]);
            return;
        }
        ModelValue only = lane(0, ElementKindOf(gives)!.Value.Width);
        if (!ElementKindOf(gives)!.Value.IsReal) PushNumber(call, state, only);
        else Push(state, StackKind.Real, only.Type.IsBits ? RealOfBits(only.Type.Width == 64 ? ModelType.Double : ModelType.Single, only) : only);
    }

    /// <summary>A real number without a fraction as a whole one.</summary>
    /// <param name="whole">The number.</param>
    /// <param name="width">How many bits the result has, 32 or 64.</param>
    /// <param name="isSigned">Whether the result has a sign.</param>
    /// <param name="outside">What there is for a number that the type does not have, and for one that is no number.</param>
    private ModelValue WholeOf(ModelValue whole, int width, bool isSigned, ModelValue outside)
    {
        double end = Math.Pow(2, isSigned ? width - 1 : width);
        ModelValue isInside = _values.And(_values.Not(Real("lt", whole, RealNumber(whole.Type, isSigned ? -end : 0))), Real("lt", whole, RealNumber(whole.Type, end)));
        return _values.Select(isInside, Number(), outside);

        ModelValue Number()
        {
            if (width == 32) return isSigned ? Real("toInt32", whole) : _values.Resize(Real("toInt64", whole), 32, signed: false);
            if (isSigned) return Real("toInt64", whole);
            // The upper half of the numbers is taken without its highest bit.
            ModelValue half = RealNumber(whole.Type, Math.Pow(2, 63));
            return _values.Select(Real("lt", whole, half), Real("toInt64", whole), _values.Binary(ModelOperation.Xor, Real("toInt64", Real("sub", whole, half)), _values.Literal(64, 1UL << 63)));
        }
    }
}
