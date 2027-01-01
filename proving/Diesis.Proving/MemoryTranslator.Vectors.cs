// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Globalization;
using System.Linq;
using System.Reflection.Metadata;

namespace Diesis.Proving;

/// <summary>
/// Vectors of 64 to 512 bits. In a model such a vector is its blocks of 64 bits, the lowest first, as .NET declares it. The numbers in it, its lanes, stand in the blocks from the lowest bit on. What the processor does with all
/// lanes at once is written block by block. Only vectors of whole numbers have a meaning here.
/// </summary>
internal sealed partial class MemoryTranslator
{
    private const string Vectors = "System.Runtime.Intrinsics.Vector";

    /// <summary>The numbers in a vector.</summary>
    /// <param name="Width">How many bits each has.</param>
    /// <param name="IsSigned">Whether they have a sign.</param>
    private readonly record struct Lane(int Width, bool IsSigned)
    {
        /// <summary>How many of them stand in a block.</summary>
        public int InBlock => 64 / Width;
    }

    private static Lane? LaneOf(CilType? type) => type is not { Kind: CilTypeKind.Primitive } ? null : type.Primitive switch
    {
        PrimitiveTypeCode.Byte => new Lane(8, false),
        PrimitiveTypeCode.SByte => new Lane(8, true),
        PrimitiveTypeCode.UInt16 => new Lane(16, false),
        PrimitiveTypeCode.Int16 => new Lane(16, true),
        PrimitiveTypeCode.UInt32 => new Lane(32, false),
        PrimitiveTypeCode.Int32 => new Lane(32, true),
        PrimitiveTypeCode.UInt64 or PrimitiveTypeCode.UIntPtr => new Lane(64, false),
        PrimitiveTypeCode.Int64 or PrimitiveTypeCode.IntPtr => new Lane(64, true),
        _ => null,
    };

    /// <summary>How many blocks a vector type has, and what its lanes are. Null for any other type, and for a vector of numbers that are not whole.</summary>
    private static (int Blocks, Lane Lane)? VectorOf(CilType type)
        => type.Kind == CilTypeKind.Generic && type.Arguments.Length == 1 && type.Text.StartsWith(Vectors, StringComparison.Ordinal) && LaneOf(type.Arguments[0]) is { } lane
            && int.TryParse(type.Text.AsSpan(Vectors.Length, 3).TrimEnd('<'), NumberStyles.None, CultureInfo.InvariantCulture, out int bits) ? (bits / 64, lane) : null;

    private static Meaning? MeaningOfVector(CilMethod called, string type, int count)
    {
        string name = called.Name;
        if (name == "get_IsHardwareAccelerated") return static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? _) => t.PushBool(s, t.Has(c.Method.Assembly.NameOf(c.Method.DeclaringType)[(Vectors.Length - "Vector".Length)..]));
        CilType[] given = [.. called.Signature.ParameterTypes];
        CilType gives = called.Signature.ReturnType;
        if (type.EndsWith("`1", StringComparison.Ordinal))
        {
            if (LaneOf(called.Context.OfType[0]) is null) return null;
            switch (name)
            {
                case "get_Count": return static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? _) => Push(s, StackKind.Int32, t._values.Literal(32, (ulong)(BitsOf(c.Method) / LaneOf(c.Method.Context.OfType[0])!.Value.Width)));
                case "get_IsSupported": return static (MemoryTranslator t, MemoryCall _, MemoryState s, ref StepPlace? _) => t.PushBool(s, t._values.True);
            }
        }
        // `Load` and `Create` with one number have no vector among their parameters.
        (int Blocks, Lane Lane)? result = VectorOf(gives), first = count > 0 ? VectorOf(given[0]) : null;
        if (result is null && first is null) return null;
        bool areAlike = given.All(g => VectorOf(g) == first);
        switch (name)
        {
            case "get_Zero" or "get_AllBitsSet" or "get_One" or "get_Indices" when count == 0:
                return static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? _) =>
                {
                    Lane lane = VectorOf(c.Method.Signature.ReturnType)!.Value.Lane;
                    string which = c.Method.Name;
                    t.PushLanes(c, s, i => t._values.Literal(lane.Width, which switch { "get_Zero" => 0, "get_One" => 1, "get_Indices" => (ulong)i, _ => UInt128.MaxValue }));
                };
            case "Create" when count == 1 && LaneOf(given[0]) is { } one && one.Width == result?.Lane.Width:
                return static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? _) =>
                {
                    ModelValue all = t.Everywhere(t.NumberIn(c, 0));
                    t.PushVector(c, s, _ => all);
                };
            case "Create" when count > 1 && result is { } made && count == made.Blocks * made.Lane.InBlock && given.All(g => LaneOf(g)?.Width == made.Lane.Width):
                return static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? _) => t.PushLanes(c, s, i => t.NumberIn(c, i));
            case "Create" when count is 1 or 2 && first is { } half && areAlike && result?.Blocks == 2 * half.Blocks:
                return static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? _) =>
                {
                    ModelValue[] low = t.BlocksIn(c, 0), high = t.BlocksIn(c, c.Given.Length - 1);
                    t.PushVector(c, s, i => i < low.Length ? low[i] : high[i - low.Length]);
                };
            case "CreateScalar" or "CreateScalarUnsafe" when count == 1 && LaneOf(given[0]) is { } low && low.Width == result?.Lane.Width:
                return static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? _) =>
                {
                    ModelValue number = t.NumberIn(c, 0);
                    int width = number.Type.Width;
                    // Nobody says what the others are.
                    ModelValue Others() => c.Method.Name == "CreateScalar" ? t._values.Literal(64, 0) : t.Answer("the rest of a vector", s);
                    ModelValue block = t._values.Resize(number, 64, signed: false);
                    if (width < 64) block = t.Or(block, t._values.Shift(ModelOperation.ShiftLeft, Others(), t._values.Literal(32, (ulong)width)));
                    ModelValue[] all = [.. Enumerable.Range(0, VectorOf(c.Method.Signature.ReturnType)!.Value.Blocks).Select(i => i == 0 ? block : Others())];
                    t.PushVector(c, s, i => all[i]);
                };
            case "Load" or "LoadUnsafe" when count is 1 or 2 && IsPlaceOfLanes(given[0]) && result is not null:
                return static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) => t.LoadLanes(c, 0, false, s, ref at);
            case "LoadAligned" or "LoadAlignedNonTemporal" when count == 1 && IsPlaceOfLanes(given[0]) && result is not null:
                return static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) => t.LoadLanes(c, 0, true, s, ref at);
            case "Store" or "StoreUnsafe" when count is 2 or 3 && IsPlaceOfLanes(given[1]) && first is not null:
                return static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) => t.StoreLanes(c, 0, 1, false, false, s, ref at);
            case "StoreAligned" or "StoreAlignedNonTemporal" when count == 2 && IsPlaceOfLanes(given[1]) && first is not null:
                return static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) => t.StoreLanes(c, 0, 1, true, false, s, ref at);
            case "StoreLowerUnsafe" when count is 2 or 3 && given[1].IsPlace && first is { Blocks: 2 }:
                return static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) => t.StoreLanes(c, 0, 1, false, true, s, ref at);
        }
        if (first is not { } of) return null;
        // The same bits as another type.
        if (count == 1 && result is { } other && other.Blocks == of.Blocks && (name.StartsWith("As", StringComparison.Ordinal) || name == "op_UnaryPlus"))
            return static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? _) =>
            {
                ModelValue[] same = t.BlocksIn(c, 0);
                t.PushVector(c, s, i => same[i]);
            };
        switch (name)
        {
            case "op_OnesComplement" when count == 1:
                return static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? _) => t.PushBlocks(c, s, static (t, _, a, _) => t._values.Unary(ModelOperation.Complement, a));
            case "op_UnaryNegation" when count == 1:
                return static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? _) => t.PushBlocks(c, s, static (t, lane, a, _) => t.Each("sub", lane, t._values.Literal(64, 0), a));
            case "op_LeftShift" or "op_RightShift" or "op_UnsignedRightShift" when count == 2 && given[1].Is(PrimitiveTypeCode.Int32):
                return static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? _) =>
                {
                    ModelValue by = c.Given[1].Single;
                    string which = c.Method.Name;
                    t.PushBlocks(c, s, (t, lane, a, _) => t.Shifted(which == "op_LeftShift" ? "shl" : which == "op_RightShift" && lane.IsSigned ? "sshr" : "ushr", lane, a, by));
                };
            case "op_Multiply" when count == 2 && LaneOf(given[1])?.Width == of.Lane.Width:
                return static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? _) =>
                {
                    ModelValue all = t.Everywhere(t.NumberIn(c, 1));
                    t.PushBlocks(c, s, (t, lane, a, _) => t.Each("mul", lane, a, all));
                };
            case "ConditionalSelect" when count == 3 && areAlike:
                return static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? _) =>
                {
                    ModelValue[] mask = t.BlocksIn(c, 0), yes = t.BlocksIn(c, 1), no = t.BlocksIn(c, 2);
                    t.PushVector(c, s, i => t.Choose(mask[i], yes[i], no[i]));
                };
            case "op_Equality" or "EqualsAll" when count == 2 && areAlike:
                return static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? _) => t.PushBool(s, t.AreSame(c));
            case "op_Inequality" when count == 2 && areAlike:
                return static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? _) => t.PushBool(s, t._values.Not(t.AreSame(c)));
            case "ExtractMostSignificantBits" when count == 1:
                return static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? _) =>
                {
                    t.PushNumber(c, s, t.SignsOf(t.BlocksIn(c, 0), VectorOf(c.Method.Signature.ParameterTypes[0])!.Value.Lane));
                };
            // The numbers of the lanes that have ones everywhere.
            case "IndexOfWhereAllBitsSet" or "LastIndexOfWhereAllBitsSet" or "CountWhereAllBitsSet" when count == 1:
                return static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? _) =>
                {
                    Lane lane = VectorOf(c.Method.Signature.ParameterTypes[0])!.Value.Lane;
                    ModelValue ones = t._values.Literal(64, ulong.MaxValue);
                    ModelValue which = t.SignsOf([.. t.BlocksIn(c, 0).Select(b => t.Each("eq", lane, b, ones))], lane);
                    ModelValue none = t._values.Equal(which, t._values.Literal(64, 0)), minusOne = t._values.Literal(32, uint.MaxValue);
                    ModelValue Count(string name) => t._values.Calculate(RealFunction.OfBits(name, 64), which);
                    Push(s, StackKind.Int32, c.Method.Name switch
                    {
                        "CountWhereAllBitsSet" => Count("popCount"),
                        "IndexOfWhereAllBitsSet" => t._values.Select(none, minusOne, Count("trailingZeros")),
                        _ => t._values.Select(none, minusOne, t._values.Binary(ModelOperation.Subtract, t._values.Literal(32, 63), Count("leadingZeros"))),
                    });
                };
            case "Sum" when count == 1:
                return static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? _) => t.PushNumber(c, s, t.LanesIn(c, 0).Aggregate(t.Plus));
            case "ToScalar" when count == 1:
                return static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? _) => t.PushNumber(c, s, t.LanesIn(c, 0).First());
            case "GetElement" when count == 2 && given[1].Is(PrimitiveTypeCode.Int32):
                return static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) =>
                {
                    (int blocks, Lane lane) = VectorOf(c.Method.Signature.ParameterTypes[0])!.Value;
                    ModelValue number = c.Given[1].Single;
                    t.Fails(t._values.Not(t.UnsignedLess(number, t._values.Literal(32, (ulong)(blocks * lane.InBlock)))), "System.ArgumentOutOfRangeException", s, ref at);
                    if (at is not null) t.PushNumber(c, s, t.LaneAt(t.BlocksIn(c, 0), lane, number));
                };
            case "GetLower" or "GetUpper" when count == 1 && result?.Blocks * 2 == of.Blocks:
                return static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? _) =>
                {
                    ModelValue[] all = t.BlocksIn(c, 0);
                    t.PushVector(c, s, i => all[c.Method.Name == "GetLower" ? i : i + all.Length / 2]);
                };
            case "ToVector128" or "ToVector256" or "ToVector512" or "ToVector128Unsafe" or "ToVector256Unsafe" when count == 1 && result is { } longer && longer.Blocks > of.Blocks:
                return static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? _) =>
                {
                    ModelValue[] low = t.BlocksIn(c, 0);
                    // What stands in the upper part of the unsafe one is not said anywhere.
                    ModelValue[] all = [.. Enumerable.Range(0, VectorOf(c.Method.Signature.ReturnType)!.Value.Blocks).Select(i => i < low.Length ? low[i] : c.Method.Name.EndsWith("Unsafe", StringComparison.Ordinal) ? t.Answer("the rest of a vector", s) : t._values.Literal(64, 0))];
                    t.PushVector(c, s, i => all[i]);
                };
            case "WidenLower" or "WidenUpper" when count == 1 && result is { } wider && wider.Blocks == of.Blocks && wider.Lane == new Lane(2 * of.Lane.Width, of.Lane.IsSigned):
                return static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? _) =>
                {
                    ModelValue[] all = t.Widened(c, 0);
                    t.PushVector(c, s, i => all[c.Method.Name == "WidenLower" ? i : i + all.Length / 2]);
                };
            case "Widen" when count == 1:
                return static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? _) =>
                {
                    // A tuple of the two halves.
                    ModelValue[] all = t.Widened(c, 0);
                    MemoryLayout two = t.LayoutOf(c.Method.Signature.ReturnType, c.Instruction);
                    if (two.Leaves.Length != all.Length || two.Leaves.Any(static l => l.Width != 64)) throw t.Refuse($"the method {c.Method.Display}", c.Instruction);
                    Push(s, t.OnStack(two, all, c.Instruction) with { Source = ValueSource.Own });
                };
            case "Narrow" when count == 2 && areAlike && result is { } shorter && shorter.Blocks == of.Blocks && 2 * shorter.Lane.Width == of.Lane.Width:
                return static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? _) =>
                {
                    ModelValue[] all = [.. t.BlocksIn(c, 0), .. t.BlocksIn(c, 1)];
                    int width = VectorOf(c.Method.Signature.ReturnType)!.Value.Lane.Width;
                    t.PushVector(c, s, i => t.Joined(all[2 * i], all[(2 * i) + 1], width));
                };
            case "Shuffle" when count == 2 && first == result && VectorOf(given[1]) is { } numbers && numbers.Blocks == of.Blocks && numbers.Lane.Width == of.Lane.Width:
                return Shuffle;
        }
        if (count != 2 || !areAlike) return null;
        if (result == first && OfTwo(name, of.Lane) is { } two) return (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? _) => t.PushBlocks(c, s, two);
        // Whether something is so of all lanes, or of one of them.
        bool isAll = name.EndsWith("All", StringComparison.Ordinal);
        if (!gives.Is(PrimitiveTypeCode.Boolean) || !(isAll || name.EndsWith("Any", StringComparison.Ordinal)) || OfTwo(name[..^3], of.Lane) is not { } question) return null;
        return (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? _) =>
        {
            ModelValue[] a = t.BlocksIn(c, 0), b = t.BlocksIn(c, 1);
            ModelValue so = t._values.Bool(isAll);
            for (int i = 0; i < a.Length; i++)
            {
                ModelValue block = question(t, VectorOf(c.Method.Signature.ParameterTypes[0])!.Value.Lane, a[i], b[i]);
                so = isAll ? t._values.And(so, t._values.Equal(block, t._values.Literal(64, ulong.MaxValue))) : t._values.Or(so, t._values.Not(t._values.Equal(block, t._values.Literal(64, 0))));
            }
            t.PushBool(s, so);
        };
    }

    private static int BitsOf(CilMethod called) => int.Parse(called.Assembly.NameOf(called.DeclaringType).AsSpan(Vectors.Length).TrimEnd("`1"), NumberStyles.None, CultureInfo.InvariantCulture);

    /// <summary>One block of a result, made of a block of each of two vectors.</summary>
    private delegate ModelValue BlockMeaning(MemoryTranslator t, Lane lane, ModelValue a, ModelValue b);

    private static BlockMeaning? OfTwo(string name, Lane of) => name switch
    {
        "op_BitwiseAnd" or "BitwiseAnd" => static (t, _, a, b) => t._values.Binary(ModelOperation.And, a, b),
        "op_BitwiseOr" or "BitwiseOr" => static (t, _, a, b) => t.Or(a, b),
        "op_ExclusiveOr" or "Xor" => static (t, _, a, b) => t._values.Binary(ModelOperation.Xor, a, b),
        "AndNot" => static (t, _, a, b) => t._values.Binary(ModelOperation.And, a, t._values.Unary(ModelOperation.Complement, b)),
        "op_Addition" or "Add" => static (t, lane, a, b) => t.Each("add", lane, a, b),
        "op_Subtraction" or "Subtract" => static (t, lane, a, b) => t.Each("sub", lane, a, b),
        "op_Multiply" or "Multiply" => static (t, lane, a, b) => t.Each("mul", lane, a, b),
        "Equals" => static (t, lane, a, b) => t.Each("eq", lane, a, b),
        "LessThan" => static (t, lane, a, b) => t.Each(Less(lane), lane, a, b),
        "GreaterThan" => static (t, lane, a, b) => t.Each(Less(lane), lane, b, a),
        "LessThanOrEqual" => static (t, lane, a, b) => t._values.Unary(ModelOperation.Complement, t.Each(Less(lane), lane, b, a)),
        "GreaterThanOrEqual" => static (t, lane, a, b) => t._values.Unary(ModelOperation.Complement, t.Each(Less(lane), lane, a, b)),
        // Lanes that would be too large have all their bits.
        "AddSaturate" when !of.IsSigned => static (t, lane, a, b) => t.Each("add", lane, a, b) is var sum ? t.Or(sum, t.Each("ult", lane, sum, a)) : sum,
        "Min" => static (t, lane, a, b) => t.Choose(t.Each(Less(lane), lane, a, b), a, b),
        "Max" => static (t, lane, a, b) => t.Choose(t.Each(Less(lane), lane, a, b), b, a),
        _ => null,
    };

    /// <summary>Whether a parameter leads to the lanes of a vector: a reference or a pointer to whole numbers.</summary>
    private static bool IsPlaceOfLanes(CilType type) => (type.IsPlace || IsPointer(type)) && LaneOf(type.Element) is not null;

    /// <summary>The lanes of a vector, each with twice as many bits.</summary>
    private ModelValue[] Widened(MemoryCall call, int number)
    {
        Lane lane = VectorOf(call.Method.Signature.ParameterTypes[number])!.Value.Lane;
        if (lane.Width == 64) throw Refuse($"the method {call.Method.Display}", call.Instruction);
        return [.. BlocksIn(call, number).SelectMany(b => new[] { Spread(b, lane, 0), Spread(b, lane, 32) })];
    }

    /// <summary>The lanes of a half of a block that begins with a bit, each with twice as many bits.</summary>
    private ModelValue Spread(ModelValue block, Lane lane, int from)
    {
        ModelValue half = _values.Binary(ModelOperation.And, _values.Shift(ModelOperation.UnsignedShiftRight, block, _values.Literal(32, (ulong)from)), _values.Literal(64, uint.MaxValue));
        ModelValue spread = _values.Calculate(RealFunction.OfBits("scatter", 64), half, LowParts(lane.Width));
        if (!lane.IsSigned) return spread;
        var wide = new Lane(2 * lane.Width, true);
        ModelValue by = _values.Literal(32, (ulong)lane.Width);
        return Shifted("sshr", wide, Shifted("shl", wide, spread, by), by);
    }

    /// <summary>The lower halves of the lanes of two blocks, as one block.</summary>
    private ModelValue Joined(ModelValue low, ModelValue high, int width)
        => Or(_values.Calculate(RealFunction.OfBits("gather", 64), low, LowParts(width)), _values.Shift(ModelOperation.ShiftLeft, _values.Calculate(RealFunction.OfBits("gather", 64), high, LowParts(width)), _values.Literal(32, 32)));

    /// <summary>The bits of a block that are the lower halves of its lanes, when a half has so many bits.</summary>
    private ModelValue LowParts(int width) => Everywhere(_values.Literal(2 * width, (UInt128.One << width) - 1));

    private static string Less(Lane lane) => lane.IsSigned ? "slt" : "ult";

    /// <summary>A calculation with each lane of two blocks. A comparison gives a lane of ones or of zeros.</summary>
    private ModelValue Each(string function, Lane lane, ModelValue a, ModelValue b)
    {
        if (lane.Width < 64) return _values.Calculate(RealFunction.Named($"Dotnet.Vector.{function}{lane.Width}"), a, b);
        return function switch
        {
            "add" => _values.Binary(ModelOperation.Add, a, b),
            "sub" => _values.Binary(ModelOperation.Subtract, a, b),
            "mul" => _values.Binary(ModelOperation.Multiply, a, b),
            _ => _values.Select(function == "eq" ? _values.Equal(a, b) : _values.Compare(function == "slt" ? ModelOperation.SignedLess : ModelOperation.UnsignedLess, a, b), _values.Literal(64, ulong.MaxValue), _values.Literal(64, 0)),
        };
    }

    /// <summary>Each lane shifted by the same number of bits. As with single numbers, only the lowest bits of that number count.</summary>
    private ModelValue Shifted(string function, Lane lane, ModelValue a, ModelValue by)
    {
        if (lane.Width < 64) return _values.Calculate(RealFunction.Named($"Dotnet.Vector.{function}{lane.Width}"), a, by);
        ModelValue bits = by.IsLiteral ? _values.Literal(32, by.Literal & 63) : _values.Binary(ModelOperation.And, by, _values.Literal(32, 63));
        return _values.Shift(function switch { "shl" => ModelOperation.ShiftLeft, "sshr" => ModelOperation.SignedShiftRight, _ => ModelOperation.UnsignedShiftRight }, a, bits);
    }

    private ModelValue Choose(ModelValue mask, ModelValue yes, ModelValue no)
        => Or(_values.Binary(ModelOperation.And, yes, mask), _values.Binary(ModelOperation.And, no, _values.Unary(ModelOperation.Complement, mask)));

    private ModelValue Or(ModelValue a, ModelValue b)
        => a.IsLiteral && b.IsLiteral ? _values.Literal(a.Type.Width, a.Literal | b.Literal) : a.IsLiteral && a.Literal == 0 ? b : b.IsLiteral && b.Literal == 0 ? a : _values.Binary(ModelOperation.Or, a, b);

    /// <summary>One number in all lanes of a block.</summary>
    private ModelValue Everywhere(ModelValue number)
    {
        int width = number.Type.Width;
        if (width == 64) return number;
        if (!number.IsLiteral) return _values.Calculate(RealFunction.Named($"Dotnet.Vector.all{width}"), number);
        UInt128 all = 0;
        for (int at = 0; at < 64; at += width) all |= number.Literal << at;
        return _values.Literal(64, all);
    }

    /// <summary>The highest bits of all lanes, that of the first one the lowest.</summary>
    private ModelValue SignsOf(ModelValue[] blocks, Lane lane)
    {
        ModelValue all = _values.Literal(64, 0);
        for (int i = 0; i < blocks.Length; i++)
        {
            ModelValue signs = lane.Width == 64 ? _values.Shift(ModelOperation.UnsignedShiftRight, blocks[i], _values.Literal(32, 63)) : _values.Calculate(RealFunction.Named($"Dotnet.Vector.signs{lane.Width}"), blocks[i]);
            all = Or(all, _values.Shift(ModelOperation.ShiftLeft, signs, _values.Literal(32, (ulong)(i * lane.InBlock))));
        }
        return all;
    }

    private static void EqualVectors(MemoryTranslator t, MemoryCall call, MemoryState state, ref StepPlace? at)
    {
        MemoryLayout layout = t.LayoutOf(call.Method.Signature.ParameterTypes[0], call.Instruction);
        ModelValue?[] own = t.Read(state, t.PlaceIn(call, 0), layout, ref at), with = t.Narrow(call.Given[1], layout, call.Instruction);
        if (own.Contains(null) || with.Contains(null)) throw t.Refuse("a variable that is read before it is written", call.Instruction);
        if (at is not null) t.PushBool(state, Enumerable.Range(0, with.Length).Select(i => t._values.Equal(own[i]!, with[i]!)).Aggregate(t._values.And));
    }

    private ModelValue AreSame(MemoryCall call)
    {
        ModelValue[] a = BlocksIn(call, 0), b = BlocksIn(call, 1);
        return Enumerable.Range(0, a.Length).Select(i => _values.Equal(a[i], b[i])).Aggregate(_values.And);
    }

    /// <summary>The blocks of a vector that is given.</summary>
    private ModelValue[] BlocksIn(MemoryCall call, int number)
        => [.. Narrow(call.Given[number], LayoutOf(call.Method.Signature.ParameterTypes[number], call.Instruction), call.Instruction).Select(b => b ?? throw Refuse("a variable that is read before it is written", call.Instruction))];

    /// <summary>A lane or another number that is given.</summary>
    private ModelValue NumberIn(MemoryCall call, int number) => Narrow(call.Given[number], LayoutOf(call.Method.Signature.ParameterTypes[number], call.Instruction), call.Instruction)[0]!;

    /// <summary>The lanes of a vector that is given, the lowest first.</summary>
    private IEnumerable<ModelValue> LanesIn(MemoryCall call, int number)
    {
        Lane lane = VectorOf(call.Method.Signature.ParameterTypes[number])!.Value.Lane;
        return BlocksIn(call, number).SelectMany(b => Enumerable.Range(0, lane.InBlock).Select(i => LaneOfBlock(b, lane, i)));
    }

    private ModelValue LaneOfBlock(ModelValue block, Lane lane, int number)
        => _values.Resize(_values.Shift(ModelOperation.UnsignedShiftRight, block, _values.Literal(32, (ulong)(number * lane.Width))), lane.Width, signed: false);

    /// <summary>The lane with a number of 32 bits that is known to be one of them.</summary>
    private ModelValue LaneAt(ModelValue[] blocks, Lane lane, ModelValue number)
    {
        int first = System.Numerics.BitOperations.Log2((uint)lane.InBlock);
        if (number.IsLiteral) return LaneOfBlock(blocks[(int)number.Literal >> first], lane, (int)number.Literal & lane.InBlock - 1);
        ModelValue which = _values.Shift(ModelOperation.UnsignedShiftRight, number, _values.Literal(32, (ulong)first)), block = blocks[^1];
        for (int i = blocks.Length - 2; i >= 0; i--) block = _values.Select(_values.Equal(which, _values.Literal(32, (ulong)i)), blocks[i], block);
        if (lane.Width == 64) return block;
        ModelValue by = _values.Binary(ModelOperation.Multiply, _values.Binary(ModelOperation.And, number, _values.Literal(32, (ulong)(lane.InBlock - 1))), _values.Literal(32, (ulong)lane.Width));
        return _values.Resize(_values.Shift(ModelOperation.UnsignedShiftRight, block, by), lane.Width, signed: false);
    }

    private void PushVector(MemoryCall call, MemoryState state, Func<int, ModelValue> block)
    {
        MemoryLayout layout = LayoutOf(call.Method.Signature.ReturnType, call.Instruction);
        Push(state, OnStack(layout, [.. Enumerable.Range(0, layout.Leaves.Length).Select(block)], call.Instruction) with { Source = ValueSource.Own });
    }

    private void PushBlocks(MemoryCall call, MemoryState state, BlockMeaning block)
    {
        Lane lane = VectorOf(call.Method.Signature.ParameterTypes[0])!.Value.Lane;
        ModelValue[] a = BlocksIn(call, 0), b = call.Given.Length > 1 && VectorOf(call.Method.Signature.ParameterTypes[1]) is not null ? BlocksIn(call, 1) : a;
        PushVector(call, state, i => block(this, lane, a[i], b[i]));
    }

    /// <summary>Pushes a vector of which each lane is known by itself.</summary>
    private void PushLanes(MemoryCall call, MemoryState state, Func<int, ModelValue> number)
    {
        Lane lane = VectorOf(call.Method.Signature.ReturnType)!.Value.Lane;
        PushVector(call, state, i => Enumerable.Range(0, lane.InBlock)
            .Select(j => _values.Shift(ModelOperation.ShiftLeft, _values.Resize(number(i * lane.InBlock + j), 64, signed: false), _values.Literal(32, (ulong)(j * lane.Width)))).Aggregate(Or));
    }

    private void PushNumber(MemoryCall call, MemoryState state, ModelValue number)
    {
        MemoryLayout layout = LayoutOf(call.Method.Signature.ReturnType, call.Instruction);
        Push(state, OnStack(layout, [_values.Resize(number, layout.Leaves[0].Width, signed: false)], call.Instruction));
    }

    /// <summary>The place that a vector is read from or written to: a reference, and perhaps behind it a number of elements by which it is further on.</summary>
    private MemorySlot? PlaceOfLanes(MemoryCall call, int number, MemoryState state, ref StepPlace? at)
    {
        MemorySlot place = PlaceIn(call, number);
        if (call.Given.Length == number + 1 || !call.Method.Signature.ParameterTypes[number + 1].Is(PrimitiveTypeCode.UIntPtr)) return place;
        int bytes = LaneOf(call.Method.Signature.ParameterTypes[number].Element)?.Width / 8 ?? throw Refuse($"the method {call.Method.Display}", call.Instruction);
        return Moved(place, Times(NativeIn(call, number + 1), (ulong)bytes), false, state, ref at);
    }

    /// <summary>Each lane of the second vector is the number of a lane of the first. A number that no lane has gives 0.</summary>
    private static void Shuffle(MemoryTranslator t, MemoryCall call, MemoryState state, ref StepPlace? at)
    {
        (int count, Lane lane) = VectorOf(call.Method.Signature.ParameterTypes[0])!.Value;
        ModelValue[] from = t.BlocksIn(call, 0);
        if (lane.Width == 8)
        {
            ModelValue[] numbers = t.BlocksIn(call, 1);
            t.PushVector(call, state, i => t.Picked(from, numbers[i]));
            return;
        }
        ModelValue[] wanted = [.. t.LanesIn(call, 1)];
        t.PushLanes(call, state, i => t._values.Select(t.UnsignedLess(wanted[i], t._values.Literal(lane.Width, (ulong)(count * lane.InBlock))), t.LaneAt(from, lane, t._values.Resize(wanted[i], 32, signed: false)), t._values.Literal(lane.Width, 0)));
    }

    /// <summary>For each byte of a block, the byte with that number in some other blocks. A number that is too large gives 0.</summary>
    private ModelValue Picked(ReadOnlySpan<ModelValue> from, ModelValue numbers)
    {
        if (from.Length == 1) return Pick(from[0], _values.Literal(64, 0), numbers);
        ModelValue all = _values.Literal(64, 0);
        // The numbers of two blocks begin with 0 when those of the blocks before are taken away.
        for (int i = 0; i < from.Length; i += 2) all = Or(all, Pick(from[i], from[i + 1], i == 0 ? numbers : Each("sub", new Lane(8, false), numbers, Everywhere(_values.Literal(8, (ulong)(8 * i))))));
        return all;

        ModelValue Pick(ModelValue low, ModelValue high, ModelValue which) => _values.Calculate(RealFunction.Named("Dotnet.Vector.pick8"), low, high, which);
    }

    // ---- instructions of x86 ---------------------------------------------------------------

    private static Meaning? MeaningOfVectorInstruction(CilMethod called, string group, int count)
    {
        CilType[] given = [.. called.Signature.ParameterTypes];
        if (count == 0) return null;
        if (group is "Sse" or "Sse2" or "Sse2.X64" or "Sse3" or "Avx" or "Avx2" or "Avx512F" or "Avx512BW" && MeaningOfMove(called, given) is { } move) return move;
        if (VectorOf(given[0]) is not { } first) return null;
        if (called.Signature.ReturnType.Is(PrimitiveTypeCode.Boolean) && group is "Sse41" or "Avx" && called.Name is "TestZ" && count == 2 && VectorOf(given[1]) == first)
        {
            return static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) =>
            {
                if (!t.AskForInstructions(c, s, ref at)) return;
                ModelValue[] a = t.BlocksIn(c, 0), b = t.BlocksIn(c, 1);
                t.PushBool(s, Enumerable.Range(0, a.Length).Select(i => t._values.Equal(t._values.Binary(ModelOperation.And, a[i], b[i]), t._values.Literal(64, 0))).Aggregate(t._values.And));
            };
        }
        if (VectorOf(called.Signature.ReturnType) is not { } result) return null;
        // Those that .NET has for all processors as well.
        if (count == 2 && VectorOf(given[1]) == first && result == first && group is "Sse2" or "Avx2" or "Avx512F" or "Avx512BW" && called.Name is "Add" or "Subtract" or "And" or "Or" or "Xor" or "AddSaturate" or "CompareEqual" or "CompareGreaterThan" or "CompareLessThan" or "Min" or "Max")
        {
            string name = called.Name switch { "And" => "BitwiseAnd", "Or" => "BitwiseOr", "CompareEqual" => "Equals", "CompareGreaterThan" => "GreaterThan", "CompareLessThan" => "LessThan", var other => other };
            return OfTwo(name, first.Lane) is not { } two ? null : (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) =>
            {
                if (t.AskForInstructions(c, s, ref at)) t.PushBlocks(c, s, two);
            };
        }
        return (group, called.Name) switch
        {
            // Numbers with a sign become shorter ones without. Each 128 bits have eight bytes from either vector.
            ("Sse2" or "Avx2" or "Avx512BW", "PackUnsignedSaturate") when count == 2 && first.Lane == new Lane(16, true) && VectorOf(given[1]) == first && result == (first.Blocks, new Lane(8, false)) => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) =>
            {
                if (!t.AskForInstructions(c, s, ref at)) return;
                Lane lane = VectorOf(c.Method.Signature.ParameterTypes[0])!.Value.Lane;
                ModelValue most = t.Everywhere(t._values.Literal(16, 255)), zero = t._values.Literal(64, 0);
                ModelValue[] a = [.. t.BlocksIn(c, 0).Select(Shortened)], b = [.. t.BlocksIn(c, 1).Select(Shortened)];
                t.PushVector(c, s, i => i % 2 == 0 ? t.Joined(a[i], a[i + 1], 8) : t.Joined(b[i - 1], b[i], 8));

                ModelValue Shortened(ModelValue block)
                {
                    ModelValue atLeast = t._values.Binary(ModelOperation.And, block, t._values.Unary(ModelOperation.Complement, t.Each("slt", lane, block, zero)));
                    return t.Choose(t.Each("slt", lane, most, atLeast), most, atLeast);
                }
            },
            ("Sse2" or "Avx2", "UnpackLow" or "UnpackHigh") when count == 2 && VectorOf(given[1]) == first && result == first => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) =>
            {
                if (!t.AskForInstructions(c, s, ref at)) return;
                Lane lane = VectorOf(c.Method.Signature.ParameterTypes[0])!.Value.Lane;
                ModelValue[] a = t.BlocksIn(c, 0), b = t.BlocksIn(c, 1);
                int half = c.Method.Name == "UnpackLow" ? 0 : 1;
                t.PushVector(c, s, i =>
                {
                    ModelValue x = a[(i & ~1) + half], y = b[(i & ~1) + half];
                    if (lane.Width == 64) return i % 2 == 0 ? x : y;
                    var plain = new Lane(lane.Width, false);
                    return t.Or(t.Spread(x, plain, 32 * (i % 2)), t._values.Shift(ModelOperation.ShiftLeft, t.Spread(y, plain, 32 * (i % 2)), t._values.Literal(32, (ulong)lane.Width)));
                });
            },
            ("Avx2", "Permute4x64") when count == 2 && first is { Blocks: 4, Lane.Width: 64 } => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) =>
            {
                if (!t.AskForInstructions(c, s, ref at)) return;
                if (c.Given[1].Single is not { IsLiteral: true } which) throw t.Refuse("a choice of lanes that is not known", c.Instruction);
                ModelValue[] from = t.BlocksIn(c, 0);
                t.PushVector(c, s, i => from[(int)((uint)which.Literal >> (2 * i)) & 3]);
            },
            ("Avx512F", "PermuteVar8x64") when count == 2 && first is { Blocks: 8, Lane.Width: 64 } && VectorOf(given[1]) is { Blocks: 8, Lane.Width: 64 } => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) =>
            {
                if (!t.AskForInstructions(c, s, ref at)) return;
                ModelValue[] from = t.BlocksIn(c, 0), numbers = t.BlocksIn(c, 1);
                Lane lane = VectorOf(c.Method.Signature.ParameterTypes[0])!.Value.Lane;
                t.PushVector(c, s, i => t.LaneAt(from, lane, t._values.Binary(ModelOperation.And, t._values.Resize(numbers[i], 32, signed: false), t._values.Literal(32, 7))));
            },
            ("Ssse3" or "Avx2", "Shuffle") when count == 2 && first.Lane.Width == 8 && VectorOf(given[1]) == first => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) =>
            {
                if (!t.AskForInstructions(c, s, ref at)) return;
                // Each 128 bits by themselves. A number of 128 or more gives 0, and of the others the four lowest bits count.
                ModelValue[] from = t.BlocksIn(c, 0), numbers = t.BlocksIn(c, 1);
                ModelValue bits = t.Everywhere(t._values.Literal(8, 0x8f));
                t.PushVector(c, s, i => t.Picked(from.AsSpan(i & ~1, 2), t._values.Binary(ModelOperation.And, numbers[i], bits)));
            },
            ("Avx2", "PermuteVar8x32") when count == 2 && first.Lane.Width == 32 => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) =>
            {
                if (!t.AskForInstructions(c, s, ref at)) return;
                ModelValue[] from = t.BlocksIn(c, 0), numbers = [.. t.LanesIn(c, 1)];
                Lane lane = VectorOf(c.Method.Signature.ParameterTypes[0])!.Value.Lane;
                t.PushLanes(c, s, i => t.LaneAt(from, lane, t._values.Binary(ModelOperation.And, numbers[i], t._values.Literal(32, 7))));
            },
            ("Avx2" or "Avx", "Permute2x128") when count == 3 && VectorOf(given[1]) == first && first.Blocks == 4 => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) =>
            {
                if (!t.AskForInstructions(c, s, ref at)) return;
                if (c.Given[2].Single is not { IsLiteral: true } which) throw t.Refuse("a choice of lanes that is not known", c.Instruction);
                ModelValue[] from = [.. t.BlocksIn(c, 0), .. t.BlocksIn(c, 1)];
                t.PushVector(c, s, i =>
                {
                    // Four bits say what each half is: one of the four halves that are given, or 0.
                    int half = (int)((uint)which.Literal >> (i / 2 * 4)) & 15;
                    return (half & 8) != 0 ? t._values.Literal(64, 0) : from[((half & 3) * 2) + (i % 2)];
                });
            },
            ("Avx2", "Blend") when count == 3 && first.Lane.Width == 32 && VectorOf(given[1]) == first => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) =>
            {
                if (!t.AskForInstructions(c, s, ref at)) return;
                if (c.Given[2].Single is not { IsLiteral: true } which) throw t.Refuse("a choice of lanes that is not known", c.Instruction);
                ModelValue[] a = [.. t.LanesIn(c, 0)], b = [.. t.LanesIn(c, 1)];
                t.PushLanes(c, s, i => ((uint)which.Literal >> i & 1) != 0 ? b[i] : a[i]);
            },
            ("Sse41" or "Avx2", _) when called.Name.StartsWith("ConvertToVector", StringComparison.Ordinal) && count == 1 && result.Lane.Width > first.Lane.Width => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) =>
            {
                if (!t.AskForInstructions(c, s, ref at)) return;
                Lane from = VectorOf(c.Method.Signature.ParameterTypes[0])!.Value.Lane, to = VectorOf(c.Method.Signature.ReturnType)!.Value.Lane;
                ModelValue[] numbers = [.. t.LanesIn(c, 0)];
                t.PushLanes(c, s, i => t._values.Resize(numbers[i], to.Width, from.IsSigned));
            },
            _ => null,
        };
    }

    /// <summary>Instructions that move numbers between vectors, memory and the other registers.</summary>
    private static Meaning? MeaningOfMove(CilMethod called, CilType[] given)
    {
        CilType gives = called.Signature.ReturnType;
        string name = called.Name;
        if (given.Length == 1 && IsPlaceOfLanes(given[0]) && VectorOf(gives) is { } read && (name == $"LoadVector{64 * read.Blocks}" || name == $"LoadAlignedVector{64 * read.Blocks}"))
        {
            return static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) =>
            {
                if (t.AskForInstructions(c, s, ref at)) t.LoadLanes(c, 0, c.Method.Name.StartsWith("LoadAligned", StringComparison.Ordinal), s, ref at);
            };
        }
        if (given.Length == 2 && IsPlaceOfLanes(given[0]) && VectorOf(given[1]) is { } written && (name is "Store" or "StoreAligned" || (name == "StoreScalar" && written.Lane.Width == 64)))
        {
            return static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) =>
            {
                if (t.AskForInstructions(c, s, ref at)) t.StoreLanes(c, 1, 0, c.Method.Name == "StoreAligned", c.Method.Name == "StoreScalar", s, ref at);
            };
        }
        if (given.Length != 1) return null;
        if (VectorOf(given[0]) is { } from && LaneOf(gives) is { } number)
        {
            if (name == "MoveMask" && from.Lane.Width == 8 && from.Blocks <= 4)
            {
                return static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) =>
                {
                    if (t.AskForInstructions(c, s, ref at)) t.PushNumber(c, s, t.SignsOf(t.BlocksIn(c, 0), VectorOf(c.Method.Signature.ParameterTypes[0])!.Value.Lane));
                };
            }
            if (name is "ConvertToInt32" or "ConvertToUInt32" or "ConvertToInt64" or "ConvertToUInt64" && number.Width == from.Lane.Width)
            {
                return static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) =>
                {
                    if (t.AskForInstructions(c, s, ref at)) t.PushNumber(c, s, t.BlocksIn(c, 0)[0]);
                };
            }
        }
        // The rest of the register is cleared.
        if (LaneOf(given[0]) is { } one && VectorOf(gives) is { Blocks: 2 } into && one.Width == into.Lane.Width && name.StartsWith("ConvertScalarToVector128", StringComparison.Ordinal))
        {
            return static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) =>
            {
                if (!t.AskForInstructions(c, s, ref at)) return;
                ModelValue only = t._values.Resize(t.NumberIn(c, 0), 64, signed: false);
                t.PushVector(c, s, i => i == 0 ? only : t._values.Literal(64, 0));
            };
        }
        return null;
    }

    /// <summary>The product of two numbers with all its bits, or the division of a number of twice as many.</summary>
    private static Meaning? MeaningOfLongNumbers(CilMethod called, int count) => called.Name switch
    {
        "BigMul" when count == 2 && LaneOf(called.Signature.ParameterTypes[0]) is not null => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) =>
        {
            if (!t.AskForInstructions(c, s, ref at)) return;
            Lane lane = LaneOf(c.Method.Signature.ParameterTypes[0])!.Value;
            ModelValue product = t._values.Binary(ModelOperation.Multiply, t._values.Resize(t.NumberIn(c, 0), 2 * lane.Width, lane.IsSigned), t._values.Resize(t.NumberIn(c, 1), 2 * lane.Width, lane.IsSigned));
            t.PushTwo(c, s, t._values.Resize(product, lane.Width, signed: false), t._values.Resize(t._values.Shift(ModelOperation.UnsignedShiftRight, product, t._values.Literal(32, (ulong)lane.Width)), lane.Width, signed: false));
        },
        "DivRem" when count == 3 && called.Signature.ParameterTypes.All(static p => LaneOf(p) is { IsSigned: false }) => static (MemoryTranslator t, MemoryCall c, MemoryState s, ref StepPlace? at) =>
        {
            if (!t.AskForInstructions(c, s, ref at)) return;
            ModelValue low = t.NumberIn(c, 0), high = t.NumberIn(c, 1), by = t.NumberIn(c, 2);
            int width = low.Type.Width;
            // Where the quotient is too long the processor has an error of its own.
            if (!t.Require(t.UnsignedLess(high, by), ref at, Lost, s)) return;
            ModelValue number = t._values.Binary(ModelOperation.Or, t._values.Shift(ModelOperation.ShiftLeft, t._values.Resize(high, 2 * width, signed: false), t._values.Literal(32, (ulong)width)), t._values.Resize(low, 2 * width, signed: false));
            ModelValue divisor = t._values.Resize(by, 2 * width, signed: false);
            t.PushTwo(c, s, t._values.Resize(t._values.Binary(ModelOperation.UnsignedDivide, number, divisor), width, signed: false), t._values.Resize(t._values.Binary(ModelOperation.UnsignedRemainder, number, divisor), width, signed: false));
        },
        _ => null,
    };

    /// <summary>Pushes a tuple of two numbers.</summary>
    private void PushTwo(MemoryCall call, MemoryState state, ModelValue first, ModelValue second)
    {
        MemoryLayout layout = LayoutOf(call.Method.Signature.ReturnType, call.Instruction);
        if (layout.Leaves is not [{ Name: "Item1" } one, { Name: "Item2" } two] || one.Width != first.Type.Width || two.Width != second.Type.Width) throw Refuse($"the method {call.Method.Display}", call.Instruction);
        Push(state, OnStack(layout, [first, second], call.Instruction) with { Source = ValueSource.Own });
    }
}
