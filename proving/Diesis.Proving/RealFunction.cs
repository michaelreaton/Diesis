// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Collections.Immutable;
using System.Linq;

namespace Diesis.Proving;

/// <summary>
/// A calculation with <c>double</c>, <c>float</c>, <c>decimal</c> or <c>BigInteger</c>, a count of bits, or a question about a character or the processor. Of those with <c>double</c> and <c>float</c>, and of <c>/</c> and <c>%</c> with <c>decimal</c>, the Lean library
/// knows no more than that they are calculations, and of the processor, the kind of a character and the upper case of one outside of ASCII no more than that the answer is always the same. The others are written out there.
/// </summary>
/// <param name="Name">Its name in Lean.</param>
/// <param name="Arguments">The types of what it is given.</param>
/// <param name="Result">The type of what it gives.</param>
/// <param name="CanFail">Whether it may end with an exception.</param>
internal sealed record RealFunction(string Name, ImmutableArray<ModelType> Arguments, ModelType Result, bool CanFail)
{
    public static readonly ImmutableArray<RealFunction> All =
    [
        .. Floating(ModelType.Double),
        .. Floating(ModelType.Single),
        new("Dotnet.Double.ofSingle", [ModelType.Single], ModelType.Double, false),
        new("Dotnet.Single.ofDouble", [ModelType.Double], ModelType.Single, false),
        new("Dotnet.Single.ofBits", [ModelType.Bits32], ModelType.Single, false),
        .. Same(ModelType.Decimal, 2, true, "add", "sub", "mul", "div", "rem"),
        .. Same(ModelType.Decimal, 1, false, "neg", "abs", "floor", "ceiling", "truncate", "round"),
        .. new[] { "eq", "lt" }.Select(static n => new RealFunction("Dotnet.Decimal." + n, [ModelType.Decimal, ModelType.Decimal], ModelType.Bool, false)),
        new("Dotnet.Decimal.ofInt64", [ModelType.Bits64], ModelType.Decimal, false),
        new("Dotnet.Decimal.ofUInt64", [ModelType.Bits64], ModelType.Decimal, false),
        new("Dotnet.Decimal.toInt32", [ModelType.Decimal], ModelType.Bits32, true),
        new("Dotnet.Decimal.toInt64", [ModelType.Decimal], ModelType.Bits64, true),
        new("Dotnet.Decimal.roundTo", [ModelType.Decimal, ModelType.Bits32], ModelType.Decimal, true),
        new("Dotnet.Decimal.roundWith", [ModelType.Decimal, ModelType.Bits32, ModelType.Bits32], ModelType.Decimal, true),
        .. Same(ModelType.BigInteger, 2, true, "add", "sub", "mul", "div", "rem"),
        .. Same(ModelType.BigInteger, 1, false, "neg", "abs"),
        .. new[] { "eq", "lt" }.Select(static n => new RealFunction("Dotnet.BigInteger." + n, [ModelType.BigInteger, ModelType.BigInteger], ModelType.Bool, false)),
        new("Dotnet.BigInteger.isEven", [ModelType.BigInteger], ModelType.Bool, false),
        new("Dotnet.BigInteger.getBitLength", [ModelType.BigInteger], ModelType.Bits64, false),
        new("Dotnet.BigInteger.getByteCount", [ModelType.BigInteger], ModelType.Bits32, false),
        new("Dotnet.BigInteger.getUnsignedByteCount", [ModelType.BigInteger], ModelType.Bits32, true),
        .. Same(ModelType.BigInteger, 2, true, "and", "or", "xor"),
        .. Same(ModelType.BigInteger, 1, true, "not"),
        .. Same(ModelType.BigInteger, 3, true, "modPow"),
        .. new[] { "shl", "shr", "pow" }.Select(static n => new RealFunction("Dotnet.BigInteger." + n, [ModelType.BigInteger, ModelType.Bits32], ModelType.BigInteger, true)),
        new("Dotnet.BigInteger.sign", [ModelType.BigInteger], ModelType.Bits32, false),
        .. Same(ModelType.BigInteger, 2, false, "gcd"),
        .. Same(ModelType.BigInteger, 1, false, "trailingZeroCount"),
        new("Dotnet.BigInteger.ofBytes", [ModelType.ArrayOf(ModelType.Bits(8)), ModelType.Bool, ModelType.Bool], ModelType.BigInteger, true),
        new("Dotnet.BigInteger.toBytes", [ModelType.BigInteger, ModelType.Bool], ModelType.ArrayOf(ModelType.Bits(8)), false),
        new("Dotnet.BigInteger.toUnsignedBytes", [ModelType.BigInteger, ModelType.Bool], ModelType.ArrayOf(ModelType.Bits(8)), true),
        .. new[] { 64, 128 }.SelectMany(static w => new[] { "ofInt", "ofUInt" }.Select(n => new RealFunction($"Dotnet.BigInteger.{n}{w}", [ModelType.Bits(w)], ModelType.BigInteger, false))),
        .. new[] { 8, 16, 32, 64, 128 }.SelectMany(static w => new[] { "toInt", "toUInt" }.Select(n => new RealFunction($"Dotnet.BigInteger.{n}{w}", [ModelType.BigInteger], ModelType.Bits(w), true))),
        new("Dotnet.Double.ofBits", [ModelType.Bits64], ModelType.Double, false),
        .. new[] { 32, 64 }.SelectMany(static w => new[] { "popCount", "leadingZeros", "trailingZeros" }.Select(n => new RealFunction($"Dotnet.BitOperations.{n}{w}", [ModelType.Bits(w)], ModelType.Bits32, false))),
        new("Dotnet.Unicode.category", [ModelType.Bits32], ModelType.Bits32, false),
        new("Dotnet.Unicode.isWhiteSpace", [ModelType.Bits16], ModelType.Bool, false),
        new("Dotnet.Unicode.sameIgnoringCase", [ModelType.ArrayOf(ModelType.Bits16), ModelType.ArrayOf(ModelType.Bits16)], ModelType.Bool, false),
        new("Dotnet.Unicode.compareIgnoringCase", [ModelType.ArrayOf(ModelType.Bits16), ModelType.ArrayOf(ModelType.Bits16)], ModelType.Bits32, false),
        new("Dotnet.Unicode.compareNull", [ModelType.ArrayOf(ModelType.Bits16)], ModelType.Bits32, false),
        new("Dotnet.Unicode.compareWithNull", [ModelType.ArrayOf(ModelType.Bits16)], ModelType.Bits32, false),
        new("Dotnet.Ordinal.compare", [ModelType.ArrayOf(ModelType.Bits16), ModelType.ArrayOf(ModelType.Bits16)], ModelType.Bits32, false),
        new("Dotnet.Ordinal.compareNull", [ModelType.ArrayOf(ModelType.Bits16)], ModelType.Bits32, false),
        new("Dotnet.Ordinal.compareWithNull", [ModelType.ArrayOf(ModelType.Bits16)], ModelType.Bits32, false),
        new("Dotnet.Ordinal.compareSpans", [ModelType.ArrayOf(ModelType.Bits16), ModelType.ArrayOf(ModelType.Bits16)], ModelType.Bits32, false),
        new("Dotnet.Processor.bmi2X64", [], ModelType.Bool, false),
    ];

    /// <summary>The number of the <c>UnicodeCategory</c> of a character, by the number that the character has.</summary>
    public static RealFunction UnicodeCategory => ByName["Dotnet.Unicode.category"];

    /// <summary>Whether a character is white space.</summary>
    public static RealFunction IsWhiteSpace => ByName["Dotnet.Unicode.isWhiteSpace"];

    /// <summary>Whether two arrays of characters are equal for <c>StringComparison.OrdinalIgnoreCase</c>.</summary>
    public static RealFunction SameIgnoringCase => ByName["Dotnet.Unicode.sameIgnoringCase"];

    /// <summary>The number that <c>string.Compare</c> gives for them, and the numbers for null and a text and for a text and null.</summary>
    public static (RealFunction Texts, RealFunction NullFirst, RealFunction NullLast) OrderIgnoringCase => OrderIn("Unicode", "compareIgnoringCase");

    /// <summary>The same with <c>StringComparison.Ordinal</c>.</summary>
    public static (RealFunction Texts, RealFunction NullFirst, RealFunction NullLast) OrderByNumber => OrderIn("Ordinal", "compare");

    /// <summary>For two spans with <c>StringComparison.Ordinal</c> .NET gives other numbers than for two texts, though with the same sign.</summary>
    public static RealFunction OrderOfSpans => ByName["Dotnet.Ordinal.compareSpans"];

    /// <summary>Whether the function compares two texts in one of these ways.</summary>
    public bool ComparesTexts => Name.StartsWith("Dotnet.Ordinal.", StringComparison.Ordinal) || Name is "Dotnet.Unicode.sameIgnoringCase" or "Dotnet.Unicode.compareIgnoringCase" or "Dotnet.Unicode.compareNull" or "Dotnet.Unicode.compareWithNull";

    private static (RealFunction Texts, RealFunction NullFirst, RealFunction NullLast) OrderIn(string space, string texts)
        => (ByName[$"Dotnet.{space}.{texts}"], ByName[$"Dotnet.{space}.compareNull"], ByName[$"Dotnet.{space}.compareWithNull"]);

    /// <summary>Whether the processor has the instructions of <c>Bmi2.X64</c>.</summary>
    public static RealFunction HasBmi2X64 => All[^1];

    private static readonly Dictionary<string, RealFunction> ByName = All.ToDictionary(static f => f.Name);

    /// <param name="type">Which kind of number it is about.</param>
    /// <param name="name">Its name in Lean without that of the type.</param>
    public static RealFunction Of(ModelType type, string name) => ByName[$"{type.Name}.{name}"];

    /// <summary>A count of bits: <c>popCount</c>, <c>leadingZeros</c> or <c>trailingZeros</c> of a number with 32 or 64 bits.</summary>
    public static RealFunction OfBits(string name, int width) => ByName[$"Dotnet.BitOperations.{name}{width}"];

    /// <summary>What is calculated with a <c>double</c> and in the same way with a <c>float</c>.</summary>
    private static IEnumerable<RealFunction> Floating(ModelType type) =>
    [
        .. Same(type, 2, false, "add", "sub", "mul", "div", "rem", "max", "min", "pow", "atan2"),
        .. Same(type, 1, false, "neg", "abs", "sqrt", "floor", "ceiling", "truncate", "round", "exp", "log", "log10", "sin", "cos", "tan", "asin", "acos", "atan", "sinh", "cosh", "tanh", "cbrt", "log2"),
        new($"{type.Name}.sort", [ModelType.ArrayOf(type)], ModelType.ArrayOf(type), false),
        new($"{type.Name}.eq", [type, type], ModelType.Bool, false),
        new($"{type.Name}.lt", [type, type], ModelType.Bool, false),
        new($"{type.Name}.unordered", [type, type], ModelType.Bool, false),
        new($"{type.Name}.isFinite", [type], ModelType.Bool, false),
        new($"{type.Name}.roundTo", [type, ModelType.Bits32], type, true),
        new($"{type.Name}.ofInt64", [ModelType.Bits64], type, false),
        new($"{type.Name}.ofUInt64", [ModelType.Bits64], type, false),
        new($"{type.Name}.toInt32", [type], ModelType.Bits32, false),
        new($"{type.Name}.toInt64", [type], ModelType.Bits64, false),
    ];

    private static IEnumerable<RealFunction> Same(ModelType type, int count, bool canFail, params string[] names)
        => names.Select(n => new RealFunction($"{type.Name}.{n}", [.. Enumerable.Repeat(type, count)], type, canFail));
}
