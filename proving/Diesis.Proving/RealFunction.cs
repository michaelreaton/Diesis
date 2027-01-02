// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Collections.Immutable;
using System.Linq;

namespace Diesis.Proving;

/// <summary>
/// A calculation with <c>double</c>, <c>float</c>, <c>decimal</c> or <c>BigInteger</c>, a count of bits, or a question about a character or the processor. Of those with <c>double</c> and <c>float</c>, and of <c>/</c> and <c>%</c> with <c>decimal</c>, the Lean library
/// knows no more than that they are calculations, and of the processor and the kind of a character no more than that the answer is always the same. The others are written out there.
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
        .. new[] { 8, 16, 32, 64 }.Select(static w => new RealFunction($"Dotnet.BitOperations.crc32C{w}", [ModelType.Bits32, ModelType.Bits(w)], ModelType.Bits32, false)),
        .. new[] { 32, 64 }.SelectMany(static w => new[] { "gather", "scatter" }.Select(n => new RealFunction($"Dotnet.BitOperations.{n}{w}", [ModelType.Bits(w), ModelType.Bits(w)], ModelType.Bits(w), false))),
        .. OfMemory(),
        .. OfVectors(),
        .. OfTexts(),
        new("Dotnet.Processor.has", [ModelType.Text], ModelType.Bool, false),
        new("Dotnet.Processor.pageSize", [], ModelType.Bits32, false),
        new("Dotnet.oldestGeneration", [], ModelType.Bits32, false),
        new("Dotnet.Processor.bmi2X64", [], ModelType.Bool, false),
    ];

    /// <summary>What the library has for a memory. An object, a cell of it and an offset in bytes are three numbers.</summary>
    private static IEnumerable<RealFunction> OfMemory()
    {
        ModelType memory = ModelType.Memory, number = ModelType.Bits64, name = ModelType.Text;
        ModelType place = ModelType.TupleOf([number, number, number]), units = ModelType.ArrayOf(ModelType.Bits16), bytes = ModelType.ArrayOf(ModelType.Bits8);
        foreach (int width in new[] { 8, 16, 32, 64, 128 })
        {
            yield return Make($"read{width}", ModelType.Bits(width), number, number, number);
            yield return Make($"write{width}", memory, number, number, number, ModelType.Bits(width));
        }
        yield return Make("readObject", number, number, number);
        yield return Make("writeObject", memory, number, number, number);
        yield return Make("readPlace", place, number, number);
        yield return Make("writePlace", memory, number, number, place);
        yield return Make("holds", ModelType.Bool, number, number, number, number);
        yield return Make("holdsObject", ModelType.Bool, number, number, number);
        yield return Make("holdsPlace", ModelType.Bool, number, number, number);
        yield return Make("ask", memory);
        yield return Make("askUnless", memory, ModelType.Bool);
        yield return Make("says", ModelType.Bool, name);
        yield return Make("answer64", number, name);
        yield return Make("addressOf", number, number, number);
        yield return Make("forget", memory, number, number, number, number);
        yield return Make("forgetCells", memory, number, number, number);
        yield return Make("learnObject", memory, number, number, number);
        yield return Make("learnNumber", memory, number, number, number, number);
        yield return Make("overlaid", memory, number, number, number, number, number, number, number);
        yield return Make("forgetSome", memory, number, number, number);
        yield return Make("overlaidCells", memory, number, number, number, number, number);
        yield return Make("copy", memory, number, number, number, number, number, number, number);
        yield return Make("clear", memory, number, number, number, number);
        yield return Make("sameBytes", ModelType.Bool, number, number, number, number, number, number, number);
        yield return Make("holdsCells", ModelType.Bool, number, name, number, number, number, number);
        yield return Make("copyCells", memory, number, number, number, number, number);
        yield return Make("clearCells", memory, number, number, number, ModelType.Cells);
        yield return Make("sameText", ModelType.Bool, number, number);
        yield return Make("isKind", ModelType.Bool, number, name, ModelType.Names, ModelType.Names);
        yield return Make("length", ModelType.Bits32, number);
        yield return Make("isOf", ModelType.Bool, number, name);
        yield return Make("next", number);
        yield return Make("top", number);
        yield return new("Dotnet.staticsOf", [name], number, false);
        yield return new("Dotnet.literal", [name, ModelType.Characters], number, false);
        yield return new("Dotnet.onceSet", [name, number], number, false);
        yield return new("Dotnet.identityHash", [number], ModelType.Bits32, false);
        yield return Make("givenText", number);
        yield return Make("giveText", memory);
        yield return Make("addObject", memory, name, ModelType.Cells);
        yield return Make("addObjectFrom", memory, name, number, ModelType.Cells);
        yield return Make("addNumbers", memory, name, number, ModelType.Bits32);
        yield return Make("addArray", memory, name, ModelType.Cells, ModelType.Bits32);
        yield return Make("addThrown", memory, name);
        yield return Make("push", memory, ModelType.Cells);
        yield return Make("pop", memory, number);
        yield return Make("pushBytes", memory, number);
        yield return Make("addBlock", memory, number);
        yield return Make("freeBlock", memory, number);
        yield return Make("sizeOfBlock", number, number);
        yield return Make("drop", memory, number);
        yield return new("Dotnet.dataOf", [name], number, false);
        yield return Make("withData", memory, name, ModelType.Cells);
        yield return Make("addCopy", memory, number);
        yield return Make("addDelegate", memory, name, number, name);
        yield return Make("isCode", ModelType.Bool, number, name);
        yield return Make("callsOne", ModelType.Bool, number);
        yield return Make("callAt", number, number, ModelType.Bits32);
        yield return Make("isSameDelegate", ModelType.Bool, number, number);
        yield return Make("addCombined", memory, number, number);
        yield return Make("withoutCalls", number, number, number);
        yield return Make("removeCalls", memory, number, number);
        yield return Make("addCallList", memory, number);
        yield return Make("hashOfDelegate", ModelType.Bits32, number);
        yield return Make("canHold", ModelType.Bool, number, number);
        yield return Make("fitting", number, number, number, number, number);
        yield return Make("isBelowTypeOf", ModelType.Bool, number, number);
        yield return Make("holdsObjects", ModelType.Bool, number, name, number, number, number);
        yield return Make("enter", memory, number);
        yield return Make("exit", memory, number);
        yield return Make("isEntered", ModelType.Bool, number);
        yield return Make("newHandle", number);
        yield return Make("newGCHandle", number);
        yield return Make("setHandle", memory, number, number, number);
        yield return Make("freeHandle", memory, number);
        yield return Make("isHandle", ModelType.Bool, number);
        yield return Make("targetOf", number, number);
        yield return Make("dependentOf", number, number);
        yield return Make("keep", memory, memory, number);
        yield return Make("keepAll", memory, memory);
        yield return Make("keepCells", memory, memory, number, number, number);
        yield return Make("addBlankText", memory, ModelType.Bits32);
        yield return Make("finishText", memory, number);
        yield return new("Dotnet.bytesOf", [name], ModelType.Bits32, false);
        yield return Make("fill", memory, number, number, number, number, number, number);
        yield return new("Dotnet.Memory.isBelow", [name, name], ModelType.Bool, false);
        yield return new("Dotnet.typeOf", [name], number, false);
        yield return new("Dotnet.typeSays", [number, name, number], ModelType.Bool, false);
        yield return new("Dotnet.typeGives", [number, name], number, false);
        yield return new("Dotnet.typeText", [number, name], units, false);
        yield return Make("typeOf", number, number);
        yield return Make("addArrayOf", memory, number, ModelType.Bits32);
        yield return Make("isSameType", ModelType.Bool, number, number);
        yield return Make("placeAt", place, number);
        yield return Make("forgetKept", memory, number);
        yield return Make("virtualCode", name, number, name);
        yield return Make("setDimension", memory, number, number, ModelType.Bits32);
        yield return Make("threadNumber", ModelType.Bits32);
        yield return Make("dimension", ModelType.Bits32, number, number);
        yield return Make("firstIndex", ModelType.Bits32, number, number);
        yield return Make("writeDouble", memory, number, number, number, ModelType.Double);
        yield return Make("writeSingle", memory, number, number, number, ModelType.Single);
        yield return Make("bitsOfDouble", number, ModelType.Double);
        yield return Make("bitsOfSingle", ModelType.Bits32, ModelType.Single);
        yield return Make("tellNumber", memory, number);
        yield return Make("tellWide", memory, ModelType.Bits128);
        yield return Make("tellDouble", memory, ModelType.Double);
        yield return Make("tellSingle", memory, ModelType.Single);
        yield return Make("tellName", memory, name);
        yield return Make("tellMemory", memory, memory);
        yield return Make("pushArray", memory, name, ModelType.Cells, ModelType.Bits32);
        yield return Make("unitsOf", units, number);
        yield return Make("unitsAt", units, number, number, number, ModelType.Bits32);
        yield return Make("addText", memory, ModelType.Characters);
        yield return Make("madeText", number, units);
        yield return Make("makeText", memory, units);
        yield return Make("unknownText", ModelType.Characters);
        yield return Make("writeUnits", memory, number, number, number, units);
        yield return Make("withText", memory, number, units);
        yield return Make("bytesAt", bytes, number, number, number, ModelType.Bits32);
        yield return Make("writeBytes", memory, number, number, number, bytes);
        yield return Make("addBytes", memory, bytes);
        yield return Make("addUnits", memory, units);
        yield return Make("keptName", number, name, units);
        yield return Make("keptTypeText", number, number, name);
        yield return Make("enumText", number, name, units, ModelType.ArrayOf(number), ModelType.Bool, number, number);
        yield return Make("makeEnumText", memory, name, units, ModelType.ArrayOf(number), ModelType.Bool, number, number, units);
        yield return Make("makeWrittenNumber", memory, number, units);
        yield return Make("numberText", number, number);
        yield return Make("makeNumberText", memory, number);
        yield return Make("currentCulture", number);
        yield return Make("currentNumbers", number);
        yield return Make("numbersOf", number, number);
        yield return Make("datesOf", number, number);
        yield return Make("localZone", number, number);
        yield return Make("dateInCulture", ModelType.TupleOf([ModelType.Bits32, units]), number, units, number, number);
        yield return Make("lettersOf", number, number);
        yield return Make("orderOf", number, number);
        yield return Make("hasPlainLetters", ModelType.Bool, number);
        yield return Make("inCase", units, number, ModelType.Bool, units);
        yield return Make("isInCase", ModelType.Bool, number, ModelType.Bool, units);
        yield return Make("letterInCase", ModelType.Bits16, number, ModelType.Bool, ModelType.Bits16);
        yield return Make("compareTexts", ModelType.Bits32, number, ModelType.Bits32, units, units);
        yield return Make("beginsWith", ModelType.Bool, number, ModelType.Bits32, ModelType.Bool, units, units);
        yield return Make("indexInCulture", ModelType.Bits32, number, ModelType.Bits32, ModelType.Bool, units, units);
        yield return Make("lengthInCulture", ModelType.Bits32, number, ModelType.Bits32, ModelType.Bool, ModelType.Bool, units, units);

        RealFunction Make(string function, ModelType result, params ModelType[] arguments) => new("Dotnet.Memory." + function, [memory, .. arguments], result, false);
    }

    /// <summary>What the library has for the characters of a text that is made of others and of numbers.</summary>
    private static IEnumerable<RealFunction> OfTexts()
    {
        ModelType units = ModelType.ArrayOf(ModelType.Bits16), bytes = ModelType.ArrayOf(ModelType.Bits8);
        yield return new("Dotnet.emptyText", [], ModelType.Bits64, false);
        yield return new("Dotnet.invariantNumbers", [], ModelType.Bits64, false);
        yield return new("Dotnet.encoded", [ModelType.Bits32, units, units], bytes, false);
        yield return new("Dotnet.hasNoCode", [ModelType.Bits32, units], ModelType.Bool, false);
        yield return new("Dotnet.encodedInto", [ModelType.Bits32, ModelType.Bool, units, ModelType.Bits32, units], ModelType.TupleOf([ModelType.Bits32, bytes]), false);
        yield return new("Dotnet.decoded", [ModelType.Bits32, units, bytes], units, false);
        yield return new("Dotnet.isBroken", [ModelType.Bits32, bytes], ModelType.Bool, false);
        yield return new("Dotnet.decodedInto", [ModelType.Bits32, ModelType.Bool, units, ModelType.Bits32, bytes], ModelType.TupleOf([ModelType.Bits32, units]), false);
        yield return new("Dotnet.areTooMany", [bytes], ModelType.Bool, false);
        yield return new("Dotnet.areTooManyUnits", [units], ModelType.Bool, false);
        yield return new("Dotnet.dateUnits", [units, ModelType.Bits64, ModelType.Bits64], units, false);
        yield return new("Dotnet.spanUnits", [ModelType.Bits32, ModelType.Bits64], units, false);
        yield return new("Dotnet.spanInFormat", [units, ModelType.Bits64], units, false);
        yield return new("Dotnet.hasZero", [units], ModelType.Bool, false);
        yield return new("Dotnet.toBase64", [ModelType.Bool, ModelType.Bool, bytes], units, false);
        yield return new("Dotnet.fromBase64", [ModelType.Bool, units], ModelType.TupleOf([ModelType.Bool, bytes]), false);
        yield return new("Dotnet.toHex", [ModelType.Bool, bytes], units, false);
        yield return new("Dotnet.fromHex", [units], ModelType.TupleOf([ModelType.Bool, bytes]), false);
        yield return new("Dotnet.enumUnits", [units, ModelType.ArrayOf(ModelType.Bits64), ModelType.Bool, ModelType.Bits64, units], units, false);
        yield return new("Dotnet.isAmong", [ModelType.ArrayOf(ModelType.Bits64), ModelType.Bits64], ModelType.Bool, false);
        yield return new("Dotnet.readEnum", [units, ModelType.ArrayOf(ModelType.Bits64), ModelType.Bool, ModelType.Bits32, ModelType.Bool, units], ModelType.TupleOf([ModelType.Bits32, ModelType.Bits64]), false);
        yield return new("Dotnet.readWhole", [ModelType.Bool, ModelType.Bits32, ModelType.Bool, ModelType.Bits32, ModelType.Bool, ModelType.Bool, units, units, units], ModelType.TupleOf([ModelType.Bits32, ModelType.Bits64, ModelType.Bits32]), false);
        yield return new("Dotnet.invariantDates", [], ModelType.Bits64, false);
        yield return new("Dotnet.decimal", [ModelType.Bits64, ModelType.Bits32], units, false);
        yield return new("Dotnet.hexadecimal", [ModelType.Bits64, ModelType.Bool, ModelType.Bits32], units, false);
        yield return new("Dotnet.binary", [ModelType.Bits64, ModelType.Bits32], units, false);
        yield return new("Dotnet.signed", [units, ModelType.Bits64, ModelType.Bits32], units, false);
        yield return new("Dotnet.aligned", [units, ModelType.Bits32], units, false);
        yield return new("Dotnet.spaces", [units, ModelType.Bits32], units, false);
        yield return new("Dotnet.inCase", [ModelType.Bool, units], units, false);
        yield return new("Dotnet.isInCase", [ModelType.Bool, units], ModelType.Bool, false);
        yield return new("Dotnet.letterInCase", [ModelType.Bool, ModelType.Bits16], ModelType.Bits16, false);
        yield return new("Dotnet.ordinalLetter", [ModelType.Bool, ModelType.Bits16], ModelType.Bits16, false);
        yield return new("Dotnet.unicodeLetter", [ModelType.Bool, ModelType.Bits32], ModelType.Bits32, false);
        yield return new("Dotnet.ordinalInCase", [ModelType.Bool, units], units, false);
        yield return new("Dotnet.compareUnits", [units, units], ModelType.Bits32, false);
        yield return new("Dotnet.sameLetters", [units, units], ModelType.Bool, false);
        yield return new("Dotnet.indexOfUnits", [ModelType.Bool, units, units], ModelType.Bits32, false);
        yield return new("Dotnet.indexOfLetters", [ModelType.Bool, units, units], ModelType.Bits32, false);
    }

    /// <summary>What the library has for the numbers of 8, 16 or 32 bits in a block of 64 bits.</summary>
    private static IEnumerable<RealFunction> OfVectors()
    {
        ModelType block = ModelType.Bits64;
        foreach (int width in new[] { 8, 16, 32 })
        {
            foreach (string name in new[] { "add", "sub", "mul", "eq", "ult", "slt" }) yield return new($"Dotnet.Vector.{name}{width}", [block, block], block, false);
            foreach (string name in new[] { "shl", "ushr", "sshr" }) yield return new($"Dotnet.Vector.{name}{width}", [block, ModelType.Bits32], block, false);
            yield return new($"Dotnet.Vector.all{width}", [ModelType.Bits(width)], block, false);
            yield return new($"Dotnet.Vector.signs{width}", [block], block, false);
        }
        yield return new("Dotnet.Vector.pick8", [block, block, block], block, false);
        foreach (string name in new[] { "sumsOfBytes", "sumsOfWords", "distances" }) yield return new($"Dotnet.Instruction.{name}", [block, block], block, false);
        yield return new("Dotnet.Instruction.carryless", [block, block], ModelType.Bits128, false);
        foreach (string name in new[] { "aesEncrypt", "aesEncryptLast", "aesDecrypt", "aesDecryptLast", "aesInverseMix" }) yield return new($"Dotnet.Instruction.{name}", [ModelType.Bits128], ModelType.Bits128, false);
        yield return new("Dotnet.Instruction.aesKeygen", [ModelType.Bits128, ModelType.Bits(8)], ModelType.Bits128, false);
    }

    /// <summary>What the library has for a memory.</summary>
    public static RealFunction OfMemory(string name) => ByName["Dotnet.Memory." + name];

    /// <summary>A function by its whole name in Lean.</summary>
    public static RealFunction Named(string name) => ByName[name];

    /// <summary>The number of the <c>UnicodeCategory</c> of a character, by the number that the character has.</summary>
    public static RealFunction UnicodeCategory => ByName["Dotnet.Unicode.category"];

    /// <summary>Whether a character is white space.</summary>
    public static RealFunction IsWhiteSpace => ByName["Dotnet.Unicode.isWhiteSpace"];

    /// <summary>Whether the processor has the instructions of <c>Bmi2.X64</c>.</summary>
    public static RealFunction HasBmi2X64 => All[^1];

    private static readonly Dictionary<string, RealFunction> ByName = All.ToDictionary(static f => f.Name);

    /// <summary>The function that a method of <c>Math</c> is, when all that it is given and what it gives are real numbers of one type.</summary>
    /// <param name="method">The name of the method.</param>
    /// <param name="count">How many numbers it is given.</param>
    /// <returns>Null when the library has none.</returns>
    public static string? OfMath(string method, int count) => (method, count) switch
    {
        ("Abs" or "Sqrt" or "Floor" or "Ceiling" or "Truncate" or "Round" or "Exp" or "Log" or "Log10" or "Log2" or "Cbrt" or "Sin" or "Cos" or "Tan" or "Asin" or "Acos" or "Atan" or "Sinh" or "Cosh" or "Tanh", 1)
            or ("Pow" or "Atan2" or "Max" or "Min", 2) => method.ToLowerInvariant(),
        _ => null,
    };

    /// <param name="type">Which kind of number it is about.</param>
    /// <param name="name">Its name in Lean without that of the type.</param>
    public static RealFunction Of(ModelType type, string name) => ByName[$"{type.Name}.{name}"];

    /// <summary>A count of bits: <c>popCount</c>, <c>leadingZeros</c> or <c>trailingZeros</c> of a number with 32 or 64 bits.</summary>
    public static RealFunction OfBits(string name, int width) => ByName[$"Dotnet.BitOperations.{name}{width}"];

    /// <summary>What is calculated with a <c>double</c> and in the same way with a <c>float</c>.</summary>
    private static IEnumerable<RealFunction> Floating(ModelType type) =>
    [
        .. Same(type, 2, false, "add", "sub", "mul", "div", "rem", "max", "min", "pow", "atan2"),
        .. Same(type, 3, false, "fma"),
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
