// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Numerics;

namespace Diesis.Proving;

/// <summary>
/// Looks for values that break a claim: the edges of each type, the numbers that stand in the code and their neighbours, and chance. It follows the model, so no code of the
/// user runs. That nothing is found says nothing.
/// </summary>
internal sealed partial class ClaimSearch
{
    /// <summary>No array of a search is longer, so that a loop in a loop still ends in time.</summary>
    private const int LongestArray = 600;

    private const int MostSimpler = 1_000;

    /// <summary>
    /// White space, letters, digits and signs, with some above the first 256 of each kind that <c>char</c> has a question for. A character that is drawn blindly is seldom one of them.
    /// </summary>
    private static readonly UInt128[] OfEachKind = [.. " \t\u00850a_-+(\u00a0\u00e9\u00c9\u0301\u03a3\u03c3\u0663\u1680\u2003\u2014\u2028\u20ac\u2167\u3000\u4e2d".Select(static c => (UInt128)c)];

    private readonly MethodClaim _claim;
    private readonly Random _random = new(20_26);
    private readonly List<UInt128> _numbers = [];
    private readonly List<double> _reals = [0, 1, -1, 0.5, 2, 100, -0.0, 1e-9, 1e9, double.MaxValue, double.NaN, double.PositiveInfinity];

    public ClaimSearch(MethodClaim claim)
    {
        _claim = claim;
        var numbers = new HashSet<UInt128>();
        foreach (ModelValue value in claim.Models.Methods.Select(static m => m.Model).Append(claim.First).Concat(claim.Test?.Steps is { } steps ? [steps.Round] : []).Distinct().SelectMany(static m => ValuesIn(m.Root)))
        {
            if (value.IsLiteral)
            {
                numbers.Add(value.Literal);
                if (value.Type.IsBits && value.Type.Width == 16 && !_letters.Contains((char)value.Literal)) _letters.Add((char)value.Literal);
            }
            else if (value.Operation == ModelOperation.Real && value.Type == ModelType.Double) _reals.Add(BitConverter.UInt64BitsToDouble((ulong)value.Arguments[0].Literal));
            else if (value.Operation == ModelOperation.Real && value.Type == ModelType.Single) _reals.Add(BitConverter.UInt32BitsToSingle((uint)value.Arguments[0].Literal));
            else if (value.Operation == ModelOperation.Calculate && RealFunction.All[(int)value.Literal] is var asked && (asked == RealFunction.IsWhiteSpace || asked == RealFunction.UnicodeCategory)) numbers.UnionWith(OfEachKind);
            else if (value.Operation == ModelOperation.Calculate && RealFunction.All[(int)value.Literal] is var compares && compares.ComparesTexts) _ignoresCase = true;
            else if (value is { Operation: ModelOperation.Text, Name: { } text } && (value.Type == ModelType.Characters || value.Type == ModelType.Text)) _texts.Add(text);
        }
        foreach (ClaimLimit limit in claim.Limits)
            if (limit.Edge is var (_, number)) numbers.Add((UInt128)(number & ((BigInteger.One << 128) - 1)));
        _numbers.AddRange(numbers);
    }

    /// <summary>How many inputs were tried.</summary>
    public long Tried { get; private set; }

    /// <summary>Every value in the steps of a method, each once.</summary>
    public static IEnumerable<ModelValue> ValuesIn(StepPlace root)
    {
        var seen = new HashSet<ModelValue>();
        var places = new Stack<StepPlace>([root]);
        var open = new Stack<ModelValue>();
        while (places.TryPop(out StepPlace? place))
        {
            foreach (ModelValue value in place.Step.Values) open.Push(value);
            if (place.Step is LoopStep loop) places.Push(loop.Round);
            foreach (StepPlace next in place.Step.Places) places.Push(next);
            while (open.TryPop(out ModelValue? value))
            {
                if (!seen.Add(value)) continue;
                yield return value;
                foreach (ModelValue argument in value.Arguments) open.Push(argument);
            }
        }
    }

    /// <summary>Values that break the claim, as simple as could be found, with what goes wrong. Null when none of so many inputs breaks it.</summary>
    /// <param name="most">A number and not a time, so that a slow machine answers the same as a fast one.</param>
    public (object[] Values, string Wrong)? Run(int most)
    {
        // A few shapes of each size first, then larger ones.
        for (int i = 0; i < most; i++)
        {
            int size = i < 200 ? 3 : (i % 50) switch { 0 => _claim.Kind == ClaimKind.FirstPart ? LongestArray / 4 : LongestArray, < 6 => 40, _ => 6 };
            object[] values = new object[_claim.Inputs.Count];
            _made.Clear();
            for (int k = 0; k < values.Length; k++) values[k] = Any(_claim.Inputs[k].Type, size, k, values);
            if (!_claim.IsMeant(values)) continue;
            Tried++;
            if (_claim.Breaks(values) is { } wrong) return Simplest(values, wrong);
        }
        return null;
    }

    // ---- values ---------------------------------------------------------------------------

    /// <summary>Some value of a type.</summary>
    public object Any(ModelType type) => Any(type, 6, -1, null);

    /// <param name="type">What kind of value.</param>
    /// <param name="size">How long an array may be.</param>
    /// <param name="number">Which input it is for, or -1 for a part of one.</param>
    /// <param name="before">The inputs that have a value already. A claim often breaks when two of them are equal or neighbours.</param>
    private object Any(ModelType type, int size, int number, object[]? before)
    {
        switch (type.Kind)
        {
            case ModelTypeKind.Bool:
                return _random.Next(2) == 0;
            case ModelTypeKind.Real when type == ModelType.Single:
                return (float)(double)Any(ModelType.Double, size, number, before);
            case ModelTypeKind.Real when type == ModelType.Double:
                return _random.Next(4) switch { 0 => _reals[_random.Next(_reals.Count)], 1 => _random.NextDouble() * 200 - 100, _ => (double)_random.Next(-10, 100) };
            case ModelTypeKind.Real when type == ModelType.BigInteger:
                // Small ones, and the neighbours of a power of two, where another type or a limit ends.
                return _random.Next(2) == 0 ? (BigInteger)_random.Next(-10, 100) : (BigInteger.One << _random.Next(300)) * (_random.Next(2) == 0 ? 1 : -1) + _random.Next(-2, 3);
            case ModelTypeKind.Real:
                // Also with more digits behind the point than a price has, and exact halves: that is where rounding begins.
                return _random.Next(5) switch
                {
                    0 or 1 => new decimal(_random.Next(-100_000, 100_000)) / 100,
                    2 => new decimal(_random.Next(10_000) * 10 + _random.Next(4, 7), 0, 0, _random.Next(2) == 0, (byte)_random.Next(1, 7)),
                    _ => (decimal)_random.Next(-10, 100),
                };
            case ModelTypeKind.Array:
            {
                int length = _random.Next(5) == 0 ? LengthLikeANumber(size) : _random.Next(size + 1);
                // Two arrays of one length are what most methods want.
                if (before is not null && _random.Next(4) != 0 && before.Take(Math.Max(number, 0)).OfType<object[]>().FirstOrDefault() is { } other) length = other.Length;
                var elements = new object[length];
                for (int i = 0; i < length; i++) elements[i] = i > 0 && _random.Next(6) == 0 ? elements[_random.Next(i)] : Any(type.Element!, Math.Min(size, 4), -1, null);
                return elements;
            }
            case ModelTypeKind.Optional:
                return new ModelRunner.Perhaps(_random.Next(4) == 0 ? null : Any(type.Element!, Math.Min(size, 4), -1, null));
            case ModelTypeKind.Record or ModelTypeKind.Tuple:
            {
                // Two that are equal, or differ in one part only. With several parts, chance alone seldom makes them.
                if (before is not null && number > 0 && before.Take(number).Where((_, i) => _claim.Inputs[i].Type == type).OfType<object[]>().ToArray() is { Length: > 0 } others && _random.Next(3) == 0)
                {
                    object[] like = [.. others[_random.Next(others.Length)]];
                    if (like.Length > 0 && _random.Next(2) == 0 && _random.Next(like.Length) is var at) like[at] = Any(type.Parts[at].Type, Math.Min(size, 4), -1, null);
                    return ThatCanBe(type, like);
                }
                return ThatCanBe(type, [.. type.Parts.Select(p => Any(p.Type, Math.Min(size, 4), -1, null))]);
            }
            case ModelTypeKind.Bits:
                return Bits(type.Width, number, before);
            case ModelTypeKind.Characters:
                return AnyText(size);
            // The key of a dictionary. It is never null.
            case ModelTypeKind.Text:
                return AnyText(size) as string ?? "";
            case ModelTypeKind.Unit:
                return Array.Empty<object>();
            default:
                throw new InvalidOperationException($"No value of the kind {type.Kind}.");
        }
    }

    /// <summary>An <c>int?</c> without a value has the default there in .NET. What breaks a claim with something else there is no example against it.</summary>
    private static object[] ThatCanBe(ModelType type, object[] parts) => type.Record is { IsNullable: true } && parts[0] is false ? [false, ModelRunner.Value(new ModelValues().Zero(type.Parts[1].Type), [])] : parts;

    private int LengthLikeANumber(int size)
    {
        if (_numbers.Count == 0) return size;
        UInt128 number = _numbers[_random.Next(_numbers.Count)];
        return number <= LongestArray ? Math.Clamp((int)number + _random.Next(-1, 2), 0, LongestArray) : size;
    }

    private UInt128 Bits(int width, int number, object[]? before)
    {
        UInt128 all = width == 128 ? UInt128.MaxValue : (UInt128.One << width) - 1;
        UInt128 value;
        if (before is not null && _random.Next(6) == 0 && before.Take(number).Where((_, i) => _claim.Inputs[i].Type.IsBits).ToArray() is { Length: > 0 } others)
            value = (UInt128)others[_random.Next(others.Length)] + (UInt128)(Int128)_random.Next(-2, 3);
        else if (_claim.Limits.Count > 0 && _random.Next(3) == 0 && Between(number) is { } inside) value = inside;
        else
        {
            value = _random.Next(6) switch
            {
                0 => (UInt128)(Int128)_random.Next(-3, 4),
                1 => (UInt128)(Int128)_random.Next(-200, 201),
                2 => (UInt128.One << (width - 1)) + (UInt128)(Int128)_random.Next(-2, 3),
                3 when _numbers.Count > 0 => _numbers[_random.Next(_numbers.Count)] + (UInt128)(Int128)_random.Next(-1, 2),
                // As many bits as chance will have it, so that numbers of every size come.
                4 => Whole() >> _random.Next(128 - width, 128),
                _ => Whole(),
            };
            if (_random.Next(8) == 0) value = UInt128.Zero - value;
        }
        return value & all;
    }

    private UInt128 Whole() => new((ulong)_random.NextInt64(long.MinValue, long.MaxValue), (ulong)_random.NextInt64(long.MinValue, long.MaxValue));

    /// <summary>A number between the limits of an input.</summary>
    private UInt128? Between(int input)
    {
        if (input < 0) return null;
        BigInteger[] edges = [.. _claim.Limits.Select(static l => l.Edge).OfType<(int Input, BigInteger Number)>().Where(e => e.Input == input).Select(static e => e.Number)];
        if (edges.Length < 2) return null;
        BigInteger low = edges.Min(), wide = edges.Max() - low + 1;
        return (UInt128)((low + (BigInteger)Whole() % wide) & ((BigInteger.One << 128) - 1));
    }

    // ---- simpler ones ---------------------------------------------------------------------

    private (object[] Values, string Wrong) Simplest(object[] values, string wrong)
    {
        bool better = true;
        int tries = 0;
        while (better && tries < MostSimpler)
        {
            better = false;
            for (int k = 0; k < values.Length && !better; k++)
            {
                foreach (object simpler in Simpler(values[k], _claim.Inputs[k].Type))
                {
                    if (++tries > MostSimpler) break;
                    object[] changed = [.. values];
                    changed[k] = simpler;
                    if (!_claim.IsMeant(changed) || _claim.Breaks(changed) is not { } still) continue;
                    (values, wrong, better) = (changed, still, true);
                    break;
                }
            }
        }
        return (values, wrong);
    }

    /// <summary>Values that a person reads more easily than this one, the simplest first.</summary>
    private static IEnumerable<object> Simpler(object value, ModelType type)
    {
        switch (value)
        {
            case true:
                yield return false;
                break;
            case string text:
                foreach (string simpler in SimplerTexts(text)) yield return simpler;
                break;
            case var nothing when nothing == ModelRunner.NoText:
                yield return "";
                break;
            case double real when real != 0:
                yield return 0.0;
                if (real != 1) yield return 1.0;
                if (double.IsFinite(real) && real != Math.Truncate(real)) yield return Math.Truncate(real);
                if (Math.Abs(real) > 2 && double.IsFinite(real)) yield return Math.Truncate(real / 2);
                break;
            case BigInteger whole when !whole.IsZero:
                yield return BigInteger.Zero;
                if (whole != 1) yield return BigInteger.One;
                if (BigInteger.Abs(whole) > 2) yield return whole / 2;
                if (BigInteger.Abs(whole) > 1) yield return whole - whole.Sign;
                break;
            case decimal real when real != 0:
                yield return 0m;
                if (real != 1) yield return 1m;
                if (real != Math.Truncate(real)) yield return Math.Truncate(real);
                if (Math.Abs(real) > 2) yield return Math.Truncate(real / 2);
                break;
            case UInt128 bits:
            {
                // Smaller is simpler, on both sides of zero.
                UInt128 all = type.Width == 128 ? UInt128.MaxValue : (UInt128.One << type.Width) - 1;
                Int128 number = (Int128)(bits << (128 - type.Width)) >> (128 - type.Width);
                for (Int128 part = number; part != 0; part /= 2) yield return (UInt128)(number - part) & all;
                break;
            }
            case ModelRunner.Perhaps { Content: { } content }:
                yield return new ModelRunner.Perhaps(null);
                foreach (object simpler in Simpler(content, type.Element!)) yield return new ModelRunner.Perhaps(simpler);
                break;
            case object[] elements when type.Kind == ModelTypeKind.Array:
                for (int count = elements.Length; count > 0; count /= 2)
                    for (int from = 0; from + count <= elements.Length; from += count)
                        yield return (object[])[.. elements[..from], .. elements[(from + count)..]];
                // All elements the same: that shows at once whether they matter at all.
                if (elements.Length > 1 && Simpler(elements[^1], type.Element!).Append(elements[^1]).First() is var plain && elements.Any(e => ModelRunner.Text(e) != ModelRunner.Text(plain)))
                {
                    yield return Enumerable.Repeat(plain, elements.Length).ToArray();
                    yield return (object[])[.. Enumerable.Repeat(plain, elements.Length - 1), elements[^1]];
                }
                for (int i = 0; i < Math.Min(elements.Length, 40); i++)
                    foreach (object simpler in Simpler(elements[i], type.Element!))
                        yield return (object[])[.. elements[..i], simpler, .. elements[(i + 1)..]];
                break;
            case object[] parts:
                for (int i = 0; i < parts.Length; i++)
                    foreach (object simpler in Simpler(parts[i], type.Parts[i].Type))
                        yield return ThatCanBe(type, [.. parts[..i], simpler, .. parts[(i + 1)..]]);
                break;
        }
    }
}
