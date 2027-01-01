// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Globalization;
using System.Linq;
using System.Numerics;
using System.Text.RegularExpressions;

namespace Diesis.Proving;

/// <summary>A comparison that a person has given for the inputs of a claim, as <c>1 &lt;= divisor</c> or <c>a.Length == b.Length</c>. It stands in the statement.</summary>
internal sealed partial class ClaimLimit
{
    private readonly Side _left;
    private readonly Side _right;
    private readonly string _sign;

    /// <summary>One side: an input or its length and a number that is added.</summary>
    private readonly record struct Side(int Input, bool IsLength, BigInteger Number, ClaimInput? About)
    {
        public BigInteger Of(object[] values)
        {
            if (About is null) return Number;
            object value = values[Input];
            if (IsLength) return ((object[])value).Length + Number;
            var bits = (BigInteger)(UInt128)value;
            return Number + (About.IsSigned && bits >> (About.Type.Width - 1) == 1 ? bits - (BigInteger.One << About.Type.Width) : bits);
        }

        public string InLean()
        {
            if (About is null) return Number.Sign < 0 ? $"({Number})" : Number.ToString(CultureInfo.InvariantCulture);
            string name = IsLength ? $"{About.Name}.size" : About.IsSigned ? $"{About.Name}.toInt" : $"{About.Name}.toNat";
            return Number.IsZero ? name : Number.Sign < 0 ? $"{name} - {-Number}" : $"{name} + {Number}";
        }
    }

    private ClaimLimit(Side left, string sign, Side right, string text)
    {
        (_left, _sign, _right) = (left, sign, right);
        Text = text;
    }

    /// <summary>As a person has written it.</summary>
    public string Text { get; }

    /// <summary>The number that an input is compared with, when the other side is only a number.</summary>
    public (int Input, BigInteger Number)? Edge
        => _left.About is not null && !_left.IsLength && _right.About is null ? (_left.Input, _right.Number - _left.Number)
            : _right.About is not null && !_right.IsLength && _left.About is null ? (_right.Input, _left.Number - _right.Number) : null;

    /// <summary>The least or the greatest number that an input can have, when the other side is only a number.</summary>
    public (int Input, BigInteger? Least, BigInteger? Most)? Range
    {
        get
        {
            if (Edge is not var (input, number)) return null;
            string sign = _left.About is not null ? _sign : _sign switch { "<=" => ">=", "<" => ">", ">=" => "<=", ">" => "<", _ => _sign };
            return sign switch { "<=" => (input, null, number), "<" => (input, null, number - 1), ">=" => (input, number, null), ">" => (input, number + 1, null), "==" => (input, number, number), _ => null };
        }
    }

    /// <exception cref="FormatException">It is no comparison of inputs and numbers.</exception>
    public static IReadOnlyList<ClaimLimit> Read(string? text, IReadOnlyList<ClaimInput> inputs)
    {
        var limits = new List<ClaimLimit>();
        foreach (string part in (text ?? "").Split("&&", StringSplitOptions.TrimEntries | StringSplitOptions.RemoveEmptyEntries))
        {
            string[] pieces = [.. Signs().Split(part).Select(static p => p.Trim())];
            if (pieces.Length < 3 || pieces.Length % 2 == 0) throw new FormatException($"\"{part}\" is no comparison.");
            for (int i = 0; i + 2 < pieces.Length; i += 2)
                limits.Add(new ClaimLimit(SideOf(pieces[i], inputs), pieces[i + 1], SideOf(pieces[i + 2], inputs), $"{pieces[i]} {pieces[i + 1]} {pieces[i + 2]}"));
        }
        return limits;
    }

    private static Side SideOf(string text, IReadOnlyList<ClaimInput> inputs)
    {
        string plain = text.Replace("_", "", StringComparison.Ordinal);
        if (BigInteger.TryParse(plain, NumberStyles.AllowLeadingSign, CultureInfo.InvariantCulture, out BigInteger number)) return new Side(-1, false, number, null);
        Match match = Name().Match(text);
        if (match.Success && InputOf(match.Groups["name"].Value, inputs) is var i and >= 0)
        {
            bool isLength = match.Groups["length"].Success;
            BigInteger more = match.Groups["more"].Success ? BigInteger.Parse(match.Groups["more"].Value.Replace(" ", "", StringComparison.Ordinal), NumberStyles.AllowLeadingSign, CultureInfo.InvariantCulture) : 0;
            if (isLength == (inputs[i].Type.Kind == ModelTypeKind.Array) && (isLength || inputs[i].Type.IsBits)) return new Side(i, isLength, more, inputs[i]);
        }
        throw new FormatException($"\"{text}\" is neither a whole number nor one of the inputs {string.Join(", ", inputs.Select(static i => i.Type.Kind == ModelTypeKind.Array ? i.InCode + ".Length" : i.InCode))}.");
    }

    /// <summary>Which input has a name: the one that the sentence says, with or without an <c>@</c>, or else the one of the theorem. Less than zero when there is none.</summary>
    private static int InputOf(string name, IReadOnlyList<ClaimInput> inputs)
    {
        int said = inputs.TakeWhile(i => i.InCode.TrimStart('@') != name.TrimStart('@')).Count();
        return said < inputs.Count ? said : inputs.TakeWhile(i => i.Name != name).Count() is var written && written < inputs.Count ? written : -1;
    }

    public bool Holds(object[] values)
    {
        BigInteger a = _left.Of(values), b = _right.Of(values);
        return _sign switch { "<=" => a <= b, "<" => a < b, ">=" => a >= b, ">" => a > b, "==" => a == b, _ => a != b };
    }

    /// <summary>The proposition in Lean. All numbers are exact there, so nothing wraps around.</summary>
    public string InLean()
    {
        string sign = _sign switch { "<=" => "≤", ">=" => "≥", "==" => "=", "!=" => "≠", _ => _sign };
        // A number without a sign and one with it meet as Int.
        bool mixed = IsNatural(_left) != IsNatural(_right) && _left.About is not null && _right.About is not null;
        return $"{(mixed && IsNatural(_left) ? $"({_left.InLean()} : Int)" : _left.InLean())} {sign} {(mixed && IsNatural(_right) ? $"({_right.InLean()} : Int)" : _right.InLean())}";
    }

    private static bool IsNatural(Side side) => side.About is null || side.IsLength || !side.About.IsSigned;

    [GeneratedRegex(@"\s*(<=|>=|==|!=|<|>)\s*")]
    private static partial Regex Signs();

    [GeneratedRegex(@"^(?<name>@?\w+)(?<length>\.(Length|Count))?(\s*(?<more>[+-]\s*\d+))?$")]
    private static partial Regex Name();
}
