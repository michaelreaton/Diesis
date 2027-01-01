// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Numerics;

namespace Diesis.Proving;

/// <summary>What the library says of a whole number that is read out of a text, for the run of a model.</summary>
internal static class WholeNumbers
{
    public enum Status
    {
        IsRead,

        /// <summary>The text is no number.</summary>
        IsNone,

        /// <summary>The type has no such number.</summary>
        IsTooLarge,
    }

    /// <summary>The signs that a culture has.</summary>
    /// <param name="ArePlain">Whether they are <c>+</c> and <c>-</c>.</param>
    /// <param name="HasHyphen">Whether <c>-</c> can stand for another minus sign.</param>
    /// <param name="Plus">In front of a number above zero.</param>
    /// <param name="Minus">In front of a number below zero.</param>
    public readonly record struct Signs(bool ArePlain, bool HasHyphen, string Plus, string Minus);

    private static bool IsSpace(char c) => c is ' ' or (>= '\t' and <= '\r');

    /// <summary>Reads a whole number.</summary>
    /// <param name="isNewer">Whether .NET is version 11 or later.</param>
    /// <param name="bits">How many bits the type has.</param>
    /// <param name="isSigned">Whether it has numbers below zero.</param>
    /// <param name="styles">The <c>NumberStyles</c>.</param>
    /// <param name="signs">The signs of the culture.</param>
    /// <param name="text">The text.</param>
    public static (Status Status, ulong Number, int Length) Read(bool isNewer, int bits, bool isSigned, uint styles, Signs signs, string text)
    {
        int i = 0;
        if ((styles & 1) != 0) while (i < text.Length && IsSpace(text[i])) i++;
        (int length, bool isBelow) = (styles & 4) != 0 ? SignOf(isNewer, signs, text[i..]) : (0, false);
        i += length;
        int first = i;
        BigInteger number = 0;
        for (; i < text.Length && char.IsAsciiDigit(text[i]); i++) number = (number * 10) + (text[i] - '0');
        if (i == first) return (Status.IsNone, 0, 0);
        if ((styles & 2) != 0) while (i < text.Length && IsSpace(text[i])) i++;
        while (i < text.Length && text[i] == 0) i++;
        if (i < text.Length && (int)styles >= 0) return (Status.IsNone, 0, 0);
        if (isBelow) number = -number;
        if (number < (isSigned ? -(BigInteger.One << (bits - 1)) : 0) || number >= BigInteger.One << (isSigned ? bits - 1 : bits)) return (Status.IsTooLarge, 0, 0);
        return (Status.IsRead, (ulong)(number & ulong.MaxValue), i);
    }

    private static (int Length, bool IsBelow) SignOf(bool isNewer, Signs signs, string text)
    {
        char first = text.Length > 0 ? text[0] : ' ';
        if (signs.ArePlain) return (first is '+' or '-' ? 1 : 0, first == '-');
        bool isHyphen = signs.HasHyphen && first == '-', isPlus = Begins(signs.Plus), isMinus = Begins(signs.Minus);
        if (!isNewer && isHyphen) return (1, true);
        int below = isMinus ? signs.Minus.Length : isNewer && isHyphen ? 1 : 0;
        return isPlus && (!isNewer || below <= signs.Plus.Length) ? (signs.Plus.Length, false) : (below, below > 0);

        bool Begins(string sign) => sign.Length > 0 && Plain(text).StartsWith(Plain(sign), StringComparison.Ordinal);

        string Plain(string units) => isNewer ? units.Replace('\u00A0', ' ').Replace('\u202F', ' ') : units;
    }
}
