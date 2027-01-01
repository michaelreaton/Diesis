// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;

namespace Diesis.Proving.Tests;

/// <summary>An amount in a currency.</summary>
public sealed record Priced(long Cents, string Currency);

/// <summary>Methods with texts for the tests of <c>--propose</c>. Those with "Wrong" in the name do something else for some input.</summary>
public static class ProposedTexts
{
    public static Priced Sum(Priced a, Priced b) => a.Currency == b.Currency ? new(a.Cents + b.Cents, a.Currency) : throw new InvalidOperationException("two currencies");
    public static Priced SumTurned(Priced a, Priced b) => b.Currency == a.Currency ? new(b.Cents + a.Cents, b.Currency) : throw new InvalidOperationException("two currencies");
    public static Priced SumWrong(Priced a, Priced b) => new(a.Cents + b.Cents, a.Currency);

    public static int Parts(string? unit) => unit switch { "EUR" => 100, "JPY" => 1, null => throw new ArgumentNullException(nameof(unit)), _ => 100 };
    public static int PartsByIf(string? unit)
    {
        ArgumentNullException.ThrowIfNull(unit);
        return unit == "JPY" ? 1 : 100;
    }
    public static int PartsWrong(string? unit) => unit is null ? throw new ArgumentNullException(nameof(unit)) : 100;

    public static bool HasParts(string? unit) => unit is null || Parts(unit) > 0;
    public static bool HasPartsWrong(string? unit) => Parts(unit) > 0;
    public static bool EqualBothWays(string? a, string? b) => a == b == (b == a);
    public static bool EqualHaveOneLength(string? a, string? b) => a is null || b is null || a != b || a.Length == b.Length;
    public static bool OneLengthIsEqualWrong(string a, string b) => a is null || b is null || a.Length != b.Length || a == b;
    public static bool EmptyIsNullOrEmpty(string? a) => string.IsNullOrEmpty(a) == (a is null || a == "");
    public static bool NoTextHasASpaceWrong(string a) => a is null || a.Length < 2 || a[1] != ' ';
    public static bool SameBeginningIsEqualWrong(string a, string b) => a is null || b is null || a.Length < 2 || b.Length < 2 || a[..2] != b[..2] || a == b;
    public static bool NothingIsQuotedWrong(string? a) => a != "a \"b\"";

    public static bool HasAt(string address) => address.Contains('@');
    public static bool HasAtByIndex(string address)
    {
        int at = address.IndexOf('@');
        return at switch { < 0 => false, _ => true };
    }

    public static bool ACommentHasTwoSlashes(string? line) => line is null || !line.StartsWith("//", StringComparison.Ordinal) || (line.Length >= 2 && line[0] == '/' && line[1] == '/');
    public static bool ASourceIsNotEmpty(string? file) => file is null || !file.EndsWith(".cs", StringComparison.Ordinal) || file.Length > 2;
    public static bool WhatContainsItBeginsWithItWrong(string? line) => line is null || !line.Contains("ab") || line.StartsWith("ab", StringComparison.Ordinal);

    // An example against these needs a text that has a constant of the code, or two of them, and something more.
    public static bool AnInvoiceHasNoSlashWrong(string? name) => name is null || !name.EndsWith(".invoice.pdf", StringComparison.Ordinal) || !name.Contains('/');
    private static bool IsOrder(string code) => code.StartsWith("order-", StringComparison.Ordinal) && code.EndsWith("-eu", StringComparison.Ordinal);
    public static bool AnOrderHasTenCharactersWrong(string? code) => code is null || !IsOrder(code) || code.Length > 9;
    public static bool AnOrderHasNoSpaceWrong(string? code) => code is null || !IsOrder(code) || !code.Contains(' ');
    public static bool AnOrderHasEightCharacters(string? code) => code is null || !IsOrder(code) || code.Length > 7;

    public static bool TrimmedIsAsLongWrong(string? line) => line is null || line.Trim().Length == line.Length;

    /// <summary>In capital letters, for ASCII alone.</summary>
    public static char Capital(char c) => c is >= 'a' and <= 'z' ? (char)(c - 32) : c;
    public static bool CapitalOnce(char c) => Capital(Capital(c)) == Capital(c);
}
