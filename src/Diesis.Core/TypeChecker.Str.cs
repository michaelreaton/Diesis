// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Text;

namespace Diesis;

/// <summary>
/// The constants the kernel special-cases for <c>String</c>.
/// </summary>
/// <remarks>
/// A string literal is a primitive in the export format but an ordinary structure value in the
/// theory, and something has to bridge the two. Set only once <c>Nat</c>, <c>Char.ofNat</c> and
/// <c>String.ofList</c> have all been admitted as the built-ins.
/// </remarks>
internal sealed class StringOps
{
    /// <summary>
    /// The function taking a list of characters to the string of those characters.
    /// </summary>
    /// <remarks>
    /// <c>String.ofList</c>, not <c>String.mk</c>. Both have that type and both are correct,
    /// but a kernel rule may not depend on a constant that happens to have been declared yet:
    /// `String.mk` is a later alias, and using it left `("").0` stuck on every theorem stated
    /// before its declaration. `String.ofList` is in `Init.Prelude`, immediately after the
    /// structure itself, so it precedes anything that could mention a string.
    /// </remarks>
    public NameId StringOfList { get; init; } = NameId.None;
    public NameId CharType { get; init; } = NameId.None;
    public NameId CharOfNat { get; init; } = NameId.None;
    public NameId ListNil { get; init; } = NameId.None;
    public NameId ListCons { get; init; } = NameId.None;
    public NameId StringType { get; init; } = NameId.None;
    public NameId ByteArrayMk { get; init; } = NameId.None;
    public NameId ArrayMk { get; init; } = NameId.None;
    public NameId ByteType { get; init; } = NameId.None;
    public NameId UInt8OfNat { get; init; } = NameId.None;

    /// <summary>Whether everything that the bytes of a literal are written with is there.</summary>
    public bool WritesBytes => !ByteArrayMk.IsNone && !ArrayMk.IsNone && !ByteType.IsNone && !UInt8OfNat.IsNone;
}

internal sealed partial class TypeChecker
{
    private StringOps? _str;

    /// <summary>
    /// Rewrites a <c>String</c> literal into the constructor application it denotes.
    /// </summary>
    /// <remarks>
    /// <c>"ab"</c> becomes <c>String.mk (List.cons (Char.ofNat 97) (List.cons (Char.ofNat 98)
    /// (List.nil Char)))</c>. Unlike the <c>Nat</c> case this expands the whole string rather
    /// than one constructor deep, because a string carries its length in the literal and there
    /// is no succ-chain to walk lazily.
    /// </remarks>
    private bool TryExpandStrLit(ExprId e, out ExprId result)
    {
        result = default;
        if (_str is null || _a.Kind(e) != ExprKind.Lit) return false;

        LiteralValue lit = _a.Literal(e);
        if (lit.Kind != LiteralKind.Str || lit.Str is null) return false;

        LevelId[] zero = [LevelArena.Zero];
        ExprId charTy = _a.Const(_str.CharType, ReadOnlySpan<LevelId>.Empty);
        ExprId ofNat = _a.Const(_str.CharOfNat, ReadOnlySpan<LevelId>.Empty);
        ExprId cons = _a.Const(_str.ListCons, zero);

        // Iterate by code point, not by UTF-16 code unit. A Lean `Char` is a Unicode scalar
        // value, so a character outside the basic multilingual plane is one `Char` but two
        // .NET `char`s. Walking the string with an index would split it into two surrogate
        // halves and silently produce a different — and ill-formed — list.
        var runes = new List<int>();
        foreach (Rune r in lit.Str.EnumerateRunes()) runes.Add(r.Value);

        ExprId list = _a.App(_a.Const(_str.ListNil, zero), charTy);
        for (int i = runes.Count - 1; i >= 0; i--)
        {
            ExprId ch = _a.App(ofNat, _a.NatLit(runes[i]));
            list = _a.App(_a.App(_a.App(cons, charTy), ch), list);
        }

        result = _a.App(_a.Const(_str.StringOfList, ReadOnlySpan<LevelId>.Empty), list);
        return !LeanProfile.Renovated || ExpandsToItsBytes(lit.Str, result);
    }

    /// <summary>
    /// For each literal asked about, whether its expansion has the bytes Lean gives the literal.
    /// An entry is <c>false</c> while the question is being answered.
    /// </summary>
    private readonly Dictionary<string, bool> _hasItsBytes = new(StringComparer.Ordinal);

    // The constants the answers were found with. Another set of them starts anew.
    private StringOps? _askedWith;

    /// <summary>
    /// Whether the string <paramref name="expanded"/> has the UTF-8 bytes of <paramref name="text"/>.
    /// </summary>
    /// <remarks>
    /// Lean 4.38 gives a string literal its bytes and nothing else: its first field is
    /// <c>ByteArray.mk (Array.mk [UInt8.ofNat b, …])</c> (<c>string_lit_bytes</c>,
    /// <c>byte_array_lit_data</c>). Here a literal is an abbreviation for <c>String.ofList</c>
    /// applied to its characters, which is a string whatever the file's declarations are, while
    /// the bytes would need a proof that they are valid. With Lean's own library the two are the
    /// same string. A file with another <c>Char.ofNat</c> or <c>String.ofList</c> can make them
    /// differ, and then the literal is not expanded.
    /// </remarks>
    private bool ExpandsToItsBytes(string text, ExprId expanded)
    {
        StringOps str = _str!;
        if (!str.WritesBytes) return false;
        if (!ReferenceEquals(_askedWith, str))
        {
            _askedWith = str;
            _hasItsBytes.Clear();
        }

        if (_hasItsBytes.TryGetValue(text, out bool known)) return known;
        _hasItsBytes[text] = false;

        LevelId[] zero = [LevelArena.Zero];
        ExprId u8 = _a.Const(str.ByteType, ReadOnlySpan<LevelId>.Empty);
        ExprId ofNat = _a.Const(str.UInt8OfNat, ReadOnlySpan<LevelId>.Empty);
        ExprId cons = _a.App(_a.Const(str.ListCons, zero), u8);
        ExprId list = _a.App(_a.Const(str.ListNil, zero), u8);
        byte[] bytes = Encoding.UTF8.GetBytes(text);
        for (int i = bytes.Length - 1; i >= 0; i--)
            list = _a.App(_a.App(cons, _a.App(ofNat, _a.NatLit(bytes[i]))), list);
        ExprId array = _a.App(_a.App(_a.Const(str.ArrayMk, zero), u8), list);
        ExprId whole = _a.App(_a.Const(str.ByteArrayMk, ReadOnlySpan<LevelId>.Empty), array);

        bool same;
        try { same = IsDefEq(_a.Proj(str.StringType, 0, expanded), whole); }
        catch (TypeCheckException) { same = false; }
        catch
        {
            _hasItsBytes.Remove(text);
            throw;
        }

        _hasItsBytes[text] = same;
        return same;
    }
}
