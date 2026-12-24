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
}

public sealed partial class TypeChecker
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
        return true;
    }
}
