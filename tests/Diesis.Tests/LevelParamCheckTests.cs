// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// The check that every universe parameter in a declaration is one it declares, and that no
/// metavariable reaches the kernel. The walk enters only subterms flagged as holding a universe
/// parameter, a universe metavariable or a metavariable, and keeps its visited set from one
/// declaration to the next; these fail if either lets a fault through.
/// </summary>
public sealed class LevelParamCheckTests
{
    private readonly NameTable _names = new();
    private readonly LevelArena _levels = new();
    private readonly ExprArena _a;
    private readonly TypeChecker _tc;

    public LevelParamCheckTests()
    {
        _a = new ExprArena(_levels);
        _tc = new TypeChecker(new Env(), _a);
    }

    private NameId N(string s) => _names.FromParts(s);

    private ExprId Prop => _a.Sort(LevelArena.Zero);

    /// <summary><c>fun (x : Prop) =&gt; (fun (y : Prop) =&gt; y) x</c> with a sort at <paramref name="level"/> inside.</summary>
    private ExprId Nested(LevelId level)
    {
        ExprId inner = _a.Lam(N("y"), _a.Sort(level), _a.BVar(0));
        ExprId body = _a.App(_a.Lam(N("z"), Prop, inner), _a.BVar(0));
        return _a.Lam(N("x"), Prop, _a.Proj(N("S"), 0, body));
    }

    [Fact]
    public void An_undeclared_parameter_deep_inside_a_term_is_found()
    {
        LevelId v = _levels.Succ(_levels.Max(_levels.Param(N("u")), _levels.Param(N("v"))));

        var e = Assert.Throws<TypeCheckException>(() => _tc.CheckLevelParamsDeclared([N("u")], Nested(v)));
        Assert.Contains("undeclared universe parameter", e.Message);

        _tc.CheckLevelParamsDeclared([N("u"), N("v")], Nested(v));
    }

    [Fact]
    public void An_undeclared_parameter_in_a_constant_is_found()
    {
        ExprId c = _a.Const(N("c"), [_levels.Param(N("w"))]);
        ExprId term = _a.Lam(N("x"), Prop, _a.App(_a.BVar(0), c));

        Assert.Throws<TypeCheckException>(() => _tc.CheckLevelParamsDeclared([N("u")], term));
        _tc.CheckLevelParamsDeclared([N("w")], term);
    }

    [Fact]
    public void A_metavariable_in_a_term_without_universe_parameters_is_found()
    {
        ExprId term = _a.Lam(N("x"), Prop, _a.App(_a.BVar(0), _a.MVar(7)));
        Assert.Equal(ExprTraits.HasMVar, _a.Flags(term) & (ExprTraits.HasMVar | ExprTraits.HasLevelParam));

        var e = Assert.Throws<TypeCheckException>(() => _tc.CheckLevelParamsDeclared([], term));
        Assert.Contains("metavariable", e.Message);
    }

    [Fact]
    public void A_universe_metavariable_is_found()
    {
        ExprId term = _a.App(Prop, _a.Sort(_levels.Succ(_levels.MVar(1))));

        var e = Assert.Throws<TypeCheckException>(() => _tc.CheckLevelParamsDeclared([N("u")], term));
        Assert.Contains("universe metavariable", e.Message);
    }

    /// <summary>
    /// The visited set is kept from one call to the next. A term seen and accepted under one
    /// declaration's parameters must be walked again under the next declaration's.
    /// </summary>
    [Fact]
    public void A_term_accepted_for_one_declaration_is_checked_again_for_the_next()
    {
        ExprId term = Nested(_levels.Param(N("u")));

        _tc.CheckLevelParamsDeclared([N("u")], term);
        Assert.Throws<TypeCheckException>(() => _tc.CheckLevelParamsDeclared([N("v")], term));

        // And after a walk abandoned by an exception, the next one starts afresh.
        _tc.CheckLevelParamsDeclared([N("u")], term);
    }

    [Fact]
    public void Failed_level_param_check_does_not_poison_recheck_with_same_parameters()
    {
        ExprId okChild = _a.Sort(_levels.Param(N("u")));
        ExprId badChild = _a.Sort(_levels.Param(N("v")));
        ExprId pair = _a.App(okChild, badChild);

        // Warm the persistent level-check cache for `[u]` first.
        _tc.CheckLevelParamsDeclared([N("u")], okChild);
        Assert.Throws<TypeCheckException>(() => _tc.CheckLevelParamsDeclared([N("u")], pair));
        // A second check with the same parameter list must still reject `pair`, not trust
        // the root entry written before `badChild` threw.
        Assert.Throws<TypeCheckException>(() => _tc.CheckLevelParamsDeclared([N("u")], pair));
    }

    [Fact]
    public void Level_param_cache_does_not_outlive_arena_rollback()
    {
        ExprArena.ArenaMark mark = _a.Mark();
        ExprId valid = _a.Sort(_levels.Param(N("u")));
        _tc.CheckLevelParamsDeclared([N("u")], valid);

        _a.RollbackTo(mark);
        ExprId invalid = _a.Sort(_levels.Param(N("v")));
        Assert.Equal(valid, invalid);

        Assert.Throws<TypeCheckException>(() => _tc.CheckLevelParamsDeclared([N("u")], invalid));
    }

    /// <summary>
    /// More lists than there are slots: the first list loses its slot to a later one. What it
    /// had visited must not pass to the list that took the slot, nor be trusted when it
    /// returns, and each later list is still held to its own parameters.
    /// </summary>
    [Fact]
    public void A_list_that_takes_another_lists_slot_does_not_inherit_what_that_list_visited()
    {
        ExprId term = Nested(_levels.Param(N("u")));
        _tc.CheckLevelParamsDeclared([N("u")], term);

        var others = new NameId[9];
        for (int i = 0; i < others.Length; i++)
        {
            others[i] = N("p" + i);
            _tc.CheckLevelParamsDeclared([others[i]], Nested(_levels.Param(others[i])));
        }

        // Whichever of them now sits where [u] was, none may find u's term already visited.
        foreach (NameId other in others)
            Assert.Throws<TypeCheckException>(() => _tc.CheckLevelParamsDeclared([other], term));

        Assert.Throws<TypeCheckException>(
            () => _tc.CheckLevelParamsDeclared([N("u")], Nested(_levels.Param(others[0]))));
        _tc.CheckLevelParamsDeclared([N("u")], term);
    }

    /// <summary>
    /// Emptying the memos starts the numbering of the lists again. The first list after it
    /// gets the number the first list before it had, so the table they share has to be empty.
    /// </summary>
    [Fact]
    public void After_the_memos_are_emptied_no_list_finds_what_an_earlier_one_visited()
    {
        ExprId term = Nested(_levels.Param(N("u")));
        _tc.CheckLevelParamsDeclared([N("u")], term);

        System.Reflection.MethodInfo discard = typeof(TypeChecker).GetMethod(
            "DiscardAllTermCaches", System.Reflection.BindingFlags.Instance | System.Reflection.BindingFlags.NonPublic)
            ?? throw new InvalidOperationException("DiscardAllTermCaches method is missing.");
        discard.Invoke(_tc, null);

        Assert.Throws<TypeCheckException>(() => _tc.CheckLevelParamsDeclared([N("v")], term));
        _tc.CheckLevelParamsDeclared([N("u")], term);
    }

    /// <summary>
    /// Two lists that both hold a slot keep what they visited in the one table. A term one of
    /// them has walked must still be walked for the other: the lookup that lets a remembered
    /// list pass a whole term over has to ask under that list's own number, not under another
    /// list's and not under the last one issued.
    /// </summary>
    [Fact]
    public void Two_lists_remembered_at_once_do_not_find_each_others_terms()
    {
        ExprId underU = Nested(_levels.Param(N("u")));
        ExprId underV = Nested(_levels.Param(N("v")));
        _tc.CheckLevelParamsDeclared([N("u")], underU);
        _tc.CheckLevelParamsDeclared([N("v")], underV);

        // Both lists are remembered, so each check below begins with the lookup of the whole term.
        Assert.Throws<TypeCheckException>(() => _tc.CheckLevelParamsDeclared([N("v")], underU));
        Assert.Throws<TypeCheckException>(() => _tc.CheckLevelParamsDeclared([N("u")], underV));
    }
}
