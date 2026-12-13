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
}
