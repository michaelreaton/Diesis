// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// Universe substitution that gives every parameter as itself returns the term without
/// rebuilding it. That is only right if rebuilding would give back the same id; these rebuild
/// such terms the long way and compare.
/// </summary>
public sealed class LevelIdentityTests
{
    private readonly NameTable _names = new();
    private readonly LevelArena _lv = new();
    private readonly ExprArena _a;
    private readonly TypeChecker _tc;

    public LevelIdentityTests()
    {
        _a = new ExprArena(_lv);
        _tc = new TypeChecker(new Env(), _a);
    }

    private NameId N(string s) => _names.FromParts(s);

    private LevelId P(string s) => _lv.Param(N(s));

    /// <summary>A term holding every shape a universe can take, including a normalised maximum.</summary>
    private ExprId Sample()
    {
        LevelId u = P("u"), v = P("v");
        LevelId[] levels =
        [
            _lv.Max(u, v),
            _lv.IMax(u, v),
            _lv.IMax(v, _lv.Succ(u)),
            _lv.Succ(_lv.Max(u, _lv.Succ(v))),
            _lv.Normalize(_lv.Max(_lv.Succ(u), _lv.Max(v, _lv.Max(u, _lv.Literal(2))))),
            _lv.Normalize(_lv.IMax(_lv.Max(u, v), _lv.Succ(_lv.Max(v, u)))),
            _lv.Max(_lv.IMax(u, v), _lv.Literal(1)),
        ];

        ExprId term = _a.Sort(LevelArena.Zero);
        foreach (LevelId l in levels)
        {
            ExprId sort = _a.Sort(l);
            ExprId c = _a.Const(N("c"), [l, u, _lv.Succ(v)]);
            term = _a.Lam(N("x"), sort, _a.App(_a.Forall(N("y"), c, term), _a.BVar(0)));
            term = _a.Let(N("z"), sort, c, _a.Proj(N("S"), 1, term));
        }

        return term;
    }

    [Fact]
    public void Level_substitution_by_the_parameters_themselves_is_the_identity()
    {
        ExprId e = Sample();
        NameId[] ps = [N("u"), N("v")];

        // The long way: a parameter list that is not the identity, so nothing is skipped, but
        // whose extra parameter does not occur, so the substitution maps every node to itself.
        long calls = _tc.LevelInstantiationCalls;
        ExprId rebuilt = _tc.InstantiateLevelsIn(e, [N("u"), N("v"), N("w")], [P("u"), P("v"), P("u")]);
        Assert.Equal(calls + 1, _tc.LevelInstantiationCalls);
        Assert.Equal(e, rebuilt);

        // And the short way.
        long identities = _tc.LevelInstantiationIdentities;
        Assert.Equal(e, _tc.InstantiateLevelsIn(e, ps, [P("u"), P("v")]));
        Assert.Equal(identities + 1, _tc.LevelInstantiationIdentities);
        Assert.Equal(calls + 1, _tc.LevelInstantiationCalls);
    }

    [Fact]
    public void A_renaming_and_its_inverse_give_the_term_back()
    {
        ExprId e = Sample();

        ExprId renamed = _tc.InstantiateLevelsIn(e, [N("u"), N("v")], [P("a"), P("b")]);
        Assert.NotEqual(e, renamed);
        Assert.Equal(e, _tc.InstantiateLevelsIn(renamed, [N("a"), N("b")], [P("u"), P("v")]));
    }

    [Fact]
    public void Swapped_or_partly_given_parameters_are_substituted()
    {
        ExprId e = Sample();
        NameId[] ps = [N("u"), N("v")];

        long identities = _tc.LevelInstantiationIdentities;
        ExprId swapped = _tc.InstantiateLevelsIn(e, ps, [P("v"), P("u")]);
        ExprId partial = _tc.InstantiateLevelsIn(e, ps, [P("u"), _lv.Succ(P("v"))]);
        Assert.Equal(identities, _tc.LevelInstantiationIdentities);

        Assert.NotEqual(e, swapped);
        Assert.NotEqual(e, partial);
        Assert.Equal(e, _tc.InstantiateLevelsIn(swapped, ps, [P("v"), P("u")]));
    }
}
