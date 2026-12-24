// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// A call link validated under one universe parameter set is reused under
/// another set only when every parameter its levels may mention is declared
/// there too. Each case runs under both kernels.
/// </summary>
public sealed class LinkAcrossParameterSetsTests
{
    private sealed class World
    {
        public NameTable Names { get; } = new();
        public LevelArena Levels { get; } = new();
        public ExprArena Arena { get; }
        public Env Env { get; } = new();
        public TypeChecker Tc { get; }

        public World(bool useValueChecker)
        {
            Arena = new ExprArena(Levels);
            Tc = new TypeChecker(Env, Arena) { UseValueChecker = useValueChecker };
        }

        public NameId N(string s) => Names.FromParts(s);
        public ExprId C(string s, params LevelId[] levels) => Arena.Const(N(s), levels);
        public ExprId V(uint i) => Arena.BVar(i);
        public ExprId Pi(string x, ExprId dom, ExprId body) => Arena.Forall(N(x), dom, body);
        public ExprId Lam(string x, ExprId dom, ExprId body) => Arena.Lam(N(x), dom, body);
        public ExprId Apps(ExprId f, params ExprId[] args)
        {
            foreach (ExprId a in args) f = Arena.App(f, a);
            return f;
        }

        public ExprId TypeOf(LevelId l) => Arena.Sort(Levels.Succ(l));
        public ExprId T => C("T");

        // k.{u} : T → T. Its type never mentions u, so only the level list
        // of each use names the parameter.
        public void AddK(NameId u)
        {
            Tc.AddDeclaration(ConstantKind.Axiom, N("T"), [], Arena.Sort(Levels.Literal(1)), null);
            Tc.AddDeclaration(ConstantKind.Axiom, N("k"), [u], Arena.Forall(N("_"), T, T), null);
        }

        // λ (x : T), k.{u} x, declared with the given parameters.
        public void Use(string name, NameId[] declared, LevelId u)
            => Tc.AddDeclaration(ConstantKind.Definition, N(name), declared,
                Arena.Forall(N("_"), T, T), Lam("x", T, Apps(C("k", u), V(0))));
    }

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void A_link_is_reused_only_where_its_parameters_are_declared(bool useValueChecker)
    {
        var w = new World(useValueChecker);
        NameId u = w.N("u"), v = w.N("v"), x = w.N("x");
        LevelId lu = w.Levels.Param(u);
        w.AddK(u);

        w.Use("first", [u], lu);
        // The same names in another order form a different set.
        w.Use("reordered", [v, u], lu);
        w.Use("wider", [x, u, v], lu);
        Assert.True(w.Env.Contains(w.N("wider")));

        // The call names u, which these declarations do not declare.
        Assert.Throws<TypeCheckException>(() => w.Use("badV", [v], lu));
        Assert.False(w.Env.Contains(w.N("badV")));
        Assert.Throws<TypeCheckException>(() => w.Use("badVX", [v, x], lu));
        Assert.False(w.Env.Contains(w.N("badVX")));
        Assert.Throws<TypeCheckException>(() => w.Use("badNone", [], lu));
        Assert.False(w.Env.Contains(w.N("badNone")));

        // A failure leaves the link usable where it is valid.
        w.Use("again", [u, x], lu);
        Assert.True(w.Env.Contains(w.N("again")));
    }

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void A_parameter_without_a_bit_is_never_assumed_declared(bool useValueChecker)
    {
        var w = new World(useValueChecker);
        // The 64th distinct parameter gets no bit in the session's masks.
        var wide = new NameId[64];
        for (int i = 0; i < wide.Length; i++) wide[i] = w.N($"p{i}");
        NameId last = wide[^1];
        LevelId lLast = w.Levels.Param(last);
        w.Tc.AddDeclaration(ConstantKind.Axiom, w.N("wideAxiom"), wide,
            w.Arena.Sort(w.Levels.Param(wide[0])), null);
        w.AddK(last);

        w.Use("wideUse", wide, lLast);
        Assert.True(w.Env.Contains(w.N("wideUse")));

        // Every other wide parameter is present. Only the one without a bit is missing.
        NameId[] missing = wide[..^1];
        Assert.Throws<TypeCheckException>(() => w.Use("badMissing", missing, lLast));
        Assert.False(w.Env.Contains(w.N("badMissing")));

        w.Use("wideAgain", [last], lLast);
        Assert.True(w.Env.Contains(w.N("wideAgain")));
    }
}
