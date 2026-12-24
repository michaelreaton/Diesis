// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using Xunit;

namespace Diesis.Tests;

public sealed class GroupFactPrefixTests
{
    private sealed class World
    {
        public NameTable Names { get; } = new();
        public LevelArena Levels { get; } = new();
        public ExprArena Arena { get; }
        public Env Env { get; } = new();
        public TypeChecker Tc { get; }

        public World(bool useValueChecker = true)
        {
            Arena = new ExprArena(Levels);
            Tc = new TypeChecker(Env, Arena) { UseValueChecker = useValueChecker };
            Tc.MotiveUniverse = Names.FromParts("u");
        }

        public NameId N(string s) => Names.FromParts(s);
        public ExprId C(string s, params LevelId[] levels) => Arena.Const(N(s), levels);
        public ExprId V(uint i) => Arena.BVar(i);
        public ExprId Type0 => Arena.Sort(Levels.Literal(1));
        public ExprId Pi(string x, ExprId dom, ExprId body)
            => Arena.Forall(N(x), dom, body);
        public ExprId Arrow(ExprId dom, ExprId body) => Arena.Forall(N("_"), dom, body);
        public ExprId Lam(string x, ExprId dom, ExprId body)
            => Arena.Lam(N(x), dom, body);
        public ExprId Apps(ExprId f, params ExprId[] args)
        {
            foreach (ExprId a in args) f = Arena.App(f, a);
            return f;
        }
    }

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void Wide_application_prefix_reuses_up_to_eight_shared_arguments_and_enforces_domain_boundaries(bool useValueChecker)
    {
        var w = new World(useValueChecker);
        w.Tc.AddDeclaration(ConstantKind.Axiom, w.N("T"), [], w.Type0, null);
        w.Tc.AddDeclaration(ConstantKind.Axiom, w.N("U"), [], w.Type0, null);
        w.Tc.AddDeclaration(ConstantKind.Axiom, w.N("u0"), [], w.C("U"), null);
        w.Tc.AddDeclaration(ConstantKind.Axiom, w.N("pair"), [], w.Arrow(w.C("T"), w.Arrow(w.C("T"), w.C("T"))), null);

        // 8-argument function f8 : (a0..a7 : T) -> T
        ExprId t = w.C("T");
        ExprId f8Ty = t;
        for (int k = 0; k < 8; k++) f8Ty = w.Arrow(t, f8Ty);
        w.Tc.AddDeclaration(ConstantKind.Axiom, w.N("f8"), [], f8Ty, null);

        // 8-argument function g8 : (a0..a4 : T) -> (a5 : U) -> (a6 : T) -> (a7 : T) -> T
        // Shares leading 5 domains with f8, differs at position 5.
        ExprId g8Ty = w.Arrow(t, w.Arrow(t, w.Arrow(t, w.Arrow(t, w.Arrow(t,
            w.Arrow(w.C("U"), w.Arrow(t, w.Arrow(t, t))))))));
        w.Tc.AddDeclaration(ConstantKind.Axiom, w.N("g8"), [], g8Ty, null);

        // 5-argument function f5 : (a0..a4 : T) -> T (exercises steps == 5 < Width == 8 padding).
        ExprId f5Ty = t;
        for (int k = 0; k < 5; k++) f5Ty = w.Arrow(t, f5Ty);
        w.Tc.AddDeclaration(ConstantKind.Axiom, w.N("f5"), [], f5Ty, null);

        // Positive case: under open binder (x : T), apply f8 twice with shared 7-arg prefix
        // and apply f5 twice with shared 4-arg prefix.
        ExprId x = w.V(0);
        ExprId call1 = w.Apps(w.C("f8"), x, x, x, x, x, x, x, x);
        ExprId call2 = w.Apps(w.C("f8"), x, x, x, x, x, x, x, call1);
        ExprId call5a = w.Apps(w.C("f5"), x, x, x, x, x);
        ExprId call5b = w.Apps(w.C("f5"), x, x, x, x, call5a);
        ExprId okBody = w.Apps(w.C("pair"), call2, call5b);
        w.Tc.AddDeclaration(ConstantKind.Definition, w.N("okWide"), [],
            w.Arrow(t, t), w.Lam("x", t, okBody));
        Assert.True(w.Env.Contains(w.N("okWide")));

        // Negative case 1: warm f8(x..x) then call g8(x..x) where arg 5 expects U, not T.
        ExprId badG8 = w.Apps(w.C("g8"), x, x, x, x, x, x, x, x);
        Assert.Throws<TypeCheckException>(() =>
            w.Tc.AddDeclaration(ConstantKind.Definition, w.N("badDomainAt5"), [],
                w.Arrow(t, t), w.Lam("x", t, w.Apps(w.C("pair"), call1, badG8))));
        Assert.False(w.Env.Contains(w.N("badDomainAt5")));

        // Negative case 2: 5-argument prefix with ill-typed 5th argument must fail.
        ExprId badF5 = w.Apps(w.C("f5"), x, x, x, x, w.C("u0"));
        Assert.Throws<TypeCheckException>(() =>
            w.Tc.AddDeclaration(ConstantKind.Definition, w.N("badF5Arg"), [],
                w.Arrow(t, t), w.Lam("x", t, w.Apps(w.C("pair"), call5a, badF5))));
        Assert.False(w.Env.Contains(w.N("badF5Arg")));
    }

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void Wide_prefix_cache_respects_universe_parameter_scope(bool useValueChecker)
    {
        var w = new World(useValueChecker);
        NameId u = w.N("u");
        LevelId lu = w.Levels.Param(u);
        ExprId typeU = w.Arena.Sort(w.Levels.Succ(lu));

        // Polymorphic 6-arg constant poly6.{u} (α : Type u) (a0..a4 : α) : α
        ExprId poly6Ty = w.Pi("α", typeU,
            w.Pi("a0", w.V(0), w.Pi("a1", w.V(1), w.Pi("a2", w.V(2),
                w.Pi("a3", w.V(3), w.Pi("a4", w.V(4), w.V(5)))))));
        w.Tc.AddDeclaration(ConstantKind.Axiom, w.N("poly6"), [u], poly6Ty, null);

        // Warm under [u] with open binders (α : Type u) (x : α)
        ExprId okDeclTy = w.Pi("α", typeU, w.Pi("x", w.V(0), w.V(1)));
        ExprId callU = w.Apps(w.C("poly6", lu), w.V(1), w.V(0), w.V(0), w.V(0), w.V(0), w.V(0));
        w.Tc.AddDeclaration(ConstantKind.Definition, w.N("okPoly6"), [u],
            okDeclTy, w.Lam("α", typeU, w.Lam("x", w.V(0), callU)));
        Assert.True(w.Env.Contains(w.N("okPoly6")));

        // Negative case: calling poly6.{u} without declaring universe parameter u must fail.
        Assert.Throws<TypeCheckException>(() =>
            w.Tc.AddDeclaration(ConstantKind.Definition, w.N("badPoly6Scope"), [],
                okDeclTy, w.Lam("α", typeU, w.Lam("x", w.V(0), callU))));
        Assert.False(w.Env.Contains(w.N("badPoly6Scope")));
    }
}
