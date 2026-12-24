// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using Xunit;

namespace Diesis.Tests;

public sealed class DeclarationPrefixTests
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
        public ExprId Prop => Arena.Sort(LevelArena.Zero);
        public ExprId Type0 => Arena.Sort(Levels.Literal(1));
        public ExprId Type1 => Arena.Sort(Levels.Literal(2));
        public ExprId Pi(string x, ExprId dom, ExprId body, BinderInfo info = BinderInfo.Default)
            => Arena.Forall(N(x), dom, body, info);
        public ExprId Arrow(ExprId dom, ExprId body) => Arena.Forall(N("_"), dom, body);
        public ExprId Lam(string x, ExprId dom, ExprId body, BinderInfo info = BinderInfo.Default)
            => Arena.Lam(N(x), dom, body, info);
        public ExprId Apps(ExprId f, params ExprId[] args)
        {
            foreach (ExprId a in args) f = Arena.App(f, a);
            return f;
        }

        public void AddNat()
        {
            ExprId nat = C("Nat");
            Tc.AddInductive(new InductiveDecl(N("Nat"), [], Type0, 0, 0,
            [
                new ConstructorDecl(N("Nat.zero"), nat),
                new ConstructorDecl(N("Nat.succ"), Arrow(nat, nat)),
            ]), N("Nat.rec"));
        }

        public void AddList()
        {
            ExprId listOf(uint alpha) => Apps(C("List"), V(alpha));
            Tc.AddInductive(new InductiveDecl(N("List"), [], Arrow(Type0, Type0), 1, 0,
            [
                new ConstructorDecl(N("List.nil"), Pi("α", Type0, listOf(0))),
                new ConstructorDecl(N("List.cons"),
                    Pi("α", Type0, Pi("h", V(0), Pi("t", listOf(1), listOf(2))))),
            ]), N("List.rec"));
        }
    }

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void Binder_prefix_reuses_shared_telescopes_across_declarations_and_inductives(bool useValueChecker)
    {
        var w = new World(useValueChecker);
        NameId u = w.N("u");
        NameId v = w.N("v");
        LevelId lu = w.Levels.Param(u);
        LevelId lv = w.Levels.Param(v);
        ExprId typeU = w.Arena.Sort(w.Levels.Succ(lu));
        ExprId typeV = w.Arena.Sort(w.Levels.Succ(lv));
        w.Tc.MotiveUniverse = w.N("m");

        // Inductive Box.{u} (α : Type u) : Type u | mk (x : α) : Box α
        ExprId boxFam = w.Pi("α", typeU, typeU);
        ExprId boxMk = w.Pi("α", typeU, w.Pi("x", w.V(0), w.Apps(w.C("Box", lu), w.V(1))));
        w.Tc.AddInductive(new InductiveDecl(w.N("Box"), [u], boxFam, 1, 0,
            [new ConstructorDecl(w.N("Box.mk"), boxMk)]), w.N("Box.rec"));

        // Interleaved declarations with [u, v], [u], [v, u], and 0-binder def in between.
        ExprId idUVType = w.Pi("α", typeU, w.Pi("β", typeV, w.Pi("x", w.V(1), w.V(2))));
        ExprId idUVVal = w.Lam("α", typeU, w.Lam("β", typeV, w.Lam("x", w.V(1), w.V(0))));
        w.Tc.AddDeclaration(ConstantKind.Definition, w.N("idUV"), [u, v], idUVType, idUVVal);

        // 0-binder definition
        w.Tc.AddDeclaration(ConstantKind.Definition, w.N("propDef"), [], w.Type0, w.Prop);

        // Same prefix (α : Type u) with single param [u]
        ExprId idUType = w.Pi("α", typeU, w.Pi("x", w.V(0), w.V(1)));
        ExprId idUVal = w.Lam("α", typeU, w.Lam("x", w.V(0), w.V(0)));
        w.Tc.AddDeclaration(ConstantKind.Definition, w.N("idU"), [u], idUType, idUVal);

        // Eta-contracted value (fewer Lam binders than ForallE binders)
        ExprId etaVal = w.Lam("α", typeU, w.Apps(w.C("idU", lu), w.V(0)));
        w.Tc.AddDeclaration(ConstantKind.Definition, w.N("idUEta"), [u], idUType, etaVal);

        // Reversed level param order [v, u]
        w.Tc.AddDeclaration(ConstantKind.Definition, w.N("idVU"), [v, u], idUVType, idUVVal);

        Assert.True(w.Env.Contains(w.N("idUV")));
        Assert.True(w.Env.Contains(w.N("idU")));
        Assert.True(w.Env.Contains(w.N("idUEta")));
        Assert.True(w.Env.Contains(w.N("idVU")));
    }

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void Binder_prefix_rejects_undeclared_universe_parameter_after_polymorphic_declaration(bool useValueChecker)
    {
        var w = new World(useValueChecker);
        NameId u = w.N("u");
        NameId v = w.N("v");
        LevelId lu = w.Levels.Param(u);
        LevelId lv = w.Levels.Param(v);
        ExprId typeU = w.Arena.Sort(w.Levels.Succ(lu));
        ExprId typeV = w.Arena.Sort(w.Levels.Succ(lv));

        // Warm the prefix trie with valid [u, v] declaration
        ExprId validType = w.Pi("α", typeU, w.Pi("β", typeV, w.Pi("x", w.V(1), w.V(2))));
        ExprId validVal = w.Lam("α", typeU, w.Lam("β", typeV, w.Lam("x", w.V(1), w.V(0))));
        w.Tc.AddDeclaration(ConstantKind.Definition, w.N("good"), [u, v], validType, validVal);

        // Now declare with only [u] while referencing v in binder 1 -> MUST be rejected!
        Assert.Throws<TypeCheckException>(() =>
            w.Tc.AddDeclaration(ConstantKind.Definition, w.N("badMissingV"), [u], validType, validVal));
        Assert.False(w.Env.Contains(w.N("badMissingV")));

        // Declare with [] while referencing u in binder 0 -> MUST be rejected!
        ExprId uOnlyType = w.Pi("α", typeU, w.Pi("x", w.V(0), w.V(1)));
        ExprId uOnlyVal = w.Lam("α", typeU, w.Lam("x", w.V(0), w.V(0)));
        Assert.Throws<TypeCheckException>(() =>
            w.Tc.AddDeclaration(ConstantKind.Definition, w.N("badMissingU"), [], uOnlyType, uOnlyVal));
        Assert.False(w.Env.Contains(w.N("badMissingU")));
    }

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void Binder_prefix_rejects_withdrawn_inductive_type_after_aborted_admission(bool useValueChecker)
    {
        var w = new World(useValueChecker);
        using (w.Tc.OpenAdmission())
        {
            w.Tc.AddInductive(new InductiveDecl(w.N("Ghost"), [], w.Type0, 0, 0,
                [new ConstructorDecl(w.N("Ghost.mk"), w.C("Ghost"))]), w.N("Ghost.rec"));
            ExprId ghostIdType = w.Pi("x", w.C("Ghost"), w.C("Ghost"));
            ExprId ghostIdVal = w.Lam("x", w.C("Ghost"), w.V(0));
            w.Tc.AddDeclaration(ConstantKind.Definition, w.N("ghostId"), [], ghostIdType, ghostIdVal);
            // Intentionally dispose without Commit()
        }

        Assert.False(w.Env.Contains(w.N("Ghost")));
        Assert.False(w.Env.Contains(w.N("ghostId")));

        // Attempting to reuse the cached (x : Ghost) prefix must fail because Ghost was withdrawn.
        Assert.Throws<TypeCheckException>(() =>
            w.Tc.AddDeclaration(ConstantKind.Definition, w.N("afterWithdraw"), [],
                w.Pi("x", w.C("Ghost"), w.C("Ghost")),
                w.Lam("x", w.C("Ghost"), w.V(0))));
        Assert.False(w.Env.Contains(w.N("afterWithdraw")));
    }

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void Binder_prefix_rejects_non_prop_theorem_sharing_valid_prefix(bool useValueChecker)
    {
        var w = new World(useValueChecker);
        ExprId ty = w.Pi("α", w.Type0, w.Pi("x", w.V(0), w.Type0));
        ExprId val = w.Lam("α", w.Type0, w.Lam("x", w.V(0), w.V(1)));
        w.Tc.AddDeclaration(ConstantKind.Definition, w.N("okDef"), [], ty, val);

        // Same leading binders, but Theorem requires Prop return sort!
        Assert.Throws<TypeCheckException>(() =>
            w.Tc.AddDeclaration(ConstantKind.Theorem, w.N("badThm"), [], ty, val));
        Assert.False(w.Env.Contains(w.N("badThm")));

        // Session stays healthy for a subsequent valid theorem sharing the same prefix.
        ExprId propTy = w.Pi("α", w.Type0, w.Pi("p", w.Prop, w.Pi("h", w.V(0), w.V(1))));
        ExprId propVal = w.Lam("α", w.Type0, w.Lam("p", w.Prop, w.Lam("h", w.V(0), w.V(0))));
        w.Tc.AddDeclaration(ConstantKind.Theorem, w.N("goodThm"), [], propTy, propVal);
        Assert.True(w.Env.Contains(w.N("goodThm")));
    }

}
