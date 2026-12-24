// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using Xunit;

namespace Diesis.Tests;

public sealed class ProofCheckingCursorTests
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
            Tc.MotiveUniverse = Names.FromParts("u_motive");
        }

        public NameId N(string s) => Names.FromParts(s);
        public ExprId C(string s, params LevelId[] levels) => Arena.Const(N(s), levels);
        public ExprId V(uint i) => Arena.BVar(i);
        public ExprId Prop => Arena.Sort(LevelArena.Zero);
        public ExprId Type0 => Arena.Sort(Levels.Literal(1));
        public ExprId Pi(string x, ExprId dom, ExprId body, BinderInfo info = BinderInfo.Default)
            => Arena.Forall(N(x), dom, body, info);
        public ExprId Arrow(ExprId dom, ExprId body) => Arena.Forall(N("_"), dom, body);
        public ExprId Lam(string x, ExprId dom, ExprId body, BinderInfo info = BinderInfo.Default)
            => Arena.Lam(N(x), dom, body, info);
        public ExprId Let(string x, ExprId ty, ExprId val, ExprId body)
            => Arena.Let(N(x), ty, val, body);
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

        public void AddBool()
        {
            ExprId b = C("Bool");
            Tc.AddInductive(new InductiveDecl(N("Bool"), [], Type0, 0, 0,
            [
                new ConstructorDecl(N("Bool.false"), b),
                new ConstructorDecl(N("Bool.true"), b),
            ]), N("Bool.rec"));
        }

        public void AddTrue()
        {
            Tc.AddInductive(new InductiveDecl(N("True"), [], Prop, 0, 0,
            [
                new ConstructorDecl(N("True.intro"), C("True")),
            ]), N("True.rec"));
        }

        public void AddEq()
        {
            NameId u = N("u");
            LevelId lu = Levels.Param(u);
            ExprId sortU = Arena.Sort(lu);
            ExprId eqTy = Pi("α", sortU, Pi("a", V(0), Arrow(V(1), Prop)));
            ExprId reflTy = Pi("α", sortU, Pi("a", V(0), Apps(C("Eq", lu), V(1), V(0), V(0))));
            Tc.AddInductive(new InductiveDecl(N("Eq"), [u], eqTy, 2, 1,
            [
                new ConstructorDecl(N("Eq.refl"), reflTy),
            ]), N("Eq.rec"));
        }
    }

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void PiCursor_checks_nested_dependent_lambdas_with_matching_alias_and_whnf_domains(bool useValueChecker)
    {
        var w = new World(useValueChecker);
        w.AddNat();
        w.AddBool();
        w.AddEq();

        LevelId l1 = w.Levels.Literal(1);
        ExprId nat = w.C("Nat");
        ExprId zero = w.C("Nat.zero");

        // Alias NatAlias := Nat
        w.Tc.AddDeclaration(ConstantKind.Definition, w.N("NatAlias"), [], w.Type0, nat);
        ExprId natAlias = w.C("NatAlias");

        // Def TailPi (α : Type) (x : α) : Prop := ∀ (y : α), Eq α x y → Eq α x y
        ExprId eqXY = w.Apps(w.C("Eq", l1), w.V(2), w.V(1), w.V(0));
        ExprId tailPiBody = w.Pi("y", w.V(1), w.Arrow(eqXY, w.Apps(w.C("Eq", l1), w.V(3), w.V(2), w.V(1))));
        w.Tc.AddDeclaration(ConstantKind.Definition, w.N("TailPi"), [],
            w.Pi("α", w.Type0, w.Pi("x", w.V(0), w.Prop)),
            w.Lam("α", w.Type0, w.Lam("x", w.V(0), tailPiBody)));

        // Higher-order consumer taking a nested dependent lambda whose expected type
        // enters PiCursor on (α, x) and then unfolds TailPi via Whnf for (y, h).
        ExprId expectedFn = w.Pi("α", w.Type0, w.Pi("x", w.V(0), w.Apps(w.C("TailPi"), w.V(1), w.V(0))));
        w.Tc.AddDeclaration(ConstantKind.Axiom, w.N("useNested"), [],
            w.Arrow(expectedFn, nat), null);

        // Valid: matching domains + unfolded TailPi
        ExprId validArg = w.Lam("α", w.Type0, w.Lam("x", w.V(0),
            w.Lam("y", w.V(1), w.Lam("h", w.Apps(w.C("Eq", l1), w.V(2), w.V(1), w.V(0)), w.V(0)))));
        w.Tc.AddDeclaration(ConstantKind.Definition, w.N("okNested"), [], nat,
            w.Apps(w.C("useNested"), validArg));
        Assert.True(w.Env.Contains(w.N("okNested")));

        // Valid: alias domain mismatching syntax on inner binder (NatAlias vs Nat)
        ExprId aliasExpected = w.Pi("x", nat, w.Pi("y", nat, w.Apps(w.C("Eq", l1), nat, w.V(1), w.V(1))));
        w.Tc.AddDeclaration(ConstantKind.Axiom, w.N("useAlias"), [], w.Arrow(aliasExpected, nat), null);
        ExprId aliasArg = w.Lam("x", nat, w.Lam("y", natAlias, w.Apps(w.C("Eq.refl", l1), nat, w.V(1))));
        w.Tc.AddDeclaration(ConstantKind.Definition, w.N("okAlias"), [], nat,
            w.Apps(w.C("useAlias"), aliasArg));
        Assert.True(w.Env.Contains(w.N("okAlias")));

        // Adversarial: wrong inner domain (Bool instead of Nat) must throw
        ExprId badDomArg = w.Lam("x", nat, w.Lam("y", w.C("Bool"), w.Apps(w.C("Eq.refl", l1), nat, w.V(1))));
        Assert.Throws<TypeCheckException>(() =>
            w.Tc.AddDeclaration(ConstantKind.Definition, w.N("badInnerDom"), [], nat,
                w.Apps(w.C("useAlias"), badDomArg)));
        Assert.False(w.Env.Contains(w.N("badInnerDom")));

        // Adversarial: non-sort inner domain (Nat.zero instead of Nat) must throw
        ExprId nonSortArg = w.Lam("x", nat, w.Lam("y", zero, w.Apps(w.C("Eq.refl", l1), nat, w.V(1))));
        Assert.Throws<TypeCheckException>(() =>
            w.Tc.AddDeclaration(ConstantKind.Definition, w.N("badNonSort"), [], nat,
                w.Apps(w.C("useAlias"), nonSortArg)));
        Assert.False(w.Env.Contains(w.N("badNonSort")));

        // Adversarial: wrong body type after dependent PiCursor binders must throw
        ExprId badBodyArg = w.Lam("x", nat, w.Lam("y", nat, zero));
        Assert.Throws<TypeCheckException>(() =>
            w.Tc.AddDeclaration(ConstantKind.Definition, w.N("badBody"), [], nat,
                w.Apps(w.C("useAlias"), badBodyArg)));
        Assert.False(w.Env.Contains(w.N("badBody")));
    }

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void PiCursor_preserves_scope_across_interleaved_let_binding(bool useValueChecker)
    {
        var w = new World(useValueChecker);
        w.AddNat();
        w.AddBool();

        ExprId nat = w.C("Nat");
        ExprId expectedFn = w.Pi("α", w.Type0, w.Pi("z", w.V(0), w.V(1)));
        w.Tc.AddDeclaration(ConstantKind.Axiom, w.N("takeId"), [], w.Arrow(expectedFn, nat), null);

        // Adversarial: BVar(0) in inner lambda domain refers to let-bound `y := Nat`,
        // while BVar(0) in piExpr refers to `α`! Identical ExprId (BVar 0) under different envs MUST fail.
        ExprId badLetLam = w.Lam("α", w.Type0,
            w.Let("y", w.Type0, nat,
                w.Lam("z", w.V(0), w.V(0))));
        Assert.Throws<TypeCheckException>(() =>
            w.Tc.AddDeclaration(ConstantKind.Definition, w.N("badLetShadow"), [], nat,
                w.Apps(w.C("takeId"), badLetLam)));
        Assert.False(w.Env.Contains(w.N("badLetShadow")));

        // Valid: let-bound alias `y := α` makes BVar(0) agree with `α` in piEnv.
        ExprId goodLetLam = w.Lam("α", w.Type0,
            w.Let("y", w.Type0, w.V(0),
                w.Lam("z", w.V(0), w.V(0))));
        w.Tc.AddDeclaration(ConstantKind.Definition, w.N("goodLetAlias"), [], nat,
            w.Apps(w.C("takeId"), goodLetLam));
        Assert.True(w.Env.Contains(w.N("goodLetAlias")));
    }

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void OpenPrefix_and_TryLinkTelescope_enforce_universe_parameter_subset_soundness(bool useValueChecker)
    {
        var w = new World(useValueChecker);
        NameId u = w.N("u");
        NameId v = w.N("v");
        LevelId lu = w.Levels.Param(u);
        LevelId lv = w.Levels.Param(v);
        ExprId typeU = w.Arena.Sort(w.Levels.Succ(lu));
        ExprId typeV = w.Arena.Sort(w.Levels.Succ(lv));

        // Polymorphic helper `polyId.{u} (α : Type u) (x : α) : α := x`
        ExprId polyIdTy = w.Pi("α", typeU, w.Pi("x", w.V(0), w.V(1)));
        ExprId polyIdVal = w.Lam("α", typeU, w.Lam("x", w.V(0), w.V(0)));
        w.Tc.AddDeclaration(ConstantKind.Definition, w.N("polyId"), [u], polyIdTy, polyIdVal);

        // Warm OpenPrefix and TryLinkTelescope with [u]
        ExprId useUTy = w.Pi("α", typeU, w.Pi("x", w.V(0), w.V(1)));
        ExprId useUVal = w.Lam("α", typeU, w.Lam("x", w.V(0), w.Apps(w.C("polyId", lu), w.V(1), w.V(0))));
        w.Tc.AddDeclaration(ConstantKind.Definition, w.N("useU"), [u], useUTy, useUVal);

        // Superset [u, v] reuses both OpenPrefix(α : Type u) and TryLinkTelescope(polyId.{u})
        ExprId useUVTy = w.Pi("α", typeU, w.Pi("β", typeV, w.Pi("x", w.V(1), w.V(2))));
        ExprId useUVVal = w.Lam("α", typeU, w.Lam("β", typeV, w.Lam("x", w.V(1),
            w.Apps(w.C("polyId", lu), w.V(2), w.V(0)))));
        w.Tc.AddDeclaration(ConstantKind.Definition, w.N("useUV"), [u, v], useUVTy, useUVVal);
        Assert.True(w.Env.Contains(w.N("useUV")));

        // Disjoint [v] referencing undeclared `u` in OpenPrefix AND TryLinkTelescope MUST fail!
        Assert.Throws<TypeCheckException>(() =>
            w.Tc.AddDeclaration(ConstantKind.Definition, w.N("badOnlyV"), [v], useUTy, useUVal));
        Assert.False(w.Env.Contains(w.N("badOnlyV")));

        // Empty [] referencing undeclared `u` in TryLinkTelescope inside a monomorphic binder MUST fail!
        w.AddNat();
        ExprId nat = w.C("Nat");
        ExprId badCallVal = w.Lam("x", nat, w.Apps(w.C("polyId", lu), nat, w.V(0)));
        Assert.Throws<TypeCheckException>(() =>
            w.Tc.AddDeclaration(ConstantKind.Definition, w.N("badUndeclCall"), [], w.Arrow(nat, nat), badCallVal));
        Assert.False(w.Env.Contains(w.N("badUndeclCall")));
    }

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void Compiled_BVarApp1_and_Arrow_telescope_paths_handle_neutral_lambda_and_curried_heads(bool useValueChecker)
    {
        var w = new World(useValueChecker);
        w.AddNat();
        w.AddTrue();
        w.AddEq();

        LevelId l1 = w.Levels.Literal(1);
        ExprId nat = w.C("Nat");
        ExprId zero = w.C("Nat.zero");
        ExprId succZero = w.Apps(w.C("Nat.succ"), zero);

        // applyP : ∀ (α : Type) (P : α → Prop) (x : α), P x → P x
        // Exercises ArrowPropBase (for open Lam P), BVarApp1Base (for P x binder), and RetBVarApp1 (for P x return).
        ExprId applyPTy = w.Pi("α", w.Type0,
            w.Pi("P", w.Arrow(w.V(0), w.Prop),
                w.Pi("x", w.V(1),
                    w.Arrow(w.Apps(w.V(1), w.V(0)), w.Apps(w.V(2), w.V(1))))));
        ExprId applyPVal = w.Lam("α", w.Type0,
            w.Lam("P", w.Arrow(w.V(0), w.Prop),
                w.Lam("x", w.V(1),
                    w.Lam("h", w.Apps(w.V(1), w.V(0)), w.V(0)))));
        w.Tc.AddDeclaration(ConstantKind.Definition, w.N("applyP"), [], applyPTy, applyPVal);

        // 1) Neutral P (BVar): exercises RetBVarApp1 fast path (MkApp1) and BVarApp1Base match
        ExprId neutralVal = w.Lam("α", w.Type0,
            w.Lam("P", w.Arrow(w.V(0), w.Prop),
                w.Lam("x", w.V(1),
                    w.Lam("h", w.Apps(w.V(1), w.V(0)),
                        w.Apps(w.C("applyP"), w.V(3), w.V(2), w.V(1), w.V(0))))));
        w.Tc.AddDeclaration(ConstantKind.Definition, w.N("testNeutralP"), [], applyPTy, neutralVal);
        Assert.True(w.Env.Contains(w.N("testNeutralP")));

        // 2) Open lambda P := fun (_ : α) => True: exercises ArrowPropBase for Lam arg AND beta fallback in RetBVarApp1
        ExprId lamPTy = w.Pi("α", w.Type0, w.Pi("x", w.V(0), w.C("True")));
        ExprId lamPVal = w.Lam("α", w.Type0, w.Lam("x", w.V(0),
            w.Apps(w.C("applyP"), w.V(1), w.Lam("_", w.V(1), w.C("True")), w.V(0), w.C("True.intro"))));
        w.Tc.AddDeclaration(ConstantKind.Theorem, w.N("testLamP"), [], lamPTy, lamPVal);
        Assert.True(w.Env.Contains(w.N("testLamP")));

        // 3) Curried NeuApp head P := Eq Nat 0: exercises MkApp1 spine flattening in RetBVarApp1
        ExprId eq00 = w.Apps(w.C("Eq", l1), nat, zero, zero);
        ExprId curriedEq = w.Apps(w.C("Eq", l1), nat, zero);
        ExprId curriedVal = w.Apps(w.C("applyP"), nat, curriedEq, zero, w.Apps(w.C("Eq.refl", l1), nat, zero));
        w.Tc.AddDeclaration(ConstantKind.Theorem, w.N("testCurriedP"), [], eq00, curriedVal);
        Assert.True(w.Env.Contains(w.N("testCurriedP")));

        // 4) Adversarial: wrong proof `h : P y` supplied for `P x` MUST fail
        ExprId badArgTy = w.Pi("α", w.Type0,
            w.Pi("P", w.Arrow(w.V(0), w.Prop),
                w.Pi("x", w.V(1), w.Pi("y", w.V(2),
                    w.Arrow(w.Apps(w.V(2), w.V(0)), w.Apps(w.V(3), w.V(2)))))));
        ExprId badArgVal = w.Lam("α", w.Type0,
            w.Lam("P", w.Arrow(w.V(0), w.Prop),
                w.Lam("x", w.V(1), w.Lam("y", w.V(2),
                    w.Lam("h", w.Apps(w.V(2), w.V(0)),
                        w.Apps(w.C("applyP"), w.V(4), w.V(3), w.V(2), w.V(0)))))));
        Assert.Throws<TypeCheckException>(() =>
            w.Tc.AddDeclaration(ConstantKind.Theorem, w.N("badPArg"), [], badArgTy, badArgVal));
        Assert.False(w.Env.Contains(w.N("badPArg")));

        // 5) RetArrowBVar and ArrowBVarBase (open Lam arg)
        ExprId mkConstFnTy = w.Pi("α", w.Type0, w.Pi("β", w.Type0, w.Arrow(w.Arrow(w.V(1), w.V(1)), w.Arrow(w.V(2), w.V(2)))));
        ExprId mkConstFnVal = w.Lam("α", w.Type0, w.Lam("β", w.Type0, w.Lam("f", w.Arrow(w.V(1), w.V(1)), w.V(0))));
        w.Tc.AddDeclaration(ConstantKind.Definition, w.N("mkConstFn"), [], mkConstFnTy, mkConstFnVal);

        ExprId useArrowTy = w.Pi("α", w.Type0, w.Pi("x", w.V(0), w.Arrow(w.V(1), w.V(2))));
        ExprId useArrowVal = w.Lam("α", w.Type0, w.Lam("x", w.V(0),
            w.Apps(w.C("mkConstFn"), w.V(1), w.V(1), w.Lam("_", w.V(1), w.V(1)))));
        w.Tc.AddDeclaration(ConstantKind.Definition, w.N("useArrow"), [], useArrowTy, useArrowVal);
        Assert.True(w.Env.Contains(w.N("useArrow")));

        // Adversarial: Eq Nat 0 1 is NOT provable by Eq.refl 0 via curried head
        ExprId eq01 = w.Apps(w.C("Eq", l1), nat, zero, succZero);
        Assert.Throws<TypeCheckException>(() =>
            w.Tc.AddDeclaration(ConstantKind.Theorem, w.N("badCurriedEq"), [], eq01, curriedVal));
        Assert.False(w.Env.Contains(w.N("badCurriedEq")));
    }

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void EvalRev_nondependent_forall_in_telescope_handles_shifted_bvars_soundly(bool useValueChecker)
    {
        var w = new World(useValueChecker);
        w.AddNat();
        w.AddEq();

        LevelId l1 = w.Levels.Literal(1);
        ExprId nat = w.C("Nat");
        ExprId zero = w.C("Nat.zero");
        ExprId succZero = w.Apps(w.C("Nat.succ"), zero);

        // implEq : ∀ (a b : Nat), (Eq Nat a b → Eq Nat a b) → Eq Nat a b → Eq Nat a b
        // Binder 2 has a non-dependent open compound ForallE (Eq Nat a b -> Eq Nat a b),
        // exercising EvalRevCompound's stack-shifted non-dependent ForallE path, followed
        // by binder 3 at revEnv length 3 referencing the same Eq Nat a b pattern.
        ExprId eqAB_at2 = w.Apps(w.C("Eq", l1), nat, w.V(1), w.V(0));
        ExprId eqAB_shifted = w.Apps(w.C("Eq", l1), nat, w.V(2), w.V(1));
        ExprId implEqTy = w.Pi("a", nat, w.Pi("b", nat,
            w.Arrow(w.Arrow(eqAB_at2, eqAB_shifted),
                w.Arrow(w.Apps(w.C("Eq", l1), nat, w.V(2), w.V(1)),
                        w.Apps(w.C("Eq", l1), nat, w.V(3), w.V(2))))));
        ExprId implEqVal = w.Lam("a", nat, w.Lam("b", nat,
            w.Lam("f", w.Arrow(eqAB_at2, eqAB_shifted),
                w.Lam("h", w.Apps(w.C("Eq", l1), nat, w.V(2), w.V(1)),
                    w.Apps(w.V(1), w.V(0))))));
        w.Tc.AddDeclaration(ConstantKind.Theorem, w.N("implEq"), [], implEqTy, implEqVal);

        // Valid call with open lambda for binder 2
        ExprId callTy = w.Pi("x", nat, w.Arrow(w.Apps(w.C("Eq", l1), nat, w.V(0), w.V(0)), w.Apps(w.C("Eq", l1), nat, w.V(1), w.V(1))));
        ExprId callVal = w.Lam("x", nat, w.Lam("h", w.Apps(w.C("Eq", l1), nat, w.V(0), w.V(0)),
            w.Apps(w.C("implEq"), w.V(1), w.V(1),
                w.Lam("p", w.Apps(w.C("Eq", l1), nat, w.V(1), w.V(1)), w.V(0)),
                w.V(0))));
        w.Tc.AddDeclaration(ConstantKind.Theorem, w.N("callImplEq"), [], callTy, callVal);
        Assert.True(w.Env.Contains(w.N("callImplEq")));

        // Adversarial: wrong target in open lambda for binder 2 MUST fail
        ExprId badCallVal = w.Lam("x", nat, w.Lam("h", w.Apps(w.C("Eq", l1), nat, w.V(0), w.V(0)),
            w.Apps(w.C("implEq"), zero, succZero,
                w.Lam("p", w.Apps(w.C("Eq", l1), nat, zero, zero), w.V(0)),
                w.V(0))));
        Assert.Throws<TypeCheckException>(() =>
            w.Tc.AddDeclaration(ConstantKind.Theorem, w.N("badImplEq"), [], callTy, badCallVal));
        Assert.False(w.Env.Contains(w.N("badImplEq")));
    }

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void CheckDeclaration_closed_app_type_accepts_valid_and_rejects_non_sort_or_mismatch(bool useValueChecker)
    {
        var w = new World(useValueChecker);
        w.AddNat();
        w.AddEq();

        LevelId l1 = w.Levels.Literal(1);
        ExprId nat = w.C("Nat");
        ExprId zero = w.C("Nat.zero");
        ExprId succZero = w.Apps(w.C("Nat.succ"), zero);

        // Valid closed App declaration type: Eq Nat 0 0
        ExprId eq00 = w.Apps(w.C("Eq", l1), nat, zero, zero);
        ExprId refl0 = w.Apps(w.C("Eq.refl", l1), nat, zero);
        w.Tc.AddDeclaration(ConstantKind.Theorem, w.N("okClosedApp"), [], eq00, refl0);
        Assert.True(w.Env.Contains(w.N("okClosedApp")));

        // Adversarial 1: closed App type that is NOT a Sort (`Nat.succ 0 : Nat`) MUST fail
        Assert.Throws<TypeCheckException>(() =>
            w.Tc.AddDeclaration(ConstantKind.Definition, w.N("badNotSort"), [], succZero, zero));
        Assert.False(w.Env.Contains(w.N("badNotSort")));

        // Adversarial 2: valid closed App type (`Eq Nat 0 1`) with wrong proof (`Eq.refl 0`) MUST fail
        ExprId eq01 = w.Apps(w.C("Eq", l1), nat, zero, succZero);
        Assert.Throws<TypeCheckException>(() =>
            w.Tc.AddDeclaration(ConstantKind.Theorem, w.N("badClosedAppVal"), [], eq01, refl0));
        Assert.False(w.Env.Contains(w.N("badClosedAppVal")));

        // Adversarial 3: closed App type containing an undeclared universe param MUST fail
        NameId u = w.N("u");
        LevelId lu = w.Levels.Param(u);
        ExprId badUndeclEq = w.Apps(w.C("Eq", lu), nat, zero, zero);
        Assert.Throws<TypeCheckException>(() =>
            w.Tc.AddDeclaration(ConstantKind.Theorem, w.N("badClosedAppUndecl"), [], badUndeclEq, refl0));
        Assert.False(w.Env.Contains(w.N("badClosedAppUndecl")));
    }

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void PiCursor_respects_tight_fuel_and_traversal_budgets_and_rolls_back(bool useValueChecker)
    {
        var w = new World(useValueChecker);
        w.AddNat();
        ExprId nat = w.C("Nat");
        ExprId fnTy = w.Pi("a", nat, w.Pi("b", nat, w.Pi("c", nat, nat)));
        w.Tc.AddDeclaration(ConstantKind.Axiom, w.N("use3"), [], w.Arrow(fnTy, nat), null);

        ExprId lam3 = w.Lam("a", nat, w.Lam("b", nat, w.Lam("c", nat, w.V(0))));
        w.Tc.FuelPerDeclaration = 2;
        Assert.Throws<BudgetExceededException>(() =>
            w.Tc.AddDeclaration(ConstantKind.Definition, w.N("overFuel"), [], nat,
                w.Apps(w.C("use3"), lam3)));
        Assert.False(w.Env.Contains(w.N("overFuel")));
        w.Tc.FuelPerDeclaration = TypeChecker.NoLimit;

        if (useValueChecker)
        {
            w.Tc.MaxTraverseStepsPerDeclaration = 5;
            Assert.Throws<BudgetExceededException>(() =>
                w.Tc.AddDeclaration(ConstantKind.Definition, w.N("overTraverse"), [], nat,
                    w.Apps(w.C("use3"), lam3)));
            Assert.False(w.Env.Contains(w.N("overTraverse")));
            w.Tc.MaxTraverseStepsPerDeclaration = TypeChecker.NoLimit;
        }

        // Clearing the tight budget allows checking cleanly afterward.
        w.Tc.AddDeclaration(ConstantKind.Definition, w.N("withinBudget"), [], nat,
            w.Apps(w.C("use3"), lam3));
        Assert.True(w.Env.Contains(w.N("withinBudget")));
    }
}
