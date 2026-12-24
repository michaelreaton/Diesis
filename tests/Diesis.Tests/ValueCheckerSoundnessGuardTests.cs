// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Numerics;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// Systematic soundness guard tests covering acceptance, skip, cache-hit, and throw-guard sites
/// across <see cref="ValueChecker"/> (DefEq, Infer, Whnf, closed scratch compaction, Direct, and
/// declaration checking). Runs against both the value kernel and the classic term kernel via
/// <see cref="DualKernelTestBase"/>.
/// </summary>
public abstract class ValueCheckerSoundnessGuardTestsBase(ValueKernelClassGuard guard) : DualKernelTestBase(guard)
{
    private sealed class EnvBuilder
    {
        public NameTable Names { get; } = new();
        public LevelArena Levels { get; } = new();
        public ExprArena Arena { get; }
        public Env Env { get; } = new();
        public TypeChecker Tc { get; }

        public EnvBuilder(bool useValueChecker)
        {
            Arena = new ExprArena(Levels);
            Tc = new TypeChecker(Env, Arena)
            {
                MotiveUniverse = Names.FromParts("u"),
                UseValueChecker = useValueChecker,
            };
        }

        public ExprId Prop => Arena.Sort(LevelArena.Zero);
        public ExprId Type0 => Arena.Sort(Levels.Literal(1));
        public ExprId Type1 => Arena.Sort(Levels.Literal(2));
        public NameId N(string s) => Names.FromParts(s.Split('.'));
        public ExprId C(string s) => Arena.Const(N(s), ReadOnlySpan<LevelId>.Empty);
        public ExprId C(string s, params LevelId[] ls) => Arena.Const(N(s), ls);
        public ExprId Ap(ExprId f, params ExprId[] args)
        {
            ExprId acc = f;
            for (int i = 0; i < args.Length; i++) acc = Arena.App(acc, args[i]);
            return acc;
        }
        public ExprId Arrow(ExprId a, ExprId b) => Arena.Forall(N("_"), a, b);
        public ExprId Pi(string name, ExprId a, ExprId b) => Arena.Forall(N(name), a, b);
        public ExprId Lam(string name, ExprId a, ExprId b) => Arena.Lam(N(name), a, b);
        public ExprId Let(string name, ExprId ty, ExprId val, ExprId body) => Arena.Let(N(name), ty, val, body);

        public void AddCoreBuiltinsAndEq()
        {
            TestBuiltins.Reserve(Names, Arena, Tc)
                .AddNat().AddBool().AddPred().AddAdd().AddSub().AddMul().AddBeq().AddBle();

            NameId u = N("u");
            LevelId lu = Levels.Param(u);
            ExprId sortU = Arena.Sort(lu);
            Tc.MotiveUniverse = N("v");
            // Eq.{u} : (α : Sort u) -> α -> α -> Prop
            ExprId eqType = Pi("α", sortU, Arrow(Arena.BVar(0), Arrow(Arena.BVar(1), Prop)));
            ExprId reflType = Pi("α", sortU, Pi("a", Arena.BVar(0),
                Ap(C("Eq", lu), Arena.BVar(1), Arena.BVar(0), Arena.BVar(0))));
            Tc.AddInductive(
                new InductiveDecl(N("Eq"), [u], eqType, 2, 1, [new ConstructorDecl(N("Eq.refl"), reflType)]),
                N("Eq.rec"));
            Tc.MotiveUniverse = u;
        }

        public void AddPairAndUnits()
        {
            // UnitA, UnitB : Type 0 (distinct zero-field eta structures)
            Tc.AddInductive(
                new InductiveDecl(N("UnitA"), [], Type0, 0, 0, [new ConstructorDecl(N("UnitA.mk"), C("UnitA"))]),
                N("UnitA.rec"));
            Tc.AddInductive(
                new InductiveDecl(N("UnitB"), [], Type0, 0, 0, [new ConstructorDecl(N("UnitB.mk"), C("UnitB"))]),
                N("UnitB.rec"));

            // Pair.{u, v} : (α : Sort u) -> (β : Sort v) -> Sort (max 1 (max u v))
            NameId u = N("u"), v = N("v"), w = N("w");
            LevelId lu = Levels.Param(u), lv = Levels.Param(v);
            LevelId l1 = Levels.Literal(1);
            ExprId sortU = Arena.Sort(lu), sortV = Arena.Sort(lv);
            ExprId pairSort = Arena.Sort(Levels.Max(l1, Levels.Max(lu, lv)));
            ExprId pairType = Pi("α", sortU, Pi("β", sortV, pairSort));
            ExprId pairMk = Pi("α", sortU, Pi("β", sortV,
                Arrow(Arena.BVar(1), Arrow(Arena.BVar(1), Ap(C("Pair", lu, lv), Arena.BVar(3), Arena.BVar(2))))));
            Tc.MotiveUniverse = w;
            Tc.AddInductive(
                new InductiveDecl(N("Pair"), [u, v], pairType, 2, 0, [new ConstructorDecl(N("Pair.mk"), pairMk)]),
                N("Pair.rec"));
            Tc.MotiveUniverse = u;
        }

        public ExprId EqOf(LevelId level, ExprId ty, ExprId lhs, ExprId rhs)
            => Ap(C("Eq", level), ty, lhs, rhs);

        public ExprId ReflOf(LevelId level, ExprId ty, ExprId val)
            => Ap(C("Eq.refl", level), ty, val);
    }

    private EnvBuilder NewBuilder() => new(UseValueChecker);

    // =====================================================================
    // 1. Universe-argument lists (LevelsEquiv / ConstHeadLevelsEquiv)
    //    in all 4 positions through declarations
    // =====================================================================

    [Fact]
    public void Universe_argument_mismatch_rejected_for_stuck_constants_in_declarations()
    {
        EnvBuilder b = NewBuilder();
        b.AddCoreBuiltinsAndEq();
        NameId u = b.N("u"), v = b.N("v");
        LevelId l0 = LevelArena.Zero, l1 = b.Levels.Literal(1), l2 = b.Levels.Literal(2);
        LevelId lu = b.Levels.Param(u), lv = b.Levels.Param(v);

        b.Tc.AddDeclaration(ConstantKind.Axiom, b.N("UTag"), [u], b.Type0, null);

        // Positive control: equivalent levels max u 0 == u
        ExprId okEq = b.EqOf(l2, b.Type0, b.C("UTag", b.Levels.Max(lu, l0)), b.C("UTag", lu));
        b.Tc.AddDeclaration(ConstantKind.Theorem, b.N("okStuck"), [u], okEq, b.ReflOf(l2, b.Type0, b.C("UTag", lu)));

        // Concrete mismatch: UTag.{0} vs UTag.{1}
        ExprId badConcrete = b.EqOf(l2, b.Type0, b.C("UTag", l0), b.C("UTag", l1));
        Assert.Throws<TypeCheckException>(() =>
            b.Tc.AddDeclaration(ConstantKind.Theorem, b.N("badStuck01"), [], badConcrete,
                b.ReflOf(l2, b.Type0, b.C("UTag", l0))));

        // Parametric mismatch: UTag.{u} vs UTag.{v}
        ExprId badParams = b.EqOf(l2, b.Type0, b.C("UTag", lu), b.C("UTag", lv));
        Assert.Throws<TypeCheckException>(() =>
            b.Tc.AddDeclaration(ConstantKind.Theorem, b.N("badStuckUV"), [u, v], badParams,
                b.ReflOf(l2, b.Type0, b.C("UTag", lu))));
    }

    [Fact]
    public void Universe_argument_mismatch_rejected_for_applied_stuck_heads_in_declarations()
    {
        EnvBuilder b = NewBuilder();
        b.AddCoreBuiltinsAndEq();
        NameId u = b.N("u"), v = b.N("v");
        LevelId l0 = LevelArena.Zero, l1 = b.Levels.Literal(1), l2 = b.Levels.Literal(2);
        LevelId lu = b.Levels.Param(u), lv = b.Levels.Param(v);

        b.Tc.AddDeclaration(ConstantKind.Axiom, b.N("UFn"), [u], b.Arrow(b.C("Nat"), b.Type0), null);

        ExprId z = b.Arena.NatLit(0);
        ExprId bad01 = b.EqOf(l2, b.Type0, b.Ap(b.C("UFn", l0), z), b.Ap(b.C("UFn", l1), z));
        Assert.Throws<TypeCheckException>(() =>
            b.Tc.AddDeclaration(ConstantKind.Theorem, b.N("badAppHead01"), [], bad01,
                b.ReflOf(l2, b.Type0, b.Ap(b.C("UFn", l0), z))));

        ExprId badUV = b.EqOf(l2, b.Type0, b.Ap(b.C("UFn", lu), z), b.Ap(b.C("UFn", lv), z));
        Assert.Throws<TypeCheckException>(() =>
            b.Tc.AddDeclaration(ConstantKind.Theorem, b.N("badAppHeadUV"), [u, v], badUV,
                b.ReflOf(l2, b.Type0, b.Ap(b.C("UFn", lu), z))));
    }

    [Fact]
    public void Universe_argument_mismatch_rejected_in_lazy_unfold_same_definition_path()
    {
        EnvBuilder b = NewBuilder();
        b.AddCoreBuiltinsAndEq();
        NameId u = b.N("u"), v = b.N("v");
        LevelId l0 = LevelArena.Zero, l1 = b.Levels.Literal(1), l2 = b.Levels.Literal(2);
        LevelId lu = b.Levels.Param(u), lv = b.Levels.Param(v);

        b.Tc.AddDeclaration(ConstantKind.Axiom, b.N("UFn"), [u], b.Arrow(b.C("Nat"), b.Type0), null);
        // Regular definition: hits LazyDeltaReductionStep same-def ConstHeadLevelsEquiv fast path.
        b.Tc.AddDeclaration(ConstantKind.Definition, b.N("UDef"), [u],
            b.Arrow(b.C("Nat"), b.Type0),
            b.Lam("n", b.C("Nat"), b.Ap(b.C("UFn", lu), b.Arena.BVar(0))),
            ReducibilityKind.Regular);

        ExprId z = b.Arena.NatLit(0);
        ExprId bad01 = b.EqOf(l2, b.Type0, b.Ap(b.C("UDef", l0), z), b.Ap(b.C("UDef", l1), z));
        Assert.Throws<TypeCheckException>(() =>
            b.Tc.AddDeclaration(ConstantKind.Theorem, b.N("badLazyDef01"), [], bad01,
                b.ReflOf(l2, b.Type0, b.Ap(b.C("UDef", l0), z))));

        ExprId badUV = b.EqOf(l2, b.Type0, b.Ap(b.C("UDef", lu), z), b.Ap(b.C("UDef", lv), z));
        Assert.Throws<TypeCheckException>(() =>
            b.Tc.AddDeclaration(ConstantKind.Theorem, b.N("badLazyDefUV"), [u, v], badUV,
                b.ReflOf(l2, b.Type0, b.Ap(b.C("UDef", lu), z))));

        // Same universe, differing argument must also be rejected in the same-def path.
        ExprId badArg = b.EqOf(l2, b.Type0, b.Ap(b.C("UDef", l0), b.Arena.NatLit(0)), b.Ap(b.C("UDef", l0), b.Arena.NatLit(1)));
        Assert.Throws<TypeCheckException>(() =>
            b.Tc.AddDeclaration(ConstantKind.Theorem, b.N("badLazyDefArg"), [], badArg,
                b.ReflOf(l2, b.Type0, b.Ap(b.C("UDef", l0), b.Arena.NatLit(0)))));
    }

    [Fact]
    public void Universe_argument_mismatch_rejected_for_projections_in_declarations()
    {
        EnvBuilder b = NewBuilder();
        b.AddCoreBuiltinsAndEq();
        NameId u = b.N("u"), v = b.N("v");
        LevelId l0 = LevelArena.Zero, l1 = b.Levels.Literal(1);
        LevelId lu = b.Levels.Param(u), lv = b.Levels.Param(v);

        b.Tc.AddDeclaration(ConstantKind.Axiom, b.N("UTag"), [u], b.Type0, null);
        b.Tc.MotiveUniverse = v;
        b.Tc.AddInductive(
            new InductiveDecl(b.N("UBox"), [u], b.Type0, 0, 0,
                [new ConstructorDecl(b.N("UBox.mk"), b.Arrow(b.C("UTag", lu), b.C("UBox", lu)))]),
            b.N("UBox.rec"));
        b.Tc.AddInductive(
            new InductiveDecl(b.N("UBoxNat"), [u], b.Type0, 0, 0,
                [new ConstructorDecl(b.N("UBoxNat.mk"), b.Arrow(b.C("Nat"), b.C("UBoxNat", lu)))]),
            b.N("UBoxNat.rec"));
        b.Tc.MotiveUniverse = u;
        b.Tc.AddDeclaration(ConstantKind.Axiom, b.N("fUBox"), [u], b.Arrow(b.C("Nat"), b.C("UBoxNat", lu)), null);

        // Projection field type carries structure universe: UBox.{u}.0 : UTag.{u}, not UTag.{v}.
        Assert.Throws<TypeCheckException>(() =>
            b.Tc.AddDeclaration(ConstantKind.Definition, b.N("badProjUV"), [u, v],
                b.Arrow(b.C("UBox", lu), b.C("UTag", lv)),
                b.Lam("x", b.C("UBox", lu), b.Arena.Proj(b.N("UBox"), 0, b.Arena.BVar(0)))));

        Assert.Throws<TypeCheckException>(() =>
            b.Tc.AddDeclaration(ConstantKind.Definition, b.N("badProj01"), [],
                b.Arrow(b.C("UBox", l0), b.C("UTag", l1)),
                b.Lam("x", b.C("UBox", l0), b.Arena.Proj(b.N("UBox"), 0, b.Arena.BVar(0)))));

        // Stuck NeuProj vs NeuProj whose targets differ only in universe argument:
        // (fUBox.{0} 0).0 vs (fUBox.{1} 0).0, both of type Nat.
        ExprId p0 = b.Arena.Proj(b.N("UBoxNat"), 0, b.Ap(b.C("fUBox", l0), b.Arena.NatLit(0)));
        ExprId p1 = b.Arena.Proj(b.N("UBoxNat"), 0, b.Ap(b.C("fUBox", l1), b.Arena.NatLit(0)));
        Assert.Throws<TypeCheckException>(() =>
            b.Tc.AddDeclaration(ConstantKind.Theorem, b.N("badProjTarget"), [],
                b.EqOf(l1, b.C("Nat"), p0, p1),
                b.ReflOf(l1, b.C("Nat"), p0)));
    }

    // =====================================================================
    // 2. Unit-like rule and TryEtaStruct type checks
    // =====================================================================

    [Fact]
    public void Unit_like_rule_rejects_inhabitants_of_distinct_unit_like_and_data_types()
    {
        EnvBuilder b = NewBuilder();
        b.AddCoreBuiltinsAndEq();
        b.AddPairAndUnits();
        b.Tc.AddDeclaration(ConstantKind.Axiom, b.N("ua"), [], b.C("UnitA"), null);
        b.Tc.AddDeclaration(ConstantKind.Axiom, b.N("ub"), [], b.C("UnitB"), null);

        // Same unit-like type IS equal (both via DirectIsDefEq and via declaration).
        Assert.True(b.Tc.IsDefEq(b.C("ua"), b.C("UnitA.mk")));
        b.Tc.AddDeclaration(ConstantKind.Theorem, b.N("okUnit"), [],
            b.EqOf(b.Levels.Literal(1), b.C("UnitA"), b.C("ua"), b.C("UnitA.mk")),
            b.ReflOf(b.Levels.Literal(1), b.C("UnitA"), b.C("ua")));

        // Distinct zero-field structures must NOT be equal (catches IsDefEqUnitLike dropping IsDefEq(xType, yType)
        // AND catches TryEtaStruct dropping IsDefEq(TypeOf(t), TypeOf(s)) on zero-field constructors!).
        Assert.False(b.Tc.IsDefEq(b.C("ua"), b.C("ub")));
        Assert.False(b.Tc.IsDefEq(b.C("ub"), b.C("ua")));
        Assert.False(b.Tc.IsDefEq(b.C("ua"), b.C("UnitB.mk")));
        Assert.False(b.Tc.IsDefEq(b.C("UnitA.mk"), b.C("ub")));
        Assert.False(b.Tc.IsDefEq(b.C("UnitA.mk"), b.C("UnitB.mk")));
        Assert.False(b.Tc.IsDefEq(b.C("ua"), b.Arena.NatLit(0)));

        // Lambda form comparing bound locals of distinct unit-like types.
        ExprId lamA = b.Lam("x", b.C("UnitA"), b.Lam("y", b.C("UnitB"), b.Arena.BVar(1)));
        ExprId lamB = b.Lam("x", b.C("UnitA"), b.Lam("y", b.C("UnitB"), b.Arena.BVar(0)));
        Assert.False(b.Tc.IsDefEq(lamA, lamB));

        // Non-zero-field structure must NOT be equated by IsDefEqUnitLike.
        LevelId l1 = b.Levels.Literal(1);
        ExprId pairNN = b.Ap(b.C("Pair", l1, l1), b.C("Nat"), b.C("Nat"));
        b.Tc.AddDeclaration(ConstantKind.Axiom, b.N("p1"), [], pairNN, null);
        b.Tc.AddDeclaration(ConstantKind.Axiom, b.N("p2"), [], pairNN, null);
        Assert.Throws<TypeCheckException>(() =>
            b.Tc.AddDeclaration(ConstantKind.Theorem, b.N("badPairUnit"), [],
                b.EqOf(l1, pairNN, b.C("p1"), b.C("p2")),
                b.ReflOf(l1, pairNN, b.C("p1"))));
    }

    // =====================================================================
    // 3. General application path (<= 32 and > 32, FullArgIndex throw sites)
    // =====================================================================

    [Fact]
    public void Application_checks_reject_wrong_argument_and_non_function_in_small_and_large_spines()
    {
        EnvBuilder b = NewBuilder();
        b.AddCoreBuiltinsAndEq();

        // <= 32: non-function head (BVar and Const) -> InferApp line 384
        Assert.Throws<TypeCheckException>(() =>
            b.Tc.AddDeclaration(ConstantKind.Definition, b.N("badNonFnBVar"), [],
                b.Arrow(b.C("Nat"), b.C("Nat")),
                b.Lam("x", b.C("Nat"), b.Ap(b.Arena.BVar(0), b.Arena.NatLit(0)))));
        Assert.Throws<TypeCheckException>(() =>
            b.Tc.AddDeclaration(ConstantKind.Definition, b.N("badNonFnConst"), [],
                b.C("Nat"),
                b.Ap(b.C("Nat.zero"), b.Arena.NatLit(0))));

        // <= 32: wrong arg type on Const-head fast path -> InferApp line 356
        Assert.Throws<TypeCheckException>(() =>
            b.Tc.AddDeclaration(ConstantKind.Definition, b.N("badConstArg"), [],
                b.C("Nat"),
                b.Ap(b.C("Nat.succ"), b.C("Bool.true"))));

        // <= 32: wrong arg type on general path (BVar head AND alias-type Const head) -> InferApp line 408
        Assert.Throws<TypeCheckException>(() =>
            b.Tc.AddDeclaration(ConstantKind.Definition, b.N("badBVarArg"), [],
                b.Arrow(b.Arrow(b.C("Nat"), b.C("Nat")), b.C("Nat")),
                b.Lam("f", b.Arrow(b.C("Nat"), b.C("Nat")), b.Ap(b.Arena.BVar(0), b.C("Bool.true")))));

        b.Tc.AddDeclaration(ConstantKind.Definition, b.N("NatFn"), [], b.Type0, b.Arrow(b.C("Nat"), b.C("Nat")));
        b.Tc.AddDeclaration(ConstantKind.Axiom, b.N("fnAlias"), [], b.C("NatFn"), null);
        Assert.Throws<TypeCheckException>(() =>
            b.Tc.AddDeclaration(ConstantKind.Definition, b.N("badAliasArg"), [],
                b.C("Nat"),
                b.Ap(b.C("fnAlias"), b.C("Bool.true"))));

        // > 32 (35 args): build 35-arg Nat -> ... -> Nat type
        const int arity = 35;
        ExprId bigType = b.C("Nat");
        for (int i = 0; i < arity; i++) bigType = b.Arrow(b.C("Nat"), bigType);
        b.Tc.AddDeclaration(ConstantKind.Axiom, b.N("bigFn"), [], bigType, null);

        ExprId Apply35(ExprId head, int badAt)
        {
            ExprId acc = head;
            for (int i = 0; i < arity; i++)
                acc = b.Arena.App(acc, i == badAt ? b.C("Bool.true") : b.Arena.NatLit(0));
            return acc;
        }

        // Positive control for 35-arg Const and BVar
        b.Tc.AddDeclaration(ConstantKind.Definition, b.N("okBigConst"), [], b.C("Nat"), Apply35(b.C("bigFn"), -1));
        b.Tc.AddDeclaration(ConstantKind.Definition, b.N("okBigBVar"), [],
            b.Arrow(bigType, b.C("Nat")),
            b.Lam("f", bigType, Apply35(b.Arena.BVar(0), -1)));

        // > 32 Const-head wrong arg type -> InferAppLarge line 513
        Assert.Throws<TypeCheckException>(() =>
            b.Tc.AddDeclaration(ConstantKind.Definition, b.N("badBigConstArg"), [], b.C("Nat"),
                Apply35(b.C("bigFn"), 34)));

        // > 32 non-function 36th arg -> InferAppLarge line 546
        Assert.Throws<TypeCheckException>(() =>
            b.Tc.AddDeclaration(ConstantKind.Definition, b.N("badBigOverApplied"), [], b.C("Nat"),
                b.Arena.App(Apply35(b.C("bigFn"), -1), b.Arena.NatLit(0))));

        // > 32 general BVar-head wrong arg type -> InferAppLarge line 570
        Assert.Throws<TypeCheckException>(() =>
            b.Tc.AddDeclaration(ConstantKind.Definition, b.N("badBigBVarArg"), [],
                b.Arrow(bigType, b.C("Nat")),
                b.Lam("f", bigType, Apply35(b.Arena.BVar(0), 34))));

        // > 32 Const-head universe-param arity & undeclared param -> InferAppLarge lines 459, 464
        NameId u = b.N("u");
        b.Tc.AddDeclaration(ConstantKind.Axiom, b.N("bigPoly"), [u], bigType, null);
        Assert.Throws<TypeCheckException>(() =>
            b.Tc.AddDeclaration(ConstantKind.Definition, b.N("badBigPolyArity"), [], b.C("Nat"),
                Apply35(b.C("bigPoly"), -1)));
        Assert.Throws<TypeCheckException>(() =>
            b.Tc.AddDeclaration(ConstantKind.Definition, b.N("badBigPolyUndecl"), [], b.C("Nat"),
                Apply35(b.C("bigPoly", b.Levels.Param(u)), -1)));
    }

    // =====================================================================
    // 4. Let binding value/type mismatch (InferLet & CheckTermCore)
    // =====================================================================

    [Fact]
    public void Let_binding_mismatches_rejected_in_inferred_and_checked_positions()
    {
        EnvBuilder b = NewBuilder();
        b.AddCoreBuiltinsAndEq();

        // Inferred position (inside argument to Nat.succ) -> InferLet line 743
        Assert.Throws<TypeCheckException>(() =>
            b.Tc.AddDeclaration(ConstantKind.Definition, b.N("badLetInfer"), [], b.C("Nat"),
                b.Ap(b.C("Nat.succ"), b.Let("x", b.C("Nat"), b.C("Bool.true"), b.Arena.NatLit(0)))));

        // Inferred position with BVar let value -> InferLet lines 739-743
        Assert.Throws<TypeCheckException>(() =>
            b.Tc.AddDeclaration(ConstantKind.Definition, b.N("badLetInferBVar"), [],
                b.Arrow(b.C("Bool"), b.C("Nat")),
                b.Lam("v", b.C("Bool"),
                    b.Ap(b.C("Nat.succ"), b.Let("x", b.C("Nat"), b.Arena.BVar(0), b.Arena.NatLit(0))))));

        // Inferred position with non-type let annotation -> InferLet line 737
        Assert.Throws<TypeCheckException>(() =>
            b.Tc.AddDeclaration(ConstantKind.Definition, b.N("badLetInferTy"), [], b.C("Nat"),
                b.Ap(b.C("Nat.succ"), b.Let("x", b.Arena.NatLit(0), b.Arena.NatLit(0), b.Arena.NatLit(0)))));

        // Checked top-level position -> CheckTermCore lines 851, 853
        Assert.Throws<TypeCheckException>(() =>
            b.Tc.AddDeclaration(ConstantKind.Definition, b.N("badLetCheckVal"), [], b.C("Nat"),
                b.Let("x", b.C("Nat"), b.C("Bool.true"), b.Arena.NatLit(0))));
        Assert.Throws<TypeCheckException>(() =>
            b.Tc.AddDeclaration(ConstantKind.Definition, b.N("badLetCheckTy"), [], b.C("Nat"),
                b.Let("x", b.Arena.NatLit(0), b.Arena.NatLit(0), b.Arena.NatLit(0))));
    }

    // =====================================================================
    // 5. Lambda domain mismatch (CheckDeclaration joint peel & CheckTermCore)
    // =====================================================================

    [Fact]
    public void Lambda_domain_mismatch_rejected_in_joint_peel_and_check_term()
    {
        EnvBuilder b = NewBuilder();
        b.AddCoreBuiltinsAndEq();

        // Joint peel 1st binder (unused variable, so only domain comparison catches it) -> ValueChecker.cs:363-364
        Assert.Throws<TypeCheckException>(() =>
            b.Tc.AddDeclaration(ConstantKind.Definition, b.N("badLamJoint1"), [],
                b.Arrow(b.C("Nat"), b.C("Nat")),
                b.Lam("x", b.C("Bool"), b.Arena.NatLit(0))));

        // Joint peel 2nd binder -> ValueChecker.cs:363-364
        Assert.Throws<TypeCheckException>(() =>
            b.Tc.AddDeclaration(ConstantKind.Definition, b.N("badLamJoint2"), [],
                b.Arrow(b.C("Nat"), b.Arrow(b.C("Nat"), b.C("Nat"))),
                b.Lam("x", b.C("Nat"), b.Lam("y", b.C("Bool"), b.Arena.BVar(1)))));

        // Joint peel non-type domain -> ValueChecker.cs:360
        Assert.Throws<TypeCheckException>(() =>
            b.Tc.AddDeclaration(ConstantKind.Definition, b.N("badLamJointNonSort"), [],
                b.Arrow(b.C("Nat"), b.C("Nat")),
                b.Lam("x", b.Arena.NatLit(0), b.Arena.NatLit(0))));

        // CheckTermCore Lam peel (declared type is an alias, not syntactic ForallE) -> ValueChecker.Infer.cs:874, 877-878
        b.Tc.AddDeclaration(ConstantKind.Definition, b.N("NatToNat"), [], b.Type0, b.Arrow(b.C("Nat"), b.C("Nat")));
        Assert.Throws<TypeCheckException>(() =>
            b.Tc.AddDeclaration(ConstantKind.Definition, b.N("badLamAliasDom"), [],
                b.C("NatToNat"),
                b.Lam("x", b.C("Bool"), b.Arena.NatLit(0))));
        Assert.Throws<TypeCheckException>(() =>
            b.Tc.AddDeclaration(ConstantKind.Definition, b.N("badLamAliasNonSort"), [],
                b.C("NatToNat"),
                b.Lam("x", b.Arena.NatLit(0), b.Arena.NatLit(0))));

        // InferLam non-type domain (lambda in argument position) -> ValueChecker.Infer.cs:654
        Assert.Throws<TypeCheckException>(() =>
            b.Tc.AddDeclaration(ConstantKind.Definition, b.N("badInferLamDom"), [], b.C("Nat"),
                b.Ap(b.C("Nat.succ"), b.Ap(b.Lam("x", b.Arena.NatLit(0), b.Arena.NatLit(0)), b.Arena.NatLit(0)))));
    }

    // =====================================================================
    // 6. Systematic DefEq guards (Lam/Forall/Proj/ProofIrr/Eta/EtaStruct/OffsetNat/String)
    // =====================================================================

    [Fact]
    public void DefEq_guards_reject_unequal_closures_projections_eta_and_proofs()
    {
        EnvBuilder b = NewBuilder();
        b.AddCoreBuiltinsAndEq();
        b.AddPairAndUnits();
        NameId u = b.N("u"), v = b.N("v");
        LevelId l0 = LevelArena.Zero, l1 = b.Levels.Literal(1), l2 = b.Levels.Literal(2);
        LevelId lu = b.Levels.Param(u), lv = b.Levels.Param(v);

        // Same lambda syntax under different environments (guards IsDefEqLam line 162 EnvsAgreeOnExprSupport)
        ExprId sharedInnerLam = b.Lam("x", b.C("Nat"), b.Arena.BVar(1));
        ExprId mkConst = b.Lam("y", b.C("Nat"), sharedInnerLam);
        ExprId lam0 = b.Ap(mkConst, b.Arena.NatLit(0));
        ExprId lam1 = b.Ap(mkConst, b.Arena.NatLit(1));
        Assert.Throws<TypeCheckException>(() =>
            b.Tc.AddDeclaration(ConstantKind.Theorem, b.N("badLamEnv"), [],
                b.EqOf(l1, b.Arrow(b.C("Nat"), b.C("Nat")), lam0, lam1),
                b.ReflOf(l1, b.Arrow(b.C("Nat"), b.C("Nat")), lam0)));

        // Same lambda syntax under different universe substitutions (guards IsDefEqLam line 162 tSub == sSub)
        b.Tc.AddDeclaration(ConstantKind.Axiom, b.N("UTag"), [u], b.Type0, null);
        b.Tc.AddDeclaration(ConstantKind.Definition, b.N("mkULam"), [u],
            b.Arrow(b.C("Nat"), b.Type0),
            b.Lam("x", b.C("Nat"), b.C("UTag", lu)));
        Assert.Throws<TypeCheckException>(() =>
            b.Tc.AddDeclaration(ConstantKind.Theorem, b.N("badLamSub"), [],
                b.EqOf(l2, b.Arrow(b.C("Nat"), b.Type0), b.C("mkULam", l0), b.C("mkULam", l1)),
                b.ReflOf(l2, b.Arrow(b.C("Nat"), b.Type0), b.C("mkULam", l0))));

        // First binder domain mismatch in IsDefEqLam (ValueChecker.DefEq.cs:180)
        Assert.False(b.Tc.IsDefEq(
            b.Lam("x", b.C("Nat"), b.Arena.NatLit(0)),
            b.Lam("x", b.C("Bool"), b.Arena.NatLit(0))));

        // Inner binder domain mismatch when outer lambda syntax is shared under different envs (IsDefEqLam line 187)
        ExprId mkTwoLam = b.Lam("T", b.Type0, b.Lam("x", b.C("Nat"), b.Lam("y", b.Arena.BVar(1), b.Arena.BVar(1))));
        Assert.False(b.Tc.IsDefEq(b.Ap(mkTwoLam, b.C("Nat")), b.Ap(mkTwoLam, b.C("Bool"))));

        // Forall domain & codomain mismatch (IsDefEqForall lines 238, 253)
        Assert.Throws<TypeCheckException>(() =>
            b.Tc.AddDeclaration(ConstantKind.Theorem, b.N("badPiDom"), [],
                b.EqOf(l2, b.Type0, b.Arrow(b.C("Nat"), b.C("Nat")), b.Arrow(b.C("Bool"), b.C("Nat"))),
                b.ReflOf(l2, b.Type0, b.Arrow(b.C("Nat"), b.C("Nat")))));
        Assert.Throws<TypeCheckException>(() =>
            b.Tc.AddDeclaration(ConstantKind.Theorem, b.N("badPiCod"), [],
                b.EqOf(l2, b.Type0, b.Arrow(b.C("Nat"), b.C("Nat")), b.Arrow(b.C("Nat"), b.C("Bool"))),
                b.ReflOf(l2, b.Type0, b.Arrow(b.C("Nat"), b.C("Nat")))));

        // Sort level mismatch & distinct Lit rejection (QuickIsDefEq lines 134, 137)
        Assert.Throws<TypeCheckException>(() =>
            b.Tc.AddDeclaration(ConstantKind.Theorem, b.N("badSort"), [],
                b.EqOf(b.Levels.Literal(3), b.Type1, b.Prop, b.Type0),
                b.ReflOf(b.Levels.Literal(3), b.Type1, b.Prop)));
        Assert.Throws<TypeCheckException>(() =>
            b.Tc.AddDeclaration(ConstantKind.Theorem, b.N("badLit"), [],
                b.EqOf(l1, b.C("Nat"), b.Arena.NatLit(1), b.Arena.NatLit(2)),
                b.ReflOf(l1, b.C("Nat"), b.Arena.NatLit(1))));

        // NeuProj guards: field index mismatch (p.0 vs p.1), target mismatch (p.0 vs q.0),
        // applied projection field mismatch (pf.0 0 vs pf.1 0) and target mismatch (pf.0 0 vs qf.0 0),
        // and LazyDeltaProjReduction field mismatch (defPair1.0 vs defPair2.0).
        ExprId pairNN = b.Ap(b.C("Pair", l1, l1), b.C("Nat"), b.C("Nat"));
        b.Tc.AddDeclaration(ConstantKind.Axiom, b.N("p"), [], pairNN, null);
        b.Tc.AddDeclaration(ConstantKind.Axiom, b.N("q"), [], pairNN, null);
        Assert.Throws<TypeCheckException>(() =>
            b.Tc.AddDeclaration(ConstantKind.Theorem, b.N("badProjIdx"), [],
                b.EqOf(l1, b.C("Nat"), b.Arena.Proj(b.N("Pair"), 0, b.C("p")), b.Arena.Proj(b.N("Pair"), 1, b.C("p"))),
                b.ReflOf(l1, b.C("Nat"), b.Arena.Proj(b.N("Pair"), 0, b.C("p")))));
        Assert.Throws<TypeCheckException>(() =>
            b.Tc.AddDeclaration(ConstantKind.Theorem, b.N("badProjTgt"), [],
                b.EqOf(l1, b.C("Nat"), b.Arena.Proj(b.N("Pair"), 0, b.C("p")), b.Arena.Proj(b.N("Pair"), 0, b.C("q"))),
                b.ReflOf(l1, b.C("Nat"), b.Arena.Proj(b.N("Pair"), 0, b.C("p")))));

        ExprId natFn = b.Arrow(b.C("Nat"), b.C("Nat"));
        ExprId pairFF = b.Ap(b.C("Pair", l1, l1), natFn, natFn);
        b.Tc.AddDeclaration(ConstantKind.Axiom, b.N("pf"), [], pairFF, null);
        b.Tc.AddDeclaration(ConstantKind.Axiom, b.N("qf"), [], pairFF, null);
        ExprId z = b.Arena.NatLit(0);
        Assert.Throws<TypeCheckException>(() =>
            b.Tc.AddDeclaration(ConstantKind.Theorem, b.N("badAppProjIdx"), [],
                b.EqOf(l1, b.C("Nat"), b.Ap(b.Arena.Proj(b.N("Pair"), 0, b.C("pf")), z), b.Ap(b.Arena.Proj(b.N("Pair"), 1, b.C("pf")), z)),
                b.ReflOf(l1, b.C("Nat"), b.Ap(b.Arena.Proj(b.N("Pair"), 0, b.C("pf")), z))));
        Assert.Throws<TypeCheckException>(() =>
            b.Tc.AddDeclaration(ConstantKind.Theorem, b.N("badAppProjTgt"), [],
                b.EqOf(l1, b.C("Nat"), b.Ap(b.Arena.Proj(b.N("Pair"), 0, b.C("pf")), z), b.Ap(b.Arena.Proj(b.N("Pair"), 0, b.C("qf")), z)),
                b.ReflOf(l1, b.C("Nat"), b.Ap(b.Arena.Proj(b.N("Pair"), 0, b.C("pf")), z))));

        b.Tc.AddDeclaration(ConstantKind.Definition, b.N("dp1"), [], pairNN,
            b.Ap(b.C("Pair.mk", l1, l1), b.C("Nat"), b.C("Nat"), b.Arena.NatLit(0), b.Arena.NatLit(1)));
        b.Tc.AddDeclaration(ConstantKind.Definition, b.N("dp2"), [], pairNN,
            b.Ap(b.C("Pair.mk", l1, l1), b.C("Nat"), b.C("Nat"), b.Arena.NatLit(2), b.Arena.NatLit(1)));
        Assert.Throws<TypeCheckException>(() =>
            b.Tc.AddDeclaration(ConstantKind.Theorem, b.N("badDeltaProj"), [],
                b.EqOf(l1, b.C("Nat"), b.Arena.Proj(b.N("Pair"), 0, b.C("dp1")), b.Arena.Proj(b.N("Pair"), 0, b.C("dp2"))),
                b.ReflOf(l1, b.C("Nat"), b.Arena.Proj(b.N("Pair"), 0, b.C("dp1")))));

        // IsDefEqProofIrrelevant guards: non-Prop terms rejected (line 412), proofs of different Props rejected (line 418)
        b.Tc.AddDeclaration(ConstantKind.Axiom, b.N("a0"), [], b.C("Nat"), null);
        b.Tc.AddDeclaration(ConstantKind.Axiom, b.N("a1"), [], b.C("Nat"), null);
        Assert.Throws<TypeCheckException>(() =>
            b.Tc.AddDeclaration(ConstantKind.Theorem, b.N("badNonPropEq"), [],
                b.EqOf(l1, b.C("Nat"), b.C("a0"), b.C("a1")),
                b.ReflOf(l1, b.C("Nat"), b.C("a0"))));

        b.Tc.AddDeclaration(ConstantKind.Axiom, b.N("P1"), [], b.Prop, null);
        b.Tc.AddDeclaration(ConstantKind.Axiom, b.N("P2"), [], b.Prop, null);
        b.Tc.AddDeclaration(ConstantKind.Axiom, b.N("h1"), [], b.C("P1"), null);
        b.Tc.AddDeclaration(ConstantKind.Axiom, b.N("h2"), [], b.C("P2"), null);
        Assert.False(b.Tc.IsDefEq(b.C("h1"), b.C("h2")));

        // IsDefEqOffsetNat guards: 0 vs 1 and Nat.succ a0 vs Nat.succ a1 (lines 619, 621)
        Assert.Throws<TypeCheckException>(() =>
            b.Tc.AddDeclaration(ConstantKind.Theorem, b.N("badZeroOne"), [],
                b.EqOf(l1, b.C("Nat"), b.C("Nat.zero"), b.Arena.NatLit(1)),
                b.ReflOf(l1, b.C("Nat"), b.C("Nat.zero"))));
        Assert.Throws<TypeCheckException>(() =>
            b.Tc.AddDeclaration(ConstantKind.Theorem, b.N("badSucc"), [],
                b.EqOf(l1, b.C("Nat"), b.Ap(b.C("Nat.succ"), b.C("a0")), b.Ap(b.C("Nat.succ"), b.C("a1"))),
                b.ReflOf(l1, b.C("Nat"), b.Ap(b.C("Nat.succ"), b.C("a0")))));

        // TryEtaExpansion guards:
        // (a) domain mismatch with unit-returning function k : Nat -> UnitA vs fun (_ : Bool) => UnitA.mk (line 698!)
        b.Tc.AddDeclaration(ConstantKind.Axiom, b.N("kUnit"), [], b.Arrow(b.C("Nat"), b.C("UnitA")), null);
        Assert.False(b.Tc.IsDefEq(b.Lam("_", b.C("Bool"), b.C("UnitA.mk")), b.C("kUnit")));
        Assert.False(b.Tc.IsDefEq(b.C("kUnit"), b.Lam("_", b.C("Bool"), b.C("UnitA.mk"))));
        // (b) non-function vs lambda (line 694)
        Assert.False(b.Tc.IsDefEq(b.Lam("_", b.C("Nat"), b.Arena.NatLit(0)), b.Arena.NatLit(0)));
        // (c) body mismatch (line 703)
        Assert.Throws<TypeCheckException>(() =>
            b.Tc.AddDeclaration(ConstantKind.Theorem, b.N("badEtaBody"), [],
                b.EqOf(l1, natFn, b.Lam("x", b.C("Nat"), b.Arena.NatLit(0)), b.C("Nat.succ")),
                b.ReflOf(l1, natFn, b.C("Nat.succ"))));

        // TryEtaStruct guards: field mismatch (line 747) & recursive single-ctor inductive not eta-expanded (line 734)
        Assert.Throws<TypeCheckException>(() =>
            b.Tc.AddDeclaration(ConstantKind.Theorem, b.N("badEtaStructField"), [],
                b.EqOf(l1, pairNN, b.C("p"), b.Ap(b.C("Pair.mk", l1, l1), b.C("Nat"), b.C("Nat"), z, z)),
                b.ReflOf(l1, pairNN, b.C("p"))));

        b.Tc.AddInductive(
            new InductiveDecl(b.N("RecBox"), [], b.Type0, 0, 0,
                [new ConstructorDecl(b.N("RecBox.mk"), b.Arrow(b.C("RecBox"), b.C("RecBox")))]),
            b.N("RecBox.rec"));
        b.Tc.AddDeclaration(ConstantKind.Axiom, b.N("rb"), [], b.C("RecBox"), null);
        Assert.Throws<TypeCheckException>(() =>
            b.Tc.AddDeclaration(ConstantKind.Theorem, b.N("badRecEta"), [],
                b.EqOf(l1, b.C("RecBox"), b.C("rb"), b.Ap(b.C("RecBox.mk"), b.Arena.Proj(b.N("RecBox"), 0, b.C("rb")))),
                b.ReflOf(l1, b.C("RecBox"), b.C("rb"))));
    }

    [Fact]
    public void Nat_offset_rules_apply_to_every_admitted_left_side()
    {
        EnvBuilder b = NewBuilder();
        b.AddCoreBuiltinsAndEq();
        LevelId l1 = b.Levels.Literal(1);
        ExprId two = b.Arena.NatLit(2);
        ExprId succSuccZero = b.Ap(b.C("Nat.succ"), b.Ap(b.C("Nat.succ"), b.C("Nat.zero")));
        b.Tc.AddDeclaration(ConstantKind.Axiom, b.N("n0"), [], b.C("Nat"), null);
        b.Tc.AddDeclaration(ConstantKind.Axiom, b.N("pairOf"), [], b.Arrow(b.C("Nat"), b.Arrow(b.C("Nat"), b.C("Nat"))), null);

        // A one-argument application, a small literal and Nat.zero each begin a rule.
        b.Tc.AddDeclaration(ConstantKind.Theorem, b.N("succVsLit"), [],
            b.EqOf(l1, b.C("Nat"), succSuccZero, two), b.ReflOf(l1, b.C("Nat"), two));
        b.Tc.AddDeclaration(ConstantKind.Theorem, b.N("litVsSucc"), [],
            b.EqOf(l1, b.C("Nat"), two, succSuccZero), b.ReflOf(l1, b.C("Nat"), succSuccZero));
        b.Tc.AddDeclaration(ConstantKind.Theorem, b.N("zeroVsLit"), [],
            b.EqOf(l1, b.C("Nat"), b.C("Nat.zero"), b.Arena.NatLit(0)), b.ReflOf(l1, b.C("Nat"), b.Arena.NatLit(0)));
        b.Tc.AddDeclaration(ConstantKind.Theorem, b.N("succOpen"), [],
            b.EqOf(l1, b.C("Nat"), b.Ap(b.C("Nat.succ"), b.C("n0")), b.Ap(b.C("Nat.succ"), b.C("n0"))),
            b.ReflOf(l1, b.C("Nat"), b.Ap(b.C("Nat.succ"), b.C("n0"))));

        // Unequal offsets still fail, whichever side starts.
        Assert.Throws<TypeCheckException>(() =>
            b.Tc.AddDeclaration(ConstantKind.Theorem, b.N("badLitVsSucc"), [],
                b.EqOf(l1, b.C("Nat"), b.Arena.NatLit(3), succSuccZero), b.ReflOf(l1, b.C("Nat"), succSuccZero)));
        Assert.Throws<TypeCheckException>(() =>
            b.Tc.AddDeclaration(ConstantKind.Theorem, b.N("badSuccVsLit"), [],
                b.EqOf(l1, b.C("Nat"), succSuccZero, b.Arena.NatLit(1)), b.ReflOf(l1, b.C("Nat"), b.Arena.NatLit(1))));
        // A left side outside the rules, here an opaque two-argument application,
        // is not identified with a numeral.
        Assert.Throws<TypeCheckException>(() =>
            b.Tc.AddDeclaration(ConstantKind.Theorem, b.N("badPairVsLit"), [],
                b.EqOf(l1, b.C("Nat"), b.Ap(b.C("pairOf"), b.C("n0"), b.C("n0")), two), b.ReflOf(l1, b.C("Nat"), two)));
        Assert.False(b.Tc.IsDefEq(b.Ap(b.C("pairOf"), b.C("n0"), b.C("n0")), two));
        Assert.False(b.Tc.IsDefEq(b.C("n0"), b.Arena.NatLit(0)));
    }

    // =====================================================================
    // 7. Systematic Infer / ProjType / Declaration guards
    // =====================================================================

    [Fact]
    public void Declaration_and_projection_guards_reject_malformed_terms()
    {
        EnvBuilder b = NewBuilder();
        b.AddCoreBuiltinsAndEq();
        b.AddPairAndUnits();
        LevelId l1 = b.Levels.Literal(1);

        // Theorem whose type is not a Prop -> ValueChecker.cs:333-334
        Assert.Throws<TypeCheckException>(() =>
            b.Tc.AddDeclaration(ConstantKind.Theorem, b.N("badThmNotProp"), [], b.C("Nat"), b.Arena.NatLit(0)));

        // Duplicate universe parameters -> ValueChecker.cs:319
        NameId u = b.N("u");
        Assert.Throws<TypeCheckException>(() =>
            b.Tc.AddDeclaration(ConstantKind.Axiom, b.N("badDupU"), [u, u], b.Type0, null));

        // Definition/Theorem missing value -> ValueChecker.cs:377-379
        Assert.Throws<TypeCheckException>(() =>
            b.Tc.AddDeclaration(ConstantKind.Definition, b.N("badNoVal"), [], b.C("Nat"), null));

        // Non-type declaration type -> EnsureSort line 931
        Assert.Throws<TypeCheckException>(() =>
            b.Tc.AddDeclaration(ConstantKind.Axiom, b.N("badAxiomTy"), [], b.Arena.NatLit(0), null));

        // Non-type Pi domain & codomain -> InferForall lines 710, 717
        Assert.Throws<TypeCheckException>(() =>
            b.Tc.AddDeclaration(ConstantKind.Axiom, b.N("badPiDomNonSort"), [], b.Arrow(b.Arena.NatLit(0), b.C("Nat")), null));
        Assert.Throws<TypeCheckException>(() =>
            b.Tc.AddDeclaration(ConstantKind.Axiom, b.N("badPiCodNonSort"), [], b.Arrow(b.C("Nat"), b.Arena.NatLit(0)), null));

        // Metavariable & Level MVar & undeclared level param -> InferCore lines 193, 201, 208
        Assert.Throws<TypeCheckException>(() =>
            b.Tc.AddDeclaration(ConstantKind.Definition, b.N("badMVar"), [], b.C("Nat"), b.Arena.MVar(0)));
        Assert.Throws<TypeCheckException>(() =>
            b.Tc.AddDeclaration(ConstantKind.Axiom, b.N("badLevelMVar"), [], b.Arena.Sort(b.Levels.MVar(0)), null));
        Assert.Throws<TypeCheckException>(() =>
            b.Tc.AddDeclaration(ConstantKind.Axiom, b.N("badUndeclSort"), [], b.Arena.Sort(b.Levels.Param(u)), null));
        b.Tc.AddDeclaration(ConstantKind.Axiom, b.N("UTag"), [u], b.Type0, null);
        Assert.Throws<TypeCheckException>(() =>
            b.Tc.AddDeclaration(ConstantKind.Axiom, b.N("badUndeclConst"), [], b.C("UTag", b.Levels.Param(u)), null));
        Assert.Throws<TypeCheckException>(() =>
            b.Tc.AddDeclaration(ConstantKind.Axiom, b.N("badLevelArity"), [], b.C("UTag"), null));

        // CheckTermCore BVar mismatch & general mismatch -> lines 842, 906
        Assert.Throws<TypeCheckException>(() =>
            b.Tc.AddDeclaration(ConstantKind.Definition, b.N("badBVarRet"), [],
                b.Arrow(b.C("Bool"), b.C("Nat")),
                b.Lam("x", b.C("Bool"), b.Arena.BVar(0))));
        Assert.Throws<TypeCheckException>(() =>
            b.Tc.AddDeclaration(ConstantKind.Definition, b.N("badGenRet"), [], b.C("Nat"), b.C("Bool.true")));

        // ProjType guards: wrong head, non-single-ctor, out-of-range field on Type & Prop structs,
        // and Prop-structure projecting non-Prop field or field depending on non-Prop field!
        ExprId pairNN = b.Ap(b.C("Pair", l1, l1), b.C("Nat"), b.C("Nat"));
        b.Tc.AddDeclaration(ConstantKind.Axiom, b.N("p"), [], pairNN, null);
        Assert.Throws<TypeCheckException>(() =>
            b.Tc.AddDeclaration(ConstantKind.Definition, b.N("badProjNotStruct"), [], b.C("Nat"),
                b.Arena.Proj(b.N("Pair"), 0, b.Arena.NatLit(0))));
        Assert.Throws<TypeCheckException>(() =>
            b.Tc.AddDeclaration(ConstantKind.Definition, b.N("badProjMultiCtor"), [], b.C("Nat"),
                b.Arena.Proj(b.N("Bool"), 0, b.C("Bool.true"))));
        Assert.Throws<TypeCheckException>(() =>
            b.Tc.AddDeclaration(ConstantKind.Definition, b.N("badProjOobType"), [], b.C("Nat"),
                b.Arena.Proj(b.N("Pair"), 2, b.C("p"))));

        // Prop structure with a non-Prop field and a dependent Prop field: Ex (P : Nat -> Prop) : Prop
        ExprId pTy = b.Arrow(b.C("Nat"), b.Prop);
        b.Tc.AddInductive(
            new InductiveDecl(b.N("Ex"), [], b.Arrow(pTy, b.Prop), 1, 0,
                [new ConstructorDecl(b.N("Ex.intro"),
                    b.Pi("P", pTy, b.Pi("n", b.C("Nat"), b.Arrow(b.Ap(b.Arena.BVar(1), b.Arena.BVar(0)),
                        b.Ap(b.C("Ex"), b.Arena.BVar(2))))))]),
            b.N("Ex.rec"));
        b.Tc.AddDeclaration(ConstantKind.Axiom, b.N("Q"), [], pTy, null);
        b.Tc.AddDeclaration(ConstantKind.Axiom, b.N("ex"), [], b.Ap(b.C("Ex"), b.C("Q")), null);

        // Projecting field 0 (Nat : Type) out of Prop structure Ex -> ProjType line 1228
        Assert.Throws<TypeCheckException>(() =>
            b.Tc.AddDeclaration(ConstantKind.Definition, b.N("badPropProjData"), [], b.C("Nat"),
                b.Arena.Proj(b.N("Ex"), 0, b.C("ex"))));

        // Projecting field 1 (PConst exConst.0 : Prop) which depends on non-proof field 0 -> ProjType line 1212.
        // Because PConst unfolds to BaseP, the theorem's expected type BaseP matches if line 1211 is dropped!
        b.Tc.AddDeclaration(ConstantKind.Axiom, b.N("BaseP"), [], b.Prop, null);
        b.Tc.AddDeclaration(ConstantKind.Definition, b.N("PConst"), [], pTy, b.Lam("_", b.C("Nat"), b.C("BaseP")));
        b.Tc.AddDeclaration(ConstantKind.Axiom, b.N("exConst"), [], b.Ap(b.C("Ex"), b.C("PConst")), null);
        Assert.Throws<TypeCheckException>(() =>
            b.Tc.AddDeclaration(ConstantKind.Theorem, b.N("badPropProjDep"), [], b.C("BaseP"),
                b.Arena.Proj(b.N("Ex"), 1, b.C("exConst"))));

        // Out-of-range field on Prop structure -> ProjType line 1207 / 1224
        b.Tc.AddInductive(
            new InductiveDecl(b.N("PAnd"), [], b.Arrow(b.Prop, b.Arrow(b.Prop, b.Prop)), 2, 0,
                [new ConstructorDecl(b.N("PAnd.intro"),
                    b.Pi("a", b.Prop, b.Pi("b", b.Prop,
                        b.Arrow(b.Arena.BVar(1), b.Arrow(b.Arena.BVar(1),
                            b.Ap(b.C("PAnd"), b.Arena.BVar(3), b.Arena.BVar(2)))))))]),
            b.N("PAnd.rec"));
        b.Tc.AddDeclaration(ConstantKind.Axiom, b.N("PA"), [], b.Prop, null);
        b.Tc.AddDeclaration(ConstantKind.Axiom, b.N("pand"), [], b.Ap(b.C("PAnd"), b.C("PA"), b.C("PA")), null);
        Assert.Throws<TypeCheckException>(() =>
            b.Tc.AddDeclaration(ConstantKind.Theorem, b.N("badPropProjOob"), [], b.C("PA"),
                b.Arena.Proj(b.N("PAnd"), 2, b.C("pand"))));

        // Nat / String literals before builtin admission -> InferCore lines 226, 231
        EnvBuilder fresh = NewBuilder();
        Assert.Throws<TypeCheckException>(() =>
            fresh.Tc.AddDeclaration(ConstantKind.Definition, fresh.N("badLitNoNat"), [], fresh.Type0, fresh.Arena.NatLit(0)));
        Assert.Throws<TypeCheckException>(() =>
            fresh.Tc.AddDeclaration(ConstantKind.Definition, fresh.N("badLitNoStr"), [], fresh.Type0, fresh.Arena.StrLit("x")));
    }

    // =====================================================================
    // 8. Whnf, Opaque/Theorem non-unfolding, K-rule, Quot, NatOp overflow,
    //    cheapProj cache safety, closed scratch compaction (6688366), Direct (d34c814)
    // =====================================================================

    [Fact]
    public void Whnf_guards_respect_opacity_K_rule_quot_nat_overflow_and_cheap_proj()
    {
        EnvBuilder b = NewBuilder();
        b.AddCoreBuiltinsAndEq();
        b.AddPairAndUnits();
        LevelId l1 = b.Levels.Literal(1);

        // TryUnfoldHead must NOT unfold Opaque or Theorem (tested via both IsDefEq and direct Whnf)
        b.Tc.AddDeclaration(ConstantKind.Opaque, b.N("opZero"), [], b.C("Nat"), b.Arena.NatLit(0), ReducibilityKind.Opaque);
        Assert.Equal(b.C("opZero"), b.Tc.Whnf(b.C("opZero")));
        Assert.Throws<TypeCheckException>(() =>
            b.Tc.AddDeclaration(ConstantKind.Theorem, b.N("badOpaqueUnfold"), [],
                b.EqOf(l1, b.C("Nat"), b.C("opZero"), b.Arena.NatLit(0)),
                b.ReflOf(l1, b.C("Nat"), b.C("opZero"))));

        // K-rule (TryCanonicalConstructor line 949) must NOT reduce Eq.rec on a proof of 0 = 1!
        b.Tc.AddDeclaration(ConstantKind.Axiom, b.N("badEqProof"), [],
            b.EqOf(l1, b.C("Nat"), b.Arena.NatLit(0), b.Arena.NatLit(1)), null);
        ExprId kMotive = b.Lam("n", b.C("Nat"),
            b.Lam("h", b.EqOf(l1, b.C("Nat"), b.Arena.NatLit(0), b.Arena.BVar(0)), b.C("Nat")));
        ExprId kStuck = b.Ap(b.C("Eq.rec", l1, l1), b.C("Nat"), b.Arena.NatLit(0), kMotive,
            b.Arena.NatLit(42), b.Arena.NatLit(1), b.C("badEqProof"));
        Assert.Throws<TypeCheckException>(() =>
            b.Tc.AddDeclaration(ConstantKind.Theorem, b.N("badKRule"), [],
                b.EqOf(l1, b.C("Nat"), kStuck, b.Arena.NatLit(42)),
                b.ReflOf(l1, b.C("Nat"), b.Arena.NatLit(42))));

        // TryReduceNatOp: ulong overflow & underflow
        ExprId umax = b.Arena.NatLit(ulong.MaxValue);
        ExprId umaxPlus1 = b.Arena.NatLit(new BigInteger(ulong.MaxValue) + 1);
        b.Tc.AddDeclaration(ConstantKind.Theorem, b.N("okAddOverflow"), [],
            b.EqOf(l1, b.C("Nat"), b.Ap(b.C("Nat.add"), umax, b.Arena.NatLit(1)), umaxPlus1),
            b.ReflOf(l1, b.C("Nat"), umaxPlus1));
        Assert.Throws<TypeCheckException>(() =>
            b.Tc.AddDeclaration(ConstantKind.Theorem, b.N("badAddWrap"), [],
                b.EqOf(l1, b.C("Nat"), b.Ap(b.C("Nat.add"), umax, b.Arena.NatLit(1)), b.Arena.NatLit(0)),
                b.ReflOf(l1, b.C("Nat"), b.Arena.NatLit(0))));

        ExprId half64 = b.Arena.NatLit(1UL << 63);
        ExprId mulExpected = b.Arena.NatLit(BigInteger.One << 65);
        b.Tc.AddDeclaration(ConstantKind.Theorem, b.N("okMulOverflow"), [],
            b.EqOf(l1, b.C("Nat"), b.Ap(b.C("Nat.mul"), half64, b.Arena.NatLit(4)), mulExpected),
            b.ReflOf(l1, b.C("Nat"), mulExpected));
        Assert.Throws<TypeCheckException>(() =>
            b.Tc.AddDeclaration(ConstantKind.Theorem, b.N("badMulWrap"), [],
                b.EqOf(l1, b.C("Nat"), b.Ap(b.C("Nat.mul"), half64, b.Arena.NatLit(4)), b.Arena.NatLit(0)),
                b.ReflOf(l1, b.C("Nat"), b.Arena.NatLit(0))));

        b.Tc.AddDeclaration(ConstantKind.Theorem, b.N("okSubClamp"), [],
            b.EqOf(l1, b.C("Nat"), b.Ap(b.C("Nat.sub"), b.Arena.NatLit(3), b.Arena.NatLit(5)), b.Arena.NatLit(0)),
            b.ReflOf(l1, b.C("Nat"), b.Arena.NatLit(0)));

        // TryConstructorField struct-name check: projecting UnitA from a Pair.mk value must not extract Pair's field.
        ExprId wrongStructProj = b.Arena.Proj(b.N("UnitA"), 0,
            b.Ap(b.C("Pair.mk", l1, l1), b.C("Nat"), b.C("Nat"), b.Arena.NatLit(7), b.Arena.NatLit(9)));
        Assert.Equal(wrongStructProj, b.Tc.Whnf(wrongStructProj));

        // cheapProj safety: comparing proj on delta-def against stuck proj must not poison WhnfCore cache.
        ExprId pairNN = b.Ap(b.C("Pair", l1, l1), b.C("Nat"), b.C("Nat"));
        b.Tc.AddDeclaration(ConstantKind.Definition, b.N("mkP"), [], pairNN,
            b.Ap(b.C("Pair.mk", l1, l1), b.C("Nat"), b.C("Nat"), b.Arena.NatLit(7), b.Arena.NatLit(9)));
        b.Tc.AddDeclaration(ConstantKind.Axiom, b.N("stuckP"), [], pairNN, null);
        ExprId projDef = b.Arena.Proj(b.N("Pair"), 0, b.C("mkP"));
        ExprId projStuck = b.Arena.Proj(b.N("Pair"), 0, b.C("stuckP"));
        Assert.False(b.Tc.IsDefEq(projDef, projStuck));
        Assert.True(b.Tc.IsDefEq(projDef, b.Arena.NatLit(7)));
    }

    [Fact]
    public void Closed_scratch_compaction_preserves_exact_reduction_and_universe_closures()
    {
        EnvBuilder b = NewBuilder();
        b.AddCoreBuiltinsAndEq();
        LevelId l0 = LevelArena.Zero, l1 = b.Levels.Literal(1), l2 = b.Levels.Literal(2);
        NameId u = b.N("u");
        LevelId lu = b.Levels.Param(u);

        // Define a recursive Nat loop via Nat.rec that builds closures and allocates > 150,000
        // ValueStore nodes across > 1,024 steps, exercising BOTH entry into ReduceClosedInScratch
        // AND at least one 2-space scratch compaction cycle (CopyClosedValCore + CopyClosedEnvCore + CopyLevelListBetween).
        b.Tc.AddDeclaration(ConstantKind.Axiom, b.N("UTag"), [u], b.Type0, null);
        // step.{u} : (Nat -> Type 0) -> Nat -> (Nat -> Type 0)
        //   builds a nested closure capturing UTag.{u} and a Nat counter
        ExprId natToType = b.Arrow(b.C("Nat"), b.Type0);
        // countAcc (n : Nat) : Nat := Nat.rec (fun _ => Nat) 0 (fun k ih => Nat.add ih (Nat.add k 1)) n
        ExprId motiveNat = b.Lam("_", b.C("Nat"), b.C("Nat"));
        ExprId stepAdd = b.Lam("k", b.C("Nat"), b.Lam("ih", b.C("Nat"),
            b.Ap(b.C("Nat.add"), b.Arena.BVar(0), b.Ap(b.C("Nat.add"), b.Arena.BVar(1), b.Arena.NatLit(1)))));
        b.Tc.AddDeclaration(ConstantKind.Definition, b.N("triSum"), [],
            b.Arrow(b.C("Nat"), b.C("Nat")),
            b.Lam("n", b.C("Nat"), b.Ap(b.C("Nat.rec", l1), motiveNat, b.Arena.NatLit(0), stepAdd, b.Arena.BVar(0))));

        // triSum 600 = 600 * 601 / 2 = 180300 (takes > 3,000 steps -> enters ReduceClosedInScratch)
        ExprId call600 = b.Ap(b.C("triSum"), b.Arena.NatLit(600));
        b.Tc.AddDeclaration(ConstantKind.Theorem, b.N("okTri600"), [],
            b.EqOf(l1, b.C("Nat"), call600, b.Arena.NatLit(180300)),
            b.ReflOf(l1, b.C("Nat"), b.Arena.NatLit(180300)));
        Assert.Throws<TypeCheckException>(() =>
            b.Tc.AddDeclaration(ConstantKind.Theorem, b.N("badTri600"), [],
                b.EqOf(l1, b.C("Nat"), call600, b.Arena.NatLit(180301)),
                b.ReflOf(l1, b.C("Nat"), b.Arena.NatLit(180301))));

        // Closure-building loop over universe-polymorphic UTag.{u} that forces 2-space compaction
        // (> 131,072 scratch nodes when n = 4000 with closure chain) and preserves universe args:
        //   polyLoop.{u} (n : Nat) : Type 0 :=
        //     (Nat.rec (fun _ => Nat -> Type 0) (fun _ => UTag.{u}) (fun _ ih k => ih (Nat.add k 1)) n) 0
        ExprId motiveFn = b.Lam("_", b.C("Nat"), natToType);
        ExprId baseFn = b.Lam("_", b.C("Nat"), b.C("UTag", lu));
        ExprId stepFn = b.Lam("_", b.C("Nat"), b.Lam("ih", natToType,
            b.Lam("k", b.C("Nat"), b.Ap(b.Arena.BVar(1), b.Ap(b.C("Nat.add"), b.Arena.BVar(0), b.Arena.NatLit(1))))));
        b.Tc.AddDeclaration(ConstantKind.Definition, b.N("polyLoop"), [u],
            b.Arrow(b.C("Nat"), b.Type0),
            b.Lam("n", b.C("Nat"),
                b.Ap(b.Ap(b.C("Nat.rec", l2), motiveFn, baseFn, stepFn, b.Arena.BVar(0)), b.Arena.NatLit(0))));

        ExprId polyCall0 = b.Ap(b.C("polyLoop", l0), b.Arena.NatLit(400));
        ExprId polyCall1 = b.Ap(b.C("polyLoop", l1), b.Arena.NatLit(400));
        b.Tc.AddDeclaration(ConstantKind.Theorem, b.N("okPolyLoop0"), [],
            b.EqOf(l2, b.Type0, polyCall0, b.C("UTag", l0)),
            b.ReflOf(l2, b.Type0, b.C("UTag", l0)));
        Assert.Throws<TypeCheckException>(() =>
            b.Tc.AddDeclaration(ConstantKind.Theorem, b.N("badPolyLoop01"), [],
                b.EqOf(l2, b.Type0, polyCall0, b.C("UTag", l1)),
                b.ReflOf(l2, b.Type0, b.C("UTag", l1))));
        Assert.Throws<TypeCheckException>(() =>
            b.Tc.AddDeclaration(ConstantKind.Theorem, b.N("badPolyLoopCalls"), [],
                b.EqOf(l2, b.Type0, polyCall0, polyCall1),
                b.ReflOf(l2, b.Type0, polyCall0)));
    }

    [Fact]
    public void Direct_term_entry_points_reject_unbound_vars_and_invalidate_on_env_change()
    {
        EnvBuilder b = NewBuilder();
        b.AddCoreBuiltinsAndEq();

        // DirectInfer rejects unbound FVar and loose BVar
        Assert.Throws<TypeCheckException>(() => b.Tc.Infer(b.Arena.FVar(99)));
        Assert.Throws<TypeCheckException>(() => b.Tc.Infer(b.Arena.BVar(0)));

        // DirectIsDefEq invalidates cached session when Env gains a new declaration
        Assert.False(b.Tc.IsDefEq(b.C("laterDef"), b.Arena.NatLit(5)));
        b.Tc.AddDeclaration(ConstantKind.Definition, b.N("laterDef"), [], b.C("Nat"), b.Arena.NatLit(5));
        Assert.True(b.Tc.IsDefEq(b.C("laterDef"), b.Arena.NatLit(5)));
    }

    [Fact]
    public void Prelude_div_mod_shift_string_lit_and_quot_guards()
    {
        LeanCorePrelude p = LeanCorePrelude.Load(UseValueChecker);
        ExprArena a = p.Arena;
        LevelArena lv = p.Levels;
        NameTable nt = p.Names;
        LevelId l0 = LevelArena.Zero, l1 = lv.Literal(1);

        ExprId C(params string[] parts) => a.Const(nt.FromParts(parts), ReadOnlySpan<LevelId>.Empty);
        ExprId CL(LevelId[] ls, params string[] parts) => a.Const(nt.FromParts(parts), ls);
        ExprId Ap(ExprId f, params ExprId[] args)
        {
            ExprId acc = f;
            for (int i = 0; i < args.Length; i++) acc = a.App(acc, args[i]);
            return acc;
        }
        ExprId EqNat(ExprId x, ExprId y) => Ap(CL([l1], "Eq"), C("Nat"), x, y);
        ExprId ReflNat(ExprId x) => Ap(CL([l1], "Eq", "refl"), C("Nat"), x);

        // Div/Mod by 0 and ShiftRight/ShiftLeft by 64 (guards TryComputeNatOpSmall edge cases)
        p.Tc.AddDeclaration(ConstantKind.Theorem, nt.FromParts("okDiv0"), [],
            EqNat(Ap(C("Nat", "div"), a.NatLit(7), a.NatLit(0)), a.NatLit(0)), ReflNat(a.NatLit(0)));
        p.Tc.AddDeclaration(ConstantKind.Theorem, nt.FromParts("okMod0"), [],
            EqNat(Ap(C("Nat", "mod"), a.NatLit(7), a.NatLit(0)), a.NatLit(7)), ReflNat(a.NatLit(7)));
        p.Tc.AddDeclaration(ConstantKind.Theorem, nt.FromParts("okShr64"), [],
            EqNat(Ap(C("Nat", "shiftRight"), a.NatLit(1), a.NatLit(64)), a.NatLit(0)), ReflNat(a.NatLit(0)));
        Assert.Throws<TypeCheckException>(() =>
            p.Tc.AddDeclaration(ConstantKind.Theorem, nt.FromParts("badShr64"), [],
                EqNat(Ap(C("Nat", "shiftRight"), a.NatLit(1), a.NatLit(64)), a.NatLit(1)), ReflNat(a.NatLit(1))));
        ExprId two64 = a.NatLit(BigInteger.One << 64);
        p.Tc.AddDeclaration(ConstantKind.Theorem, nt.FromParts("okShl64"), [],
            EqNat(Ap(C("Nat", "shiftLeft"), a.NatLit(1), a.NatLit(64)), two64), ReflNat(two64));
        Assert.Throws<TypeCheckException>(() =>
            p.Tc.AddDeclaration(ConstantKind.Theorem, nt.FromParts("badShl64"), [],
                EqNat(Ap(C("Nat", "shiftLeft"), a.NatLit(1), a.NatLit(64)), a.NatLit(1)), ReflNat(a.NatLit(1))));

        // TryStringLitExpansion: "a" == String.ofList [Char.ofNat 97] accepted; "a" == String.ofList [Char.ofNat 98] rejected
        ExprId nilChar = Ap(CL([l0], "List", "nil"), C("Char"));
        ExprId list97 = Ap(CL([l0], "List", "cons"), C("Char"), Ap(C("Char", "ofNat"), a.NatLit(97)), nilChar);
        ExprId list98 = Ap(CL([l0], "List", "cons"), C("Char"), Ap(C("Char", "ofNat"), a.NatLit(98)), nilChar);
        ExprId str97 = Ap(C("String", "ofList"), list97);
        ExprId str98 = Ap(C("String", "ofList"), list98);
        p.Tc.AddDeclaration(ConstantKind.Theorem, nt.FromParts("okStrExp"), [],
            Ap(CL([l1], "Eq"), C("String"), a.StrLit("a"), str97),
            Ap(CL([l1], "Eq", "refl"), C("String"), a.StrLit("a")));
        Assert.Throws<TypeCheckException>(() =>
            p.Tc.AddDeclaration(ConstantKind.Theorem, nt.FromParts("badStrExp"), [],
                Ap(CL([l1], "Eq"), C("String"), a.StrLit("a"), str98),
                Ap(CL([l1], "Eq", "refl"), C("String"), a.StrLit("a"))));

        // TryReduceQuot: Quot.lift applied to a non-Quot.mk 3-arg app MUST NOT reduce!
        NameId u = nt.FromParts("_");
        ExprId rel = a.Lam(u, C("Nat"), a.Lam(u, C("Nat"), C("True")));
        ExprId quotTy = Ap(CL([l1], "Quot"), C("Nat"), rel);
        ExprId fakeMkTy = a.Forall(u, a.Sort(l1), a.Forall(u, a.Forall(u, a.BVar(0), a.Forall(u, a.BVar(1), a.Sort(l0))),
            a.Forall(u, a.BVar(1), Ap(CL([l1], "Quot"), a.BVar(2), a.BVar(1)))));
        p.Tc.AddDeclaration(ConstantKind.Axiom, nt.FromParts("fakeQuotMk"), [], fakeMkTy, null);
        ExprId constSeven = a.Lam(u, C("Nat"), a.NatLit(7));
        ExprId respects = a.Lam(u, C("Nat"), a.Lam(u, C("Nat"), a.Lam(u, C("True"), ReflNat(a.NatLit(7)))));
        ExprId fakeMajor = Ap(C("fakeQuotMk"), C("Nat"), rel, a.NatLit(0));
        ExprId liftStuck = Ap(CL([l1, l1], "Quot", "lift"), C("Nat"), rel, C("Nat"), constSeven, respects, fakeMajor);
        Assert.Throws<TypeCheckException>(() =>
            p.Tc.AddDeclaration(ConstantKind.Theorem, nt.FromParts("badQuotNonMk"), [],
                EqNat(liftStuck, a.NatLit(7)), ReflNat(a.NatLit(7))));
    }

    [Fact]
    public void Type_in_type_matches_val_rev_cached_lam_and_statically_not_proof_guards()
    {
        EnvBuilder b = NewBuilder();
        b.AddCoreBuiltinsAndEq();
        b.AddPairAndUnits();
        LevelId l0 = LevelArena.Zero, l1 = b.Levels.Literal(1), l2 = b.Levels.Literal(2);
        NameId u = b.N("u");
        LevelId lu = b.Levels.Param(u);

        // Type-in-Type guard (InferCore Sort Succ)
        Assert.Throws<TypeCheckException>(() =>
            b.Tc.AddDeclaration(ConstantKind.Definition, b.N("badPropInProp"), [], b.Prop, b.Prop));
        Assert.Throws<TypeCheckException>(() =>
            b.Tc.AddDeclaration(ConstantKind.Definition, b.N("badTypeInType"), [], b.Type0, b.Type0));

        // MatchesValRev near-miss guards:
        // (a) Const head with polymorphic dependent domain UTag.{u} given value of UTag.{v}
        b.Tc.AddDeclaration(ConstantKind.Axiom, b.N("UTag"), [u], b.Type0, null);
        b.Tc.AddDeclaration(ConstantKind.Axiom, b.N("takeUTag"), [u], b.Arrow(b.C("UTag", lu), b.C("Nat")), null);
        b.Tc.AddDeclaration(ConstantKind.Axiom, b.N("ut0"), [], b.C("UTag", l0), null);
        Assert.Throws<TypeCheckException>(() =>
            b.Tc.AddDeclaration(ConstantKind.Definition, b.N("badMatchConstLevel"), [], b.C("Nat"),
                b.Ap(b.C("takeUTag", l1), b.C("ut0"))));
        // (b) Dependent App domain: Pair Nat Nat expected, given Pair Nat Bool
        ExprId pairNN = b.Ap(b.C("Pair", l1, l1), b.C("Nat"), b.C("Nat"));
        ExprId pairNB = b.Ap(b.C("Pair", l1, l1), b.C("Nat"), b.C("Bool"));
        b.Tc.AddDeclaration(ConstantKind.Axiom, b.N("takePairNN"), [], b.Arrow(pairNN, b.C("Nat")), null);
        b.Tc.AddDeclaration(ConstantKind.Axiom, b.N("pnb"), [], pairNB, null);
        Assert.Throws<TypeCheckException>(() =>
            b.Tc.AddDeclaration(ConstantKind.Definition, b.N("badMatchAppArg"), [], b.C("Nat"),
                b.Ap(b.C("takePairNN"), b.C("pnb"))));
        // (c) ForallConst domain: (Nat -> Nat) expected, given (Nat -> Bool)
        b.Tc.AddDeclaration(ConstantKind.Axiom, b.N("takeFn"), [], b.Arrow(b.Arrow(b.C("Nat"), b.C("Nat")), b.C("Nat")), null);
        b.Tc.AddDeclaration(ConstantKind.Axiom, b.N("fnNB"), [], b.Arrow(b.C("Nat"), b.C("Bool")), null);
        Assert.Throws<TypeCheckException>(() =>
            b.Tc.AddDeclaration(ConstantKind.Definition, b.N("badMatchForall"), [], b.C("Nat"),
                b.Ap(b.C("takeFn"), b.C("fnNB"))));

        // CheckTermCore cached-Lam wrong expected type (line 865-866):
        // Infer same closed Lam once inside an app, then check it against wrong expected type in same declaration.
        ExprId idLam = b.Lam("x", b.C("Nat"), b.Arena.BVar(0));
        b.Tc.AddDeclaration(ConstantKind.Axiom, b.N("useId"), [], b.Arrow(b.Arrow(b.C("Nat"), b.C("Nat")), b.C("Nat")), null);
        Assert.Throws<TypeCheckException>(() =>
            b.Tc.AddDeclaration(ConstantKind.Definition, b.N("badCachedLam"), [],
                b.Arrow(b.C("Nat"), b.C("Bool")),
                b.Let("k", b.C("Nat"), b.Ap(b.C("useId"), idLam), idLam)));

        // StaticallyNotProof must NOT misclassify a definition returning a Prop as non-proof:
        b.Tc.AddDeclaration(ConstantKind.Axiom, b.N("BaseP"), [], b.Prop, null);
        b.Tc.AddDeclaration(ConstantKind.Definition, b.N("AliasP"), [], b.Prop, b.C("BaseP"));
        b.Tc.AddDeclaration(ConstantKind.Axiom, b.N("hp1"), [], b.C("AliasP"), null);
        b.Tc.AddDeclaration(ConstantKind.Axiom, b.N("hp2"), [], b.C("AliasP"), null);
        b.Tc.AddDeclaration(ConstantKind.Theorem, b.N("okAliasProofIrr"), [],
            b.EqOf(l0, b.C("AliasP"), b.C("hp1"), b.C("hp2")),
            b.ReflOf(l0, b.C("AliasP"), b.C("hp1")));
    }
}

public sealed class ValueCheckerSoundnessGuardTests(ValueKernelClassGuard guard) : ValueCheckerSoundnessGuardTestsBase(guard)
{
    protected override bool UseValueChecker => true;
}

public sealed class ValueCheckerSoundnessGuardTests_TermKernel(ValueKernelClassGuard guard) : ValueCheckerSoundnessGuardTestsBase(guard)
{
    protected override bool UseValueChecker => false;
}
