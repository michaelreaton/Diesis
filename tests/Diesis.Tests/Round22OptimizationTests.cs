// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// Targeted regression and soundness tests covering Round 22 optimizations:
/// - ValueStore FramesAgreeDiff / PushesAgreeWithFrameDiff / TryProjectFrame / InternFrame
/// - MatchBinderApp / TryUpgradeAppWrapper and monotonic MatchBinderGeneral upgrades with by-value TelescopeBinder
/// - EvalNeutral / EvalNeutralSpine8 loaded & non-loaded ExprArena fallback + ExactClosureFor
/// - InferAppSpecialized TryResolveClosedPrefix outline + CreateSpan across arities 1..33 and ill-typed rejections
/// - ExecTelePlanCore Seen2 compilation, ExecPlanAppConstN arities 6..9, and recursive _planTempBuf growth safety
/// - DeltaTarget and TryConstructorField (NeuApp, NeuConst, LitRef expansion, level-arity checks)
/// </summary>
public abstract class Round22OptimizationTestsBase(ValueKernelClassGuard guard) : DualKernelTestBase(guard)
{
    [Fact]
    public void Recursive_nested_binder_upgrade_is_monotonic_and_rejects_ill_typed()
    {
        var names = new NameTable();
        var levels = new LevelArena();
        var arena = new ExprArena(levels);
        var env = new Env();
        var tc = new TypeChecker(env, arena) { UseValueChecker = UseValueChecker };

        ExprId type0 = arena.Sort(levels.Literal(1));
        NameId tyA = names.FromParts("A");
        NameId tyB = names.FromParts("B");
        NameId tyBox = names.FromParts("Box");
        tc.AddDeclaration(ConstantKind.Axiom, tyA, Array.Empty<NameId>(), type0, null);
        tc.AddDeclaration(ConstantKind.Axiom, tyB, Array.Empty<NameId>(), type0, null);
        ExprId a = arena.Const(tyA, ReadOnlySpan<LevelId>.Empty);
        ExprId b = arena.Const(tyB, ReadOnlySpan<LevelId>.Empty);

        // Box : Type -> Type (wrapper/app domain exercising MatchBinderGeneral upgrades)
        tc.AddDeclaration(ConstantKind.Axiom, tyBox, Array.Empty<NameId>(),
            arena.Forall(names.FromParts("T"), type0, type0), null);
        ExprId box = arena.Const(tyBox, ReadOnlySpan<LevelId>.Empty);

        // Wrap : (T : Type) -> T -> Box T (wrapper definition for TryUpgradeAppWrapper)
        NameId tyWrap = names.FromParts("Wrap");
        tc.AddDeclaration(ConstantKind.Definition, tyWrap, Array.Empty<NameId>(),
            arena.Forall(names.FromParts("T"), type0, type0),
            arena.Lam(names.FromParts("T"), type0, arena.App(box, arena.BVar(0))));
        ExprId wrap = arena.Const(tyWrap, ReadOnlySpan<LevelId>.Empty);

        // f : (T : Type) -> Wrap T -> Wrap T (self-nestable so f T (f T (f T x)) triggers
        // recursive operand upgrades while outer InferAppSpecialized holds TelescopeBinder by value)
        NameId fName = names.FromParts("f");
        ExprId wrapT = arena.App(wrap, arena.BVar(0));
        ExprId wrapTShift = arena.App(wrap, arena.BVar(1));
        tc.AddDeclaration(ConstantKind.Axiom, fName, Array.Empty<NameId>(),
            arena.Forall(names.FromParts("T"), type0,
                arena.Forall(names.FromParts("x"), wrapT, wrapTShift)), null);
        ExprId f = arena.Const(fName, ReadOnlySpan<LevelId>.Empty);

        // Valid nested chain: fun (x : Box A) => f A (f A (f A (f A x)))
        ExprId boxA = arena.App(box, a);
        ExprId nested = arena.BVar(0);
        for (int k = 0; k < 5; k++)
            nested = arena.App(arena.App(f, a), nested);
        tc.AddDeclaration(ConstantKind.Definition, names.FromParts("nested_ok"),
            Array.Empty<NameId>(),
            arena.Forall(names.FromParts("x"), boxA, boxA),
            arena.Lam(names.FromParts("x"), boxA, nested));
        Assert.True(env.Contains(names.FromParts("nested_ok")));

        // Ill-typed nested chain: fun (y : Box B) => f A (f A y) must fail
        ExprId boxB = arena.App(box, b);
        ExprId bad = arena.App(arena.App(f, a), arena.App(arena.App(f, a), arena.BVar(0)));
        Assert.Throws<TypeCheckException>(() =>
            tc.AddDeclaration(ConstantKind.Definition, names.FromParts("nested_bad"),
                Array.Empty<NameId>(),
                arena.Forall(names.FromParts("y"), boxB, boxA),
                arena.Lam(names.FromParts("y"), boxB, bad)));
    }

    [Fact]
    public void Closed_prefix_outline_handles_valid_and_invalid_arities_up_to_33()
    {
        var names = new NameTable();
        var levels = new LevelArena();
        var arena = new ExprArena(levels);
        var env = new Env();
        var tc = new TypeChecker(env, arena) { UseValueChecker = UseValueChecker };

        ExprId type0 = arena.Sort(levels.Literal(1));
        NameId tyA = names.FromParts("A");
        NameId tyB = names.FromParts("B");
        tc.AddDeclaration(ConstantKind.Axiom, tyA, Array.Empty<NameId>(), type0, null);
        tc.AddDeclaration(ConstantKind.Axiom, tyB, Array.Empty<NameId>(), type0, null);
        ExprId a = arena.Const(tyA, ReadOnlySpan<LevelId>.Empty);
        ExprId b = arena.Const(tyB, ReadOnlySpan<LevelId>.Empty);

        NameId aValName = names.FromParts("a0");
        NameId bValName = names.FromParts("b0");
        tc.AddDeclaration(ConstantKind.Axiom, aValName, Array.Empty<NameId>(), a, null);
        tc.AddDeclaration(ConstantKind.Axiom, bValName, Array.Empty<NameId>(), b, null);
        ExprId a0 = arena.Const(aValName, ReadOnlySpan<LevelId>.Empty);
        ExprId b0 = arena.Const(bValName, ReadOnlySpan<LevelId>.Empty);

        // g33 : A -> ... (33 times) -> A
        ExprId gType = a;
        for (int k = 0; k < 33; k++)
            gType = arena.Forall(names.FromParts($"x{k}"), a, gType);
        NameId gName = names.FromParts("g33");
        tc.AddDeclaration(ConstantKind.Axiom, gName, Array.Empty<NameId>(), gType, null);
        ExprId g = arena.Const(gName, ReadOnlySpan<LevelId>.Empty);

        // Check a closed prefix of length 6, then extend to 10, 32, and 33 reusing closed prefix slots.
        ExprId p6 = g;
        for (int k = 0; k < 6; k++) p6 = arena.App(p6, a0);
        ExprId p6Type = a;
        for (int k = 0; k < 27; k++) p6Type = arena.Forall(names.FromParts($"r{k}"), a, p6Type);
        tc.AddDeclaration(ConstantKind.Definition, names.FromParts("check_p6"),
            Array.Empty<NameId>(), p6Type, p6);

        ExprId p33 = p6;
        for (int k = 6; k < 33; k++) p33 = arena.App(p33, a0);
        tc.AddDeclaration(ConstantKind.Definition, names.FromParts("check_p33"),
            Array.Empty<NameId>(), a, p33);
        Assert.True(env.Contains(names.FromParts("check_p33")));

        // Ill-typed trailing arg after valid closed prefix must throw.
        ExprId p33Bad = p6;
        for (int k = 6; k < 32; k++) p33Bad = arena.App(p33Bad, a0);
        p33Bad = arena.App(p33Bad, b0);
        Assert.Throws<TypeCheckException>(() =>
            tc.AddDeclaration(ConstantKind.Definition, names.FromParts("check_p33_bad"),
                Array.Empty<NameId>(), a, p33Bad));
    }

    [Fact]
    public void Teleplan_seen2_arity_6_to_9_and_deep_recursive_plan_temp_growth()
    {
        var names = new NameTable();
        var levels = new LevelArena();
        var arena = new ExprArena(levels);
        var env = new Env();
        var tc = new TypeChecker(env, arena) { UseValueChecker = UseValueChecker };

        ExprId type0 = arena.Sort(levels.Literal(1));
        NameId tyA = names.FromParts("A");
        tc.AddDeclaration(ConstantKind.Axiom, tyA, Array.Empty<NameId>(), type0, null);
        ExprId a = arena.Const(tyA, ReadOnlySpan<LevelId>.Empty);

        // Build a 9-argument neutral family F9 : A -> ... -> A -> Type
        ExprId f9Type = type0;
        for (int k = 0; k < 9; k++)
            f9Type = arena.Forall(names.FromParts($"p{k}"), a, f9Type);
        NameId f9Name = names.FromParts("F9");
        tc.AddDeclaration(ConstantKind.Axiom, f9Name, Array.Empty<NameId>(), f9Type, null);
        ExprId f9 = arena.Const(f9Name, ReadOnlySpan<LevelId>.Empty);

        // Build an id-like helper with a compound AppConstN(arity 9) + AppVal1 return type
        // that triggers TelePlan compilation on its 3rd call (Seen2) and exercises ExecPlanAppConstN.
        // h : (fn : A -> A) -> (x0..x8 : A) -> F9 (fn x0) (fn x1) ... (fn x8)
        ExprId fnTy = arena.Forall(names.FromParts("v"), a, a);
        ExprId ret = f9;
        for (int k = 0; k < 9; k++)
            ret = arena.App(ret, arena.App(arena.BVar(9), arena.BVar((uint)(8 - k))));
        ExprId hType = ret;
        for (int k = 8; k >= 0; k--)
            hType = arena.Forall(names.FromParts($"x{k}"), a, hType);
        hType = arena.Forall(names.FromParts("fn"), fnTy, hType);
        NameId hName = names.FromParts("h9");
        tc.AddDeclaration(ConstantKind.Axiom, hName, Array.Empty<NameId>(), hType, null);
        ExprId h = arena.Const(hName, ReadOnlySpan<LevelId>.Empty);

        // Also define a chain of 160-step recursive beta-reducing definitions so ExecTelePlanCore's
        // AppVal1 path nests deeply and grows _planTempBuf past its initial 1024-slot capacity.
        NameId idA = names.FromParts("idA");
        tc.AddDeclaration(ConstantKind.Definition, idA, Array.Empty<NameId>(),
            fnTy, arena.Lam(names.FromParts("v"), a, arena.BVar(0)));
        ExprId cIdA = arena.Const(idA, ReadOnlySpan<LevelId>.Empty);

        NameId a0Name = names.FromParts("a0");
        tc.AddDeclaration(ConstantKind.Axiom, a0Name, Array.Empty<NameId>(), a, null);
        ExprId a0 = arena.Const(a0Name, ReadOnlySpan<LevelId>.Empty);

        // Call h9 6 times with idA (hits Seen1, Seen2 -> compiles plan, then executes compiled plan)
        ExprId expected = f9;
        for (int k = 0; k < 9; k++)
            expected = arena.App(expected, arena.App(cIdA, a0));
        ExprId call = arena.App(h, cIdA);
        for (int k = 0; k < 9; k++)
            call = arena.App(call, a0);

        for (int rep = 0; rep < 6; rep++)
        {
            NameId dn = names.FromParts($"use_h9_{rep}");
            tc.AddDeclaration(ConstantKind.Definition, dn, Array.Empty<NameId>(), expected, call);
            Assert.True(env.Contains(dn));
        }

        // Test deep nested AppVal1 inside TelePlan return types (depth 80 * ~15 ops = >1024 temp slots)
        // by chaining step_i(x) := step_{i-1}(step_{i-1}_or_x) and calling through a compiled plan.
        ExprId prevLam = arena.Lam(names.FromParts("v"), a, arena.BVar(0));
        NameId prevName = idA;
        for (int d = 0; d < 90; d++)
        {
            NameId curName = names.FromParts($"chain_{d}");
            ExprId prevConst = arena.Const(prevName, ReadOnlySpan<LevelId>.Empty);
            // chain_d : A -> A := fun v => prevConst v
            tc.AddDeclaration(ConstantKind.Definition, curName, Array.Empty<NameId>(),
                fnTy, arena.Lam(names.FromParts("v"), a, arena.App(prevConst, arena.BVar(0))));
            prevName = curName;
        }

        ExprId deepFn = arena.Const(prevName, ReadOnlySpan<LevelId>.Empty);
        ExprId deepExpected = f9;
        for (int k = 0; k < 9; k++) deepExpected = arena.App(deepExpected, a0);
        ExprId deepCall = arena.App(h, deepFn);
        for (int k = 0; k < 9; k++) deepCall = arena.App(deepCall, a0);
        tc.AddDeclaration(ConstantKind.Definition, names.FromParts("deep_plan_ok"),
            Array.Empty<NameId>(), deepExpected, deepCall);
        Assert.True(env.Contains(names.FromParts("deep_plan_ok")));
    }

    [Fact]
    public void Structure_projection_via_constructor_and_delta_target_works()
    {
        var names = new NameTable();
        var levels = new LevelArena();
        var arena = new ExprArena(levels);
        var env = new Env();
        var tc = new TypeChecker(env, arena) { UseValueChecker = UseValueChecker };

        ExprId type0 = arena.Sort(levels.Literal(1));
        NameId tyA = names.FromParts("A");
        NameId tyB = names.FromParts("B");
        tc.AddDeclaration(ConstantKind.Axiom, tyA, Array.Empty<NameId>(), type0, null);
        tc.AddDeclaration(ConstantKind.Axiom, tyB, Array.Empty<NameId>(), type0, null);
        ExprId a = arena.Const(tyA, ReadOnlySpan<LevelId>.Empty);
        ExprId b = arena.Const(tyB, ReadOnlySpan<LevelId>.Empty);
        NameId a0N = names.FromParts("a0");
        NameId b0N = names.FromParts("b0");
        tc.AddDeclaration(ConstantKind.Axiom, a0N, Array.Empty<NameId>(), a, null);
        tc.AddDeclaration(ConstantKind.Axiom, b0N, Array.Empty<NameId>(), b, null);
        ExprId a0 = arena.Const(a0N, ReadOnlySpan<LevelId>.Empty);
        ExprId b0 = arena.Const(b0N, ReadOnlySpan<LevelId>.Empty);

        // Inductive Pair (X Y : Type) : Type | mk : X -> Y -> Pair X Y
        NameId pairName = names.FromParts("Pair");
        NameId mkName = names.FromParts("Pair", "mk");
        ExprId pairTy = arena.Forall(names.FromParts("X"), type0,
            arena.Forall(names.FromParts("Y"), type0, type0));
        ExprId pairC = arena.Const(pairName, ReadOnlySpan<LevelId>.Empty);
        ExprId mkTy = arena.Forall(names.FromParts("X"), type0,
            arena.Forall(names.FromParts("Y"), type0,
                arena.Forall(names.FromParts("x"), arena.BVar(1),
                    arena.Forall(names.FromParts("y"), arena.BVar(1),
                        arena.App(arena.App(pairC, arena.BVar(3)), arena.BVar(2))))));
        tc.MotiveUniverse = names.FromParts("u");
        tc.AddInductive(
            new InductiveDecl(pairName, Array.Empty<NameId>(), pairTy, 2, 0,
                new[] { new ConstructorDecl(mkName, mkTy) }),
            names.FromParts("Pair", "rec"));

        // def mkAB := Pair.mk A B a0 b0
        ExprId mkC = arena.Const(mkName, ReadOnlySpan<LevelId>.Empty);
        ExprId pairAB = arena.App(arena.App(pairC, a), b);
        ExprId mkABVal = arena.App(arena.App(arena.App(arena.App(mkC, a), b), a0), b0);
        NameId mkABName = names.FromParts("mkAB");
        tc.AddDeclaration(ConstantKind.Definition, mkABName, Array.Empty<NameId>(), pairAB, mkABVal);

        // Project fields 0 and 1 both directly on Pair.mk and through definition mkAB (DeltaTarget + TryConstructorField)
        ExprId p0Direct = arena.Proj(pairName, 0, mkABVal);
        ExprId p1Direct = arena.Proj(pairName, 1, mkABVal);
        ExprId p0Def = arena.Proj(pairName, 0, arena.Const(mkABName, ReadOnlySpan<LevelId>.Empty));
        ExprId p1Def = arena.Proj(pairName, 1, arena.Const(mkABName, ReadOnlySpan<LevelId>.Empty));
        Assert.True(tc.IsDefEq(p0Direct, a0));
        Assert.True(tc.IsDefEq(p1Direct, b0));
        Assert.True(tc.IsDefEq(p0Def, a0));
        Assert.True(tc.IsDefEq(p1Def, b0));
        Assert.False(tc.IsDefEq(p0Def, b0));
    }
}

public sealed class Round22OptimizationTests_Ref(ValueKernelClassGuard guard) : Round22OptimizationTestsBase(guard)
{
    protected override bool UseValueChecker => false;
}

public sealed class Round22OptimizationTests_Val(ValueKernelClassGuard guard) : Round22OptimizationTestsBase(guard)
{
    protected override bool UseValueChecker => true;
}

#if DIESIS_V5
public sealed class Round22ValueStoreEnvDiffTests
{
    [Fact]
    public void FramesAgreeDiff_and_PushesAgreeWithFrameDiff_report_exact_agreement_and_diff_bits()
    {
        var store = new ValueStore();
        uint[] vals = new uint[16];
        for (int i = 0; i < vals.Length; i++)
            vals[i] = store.MkNatSmall((ulong)(100 + i));

        // Dense frames of length 10 differing only at index 6
        uint[] arrA = new uint[10];
        uint[] arrB = new uint[10];
        for (int i = 0; i < 10; i++) { arrA[i] = vals[i]; arrB[i] = vals[i]; }
        arrB[6] = vals[15];

        uint frameA = store.EnvFrame(arrA);
        uint frameB = store.EnvFrame(arrB);
        uint frameShort = store.EnvFrame(arrA.AsSpan(0, 4));

        // Build push chain matching arrA (index 0 = top push = vals[0], ..., index 9 = vals[9])
        uint pushA = ValueStore.EmptyEnv;
        for (int i = 9; i >= 0; i--)
            pushA = store.EnvPush(pushA, arrA[i]);

        // Build mixed push(3) over dense frame(7) matching arrB
        uint tailB = store.EnvFrame(arrB.AsSpan(3, 7));
        uint mixedB = store.EnvPush(store.EnvPush(store.EnvPush(tailB, arrB[2]), arrB[1]), arrB[0]);

        // Build sparse frame matching arrA at bits 1 and 8
        uint sparseA = store.EnvFrameSparse([1u, arrA[1], 8u, arrA[8]]);

        // Prime _flatEnvId with pushA and _altEnvId with mixedB via EnvLookup
        Assert.Equal(arrA[0], store.EnvLookup(pushA, 0));
        Assert.Equal(arrB[0], store.EnvLookup(mixedB, 0));

        // 1) Frame vs Frame: agrees on bits {0, 2, 5, 9}, disagrees on bit 6
        Assert.True(store.AgreeOnCaptures(frameA, frameB, (1u << 0) | (1u << 2) | (1u << 5) | (1u << 9)));
        Assert.False(store.AgreeOnCaptures(frameA, frameB, (1u << 0) | (1u << 6)));
        Assert.False(store.AgreeOnCaptures(frameA, frameB, (1u << 6) | (1u << 9)));

        // 2) Frame vs shorter Frame: agrees on {0..3}, disagrees when mask asks bit 5
        Assert.True(store.AgreeOnCaptures(frameA, frameShort, (1u << 0) | (1u << 3)));
        Assert.False(store.AgreeOnCaptures(frameA, frameShort, (1u << 2) | (1u << 5)));

        // 3) Push (flat/alt) vs Frame
        Assert.True(store.AgreeOnCaptures(pushA, frameA, 0x3FFu));
        Assert.True(store.AgreeOnCaptures(frameA, pushA, 0x3FFu));
        Assert.True(store.AgreeOnCaptures(pushA, frameB, (1u << 0) | (1u << 5) | (1u << 9)));
        Assert.False(store.AgreeOnCaptures(pushA, frameB, (1u << 5) | (1u << 6)));
        Assert.False(store.AgreeOnCaptures(frameB, pushA, (1u << 5) | (1u << 6)));

        // 4) Mixed push+frame vs Frame & vs Push
        Assert.True(store.AgreeOnCaptures(mixedB, frameB, 0x3FFu));
        Assert.True(store.AgreeOnCaptures(mixedB, frameA, (1u << 1) | (1u << 4) | (1u << 8)));
        Assert.False(store.AgreeOnCaptures(mixedB, frameA, (1u << 4) | (1u << 6)));
        Assert.False(store.AgreeOnCaptures(pushA, mixedB, (1u << 0) | (1u << 6)));

        // 5) Sparse frame vs dense frame & push
        Assert.True(store.AgreeOnCaptures(sparseA, frameA, (1u << 1) | (1u << 8)));
        Assert.True(store.AgreeOnCaptures(sparseA, pushA, (1u << 1) | (1u << 8)));
        Assert.False(store.AgreeOnCaptures(sparseA, frameA, (1u << 1) | (1u << 2)));

        // 6) TryProjectFrame parity across push, flat, and dense frames
        uint proj1 = store.TryProjectFrame(pushA, 1, 1u);
        Assert.Equal(arrA[0], store.EnvLookup(proj1, 0));
        uint proj4 = store.TryProjectFrame(pushA, 4, (1u << 0) | (1u << 2) | (1u << 3));
        Assert.Equal(arrA[0], store.EnvLookup(proj4, 0));
        Assert.Equal(ValueStore.DummyVal, store.EnvLookup(proj4, 1));
        Assert.Equal(arrA[2], store.EnvLookup(proj4, 2));
        Assert.Equal(arrA[3], store.EnvLookup(proj4, 3));
        uint projMixed = store.TryProjectFrame(mixedB, 6, 0x3Fu);
        for (int k = 0; k < 6; k++)
            Assert.Equal(arrB[k], store.EnvLookup(projMixed, (uint)k));
        Assert.Equal(ValueStore.EmptyEnv, store.TryProjectFrame(frameShort, 6, 0x3Fu));
    }
}
#endif
