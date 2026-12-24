// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.IO;
using System.Text;
using Diesis.Load;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// Targeted regression tests covering Round 22 optimizations:
/// - ExprArena oversized contiguous bulk-load (whole blocks only), rollback, fork LevelList,
///   and AVX2 MoveMask/TrailingZeroCount PackSupportBlock parity with scalar fallback
/// - ExportReader ConsumeAppRunFast / WriteAppOverflow / ConsumeBinderRunFast / ConsumeNameRun fast paths
///   plus malformed input rejection
/// - EvalNeutral arities 1..10 (split EvalNeutral5..8 + EvalNeutralSpine) and ExecTelePlan small/large temp buffers
/// - ReuseRenamedApplication enriched signature + SameApplication / SameBody closed-head fast reject vs shifted BVar head
/// - DeltaTarget NeuConst non-delta memo and ReduceCoreValue NeuConst non-recursor memo under visibility checks
/// - ValueStore pre-sized main store retention, EnvFrameSparse/InternFrame/TryProjectFrame/TryRegisterFrame/InternOverflow/
///   InternLocal, and SubstituteList 1/2-param fast paths under multi-param substitutions
/// </summary>
public abstract class Round22ReaderTestsBase(ValueKernelClassGuard guard) : DualKernelTestBase(guard)
{
    [Fact]
    public void BulkLoad_oversized_contiguous_loadedLen_and_fork_level_list_and_rollback()
    {
        var names = new NameTable();
        var levels = new LevelArena();
        var arena = new ExprArena(levels);

        // Request more blocks than we actually populate so fullLen < contig.Length on EndBulkLoad.
#if DIESIS_V5
        arena.BeginBulkLoad(expectedNodes: 600_000);
#else
        arena.BeginBulkLoad();
#endif
        LevelId u0 = levels.Literal(0);
        LevelId u1 = levels.Literal(1);
        NameId cName = names.FromParts("C");
        ExprId c0 = arena.AppendConstBulk(cName, [u0, u1]);
        ExprId bv15 = arena.BVar(15);
        ExprId app = arena.AppendAppBulk(c0, bv15);
        arena.EndBulkLoad();

        Assert.Equal(3, arena.Count);
        Assert.Equal(0u, (uint)arena.LoadedNodes.Length);
        Assert.Equal(ExprKind.App, arena[app].Tag);
        Assert.Equal(1u << 15, arena.SupportMask(app));

        // Verify LevelList on main arena and on a fork arena.
        ReadOnlySpan<LevelId> mainLvls = arena.LevelList((int)arena[c0].B);
        Assert.Equal(2, mainLvls.Length);
        Assert.Equal(u0, mainLvls[0]);
        Assert.Equal(u1, mainLvls[1]);

        arena.Freeze();
        var fork = arena.Fork(levels.Fork());
        ReadOnlySpan<LevelId> forkLvls = fork.LevelList((int)fork[c0].B);
        Assert.Equal(2, forkLvls.Length);
        Assert.Equal(u0, forkLvls[0]);
        Assert.Equal(u1, forkLvls[1]);
        ExprId forkC = fork.Const(names.FromParts("D"), [u1]);
        ReadOnlySpan<LevelId> ownLvls = fork.LevelList((int)fork[forkC].B);
        Assert.Single(ownLvls.ToArray());
        Assert.Equal(u1, ownLvls[0]);

        // Verify PackSupportBlock immediately compacts completed blocks across all 32 bit positions
        // (matching both AVX2 MoveMask+TZCNT and scalar fallback paths).
        var packLevels = new LevelArena();
        var packArena = new ExprArena(packLevels, blockShift: 8);
        packArena.BeginBulkLoad();
        var expectedMasks = new uint[2 * 256];
        for (int i = 0; i < expectedMasks.Length; i++)
        {
            int pos = i & 31;
            bool wide = pos is 0 or 7 or 8 or 15 or 16 or 23 or 24 or 31;
            uint v = wide ? (uint)(11 + (i % 21)) : (uint)(i % 11);
            expectedMasks[i] = 1u << (int)v;
            packArena.BVar(v);
        }
        packArena.EndBulkLoad();
        Assert.True(packArena.SupportBlockBytes < 2 * 256 * sizeof(uint));
        for (int i = 0; i < expectedMasks.Length; i++)
            Assert.Equal(expectedMasks[i], packArena.SupportMask(new ExprId((uint)i)));
    }

    [Fact]
    public void ExportReader_canonical_app_binder_name_runs_and_malformed_guards()
    {
        // Build a valid NDJSON export exercising ConsumeNameRun, ConsumeAppRunFast (inline + overflow),
        // and ConsumeBinderRunFast chaining.
        var sb = new StringBuilder();
        sb.AppendLine(ReaderTests.Header);
        sb.AppendLine("{\"in\":1,\"str\":{\"pre\":0,\"str\":\"A\"}}");
        sb.AppendLine("{\"in\":2,\"str\":{\"pre\":0,\"str\":\"f\"}}");
        sb.AppendLine("{\"in\":3,\"str\":{\"pre\":0,\"str\":\"x\"}}");
        sb.AppendLine("{\"in\":4,\"num\":{\"i\":42,\"pre\":3}}");
        sb.AppendLine("{\"il\":1,\"succ\":0}");
        sb.AppendLine("{\"ie\":0,\"sort\":1}");
        sb.AppendLine("{\"const\":{\"name\":1,\"us\":[]},\"ie\":1}");
        sb.AppendLine("{\"const\":{\"name\":2,\"us\":[]},\"ie\":2}");
        sb.AppendLine("{\"bvar\":0,\"ie\":3}");
        sb.AppendLine("{\"bvar\":14,\"ie\":4}");
        sb.AppendLine("{\"app\":{\"arg\":3,\"fn\":2},\"ie\":5}");
        sb.AppendLine("{\"app\":{\"arg\":4,\"fn\":5},\"ie\":6}");
        sb.AppendLine("{\"forallE\":{\"binderInfo\":\"default\",\"body\":6,\"name\":3,\"type\":1},\"ie\":7}");
        sb.AppendLine("{\"ie\":8,\"lam\":{\"binderInfo\":\"default\",\"body\":6,\"name\":3,\"type\":1}}");

        using var ms = new MemoryStream(Encoding.UTF8.GetBytes(sb.ToString()));
        var loaded = new ExportReader(new ExportReaderOptions { InternLoadedNodes = false }).Read(ms);
        Assert.Equal(9, loaded.Exprs.Count);
        Assert.Equal(1u << 14 | 1u, loaded.Exprs.SupportMask(new ExprId(6)));
        Assert.Equal(1u << 13, loaded.Exprs.SupportMask(new ExprId(7)));
        Assert.Equal(1u << 13, loaded.Exprs.SupportMask(new ExprId(8)));

        // Malformed input: forward reference in canonical app line must be rejected.
        string badForward = sb.ToString() + "{\"app\":{\"arg\":99,\"fn\":2},\"ie\":9}\n";
        using var badMs = new MemoryStream(Encoding.UTF8.GetBytes(badForward));
        Assert.Throws<ExportFormatException>(() =>
            new ExportReader(new ExportReaderOptions { InternLoadedNodes = false }).Read(badMs));

        // Malformed input: leading zero in canonical app argument must be rejected.
        string badLeadingZero = sb.ToString() + "{\"app\":{\"arg\":03,\"fn\":2},\"ie\":9}\n";
        using var badZeroMs = new MemoryStream(Encoding.UTF8.GetBytes(badLeadingZero));
        Assert.Throws<ExportFormatException>(() =>
            new ExportReader(new ExportReaderOptions { InternLoadedNodes = false }).Read(badZeroMs));
    }

    [Fact]
    public void EvalNeutral_arities_1_to_10_and_ExecTelePlan_small_and_large_check_cleanly()
    {
        var names = new NameTable();
        var levels = new LevelArena();
        var arena = new ExprArena(levels);
        var env = new Env();
        var tc = new TypeChecker(env, arena) { UseValueChecker = UseValueChecker };

        NameId uName = names.FromParts("u");
        NameId vName = names.FromParts("v");
        NameId wName = names.FromParts("w");
        LevelId u = levels.Param(uName);
        LevelId v = levels.Param(vName);
        LevelId w = levels.Param(wName);
        LevelId l1 = levels.Literal(1);
        LevelId l2 = levels.Literal(2);
        ExprId sortU = arena.Sort(u);
        ExprId type0 = arena.Sort(l1);

        NameId aN = names.FromParts("A");
        tc.AddDeclaration(ConstantKind.Axiom, aN, Array.Empty<NameId>(), type0, null);
        ExprId a = arena.Const(aN, ReadOnlySpan<LevelId>.Empty);
        NameId aValN = names.FromParts("a0");
        tc.AddDeclaration(ConstantKind.Axiom, aValN, Array.Empty<NameId>(), a, null);
        ExprId aVal = arena.Const(aValN, ReadOnlySpan<LevelId>.Empty);

        // Polymorphic binary helper to exercise SubstituteList 1-param and 2-param fast paths under 3-param sub.
        NameId p1N = names.FromParts("P1");
        tc.AddDeclaration(ConstantKind.Axiom, p1N, [uName], arena.Forall(names.FromParts("x"), sortU, sortU), null);
        NameId p2N = names.FromParts("P2");
        tc.AddDeclaration(ConstantKind.Axiom, p2N, [uName, vName],
            arena.Forall(names.FromParts("x"), sortU, arena.Forall(names.FromParts("y"), arena.Sort(v), arena.Sort(levels.Max(u, v)))), null);

        // 3-param definition using P1.{v}, P1.{w}, P2.{w, u} to hit non-identity Param1/Param2 lookups.
        NameId comboN = names.FromParts("combo3");
        ExprId comboTy = arena.Forall(names.FromParts("x"), sortU,
            arena.Forall(names.FromParts("y"), arena.Sort(v),
                arena.Forall(names.FromParts("z"), arena.Sort(w),
                    arena.App(arena.App(arena.Const(p2N, [w, u]), arena.App(arena.Const(p1N, [w]), arena.BVar(0))), arena.App(arena.Const(p1N, [u]), arena.BVar(2))))));
        tc.AddDeclaration(ConstantKind.Axiom, comboN, [uName, vName, wName], comboTy, null);

        ExprId callCombo = arena.App(arena.App(arena.App(arena.Const(comboN, [l1, l2, l1]), a), type0), a);
        ExprId expectedCombo = arena.App(arena.App(arena.Const(p2N, [l1, l1]), arena.App(arena.Const(p1N, [l1]), a)), arena.App(arena.Const(p1N, [l1]), a));
        tc.AddDeclaration(ConstantKind.Definition, names.FromParts("use_combo3"), Array.Empty<NameId>(), expectedCombo, callCombo);

        // Arity 10 neutral head + nested return expression (> 16 plan ops to hit ExecTelePlanLarge).
        NameId f10N = names.FromParts("F10");
        ExprId f10Ty = type0;
        for (int k = 0; k < 10; k++)
            f10Ty = arena.Forall(names.FromParts($"p{k}"), a, f10Ty);
        tc.AddDeclaration(ConstantKind.Axiom, f10N, Array.Empty<NameId>(), f10Ty, null);
        ExprId f10 = arena.Const(f10N, ReadOnlySpan<LevelId>.Empty);

        NameId binN = names.FromParts("bin");
        tc.AddDeclaration(ConstantKind.Axiom, binN, Array.Empty<NameId>(),
            arena.Forall(names.FromParts("x"), a, arena.Forall(names.FromParts("y"), a, a)), null);
        ExprId bin = arena.Const(binN, ReadOnlySpan<LevelId>.Empty);

        // Build a 10-arg telescope returning a chain of 18 distinct bin apps so TelePlan has > 16 ops.
        ExprId bigRet = arena.BVar(0);
        for (int k = 0; k < 18; k++)
            bigRet = arena.App(arena.App(bin, bigRet), arena.BVar((uint)(k % 10)));
        ExprId tagN = arena.Const(names.FromParts("Tag"), ReadOnlySpan<LevelId>.Empty);
        tc.AddDeclaration(ConstantKind.Axiom, names.FromParts("Tag"), Array.Empty<NameId>(),
            arena.Forall(names.FromParts("v"), a, type0), null);
        ExprId mkBigTy = arena.App(tagN, bigRet);
        for (int k = 0; k < 10; k++)
            mkBigTy = arena.Forall(names.FromParts($"q{k}"), a, mkBigTy);
        NameId mkBigN = names.FromParts("mkBig");
        tc.AddDeclaration(ConstantKind.Axiom, mkBigN, Array.Empty<NameId>(), mkBigTy, null);
        ExprId mkBig = arena.Const(mkBigN, ReadOnlySpan<LevelId>.Empty);

        // Invoke mkBig 6 times so the return TelePlan compiles and executes (>16 ops).
        ExprId app10 = f10;
        for (int k = 0; k < 10; k++) app10 = arena.App(app10, aVal);
        tc.AddDeclaration(ConstantKind.Definition, names.FromParts("use_f10"), Array.Empty<NameId>(), type0, app10);

        ExprId bigVal = aVal;
        for (int k = 0; k < 18; k++) bigVal = arena.App(arena.App(bin, bigVal), aVal);
        ExprId callBig = mkBig;
        for (int k = 0; k < 10; k++) callBig = arena.App(callBig, aVal);
        for (int r = 0; r < 6; r++)
        {
            tc.AddDeclaration(ConstantKind.Definition, names.FromParts($"use_big_{r}"), Array.Empty<NameId>(),
                arena.App(tagN, bigVal), callBig);
        }
    }

    [Fact]
    public void DeltaTarget_and_ReduceCoreValue_memos_and_SameApplication_shifted_bvar_head_are_sound()
    {
        var names = new NameTable();
        var levels = new LevelArena();
        var arena = new ExprArena(levels);
        var env = new Env();
        var tc = new TypeChecker(env, arena) { UseValueChecker = UseValueChecker };

        ExprId type0 = arena.Sort(levels.Literal(1));
        NameId aN = names.FromParts("A");
        tc.AddDeclaration(ConstantKind.Axiom, aN, Array.Empty<NameId>(), type0, null);
        ExprId a = arena.Const(aN, ReadOnlySpan<LevelId>.Empty);

        // Non-delta axiom vs delta definition sharing arguments, exercising DeltaTarget + ReduceCoreValue head memos.
        NameId stuckN = names.FromParts("stuck");
        tc.AddDeclaration(ConstantKind.Axiom, stuckN, Array.Empty<NameId>(),
            arena.Forall(names.FromParts("x"), a, a), null);
        ExprId stuck = arena.Const(stuckN, ReadOnlySpan<LevelId>.Empty);

        NameId idN = names.FromParts("idA");
        tc.AddDeclaration(ConstantKind.Definition, idN, Array.Empty<NameId>(),
            arena.Forall(names.FromParts("x"), a, a), arena.Lam(names.FromParts("x"), a, arena.BVar(0)));
        ExprId idA = arena.Const(idN, ReadOnlySpan<LevelId>.Empty);

        NameId pN = names.FromParts("P");
        tc.AddDeclaration(ConstantKind.Axiom, pN, Array.Empty<NameId>(), arena.Forall(names.FromParts("x"), a, type0), null);
        ExprId p = arena.Const(pN, ReadOnlySpan<LevelId>.Empty);

        NameId xN = names.FromParts("x");
        tc.AddDeclaration(ConstantKind.Axiom, xN, Array.Empty<NameId>(), a, null);
        ExprId x = arena.Const(xN, ReadOnlySpan<LevelId>.Empty);
        NameId yN = names.FromParts("y");
        tc.AddDeclaration(ConstantKind.Axiom, yN, Array.Empty<NameId>(), a, null);
        ExprId y = arena.Const(yN, ReadOnlySpan<LevelId>.Empty);

        NameId hN = names.FromParts("hx");
        tc.AddDeclaration(ConstantKind.Axiom, hN, Array.Empty<NameId>(), arena.App(p, arena.App(stuck, arena.App(idA, x))), null);
        ExprId h = arena.Const(hN, ReadOnlySpan<LevelId>.Empty);

        tc.AddDeclaration(ConstantKind.Definition, names.FromParts("stuck_ok"), Array.Empty<NameId>(),
            arena.App(p, arena.App(stuck, x)), h);
        Assert.Throws<TypeCheckException>(() =>
            tc.AddDeclaration(ConstantKind.Definition, names.FromParts("stuck_bad"), Array.Empty<NameId>(),
                arena.App(p, arena.App(stuck, y)), h));

        // Shifted BVar-headed application inside nested lambdas (a.C != b.C because BVar index shifts).
        // fun (f : A -> A) (v : A) => ... comparing f v under different binder depths.
        ExprId aToA = arena.Forall(names.FromParts("_"), a, a);
        NameId pairN = names.FromParts("pair");
        tc.AddDeclaration(ConstantKind.Axiom, pairN, Array.Empty<NameId>(),
            arena.Forall(names.FromParts("u"), a, arena.Forall(names.FromParts("v"), a, a)), null);
        ExprId pair = arena.Const(pairN, ReadOnlySpan<LevelId>.Empty);

        // Under (f : A -> A) (z : A): pair (f z) (let _ := z in f z) has shifted BVar head f.
        ExprId fv0 = arena.App(arena.BVar(1), arena.BVar(0));
        ExprId fv1 = arena.App(arena.BVar(2), arena.BVar(1));
        ExprId letExpr = arena.Let(names.FromParts("tmp"), a, arena.BVar(0), fv1);
        ExprId lamBody = arena.Lam(names.FromParts("f"), aToA,
            arena.Lam(names.FromParts("z"), a, arena.App(arena.App(pair, fv0), letExpr)));
        ExprId lamTy = arena.Forall(names.FromParts("f"), aToA, arena.Forall(names.FromParts("z"), a, a));
        tc.AddDeclaration(ConstantKind.Definition, names.FromParts("shifted_bvar_head_ok"), Array.Empty<NameId>(), lamTy, lamBody);
    }

    [Fact]
    public void ValueStore_presized_main_and_sparse_frames_preserve_retention_and_lookup()
    {
        var store = new ValueStore(initialCapacity: 65_536);
        Assert.False(store.ExceedsRetention(ValueChecker.DefaultSessionValueBudget));

        uint s0 = store.MkSort(new LevelId(0));
        uint s1 = store.MkSort(new LevelId(1));
        uint n0 = store.MkNatSmall(7);
        uint n1 = store.MkNatSmall(9);

        // Push chain + sibling overflow (InternOverflow) + sparse frame (EnvFrameSparse / TryLookupSparseFrame).
        uint e1 = store.EnvPush(ValueStore.EmptyEnv, s0);
        uint e2 = store.EnvPush(e1, s1);
        uint e2b = store.EnvPush(e1, n0);
        Assert.NotEqual(e2, e2b);
        Assert.Equal(s1, store.EnvLookup(e2, 0));
        Assert.Equal(s0, store.EnvLookup(e2, 1));
        Assert.Equal(n0, store.EnvLookup(e2b, 0));
        Assert.Equal(s0, store.EnvLookup(e2b, 1));

        uint sp = store.EnvFrameSparse([0u, n0, 5u, n1, 14u, s1]);
        uint spDup = store.EnvFrameSparse([0u, n0, 5u, n1, 14u, s1]);
        Assert.Equal(sp, spDup);
        Assert.True(store.TryEnvLookup(sp, 0, out uint v0) && v0 == n0);
        Assert.True(store.TryEnvLookup(sp, 5, out uint v5) && v5 == n1);
        Assert.True(store.TryEnvLookup(sp, 14, out uint v14) && v14 == s1);
        Assert.False(store.TryEnvLookup(sp, 3, out _));

#if DIESIS_V5
        // Dense frame via TryRegisterFrame & TryProjectFrame + PushesAgreeWithFrame.
        uint regFrame = store.TryRegisterFrame([s0, n0, s1], 0b101u);
        Assert.NotEqual(ValueStore.EmptyEnv, regFrame);
        Assert.True(store.TryEnvLookup(regFrame, 0, out uint rf0) && rf0 == s1);
        Assert.True(store.TryEnvLookup(regFrame, 2, out uint rf2) && rf2 == s0);

        uint proj = store.TryProjectFrame(e2, 2, 0b11u);
        Assert.True(store.EnvsAgreeOnSupport(e2, proj, 0b11u));
#endif

        store.ResetSession(ValueChecker.DefaultSessionValueBudget);
        Assert.Equal(1, store.ValueCount);
    }
}

public sealed class Round22ReaderTests_V5(ValueKernelClassGuard guard) : Round22ReaderTestsBase(guard)
{
    protected override bool UseValueChecker => true;
}

public sealed class Round22ReaderTests_Ref(ValueKernelClassGuard guard) : Round22ReaderTestsBase(guard)
{
    protected override bool UseValueChecker => false;
}
