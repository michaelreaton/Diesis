// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.IO;
using System.Text;
using Diesis.Load;
using Xunit;

namespace Diesis.Tests;

public sealed class Round23OptimizationTests
{
#if DIESIS_V5
    [Fact]
    public void TryProjectSparseFrame_matches_EnvFrameSparse_across_push_flat_dense_and_sparse_sources()
    {
        var store = new ValueStore();
        uint closed0 = store.MkNatSmall(10);
        uint open1 = store.MkMVar(42);
        uint closed2 = store.MkNatSmall(20);
        uint closed3 = store.MkNatSmall(30);
        uint closed4 = store.MkNatSmall(40);
        uint[] vals = new uint[16];
        for (int i = 0; i < vals.Length; i++)
            vals[i] = i switch
            {
                0 => closed0,
                5 => open1,
                11 => closed2,
                14 => closed3,
                15 => closed4,
                _ => store.MkNatSmall((ulong)(100 + i)),
            };

        // Build push chain, dense frame, and sparse frame over the same bindings.
        uint pushEnv = ValueStore.EmptyEnv;
        for (int i = vals.Length - 1; i >= 0; i--)
            pushEnv = store.EnvPush(pushEnv, vals[i]);
        uint denseEnv = store.EnvFrame(vals);
        uint sparseSource = store.EnvFrameSparse([0u, closed0, 5u, open1, 11u, closed2, 14u, closed3, 15u, closed4]);

        // Closed sparse mask (bits 0, 11, 15) and open sparse mask (bits 0, 5, 14).
        uint closedMask = (1u << 0) | (1u << 11) | (1u << 15);
        uint openMask = (1u << 0) | (1u << 5) | (1u << 14);

        // Sync pushEnv into primary flat buf via lookup, then project from all three sources.
        Assert.Equal(closed4, store.EnvLookup(pushEnv, 15));
        uint expectedClosed = store.EnvFrameSparse([0u, closed0, 11u, closed2, 15u, closed4]);
        int poolBefore = store.EnvPoolCount;
        Assert.Equal(expectedClosed, store.TryProjectSparseFrame(pushEnv, closedMask));
        Assert.Equal(expectedClosed, store.TryProjectSparseFrame(denseEnv, closedMask));
        Assert.Equal(expectedClosed, store.TryProjectSparseFrame(sparseSource, closedMask));
        Assert.Equal(poolBefore, store.EnvPoolCount);
        Assert.False(store.Envs[expectedClosed].IsOpen);

        // Identity fast path: projecting a sparse frame with its own exact mask returns itself.
        uint exact = store.TryProjectSparseFrame(expectedClosed, closedMask);
        Assert.Equal(expectedClosed, exact);
        Assert.Equal(poolBefore, store.EnvPoolCount);

        // Open mask propagates IsOpen == true.
        uint projectedOpen = store.TryProjectSparseFrame(pushEnv, openMask);
        Assert.NotEqual(ValueStore.EmptyEnv, projectedOpen);
        Assert.True(store.Envs[projectedOpen].IsOpen);
        Assert.Equal(projectedOpen, store.TryProjectSparseFrame(denseEnv, openMask));
        Assert.Equal(projectedOpen, store.TryProjectSparseFrame(sparseSource, openMask));
        Assert.Equal(open1, store.EnvLookup(projectedOpen, 5));
        Assert.Equal(closed3, store.EnvLookup(projectedOpen, 14));

        // Negative cases: missing binding in dense or sparse source returns EmptyEnv without mutating EnvPoolCount.
        int poolBeforeNeg = store.EnvPoolCount;
        int envsBeforeNeg = store.EnvCount;
        Assert.Equal(ValueStore.EmptyEnv, store.TryProjectSparseFrame(sparseSource, (1u << 0) | (1u << 13)));
        Assert.Equal(ValueStore.EmptyEnv, store.TryProjectSparseFrame(denseEnv, (1u << 0) | (1u << 20)));
        Assert.Equal(ValueStore.EmptyEnv, store.TryProjectSparseFrame(pushEnv, 0u));
        Assert.Equal(ValueStore.EmptyEnv, store.TryProjectSparseFrame(pushEnv, ExprArena.SupportWideBit | 1u));
        Assert.Equal(poolBeforeNeg, store.EnvPoolCount);
        Assert.Equal(envsBeforeNeg, store.EnvCount);
    }

    [Fact]
    public void TryRegisterSparseFrame_and_TrimCache_respect_bounds_and_epoch_resets()
    {
        var store = new ValueStore();
        uint a = store.MkNatSmall(7);
        uint b = store.MkMVar(9);
        uint c = store.MkNatSmall(13);

        // Reversed registers: registers[^1] is BVar(0), registers[^1 - k] is BVar(k).
        uint[] regs = new uint[14];
        Array.Fill(regs, store.MkMVar(99));
        regs[13] = a; // BVar(0)
        regs[6] = b;  // BVar(7)
        regs[0] = c;  // BVar(13)

        uint maskClosed = (1u << 0) | (1u << 13);
        uint maskOpen = (1u << 0) | (1u << 7) | (1u << 13);

        uint fClosed = store.TryRegisterSparseFrame(regs, maskClosed);
        Assert.NotEqual(ValueStore.EmptyEnv, fClosed);
        Assert.False(store.Envs[fClosed].IsOpen);
        Assert.Equal(store.EnvFrameSparse([0u, a, 13u, c]), fClosed);

        uint fOpen = store.TryRegisterSparseFrame(regs, maskOpen);
        Assert.NotEqual(ValueStore.EmptyEnv, fOpen);
        Assert.True(store.Envs[fOpen].IsOpen);
        Assert.Equal(store.EnvFrameSparse([0u, a, 7u, b, 13u, c]), fOpen);

        // Negative cases for TryRegisterSparseFrame: highest bit past registers.Length or wide/empty mask.
        int poolBefore = store.EnvPoolCount;
        Assert.Equal(ValueStore.EmptyEnv, store.TryRegisterSparseFrame(regs, (1u << 0) | (1u << 14)));
        Assert.Equal(ValueStore.EmptyEnv, store.TryRegisterSparseFrame(regs, 0u));
        Assert.Equal(ValueStore.EmptyEnv, store.TryRegisterSparseFrame(regs, ExprArena.SupportWideBit | 1u));
        Assert.Equal(poolBefore, store.EnvPoolCount);

        // TrimCache hit, miss, and invalidation across ResetSession.
        uint env = store.EnvPush(store.EnvPush(ValueStore.EmptyEnv, c), a);
        Assert.False(store.TryGetTrimCache(env, maskClosed, out _));
        store.PutTrimCache(env, maskClosed, fClosed);
        Assert.True(store.TryGetTrimCache(env, maskClosed, out uint cached));
        Assert.Equal(fClosed, cached);

        store.ResetSession();
        Assert.False(store.TryGetTrimCache(env, maskClosed, out _));
    }
#endif

    [Fact]
    public void Deep_wide_sparse_binders_and_open_applications_typecheck_and_reject_ill_typed_or_loose_terms()
    {
        var lv = new LevelArena();
        var a = new ExprArena(lv);
        var names = new NameTable();
        var env = new Env();

        ExprId prop = a.Sort(LevelArena.Zero);
        ExprId type0 = a.Sort(lv.Succ(LevelArena.Zero));

        // Axioms: T : Type 0, f : T -> T -> T, P : T -> Prop, mkP : (x : T) -> P x, Q : Prop
        NameId tName = names.FromParts("R23T");
        NameId fName = names.FromParts("R23F");
        NameId pName = names.FromParts("R23P");
        NameId mkPName = names.FromParts("R23MkP");
        NameId qName = names.FromParts("R23Q");
        NameId xName = names.FromParts("x");

        ExprId tConst = a.Const(tName, []);
        ExprId fConst = a.Const(fName, []);
        ExprId pConst = a.Const(pName, []);
        ExprId mkPConst = a.Const(mkPName, []);
        ExprId qConst = a.Const(qName, []);

        var tc = new TypeChecker(env, a) { UseValueChecker = true };
        tc.AddDeclaration(ConstantKind.Axiom, tName, [], type0, null);
        tc.AddDeclaration(ConstantKind.Axiom, fName, [], a.Forall(xName, tConst, a.Forall(xName, tConst, tConst)), null);
        tc.AddDeclaration(ConstantKind.Axiom, pName, [], a.Forall(xName, tConst, prop), null);
        tc.AddDeclaration(ConstantKind.Axiom, mkPName, [], a.Forall(xName, tConst, a.App(pConst, a.BVar(0))), null);
        tc.AddDeclaration(ConstantKind.Axiom, qName, [], prop, null);

        // Build a 38-binder nested lambda whose innermost body captures only BVar(0) and BVar(37)
        // (wide sparse support > 31) and uses repeated shared open applications f (#37) (#0).
        ExprId sharedApp = a.App(a.App(fConst, a.BVar(37)), a.BVar(0));
        ExprId innerVal = a.Lam(xName, a.App(pConst, sharedApp), a.App(mkPConst, a.App(a.App(fConst, a.BVar(38)), a.BVar(1))));
        ExprId innerType = a.Forall(xName, a.App(pConst, sharedApp), a.App(pConst, a.App(a.App(fConst, a.BVar(38)), a.BVar(1))));

        ExprId val = innerVal;
        ExprId typ = innerType;
        for (int i = 0; i < 38; i++)
        {
            val = a.Lam(xName, tConst, val);
            typ = a.Forall(xName, tConst, typ);
        }

        NameId goodDef = names.FromParts("R23GoodWide");
        tc.AddDeclaration(ConstantKind.Definition, goodDef, [], typ, val);

        // Negative case 1: ill-typed open application (passes Q : Prop where T is expected).
        ExprId badApp = a.App(a.App(fConst, qConst), a.BVar(0));
        ExprId badVal = a.Lam(xName, tConst, a.App(mkPConst, badApp));
        ExprId badTyp = a.Forall(xName, tConst, a.App(pConst, badApp));
        NameId badDef = names.FromParts("R23BadOpenApp");
        Assert.Throws<TypeCheckException>(() =>
            tc.AddDeclaration(ConstantKind.Definition, badDef, [], badTyp, badVal));

        // Negative case 2: loose bound variable past binder depth in wide sparse trim.
        ExprId looseBody = a.App(a.App(fConst, a.BVar(40)), a.BVar(0));
        ExprId looseVal = a.Lam(xName, tConst, looseBody);
        ExprId looseTyp = a.Forall(xName, tConst, tConst);
        NameId looseDef = names.FromParts("R23LooseWide");
        Assert.Throws<TypeCheckException>(() =>
            tc.AddDeclaration(ConstantKind.Definition, looseDef, [], looseTyp, looseVal));
    }

    [Fact]
    public void ExportReader_fast_app_and_binder_runs_preserve_overflow_support_and_reject_malformed_lines()
    {
        // Build a synthetic NDJSON export with >16 BVars (inline + overflow 1-cap, 2-cap, 3+-cap 0x83E0, and wide >=31),
        // followed by consecutive canonical app, forallE, and lam runs.
        var sb = new StringBuilder();
        sb.AppendLine(ReaderTests.Header);
        sb.AppendLine("""{"in":1,"str":{"pre":0,"str":"T"}}""");
        sb.AppendLine("""{"in":2,"str":{"pre":0,"str":"f"}}""");
        sb.AppendLine("""{"in":3,"str":{"pre":0,"str":"x"}}""");
        sb.AppendLine("""{"ie":0,"sort":0}""");
        // BVars: ie 1 = #0, ie 2 = #5, ie 3 = #12, ie 4 = #18, ie 5 = #33 (wide)
        sb.AppendLine("""{"bvar":0,"ie":1}""");
        sb.AppendLine("""{"bvar":5,"ie":2}""");
        sb.AppendLine("""{"bvar":12,"ie":3}""");
        sb.AppendLine("""{"bvar":18,"ie":4}""");
        sb.AppendLine("""{"bvar":33,"ie":5}""");
        // Consecutive canonical app lines exercising inline, 2-cap overflow, 3+-cap overflow (0x83E0), and wide overflow.
        sb.AppendLine("""{"app":{"arg":2,"fn":1},"ie":6}""");   // inline: #0 | #5
        sb.AppendLine("""{"app":{"arg":3,"fn":1},"ie":7}""");   // overflow 2-cap: #0 | #12
        sb.AppendLine("""{"app":{"arg":4,"fn":7},"ie":8}""");   // overflow 3-cap (0x83E0): #0 | #12 | #18
        sb.AppendLine("""{"app":{"arg":2,"fn":8},"ie":9}""");   // 0x83E0 fast path (fn already 0x83E0): #0 | #5 | #12 | #18
        sb.AppendLine("""{"app":{"arg":8,"fn":2},"ie":10}""");  // 0x83E0 fast path (arg already 0x83E0): #0 | #5 | #12 | #18
        sb.AppendLine("""{"app":{"arg":5,"fn":6},"ie":11}""");  // wide overflow: #0 | #5 | wide
        // Consecutive canonical forallE and lam lines wrapping overflow bodies.
        sb.AppendLine("""{"forallE":{"binderInfo":"default","body":9,"name":3,"type":0},"ie":12}""");
        sb.AppendLine("""{"ie":13,"lam":{"binderInfo":"implicit","body":10,"name":3,"type":0}}""");
        sb.AppendLine("""{"forallE":{"binderInfo":"default","body":11,"name":3,"type":3},"ie":14}""");

        byte[] bytes = Encoding.UTF8.GetBytes(sb.ToString());
        ExportFile bulk = new ExportReader(new ExportReaderOptions { InternLoadedNodes = false, DecodeAhead = false })
            .Read(new MemoryStream(bytes));
        ExportFile interned = new ExportReader(new ExportReaderOptions { InternLoadedNodes = true, DecodeAhead = false })
            .Read(new MemoryStream(bytes));

        uint expected6 = (1u << 0) | (1u << 5);
        uint expected7 = (1u << 0) | (1u << 12);
        uint expected8 = (1u << 0) | (1u << 12) | (1u << 18);
        uint expected9 = (1u << 0) | (1u << 5) | (1u << 12) | (1u << 18);
        uint expected11 = (1u << 0) | (1u << 5) | ExprArena.SupportWideBit;
        uint expected12 = (1u << 4) | (1u << 11) | (1u << 17);
        uint expected14 = (1u << 12) | (1u << 4) | ExprArena.SupportWideBit;

        Assert.Equal(expected6, bulk.Exprs.SupportMask(new ExprId(6)));
        Assert.Equal(expected7, bulk.Exprs.SupportMask(new ExprId(7)));
        Assert.Equal(expected8, bulk.Exprs.SupportMask(new ExprId(8)));
        Assert.Equal(expected9, bulk.Exprs.SupportMask(new ExprId(9)));
        Assert.Equal(expected9, bulk.Exprs.SupportMask(new ExprId(10)));
        Assert.Equal(expected11, bulk.Exprs.SupportMask(new ExprId(11)));
        Assert.Equal(expected12, bulk.Exprs.SupportMask(new ExprId(12)));
        Assert.Equal(expected12, bulk.Exprs.SupportMask(new ExprId(13)));
        Assert.Equal(expected14, bulk.Exprs.SupportMask(new ExprId(14)));

        // Every node's support mask and UsesBVar0 must agree identically between bulk fast path and interned path.
        for (uint id = 0; id <= 14; id++)
        {
            var e = new ExprId(id);
            Assert.Equal(interned.Exprs.SupportMask(e), bulk.Exprs.SupportMask(e));
            Assert.Equal(interned.Exprs.UsesBVar0(e), bulk.Exprs.UsesBVar0(e));
            Assert.Equal(interned.Exprs.LooseBVars(e), bulk.Exprs.LooseBVars(e));
        }

        // Negative case: forward/out-of-range fn reference in a canonical app line must be rejected.
        string badNdjson = ReaderTests.Header + "\n"
            + """{"ie":0,"sort":0}""" + "\n"
            + """{"app":{"arg":0,"fn":99},"ie":1}""" + "\n";
        Assert.ThrowsAny<Exception>(() =>
            new ExportReader(new ExportReaderOptions { InternLoadedNodes = false, DecodeAhead = false })
                .Read(new MemoryStream(Encoding.UTF8.GetBytes(badNdjson))));
    }
}
