// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.IO;
using System.Text;
using Diesis.Load;
using Xunit;
using static Diesis.Tests.TermArrays;

namespace Diesis.Tests;

/// <summary>
/// Targeted regression tests for Round 20 optimizations across ExportReader,
/// LevelArena/LevelSubNode, ValueStore capture agreements, and compiled
/// telescope / reverse evaluation paths.
/// </summary>
public sealed class Round20OptimizationTests
{
    private const string Header = ReaderTests.Header;

    private static ExportReaderOptions ReaderOpts(bool plain) => new()
    {
        ReadPlainRecords = plain,
        DecodeAhead = false,
        InternLoadedNodes = false,
    };

    private static ExportFile ReadExact(string ndjson, bool plain)
    {
        byte[] bytes = Encoding.UTF8.GetBytes(ndjson);
        var reader = new ExportReader(ReaderOpts(plain));
        return reader.Read(new MemoryStream(bytes));
    }

    private static void AssertSameExport(string ndjson)
    {
        ExportFile slow = ReadExact(ndjson, plain: false);
        ExportFile fast = ReadExact(ndjson, plain: true);
        Assert.Equal(slow.Names.Count, fast.Names.Count);
        Assert.Equal(slow.Levels.Count, fast.Levels.Count);
        Assert.Equal(slow.Exprs.Count, fast.Exprs.Count);
        for (int i = 0; i < slow.Names.Count; i++)
            Assert.Equal(slow.Names.Format(new NameId(i)), fast.Names.Format(new NameId(i)));
        for (uint i = 0; i < (uint)slow.Exprs.Count; i++)
        {
            var id = Nth(i);
            ExprKind kind = slow.Exprs.Kind(id);
            Assert.Equal(kind, fast.Exprs.Kind(id));
            Assert.Equal(slow.Exprs.SupportMask(id), fast.Exprs.SupportMask(id));
            Assert.Equal(slow.Exprs.LooseBVars(id), fast.Exprs.LooseBVars(id));
            Assert.Equal(slow.Exprs.Flags(id), fast.Exprs.Flags(id));
            switch (kind)
            {
                case ExprKind.App:
                    Assert.Equal((slow.Exprs.AppFn(id), slow.Exprs.AppArg(id)), (fast.Exprs.AppFn(id), fast.Exprs.AppArg(id)));
                    break;
                case ExprKind.Lam:
                case ExprKind.ForallE:
                    Assert.Equal(
                        (slow.Exprs.BindingDomain(id), slow.Exprs.BindingBody(id), slow.Exprs.Binder(id), slow.Exprs.BinderName(id)),
                        (fast.Exprs.BindingDomain(id), fast.Exprs.BindingBody(id), fast.Exprs.Binder(id), fast.Exprs.BinderName(id)));
                    break;
                case ExprKind.BVar:
                    Assert.Equal(slow.Exprs.BVarIndex(id), fast.Exprs.BVarIndex(id));
                    break;
            }
        }
    }

    [Fact]
    public void Fast_app_and_binder_runs_match_slow_reader_across_overflow_wide_and_carry_boundaries()
    {
        var sb = new StringBuilder();
        sb.Append(Header).Append('\n');
        // Names 1..3
        sb.Append("{\"in\":1,\"str\":{\"pre\":0,\"str\":\"x\"}}\n");
        sb.Append("{\"in\":2,\"str\":{\"pre\":0,\"str\":\"y\"}}\n");
        sb.Append("{\"in\":3,\"str\":{\"pre\":1,\"str\":\"z\"}}\n");

        // Exprs 0..40: bvars 0..35 + Sort 0
        sb.Append("{\"ie\":0,\"sort\":0}\n");
        for (int b = 0; b <= 35; b++)
            sb.Append("{\"bvar\":").Append(b).Append(",\"ie\":").Append(b + 1).Append("}\n");

        // Next expr id is 37. Emit a long run of apps crossing 99->100, 999->1000, and 1023->1024 block boundary,
        // mixing inline (bvar 0..10), overflow (bvar 11..30), and wide (bvar 31..35) support masks.
        int nextId = 37;
        for (int i = 0; i < 1050; i++)
        {
            int fn = (i % 4) switch
            {
                0 => 1 + (i % 11),        // inline bvar 0..10
                1 => 1 + 11 + (i % 20),   // overflow bvar 11..30
                2 => 1 + 31 + (i % 5),    // wide bvar 31..35
                _ => nextId - 1,          // chain previous app
            };
            int arg = (i % 3) switch
            {
                0 => 0,                   // Sort 0 (closed)
                1 => 1 + (i % 31),        // inline or overflow bvar
                _ => 1 + 32,              // wide bvar 32
            };
            sb.Append("{\"app\":{\"arg\":").Append(arg).Append(",\"fn\":").Append(fn).Append("},\"ie\":").Append(nextId).Append("}\n");
            nextId++;
        }

        // Now emit a run of binders covering all 4 BinderInfo values, both forallE and lam,
        // crossing decimal carry and arena block boundaries, with inline, overflow, and wide bodies.
        string[] infos = ["default", "implicit", "strictImplicit", "instImplicit"];
        for (int i = 0; i < 120; i++)
        {
            string tag = (i & 1) == 0 ? "forallE" : "lam";
            string info = infos[i & 3];
            int dom = (i % 3 == 0) ? 0 : (1 + (i % 25));
            int body = (i % 5) switch
            {
                0 => 1,                   // bvar 0 (shifted to 0)
                1 => 1 + 12,              // bvar 12 (overflow -> bvar 11 overflow)
                2 => 1 + 11,              // bvar 11 (overflow -> bvar 10 inline)
                3 => 1 + 34,              // wide bvar 34
                _ => nextId - 1,          // nested binder
            };
            int name = 1 + (i % 3);
            sb.Append("{\"").Append(tag).Append("\":{\"binderInfo\":\"").Append(info)
              .Append("\",\"body\":").Append(body)
              .Append(",\"name\":").Append(name)
              .Append(",\"type\":").Append(dom)
              .Append("},\"ie\":").Append(nextId).Append("}\n");
            nextId++;
        }

        // Trailing padding so the last records also stay well inside the 128-byte fast window.
        for (int i = 0; i < 8; i++)
            sb.Append("{\"app\":{\"arg\":0,\"fn\":0},\"ie\":").Append(nextId++).Append("}\n");

        AssertSameExport(sb.ToString());
    }

    [Fact]
    public void Fast_name_run_handles_1_to_19_digit_numeric_names_across_carries()
    {
        var sb = new StringBuilder();
        sb.Append(Header).Append('\n');
        long[] nums =
        [
            0L,
            1L,
            9L,
            10L,
            99999999L,             // 8 digits (fast path)
            100000000L,            // 9 digits (9..16 SIMD path, nHi=1)
            123456789L,            // 9 digits
            999999999L,            // 9 digits
            1000000000L,           // 10 digits
            123456789012345L,      // 15 digits
            9999999999999999L,     // 16 digits (max 9..16 SIMD path, nHi=8)
            10000000000000000L,    // 17 digits (fallback path)
            long.MaxValue,         // 19 digits (fallback path)
        ];

        int id = 1;
        for (int rep = 0; rep < 2; rep++)
        {
            // Interleave str and num names, crossing 9->10 and 99->100.
            sb.Append("{\"in\":").Append(id).Append(",\"str\":{\"pre\":0,\"str\":\"p").Append(rep).Append("\"}}\n");
            int prefixId = id++;
            foreach (long n in nums)
            {
                sb.Append("{\"in\":").Append(id).Append(",\"num\":{\"i\":").Append(n).Append(",\"pre\":").Append(prefixId).Append("}}\n");
                id++;
            }
        }
        // Push past id 105 to test tens/hundreds carry in ConsumeNameRun.
        while (id <= 110)
        {
            if ((id & 1) == 0)
                sb.Append("{\"in\":").Append(id).Append(",\"num\":{\"i\":").Append(100000000L + id).Append(",\"pre\":1}}\n");
            else
                sb.Append("{\"in\":").Append(id).Append(",\"str\":{\"pre\":1,\"str\":\"n").Append(id).Append("\"}}\n");
            id++;
        }

        AssertSameExport(sb.ToString());
    }

    [Fact]
    public void LevelArena_param_and_succ_helpers_work_across_parent_and_forks()
    {
        var names = new NameTable();
        NameId u = names.FromParts("u");
        NameId v = names.FromParts("v");
        NameId w = names.FromParts("w");

        var parent = new LevelArena();
        LevelId lu = parent.Param(u);
        LevelId lv = parent.Param(v);
        LevelId su = parent.Succ(lu);
        LevelId ssu = parent.Succ(su);
        LevelId maxUv = parent.Max(lu, lv);

        Assert.True(parent.TryGetParamName(lu, out int nu) && nu == u.Value);
        Assert.False(parent.TryGetParamName(su, out _));
        Assert.False(parent.TryGetParamName(LevelArena.Zero, out _));

        Assert.True(parent.TryGetParamOrSuccParam(lu, out int p1, out bool isS1) && p1 == u.Value && !isS1);
        Assert.True(parent.TryGetParamOrSuccParam(su, out int p2, out bool isS2) && p2 == u.Value && isS2);
        Assert.False(parent.TryGetParamOrSuccParam(ssu, out _, out _));
        Assert.False(parent.TryGetParamOrSuccParam(maxUv, out _, out _));

        Assert.True(parent.IsSuccOf(su, lu));
        Assert.True(parent.IsSuccOf(ssu, su));
        Assert.False(parent.IsSuccOf(su, lv));
        Assert.False(parent.IsSuccOf(lu, lu));
        Assert.False(parent.IsSuccOf(LevelArena.Zero, LevelArena.Zero));

        parent.Freeze();
        foreach (bool reusable in new[] { false, true })
        {
            LevelArena fork = reusable ? parent.ForkReusable() : parent.Fork();
            LevelId lw = fork.Param(w);
            LevelId sw = fork.Succ(lw);
            LevelId suFork = fork.Succ(lu);

            Assert.True(fork.TryGetParamName(lu, out int fnu) && fnu == u.Value);
            Assert.True(fork.TryGetParamName(lw, out int fnw) && fnw == w.Value);
            Assert.True(fork.TryGetParamOrSuccParam(su, out int fp1, out bool fs1) && fp1 == u.Value && fs1);
            Assert.True(fork.TryGetParamOrSuccParam(sw, out int fp2, out bool fs2) && fp2 == w.Value && fs2);
            Assert.True(fork.IsSuccOf(sw, lw));
            Assert.True(fork.IsSuccOf(suFork, lu));
            Assert.False(fork.IsSuccOf(sw, lu));
        }
        parent.Thaw();
    }

    [Fact]
    public void AgreeOnCaptures_negative_cache_isolates_differing_bits_and_resets_with_epoch()
    {
        var store = new ValueStore();
        uint c0 = store.MkConstMono(new NameId(10));
        uint c1 = store.MkConstMono(new NameId(11));
        uint c2 = store.MkConstMono(new NameId(12));
        uint c3 = store.MkConstMono(new NameId(13));

        // Build two 38-slot environments that agree everywhere except bvar 2 and bvar 35.
        uint envA = ValueStore.EmptyEnv;
        uint envB = ValueStore.EmptyEnv;
        for (int depth = 37; depth >= 0; depth--)
        {
            uint valA = (depth & 1) == 0 ? c0 : c1;
            uint valB = depth == 2 ? c2 : depth == 35 ? c3 : valA;
            envA = store.EnvPush(envA, valA);
            envB = store.EnvPush(envB, valB);
        }

        // Inline support touching equal bits 0, 1, 3 -> agrees.
        Assert.True(store.AgreeOnCaptures(envA, envB, (1UL << 0) | (1UL << 1) | (1UL << 3)));
        // Inline support touching differing bit 2 -> disagrees and caches Differ bit 2.
        Assert.False(store.AgreeOnCaptures(envA, envB, (1UL << 1) | (1UL << 2)));
        // Repeating query touching bit 2 hits Differ fast path -> still false.
        Assert.False(store.AgreeOnCaptures(envA, envB, (1UL << 0) | (1UL << 2)));
        // Disjoint support NOT touching bit 2 or 35 -> still true!
        Assert.True(store.AgreeOnCaptures(envA, envB, (1UL << 4) | (1UL << 15) | (1UL << 34)));
        // Wide support touching differing bit 35 -> false and caches Differ bit 35.
        Assert.False(store.AgreeOnCaptures(envA, envB, (1UL << 4) | (1UL << 35)));
        Assert.False(store.AgreeOnCaptures(envA, envB, 1UL << 35));
        // Still true on bits disjoint from both 2 and 35.
        Assert.True(store.AgreeOnCaptures(envA, envB, (1UL << 36) | (1UL << 37)));

        // ResetSession advances _epoch, clearing stale Differ/Equal entries.
        store.ResetSession(maxRetainedValues: 0, compactNow: true);
        uint x = store.MkConstMono(new NameId(10));
        uint e1 = store.EnvPush(ValueStore.EmptyEnv, x);
        uint e2 = store.EnvPush(ValueStore.EmptyEnv, x);
        Assert.True(store.AgreeOnCaptures(e1, e2, 1UL));
    }

    [Fact]
    public void Deep_telescope_with_overflow_bvars_let_and_polymorphic_sorts_checks_and_rejects_soundly()
    {
        var names = new NameTable();
        var levels = new LevelArena();
        var arena = new ExprArena(levels);
        var env = new Env();
        var tc = new TypeChecker(env, arena) { UseValueChecker = true };
        tc.MotiveUniverse = names.FromParts("motive_u");

        NameId u = names.FromParts("u");
        NameId v = names.FromParts("v");
        NameId w = names.FromParts("w");
        NameId z = names.FromParts("z");
        LevelId lu = levels.Param(u);
        LevelId lv = levels.Param(v);
        LevelId lw = levels.Param(w);
        LevelId lz = levels.Param(z);
        ExprId sortU = arena.Sort(lu);
        ExprId typeU = arena.Sort(levels.Succ(lu));
        ExprId typeV = arena.Sort(levels.Succ(lv));
        ExprId typeW = arena.Sort(levels.Succ(lw));
        ExprId typeZ = arena.Sort(levels.Succ(lz));
        NameId x = names.FromParts("x");

        // 1) Polymorphic 4-parameter identity / selector exercising LevelSubNode Param0..2 AND >3 param fallback.
        ExprId polyType = arena.Forall(x, typeU,
            arena.Forall(x, typeV,
                arena.Forall(x, typeW,
                    arena.Forall(x, typeZ,
                        arena.Forall(x, arena.BVar(3), arena.BVar(4))))));
        ExprId polyVal = arena.Lam(x, typeU,
            arena.Lam(x, typeV,
                arena.Lam(x, typeW,
                    arena.Lam(x, typeZ,
                        arena.Lam(x, arena.BVar(3), arena.BVar(0))))));
        NameId polyName = names.FromParts("poly4");
        tc.AddDeclaration(ConstantKind.Definition, polyName, [u, v, w, z], polyType, polyVal);

        // 2) Deep 16-binder function referencing bvar 15 (overflow SupportAt > 11) + LetE inside body.
        ExprId baseType = arena.Sort(levels.Literal(1));
        NameId dName = names.FromParts("D");
        tc.AddDeclaration(ConstantKind.Axiom, dName, [], baseType, null);
        ExprId dConst = arena.Const(dName, ReadOnlySpan<LevelId>.Empty);

        ExprId deepType = dConst;
        for (int i = 0; i < 16; i++)
            deepType = arena.Forall(x, dConst, deepType);

        // Body: let tmp : D := bvar 15 in tmp (captures outer-most binder at depth 15)
        ExprId deepBody = arena.Let(names.FromParts("tmp"), dConst, arena.BVar(15), arena.BVar(0));
        ExprId deepLam = deepBody;
        for (int i = 0; i < 16; i++)
            deepLam = arena.Lam(x, dConst, deepLam);

        NameId deepName = names.FromParts("pick15");
        tc.AddDeclaration(ConstantKind.Definition, deepName, [], deepType, deepLam);

        // Apply pick15 to 16 distinct axioms and check DefEq picks the very first argument (bvar 15).
        var args = new ExprId[16];
        for (int i = 0; i < 16; i++)
        {
            NameId an = names.FromParts("a" + i);
            tc.AddDeclaration(ConstantKind.Axiom, an, [], dConst, null);
            args[i] = arena.Const(an, ReadOnlySpan<LevelId>.Empty);
        }

        ExprId app = arena.Const(deepName, ReadOnlySpan<LevelId>.Empty);
        for (int i = 0; i < 16; i++)
            app = arena.App(app, args[i]);
        Assert.True(tc.IsDefEq(app, args[0]));
        Assert.False(tc.IsDefEq(app, args[15]));

        // 3) Check that Sort level mismatch in a polymorphic application is still rejected.
        LevelId one = levels.Literal(1);
        LevelId two = levels.Literal(2);
        ExprId prop = arena.Sort(LevelArena.Zero);
        ExprId type0 = arena.Sort(one);
        // poly4.{1,0,0,0} expects Type 1 as first arg, passing Prop (type Type 0) must fail.
        ExprId badApp = arena.App(
            arena.App(
                arena.App(
                    arena.App(
                        arena.App(arena.Const(polyName, [one, LevelArena.Zero, LevelArena.Zero, LevelArena.Zero]), prop),
                        prop),
                    prop),
                prop),
            args[0]);
        Assert.Throws<TypeCheckException>(() =>
            tc.AddDeclaration(ConstantKind.Definition, names.FromParts("badPoly"), [], prop, badApp));

        // Valid instantiation: poly4.{0,0,0,0} D D D D a0 : D (D : Type 0 = Sort 1)
        ExprId goodApp = arena.App(
            arena.App(
                arena.App(
                    arena.App(
                        arena.App(arena.Const(polyName, [LevelArena.Zero, LevelArena.Zero, LevelArena.Zero, LevelArena.Zero]), dConst),
                        dConst),
                    dConst),
                dConst),
            args[0]);
        tc.AddDeclaration(ConstantKind.Definition, names.FromParts("goodPoly"), [], dConst, goodApp);
        Assert.True(tc.IsDefEq(goodApp, args[0]));

        // 4) Sort u vs Sort (u+1) mismatch inside a 1-param polymorphic helper (tests MatchesSortLevel & IsSuccOf).
        ExprId typeCheckFnType = arena.Forall(x, typeU, arena.Forall(x, arena.BVar(0), arena.BVar(1)));
        ExprId typeCheckFnVal = arena.Lam(x, typeU, arena.Lam(x, arena.BVar(0), arena.BVar(0)));
        NameId idUName = names.FromParts("idU");
        tc.AddDeclaration(ConstantKind.Definition, idUName, [u], typeCheckFnType, typeCheckFnVal);

        // Passing Type 0 (whose type is Type 1 = Sort 2) where Type 0 (= Sort 1) is expected (u=0 -> Type 0) must fail!
        ExprId badSortApp = arena.App(arena.Const(idUName, [LevelArena.Zero]), type0);
        Assert.Throws<TypeCheckException>(() =>
            tc.AddDeclaration(ConstantKind.Definition, names.FromParts("badSort"), [], arena.Forall(x, type0, type0), badSortApp));

        // Passing Type 0 with u=1 (Type 1 = Sort 2) must succeed!
        ExprId goodSortApp = arena.App(arena.Const(idUName, [one]), type0);
        tc.AddDeclaration(ConstantKind.Definition, names.FromParts("goodSort"), [], arena.Forall(x, type0, type0), goodSortApp);
    }
}
