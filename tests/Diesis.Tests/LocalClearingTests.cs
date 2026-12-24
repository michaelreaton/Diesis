// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
#if DIESIS_V5
using System.IO;
using System.Reflection;
using System.Text;
using Diesis.Load;
#endif
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// Soundness, aliasing, nesting, exception, and visibility tests for safe local-clearing
/// optimizations: per-checker leaf scratch staging, pooled case/leaf temporary stacks,
/// out-free cache and domain return paths, and cold-path splits in telescope return.
/// </summary>
public sealed class LocalClearingTests
{
#if DIESIS_V5
    private const BindingFlags Hidden = BindingFlags.Instance | BindingFlags.NonPublic | BindingFlags.Public;

    private static int IntField(ValueChecker vc, string name)
        => (int)(typeof(ValueChecker).GetField(name, Hidden) ?? throw new MissingFieldException(name)).GetValue(vc)!;

    private static uint[] UintArrayField(ValueChecker vc, string name)
        => (uint[])(typeof(ValueChecker).GetField(name, Hidden) ?? throw new MissingFieldException(name)).GetValue(vc)!;

    private static void SetField(ValueChecker vc, string name, object value)
        => (typeof(ValueChecker).GetField(name, Hidden) ?? throw new MissingFieldException(name)).SetValue(vc, value);
#endif

    [Fact]
    public void Leaf_scratch_isolates_renamed_copies_wide_captures_wide_plans_and_exceptions()
    {
        var names = new NameTable();
        var levels = new LevelArena();
        var arena = new ExprArena(levels);
        var env = new Env();
        var tc = new TypeChecker(env, arena) { MotiveUniverse = names.FromParts("u"), UseValueChecker = true };

        NameId N(string s) => names.FromParts(s);
        ExprId Type0 = arena.Sort(levels.Literal(1));
        ExprId C(string s) => arena.Const(N(s), ReadOnlySpan<LevelId>.Empty);
        ExprId Arrow(ExprId a, ExprId b) => arena.Forall(N("_"), a, b);
        ExprId Lam(string s, ExprId d, ExprId b) => arena.Lam(N(s), d, b);

        tc.AddDeclaration(ConstantKind.Axiom, N("T"), [], Type0, null);
        tc.AddDeclaration(ConstantKind.Axiom, N("U"), [], Type0, null);
        for (int i = 0; i < 40; i++)
            tc.AddDeclaration(ConstantKind.Axiom, N($"a{i}"), [], C("T"), null);
        ExprId T = C("T");
        ExprId pair = C("pair");
        tc.AddDeclaration(ConstantKind.Axiom, N("pair"), [], Arrow(T, Arrow(T, T)), null);

        // Wide (>31 binders) sparse capture (TrimEnvWide + MaterializeRevEnvSlow).
        ExprId wideBody = Lam("w", T, arena.App(arena.App(pair, arena.BVar(36)), arena.BVar(1)));
        ExprId wideFn = wideBody;
        ExprId wideFnTy = Arrow(T, T);
        for (int i = 0; i < 36; i++)
        {
            wideFn = Lam($"x{i}", T, wideFn);
            wideFnTy = Arrow(T, wideFnTy);
        }
        tc.AddDeclaration(ConstantKind.Definition, N("wideFn"), [], wideFnTy, wideFn);

        // Narrow sparse (<=31 binders, >8 binders, <50% used) capture (TrimEnvByMaskSlow [0..32) + [32..64)).
        ExprId sparseNarrowBody = Lam("w", T, arena.App(arena.App(pair, arena.BVar(12)), arena.BVar(0)));
        ExprId sparseNarrow = sparseNarrowBody;
        ExprId sparseNarrowTy = Arrow(T, T);
        for (int i = 0; i < 12; i++)
        {
            sparseNarrow = Lam($"s{i}", T, sparseNarrow);
            sparseNarrowTy = Arrow(T, sparseNarrowTy);
        }
        tc.AddDeclaration(ConstantKind.Definition, N("sparseNarrow"), [], sparseNarrowTy, sparseNarrow);
        ExprId sparseCall = C("sparseNarrow");
        for (int i = 0; i < 12; i++) sparseCall = arena.App(sparseCall, C(i == 0 ? "a11" : "a0"));
#if DIESIS_V5
        Array.Fill(UintArrayField(tc.ValueCheckerForTesting!, "_leafScratch"), 0x0000_0001u);
#endif
        Assert.True(tc.IsDefEq(arena.App(sparseCall, C("a3")), arena.App(arena.App(pair, C("a11")), C("a3"))));
        Assert.False(tc.IsDefEq(arena.App(sparseCall, C("a3")), arena.App(arena.App(pair, C("a10")), C("a3"))));

        ExprId ApplyWide(int firstArg, int lastArg)
        {
            ExprId cur = C("wideFn");
            for (int i = 0; i < 36; i++)
            {
                int idx = i == 0 ? firstArg : i == 35 ? lastArg : 2;
                cur = arena.App(cur, C($"a{idx}"));
            }
            return cur;
        }

        // First populate _leafScratch via wide capture, then verify renamed copies with unread binder gaps
        // (FrameOfCopy dense clear + TrimEnvByMaskSlow disjoint [0..32)/[32..64) + Representative).
        ExprId appA = arena.App(ApplyWide(5, 7), C("a9"));
        Assert.True(tc.IsDefEq(appA, arena.App(arena.App(pair, C("a5")), C("a7"))));
        Assert.False(tc.IsDefEq(appA, arena.App(arena.App(pair, C("a6")), C("a7"))));

#if DIESIS_V5
        // Deliberately poison every word of _leafScratch with non-zero sentinels before running
        // FrameOfCopy, TrimEnvByMaskSlow, TrimEnvWide, and ExecPlanAppConstWide. Any path that reads
        // an uninitialized/stale scratch word instead of writing or clearing it will observe garbage.
        uint[] scratch = UintArrayField(tc.ValueCheckerForTesting!, "_leafScratch");
        Array.Fill(scratch, 0x0000_0001u);
#endif

        // Renamed lambda copies under different binder positions (Representative + FrameOfCopy).
        ExprId inner1 = Lam("w", T, arena.App(arena.App(pair, arena.BVar(3)), arena.BVar(0)));
        ExprId inner2 = Lam("w", T, arena.App(arena.App(pair, arena.BVar(2)), arena.BVar(0)));
        ExprId fn1 = Lam("x", T, Lam("y", T, Lam("z", T, inner1)));
        ExprId fn2 = Lam("x", T, Lam("y", T, Lam("z", T, inner2)));
        ExprId fnTy = Arrow(T, Arrow(T, Arrow(T, Arrow(T, T))));
        tc.AddDeclaration(ConstantKind.Definition, N("fn1"), [], fnTy, fn1);
        tc.AddDeclaration(ConstantKind.Definition, N("fn2"), [], fnTy, fn2);

        ExprId call1 = arena.App(arena.App(arena.App(C("fn1"), C("a0")), C("a1")), C("a2"));
        ExprId call2 = arena.App(arena.App(arena.App(C("fn2"), C("a1")), C("a0")), C("a3"));
        ExprId callBad = arena.App(arena.App(arena.App(C("fn2"), C("a0")), C("a1")), C("a2"));
        Assert.True(tc.IsDefEq(call1, call2));
        Assert.False(tc.IsDefEq(call1, callBad));

        // Wide-arity constant application in telescope return plan (ExecPlanAppConstWide).
        ExprId wideK = T;
        for (int i = 0; i < 12; i++) wideK = Arrow(T, wideK);
        tc.AddDeclaration(ConstantKind.Axiom, N("wideK"), [], wideK, null);
        tc.AddDeclaration(ConstantKind.Axiom, N("P"), [], Arrow(T, Type0), null);

        ExprId wideCall = C("wideK");
        for (int i = 11; i >= 0; i--) wideCall = arena.App(wideCall, arena.BVar((uint)i));
        ExprId mkPTy = arena.App(C("P"), wideCall);
        for (int i = 0; i < 12; i++) mkPTy = Arrow(T, mkPTy);
        tc.AddDeclaration(ConstantKind.Axiom, N("mkP"), [], mkPTy, null);

        // Five distinct calls pass the telescope-plan compilation threshold and execute ExecPlanAppConstWide.
        for (int rep = 0; rep < 5; rep++)
        {
            ExprId callRep = C("mkP"), wideRep = C("wideK");
            for (int i = 0; i < 12; i++)
            {
                string argName = $"a{(i + rep) % 12}";
                callRep = arena.App(callRep, C(argName));
                wideRep = arena.App(wideRep, C(argName));
            }
            tc.AddDeclaration(ConstantKind.Definition, N($"okWide{rep}"), [], arena.App(C("P"), wideRep), callRep);
        }
        ExprId goodCall = C("mkP"), badWide = C("wideK");
        for (int i = 0; i < 12; i++)
        {
            goodCall = arena.App(goodCall, C($"a{i}"));
            badWide = arena.App(badWide, C(i == 11 ? "a0" : $"a{i}"));
        }
        Assert.Throws<TypeCheckException>(() =>
            tc.AddDeclaration(ConstantKind.Definition, N("badWide"), [], arena.App(C("P"), badWide), goodCall));

        // Failed declaration with loose BVar / ill-typed wide app must leave _leafScratch usable
        // after exception and rollback on a subsequent valid check.
        Assert.Throws<TypeCheckException>(() =>
            tc.AddDeclaration(ConstantKind.Definition, N("badTypeWide"), [], C("U"), appA));
        Assert.True(tc.IsDefEq(arena.App(ApplyWide(8, 10), C("a1")), arena.App(arena.App(pair, C("a8")), C("a10"))));

        // Structure with nested let-bindings exercises TryLetsRead on _leafScratch[0..16).
        NameId boxName = N("LetBox");
        tc.AddInductive(
            new InductiveDecl(boxName, [], Type0, 0, 0, [
                new ConstructorDecl(N("LetBox.mk"), Arrow(T, Arrow(T, C("LetBox"))))
            ]),
            N("LetBox.rec"));
        ExprId letBoxBody = Lam("x", T,
            arena.Let(N("z0"), T, arena.App(arena.App(pair, arena.BVar(0)), C("a1")),
                arena.Let(N("zUnused"), T, arena.App(arena.App(pair, C("a2")), C("a3")),
                    arena.App(arena.App(C("LetBox.mk"), arena.BVar(1)), arena.BVar(2)))));
        tc.AddDeclaration(ConstantKind.Definition, N("mkLetBox"), [], Arrow(T, C("LetBox")), letBoxBody);
        Assert.True(tc.IsDefEq(
            arena.Proj(boxName, 0, arena.App(C("mkLetBox"), C("a4"))),
            arena.App(arena.App(pair, C("a4")), C("a1"))));
        Assert.False(tc.IsDefEq(
            arena.Proj(boxName, 0, arena.App(C("mkLetBox"), C("a4"))),
            arena.App(arena.App(pair, C("a4")), C("a2"))));
    }

    [Fact]
    public void Cases_pooled_temp_buffer_survives_nested_reduction_buffer_growth_and_exceptions()
    {
        var names = new NameTable();
        var levels = new LevelArena();
        var arena = new ExprArena(levels);
        var env = new Env();
        var tc = new TypeChecker(env, arena) { MotiveUniverse = names.FromParts("u"), UseValueChecker = true };

        NameId N(string s) => names.FromParts(s);
        ExprId Type0 = arena.Sort(levels.Literal(1));
        ExprId C(string s) => arena.Const(N(s), ReadOnlySpan<LevelId>.Empty);
        ExprId Arrow(ExprId a, ExprId b) => arena.Forall(N("_"), a, b);
        ExprId Lam(string s, ExprId d, ExprId b) => arena.Lam(N(s), d, b);

        // Inductive MyNat : Type0 | zero | succ
        NameId myNat = N("MyNat");
        tc.AddInductive(
            new InductiveDecl(myNat, [], Type0, 0, 0, [
                new ConstructorDecl(N("MyNat.zero"), C("MyNat")),
                new ConstructorDecl(N("MyNat.succ"), Arrow(C("MyNat"), C("MyNat")))
            ]),
            N("MyNat.rec"));

        // Pair2 : Type0 | mk (fst snd trd : MyNat) — multi-field structure so fieldSlots, workArgs,
        // and RunFlatLeaf/RunExprLeaf slices hold multiple distinct values across nested reductions.
        NameId triple = N("Triple");
        tc.AddInductive(
            new InductiveDecl(triple, [], Type0, 0, 0, [
                new ConstructorDecl(N("Triple.mk"), Arrow(C("MyNat"), Arrow(C("MyNat"), Arrow(C("MyNat"), C("Triple")))))
            ]),
            N("Triple.rec"));

        ExprId recNat = arena.Const(N("MyNat.rec"), [levels.Literal(1)]);
        ExprId natMotive = Lam("_", C("MyNat"), C("MyNat"));
        ExprId addSucc = Lam("k", C("MyNat"), Lam("ih", C("MyNat"), arena.App(C("MyNat.succ"), arena.BVar(0))));
        ExprId addBody = Lam("a", C("MyNat"), Lam("b", C("MyNat"),
            arena.App(arena.App(arena.App(arena.App(recNat, natMotive), arena.BVar(0)), addSucc), arena.BVar(1))));
        tc.AddDeclaration(ConstantKind.Definition, N("add"), [], Arrow(C("MyNat"), Arrow(C("MyNat"), C("MyNat"))), addBody);

        // mul a b = recNat _ zero (\k ih => add b ih) a
        ExprId mulSucc = Lam("k", C("MyNat"), Lam("ih", C("MyNat"), arena.App(arena.App(C("add"), arena.BVar(2)), arena.BVar(0))));
        ExprId mulBody = Lam("a", C("MyNat"), Lam("b", C("MyNat"),
            arena.App(arena.App(arena.App(arena.App(recNat, natMotive), C("MyNat.zero")), mulSucc), arena.BVar(1))));
        tc.AddDeclaration(ConstantKind.Definition, N("mul"), [], Arrow(C("MyNat"), Arrow(C("MyNat"), C("MyNat"))), mulBody);

        // sumDown acc n = recNat _ acc (\k ih => add acc (add k ih)) n
        // Recursive function whose succ branch reads BOTH workArgs[0] (acc) and fieldSlots[0] (k);
        // any overlap between fieldSlots and workArgs corrupts acc immediately.
        ExprId sumDownSucc = Lam("k", C("MyNat"), Lam("ih", C("MyNat"),
            arena.App(arena.App(C("add"), arena.BVar(3)),
                arena.App(arena.App(C("add"), arena.BVar(1)), arena.BVar(0)))));
        ExprId sumDownBody = Lam("acc", C("MyNat"), Lam("n", C("MyNat"),
            arena.App(arena.App(arena.App(arena.App(recNat, natMotive), arena.BVar(1)), sumDownSucc), arena.BVar(0))));
        tc.AddDeclaration(ConstantKind.Definition, N("sumDown"), [], Arrow(C("MyNat"), Arrow(C("MyNat"), C("MyNat"))), sumDownBody);

        // pickLeft a b = a; used with 20 distinct constant leaves to build a 39-op balanced App tree
        // of depth 6 (32 < 1+39 <= 64, so CompileExprPlan succeeds and ExecTelePlanHeap runs on _planTempBuf).
        tc.AddDeclaration(ConstantKind.Definition, N("pickLeft"), [],
            Arrow(C("MyNat"), Arrow(C("MyNat"), C("MyNat"))),
            Lam("a", C("MyNat"), Lam("b", C("MyNat"), arena.BVar(1))));
        ExprId[] leaves = new ExprId[20];
        for (int k = 0; k < leaves.Length; k++)
        {
            tc.AddDeclaration(ConstantKind.Axiom, N($"c{k}"), [], C("MyNat"), null);
            leaves[k] = arena.App(arena.App(C("pickLeft"), arena.BVar(0)), C($"c{k}"));
        }
        ExprId BuildTree(int lo, int hi)
        {
            if (lo == hi) return leaves[lo];
            int mid = (lo + hi) / 2;
            return arena.App(arena.App(C("pickLeft"), BuildTree(lo, mid)), BuildTree(mid + 1, hi));
        }
        ExprId doublePlusLam = Lam("u", C("MyNat"), BuildTree(0, leaves.Length - 1));

        // sumTriple t = Triple.rec _ (\x y z => add z (mul x y)) t
        ExprId recTriple = arena.Const(N("Triple.rec"), [levels.Literal(1)]);
        ExprId tripleMotive = Lam("_", C("Triple"), C("MyNat"));
        ExprId tripleMinor = Lam("x", C("MyNat"), Lam("y", C("MyNat"), Lam("z", C("MyNat"),
            arena.App(arena.App(C("add"), arena.BVar(0)), arena.App(arena.App(C("mul"), arena.BVar(2)), arena.BVar(1))))));
        ExprId sumTripleBody = Lam("t", C("Triple"),
            arena.App(arena.App(arena.App(recTriple, tripleMotive), tripleMinor), arena.BVar(0)));
        tc.AddDeclaration(ConstantKind.Definition, N("sumTriple"), [], Arrow(C("Triple"), C("MyNat")), sumTripleBody);

        // firstLam a = (\k b => add k b) (doublePlusLam a): single-binder Lam so ApplyMany evaluates
        // doublePlusLam a (ExecTelePlanHeap on _planTempBuf) BEFORE reading callArgs[1] (z).
        ExprId firstLam = Lam("a", C("MyNat"),
            arena.App(
                Lam("k", C("MyNat"), Lam("b", C("MyNat"), arena.App(arena.App(C("add"), arena.BVar(1)), arena.BVar(0)))),
                arena.App(doublePlusLam, arena.BVar(0))));
        // projFlat t = Triple.rec _ (\x y z => firstLam x z) t — pure flat leaf (IsFlatLeaf = true -> RunFlatLeaf).
        ExprId projFlatMinor = Lam("x", C("MyNat"), Lam("y", C("MyNat"), Lam("z", C("MyNat"),
            arena.App(arena.App(firstLam, arena.BVar(2)), arena.BVar(0)))));
        ExprId projFlatBody = Lam("t", C("Triple"),
            arena.App(arena.App(arena.App(recTriple, tripleMotive), projFlatMinor), arena.BVar(0)));
        tc.AddDeclaration(ConstantKind.Definition, N("projFlat"), [], Arrow(C("Triple"), C("MyNat")), projFlatBody);

        ExprId Num(int k)
        {
            ExprId r = C("MyNat.zero");
            for (int i = 0; i < k; i++) r = arena.App(C("MyNat.succ"), r);
            return r;
        }

        tc.AddDeclaration(ConstantKind.Axiom, N("EqNat"), [], Arrow(C("MyNat"), Arrow(C("MyNat"), Type0)), null);
        ExprId eqReflTy = arena.Forall(N("n"), C("MyNat"), arena.App(arena.App(C("EqNat"), arena.BVar(0)), arena.BVar(0)));
        tc.AddDeclaration(ConstantKind.Axiom, N("eqRefl"), [], eqReflTy, null);

        // Nested sumTriple over a Triple whose fields are themselves sumTriple / mul / add expressions.
        // Checking through AddDeclaration runs on tc.ValueCheckerForTesting where we shrink _planTempBuf.
        // If inner TryReduceCasesCore / RunFlatLeaf / RunExprLeaf overwrites outer fieldSlots/workArgs/callArgs,
        // the computed sum diverges from the exact expected numeral.
        ExprId innerT1 = arena.App(C("sumTriple"), arena.App(arena.App(arena.App(C("Triple.mk"), Num(2)), Num(3)), Num(1))); // 2*3+1 = 7
        ExprId innerT2 = arena.App(C("sumTriple"), arena.App(arena.App(arena.App(C("Triple.mk"), Num(1)), Num(2)), Num(1))); // 1*2+1 = 3
        ExprId outerT = arena.App(C("sumTriple"), arena.App(arena.App(arena.App(C("Triple.mk"), innerT1), innerT2), Num(4))); // 7*3+4 = 25

#if DIESIS_V5
        // Shrink _planTempBuf to 4 words before the nested reduction so GrowPlanTempBuf MUST trigger
        // mid-reduction while outer TryReduceCasesCore/RunFlatLeaf spans point into the pre-growth array.
        ValueChecker vc = tc.ValueCheckerForTesting!;
        SetField(vc, "_planTempBuf", new uint[4]);
#endif
        tc.AddDeclaration(ConstantKind.Definition, N("okOuterT"), [],
            arena.App(arena.App(C("EqNat"), outerT), Num(25)),
            arena.App(C("eqRefl"), Num(25)));
        Assert.Throws<TypeCheckException>(() =>
            tc.AddDeclaration(ConstantKind.Definition, N("badOuterT"), [],
                arena.App(arena.App(C("EqNat"), outerT), Num(24)),
                arena.App(C("eqRefl"), Num(24))));

#if DIESIS_V5
        Assert.Equal(0, IntField(vc, "_planTempTop"));
        Assert.True(UintArrayField(vc, "_planTempBuf").Length > 4);
#endif

        // sumDown 5 3 = (5+2) + (5+1) + (5+0) + 5 = 23 (catches fieldSlots/workArgs aliasing).
        ExprId sumDownCall = arena.App(arena.App(C("sumDown"), Num(5)), Num(3));
        tc.AddDeclaration(ConstantKind.Definition, N("okSumDown"), [],
            arena.App(arena.App(C("EqNat"), sumDownCall), Num(23)),
            arena.App(C("eqRefl"), Num(23)));
        Assert.Throws<TypeCheckException>(() =>
            tc.AddDeclaration(ConstantKind.Definition, N("badSumDown"), [],
                arena.App(arena.App(C("EqNat"), sumDownCall), Num(22)),
                arena.App(C("eqRefl"), Num(22))));

        // Five distinct projFlat calls pass the RevAppPlan threshold so ExecTelePlanHeap writes to _planTempBuf
        // while RunFlatLeaf's callArgs[0] = z is live: projFlat (Triple.mk (r+1) 1 9) = 9 + (r+1) = 10 + r.
        for (int r = 0; r < 5; r++)
        {
            ExprId projFlatCall = arena.App(C("projFlat"), arena.App(arena.App(arena.App(C("Triple.mk"), Num(r + 1)), Num(1)), Num(9)));
            int expected = 10 + r;
            tc.AddDeclaration(ConstantKind.Definition, N($"okProjFlat{r}"), [],
                arena.App(arena.App(C("EqNat"), projFlatCall), Num(expected)),
                arena.App(C("eqRefl"), Num(expected)));
        }
        ExprId projFlatBadCall = arena.App(C("projFlat"), arena.App(arena.App(arena.App(C("Triple.mk"), Num(5)), Num(1)), Num(9)));
        Assert.Throws<TypeCheckException>(() =>
            tc.AddDeclaration(ConstantKind.Definition, N("badProjFlat"), [],
                arena.App(arena.App(C("EqNat"), projFlatBadCall), Num(13)),
                arena.App(C("eqRefl"), Num(13))));

        // General expression leaf with let-binding before Lam (covers EvalRev's default/LetE ->
        // MaterializeRevEnv path + trailArgs on _planTempBuf):
        // exprTripleLet t := Triple.rec _ (\x y z => let s := mul x y in \w => add (add s z) (add w y)) t
        ExprId exprLetMinor = Lam("x", C("MyNat"), Lam("y", C("MyNat"), Lam("z", C("MyNat"),
            arena.Let(N("s"), C("MyNat"), arena.App(arena.App(C("mul"), arena.BVar(2)), arena.BVar(1)),
                Lam("w", C("MyNat"),
                    arena.App(
                        arena.App(C("add"), arena.App(arena.App(C("add"), arena.BVar(1)), arena.BVar(2))),
                        arena.App(arena.App(C("add"), arena.BVar(0)), arena.BVar(3))))))));
        ExprId exprTripleMotive = Lam("_", C("Triple"), Arrow(C("MyNat"), C("MyNat")));
        ExprId exprTripleLetBody = Lam("t", C("Triple"),
            arena.App(arena.App(arena.App(recTriple, exprTripleMotive), exprLetMinor), arena.BVar(0)));
        tc.AddDeclaration(ConstantKind.Definition, N("exprTripleLet"), [], Arrow(C("Triple"), Arrow(C("MyNat"), C("MyNat"))), exprTripleLetBody);

        // exprTripleLet (Triple.mk innerT1 innerT2 2) innerT1 = (7*3 + 2) + (7 + 3) = 33
        ExprId exprLetCall = arena.App(
            arena.App(C("exprTripleLet"), arena.App(arena.App(arena.App(C("Triple.mk"), innerT1), innerT2), Num(2))),
            innerT1);
#if DIESIS_V5
        SetField(vc, "_planTempBuf", new uint[4]);
#endif
        tc.AddDeclaration(ConstantKind.Definition, N("okExprLet"), [],
            arena.App(arena.App(C("EqNat"), exprLetCall), Num(33)),
            arena.App(C("eqRefl"), Num(33)));
        Assert.Throws<TypeCheckException>(() =>
            tc.AddDeclaration(ConstantKind.Definition, N("badExprLet"), [],
                arena.App(arena.App(C("EqNat"), exprLetCall), Num(32)),
                arena.App(C("eqRefl"), Num(32))));
#if DIESIS_V5
        Assert.Equal(0, IntField(vc, "_planTempTop"));
        Assert.True(UintArrayField(vc, "_planTempBuf").Length > 4);
#endif

        // General expression leaf with compound App spine returning a Lam + trailing argument (exercises
        // RunExprLeaf revEnv across nested EvalRev -> ExecTelePlanHeap + trailArgs on _planTempBuf):
        // exprTriple t := Triple.rec _ (\x y z => (\a b w => add (add a b) w) (doublePlusLam x) z) t
        // EvalRev evaluates arg 0 (doublePlusLam x -> ExecTelePlanHeap) BEFORE reading arg 1 (z) from revEnv.
        ExprId add3Lam = Lam("a", C("MyNat"), Lam("b", C("MyNat"), Lam("w", C("MyNat"),
            arena.App(arena.App(C("add"), arena.App(arena.App(C("add"), arena.BVar(2)), arena.BVar(1))), arena.BVar(0)))));
        ExprId exprMinor = Lam("x", C("MyNat"), Lam("y", C("MyNat"), Lam("z", C("MyNat"),
            arena.App(arena.App(add3Lam, arena.App(doublePlusLam, arena.BVar(2))), arena.BVar(0)))));
        ExprId exprTripleBody = Lam("t", C("Triple"),
            arena.App(arena.App(arena.App(recTriple, exprTripleMotive), exprMinor), arena.BVar(0)));
        tc.AddDeclaration(ConstantKind.Definition, N("exprTriple"), [], Arrow(C("Triple"), Arrow(C("MyNat"), C("MyNat"))), exprTripleBody);

        // exprTriple (Triple.mk innerT1 innerT2 2) innerT1 = (7 + 2) + 7 = 16 (shrunk _planTempBuf forces growth).
        ExprId exprLeafCall = arena.App(
            arena.App(C("exprTriple"), arena.App(arena.App(arena.App(C("Triple.mk"), innerT1), innerT2), Num(2))),
            innerT1);
#if DIESIS_V5
        SetField(vc, "_planTempBuf", new uint[4]);
#endif
        tc.AddDeclaration(ConstantKind.Definition, N("okExprLeaf"), [],
            arena.App(arena.App(C("EqNat"), exprLeafCall), Num(16)),
            arena.App(C("eqRefl"), Num(16)));
        Assert.Throws<TypeCheckException>(() =>
            tc.AddDeclaration(ConstantKind.Definition, N("badExprLeaf"), [],
                arena.App(arena.App(C("EqNat"), exprLeafCall), Num(15)),
                arena.App(C("eqRefl"), Num(15))));
        // Five calls without shrinking _planTempBuf trigger compiled ExecTelePlanHeap inside RunExprLeaf's
        // EvalRev while revEnv = [x, y, z] is live: exprTriple (Triple.mk (r+1) 4 2) 3 = ((r+1)+2)+3 = 6 + r.
        for (int r = 0; r < 5; r++)
        {
            ExprId exprLeafReuse = arena.App(
                arena.App(C("exprTriple"), arena.App(arena.App(arena.App(C("Triple.mk"), Num(r + 1)), Num(4)), Num(2))),
                Num(3));
            int expected = 6 + r;
            tc.AddDeclaration(ConstantKind.Definition, N($"okExprLeafReuse{r}"), [],
                arena.App(arena.App(C("EqNat"), exprLeafReuse), Num(expected)),
                arena.App(C("eqRefl"), Num(expected)));
        }
#if DIESIS_V5
        Assert.Equal(0, IntField(vc, "_planTempTop"));
        Assert.True(UintArrayField(vc, "_planTempBuf").Length > 4);
#endif

        // Trigger a fuel-limit exception mid-reduction inside TryReduceCasesCore, then verify
        // _planTempTop unwinds cleanly to 0 and a subsequent check succeeds with exact results.
        long savedFuel = tc.FuelPerDeclaration;
        tc.FuelPerDeclaration = 15;
        ExprId deepMul = arena.App(arena.App(C("mul"), Num(10)), Num(10));
        Assert.Throws<BudgetExceededException>(() =>
            tc.AddDeclaration(ConstantKind.Definition, N("exhaustFuel"), [],
                arena.App(arena.App(C("EqNat"), deepMul), Num(100)),
                arena.App(C("eqRefl"), Num(100))));
        tc.FuelPerDeclaration = savedFuel;

#if DIESIS_V5
        Assert.Equal(0, IntField(vc, "_planTempTop"));
#endif
        ExprId mul45 = arena.App(arena.App(C("mul"), Num(4)), Num(5));
        tc.AddDeclaration(ConstantKind.Definition, N("okMulAfterFuel"), [],
            arena.App(arena.App(C("EqNat"), mul45), Num(20)),
            arena.App(C("eqRefl"), Num(20)));
        Assert.Throws<TypeCheckException>(() =>
            tc.AddDeclaration(ConstantKind.Definition, N("badMulAfterFuel"), [],
                arena.App(arena.App(C("EqNat"), mul45), Num(19)),
                arena.App(C("eqRefl"), Num(19))));
    }

    [Fact]
    public void Out_free_caches_telescope_returns_and_visibility_boundaries_remain_sound()
    {
        var names = new NameTable();
        var levels = new LevelArena();
        var arena = new ExprArena(levels);
        var env = new Env();
        var tc = new TypeChecker(env, arena) { MotiveUniverse = names.FromParts("u"), UseValueChecker = true };

        NameId N(string s) => names.FromParts(s);
        NameId u = N("u");
        LevelId lvU = levels.Param(u);
        ExprId Type0 = arena.Sort(levels.Literal(1));
        ExprId SortU1 = arena.Sort(levels.Succ(lvU));
        ExprId C(string s) => arena.Const(N(s), ReadOnlySpan<LevelId>.Empty);
        ExprId Arrow(ExprId a, ExprId b) => arena.Forall(N("_"), a, b);

        tc.AddDeclaration(ConstantKind.Axiom, N("T"), [], Type0, null);
        tc.AddDeclaration(ConstantKind.Axiom, N("U"), [], Type0, null);
        tc.AddDeclaration(ConstantKind.Axiom, N("a"), [], C("T"), null);
        tc.AddDeclaration(ConstantKind.Axiom, N("b"), [], C("T"), null);
        tc.AddDeclaration(ConstantKind.Axiom, N("P"), [], Arrow(C("T"), Type0), null);
        tc.AddDeclaration(ConstantKind.Axiom, N("PPoly"), [u], Arrow(C("T"), SortU1), null);
        ExprId ppolyRet = arena.App(arena.Const(N("PPoly"), [lvU]), arena.BVar(0));
        tc.AddDeclaration(ConstantKind.Axiom, N("mkPPoly"), [u], arena.Forall(N("x"), C("T"), ppolyRet), null);
        ExprId applyPTy = arena.Forall(N("f"), Arrow(C("T"), Type0),
            arena.Forall(N("x"), C("T"), arena.App(arena.BVar(1), arena.BVar(0))));
        tc.AddDeclaration(ConstantKind.Axiom, N("applyP"), [], applyPTy, null);

        ExprId lamP = arena.Lam(N("x"), C("T"), arena.App(C("P"), arena.BVar(0)));
        ExprId c1 = arena.App(arena.App(C("applyP"), lamP), C("a"));
        ExprId c2 = arena.App(arena.App(C("applyP"), C("P")), C("a"));
        ExprId pa = arena.App(C("P"), C("a"));
        tc.AddDeclaration(ConstantKind.Definition, N("okLam1"), [], pa, c1);
        tc.AddDeclaration(ConstantKind.Definition, N("okLam2"), [], pa, c1);
        tc.AddDeclaration(ConstantKind.Definition, N("okNeu1"), [], pa, c2);
        tc.AddDeclaration(ConstantKind.Definition, N("okNeu2"), [], pa, c2);

        ExprId callPoly = arena.App(arena.Const(N("mkPPoly"), [LevelArena.Zero]), C("a"));
        ExprId expectedPoly = arena.App(arena.Const(N("PPoly"), [LevelArena.Zero]), C("a"));
        tc.AddDeclaration(ConstantKind.Definition, N("okPoly1"), [], expectedPoly, callPoly);
        tc.AddDeclaration(ConstantKind.Definition, N("okPoly2"), [], expectedPoly, callPoly);

        Assert.Throws<TypeCheckException>(() =>
            tc.AddDeclaration(ConstantKind.Definition, N("bad1"), [], arena.App(C("P"), C("b")), c1));
        Assert.Throws<TypeCheckException>(() =>
            tc.AddDeclaration(ConstantKind.Definition, N("bad2"), [], C("U"), c2));
        Assert.Throws<TypeCheckException>(() =>
            tc.AddDeclaration(ConstantKind.Definition, N("badPoly"), [], arena.App(arena.Const(N("PPoly"), [LevelArena.Zero]), C("b")), callPoly));

        // Visibility order check across CheckedExprSlotAt on a frozen fork.
        tc.AddDeclaration(ConstantKind.Axiom, N("f"), [], Arrow(C("T"), C("T")), null);
        ExprId fLate = arena.App(C("f"), C("late"));
        ConstantInfo early = tc.Register(ConstantKind.Definition, N("early"), [], C("T"), fLate);
        ConstantInfo late = tc.Register(ConstantKind.Axiom, N("late"), [], C("T"), null);
        ConstantInfo after = tc.Register(ConstantKind.Definition, N("after"), [], C("T"), fLate);
        tc.ScheduleRest();
        arena.Freeze();
        env.Freeze();
        TypeChecker fork = tc.Fork(arena.Fork(levels.Fork()));
        fork.CheckRegistered(late);
        fork.CheckRegistered(after);
#if DIESIS_V5
        // Keep the session active across backward order so CheckedExprSlotAt hits the cached fLate entry
        // and must reject solely on cached.MaxConstOrder < _visibleBelow.
        fork.ValueCheckerForTesting!.AnyPlace = true;
#endif
        Assert.Throws<TypeCheckException>(() => fork.CheckRegistered(early));
    }

    [Fact]
    public void Domain_levels_preserve_outer_sort_across_nested_domain_evaluation()
    {
        var names = new NameTable();
        var levels = new LevelArena();
        var arena = new ExprArena(levels);
        var env = new Env();
        var tc = new TypeChecker(env, arena) { MotiveUniverse = names.FromParts("u"), UseValueChecker = true };

        NameId N(string s) => names.FromParts(s);
        ExprId Prop = arena.Sort(levels.Literal(0));
        ExprId Type0 = arena.Sort(levels.Literal(1));
        ExprId Type1 = arena.Sort(levels.Literal(2));
        ExprId C(string s) => arena.Const(N(s), ReadOnlySpan<LevelId>.Empty);
        ExprId Arrow(ExprId a, ExprId b) => arena.Forall(N("_"), a, b);
        ExprId Lam(string s, ExprId d, ExprId b) => arena.Lam(N(s), d, b);

        tc.AddDeclaration(ConstantKind.Axiom, N("T"), [], Type0, null);
        tc.AddDeclaration(ConstantKind.Axiom, N("P0"), [], Prop, null);
        ExprId T = C("T");

        // EvaluateDomain on Sort (Type0 : Type1) and nested domain reduction where evaluating
        // a domain application forces another domain evaluation (verifies _outLevel is stored after Eval/ForceApplication).
        ExprId polyIdTy = arena.Forall(N("A"), Type0, Arrow(arena.BVar(0), arena.BVar(1)));
        tc.AddDeclaration(ConstantKind.Definition, N("polyIdTyDef"), [], Type1, polyIdTy);
        Assert.Throws<TypeCheckException>(() =>
            tc.AddDeclaration(ConstantKind.Definition, N("badPolyIdTy"), [], Type0, polyIdTy));

        // mkHigh (x : T) : Type1 := (A : Type0) -> A -> A  (open App domain of sort Type1 under a Type0
        // binder x : T, so the outer Pi's sort Type1 depends strictly on EvaluateDomain's _outLevel = 2).
        ExprId mkHighTy = Lam("x", T, arena.Forall(N("A"), Type0, Arrow(arena.BVar(0), arena.BVar(1))));
        tc.AddDeclaration(ConstantKind.Definition, N("mkHigh"), [], Arrow(T, Type1), mkHighTy);
        ExprId nestedDomPi = arena.Forall(N("x"), T,
            arena.Forall(N("h"), arena.App(C("mkHigh"), arena.BVar(0)), C("P0")));
        ExprId nestedDomPiT = arena.Forall(N("x"), T,
            arena.Forall(N("h"), arena.App(C("mkHigh"), arena.BVar(0)), T));
        tc.AddDeclaration(ConstantKind.Definition, N("okNestedDomProp"), [], Prop, nestedDomPi);
        tc.AddDeclaration(ConstantKind.Definition, N("okNestedDomType1"), [], Type1, nestedDomPiT);
        Assert.Throws<TypeCheckException>(() =>
            tc.AddDeclaration(ConstantKind.Definition, N("badNestedDomType0"), [], Type0, nestedDomPiT));
    }

#if DIESIS_V5
    [Fact]
    public void Loaded_shape_representative_and_frame_of_copy_ignore_poisoned_leaf_scratch()
    {
        var lines = new System.Collections.Generic.List<string>
        {
            ProfileFixtures.Header,
            """{"il":1,"succ":0}""",
        };
        int names = 0, exprs = 0;
        int Name(string s)
        {
            lines.Add($$$"""{"in":{{{++names}}},"str":{"pre":0,"str":"{{{s}}}"}}""");
            return names;
        }
        int Sort(int lv) { int id = exprs++; lines.Add($$$"""{"ie":{{{id}}},"sort":{{{lv}}}}"""); return id; }
        int Const(int nm) { int id = exprs++; lines.Add($$$"""{"const":{"name":{{{nm}}},"us":[]},"ie":{{{id}}}}"""); return id; }
        int BVar(int i) { int id = exprs++; lines.Add($$$"""{"bvar":{{{i}}},"ie":{{{id}}}}"""); return id; }
        int App(int f, int a) { int id = exprs++; lines.Add($$$"""{"app":{"arg":{{{a}}},"fn":{{{f}}}},"ie":{{{id}}}}"""); return id; }
        int Lam(int nm, int d, int b) { int id = exprs++; lines.Add($$$"""{"ie":{{{id}}},"lam":{"binderInfo":"default","body":{{{b}}},"name":{{{nm}}},"type":{{{d}}}}}"""); return id; }

        int nT = Name("T"), nPair = Name("pair"), nW = Name("w");
        int nX = Name("x"), nY = Name("y"), nZ = Name("z");
        int eType0 = Sort(1);
        int eT = Const(nT), ePair = Const(nPair);
        int b0 = BVar(0), b1 = BVar(1), b2 = BVar(2), b3 = BVar(3);
        int b41 = BVar(41), b42 = BVar(42);

        // Dense renamed copies with an unread inner binder (bvar 0 unread in outer env -> length 2, mask 0b10).
        int innerRep = Lam(nW, eT, App(App(ePair, b2), b0));
        int innerCopy = Lam(nW, eT, App(App(ePair, b3), b0));
        int fnCopyBody = Lam(nX, eT, Lam(nY, eT, Lam(nZ, eT, innerCopy)));
        // Wide (>31 binders) sparse renamed copies (uses outer bvars 0 and 40 vs 1 and 41).
        int wideRep = Lam(nW, eT, App(App(ePair, b41), b1));
        int wideCopy = Lam(nW, eT, App(App(ePair, b42), b2));

        var sb = new StringBuilder();
        foreach (string line in lines) sb.Append(line).Append('\n');
        // Pad past the small-file cutoff so ShapeNumbers activates on the loaded arena.
        for (int i = 0; i < 1 << 18; i++) sb.Append("{\"bvar\":0,\"ie\":").Append(exprs++).Append("}\n");

        ExportFile file = new ExportReader(new ExportReaderOptions { InternLoadedNodes = false, DecodeAhead = false })
            .Read(new MemoryStream(Encoding.UTF8.GetBytes(sb.ToString())));

        var env = new Env();
        var tc = new TypeChecker(env, file.Exprs) { UseValueChecker = true };
        ExprId eTId = new((uint)eT);
        ExprId eType0Id = new((uint)eType0);
        ExprId Arr(ExprId d, ExprId r) => file.Exprs.Forall(file.Names.FromParts("_"), d, r);
        tc.AddDeclaration(ConstantKind.Axiom, new NameId((int)file.Exprs[eTId].A), [], eType0Id, null);
        tc.AddDeclaration(ConstantKind.Axiom, new NameId((int)file.Exprs[new ExprId((uint)ePair)].A), [], Arr(eTId, Arr(eTId, eTId)), null);
        NameId nA0 = file.Names.FromParts("a0"), nA1 = file.Names.FromParts("a1"), nA2 = file.Names.FromParts("a2"), nFnCopy = file.Names.FromParts("fnCopy");
        tc.AddDeclaration(ConstantKind.Axiom, nA0, [], eTId, null);
        tc.AddDeclaration(ConstantKind.Axiom, nA1, [], eTId, null);
        tc.AddDeclaration(ConstantKind.Axiom, nA2, [], eTId, null);
        tc.AddDeclaration(ConstantKind.Definition, nFnCopy, [], Arr(eTId, Arr(eTId, Arr(eTId, Arr(eTId, eTId)))), new ExprId((uint)fnCopyBody));

        ValueChecker checker = new(tc, env, file.Exprs, file.Levels);
        checker.SetVisibilityForTesting(int.MaxValue);
        (typeof(ValueChecker).GetProperty("_fuel", Hidden) ?? throw new MissingMemberException("_fuel")).SetValue(checker, 1_000_000L);
        (typeof(ValueChecker).GetMethod("SyncShapeLoaded", Hidden) ?? throw new MissingMethodException("SyncShapeLoaded")).Invoke(checker, null);
        var store = (ValueStore)(typeof(ValueChecker).GetField("_store", Hidden) ?? throw new MissingFieldException("_store")).GetValue(checker)!;

        // Poison every word of _leafScratch with non-zero sentinels before exercising Representative,
        // TryRepresentativeFrame ([0..128) values / [128..256) frame), and FrameOfCopy (dense clear).
        uint[] scratch = UintArrayField(checker, "_leafScratch");
        Array.Fill(scratch, 0x0000_0001u);

        uint a = store.MkMVar(10), b = store.MkMVar(20), c = store.MkMVar(30);
        // Seed innerRep in the on-demand shape table first, then pass a pushed (non-frame) env for
        // innerCopy so TryFrame returns EmptyEnv and TryRepresentativeFrame runs.
        uint repSeedEnv = store.EnvPush(store.EnvPush(ValueStore.EmptyEnv, a), b);
        uint repSeedLam = store.MkLam(new ExprId((uint)innerRep), repSeedEnv, 0, false);
        Assert.Equal((uint)innerRep, store.Nodes[repSeedLam].A);

        Array.Fill(scratch, 0x0000_0001u);
        uint denseEnv = store.EnvPush(store.EnvPush(store.EnvPush(ValueStore.EmptyEnv, a), b), c);
        uint copyLam = store.MkLam(new ExprId((uint)innerCopy), denseEnv, 0, false);
        ValNode copyNode = store.Nodes[copyLam];
        Assert.Equal(ValKind.Lam, copyNode.Kind);
        Assert.Equal((uint)innerRep, copyNode.A);
        Assert.True(store.TryEnvLookup(copyNode.B, 1, out uint capturedA));
        Assert.Equal(a, capturedA);
        // Unread index 0 must be DummyVal (0), NOT the poisoned sentinel 1.
        Assert.True(store.TryEnvLookup(copyNode.B, 0, out uint unread0));
        Assert.Equal(ValueStore.DummyVal, unread0);

        // Same dense copy built via direct dense frame must equal copyLam.
        Array.Fill(scratch, 0x0000_0001u);
        uint directRepLam = store.MkLam(new ExprId((uint)innerRep), store.EnvFrame([ValueStore.DummyVal, a]), 0, false);
        Assert.Equal(directRepLam, copyLam);

        // Now innerCopy is numbered with rep == innerRep. Unfolding fnCopy a0 a1 a2 via Eval+Whnf
        // reaches EvalRevLambdaSlow -> FrameOfCopy with fresh Const arguments (a0 != a) and poisoned scratch.
        Array.Fill(scratch, 0x0000_0001u);
        ExprId callCopy = file.Exprs.App(file.Exprs.App(file.Exprs.App(
            file.Exprs.Const(nFnCopy, ReadOnlySpan<LevelId>.Empty),
            file.Exprs.Const(nA0, ReadOnlySpan<LevelId>.Empty)),
            file.Exprs.Const(nA1, ReadOnlySpan<LevelId>.Empty)),
            file.Exprs.Const(nA2, ReadOnlySpan<LevelId>.Empty));
        MethodInfo evalMethod = typeof(ValueChecker).GetMethod("Eval", Hidden, [typeof(ExprId), typeof(uint), typeof(uint)])
            ?? throw new MissingMethodException("Eval");
        MethodInfo whnfMethod = typeof(ValueChecker).GetMethod("Whnf", Hidden, [typeof(uint)])
            ?? throw new MissingMethodException("Whnf");
        uint evalCopy = (uint)evalMethod.Invoke(checker, [callCopy, ValueStore.EmptyEnv, ValueStore.EmptySub])!;
        uint frameCopyLam = (uint)whnfMethod.Invoke(checker, [evalCopy])!;
        ValNode frameCopyNode = store.Nodes[frameCopyLam];
        Assert.Equal(ValKind.Lam, frameCopyNode.Kind);
        Assert.Equal((uint)innerRep, frameCopyNode.A);
        Assert.True(store.TryEnvLookup(frameCopyNode.B, 0, out uint frameUnread0));
        Assert.Equal(ValueStore.DummyVal, frameUnread0);

        // Wide (>31) pushed env exercises TryRepresentativeFrame sparse layout ([0..128) + [128..256)).
        // Seed wideRep in the on-demand shape table first so wideCopy resolves to wideRep.
        uint wideEnv = ValueStore.EmptyEnv;
        for (int k = 45; k >= 0; k--)
            wideEnv = store.EnvPush(wideEnv, k == 1 ? a : k == 41 ? b : c);
        uint wideSeedEnv = ValueStore.EmptyEnv;
        for (int k = 45; k >= 0; k--)
            wideSeedEnv = store.EnvPush(wideSeedEnv, k == 0 ? a : k == 40 ? b : c);
        uint wideRepLam = store.MkLam(new ExprId((uint)wideRep), wideSeedEnv, 0, false);
        Assert.Equal((uint)wideRep, store.Nodes[wideRepLam].A);
        Array.Fill(scratch, 0x0000_0001u);
        uint wideLam = store.MkLam(new ExprId((uint)wideCopy), wideEnv, 0, false);
        ValNode wideNode = store.Nodes[wideLam];
        Assert.Equal(ValKind.Lam, wideNode.Kind);
        Assert.Equal((uint)wideRep, wideNode.A);
        uint directWideLam = store.MkLam(new ExprId((uint)wideRep), store.EnvFrameSparse([0u, a, 40u, b]), 0, false);
        Assert.Equal(directWideLam, wideLam);
        Assert.True(store.TryEnvLookup(wideNode.B, 0, out uint w0));
        Assert.True(store.TryEnvLookup(wideNode.B, 40, out uint w40));
        Assert.Equal(a, w0);
        Assert.Equal(b, w40);
        Assert.False(store.TryEnvLookup(wideNode.B, 2, out _));
    }
#endif
}
