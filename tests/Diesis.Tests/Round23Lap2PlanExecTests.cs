// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// Targeted regression and negative tests for Round 23 Lap 2 TelePlan execution
/// and compilation changes:
/// 1. Unified sbyte slot encoding (BVar 0..127 as -1..-128, temps 0..63, UnboundLocalSlot = 0x7F).
/// 2. Stack PlanRegs32 fast path (minRegs + opCount <= 32) and ExecTelePlanHeap overflow path (> 32).
/// 3. Reordered TeleOpKind dispatch (AppConst1..5, AppConstN for 6/7/8/9+ args, AppVal1/2/N,
///    MonoConst, PolyConst with/without level params, Sort, Lit, Closed, Proj, ForallConst, ForallDep, Lam).
/// 4. CompilePlanNode SeenBloom CSE (same expr at same shift vs different shift) and App walk without try/finally.
/// 5. EvalTelescopeReturnCompound hot-first dispatch (flat app, compiled plan, AppBVar1/2, Const, slow fallback)
///    and negative rejection cases.
/// </summary>
public sealed class Round23Lap2PlanExecTests
{
    private sealed class Fixture
    {
        public NameTable Names { get; } = new();
        public LevelArena Levels { get; } = new();
        public ExprArena Arena { get; }
        public Env Env { get; } = new();
        public TypeChecker Tc { get; }

        public ExprId Prop { get; }
        public ExprId Type { get; }
        public ExprId A { get; }
        public ExprId A0 { get; }
        public ExprId A1 { get; }

        public Fixture()
        {
            Arena = new ExprArena(Levels);
            Tc = new TypeChecker(Env, Arena) { UseValueChecker = true };
            Tc.MotiveUniverse = Names.FromParts("motive_u");
            Prop = Arena.Sort(LevelArena.Zero);
            Type = Arena.Sort(Levels.Literal(1));
            A = Ax("A", Type);
            A0 = Ax("a0", A);
            A1 = Ax("a1", A);
        }

        public NameId N(string s) => Names.FromParts(s);
        public ExprId C(string s) => Arena.Const(N(s), ReadOnlySpan<LevelId>.Empty);
        public ExprId C(string s, params LevelId[] lvls) => Arena.Const(N(s), lvls);
        public ExprId V(uint i) => Arena.BVar(i);
        public ExprId Pi(ExprId d, ExprId b) => Arena.Forall(N("x"), d, b);
        public ExprId Lam(ExprId d, ExprId b) => Arena.Lam(N("x"), d, b);
        public ExprId Let(ExprId t, ExprId v, ExprId b) => Arena.Let(N("v"), t, v, b);
        public ExprId App(ExprId f, params ExprId[] args)
        {
            foreach (ExprId a in args) f = Arena.App(f, a);
            return f;
        }
        public ExprId Ax(string name, ExprId type, params NameId[] lparams)
        {
            Tc.AddDeclaration(ConstantKind.Axiom, N(name), lparams, type, null);
            return lparams.Length == 0 ? C(name) : Arena.Const(N(name), Array.ConvertAll(lparams, Levels.Param));
        }
        public void Ok(string name, ExprId type, ExprId val, params NameId[] lparams)
            => Tc.AddDeclaration(ConstantKind.Definition, N(name), lparams, type, val);
        public void Bad(string name, ExprId type, ExprId val, params NameId[] lparams)
            => Assert.Throws<TypeCheckException>(() => Tc.AddDeclaration(ConstantKind.Definition, N(name), lparams, type, val));
    }

    [Theory]
    [InlineData(1, false)]
    [InlineData(2, false)]
    [InlineData(3, false)]
    [InlineData(4, false)]
    [InlineData(5, false)]
    [InlineData(6, false)]
    [InlineData(7, false)]
    [InlineData(8, false)]
    [InlineData(10, false)]
    [InlineData(6, true)]
    [InlineData(10, true)]
    public void Unified_slot_plan_handles_AppConst_arities_1_through_10_and_rejects_mismatched_arg(int arity, bool wrong)
    {
        var f = new Fixture();
        NameId u = f.N("u");
        LevelId lu = f.Levels.Param(u);
        ExprId sortU = f.Arena.Sort(lu);

        // Polymorphic head P.{u} : Sort u -> ... (arity times) -> Type
        ExprId pTy = f.Type;
        for (int i = 0; i < arity; i++) pTy = f.Pi(f.A, pTy);
        f.Ax("P", pTy, u);
        ExprId pPoly = f.C("P", lu);
        ExprId pOne = f.C("P", f.Levels.Literal(1));

        // Monomorphic wrapper W : Type -> Type so return expr is compound (triggers TelePlan)
        ExprId w = f.Ax("W", f.Pi(f.Type, f.Type));
        ExprId g = f.Ax("g", f.Pi(f.A, f.A));

        // fn.{u} : (x0 : A) -> (x1 : A) -> W (P.{u} (g x0) x1 x0 ... )
        var args = new ExprId[arity];
        args[0] = f.App(g, f.V(1));
        for (int i = 1; i < arity; i++) args[i] = (i & 1) == 1 ? f.V(0) : f.V(1);
        ExprId retExpr = f.App(w, f.App(pPoly, args));
        f.Ax("mk", f.Pi(f.A, f.Pi(f.A, retExpr)), u);
        ExprId mkOne = f.C("mk", f.Levels.Literal(1));

        // Repeat 5 times so telescope return plan compiles and executes multiple times
        var expArgs = new ExprId[arity];
        expArgs[0] = f.App(g, f.A0);
        for (int i = 1; i < arity; i++) expArgs[i] = (i & 1) == 1 ? f.A1 : f.A0;
        if (wrong) expArgs[arity - 1] = (arity & 1) == 0 ? f.A0 : f.A1;
        ExprId expected = f.App(w, f.App(pOne, expArgs));
        ExprId call = f.App(mkOne, f.A0, f.A1);

        for (int r = 0; r < 5; r++)
        {
            if (wrong && r == 4)
                f.Bad("bad_" + arity + "_" + r, expected, call);
            else
                f.Ok("ok_" + arity + "_" + r, f.App(w, f.App(pOne, BuildGoodArgs(f, g, arity))), call);
        }

        static ExprId[] BuildGoodArgs(Fixture f, ExprId g, int arity)
        {
            var a = new ExprId[arity];
            a[0] = f.App(g, f.A0);
            for (int i = 1; i < arity; i++) a[i] = (i & 1) == 1 ? f.A1 : f.A0;
            return a;
        }
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void Heap_fallback_path_when_minRegs_plus_opCount_exceeds_32_preserves_exact_semantics(bool wrong)
    {
        var f = new Fixture();
        ExprId op = f.Ax("op", f.Pi(f.A, f.Pi(f.A, f.A)));
        ExprId tag = f.Ax("Tag", f.Pi(f.A, f.Type));

        // 12 binders + 26 distinct ops => minRegs + opCount = 38 > 32 => exercises ExecTelePlanHeap!
        ExprId term = f.V(11);
        for (int k = 0; k < 25; k++)
            term = f.App(op, term, f.V((uint)(k % 12)));
        ExprId retExpr = f.App(tag, term);
        ExprId ty = retExpr;
        for (int b = 0; b < 12; b++) ty = f.Pi(f.A, ty);
        ExprId mk = f.Ax("mkBig", ty);

        var callArgs = new ExprId[12];
        for (int b = 0; b < 12; b++) callArgs[b] = (b & 1) == 0 ? f.A0 : f.A1;
        ExprId expectedTerm = callArgs[0]; // V(11) is outermost binder = callArgs[0]
        for (int k = 0; k < 25; k++)
            expectedTerm = f.App(op, expectedTerm, callArgs[11 - (k % 12)]);
        ExprId expectedGood = f.App(tag, expectedTerm);

        ExprId call = f.App(mk, callArgs);
        for (int r = 0; r < 4; r++)
            f.Ok("big_ok_" + r, expectedGood, call);

        if (wrong)
        {
            // Flip one leaf in expected term: must reject
            ExprId badTerm = callArgs[1];
            for (int k = 0; k < 25; k++)
                badTerm = f.App(op, badTerm, callArgs[11 - (k % 12)]);
            f.Bad("big_bad", f.App(tag, badTerm), call);
        }
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void LetE_and_ForallConst_with_UnboundLocalSlot_and_SeenBloom_CSE_behave_soundly(bool wrong)
    {
        var f = new Fixture();
        ExprId pair = f.Ax("pair", f.Pi(f.A, f.Pi(f.A, f.A)));
        ExprId pred = f.Ax("Pred", f.Pi(f.A, f.Type));
        ExprId box = f.Ax("Box", f.Pi(f.Type, f.Type));

        // Return expr uses LetE + repeated CSE subterm + non-dependent ForallE (UnboundLocalSlot = 0x7F)
        // let v : A := pair x0 x1 in Box (Pred (pair v v) -> Pred (pair x0 x0))
        ExprId shared = f.App(pair, f.V(1), f.V(0)); // pair x0 x1 at shift=0
        ExprId underLet = f.App(box,
            f.Pi(
                f.App(pred, f.App(pair, f.V(0), f.V(0))),
                // Under non-dependent ForallE (shift=2): BVar(2) is x0, BVar(1) is v (shift differs from 0!)
                f.App(pred, f.App(pair, f.V(3), f.V(1)))));
        ExprId retExpr = f.Let(f.A, shared, underLet);
        ExprId mk = f.Ax("mkLet", f.Pi(f.A, f.Pi(f.A, retExpr)));

        ExprId vVal = f.App(pair, f.A0, f.A1);
        ExprId goodTy = f.App(box,
            f.Pi(
                f.App(pred, f.App(pair, vVal, vVal)),
                f.App(pred, f.App(pair, f.A0, vVal))));
        ExprId badTy = f.App(box,
            f.Pi(
                f.App(pred, f.App(pair, vVal, vVal)),
                f.App(pred, f.App(pair, f.A1, vVal))));

        ExprId call = f.App(mk, f.A0, f.A1);
        for (int r = 0; r < 5; r++)
            f.Ok("let_ok_" + r, goodTy, call);

        if (wrong)
            f.Bad("let_bad", badTy, call);
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void Recursive_AppVal1_inside_compiled_plan_and_TelescopeReturn_AppBVar1_2_work_and_reject_bad(bool wrong)
    {
        var f = new Fixture();
        ExprId wrap = f.Ax("Wrap", f.Pi(f.A, f.Type));
        ExprId h = f.Ax("h", f.Pi(f.A, f.A));

        // Return type: Wrap (f (h x)) where f : A -> A is BVar 1, x : A is BVar 0 -> compiles AppVal1 + AppConst1
        ExprId mkAppVal = f.Ax("mkAppVal",
            f.Pi(f.Pi(f.A, f.A), f.Pi(f.A, f.App(wrap, f.App(f.V(1), f.App(h, f.V(0)))))));
        ExprId idLam = f.Lam(f.A, f.V(0));
        ExprId constA1Lam = f.Lam(f.A, f.A1);

        // Execute repeatedly so plan compiles and runs both beta-reducing Lam and neutral head
        ExprId callId = f.App(mkAppVal, idLam, f.A0);
        for (int r = 0; r < 5; r++)
            f.Ok("av_id_" + r, f.App(wrap, f.App(h, f.A0)), callId);

        ExprId callConst = f.App(mkAppVal, constA1Lam, f.A0);
        f.Ok("av_const", f.App(wrap, f.A1), callConst);

        // RetTagAppBVar1 & RetTagAppBVar2 paths in EvalTelescopeReturnCompound
        ExprId mkBVar1 = f.Ax("mkBVar1", f.Pi(f.Pi(f.A, f.Type), f.Pi(f.A, f.App(f.V(1), f.V(0)))));
        ExprId pLam = f.Lam(f.A, f.App(wrap, f.V(0)));
        for (int r = 0; r < 4; r++)
            f.Ok("bv1_" + r, f.App(wrap, f.A0), f.App(mkBVar1, pLam, f.A0));

        ExprId mkBVar2 = f.Ax("mkBVar2", f.Pi(f.Pi(f.A, f.Pi(f.A, f.Type)), f.Pi(f.A, f.Pi(f.A, f.App(f.V(2), f.V(1), f.V(0))))));
        ExprId p2Lam = f.Lam(f.A, f.Lam(f.A, f.App(wrap, f.V(1))));
        for (int r = 0; r < 4; r++)
            f.Ok("bv2_" + r, f.App(wrap, f.A0), f.App(mkBVar2, p2Lam, f.A0, f.A1));

        if (wrong)
        {
            f.Bad("av_bad", f.App(wrap, f.A0), callConst);
            f.Bad("bv1_bad", f.App(wrap, f.A1), f.App(mkBVar1, pLam, f.A0));
            f.Bad("bv2_bad", f.App(wrap, f.A1), f.App(mkBVar2, p2Lam, f.A0, f.A1));
        }
    }
}
