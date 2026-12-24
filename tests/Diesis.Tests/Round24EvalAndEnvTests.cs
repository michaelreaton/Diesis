// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// Targeted regression and negative tests for Round 24 ordinary and reverse
/// evaluation and ValueStore environment lookup/agreement optimizations.
/// </summary>
public sealed class Round24EvalAndEnvTests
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
        public ExprId A2 { get; }
        public ExprId A3 { get; }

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
            A2 = Ax("a2", A);
            A3 = Ax("a3", A);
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
    [InlineData(9, false)]
    [InlineData(10, false)]
    [InlineData(5, true)]
    [InlineData(8, true)]
    [InlineData(10, true)]
    public void EvalNeutral_direct_dispatch_handles_mixed_args_across_arities_and_rejects_mismatch(int arity, bool mismatch)
    {
        var f = new Fixture();
        NameId u = f.N("u");
        LevelId lu = f.Levels.Param(u);
        ExprId g = f.Ax("g", f.Pi(f.A, f.A));
        ExprId pTy = f.Type;
        for (int i = 0; i < arity; i++) pTy = f.Pi(f.A, pTy);
        f.Ax("P", pTy, u);
        ExprId pPoly = f.C("P", lu);
        ExprId p1 = f.C("P", f.Levels.Literal(1));

        // Ordinary evaluation via beta-reducing a lambda whose body is P.{u} applied to
        // mixed BVar, App, Const, and LetE arguments.
        var bodyArgs = new ExprId[arity];
        var expectedArgs = new ExprId[arity];
        for (int i = 0; i < arity; i++)
        {
            switch (i % 4)
            {
                case 0:
                    bodyArgs[i] = f.V(1); // x0
                    expectedArgs[i] = f.A0;
                    break;
                case 1:
                    bodyArgs[i] = f.App(g, f.V(0)); // g x1
                    expectedArgs[i] = f.App(g, f.A1);
                    break;
                case 2:
                    bodyArgs[i] = f.A2; // Const
                    expectedArgs[i] = f.A2;
                    break;
                default:
                    bodyArgs[i] = f.Let(f.A, f.V(1), f.App(g, f.V(0))); // LetE -> g x0
                    expectedArgs[i] = f.App(g, f.A0);
                    break;
            }
        }

        ExprId fnBody = f.Lam(f.A, f.Lam(f.A, f.App(pPoly, bodyArgs)));
        f.Ok("mkN", f.Pi(f.A, f.Pi(f.A, f.Type)), fnBody, u);
        ExprId call = f.App(f.C("mkN", f.Levels.Literal(1)), f.A0, f.A1);

        if (mismatch)
            expectedArgs[arity - 1] = f.A3;

        ExprId witness = f.Ax("w", f.App(p1, expectedArgs));
        if (mismatch)
            f.Bad("bad_" + arity, call, witness);
        else
            f.Ok("ok_" + arity, call, witness);
    }

    [Fact]
    public void RevMemo_three_var_reuse_distinguishes_middle_variable_and_fourth_variable()
    {
        var f = new Fixture();
        ExprId h3 = f.Ax("h3", f.Pi(f.A, f.Pi(f.A, f.Pi(f.A, f.A))));
        ExprId h4 = f.Ax("h4", f.Pi(f.A, f.Pi(f.A, f.Pi(f.A, f.Pi(f.A, f.A)))));
        ExprId box = f.Ax("Box", f.Pi(f.A, f.Type));
        ExprId wrap = f.Ax("Wrap", f.Pi(f.Type, f.Type));

        // 3-variable reverse-evaluated return type: Wrap (Box (h3 x0 x1 x2))
        ExprId ret3 = f.App(wrap, f.App(box, f.App(h3, f.V(2), f.V(1), f.V(0))));
        ExprId mk3 = f.Ax("mk3", f.Pi(f.A, f.Pi(f.A, f.Pi(f.A, ret3))));

        // Call repeatedly so ProgramRev transitions through Seen1/Seen2/Plan and RevMemoSlot populates
        for (int i = 0; i < 4; i++)
        {
            f.Ok($"ok3_same_{i}",
                f.App(wrap, f.App(box, f.App(h3, f.A0, f.A1, f.A2))),
                f.App(mk3, f.A0, f.A1, f.A2));
        }

        // Change ONLY the middle argument (Mid): must not falsely hit RevMemoSlot!
        f.Ok("ok3_mid_changed",
            f.App(wrap, f.App(box, f.App(h3, f.A0, f.A3, f.A2))),
            f.App(mk3, f.A0, f.A3, f.A2));
        f.Bad("bad3_mid_mismatch",
            f.App(wrap, f.App(box, f.App(h3, f.A0, f.A1, f.A2))),
            f.App(mk3, f.A0, f.A3, f.A2));

        // 4-variable reverse-evaluated return type: must not alias on 3-var slot
        ExprId ret4 = f.App(wrap, f.App(box, f.App(h4, f.V(3), f.V(2), f.V(1), f.V(0))));
        ExprId mk4 = f.Ax("mk4", f.Pi(f.A, f.Pi(f.A, f.Pi(f.A, f.Pi(f.A, ret4)))));
        f.Ok("ok4_first",
            f.App(wrap, f.App(box, f.App(h4, f.A0, f.A1, f.A2, f.A3))),
            f.App(mk4, f.A0, f.A1, f.A2, f.A3));
        f.Bad("bad4_third_diff",
            f.App(wrap, f.App(box, f.App(h4, f.A0, f.A1, f.A2, f.A3))),
            f.App(mk4, f.A0, f.A1, f.A0, f.A3));
    }

    [Fact]
    public void EvalConstSlowAt_and_SubstituteList_handle_reordered_and_compound_universe_params()
    {
        var f = new Fixture();
        NameId u = f.N("u");
        NameId v = f.N("v");
        NameId w = f.N("w");
        LevelId lu = f.Levels.Param(u);
        LevelId lv = f.Levels.Param(v);
        LevelId lw = f.Levels.Param(w);
        LevelId l1 = f.Levels.Literal(1);
        LevelId l2 = f.Levels.Literal(2);
        LevelId l3 = f.Levels.Literal(3);

        // Multi-param constant Q.{u, v, w} : Type
        f.Ax("Q", f.Type, u, v, w);
        ExprId boxT = f.Ax("BoxT", f.Pi(f.Type, f.Type));

        // Function instantiating Q with reordered params (w, u, max(v, succ u))
        ExprId qSwapped = f.C("Q", lw, lu, f.Levels.Max(lv, f.Levels.Succ(lu)));
        ExprId mkQ = f.Ax("mkQ", f.Pi(f.A, f.App(boxT, qSwapped)), u, v, w);

        LevelId max2_2 = f.Levels.Max(l2, f.Levels.Succ(l1)); // normalizes to 2
        ExprId expectedOk = f.App(boxT, f.C("Q", l3, l1, max2_2));
        ExprId call = f.App(f.C("mkQ", l1, l2, l3), f.A0);
        f.Ok("ok_poly_const", expectedOk, call);

        // Negative: mismatched universe level in reordered parameter must be rejected
        ExprId expectedBad = f.App(boxT, f.C("Q", l2, l1, l2));
        f.Bad("bad_poly_const", expectedBad, call);
    }

    [Fact]
    public void EvalTelescopeReturnOther_and_EvalSingleBind_and_EvalForall_accept_valid_and_reject_invalid()
    {
        var f = new Fixture();
        ExprId idFn = f.Lam(f.A, f.V(0));
        ExprId constFn = f.Lam(f.A, f.A1);
        ExprId k2 = f.Lam(f.A, f.Lam(f.A, f.V(1)));
        ExprId p = f.Ax("P", f.Pi(f.A, f.Type));

        // RetTagAppBVar1: (f : A -> Type) -> (x : A) -> f x
        ExprId app1 = f.Ax("app1", f.Pi(f.Pi(f.A, f.Type), f.Pi(f.A, f.App(f.V(1), f.V(0)))));
        ExprId lamP = f.Lam(f.A, f.App(p, f.V(0)));
        f.Ok("ok_ret_bvar1", f.App(p, f.A0), f.App(app1, lamP, f.A0));
        f.Bad("bad_ret_bvar1", f.App(p, f.A1), f.App(app1, lamP, f.A0));

        // RetTagAppBVar2: (f : A -> A -> Type) -> (x y : A) -> f x y
        ExprId p2 = f.Ax("P2", f.Pi(f.A, f.Pi(f.A, f.Type)));
        ExprId app2 = f.Ax("app2", f.Pi(f.Pi(f.A, f.Pi(f.A, f.Type)), f.Pi(f.A, f.Pi(f.A, f.App(f.V(2), f.V(1), f.V(0))))));
        ExprId lamP2 = f.Lam(f.A, f.Lam(f.A, f.App(p2, f.V(1), f.V(0))));
        f.Ok("ok_ret_bvar2", f.App(p2, f.A0, f.A1), f.App(app2, lamP2, f.A0, f.A1));
        f.Bad("bad_ret_bvar2", f.App(p2, f.A1, f.A0), f.App(app2, lamP2, f.A0, f.A1));

        // Dependent Forall evaluation + single-bind reduction (with and without BVar(0) usage)
        ExprId depTy = f.Pi(f.A, f.App(p, f.V(0)));
        ExprId nonDepTy = f.Pi(f.A, f.App(p, f.App(idFn, f.A0)));
        ExprId depVal = f.Ax("depVal", depTy);
        ExprId nonDepVal = f.Ax("nonDepVal", nonDepTy);
        f.Ok("ok_single_bind_used", f.App(p, f.A0), f.App(depVal, f.App(idFn, f.A0)));
        f.Ok("ok_single_bind_unused", f.App(p, f.A1), f.App(depVal, f.App(constFn, f.A0)));
        f.Ok("ok_apply2", f.App(p, f.A0), f.App(depVal, f.App(k2, f.A0, f.A1)));
        f.Ok("ok_nondep", f.Pi(f.A, f.App(p, f.A0)), nonDepVal);
        f.Bad("bad_nondep", f.Pi(f.A, f.App(p, f.A1)), nonDepVal);
    }

    [Fact]
    public void ValueStore_altBuf_shortHop_SyncFlatEnv_and_EnvsAgreeOnSupport_behave_exact_including_loose_bounds()
    {
        var store = new ValueStore(initialCapacity: 64);
        var vals = new uint[16];
        for (int i = 0; i < vals.Length; i++)
            vals[i] = store.MkMVar((uint)(i + 1));

        // Build two distinct deep push chains of depth 10 so _flatEnvId and _altEnvId alternate
        uint envA = ValueStore.EmptyEnv;
        uint envB = ValueStore.EmptyEnv;
        for (int i = 0; i < 10; i++)
        {
            envA = store.EnvPush(envA, vals[i]);
            envB = store.EnvPush(envB, vals[i < 5 ? i : i + 5]);
        }

        // Force flat sync on envA, then switch to envB so envA moves to _altEnvId
        Assert.Equal(vals[0], store.EnvLookup(envA, 9));
        Assert.Equal(vals[0], store.EnvLookup(envB, 9));

        // Repeatedly alternate reads across envA (_altEnvId) and envB (_flatEnvId)
        for (uint idx = 0; idx < 10; idx++)
        {
            Assert.True(store.TryEnvLookup(envA, idx, out uint va));
            Assert.Equal(vals[9 - idx], va);
            Assert.Equal(vals[9 - idx], store.EnvLookup(envA, idx));

            Assert.True(store.TryEnvLookup(envB, idx, out uint vb));
            int orig = 9 - (int)idx;
            uint expB = vals[orig < 5 ? orig : orig + 5];
            Assert.Equal(expB, vb);
            Assert.Equal(expB, store.EnvLookup(envB, idx));
        }

        // O(1) push extension on top of _flatEnvId and _altEnvId
        uint envAExt = store.EnvPush(envA, vals[11]);
        uint envBExt = store.EnvPush(envB, vals[12]);
        Assert.Equal(vals[11], store.EnvLookup(envAExt, 0));
        Assert.Equal(vals[0], store.EnvLookup(envAExt, 10));
        Assert.Equal(vals[12], store.EnvLookup(envBExt, 0));
        Assert.Equal(vals[0], store.EnvLookup(envBExt, 10));

        // Negative: loose bound variable lookup returns false / throws TypeCheckException
        Assert.False(store.TryEnvLookup(envA, 10, out _));
        Assert.Throws<TypeCheckException>(() => store.EnvLookup(envA, 10));
        Assert.False(store.TryEnvLookup(ValueStore.EmptyEnv, 0, out _));
        Assert.Throws<TypeCheckException>(() => store.EnvLookup(ValueStore.EmptyEnv, 0));

        // Agreement on shared suffix (indices 5..9 agree, indices 0..4 differ)
        uint sharedMask = 0b11111_00000u;
        uint diffMask = 0b00000_00001u;
        Assert.True(store.EnvsAgreeOnSupport(envA, envB, sharedMask));
        Assert.False(store.EnvsAgreeOnSupport(envA, envB, diffMask));
        Assert.False(store.EnvsAgreeOnSupport(envA, envB, sharedMask | 0b00000_10000u));

        // Dense-frame vs dense-frame agreement and length mismatch negative case
        uint frame1 = store.EnvFrame(new[] { vals[0], vals[1], vals[2], vals[3] });
        uint frame2 = store.EnvFrame(new[] { vals[0], vals[9], vals[2], vals[3] });
        uint frameShort = store.EnvFrame(new[] { vals[0], vals[1] });
        Assert.True(store.EnvsAgreeOnSupport(frame1, frame2, 0b1101u));
        Assert.False(store.EnvsAgreeOnSupport(frame1, frame2, 0b0010u));
        Assert.False(store.EnvsAgreeOnSupport(frame1, frameShort, 0b0100u));

#if DIESIS_V5
        // TryEnvLookup2 and support comparisons with the operands reversed
        Assert.True(store.TryEnvLookup2(envA, 0, 9, out uint v0, out uint v9));
        Assert.Equal(vals[9], v0);
        Assert.Equal(vals[0], v9);
        Assert.False(store.TryEnvLookup2(envA, 0, 10, out _, out _));

        Assert.True(store.EnvsAgreeOnSupport(envB, envA, sharedMask));
        Assert.False(store.EnvsAgreeOnSupport(envB, envA, diffMask));
        Assert.True(store.EnvsAgreeOnSupport(frame2, frame1, 0b1101u));
        Assert.False(store.EnvsAgreeOnSupport(frame2, frame1, 0b0010u));
        Assert.False(store.EnvsAgreeOnSupport(frameShort, frame1, 0b0100u));
#endif
    }
}
