// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Numerics;
using Xunit;
using static Diesis.Tests.TermArrays;

namespace Diesis.Tests;

/// <summary>
/// Focused tests for Round 19 ValueStore lightweight interning, lazy non-graph open caches,
/// multi-branch non-materializing binder matching and recursive rigid-family conversion,
/// direct EvalRev definition unfolding and non-dependent arrow/let evaluation, rigid WHNF
/// fast-paths, PiCursor spine walking in CheckTermCore/InferRemaining/TypeOf/IsPropVal,
/// and support-aware ProjType/InferProj.
/// </summary>
public sealed class ValueStoreAndEvalShortcutTests
{
    private sealed class Fixture
    {
        public NameTable Names { get; } = new();
        public LevelArena Levels { get; } = new();
        public ExprArena Arena { get; }
        public Env Env { get; } = new();
        public TypeChecker Tc { get; }

        public ExprId Prop { get; }
        public ExprId Type0 { get; }
        public ExprId Type1 { get; }

        public Fixture()
        {
            Arena = new ExprArena(Levels);
            Tc = new TypeChecker(Env, Arena) { UseValueChecker = true };
            Tc.MotiveUniverse = Names.FromParts("motive_u");
            Prop = Arena.Sort(LevelArena.Zero);
            Type0 = Arena.Sort(Levels.Literal(1));
            Type1 = Arena.Sort(Levels.Literal(2));
        }

        public NameId N(string s) => Names.FromParts(s);
        public ExprId C(string s) => Arena.Const(N(s), ReadOnlySpan<LevelId>.Empty);
        public ExprId C(string s, params LevelId[] ls) => Arena.Const(N(s), ls);
        public ExprId V(uint idx) => Arena.BVar(idx);
        public ExprId Pi(ExprId dom, ExprId body) => Arena.Forall(N("x"), dom, body);
        public ExprId Lam(ExprId dom, ExprId body) => Arena.Lam(N("x"), dom, body);
        public ExprId Let(ExprId ty, ExprId val, ExprId body) => Arena.Let(N("l"), ty, val, body);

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

        public ExprId Def(string name, ExprId type, ExprId value, params NameId[] lparams)
        {
            Tc.AddDeclaration(ConstantKind.Definition, N(name), lparams, type, value);
            return lparams.Length == 0 ? C(name) : Arena.Const(N(name), Array.ConvertAll(lparams, Levels.Param));
        }

        public void Thm(string name, ExprId type, ExprId value, params NameId[] lparams)
            => Tc.AddDeclaration(ConstantKind.Theorem, N(name), lparams, type, value);
    }

    // ---- 1. ValueStore lightweight interning & lazy open caches ----------

    [Fact]
    public void InternSimple2_and_InternSimple3_preserve_identity_openness_and_collision_safety()
    {
        var store = new ValueStore();
        uint closedA = store.MkConstMono(new NameId(10));
        uint closedB = store.MkConstMono(new NameId(11));
        uint openA = store.MkMVar(1);

        // ForallConst (InternSimple2)
        uint fcClosed = store.MkForallConst(closedA, closedB);
        Assert.Equal(fcClosed, store.MkForallConst(closedA, closedB));
        Assert.False(store.IsOpen(fcClosed));
        Assert.NotEqual(fcClosed, store.MkForallConst(closedB, closedA));

        uint fcOpen1 = store.MkForallConst(openA, closedB);
        uint fcOpen2 = store.MkForallConst(closedA, openA);
        Assert.True(store.IsOpen(fcOpen1));
        Assert.True(store.IsOpen(fcOpen2));
        Assert.NotEqual(fcOpen1, fcOpen2);

        // Polymorphic NeuConst (InternSimple2)
        var levels = new LevelArena();
        uint l1 = store.InternLevelList([levels.Literal(1)]);
        uint l2 = store.InternLevelList([levels.Literal(2)]);
        uint poly1 = store.MkConst(new NameId(20), l1);
        uint poly2 = store.MkConst(new NameId(20), l2);
        Assert.Equal(poly1, store.MkConst(new NameId(20), l1));
        Assert.NotEqual(poly1, poly2);
        Assert.False(store.IsOpen(poly1));

        // NeuMVar (InternSimple2)
        uint mv1 = store.MkMVar(42);
        uint mv2 = store.MkMVar(43);
        Assert.Equal(mv1, store.MkMVar(42));
        Assert.NotEqual(mv1, mv2);
        Assert.True(store.IsOpen(mv1));

        // NeuProj (InternSimple3)
        uint projClosed = store.MkProj(new NameId(30), 2, closedA);
        uint projOpen = store.MkProj(new NameId(30), 2, openA);
        Assert.Equal(projClosed, store.MkProj(new NameId(30), 2, closedA));
        Assert.NotEqual(projClosed, store.MkProj(new NameId(30), 3, closedA));
        Assert.NotEqual(projClosed, store.MkProj(new NameId(31), 2, closedA));
        Assert.False(store.IsOpen(projClosed));
        Assert.True(store.IsOpen(projOpen));

        // Explicit 32-bit CRC32C collision on InternSimple2 (ForallConst):
        // Pick two distinct (a, b) pairs whose Crc32C(StartHash(kind, a), b) agree.
        for (ulong i = 0; i < 40_000; i++) store.MkNatSmall(i + 100);
        uint seed = unchecked((uint)ValKind.ForallConst * 0x9E3779B1u);
        uint a1 = 100, b1 = BitOperations.Crc32C(seed, a1);
        uint a2 = 101, b2 = BitOperations.Crc32C(seed, a2);
        // Since Crc32C(x, x) == Crc32C(0, 0), both (a1, b1) and (a2, b2) hash identically!
        Assert.Equal(
            BitOperations.Crc32C(BitOperations.Crc32C(seed, a1), b1),
            BitOperations.Crc32C(BitOperations.Crc32C(seed, a2), b2));
        if (b1 < (uint)store.ValueCount && b2 < (uint)store.ValueCount)
        {
            uint v1 = store.MkForallConst(a1, b1);
            uint v2 = store.MkForallConst(a2, b2);
            Assert.NotEqual(v1, v2);
            Assert.Equal(v1, store.MkForallConst(a1, b1));
            Assert.Equal(v2, store.MkForallConst(a2, b2));
        }

        // Compaction & session reset must not leak old ids.
        store.ResetForCompaction();
        uint afterCompact = store.MkForallConst(store.MkConstMono(new NameId(10)), store.MkConstMono(new NameId(11)));
        Assert.Equal(ValKind.ForallConst, store.Kind(afterCompact));
        store.ResetSession(maxRetainedValues: 4_096);
        uint afterReset = store.MkProj(new NameId(30), 2, store.MkConstMono(new NameId(10)));
        Assert.Equal(ValKind.NeuProj, store.Kind(afterReset));
    }

    [Fact]
    public void Lazy_non_graph_open_caches_miss_cleanly_before_first_put_and_reset_properly()
    {
        var store = new ValueStore();
        var expr = Nth(77);

        // Before any Put, lookups return false cleanly without allocating.
        Assert.False(store.TryGetEvalOpenCandidate(expr, 1, 0, out _, out _));
        Assert.False(store.TryGetInferCheckOpenCandidate(expr, 1, 0, out _));

        // First Put lazily initializes the backing tables and returns exact hits.
        store.PutEvalOpen(expr, 1, 0, 555);
        Assert.True(store.TryGetEvalOpenCandidate(expr, 1, 0, out uint evalVal, out uint candEnv));
        Assert.Equal(555u, evalVal);
        Assert.Equal(1u, candEnv);

        store.PutInferCheckOpen(expr, 2, 0, 777, maxConstOrder: 5, uparamSetId: 3);
        Assert.True(store.TryGetInferCheckOpenCandidate(expr, 2, 0, out ValueStore.InferCheckOpenSlot slot));
        Assert.Equal(777u, slot.TypeVal);
        Assert.Equal(5, slot.MaxConstOrder);
        Assert.Equal(3u, slot.UParamSetId);

        // Session reset expires entries.
        store.ResetSession();
        Assert.False(store.TryGetEvalOpenCandidate(expr, 1, 0, out _, out _));
        Assert.False(store.TryGetInferCheckOpenCandidate(expr, 2, 0, out _));
    }

    [Fact]
    public void ExtendApp1_and_ExtendApp2_share_tail_or_copy_and_preserve_canonical_identity()
    {
        var store = new ValueStore();
        uint f = store.MkConstMono(new NameId(5));
        uint a = store.MkNatSmall(1), b = store.MkNatSmall(2), c = store.MkNatSmall(3);
        uint open = store.MkMVar(9);

        uint p = store.MkApp1(f, a);
        int usedAfterP = store.SpinePoolCount;
        uint q = store.MkApp1(p, b);
        Assert.Equal(store.Nodes[p].B, store.Nodes[q].B);
        Assert.Equal(usedAfterP + 1, store.SpinePoolCount);
        Assert.Equal(q, store.MkApp2(f, a, b));

        // ExtendApp2 in-place tail sharing + openness propagation
        uint r = store.MkApp2(q, c, open);
        Assert.Equal(store.Nodes[q].B, store.Nodes[r].B);
        Assert.True(store.IsOpen(r));
        Assert.Equal(r, store.MkApp(f, [a, b, c, open]));

        // Second extension of older prefix copies without clobbering
        uint r2 = store.MkApp2(q, open, c);
        Assert.NotEqual(r, r2);
        Assert.NotEqual(store.Nodes[q].B, store.Nodes[r2].B);
        Assert.Equal(new[] { a, b, c, open }, store.SpinePool.AsSpan((int)store.Nodes[r].B, 4).ToArray());
        Assert.Equal(new[] { a, b, open, c }, store.SpinePool.AsSpan((int)store.Nodes[r2].B, 4).ToArray());
    }

    // ---- 2. Domains with several branches & recursive rigid-family conversion ----

    [Fact]
    public void Multi_branch_binder_matching_and_nested_rigid_family_conversion_accept_convertible_and_reject_mismatches()
    {
        var f = new Fixture();
        ExprId A = f.Ax("A", f.Type0);
        ExprId a0 = f.Ax("a0", A);
        ExprId a1 = f.Ax("a1", A);
        // Inductive Box (x y : Type) : Prop and Pair (x y : A) : Type0
        f.Tc.AddInductive(
            new InductiveDecl(f.N("Pair"), [], f.Pi(A, f.Pi(A, f.Type0)), 0, 2,
                [new ConstructorDecl(f.N("Pair.mk"), f.Pi(A, f.Pi(A, f.App(f.C("Pair"), f.V(1), f.V(0)))))]),
            f.N("Pair.rec"));
        f.Tc.AddInductive(
            new InductiveDecl(f.N("Box"), [], f.Pi(f.Type0, f.Pi(f.Type0, f.Prop)), 0, 2,
                [new ConstructorDecl(f.N("Box.mk"), f.Pi(f.Type0, f.Pi(f.Type0, f.App(f.C("Box"), f.V(1), f.V(0)))))]),
            f.N("Box.rec"));
        ExprId Box = f.C("Box");
        ExprId Pair = f.C("Pair");

        // Reducible wrapper idA (x : A) := x
        ExprId idA = f.Def("idA", f.Pi(A, A), f.Lam(A, f.V(0)));
        // Axiom taking Box (Pair x y) (Pair y x) and a shifted arrow (A -> Box (Pair x y) (Pair y x))
        ExprId consumer = f.Ax("consumer",
            f.Pi(A, f.Pi(A,
                f.Pi(f.App(Box, f.App(Pair, f.V(1), f.V(0)), f.App(Pair, f.V(0), f.V(1))),
                f.Pi(f.Pi(A, f.App(Box, f.App(Pair, f.V(3), f.V(2)), f.App(Pair, f.V(2), f.V(3)))), f.Prop)))));

        // Exact multi-branch + shifted arrow match (no EvalRev needed)
        ExprId mkBox = f.C("Box.mk");
        ExprId exact = f.App(consumer, a0, a1,
            f.App(mkBox, f.App(Pair, a0, a1), f.App(Pair, a1, a0)),
            f.Lam(A, f.App(mkBox, f.App(Pair, a0, a1), f.App(Pair, a1, a0))));
        f.Def("ok_exact", f.Prop, exact);

        // Convertible nested rigid-family argument: Pair (idA a0) a1 == Pair a0 a1
        ExprId conv = f.App(consumer, a0, a1,
            f.App(mkBox, f.App(Pair, f.App(idA, a0), a1), f.App(Pair, f.App(idA, a1), a0)),
            f.Lam(A, f.App(mkBox, f.App(Pair, f.App(idA, a0), a1), f.App(Pair, a1, a0))));
        f.Def("ok_conv", f.Prop, conv);

        // Mismatched nested argument must be rejected
        ExprId bad = f.App(consumer, a0, a1,
            f.App(mkBox, f.App(Pair, a1, a1), f.App(Pair, a1, a0)),
            f.Lam(A, f.App(mkBox, f.App(Pair, a0, a1), f.App(Pair, a1, a0))));
        Assert.Throws<TypeCheckException>(() => f.Def("bad_nested", f.Prop, bad));

        // Mismatched shifted arrow codomain must be rejected
        ExprId badArrow = f.App(consumer, a0, a1,
            f.App(mkBox, f.App(Pair, a0, a1), f.App(Pair, a1, a0)),
            f.Lam(A, f.App(mkBox, f.App(Pair, a1, a0), f.App(Pair, a1, a0))));
        Assert.Throws<TypeCheckException>(() => f.Def("bad_arrow", f.Prop, badArrow));
    }

    // ---- 3. ApplyMany / EvalSingleBind / EvalRev (ForallE, LetE, Lam) ----

    [Fact]
    public void Multi_arg_definitions_with_app_let_forall_and_lam_bodies_reduce_soundly()
    {
        var f = new Fixture();
        ExprId A = f.Ax("A", f.Type0);
        ExprId P = f.Ax("P", f.Pi(A, f.Pi(A, f.Prop)));
        ExprId g = f.Ax("g", f.Pi(A, f.Pi(A, A)));
        ExprId a0 = f.Ax("a0", A);
        ExprId a1 = f.Ax("a1", A);
        ExprId reflP = f.Ax("reflP", f.Pi(A, f.App(P, f.V(0), f.V(0))));

        // Definition with LetE + App body and unused parameter
        ExprId defLet = f.Def("defLet",
            f.Pi(A, f.Pi(A, f.Pi(A, A))),
            f.Lam(A, f.Lam(A, f.Lam(A,
                f.Let(A, f.App(g, f.V(2), f.V(0)), f.V(0))))));

        // Definition with non-dependent compound-codomain ForallE body:
        // defArrow x y := P x y -> P (g x y) (g x y)
        ExprId defArrow = f.Def("defArrow",
            f.Pi(A, f.Pi(A, f.Prop)),
            f.Lam(A, f.Lam(A,
                f.Pi(f.App(P, f.V(1), f.V(0)),
                    f.App(P, f.App(g, f.V(2), f.V(1)), f.App(g, f.V(2), f.V(1)))))));

        // Definition returning a Lam (triggers EvalRev Lam branch in ApplyMany)
        ExprId defLam = f.Def("defLam",
            f.Pi(A, f.Pi(A, f.Pi(A, A))),
            f.Lam(A, f.Lam(A, f.Lam(A, f.App(g, f.V(2), f.V(0))))));

        // Verify defLet a0 a1 a1 == g a0 a1 by checking proof of P (defLet a0 a1 a1) (g a0 a1)
        f.Thm("thm_let",
            f.App(P, f.App(defLet, a0, a1, a1), f.App(g, a0, a1)),
            f.App(reflP, f.App(g, a0, a1)));

        // Verify defArrow reduces to P a0 a1 -> P (g a0 a1) (g a0 a1)
        f.Thm("thm_arrow",
            f.App(defArrow, a0, a1),
            f.Lam(f.App(P, a0, a1), f.App(reflP, f.App(g, a0, a1))));

        // Verify partial application of defLam followed by final arg
        f.Thm("thm_lam",
            f.App(P, f.App(f.App(defLam, a0, a1), a1), f.App(g, a0, a1)),
            f.App(reflP, f.App(g, a0, a1)));

        // Wrong equality must still be rejected
        Assert.Throws<TypeCheckException>(() =>
            f.Thm("bad_let",
                f.App(P, f.App(defLet, a0, a1, a1), f.App(g, a1, a0)),
                f.App(reflP, f.App(g, a0, a1))));

        // Sibling LetE expressions inside a single EvalRev must NOT alias in _revMemo!
        // defSiblingLet x y := g (let l := x in g l l) (let l := y in g l l)
        ExprId defSiblingLet = f.Def("defSiblingLet",
            f.Pi(A, f.Pi(A, A)),
            f.Lam(A, f.Lam(A,
                f.App(g,
                    f.Let(A, f.V(1), f.App(g, f.V(0), f.V(0))),
                    f.Let(A, f.V(0), f.App(g, f.V(0), f.V(0)))))));
        f.Thm("sibling_let_ok",
            f.App(P, f.App(defSiblingLet, a0, a1), f.App(g, f.App(g, a0, a0), f.App(g, a1, a1))),
            f.App(reflP, f.App(g, f.App(g, a0, a0), f.App(g, a1, a1))));
        Assert.Throws<TypeCheckException>(() =>
            f.Thm("sibling_let_no_alias",
                f.App(P, f.App(defSiblingLet, a0, a1), f.App(g, f.App(g, a0, a0), f.App(g, a0, a0))),
                f.App(reflP, f.App(g, f.App(g, a0, a0), f.App(g, a0, a0)))));

        // Nested non-dependent ForallE inside EvalRev must not alias shifted BVars in _revMemo
        // defNestedArrow x y := (P x y -> P x y) -> (P y x -> P y x)
        ExprId defNestedArrow = f.Def("defNestedArrow",
            f.Pi(A, f.Pi(A, f.Prop)),
            f.Lam(A, f.Lam(A,
                f.Pi(
                    f.Pi(f.App(P, f.V(1), f.V(0)), f.App(P, f.V(2), f.V(1))),
                    f.Pi(f.App(P, f.V(1), f.V(2)), f.App(P, f.V(2), f.V(3)))))));
        f.Thm("nested_arrow_ok",
            f.App(defNestedArrow, a0, a1),
            f.Lam(f.Pi(f.App(P, a0, a1), f.App(P, a0, a1)),
                f.Lam(f.App(P, a1, a0), f.V(0))));
        Assert.Throws<TypeCheckException>(() =>
            f.Thm("nested_arrow_no_alias",
                f.App(defNestedArrow, a0, a1),
                f.Lam(f.Pi(f.App(P, a0, a1), f.App(P, a0, a1)),
                    f.Lam(f.App(P, a0, a1), f.V(0)))));
    }

    // ---- 4. ReduceValue rigid fast-path (including Nat.succ!) ------------

    [Fact]
    public void Rigid_whnf_fast_path_preserves_Nat_succ_reduction_and_definition_unfolding()
    {
        var f = new Fixture();
        var b = TestBuiltins.Reserve(f.Names, f.Arena, f.Tc).AddNat();
        ExprId Nat = b.Nat;
        ExprId succ = f.Arena.Const(b.Names.NatSucc, []);
        ExprId zero = f.Arena.Const(b.Names.NatZero, []);
        ExprId P = f.Ax("P", f.Pi(Nat, f.Pi(Nat, f.Prop)));
        ExprId reflP = f.Ax("reflP", f.Pi(Nat, f.App(P, f.V(0), f.V(0))));

        // Nat.succ (Nat.succ Nat.zero) must still reduce to literal 2
        ExprId twoLit = f.Arena.NatLit(2);
        ExprId twoSucc = f.App(succ, f.App(succ, zero));
        f.Thm("succ_equals_lit",
            f.App(P, twoSucc, twoLit),
            f.App(reflP, twoLit));

        // Nat.succ 2 must NOT equal 2
        Assert.Throws<TypeCheckException>(() =>
            f.Thm("succ_ne_lit",
                f.App(P, f.App(succ, twoLit), twoLit),
                f.App(reflP, twoLit)));
    }

    // ---- 5. CheckTermCore / InferRemaining / TypeOf / IsPropVal PiCursor ----

    [Fact]
    public void PiCursor_in_CheckTerm_InferRemaining_TypeOf_and_IsPropVal_checks_all_binders_and_rejects_errors()
    {
        var f = new Fixture();
        ExprId A = f.Ax("A", f.Type0);
        ExprId B = f.Ax("B", f.Type0);
        ExprId a0 = f.Ax("a0", A);
        ExprId b0 = f.Ax("b0", B);
        ExprId Dep = f.Ax("Dep", f.Pi(A, f.Pi(A, f.Prop)));
        ExprId depIntro = f.Ax("depIntro", f.Pi(A, f.App(Dep, f.V(0), f.V(0))));
        ExprId idT = f.Def("idT", f.Pi(f.Type0, f.Type0), f.Lam(f.Type0, f.V(0)));

        // Nested dependent Lam checked via CheckTermCore PiCursor against nested Forall
        // (with convertible domain `idT A` vs `A` on binder 2)
        ExprId expectPi = f.Pi(A, f.Pi(A, f.Pi(f.App(Dep, f.V(1), f.V(0)), f.App(Dep, f.V(2), f.V(1)))));
        ExprId okLam = f.Lam(A, f.Lam(f.App(idT, A), f.Lam(f.App(Dep, f.V(1), f.V(0)), f.V(0))));
        f.Thm("checkterm_nested_ok", expectPi, okLam);

        // Domain mismatch on inner binder must still be rejected
        ExprId badDomLam = f.Lam(A, f.Lam(B, f.Lam(f.App(Dep, f.V(1), f.V(1)), f.V(0))));
        Assert.Throws<TypeCheckException>(() => f.Thm("checkterm_bad_dom", expectPi, badDomLam));

        // Unused LetE in CheckTermCore must STILL check its value's type!
        ExprId badUnusedLet = f.Let(A, b0, a0);
        Assert.Throws<TypeCheckException>(() => f.Def("checkterm_bad_let", A, badUnusedLet));
        ExprId okUnusedLet = f.Let(B, b0, a0);
        f.Def("checkterm_ok_let", A, okUnusedLet);

        // InferRemaining PiCursor: apply a local function `h` to 3 dependent arguments
        ExprId hType = f.Pi(f.Type0, f.Pi(f.V(0), f.Pi(f.V(1), f.Prop)));
        ExprId applyLocal = f.Lam(hType, f.App(f.V(0), A, a0, a0));
        f.Def("inferrem_local_ok", f.Pi(hType, f.Prop), applyLocal);

        // Wrong 3rd argument type to local function must be rejected
        ExprId badApplyLocal = f.Lam(hType, f.App(f.V(0), A, a0, b0));
        Assert.Throws<TypeCheckException>(() => f.Def("inferrem_local_bad", f.Pi(hType, f.Prop), badApplyLocal));

        // Proof irrelevance via IsPropVal PiCursor on multi-binder dependent Prop type
        ExprId EqPi = f.Ax("EqPi", f.Pi(expectPi, f.Pi(expectPi, f.Prop)));
        ExprId reflEqPi = f.Ax("reflEqPi", f.Pi(expectPi, f.App(EqPi, f.V(0), f.V(0))));
        ExprId p1 = f.Ax("p1", expectPi);
        ExprId p2 = f.Ax("p2", expectPi);
        f.Thm("isprop_multi_pi_irrel", f.App(EqPi, p1, p2), f.App(reflEqPi, p1));

        // Unused domains MUST STILL be type-checked as Sorts in InferForall, InferLam, and CheckTermCore!
        // `a0 : A` is NOT a Sort, so `(x : a0) -> Prop` and `fun (_ : a0) => a0` must be rejected.
        Assert.Throws<TypeCheckException>(() =>
            f.Ax("bad_unused_forall_dom", f.Pi(a0, f.Prop)));
        Assert.Throws<TypeCheckException>(() =>
            f.Ax("bad_unused_nested_forall_dom", f.Pi(A, f.Pi(a0, f.Prop))));
        Assert.Throws<TypeCheckException>(() =>
            f.Def("bad_unused_lam_dom", f.Pi(A, A), f.Lam(a0, a0)));
        Assert.Throws<TypeCheckException>(() =>
            f.Def("bad_unused_infer_lam", f.Type0, f.App(f.Lam(a0, a0), a0)));
    }

    // ---- 6. Support-aware ProjType & InferProj ---------------------------

    [Fact]
    public void Support_aware_ProjType_handles_dependent_and_independent_fields_and_rejects_invalid_projections()
    {
        var f = new Fixture();
        ExprId A = f.Ax("A", f.Type0);
        ExprId P = f.Ax("P", f.Pi(A, f.Type0));
        ExprId Q = f.Ax("Q", f.Pi(A, f.Pi(A, f.Type0)));

        // Structure S0 (0 params, 4 dependent/independent fields):
        //   f0 : A
        //   f1 : P f0          (depends on f0; NOT used by f2 or f3)
        //   f2 : A             (independent)
        //   f3 : Q f0 f2       (depends on f0 and f2, skips f1!)
        ExprId s0Type = f.Type0;
        ExprId ctor0Type =
            f.Pi(A, // f0 : A
            f.Pi(f.App(P, f.V(0)), // f1 : P f0
            f.Pi(A, // f2 : A
            f.Pi(f.App(Q, f.V(2), f.V(0)), // f3 : Q f0 f2
                f.C("S0")))));
        f.Tc.AddInductive(
            new InductiveDecl(f.N("S0"), [], s0Type, 0, 0,
                [new ConstructorDecl(f.N("S0.mk"), ctor0Type)]),
            f.N("S0.rec"));

        ExprId S0 = f.C("S0");
        ExprId s = f.Ax("s", S0);

        // Field 0 (skips Eval(target) in InferProj)
        f.Def("proj0", A, f.Arena.Proj(f.N("S0"), 0, s));
        // Field 1: type is P (S0.0 s)
        f.Def("proj1", f.App(P, f.Arena.Proj(f.N("S0"), 0, s)), f.Arena.Proj(f.N("S0"), 1, s));
        // Field 2: type is A (independent of f0, f1)
        f.Def("proj2", A, f.Arena.Proj(f.N("S0"), 2, s));
        // Field 3: type is Q (S0.0 s) (S0.2 s) (depends on f0 and f2, skips f1)
        f.Def("proj3",
            f.App(Q, f.Arena.Proj(f.N("S0"), 0, s), f.Arena.Proj(f.N("S0"), 2, s)),
            f.Arena.Proj(f.N("S0"), 3, s));

        // Parameterized structure SP (1 param α : Type, 2 fields: f0 : α, f1 : α -> α)
        ExprId spType = f.Pi(f.Type0, f.Type0);
        ExprId ctorPType = f.Pi(f.Type0,
            f.Pi(f.V(0),
            f.Pi(f.Pi(f.V(1), f.V(2)),
                f.App(f.C("SP"), f.V(2)))));
        f.Tc.AddInductive(
            new InductiveDecl(f.N("SP"), [], spType, 1, 0,
                [new ConstructorDecl(f.N("SP.mk"), ctorPType)]),
            f.N("SP.rec"));
        ExprId sp = f.Ax("sp", f.App(f.C("SP"), A));
        f.Def("proj_param_0", A, f.Arena.Proj(f.N("SP"), 0, sp));
        f.Def("proj_param_1", f.Pi(A, A), f.Arena.Proj(f.N("SP"), 1, sp));

        // Out-of-bounds field index must throw
        Assert.Throws<TypeCheckException>(() =>
            f.Def("proj_oob", A, f.Arena.Proj(f.N("S0"), 4, s)));

        // Prop structure with a data field must still forbid projecting the data field!
        f.Tc.AddInductive(
            new InductiveDecl(f.N("TruncA"), [], f.Prop, 0, 0,
                [new ConstructorDecl(f.N("TruncA.mk"), f.Pi(A, f.C("TruncA")))]),
            f.N("TruncA.rec"));
        ExprId t = f.Ax("t", f.C("TruncA"));
        Assert.Throws<TypeCheckException>(() =>
            f.Def("proj_prop_data", A, f.Arena.Proj(f.N("TruncA"), 0, t)));
    }
}
