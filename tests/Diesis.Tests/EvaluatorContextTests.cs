// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

#if DIESIS_V5
using System;
using System.Threading;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// Regression tests for V5 evaluator context shortcuts: repeated closed-prefix
/// reuse, direct single- and multi-binder body evaluation, reverse evaluation
/// of function/product shapes, fast environment lookups and stack checks.
/// </summary>
public sealed class EvaluatorContextTests
{
    private sealed class Fixture
    {
        public NameTable Names { get; } = new();
        public LevelArena Levels { get; } = new();
        public ExprArena Arena { get; }
        public Env Env { get; } = new();
        public TypeChecker Tc { get; }

        public Fixture()
        {
            Arena = new ExprArena(Levels);
            Tc = new TypeChecker(Env, Arena) { UseValueChecker = true };
        }

        public ExprId Prop => Arena.Sort(LevelArena.Zero);
        public ExprId Type0 => Arena.Sort(Levels.Literal(1));
        public NameId N(string s) => Names.FromParts(s);
        public ExprId C(string s, params LevelId[] us) => Arena.Const(N(s), us);
        public ExprId Arrow(ExprId a, ExprId b) => Arena.Forall(N("_"), a, b);
        public ExprId Apps(ExprId fn, params ExprId[] args)
        {
            ExprId cur = fn;
            for (int i = 0; i < args.Length; i++) cur = Arena.App(cur, args[i]);
            return cur;
        }

        public ExprId Axiom(string name, ExprId type, params NameId[] lps)
        {
            NameId n = N(name);
            Tc.AddDeclaration(ConstantKind.Axiom, n, lps, type, null);
            return Arena.Const(n, ReadOnlySpan<LevelId>.Empty);
        }

        public void Def(string name, ExprId type, ExprId value, params NameId[] lps)
            => Tc.AddDeclaration(ConstantKind.Definition, N(name), lps, type, value);

        public void Thm(string name, ExprId type, ExprId value, params NameId[] lps)
            => Tc.AddDeclaration(ConstantKind.Theorem, N(name), lps, type, value);
    }

    [Fact]
    public void Repeated_closed_prefixes_preserve_arguments_across_tail_arities()
    {
        var f = new Fixture();
        ExprId t = f.Axiom("T", f.Type0);
        ExprId c0 = f.Axiom("c0", t);
        ExprId c1 = f.Axiom("c1", t);
        ExprId c2 = f.Axiom("c2", t);
        ExprId c3 = f.Axiom("c3", t);

        // Arity 3 (2 closed + 1 open), arity 6 (4 closed + 2 open), arity 5 (2 closed + 3 open).
        ExprId op3Type = f.Arrow(t, f.Arrow(t, f.Arrow(t, f.Prop)));
        ExprId op3 = f.Axiom("op3", op3Type);
        ExprId op6Type = f.Arrow(t, f.Arrow(t, f.Arrow(t, f.Arrow(t, f.Arrow(t, f.Arrow(t, f.Prop))))));
        ExprId op6 = f.Axiom("op6", op6Type);
        ExprId op5Type = f.Arrow(t, f.Arrow(t, f.Arrow(t, f.Arrow(t, f.Arrow(t, f.Prop)))));
        ExprId op5 = f.Axiom("op5", op5Type);

        // Repeat each closed prefix 3+ times to trigger both 1st sighting, 2nd sighting and cached reuse.
        ExprId p3 = f.Apps(op3, c0, c1);
        ExprId p6 = f.Apps(op6, c0, c1, c2, c3);
        ExprId p5 = f.Apps(op5, c0, c1);

        NameId x = f.N("x"), y = f.N("y"), z = f.N("z"), h = f.N("h");
        for (int i = 0; i < 4; i++)
        {
            ExprId thm3Ty = f.Arena.Forall(x, t, f.Arrow(f.Apps(p3, f.Arena.BVar(0)), f.Apps(p3, f.Arena.BVar(1))));
            ExprId thm3Val = f.Arena.Lam(x, t, f.Arena.Lam(h, f.Apps(p3, f.Arena.BVar(0)), f.Arena.BVar(0)));
            f.Thm($"ok3_{i}", thm3Ty, thm3Val);

            ExprId thm6Ty = f.Arena.Forall(x, t, f.Arena.Forall(y, t,
                f.Arrow(f.Apps(p6, f.Arena.BVar(1), f.Arena.BVar(0)), f.Apps(p6, f.Arena.BVar(2), f.Arena.BVar(1)))));
            ExprId thm6Val = f.Arena.Lam(x, t, f.Arena.Lam(y, t,
                f.Arena.Lam(h, f.Apps(p6, f.Arena.BVar(1), f.Arena.BVar(0)), f.Arena.BVar(0))));
            f.Thm($"ok6_{i}", thm6Ty, thm6Val);

            ExprId thm5Ty = f.Arena.Forall(x, t, f.Arena.Forall(y, t, f.Arena.Forall(z, t,
                f.Arrow(f.Apps(p5, f.Arena.BVar(2), f.Arena.BVar(1), f.Arena.BVar(0)),
                    f.Apps(p5, f.Arena.BVar(3), f.Arena.BVar(2), f.Arena.BVar(1))))));
            ExprId thm5Val = f.Arena.Lam(x, t, f.Arena.Lam(y, t, f.Arena.Lam(z, t,
                f.Arena.Lam(h, f.Apps(p5, f.Arena.BVar(2), f.Arena.BVar(1), f.Arena.BVar(0)), f.Arena.BVar(0)))));
            f.Thm($"ok5_{i}", thm5Ty, thm5Val);
        }

        // Swapped arguments after the same cached closed prefix must be rejected.
        ExprId bad6Ty = f.Arena.Forall(x, t, f.Arena.Forall(y, t,
            f.Arrow(f.Apps(p6, f.Arena.BVar(1), f.Arena.BVar(0)), f.Apps(p6, f.Arena.BVar(1), f.Arena.BVar(2)))));
        ExprId bad6Val = f.Arena.Lam(x, t, f.Arena.Lam(y, t,
            f.Arena.Lam(h, f.Apps(p6, f.Arena.BVar(1), f.Arena.BVar(0)), f.Arena.BVar(0))));
        Assert.Throws<TypeCheckException>(() => f.Thm("bad6", bad6Ty, bad6Val));

        ExprId bad5Ty = f.Arena.Forall(x, t, f.Arena.Forall(y, t, f.Arena.Forall(z, t,
            f.Arrow(f.Apps(p5, f.Arena.BVar(2), f.Arena.BVar(1), f.Arena.BVar(0)),
                f.Apps(p5, f.Arena.BVar(3), f.Arena.BVar(1), f.Arena.BVar(2))))));
        ExprId bad5Val = f.Arena.Lam(x, t, f.Arena.Lam(y, t, f.Arena.Lam(z, t,
            f.Arena.Lam(h, f.Apps(p5, f.Arena.BVar(2), f.Arena.BVar(1), f.Arena.BVar(0)), f.Arena.BVar(0)))));
        Assert.Throws<TypeCheckException>(() => f.Thm("bad5", bad5Ty, bad5Val));
    }

    [Fact]
    public void Polymorphic_closed_prefix_separates_universe_instances()
    {
        var f = new Fixture();
        NameId u = f.N("u");
        LevelId lu = f.Levels.Param(u);
        ExprId sortU = f.Arena.Sort(lu);
        ExprId sortU1 = f.Arena.Sort(f.Levels.Succ(lu));
        ExprId t = f.Axiom("T", f.Type0);
        ExprId a0 = f.Axiom("a0", t);
        ExprId a1 = f.Axiom("a1", t);

        // poly.{u} : Sort (u+1) → T → T → T → Prop
        ExprId polyTy = f.Arrow(sortU1, f.Arrow(t, f.Arrow(t, f.Arrow(t, f.Prop))));
        f.Axiom("poly", polyTy, u);

        // Two distinct universe instantiations sharing the same prefix syntax under u.
        ExprId useTy = f.Arena.Forall(f.N("x"), t,
            f.Apps(f.C("poly", lu), sortU, a0, a1, f.Arena.BVar(0)));
        f.Axiom("mk", useTy, u);

        // Instantiate at u = 0 and u = 1 repeatedly.
        LevelId l0 = LevelArena.Zero;
        LevelId l1 = f.Levels.Literal(1);
        ExprId p1 = f.Apps(f.C("poly", l0), f.Prop, a0, a1);
        ExprId p2 = f.Apps(f.C("poly", l1), f.Type0, a0, a1);

        for (int i = 0; i < 3; i++)
        {
            f.Thm($"okU0_{i}",
                f.Arena.Forall(f.N("x"), t, f.Apps(p1, f.Arena.BVar(0))),
                f.Arena.Lam(f.N("x"), t, f.Arena.App(f.C("mk", l0), f.Arena.BVar(0))));
            f.Thm($"okU1_{i}",
                f.Arena.Forall(f.N("x"), t, f.Apps(p2, f.Arena.BVar(0))),
                f.Arena.Lam(f.N("x"), t, f.Arena.App(f.C("mk", l1), f.Arena.BVar(0))));
        }

        // Cross-universe confusion must fail.
        Assert.Throws<TypeCheckException>(() => f.Thm("badU",
            f.Arena.Forall(f.N("x"), t, f.Apps(p2, f.Arena.BVar(0))),
            f.Arena.Lam(f.N("x"), t, f.Arena.App(f.C("mk", l0), f.Arena.BVar(0)))));
    }

    [Fact]
    public void ApplyMany_and_Apply1_direct_bodies_match_semantics_and_reject_mismatches()
    {
        var f = new Fixture();
        ExprId t = f.Axiom("T", f.Type0);
        ExprId a = f.Axiom("a", t);
        ExprId b = f.Axiom("b", t);
        ExprId c = f.Axiom("c", t);
        ExprId g = f.Axiom("g", f.Arrow(t, f.Arrow(t, t)));
        NameId x = f.N("x"), y = f.N("y"), z = f.N("z");

        // Multi-arg BVar body: pick2 x y z := y
        f.Def("pick2", f.Arrow(t, f.Arrow(t, f.Arrow(t, t))),
            f.Arena.Lam(x, t, f.Arena.Lam(y, t, f.Arena.Lam(z, t, f.Arena.BVar(1)))));
        // Multi-arg closed body: alwaysC x y := c
        f.Def("alwaysC", f.Arrow(t, f.Arrow(t, t)),
            f.Arena.Lam(x, t, f.Arena.Lam(y, t, c)));
        // Multi-arg ApplicationCode body with permuted args: flipG x y z := g z x
        f.Def("flipG", f.Arrow(t, f.Arrow(t, f.Arrow(t, t))),
            f.Arena.Lam(x, t, f.Arena.Lam(y, t, f.Arena.Lam(z, t, f.Apps(g, f.Arena.BVar(0), f.Arena.BVar(2))))));
        // Single-arg BVar(0) and ApplicationCode: idT x := x, dupG x := g x x
        f.Def("idT", f.Arrow(t, t), f.Arena.Lam(x, t, f.Arena.BVar(0)));
        f.Def("dupG", f.Arrow(t, t), f.Arena.Lam(x, t, f.Apps(g, f.Arena.BVar(0), f.Arena.BVar(0))));

        Assert.True(f.Tc.IsDefEq(f.Apps(f.C("pick2"), a, b, c), b));
        Assert.False(f.Tc.IsDefEq(f.Apps(f.C("pick2"), a, b, c), a));
        Assert.False(f.Tc.IsDefEq(f.Apps(f.C("pick2"), a, b, c), c));

        Assert.True(f.Tc.IsDefEq(f.Apps(f.C("alwaysC"), a, b), c));
        Assert.False(f.Tc.IsDefEq(f.Apps(f.C("alwaysC"), a, b), a));

        Assert.True(f.Tc.IsDefEq(f.Apps(f.C("flipG"), a, b, c), f.Apps(g, c, a)));
        Assert.False(f.Tc.IsDefEq(f.Apps(f.C("flipG"), a, b, c), f.Apps(g, a, c)));
        Assert.False(f.Tc.IsDefEq(f.Apps(f.C("flipG"), a, b, c), f.Apps(g, c, b)));

        Assert.True(f.Tc.IsDefEq(f.Arena.App(f.C("idT"), a), a));
        Assert.False(f.Tc.IsDefEq(f.Arena.App(f.C("idT"), a), b));

        Assert.True(f.Tc.IsDefEq(f.Arena.App(f.C("dupG"), a), f.Apps(g, a, a)));
        Assert.False(f.Tc.IsDefEq(f.Arena.App(f.C("dupG"), a), f.Apps(g, a, b)));

        // Captured single-arg lambda returning outer BVar(1): (fun x => (fun _ => x) b) a == a
        ExprId innerConst = f.Arena.Lam(x, t, f.Arena.App(f.Arena.Lam(y, t, f.Arena.BVar(1)), b));
        Assert.True(f.Tc.IsDefEq(f.Arena.App(innerConst, a), a));
        Assert.False(f.Tc.IsDefEq(f.Arena.App(innerConst, a), b));
    }

    [Fact]
    public void Partial_applications_in_EvalRev_handle_arrows_dependent_pis_and_lambdas()
    {
        var f = new Fixture();
        NameId aN = f.N("A"), bN = f.N("B"), x = f.N("x"), y = f.N("y");
        ExprId t = f.Axiom("T", f.Type0);
        ExprId u = f.Axiom("U", f.Type0);
        ExprId p = f.Axiom("P", f.Arrow(t, f.Arrow(t, f.Prop)));

        // Partial application returning non-dependent arrow A -> B (body is BVar(1)).
        ExprId arrMaker = f.Axiom("arrMaker",
            f.Arena.Forall(aN, f.Type0, f.Arena.Forall(bN, f.Type0,
                f.Arrow(f.Arena.BVar(1), f.Arena.BVar(1)))));
        ExprId partialArr = f.Apps(arrMaker, t, u);
        Assert.True(f.Tc.IsDefEq(f.Tc.Infer(partialArr), f.Arrow(t, u)));
        Assert.False(f.Tc.IsDefEq(f.Tc.Infer(partialArr), f.Arrow(u, t)));

        // Partial application returning dependent Pi: (x : T) -> (y : T) -> P x y
        ExprId depMaker = f.Axiom("depMaker",
            f.Arena.Forall(x, t, f.Arena.Forall(y, t, f.Apps(p, f.Arena.BVar(1), f.Arena.BVar(0)))));
        ExprId t0 = f.Axiom("t0", t);
        ExprId t1 = f.Axiom("t1", t);
        ExprId partialDep = f.Arena.App(depMaker, t0);
        ExprId expectedDep = f.Arena.Forall(y, t, f.Apps(p, t0, f.Arena.BVar(0)));
        ExprId wrongDep = f.Arena.Forall(y, t, f.Apps(p, t1, f.Arena.BVar(0)));
        Assert.True(f.Tc.IsDefEq(f.Tc.Infer(partialDep), expectedDep));
        Assert.False(f.Tc.IsDefEq(f.Tc.Infer(partialDep), wrongDep));
    }

    [Fact]
    public void Environment_fast_paths_handle_bvar1_dense_frames_and_identity_projection()
    {
        var store = new ValueStore();
        uint v0 = store.MkNatSmall(10);
        uint v1 = store.MkNatSmall(20);
        uint v2 = store.MkNatSmall(30);

        // Push over push: bvar 0 = v2, bvar 1 = v1, bvar 2 = v0.
        uint pushChain = store.EnvPush(store.EnvPush(store.EnvPush(ValueStore.EmptyEnv, v0), v1), v2);
        Assert.Equal(v2, store.EnvLookup(pushChain, 0));
        Assert.Equal(v1, store.EnvLookup(pushChain, 1));
        Assert.Equal(v0, store.EnvLookup(pushChain, 2));
        Assert.True(store.TryEnvLookup(pushChain, 1, out uint got1));
        Assert.Equal(v1, got1);

        // Push over empty env: bvar 1 must fail cleanly.
        uint singlePush = store.EnvPush(ValueStore.EmptyEnv, v0);
        Assert.False(store.TryEnvLookup(singlePush, 1, out _));
        Assert.Throws<TypeCheckException>(() => store.EnvLookup(singlePush, 1));

        // Push over dense frame: bvar 1 reads frame slot 0.
        uint dense = store.EnvFrame([v1, v0]);
        uint pushOverDense = store.EnvPush(dense, v2);
        Assert.Equal(v1, store.EnvLookup(pushOverDense, 1));
        Assert.True(store.TryEnvLookup(pushOverDense, 1, out uint gotDense1));
        Assert.Equal(v1, gotDense1);
        Assert.True(store.TryEnvLookup(dense, 0, out uint d0));
        Assert.True(store.TryEnvLookup(dense, 1, out uint d1));
        Assert.False(store.TryEnvLookup(dense, 2, out _));
        Assert.Equal(v1, d0);
        Assert.Equal(v0, d1);

        // Full-mask TryProjectFrame on a dense frame returns the exact same id without allocating pool space.
        int poolBefore = store.EnvPoolCount;
        Assert.Equal(dense, store.TryProjectFrame(dense, 2, 0b11u));
        Assert.Equal(poolBefore, store.EnvPoolCount);
    }

    [Fact]
    public void Deep_let_and_application_evaluation_respects_stack_guard()
    {
        var f = new Fixture();
        ExprId t = f.Axiom("T", f.Type0);
        ExprId a = f.Axiom("a", t);
        ExprId step = f.Axiom("step", f.Arrow(t, t));

        ExprId deep = a;
        for (int i = 0; i < 300_000; i++)
            deep = f.Arena.App(step, deep);

        Exception? thrown = null;
        var thread = new Thread(() =>
        {
            try
            {
                f.Def("deepApp", t, deep);
            }
            catch (Exception ex)
            {
                thrown = ex;
            }
        }, 1024 * 1024);
        thread.Start();
        thread.Join();

        Assert.IsType<BudgetExceededException>(thrown);
        Assert.Contains("stack", thrown.Message, StringComparison.OrdinalIgnoreCase);
    }
}
#endif
