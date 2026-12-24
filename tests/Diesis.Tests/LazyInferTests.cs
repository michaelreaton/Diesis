// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// Soundness and invariant tests for lazy application typing, bidirectional closure checking,
/// and lambda domain zero-reabstraction (<c>TypeChecker.LazyInfer.cs</c>).
/// </summary>
public abstract class LazyInferTestsBase(ValueKernelClassGuard guard) : DualKernelTestBase(guard)
{

    private Fixture NewFixture() => new(UseValueChecker);

    private sealed class Fixture
    {
        public NameTable Names { get; } = new();
        public LevelArena Levels { get; } = new();
        public ExprArena Arena { get; }
        public Env Env { get; } = new();
        public TypeChecker Tc { get; }

        public Fixture(bool useValueChecker)
        {
            Arena = new ExprArena(Levels);
            Tc = new TypeChecker(Env, Arena) { MotiveUniverse = Names.FromParts("u"), UseValueChecker = useValueChecker };
        }

        public NameId N(string s) => Names.FromParts(s);
        public ExprId Prop => Arena.Sort(LevelArena.Zero);
        public ExprId Type0 => Arena.Sort(Levels.Literal(1));
        public ExprId C(string s) => Arena.Const(N(s), ReadOnlySpan<LevelId>.Empty);
        public ExprId C(string s, params LevelId[] ls) => Arena.Const(N(s), ls);
        public ExprId Arrow(ExprId a, ExprId b) => Arena.Forall(N("_"), a, b);
        public ExprId Ap(ExprId f, params ExprId[] args)
        {
            foreach (ExprId arg in args) f = Arena.App(f, arg);
            return f;
        }

        public void Axiom(string name, ExprId type, params NameId[] lps)
            => Tc.AddDeclaration(ConstantKind.Axiom, N(name), lps, type, null);

        public void Def(string name, ExprId type, ExprId value, params NameId[] lps)
            => Tc.AddDeclaration(ConstantKind.Definition, N(name), lps, type, value);

        public void Thm(string name, ExprId type, ExprId value, params NameId[] lps)
            => Tc.AddDeclaration(ConstantKind.Theorem, N(name), lps, type, value);
    }

    /// <summary>
    /// Polymorphic constant application must substitute the callee's universe parameters into the
    /// callee's type without capturing same-named universe parameters carried by caller arguments.
    /// </summary>
    [Fact]
    public void Polymorphic_application_type_does_not_capture_caller_universe_parameters()
    {
        var f = NewFixture();
        ExprArena a = f.Arena;
        NameId u = f.N("u");
        NameId v = f.N("v");
        LevelId lu = f.Levels.Param(u);
        LevelId lv = f.Levels.Param(v);
        LevelId lu1 = f.Levels.Succ(lu);
        LevelId lv1 = f.Levels.Succ(lv);

        // Pair.{u, v} : Sort (u+1) -> Sort (v+1) -> Type 0
        f.Axiom("Pair", f.Arrow(a.Sort(lu1), f.Arrow(a.Sort(lv1), f.Type0)), u, v);
        // mk.{u, v} : (X : Sort (v+1)) -> Pair.{u, v} (Sort u) X
        f.Axiom("mk",
            a.Forall(f.N("X"), a.Sort(lv1), f.Ap(f.C("Pair", lu, lv), a.Sort(lu), a.BVar(0))),
            u, v);

        // Inside caller.{u}, `mk.{u+1, u} (Sort u)` must have type `Pair.{u+1, u} (Sort (u+1)) (Sort u)`,
        // NOT `Pair.{u+1, u} (Sort (u+1)) (Sort (u+1))`.
        ExprId term = a.App(f.C("mk", lu1, lu), a.Sort(lu));
        ExprId expected = f.Ap(f.C("Pair", lu1, lu), a.Sort(lu1), a.Sort(lu));
        ExprId captured = f.Ap(f.C("Pair", lu1, lu), a.Sort(lu1), a.Sort(lu1));

        Assert.Equal(expected, f.Tc.Infer(term));
        f.Def("ok", expected, term, u);
        Assert.Throws<TypeCheckException>(() => f.Def("bad", captured, term, u));
    }

    /// <summary>
    /// Structural closure matching must reject mismatched universe levels, binder infos, or
    /// reversed dependent arguments and never accept an ill-typed application.
    /// </summary>
    [Fact]
    public void Closure_matching_rejects_mismatched_levels_and_dependent_arguments()
    {
        var f = NewFixture();
        ExprArena a = f.Arena;
        NameId u = f.N("u");
        LevelId lu = f.Levels.Param(u);
        LevelId zero = LevelArena.Zero;
        LevelId one = f.Levels.Literal(1);

        f.Axiom("T", f.Type0);
        f.Axiom("a", f.C("T"));
        f.Axiom("b", f.C("T"));
        // R : T -> T -> Type 0
        f.Axiom("R", f.Arrow(f.C("T"), f.Arrow(f.C("T"), f.Type0)));
        // rab : R a b
        f.Axiom("rab", f.Ap(f.C("R"), f.C("a"), f.C("b")));
        // mkR : (x y : T) -> R x y -> R y x
        f.Axiom("swapR",
            a.Forall(f.N("x"), f.C("T"),
                a.Forall(f.N("y"), f.C("T"),
                    a.Forall(f.N("h"), f.Ap(f.C("R"), a.BVar(1), a.BVar(0)),
                        f.Ap(f.C("R"), a.BVar(1), a.BVar(2))))));

        // Valid: swapR a b rab : R b a
        ExprId valid = f.Ap(f.C("swapR"), f.C("a"), f.C("b"), f.C("rab"));
        Assert.Equal(f.Ap(f.C("R"), f.C("b"), f.C("a")), f.Tc.Infer(valid));

        // Invalid: swapR b a rab expects R b a, given rab : R a b.
        ExprId invalidOrder = f.Ap(f.C("swapR"), f.C("b"), f.C("a"), f.C("rab"));
        Assert.Throws<TypeCheckException>(() => f.Tc.Infer(invalidOrder));

        // Invalid nested bidirectional check on an UNCACHED application:
        // mkR : (x y : T) -> R x y; swapR a b (mkR b a) expects R a b, while mkR b a : R b a.
        f.Axiom("mkR",
            a.Forall(f.N("x"), f.C("T"),
                a.Forall(f.N("y"), f.C("T"), f.Ap(f.C("R"), a.BVar(1), a.BVar(0)))));
        ExprId uncachedRba = f.Ap(f.C("mkR"), f.C("b"), f.C("a"));
        ExprId invalidNested = f.Ap(f.C("swapR"), f.C("a"), f.C("b"), uncachedRba);
        Assert.Throws<TypeCheckException>(() => f.Tc.Infer(invalidNested));

        // Valid nested bidirectional check on a distinct uncached application: swapR a b (mkR a b) : R b a.
        ExprId validNested = f.Ap(f.C("swapR"), f.C("a"), f.C("b"), f.Ap(f.C("mkR"), f.C("a"), f.C("b")));
        Assert.Equal(f.Ap(f.C("R"), f.C("b"), f.C("a")), f.Tc.Infer(validNested));

        // Universe level mismatch: Box.{u} : Sort (u+1) -> Type 0; use.{u} : (X : Sort (u+1)) -> Box.{u} X -> Type 0
        f.Axiom("Box", f.Arrow(a.Sort(f.Levels.Succ(lu)), f.Type0), u);
        f.Axiom("box0", a.App(f.C("Box", zero), f.Prop));
        f.Axiom("useBox",
            a.Forall(f.N("X"), a.Sort(f.Levels.Succ(lu)),
                f.Arrow(a.App(f.C("Box", lu), a.BVar(0)), f.Type0)),
            u);

        Assert.Equal(f.Type0, f.Tc.Infer(f.Ap(f.C("useBox", zero), f.Prop, f.C("box0"))));
        Assert.Throws<TypeCheckException>(() =>
            f.Tc.Infer(f.Ap(f.C("useBox", one), f.Type0, f.C("box0"))));

        // Pure Const universe level mismatch (0-arg polymorphic type, so only the level differs).
        f.Axiom("UB", f.Type0, u);
        f.Axiom("ub0", f.C("UB", zero));
        f.Axiom("useUB", f.Arrow(f.C("UB", lu), f.Type0), u);
        Assert.Equal(f.Type0, f.Tc.Infer(f.Ap(f.C("useUB", zero), f.C("ub0"))));
        Assert.Throws<TypeCheckException>(() =>
            f.Tc.Infer(f.Ap(f.C("useUB", one), f.C("ub0"))));
    }

    /// <summary>
    /// Bidirectional closure checking must stay linear in DAG size on deeply shared proof terms
    /// rather than re-checking shared subterms exponentially.
    /// </summary>
    [Fact]
    public void Bidirectional_checking_handles_deeply_shared_application_dags()
    {
        var f = NewFixture();
        ExprArena a = f.Arena;
        f.Axiom("P", f.Prop);
        f.Axiom("p0", f.C("P"));
        f.Axiom("comb", f.Arrow(f.C("P"), f.Arrow(f.C("P"), f.C("P"))));

        // Binary DAG of depth 32 (2^32 tree paths, 33 distinct nodes).
        ExprId cur = f.C("p0");
        for (int i = 0; i < 32; i++)
            cur = f.Ap(f.C("comb"), cur, cur);

        Assert.Equal(f.C("P"), f.Tc.Infer(cur));
    }

    /// <summary>
    /// Lambda domain zero-reabstraction produces the exact same Pi type as abstracting each domain,
    /// including dependent telescopes with nested binders.
    /// </summary>
    [Fact]
    public void Dependent_lambda_telescope_preserves_exact_domain_binders()
    {
        var f = NewFixture();
        ExprArena a = f.Arena;
        f.Axiom("T", f.Type0);
        f.Axiom("F", f.Arrow(f.C("T"), f.Type0));
        f.Axiom("G", a.Forall(f.N("x"), f.C("T"), f.Arrow(a.App(f.C("F"), a.BVar(0)), f.Type0)));

        // fun (x : T) (y : F x) (z : G x y) => z
        ExprId dom1 = a.App(f.C("F"), a.BVar(0));
        ExprId dom2 = f.Ap(f.C("G"), a.BVar(1), a.BVar(0));
        ExprId lam = a.Lam(f.N("x"), f.C("T"),
            a.Lam(f.N("y"), dom1,
                a.Lam(f.N("z"), dom2, a.BVar(0))));
        ExprId expectedPi = a.Forall(f.N("x"), f.C("T"),
            a.Forall(f.N("y"), dom1,
                a.Forall(f.N("z"), dom2, f.Ap(f.C("G"), a.BVar(2), a.BVar(1)))));

        Assert.Equal(expectedPi, f.Tc.Infer(lam));
    }

    /// <summary>
    /// Unknown constants and wrong universe arities at the head of an application must still be
    /// rejected immediately, even when arguments are present.
    /// </summary>
    [Fact]
    public void Application_with_unknown_or_wrong_arity_constant_head_is_rejected()
    {
        var f = NewFixture();
        ExprArena a = f.Arena;
        NameId u = f.N("u");
        f.Axiom("id", a.Forall(f.N("A"), a.Sort(f.Levels.Param(u)), f.Arrow(a.BVar(0), a.BVar(1))), u);

        Assert.Throws<TypeCheckException>(() => f.Tc.Infer(a.App(f.C("missing"), f.Prop)));
        Assert.Throws<TypeCheckException>(() => f.Tc.Infer(a.App(f.C("id"), f.Prop)));
        Assert.Throws<TypeCheckException>(() =>
            f.Tc.Infer(a.App(f.C("id", LevelArena.Zero, LevelArena.Zero), f.Prop)));
    }

    /// <summary>
    /// Bidirectional checking of lambdas and let telescopes (both as declaration bodies and as
    /// application arguments) must reject mismatched domains, bodies, and let values.
    /// </summary>
    [Fact]
    public void Bidirectional_lambda_and_let_checking_reject_domain_and_body_mismatches()
    {
        var f = NewFixture();
        ExprArena a = f.Arena;
        f.Axiom("A", f.Type0);
        f.Axiom("B", f.Type0);
        f.Axiom("a0", f.C("A"));
        f.Axiom("b0", f.C("B"));
        // apply : (X Y : Type 0) -> (X -> Y) -> X -> Y
        f.Axiom("apply",
            a.Forall(f.N("X"), f.Type0,
                a.Forall(f.N("Y"), f.Type0,
                    f.Arrow(f.Arrow(a.BVar(1), a.BVar(1)), f.Arrow(a.BVar(2), a.BVar(2))))));

        // Valid lambda argument: apply A B (fun x : A => b0) a0 : B
        ExprId okLam = a.Lam(f.N("x"), f.C("A"), f.C("b0"));
        Assert.Equal(f.C("B"), f.Tc.Infer(f.Ap(f.C("apply"), f.C("A"), f.C("B"), okLam, f.C("a0"))));

        // Wrong lambda domain: apply A B (fun x : B => b0) a0
        ExprId badDomLam = a.Lam(f.N("x"), f.C("B"), f.C("b0"));
        Assert.Throws<TypeCheckException>(() =>
            f.Tc.Infer(f.Ap(f.C("apply"), f.C("A"), f.C("B"), badDomLam, f.C("a0"))));

        // Wrong lambda body: apply A B (fun x : A => x) a0
        ExprId badBodyLam = a.Lam(f.N("x"), f.C("A"), a.BVar(0));
        Assert.Throws<TypeCheckException>(() =>
            f.Tc.Infer(f.Ap(f.C("apply"), f.C("A"), f.C("B"), badBodyLam, f.C("a0"))));

        // Top-level declaration Lam vs ForallE: accepted & rejected with expected diagnostic.
        f.Def("topOk", f.Arrow(f.C("A"), f.C("B")), a.Lam(f.N("x"), f.C("A"), f.C("b0")));
        var exTop = Assert.Throws<TypeCheckException>(() =>
            f.Def("topBad", f.Arrow(f.C("A"), f.C("B")), a.Lam(f.N("x"), f.C("A"), a.BVar(0))));
        Assert.Contains("does not have its declared type", exTop.Message, StringComparison.Ordinal);

        // Nested LetE telescope: valid and ill-typed let value.
        ExprId okLet = a.Let(f.N("x"), f.C("A"), f.C("a0"),
            a.Let(f.N("y"), f.C("B"), f.C("b0"), a.BVar(0)));
        f.Def("letOk", f.C("B"), okLet);

        ExprId badLet = a.Let(f.N("x"), f.C("A"), f.C("a0"),
            a.Let(f.N("y"), f.C("B"), a.BVar(0), a.BVar(0)));
        Assert.Throws<TypeCheckException>(() => f.Def("letBad", f.C("B"), badLet));
    }

    /// <summary>
    /// The fast visibly-Prop check must distinguish universally quantified propositions (where
    /// proof irrelevance holds) from quantified types in Type 0 (where it must not).
    /// </summary>
    [Fact]
    public void Visibly_prop_fast_path_accepts_quantified_props_and_rejects_type0()
    {
        var f = NewFixture();
        ExprArena a = f.Arena;
        f.Axiom("A", f.Type0);
        f.Axiom("P", f.Arrow(f.C("A"), f.Prop));
        f.Axiom("Q", f.Arrow(f.C("A"), f.Type0));
        f.Axiom("p1", a.Forall(f.N("x"), f.C("A"), a.App(f.C("P"), a.BVar(0))));
        f.Axiom("p2", a.Forall(f.N("x"), f.C("A"), a.App(f.C("P"), a.BVar(0))));
        f.Axiom("q1", a.Forall(f.N("x"), f.C("A"), a.App(f.C("Q"), a.BVar(0))));
        f.Axiom("q2", a.Forall(f.N("x"), f.C("A"), a.App(f.C("Q"), a.BVar(0))));

        Assert.True(f.Tc.IsDefEq(f.C("p1"), f.C("p2")));
        Assert.False(f.Tc.IsDefEq(f.C("q1"), f.C("q2")));
    }

    /// <summary>
    /// Polymorphic constant types and values stay lazy below <see cref="TypeChecker.PolyCacheThreshold"/>
    /// and cache eagerly once reached; both modes must infer identical types, unfold identically and
    /// reject universe-mismatched applications.
    /// </summary>
    [Fact]
    public void Poly_cache_threshold_preserves_typing_and_unfolding_across_threshold_transition()
    {
        var f = NewFixture();
        ExprArena a = f.Arena;
        NameId u = f.N("u");
        LevelId lu = f.Levels.Param(u);
        ExprId sortU = a.Sort(lu);

        // id.{u} : (A : Sort u) -> A -> A := fun A x => x
        ExprId idType = a.Forall(f.N("A"), sortU, f.Arrow(a.BVar(0), a.BVar(1)));
        ExprId idVal = a.Lam(f.N("A"), sortU, a.Lam(f.N("x"), a.BVar(0), a.BVar(0)));
        f.Def("id", idType, idVal, u);
        f.Axiom("T0", f.Type0);
        f.Axiom("x0", f.C("T0"));
        LevelId l1 = f.Levels.Succ(LevelArena.Zero);
        LevelId l2 = f.Levels.Succ(l1);
        f.Axiom("T1", a.Sort(l2));

        f.Tc.PolyCacheThreshold = 3;
        ExprId id1 = a.Const(f.N("id"), [l1]);
        ExprId id2 = a.Const(f.N("id"), [l2]);

        // Repeatedly infer and reduce across the threshold (1..5): lazy below 3, cached from 4+.
        for (int i = 0; i < 5; i++)
        {
            ExprId app = f.Ap(id1, f.C("T0"), f.C("x0"));
            Assert.Equal(f.C("T0"), f.Tc.Infer(app));
            Assert.Equal(f.C("x0"), f.Tc.Whnf(app));
        }

        // Wrong universe level on a polymorphic constant must still be rejected below and above threshold.
        for (int i = 0; i < 4; i++)
        {
            ExprId bad = f.Ap(id2, f.C("T0"), f.C("x0"));
            Assert.Throws<TypeCheckException>(() => f.Tc.Infer(bad));
        }

        // Distinct constant instances must never alias in the hit counter or cache.
        Assert.Equal(f.C("T0"), f.Tc.Infer(f.Ap(id1, f.C("T0"), f.C("x0"))));
        Assert.Throws<TypeCheckException>(() => f.Tc.Infer(f.Ap(id1, f.C("T1"), f.C("x0"))));
    }

    /// <summary>
    /// The 8-slot universe parameter check cache must keep distinct parameter lists isolated so a
    /// term validated under [u, v] is still rejected under [u].
    /// </summary>
    [Fact]
    public void Level_param_ring_cache_isolates_alternating_parameter_lists()
    {
        var f = NewFixture();
        ExprArena a = f.Arena;
        NameId u = f.N("u");
        NameId v = f.N("v");
        LevelId lu = f.Levels.Param(u);
        LevelId lv = f.Levels.Param(v);
        ExprId sortU = a.Sort(lu);
        ExprId sortV = a.Sort(lv);
        ExprId arrowUV = f.Arrow(sortU, sortV);

        f.Tc.RunTerms = 10_000;
        f.Axiom("a1", sortU, u);
        f.Axiom("a2", arrowUV, u, v);
        f.Axiom("a3", sortU, u);
        Assert.Throws<TypeCheckException>(() => f.Axiom("badUV", arrowUV, u));
    }

    /// <summary>
    /// A DAG-shared lambda checked bidirectionally against a bare inert expected type whose
    /// domains and body type match syntactically must populate <c>_inferCache</c>, so a second
    /// occurrence hits the inference cache without calling <c>InferOnly</c>.
    /// </summary>
    [Fact]
    public void CheckLamAgainstClosure_caches_exact_type_for_shared_lambdas()
    {
        var f = NewFixture();
        ExprArena a = f.Arena;
        f.Axiom("A", f.Type0);
        f.Axiom("B", f.Type0);
        ExprId aToA = f.Arrow(f.C("A"), f.C("A"));
        ExprId bToB = f.Arrow(f.C("B"), f.C("B"));
        f.Axiom("use2", f.Arrow(aToA, f.Arrow(aToA, f.C("A"))));
        f.Axiom("takeB", f.Arrow(bToB, f.C("B")));

        ExprId lam = a.Lam(f.N("x"), f.C("A"), a.BVar(0));
        ExprId shared = f.Ap(f.C("use2"), lam, lam);

        long inferOnlyBefore = f.Tc.InferOnlyCacheHits + f.Tc.InferOnlyCacheMisses;
        Assert.Equal(f.C("A"), f.Tc.Infer(shared));
        long inferOnlyAfter = f.Tc.InferOnlyCacheHits + f.Tc.InferOnlyCacheMisses;
        Assert.Equal(inferOnlyBefore, inferOnlyAfter);

        Assert.Equal(aToA, f.Tc.Infer(lam));
        Assert.Throws<TypeCheckException>(() => f.Tc.Infer(a.App(f.C("takeB"), lam)));
    }

    /// <summary>
    /// When the expected <c>ForallE</c> has loose bound variables from an enclosing application
    /// or only matches the lambda's domain definitionally, <c>CheckLamAgainstClosure</c> must
    /// not cache the uninstantiated or non-matching expected type as the lambda's inferred type.
    /// </summary>
    [Fact]
    public void CheckLamAgainstClosure_does_not_cache_non_inert_or_defeq_only_expected_type()
    {
        var f = NewFixture();
        ExprArena a = f.Arena;
        f.Axiom("A", f.Type0);
        f.Axiom("B", f.Type0);
        f.Def("AliasA", f.Type0, f.C("A"));

        // dep : (X : Type 0) -> (X -> X) -> (X -> X) -> X
        // Here the expected type for the lambda is `#0 -> #0` (has loose BVar #0).
        ExprId depType = a.Forall(f.N("X"), f.Type0,
            f.Arrow(f.Arrow(a.BVar(0), a.BVar(1)),
                f.Arrow(f.Arrow(a.BVar(1), a.BVar(2)), a.BVar(2))));
        f.Axiom("dep", depType);
        f.Axiom("takeB", f.Arrow(f.Arrow(f.C("B"), f.C("B")), f.C("B")));

        ExprId lam = a.Lam(f.N("x"), f.C("A"), a.BVar(0));
        ExprId call = f.Ap(f.C("dep"), f.C("A"), lam, lam);

        Assert.Equal(f.C("A"), f.Tc.Infer(call));
        ExprId inferred = f.Tc.Infer(lam);
        Assert.Equal(0u, a.LooseBVars(inferred));
        Assert.Equal(f.Arrow(f.C("A"), f.C("A")), inferred);
        Assert.Throws<TypeCheckException>(() => f.Tc.Infer(a.App(f.C("takeB"), lam)));

        // Definitional-only domain match with syntactically matching body: `AliasA` unfolds to `A`,
        // so `lam2 = fun (_ : A) => b0 : A -> B` is valid against `AliasA -> B`, and its inferred
        // type must remain `A -> B` (not `AliasA -> B`).
        f.Axiom("b0", f.C("B"));
        f.Axiom("takeAlias", f.Arrow(f.Arrow(f.C("AliasA"), f.C("B")), f.C("A")));
        ExprId lam2 = a.Lam(f.N("y"), f.C("A"), f.C("b0"));
        Assert.Equal(f.C("A"), f.Tc.Infer(a.App(f.C("takeAlias"), lam2)));
        Assert.Equal(f.Arrow(f.C("A"), f.C("B")), f.Tc.Infer(lam2));
        Assert.Throws<TypeCheckException>(() => f.Tc.Infer(a.App(f.C("takeB"), lam2)));
    }

    /// <summary>
    /// The expected domain of an argument is compared with the argument's type before either is
    /// built, with the callee's universe arguments still to be put in. Two constants of different
    /// names are never the same term there, whatever their universe arguments come to.
    /// </summary>
    [Fact]
    public void A_lazily_instantiated_domain_is_not_matched_by_another_constant_at_the_same_levels()
    {
        var f = NewFixture();
        ExprArena a = f.Arena;
        NameId u = f.N("u");
        LevelId lu = f.Levels.Param(u);
        LevelId one = f.Levels.Literal(1);
        ExprId sortU1 = a.Sort(f.Levels.Succ(lu));

        // A.{u} B.{u} : Sort (u + 1), a.{u} : A.{u}, b.{u} : B.{u}, f.{u} : A.{u} -> A.{u}
        f.Axiom("A", sortU1, u);
        f.Axiom("B", sortU1, u);
        f.Axiom("a", f.C("A", lu), u);
        f.Axiom("b", f.C("B", lu), u);
        f.Axiom("f", f.Arrow(f.C("A", lu), f.C("A", lu)), u);

        ExprId good = a.App(f.C("f", one), f.C("a", one));
        ExprId bad = a.App(f.C("f", one), f.C("b", one));

        Assert.Equal(f.C("A", one), f.Tc.Infer(good));
        Assert.Throws<TypeCheckException>(() => f.Tc.Infer(bad));
        Assert.Throws<TypeCheckException>(() => f.Def("bad", f.C("A", one), bad));
        f.Def("good", f.C("A", one), good);
    }

    /// <summary>
    /// An argument with a loose bound variable, put into the rest of a function type under that
    /// type's own binders, is lifted over them. <c>g #0 : (y : A) -> P #1 y</c>, and not
    /// <c>(y : A) -> P y y</c>, which is the type of <c>h</c>: were it that, the two proofs would
    /// be equal by proof irrelevance.
    /// </summary>
    [Fact]
    public void A_loose_argument_put_into_the_rest_of_a_function_type_is_lifted()
    {
        var f = NewFixture();
        ExprArena a = f.Arena;
        ExprId A = f.C("A");

        f.Axiom("A", f.Type0);
        f.Axiom("P", f.Arrow(A, f.Arrow(A, f.Prop)));
        // g : (x : A) -> (y : A) -> P x y,   h : (y : A) -> P y y
        f.Axiom("g", a.Forall(f.N("x"), A, a.Forall(f.N("y"), A, f.Ap(f.C("P"), a.BVar(1), a.BVar(0)))));
        f.Axiom("h", a.Forall(f.N("y"), A, f.Ap(f.C("P"), a.BVar(0), a.BVar(0))));

        ExprId open = a.App(f.C("g"), a.BVar(0));
        Assert.False(f.Tc.IsDefEq(open, f.C("h")));
        Assert.False(f.Tc.IsDefEq(f.C("h"), open));

        // The same under a binder that closes the variable, where the checker opens it itself.
        ExprId closed = a.Lam(f.N("x"), A, open);
        ExprId other = a.Lam(f.N("x"), A, f.C("h"));
        Assert.False(f.Tc.IsDefEq(closed, other));
    }
}

public sealed class LazyInferTests(ValueKernelClassGuard guard) : LazyInferTestsBase(guard)
{
    protected override bool UseValueChecker => true;
}

public sealed class LazyInferTests_TermKernel(ValueKernelClassGuard guard) : LazyInferTestsBase(guard)
{
    protected override bool UseValueChecker => false;
}
