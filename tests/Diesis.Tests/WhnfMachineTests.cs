// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// Soundness and invariant tests for the closure-based weak head reduction machine
/// (<c>TypeChecker.WhnfMachine.cs</c>). Each test guards a specific failure mode: universe
/// parameter capture across caller/callee closures, wrong binding order in multi-lambda frames,
/// missing lift when an open value is materialised under a binder, cached constructor or major
/// premise applications not being unwound, cheap vs full projections, extra trailing arguments on
/// iota/quotient redexes, and stack restoration after an exception.
/// </summary>
public sealed class WhnfMachineTests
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
            Tc = new TypeChecker(Env, Arena) { MotiveUniverse = Names.FromParts("u"), UseValueChecker = false };
        }

        public NameId N(string s) => Names.FromParts(s);
        public NameId Sub(string p, string c) => Names.Str(N(p), c);
        public ExprId Prop => Arena.Sort(LevelArena.Zero);
        public ExprId Type0 => Arena.Sort(Levels.Literal(1));
        public ExprId C(string s) => Arena.Const(N(s), ReadOnlySpan<LevelId>.Empty);
        public ExprId C(string s, params LevelId[] ls) => Arena.Const(N(s), ls);
        public ExprId C(NameId n) => Arena.Const(n, ReadOnlySpan<LevelId>.Empty);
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
    }

    /// <summary>
    /// Caller and callee both declare universe parameter <c>u</c>. Passing <c>Sort u</c> from
    /// <c>g.{0}</c> into <c>f.{u+1}</c> must evaluate the callee's own <c>Sort u</c> at 1 and the
    /// caller's argument at 0. Capturing the caller's argument in the callee's level environment
    /// would evaluate both to <c>Sort 1</c>.
    /// </summary>
    [Fact]
    public void Universe_parameters_of_caller_are_not_captured_by_callee_with_the_same_name()
    {
        var g = new Fixture();
        ExprArena ga = g.Arena;
        NameId gu = g.N("u");
        NameId gv = g.N("v");
        LevelId lu = g.Levels.Param(gu);
        LevelId lv = g.Levels.Param(gv);
        LevelId lu1 = g.Levels.Succ(lu);
        LevelId lv1 = g.Levels.Succ(lv);
        LevelId zero = LevelArena.Zero;
        LevelId one = g.Levels.Literal(1);
        LevelId two = g.Levels.Literal(2);

        g.Axiom("K", g.Arrow(ga.Sort(lu1), g.Arrow(ga.Sort(lv1), g.Type0)), gu, gv);
        // callee.{u, v} (X : Sort (v+1)) : Type 0 := K.{u, v} (Sort u) X
        // caller.{u} : Type 0 := callee.{u+1, u} (Sort u)
        // Both caller and callee declare universe parameter `u`. At caller.{0}, `callee`'s own
        // `Sort u` evaluates to `Sort 1` while its argument `X` carries `Sort u` from `caller`
        // and must evaluate to `Sort 0`.
        g.Def("callee",
            g.Arrow(ga.Sort(lv1), g.Type0),
            ga.Lam(g.N("X"), ga.Sort(lv1), g.Ap(g.C("K", lu, lv), ga.Sort(lu), ga.BVar(0))),
            gu, gv);
        g.Def("caller",
            g.Type0,
            ga.App(g.C("callee", lu1, lu), ga.Sort(lu)),
            gu);
        // Applied caller (argCount > 0) unfolds lazily with its own level environment active,
        // so `Sort u` enters `callee` as a closure carrying `callerApp`'s level environment.
        g.Def("callerApp",
            g.Arrow(g.Type0, g.Type0),
            ga.Lam(g.N("unused"), g.Type0, ga.App(g.C("callee", lu1, lu), ga.Sort(lu))),
            gu);

        ExprId expected = g.Ap(g.C("K", one, zero), ga.Sort(one), ga.Sort(zero));
        ExprId captured = g.Ap(g.C("K", one, zero), ga.Sort(one), ga.Sort(one));

        Assert.Equal(expected, g.Tc.Whnf(g.C("caller", zero)));
        Assert.Equal(expected, g.Tc.Whnf(ga.App(g.C("callerApp", zero), g.Prop)));
        Assert.True(g.Tc.IsDefEq(ga.App(g.C("callerApp", zero), g.Prop), expected));
        Assert.False(g.Tc.IsDefEq(ga.App(g.C("callerApp", zero), g.Prop), captured));

        ExprId expected1 = g.Ap(g.C("K", two, one), ga.Sort(two), ga.Sort(one));
        Assert.Equal(expected1, g.Tc.Whnf(g.C("caller", one)));
        Assert.Equal(expected1, g.Tc.Whnf(ga.App(g.C("callerApp", one), g.Prop)));
    }

    [Fact]
    public void Multi_argument_and_nested_lambda_frames_resolve_each_variable_in_order()
    {
        var f = new Fixture();
        ExprArena a = f.Arena;
        f.Axiom("T", f.Type0);
        f.Axiom("a", f.C("T"));
        f.Axiom("b", f.C("T"));
        f.Axiom("c", f.C("T"));
        f.Axiom("triple", f.Arrow(f.C("T"), f.Arrow(f.C("T"), f.Arrow(f.C("T"), f.C("T")))));

        ExprId t = f.C("T");
        ExprId lam3 = a.Lam(f.N("x"), t, a.Lam(f.N("y"), t, a.Lam(f.N("z"), t,
            f.Ap(f.C("triple"), a.BVar(2), a.BVar(1), a.BVar(0)))));
        ExprId expected = f.Ap(f.C("triple"), f.C("a"), f.C("b"), f.C("c"));
        ExprId reversed = f.Ap(f.C("triple"), f.C("c"), f.C("b"), f.C("a"));

        Assert.Equal(expected, f.Tc.Whnf(f.Ap(lam3, f.C("a"), f.C("b"), f.C("c"))));
        Assert.False(f.Tc.IsDefEq(f.Ap(lam3, f.C("a"), f.C("b"), f.C("c")), reversed));

        // Nested frames: outer lambda applies an inner lambda that refers to both frames.
        ExprId nested = a.App(
            a.Lam(f.N("x"), t,
                a.App(a.Lam(f.N("y"), t, f.Ap(f.C("triple"), a.BVar(1), a.BVar(0), f.C("c"))), f.C("b"))),
            f.C("a"));
        Assert.Equal(expected, f.Tc.Whnf(nested));
    }

    /// <summary>
    /// Materialising a closure whose bound value contains a loose bound variable under an inner
    /// binder must lift the substituted value by the binder depth. Without the lift, the inner
    /// binder would capture the variable.
    /// </summary>
    [Fact]
    public void Open_argument_substituted_under_an_inner_binder_is_lifted()
    {
        var f = new Fixture();
        ExprArena a = f.Arena;
        f.Axiom("T", f.Type0);
        ExprId t = f.C("T");

        // (fun x => fun y => x) (#0)  -->  fun y => #1   (not fun y => #0)
        ExprId k = a.Lam(f.N("x"), t, a.Lam(f.N("y"), t, a.BVar(1)));
        ExprId reduced = f.Tc.Whnf(a.App(k, a.BVar(0)));
        ExprId expected = a.Lam(f.N("y"), t, a.BVar(1));
        ExprId captured = a.Lam(f.N("y"), t, a.BVar(0));

        Assert.Equal(expected, reduced);
        Assert.NotEqual(captured, reduced);
    }

    /// <summary>
    /// A constructor application already present in <c>_whnfCache</c> is returned as an <c>App</c>
    /// node; projection reduction must unwind it before reading the selected field. Cheap
    /// projections must still stop before delta.
    /// </summary>
    [Fact]
    public void Projection_out_of_cached_constructor_and_cheap_projection_behave_exact()
    {
        var f = new Fixture();
        ExprArena a = f.Arena;
        f.Axiom("T", f.Type0);
        f.Axiom("a", f.C("T"));
        f.Axiom("b", f.C("T"));

        f.Tc.AddInductive(
            new InductiveDecl(f.N("P"), [], f.Type0, 0, 0,
            [new ConstructorDecl(f.Sub("P", "mk"), f.Arrow(f.C("T"), f.Arrow(f.C("T"), f.C("P"))))]),
            f.Sub("P", "rec"));

        ExprId pair = f.Ap(f.C(f.Sub("P", "mk")), f.C("a"), f.C("b"));
        // Populate _whnfCache with the constructor App node first.
        Assert.Equal(pair, f.Tc.Whnf(pair));

        Assert.Equal(f.C("a"), f.Tc.Whnf(a.Proj(f.N("P"), 0, pair)));
        Assert.Equal(f.C("b"), f.Tc.Whnf(a.Proj(f.N("P"), 1, pair)));

        // Definition wrapping pair: cheap projection stops, full Whnf unfolds and projects.
        f.Def("d", f.C("P"), pair);
        ExprId projD = a.Proj(f.N("P"), 1, f.C("d"));
        System.Reflection.MethodInfo whnfCore = typeof(TypeChecker).GetMethod(
            "WhnfCore", System.Reflection.BindingFlags.Instance | System.Reflection.BindingFlags.NonPublic)!;
        Assert.Equal(projD, (ExprId)whnfCore.Invoke(f.Tc, [projD, true])!);
        Assert.Equal(f.C("b"), (ExprId)whnfCore.Invoke(f.Tc, [projD, false])!);

        ExprId betaProj = a.App(a.Lam(f.N("x"), f.C("P"), a.Proj(f.N("P"), 1, a.BVar(0))), f.C("d"));
        Assert.Equal(f.C("b"), f.Tc.Whnf(betaProj));
        Assert.False(f.Tc.IsDefEq(betaProj, f.C("a")));

        // Constructor application inside a closure: unwinding must preserve the closure's env.
        ExprId closProj = f.Ap(
            a.Lam(f.N("x"), f.C("T"), a.Lam(f.N("y"), f.C("T"),
                a.Proj(f.N("P"), 1, f.Ap(f.C(f.Sub("P", "mk")), a.BVar(1), a.BVar(0))))),
            f.C("a"), f.C("b"));
        Assert.Equal(f.C("b"), f.Tc.Whnf(closProj));
        Assert.False(f.Tc.IsDefEq(closProj, f.C("a")));
    }

    /// <summary>
    /// A major premise already cached in <c>_whnfCache</c> as an <c>App</c> must still be unwound
    /// by iota, and extra arguments beyond the recursor's arity must be preserved in order.
    /// </summary>
    [Fact]
    public void Iota_unwinds_cached_major_premise_and_preserves_extra_arguments()
    {
        var f = new Fixture();
        ExprArena a = f.Arena;
        f.Tc.AddInductive(
            new InductiveDecl(f.N("Nat"), [], f.Type0, 0, 0,
            [
                new ConstructorDecl(f.Sub("Nat", "zero"), f.C("Nat")),
                new ConstructorDecl(f.Sub("Nat", "succ"), f.Arrow(f.C("Nat"), f.C("Nat"))),
            ]),
            f.Sub("Nat", "rec"));

        f.Axiom("T", f.Type0);
        f.Axiom("x1", f.C("T"));
        f.Axiom("x2", f.C("T"));
        f.Axiom("g", f.Arrow(f.C("Nat"), f.Arrow(f.C("T"), f.Arrow(f.C("T"), f.C("T")))));

        ExprId nat = f.C("Nat");
        ExprId t = f.C("T");
        ExprId zero = f.C(f.Sub("Nat", "zero"));
        ExprId one = a.App(f.C(f.Sub("Nat", "succ")), zero);

        // Pre-warm _whnfCache with `Nat.succ Nat.zero`.
        Assert.Equal(one, f.Tc.Whnf(one));

        // Motive: fun _ : Nat => T -> T -> T
        ExprId motive = a.Lam(f.N("n"), nat, f.Arrow(t, f.Arrow(t, t)));
        ExprId mZero = a.Lam(f.N("u"), t, a.Lam(f.N("v"), t, a.BVar(1)));
        // mSucc n ih u v := g n u v
        ExprId mSucc = a.Lam(f.N("n"), nat,
            a.Lam(f.N("ih"), f.Arrow(t, f.Arrow(t, t)),
                a.Lam(f.N("u"), t, a.Lam(f.N("v"), t,
                    f.Ap(f.C("g"), a.BVar(3), a.BVar(1), a.BVar(0))))));

        ExprId rec = a.Const(f.Sub("Nat", "rec"), [f.Levels.Literal(1)]);
        ExprId app = f.Ap(rec, motive, mZero, mSucc, one, f.C("x1"), f.C("x2"));
        ExprId expected = f.Ap(f.C("g"), zero, f.C("x1"), f.C("x2"));
        ExprId swapped = f.Ap(f.C("g"), zero, f.C("x2"), f.C("x1"));

        Assert.Equal(expected, f.Tc.Whnf(app));
        Assert.False(f.Tc.IsDefEq(app, swapped));
    }

    /// <summary>
    /// Running out of fuel in the middle of nested closures must restore all machine stacks so
    /// subsequent reductions see clean state.
    /// </summary>
    [Fact]
    public void Fuel_exhaustion_restores_machine_stacks_for_the_next_reduction()
    {
        var f = new Fixture();
        ExprArena a = f.Arena;
        f.Axiom("T", f.Type0);
        f.Axiom("a", f.C("T"));
        f.Axiom("b", f.C("T"));

        ExprId t = f.C("T");
        ExprId id = a.Lam(f.N("x"), t, a.BVar(0));
        ExprId deep = f.C("a");
        for (int i = 0; i < 20; i++) deep = a.App(id, deep);

        f.Tc.ResetFuel(3);
        Assert.Throws<BudgetExceededException>(() => f.Tc.Whnf(deep));

        f.Tc.ResetFuel();
        Assert.Equal(f.C("a"), f.Tc.Whnf(deep));
        Assert.Equal(f.C("b"), f.Tc.Whnf(a.App(id, f.C("b"))));
    }

    /// <summary>
    /// Chained strictly-higher-priority lazy delta unfolds must stop before skipping an equal
    /// same-priority definition, and first vs repeated projections of bare and bound structures
    /// must extract identical fields.
    /// </summary>
    [Fact]
    public void Chained_lazy_delta_and_repeated_projections_preserve_exact_values()
    {
        var f = new Fixture();
        ExprArena a = f.Arena;
        f.Axiom("T", f.Type0);
        f.Axiom("x", f.C("T"));
        f.Axiom("y", f.C("T"));

        NameId pair = f.N("Pair");
        NameId mk = f.Sub("Pair", "mk");
        f.Tc.AddInductive(
            new InductiveDecl(pair, [], f.Type0, 0, 0,
                [new ConstructorDecl(mk, f.Arrow(f.C("T"), f.Arrow(f.C("T"), f.C("Pair"))))]),
            f.Sub("Pair", "rec"));

        // d0 (Regular height 1), d1 (Abbrev -> d0), d2 (Abbrev -> d1)
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("d0"), [], f.Arrow(f.C("T"), f.C("T")),
            a.Lam(f.N("v"), f.C("T"), a.BVar(0)), ReducibilityKind.Regular);
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("d1"), [], f.Arrow(f.C("T"), f.C("T")),
            a.Lam(f.N("v"), f.C("T"), a.App(f.C("d0"), a.BVar(0))), ReducibilityKind.Abbrev);
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("d2"), [], f.Arrow(f.C("T"), f.C("T")),
            a.Lam(f.N("v"), f.C("T"), a.App(f.C("d1"), a.BVar(0))), ReducibilityKind.Abbrev);

        Assert.True(f.Tc.IsDefEq(a.App(f.C("d2"), f.C("x")), a.App(f.C("d0"), f.C("x"))));
        Assert.False(f.Tc.IsDefEq(a.App(f.C("d2"), f.C("x")), a.App(f.C("d0"), f.C("y"))));

        // Bare structure projected once (lazy stack), then again (cached WHNF), and BVar structure
        // projected once then twice inside a lambda/let body.
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("p"), [], f.C("Pair"),
            f.Ap(a.Const(mk, []), f.C("x"), f.C("y")), ReducibilityKind.Regular);
        Assert.Equal(f.C("x"), f.Tc.Whnf(a.Proj(pair, 0, f.C("p"))));
        Assert.Equal(f.C("y"), f.Tc.Whnf(a.Proj(pair, 1, f.C("p"))));
        Assert.Equal(f.C("x"), f.Tc.Whnf(a.Proj(pair, 0, f.C("p"))));

        // Inside a let binding (BVar slot): project the same BVar slot twice within one Whnf call
        // (first via the major premise of Pair.rec, which sets SeenOnceBit, then in the minor
        // premise, which hits WhnfEnvSlot).
        NameId p2 = f.N("Pair2");
        NameId mk2 = f.Sub("Pair2", "mk");
        f.Tc.AddInductive(
            new InductiveDecl(p2, [], f.Type0, 0, 0,
                [new ConstructorDecl(mk2, f.Arrow(f.C("Pair"), f.Arrow(f.C("T"), f.C("Pair2"))))]),
            f.Sub("Pair2", "rec"));
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("q2"), [], f.C("Pair2"),
            f.Ap(a.Const(mk2, []), f.C("p"), f.C("y")), ReducibilityKind.Regular);

        ExprId motive = a.Lam(f.N("_"), f.C("Pair"), f.C("T"));
        ExprId minor = a.Lam(f.N("u"), f.C("T"), a.Lam(f.N("v"), f.C("T"), a.Proj(p2, 1, a.BVar(2))));
        ExprId recCall = a.Let(f.N("q"), f.C("Pair2"), f.C("q2"),
            f.Ap(a.Const(f.Sub("Pair", "rec"), [f.Levels.Literal(1)]), motive, minor, a.Proj(p2, 0, a.BVar(0))));
        Assert.Equal(f.C("y"), f.Tc.Whnf(recCall));
    }

    /// <summary>
    /// A stuck recursor application with trailing arguments (both bare and cached in
    /// <c>_whnfCache</c>) must terminate instead of looping, and a cached recursor that reduced
    /// to a partial application must still reduce further when trailing arguments are present.
    /// </summary>
    [Fact]
    public void Stuck_recursor_with_trailing_arguments_terminates_and_reduces_cached_partial_reduct()
    {
        var f = new Fixture();
        ExprArena a = f.Arena;
        f.Tc.AddInductive(
            new InductiveDecl(f.N("Nat"), [], f.Type0, 0, 0,
                [
                    new ConstructorDecl(f.Sub("Nat", "zero"), f.C("Nat")),
                    new ConstructorDecl(f.Sub("Nat", "succ"), f.Arrow(f.C("Nat"), f.C("Nat"))),
                ]),
            f.Sub("Nat", "rec"));

        f.Axiom("T", f.Type0);
        f.Axiom("a", f.C("T"));
        f.Axiom("b", f.C("T"));
        f.Axiom("n", f.C("Nat"));
        // snd : T -> T -> T := fun x y => y
        f.Def("snd", f.Arrow(f.C("T"), f.Arrow(f.C("T"), f.C("T"))),
            a.Lam(f.N("x"), f.C("T"), a.Lam(f.N("y"), f.C("T"), a.BVar(0))));

        ExprId nat = f.C("Nat");
        ExprId t = f.C("T");
        ExprId zero = f.C(f.Sub("Nat", "zero"));
        ExprId rec = a.Const(f.Sub("Nat", "rec"), [f.Levels.Literal(1)]);
        ExprId motive = a.Lam(f.N("_"), nat, f.Arrow(t, t));
        // Zero case returns partial application `snd a : T -> T`.
        ExprId mZero = a.App(f.C("snd"), f.C("a"));
        ExprId mSucc = a.Lam(f.N("k"), nat, a.Lam(f.N("ih"), f.Arrow(t, t), a.BVar(0)));

        // Stuck recursor with trailing argument: must return unchanged without looping.
        ExprId stuckBase = f.Ap(rec, motive, mZero, mSucc, f.C("n"));
        ExprId stuckTrailing = a.App(stuckBase, f.C("b"));
        f.Tc.ResetFuel(100);
        Assert.Equal(stuckTrailing, f.Tc.Whnf(stuckTrailing));
        // Second call hits _whnfCache[stuckBase] == stuckBase with trailing arg: must also terminate.
        Assert.Equal(a.App(stuckBase, f.C("a")), f.Tc.Whnf(a.App(stuckBase, f.C("a"))));

        // Pre-warm _whnfCache with `rec ... zero ↦ snd a`, then reduce `(rec ... zero) b`.
        // The cached partial-app reduct must continue unwinding against the trailing arg `b`.
        ExprId zeroRec = f.Ap(rec, motive, mZero, mSucc, zero);
        ExprId zeroRecWhnf = f.Tc.Whnf(zeroRec);
        Assert.Equal(a.Lam(f.N("y"), t, a.BVar(0)), zeroRecWhnf);

        // Also test a cached recursor whose WHNF is a stuck App `(constFun a)` where constFun
        // reduces with 2 arguments: `rec2 ... zero` caches `snd2 a` (stuck App? use a 2-arg
        // recursor or opaque-free const wrapper). With `mZero2 := pairId a`, we test `App` reduct
        // in `_whnfCache`: `pairId := fun x y => y` is unfolded in Whnf, so test WhnfCore cache
        // via IsDefEq where `snd a` stays an App in `_whnfCoreCache`!
        Assert.True(f.Tc.IsDefEq(a.App(zeroRec, f.C("b")), f.C("b")));
        Assert.False(f.Tc.IsDefEq(a.App(zeroRec, f.C("b")), f.C("a")));

        // Verify WhnfCore cache hit on exactRecApp returning App (`snd a`) still applies trailing arg `b`:
        ExprId zeroRec2 = f.Ap(rec, motive, a.App(f.C("snd"), f.C("a")), mSucc, zero);
        ExprId zeroRec2Trailing = a.App(zeroRec2, f.C("b"));
        Assert.True(f.Tc.IsDefEq(zeroRec2, a.App(f.C("snd"), f.C("a"))));
        Assert.True(f.Tc.IsDefEq(zeroRec2Trailing, f.C("b")));
        Assert.False(f.Tc.IsDefEq(zeroRec2Trailing, f.C("a")));
    }

    /// <summary>
    /// Projecting an accelerated <c>Nat</c> operation (such as <c>Nat.add</c> from a typeclass
    /// structure) and applying it to two large numerals must not unfold the projected constant
    /// before <c>TryNatOpClos</c> sees both arguments.
    /// </summary>
    [Fact]
    public void Projected_nat_op_does_not_unfold_before_accelerated_arithmetic()
    {
        LeanCorePrelude prelude = LeanCorePrelude.Load(useValueChecker: false);
        TypeChecker tc = prelude.Tc;
        ExprArena a = prelude.Arena;

        NameId natName = prelude.N("Nat");
        ExprId nat = a.Const(natName, ReadOnlySpan<LevelId>.Empty);
        ExprId natAdd = a.Const(prelude.N("Nat", "add"), ReadOnlySpan<LevelId>.Empty);
        Assert.True(tc.IsTrustedBuiltin(prelude.N("Nat", "add")));

        NameId boxName = prelude.N("AddBox");
        NameId boxMk = prelude.N("AddBox", "mk");
        ExprId binOp = a.Forall(prelude.N("_"), nat, a.Forall(prelude.N("_"), nat, nat));
        tc.AddInductive(
            new InductiveDecl(boxName, [], a.Sort(prelude.Levels.Literal(1)), 0, 0,
                [new ConstructorDecl(boxMk, a.Forall(prelude.N("op"), binOp, a.Const(boxName, [])))]),
            prelude.N("AddBox", "rec"));
        tc.AddDeclaration(ConstantKind.Definition, prelude.N("instAddBox"), [],
            a.Const(boxName, []), a.App(a.Const(boxMk, []), natAdd));

        // Wrap the projection and let-binding inside definitions so reduction reaches Proj and
        // BVar in full-delta mode (the shape of `HAdd.hAdd` / `Add.add`), not WhnfCore.
        ExprId projOp = a.Proj(boxName, 0, a.Const(prelude.N("instAddBox"), []));
        tc.AddDeclaration(ConstantKind.Definition, prelude.N("addViaBox"), [], binOp,
            a.Lam(prelude.N("x"), nat, a.Lam(prelude.N("y"), nat,
                a.App(a.App(projOp, a.BVar(1)), a.BVar(0)))));
        ExprId sum = a.App(a.App(a.Const(prelude.N("addViaBox"), []),
            a.NatLit(1_000_000UL)), a.NatLit(2_000_000UL));
        tc.ResetFuel(200);
        Assert.Equal(a.NatLit(3_000_000UL), tc.Whnf(sum));

        tc.AddDeclaration(ConstantKind.Definition, prelude.N("addViaLet"), [], binOp,
            a.Lam(prelude.N("x"), nat, a.Lam(prelude.N("y"), nat,
                a.Let(prelude.N("op"), binOp, natAdd,
                    a.App(a.App(a.BVar(0), a.BVar(2)), a.BVar(1))))));
        ExprId viaLet = a.App(a.App(a.Const(prelude.N("addViaLet"), []),
            a.NatLit(4_000_000UL)), a.NatLit(5_000_000UL));
        tc.ResetFuel(200);
        Assert.Equal(a.NatLit(9_000_000UL), tc.Whnf(viaLet));
    }

    /// <summary>
    /// <c>TryIotaClos</c> skips materialising <c>recPrefix</c> only when the minor premise drops
    /// every induction hypothesis binder; when an IH is referenced under a nested binder or in a
    /// nested binder domain it must still be computed, and an ill-typed recursive field must
    /// still refuse to reduce even when the IH is unused.
    /// </summary>
    [Fact]
    public void Dead_ih_recursor_skips_recPrefix_while_live_ih_and_ill_typed_field_behave_exactly()
    {
        var f = new Fixture();
        ExprArena a = f.Arena;
        f.Tc.AddInductive(
            new InductiveDecl(f.N("Nat"), [], f.Type0, 0, 0,
                [
                    new ConstructorDecl(f.Sub("Nat", "zero"), f.C("Nat")),
                    new ConstructorDecl(f.Sub("Nat", "succ"), f.Arrow(f.C("Nat"), f.C("Nat"))),
                ]),
            f.Sub("Nat", "rec"));

        f.Axiom("T", f.Type0);
        f.Axiom("t0", f.C("T"));
        f.Axiom("P", f.Arrow(f.C("Nat"), f.Type0));
        f.Axiom("g", f.Arrow(f.C("Nat"), f.C("Nat")));

        ExprId nat = f.C("Nat");
        ExprId zero = f.C(f.Sub("Nat", "zero"));
        ExprId succ = f.C(f.Sub("Nat", "succ"));
        ExprId one = a.App(succ, zero);
        ExprId two = a.App(succ, one);
        ExprId rec = a.Const(f.Sub("Nat", "rec"), [f.Levels.Literal(1)]);

        // Case A: Dead IH (`fun n _ => g n`).
        ExprId mDead = a.Lam(f.N("n"), nat, a.Lam(f.N("_"), nat, a.App(f.C("g"), a.BVar(1))));
        Assert.Equal(a.App(f.C("g"), zero), f.Tc.Whnf(f.Ap(rec, a.Lam(f.N("_"), nat, nat), zero, mDead, one)));

        // Case B1: Live IH referenced under an extra binder (`fun n ih extra => g (ih extra)`).
        ExprId motiveFn = a.Lam(f.N("_"), nat, f.Arrow(nat, nat));
        ExprId zFn = a.Lam(f.N("x"), nat, a.BVar(0));
        ExprId sFn = a.Lam(f.N("n"), nat,
            a.Lam(f.N("ih"), f.Arrow(nat, nat),
                a.Lam(f.N("extra"), nat, a.App(f.C("g"), a.App(a.BVar(1), a.BVar(0))))));
        Assert.True(f.Tc.IsDefEq(
            f.Ap(rec, motiveFn, zFn, sFn, two, zero),
            a.App(f.C("g"), a.App(f.C("g"), zero))));
        Assert.False(f.Tc.IsDefEq(
            f.Ap(rec, motiveFn, zFn, sFn, two, zero),
            a.App(f.C("g"), zero)));

        // Case B2: Live IH referenced ONLY in a nested binder's domain (`fun n ih => fun (_ : P ih) => zero`).
        ExprId motiveDom = a.Lam(f.N("_"), nat, f.Arrow(f.Type0, nat));
        ExprId sDom = a.Lam(f.N("n"), nat,
            a.Lam(f.N("ih"), f.Arrow(f.Type0, nat),
                a.Lam(f.N("_"), a.App(f.C("P"), a.App(a.BVar(0), f.Type0)), zero)));
        ExprId zDom = a.Lam(f.N("_"), f.Type0, zero);
        ExprId expectedIh = f.Ap(rec, motiveDom, zDom, sDom, zero);
        ExprId domRes = f.Tc.Whnf(f.Ap(rec, motiveDom, zDom, sDom, one));
        Assert.Equal(a.Lam(f.N("_"), a.App(f.C("P"), a.App(expectedIh, f.Type0)), zero), domRes);
        Assert.True(f.Tc.IsDefEq(domRes, a.Lam(f.N("_"), a.App(f.C("P"), zero), zero)));

        // Case C: Ill-typed recursive field (`Nat.succ t0`, where `t0 : T`, not `Nat`) must NOT
        // reduce even though the minor premise drops the IH!
        ExprId illTyped = f.Ap(rec, a.Lam(f.N("_"), nat, nat), zero, mDead, a.App(succ, f.C("t0")));
        Assert.Equal(illTyped, f.Tc.Whnf(illTyped));
    }

    /// <summary>
    /// Materialising a closure binding (e.g. inside <c>TryIotaClos</c>) must not replace a
    /// closure carrying an outer environment with a flattened copy that discards call-by-need
    /// <c>WhnfPlus1</c> sharing on outer bindings, and repeated projections applied through
    /// multi-hop <c>BVar</c> chains to bare arguments must preserve exact distinct values.
    /// </summary>
    [Fact]
    public void Closure_bvar_preserves_env_sharing_and_repeated_proj_bare_app_preserves_values()
    {
        var f = new Fixture();
        ExprArena a = f.Arena;
        f.Tc.AddInductive(
            new InductiveDecl(f.N("Nat"), [], f.Type0, 0, 0,
                [
                    new ConstructorDecl(f.Sub("Nat", "zero"), f.C("Nat")),
                    new ConstructorDecl(f.Sub("Nat", "succ"), f.Arrow(f.C("Nat"), f.C("Nat"))),
                ]),
            f.Sub("Nat", "rec"));
        f.Axiom("T", f.Type0);
        f.Axiom("a", f.C("T"));
        f.Axiom("b", f.C("T"));

        NameId pair = f.N("Pair");
        NameId mk = f.Sub("Pair", "mk");
        ExprId t = f.C("T");
        ExprId binT = f.Arrow(t, f.Arrow(t, t));
        f.Tc.AddInductive(
            new InductiveDecl(pair, [], f.Type0, 0, 0,
                [new ConstructorDecl(mk, f.Arrow(binT, f.Arrow(t, f.C("Pair"))))]),
            f.Sub("Pair", "rec"));

        // `pick := fun x y => x`, wrapped in `Pair.mk (idFn pick) a` so `.0` is an App (`idFn pick`).
        f.Def("idFn", f.Arrow(binT, binT), a.Lam(f.N("f"), binT, a.BVar(0)));
        f.Def("pick", binT, a.Lam(f.N("x"), t, a.Lam(f.N("y"), t, a.BVar(1))));
        f.Def("p", f.C("Pair"), f.Ap(a.Const(mk, []), a.App(f.C("idFn"), f.C("pick")), f.C("a")));

        // Apply `p.0` through a 2-hop BVar chain to `(a, b)` and then `(b, a)`:
        // first call populates `_whnfCache[idFn pick]`, second & third trigger TryBuildBareApp.
        ExprId wrap = a.Lam(f.N("u"), t, a.Lam(f.N("v"), t,
            a.App(a.App(a.Lam(f.N("u2"), t, a.Lam(f.N("v2"), t,
                f.Ap(a.Proj(pair, 0, f.C("p")), a.BVar(1), a.BVar(0)))), a.BVar(1)), a.BVar(0))));

        Assert.Equal(f.C("a"), f.Tc.Whnf(f.Ap(wrap, f.C("a"), f.C("b"))));
        Assert.Equal(f.C("b"), f.Tc.Whnf(f.Ap(wrap, f.C("b"), f.C("a"))));
        Assert.Equal(f.C("a"), f.Tc.Whnf(f.Ap(wrap, f.C("a"), f.C("b"))));

        // Closure env sharing after materialisation: an open thunk `x := id^30(Nat.succ y)`
        // (referencing an outer let-binding `y := zero`, so `WhnfEnvSlot(x)` populates only
        // `_envVals[slot_x].WhnfPlus1`, never `_whnfCache`) is forced as `strictKeep`'s major
        // premise, after which `TryIotaClos` materialises continuation `k` into `recPrefix`.
        // When `k` then returns `x`, keeping `k`'s environment reuses `slot_x.WhnfPlus1` in O(1);
        // discarding `env` in favour of `MaterializedPlus1` re-runs all 30 beta steps.
        ExprId nat = f.C("Nat");
        ExprId zero = f.C(f.Sub("Nat", "zero"));
        ExprId succ = f.C(f.Sub("Nat", "succ"));
        ExprId idN = a.Lam(f.N("n"), nat, a.BVar(0));
        ExprId openHeavy = a.App(succ, a.BVar(0));
        for (int i = 0; i < 30; i++) openHeavy = a.App(idN, openHeavy);

        ExprId rec = a.Const(f.Sub("Nat", "rec"), [f.Levels.Literal(1)]);
        ExprId strictKeep = a.Lam(f.N("v"), nat, a.Lam(f.N("k"), f.Arrow(nat, nat),
            f.Ap(rec, a.Lam(f.N("_"), nat, nat), a.App(a.BVar(0), zero),
                a.Lam(f.N("n"), nat, a.Lam(f.N("ih"), nat,
                    a.App(a.Lam(f.N("_"), nat, a.App(a.BVar(3), a.BVar(2))), a.BVar(0)))),
                a.BVar(1))));
        ExprId term = a.Let(f.N("y"), nat, zero,
            a.Let(f.N("x"), nat, openHeavy,
                f.Ap(strictKeep, a.BVar(0),
                    a.Lam(f.N("_"), nat, a.BVar(1)))));
        // Wrap in a definition so Whnf enters full-delta mode directly (skipping WhnfCore).
        f.Def("runKeep", nat, term);

        long stepsBefore = f.Tc.FuelBurned;
        Assert.Equal(a.App(succ, zero), f.Tc.Whnf(f.C("runKeep")));
        long stepsUsed = f.Tc.FuelBurned - stepsBefore;
        Assert.True(stepsUsed < 85, $"Expected call-by-need reuse of x; used {stepsUsed} steps");
    }
}
