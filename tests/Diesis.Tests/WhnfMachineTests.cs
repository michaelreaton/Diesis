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
            Tc = new TypeChecker(Env, Arena) { MotiveUniverse = Names.FromParts("u") };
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
}
