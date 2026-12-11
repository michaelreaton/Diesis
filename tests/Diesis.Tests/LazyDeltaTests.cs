using System;
using Diesis;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// The order in which definitional equality unfolds and reduces, after Lean 4.36's
/// <c>is_def_eq_core</c> and <c>lazy_delta_reduction</c>.
/// </summary>
/// <remarks>
/// <para>
/// The answers of an incomplete procedure depend on the order it tries things in. Each test here
/// pairs a comparison that is cheap in Lean's order with a term that is expensive to normalise:
/// <c>spin n</c> takes <c>n</c> recursor steps to reduce. The comparisons run with a small
/// budget, so a test passes only when the expensive term is never normalised.
/// </para>
/// <para>
/// Where a test asserts that the budget runs out, it shows that the order is the thing being
/// tested: the same comparison with the hints swapped does start the long computation.
/// </para>
/// </remarks>
public sealed class LazyDeltaTests
{
    /// <summary>Far more recursor steps than <see cref="SmallFuel"/> pays for.</summary>
    private const ulong Long = 10_000_000;

    private const int SmallFuel = 200_000;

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
            Tc = new TypeChecker(Env, Arena);
            Tc.MotiveUniverse = Names.FromParts("u");

            Tc.AddInductive(
                new InductiveDecl(N("Nat"), [], Type0, 0, 0,
                [
                    new ConstructorDecl(Sub("Nat", "zero"), C("Nat")),
                    new ConstructorDecl(Sub("Nat", "succ"), Arrow(C("Nat"), C("Nat"))),
                ]),
                Sub("Nat", "rec"));

            // A structure with one field, for projections.
            Tc.AddInductive(
                new InductiveDecl(N("S"), [], Type0, 0, 0,
                [new ConstructorDecl(Sub("S", "mk"), Arrow(C("Nat"), C("S")))]),
                Sub("S", "rec"));

            Tc.AddDeclaration(ConstantKind.Axiom, Sub("Nat", "add"), [],
                Arrow(C("Nat"), Arrow(C("Nat"), C("Nat"))), null);
            Tc.SetNatOps(new NatOps
            {
                Zero = Sub("Nat", "zero"),
                Succ = Sub("Nat", "succ"),
                Add = Sub("Nat", "add"),
                BoolTrue = N("Bool.true"),
                BoolFalse = N("Bool.false"),
            });
            Tc.SetLiteralTypes(N("Nat"), N("String"));
        }

        public ExprId Type0 => Arena.Sort(Levels.Literal(1));
        public ExprId Prop => Arena.Sort(LevelArena.Zero);

        public NameId N(string s) => Names.FromParts(s);
        public NameId Sub(string p, string c) => Names.Str(N(p), c);
        public ExprId C(string s) => Arena.Const(N(s), ReadOnlySpan<LevelId>.Empty);
        public ExprId C(NameId n) => Arena.Const(n, ReadOnlySpan<LevelId>.Empty);
        public ExprId Arrow(ExprId a, ExprId b) => Arena.Forall(N("_"), a, b);
        public ExprId App(ExprId f, params ExprId[] args)
        {
            foreach (ExprId a in args) f = Arena.App(f, a);
            return f;
        }

        public ExprId Lit(ulong n) => Arena.NatLit(n);

        /// <summary>
        /// <c>Nat.rec (motive := fun _ => T) z (fun _ ih => ih) n</c>: <c>z</c>, after <c>n</c>
        /// recursor steps.
        /// </summary>
        public ExprId Spin(ExprId resultType, LevelId resultLevel, ExprId z, ExprId n)
        {
            ExprId rec = Arena.Const(Sub("Nat", "rec"), [resultLevel]);
            ExprId motive = Arena.Lam(N("_"), C("Nat"), resultType);
            ExprId step = Arena.Lam(N("_"), C("Nat"), Arena.Lam(N("ih"), resultType, Arena.BVar(0)));
            return App(rec, motive, z, step, n);
        }

        /// <summary>Adds <c>name : Nat → Nat := fun n => body[n]</c>.</summary>
        public void DefineNatFn(
            string name,
            Func<ExprId, ExprId> body,
            ReducibilityKind hint = ReducibilityKind.Regular,
            uint? height = null)
            => Tc.AddDeclaration(ConstantKind.Definition, N(name), [], Arrow(C("Nat"), C("Nat")),
                Arena.Lam(N("n"), C("Nat"), body(Arena.BVar(0))), hint, height);

        /// <summary><c>spin n</c> reduces to zero in <c>n</c> recursor steps.</summary>
        public void DefineSpin(uint height)
            => DefineNatFn("spin", n => Spin(C("Nat"), Levels.Literal(1), C(Sub("Nat", "zero")), n),
                height: height);

        /// <summary>Runs a comparison with a budget far below what normalising costs.</summary>
        public bool IsDefEqCheaply(ExprId t, ExprId s)
        {
            Tc.ResetFuel(SmallFuel);
            return Tc.IsDefEq(t, s);
        }
    }

    /// <summary>Of two regular definitions, the one with the greater height is unfolded first.</summary>
    [Fact]
    public void The_taller_definition_is_unfolded_first()
    {
        var f = new Fixture();
        f.DefineSpin(height: 1);
        f.DefineNatFn("wrap", n => f.App(f.C("spin"), n), height: 2);

        ExprId wrapped = f.App(f.C("wrap"), f.Lit(Long));
        ExprId spun = f.App(f.C("spin"), f.Lit(Long));

        Assert.True(f.IsDefEqCheaply(wrapped, spun));
        Assert.True(f.IsDefEqCheaply(spun, wrapped));
    }

    /// <summary>The height is the one the declaration states, not one computed from its value.</summary>
    /// <remarks>
    /// <c>wrap</c> mentions <c>spin</c>, so a computed height would make it the taller. Stated
    /// the other way round, <c>spin</c> is unfolded first and starts its long computation.
    /// </remarks>
    [Fact]
    public void The_stated_height_orders_unfolding()
    {
        var f = new Fixture();
        f.DefineSpin(height: 5);
        f.DefineNatFn("wrap", n => f.App(f.C("spin"), n), height: 1);

        ExprId wrapped = f.App(f.C("wrap"), f.Lit(Long));
        ExprId spun = f.App(f.C("spin"), f.Lit(Long));

        Assert.Throws<BudgetExceededException>(() => f.IsDefEqCheaply(wrapped, spun));
    }

    /// <summary>An abbreviation is unfolded before a regular definition of any height.</summary>
    [Fact]
    public void An_abbreviation_is_unfolded_before_a_regular_definition()
    {
        var f = new Fixture();
        f.DefineSpin(height: 100);
        f.DefineNatFn("wrap", n => f.App(f.C("spin"), n), ReducibilityKind.Abbrev);

        ExprId wrapped = f.App(f.C("wrap"), f.Lit(Long));
        ExprId spun = f.App(f.C("spin"), f.Lit(Long));

        Assert.True(f.IsDefEqCheaply(wrapped, spun));
        Assert.True(f.IsDefEqCheaply(spun, wrapped));
    }

    /// <summary>A regular definition is unfolded before one with the opaque hint.</summary>
    [Fact]
    public void An_opaque_hint_is_unfolded_last()
    {
        var f = new Fixture();
        f.DefineNatFn("spin",
            n => f.Spin(f.C("Nat"), f.Levels.Literal(1), f.C(f.Sub("Nat", "zero")), n),
            ReducibilityKind.Opaque);
        f.DefineNatFn("wrap", n => f.App(f.C("spin"), n), height: 1);

        ExprId wrapped = f.App(f.C("wrap"), f.Lit(Long));
        ExprId spun = f.App(f.C("spin"), f.Lit(Long));

        Assert.True(f.IsDefEqCheaply(wrapped, spun));
        Assert.True(f.IsDefEqCheaply(spun, wrapped));
    }

    /// <summary>The same definition on both sides: the arguments are compared before unfolding.</summary>
    [Fact]
    public void Equal_heights_compare_arguments_first()
    {
        var f = new Fixture();
        f.DefineSpin(height: 1);
        f.DefineNatFn("id", n => n, height: 1);

        Assert.True(f.IsDefEqCheaply(
            f.App(f.C("spin"), f.App(f.C("id"), f.Lit(Long))),
            f.App(f.C("spin"), f.Lit(Long))));
    }

    /// <summary>
    /// When the arguments differ, both sides are unfolded, and the comparison goes on: different
    /// arguments refute nothing.
    /// </summary>
    [Fact]
    public void Equal_heights_unfold_both_when_the_arguments_differ()
    {
        var f = new Fixture();
        f.DefineNatFn("const0", _ => f.C(f.Sub("Nat", "zero")), height: 1);
        f.DefineNatFn("same", n => n, height: 1);

        Assert.True(f.Tc.IsDefEq(f.App(f.C("const0"), f.Lit(1)), f.App(f.C("const0"), f.Lit(2))));
        Assert.False(f.Tc.IsDefEq(f.App(f.C("same"), f.Lit(1)), f.App(f.C("same"), f.Lit(2))));

        // Two different definitions of the same height are unfolded together as well.
        f.DefineNatFn("const0b", _ => f.C(f.Sub("Nat", "zero")), height: 1);
        Assert.True(f.Tc.IsDefEq(f.App(f.C("const0"), f.Lit(1)), f.App(f.C("const0b"), f.Lit(2))));
    }

    /// <summary>
    /// <c>a.1 =?= b.1</c> compares <c>a</c> with <c>b</c> before reducing either projection.
    /// </summary>
    /// <remarks>
    /// Reducing <c>(mkS n).1</c> needs <c>mkS n</c> as a constructor, which takes <c>n</c>
    /// recursor steps. Comparing the projected terms first finds <c>mkS (id n) = mkS n</c>
    /// from the arguments.
    /// </remarks>
    [Fact]
    public void Projections_compare_what_they_project_before_reducing()
    {
        var f = new Fixture();
        ExprId mk = f.C(f.Sub("S", "mk"));
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("mkS"), [], f.Arrow(f.C("Nat"), f.C("S")),
            f.Arena.Lam(f.N("n"), f.C("Nat"),
                f.Spin(f.C("S"), f.Levels.Literal(1), f.App(mk, f.C(f.Sub("Nat", "zero"))), f.Arena.BVar(0))),
            ReducibilityKind.Regular, 1);
        f.DefineNatFn("id", n => n, height: 1);

        ExprId left = f.Arena.Proj(f.N("S"), 0, f.App(f.C("mkS"), f.App(f.C("id"), f.Lit(Long))));
        ExprId right = f.Arena.Proj(f.N("S"), 0, f.App(f.C("mkS"), f.Lit(Long)));

        Assert.True(f.IsDefEqCheaply(left, right));
    }

    /// <summary>A projection of a constructor application still reduces without delta.</summary>
    [Fact]
    public void A_projection_of_a_constructor_still_reduces()
    {
        var f = new Fixture();
        ExprId mk = f.C(f.Sub("S", "mk"));

        Assert.True(f.Tc.IsDefEq(f.Arena.Proj(f.N("S"), 0, f.App(mk, f.Lit(7))), f.Lit(7)));
        Assert.False(f.Tc.IsDefEq(f.Arena.Proj(f.N("S"), 0, f.App(mk, f.Lit(7))), f.Lit(8)));
    }

    /// <summary>A projection names its structure, and a constructor of another one is not projected.</summary>
    /// <remarks>
    /// As Lean's <c>reduce_proj_core</c>: only an ill-typed projection reaches this, since
    /// inference rejects a projection whose structure is not the type of what it projects.
    /// </remarks>
    [Fact]
    public void A_projection_does_not_reduce_on_a_constructor_of_another_structure()
    {
        var f = new Fixture();
        f.Tc.AddInductive(
            new InductiveDecl(f.N("T"), [], f.Type0, 0, 0,
            [new ConstructorDecl(f.Sub("T", "mk"), f.Arrow(f.C("Nat"), f.C("T")))]),
            f.Sub("T", "rec"));

        ExprId wrong = f.Arena.Proj(f.N("T"), 0, f.App(f.C(f.Sub("S", "mk")), f.Lit(7)));

        Assert.Equal(wrong, f.Tc.Whnf(wrong));
        Assert.False(f.Tc.IsDefEq(wrong, f.Lit(7)));
        Assert.False(f.Tc.IsDefEq(
            wrong,
            f.Arena.Proj(f.N("T"), 0, f.App(f.C(f.Sub("S", "mk")), f.App(f.C(f.Sub("S", "mk")), f.Lit(7))))));
    }

    /// <summary>
    /// An argument written <c>eagerReduce _ _</c> has its type compared with arithmetic computed
    /// on terms that have free variables.
    /// </summary>
    /// <remarks>
    /// Outside eager mode, arithmetic inside a comparison is computed on closed terms only, as in
    /// Lean. <c>Nat.add</c> is an axiom here, so <c>2 + (fun _ => 2) x = 4</c> holds only by the
    /// kernel's arithmetic, and only eager mode applies it under the binder for <c>x</c>.
    /// </remarks>
    [Fact]
    public void Eager_mode_computes_arithmetic_on_open_terms()
    {
        var f = new Fixture();
        ExprArena a = f.Arena;
        f.Tc.EagerReduce = f.N("eagerReduce");

        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("eagerReduce"), [],
            a.Forall(f.N("α"), f.Prop, f.Arrow(a.BVar(0), a.BVar(1))), null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("P"), [], f.Arrow(f.C("Nat"), f.Prop), null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("p4"), [], f.App(f.C("P"), f.Lit(4)), null);

        // consume : (x : Nat) → P (2 + (fun _ => 2) x) → Nat
        ExprId twoOf = a.App(a.Lam(f.N("_"), f.C("Nat"), f.Lit(2)), a.BVar(0));
        ExprId sum = f.App(f.C(f.Sub("Nat", "add")), f.Lit(2), twoOf);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("consume"), [],
            a.Forall(f.N("x"), f.C("Nat"), f.Arrow(f.App(f.C("P"), sum), f.C("Nat"))), null);

        ExprId eager = a.Lam(f.N("x"), f.C("Nat"),
            f.App(f.C("consume"), a.BVar(0), f.App(f.C("eagerReduce"), f.App(f.C("P"), f.Lit(4)), f.C("p4"))));
        ExprId plain = a.Lam(f.N("x"), f.C("Nat"), f.App(f.C("consume"), a.BVar(0), f.C("p4")));

        Assert.Throws<TypeCheckException>(() => f.Tc.Infer(plain));
        f.Tc.Infer(eager);
    }

    /// <summary>The same comparison on a closed term needs no eager mode.</summary>
    [Fact]
    public void Arithmetic_on_closed_terms_is_computed_in_a_comparison()
    {
        var f = new Fixture();
        ExprId twoOfFive = f.Arena.App(f.Arena.Lam(f.N("_"), f.C("Nat"), f.Lit(2)), f.Lit(5));

        Assert.True(f.Tc.IsDefEq(f.App(f.C(f.Sub("Nat", "add")), f.Lit(2), twoOfFive), f.Lit(4)));
        Assert.False(f.Tc.IsDefEq(f.App(f.C(f.Sub("Nat", "add")), f.Lit(2), twoOfFive), f.Lit(5)));
    }
}
