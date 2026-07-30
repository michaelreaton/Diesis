using System;
using System.Collections.Generic;
using LeanSharp;
using Xunit;

namespace LeanSharp.Tests;

/// <summary>
/// Calibration for iota: recursor computation, and the numeral shortcut around it.
/// </summary>
/// <remarks>
/// Fourth instalment of the synthetic set in <c>docs/calibration.md</c>, and the group where a
/// library corpus is least informative of all. Iota is not checked by a library — it is *used* by
/// one. A recursor that selected the wrong minor premise, or dropped the recursive call, would not
/// produce a wrong answer to a question anyone asked; it would produce a stuck term, and the
/// declaration that used it would simply fail. That looks like a bug somewhere else.
///
/// The literal group at the end is the sharpest thing here. <c>NatOps</c> describes itself as
/// trusted code that "must agree with the unary interpretation exactly", and nothing in the repo
/// checked that claim: <c>Init</c> exercises the accelerated path constantly and the unary path
/// almost never, so the two are never compared on the same input. These cases compare them
/// directly.
/// </remarks>
public sealed class CalibrationIotaTests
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
            Tc = new TypeChecker(Env, Arena);
            Tc.MotiveUniverse = Names.FromParts("u");
        }

        public NameId N(string s) => Names.FromParts(s);
        public NameId Sub(string parent, string child) => Names.Str(N(parent), child);

        /// <summary><c>Sort n</c>. <c>Small</c> is <c>Sort 1</c>, the sort this file works in.</summary>
        public ExprId Small => Arena.Sort(Levels.Literal(1));

        public ExprId C(string s) => Arena.Const(N(s), ReadOnlySpan<LevelId>.Empty);
        public ExprId C(NameId n) => Arena.Const(n, ReadOnlySpan<LevelId>.Empty);
        public ExprId Arrow(ExprId a, ExprId b) => Arena.Forall(N("_"), a, b);

        public ExprId Ax(string name, ExprId type)
        {
            Tc.AddDeclaration(ConstantKind.Axiom, N(name), [], type, null);
            return C(name);
        }

        /// <summary>An opaque result type with two distinguishable inhabitants.</summary>
        public void Result()
            => Tc.AddInductive(
                new InductiveDecl(N("R"), [], Small, 0, 0,
                [
                    new ConstructorDecl(Sub("R", "a"), C("R")),
                    new ConstructorDecl(Sub("R", "b"), C("R")),
                ]),
                Sub("R", "rec"));

        /// <summary>
        /// The recursor of <c>name</c>, at motive universe 1, applied to <paramref name="args"/>.
        /// </summary>
        /// <remarks>
        /// The generated recursor takes its motive universe as a level parameter, so it is
        /// instantiated here rather than left as a parameter — these cases are about reduction,
        /// not about universe polymorphism.
        /// </remarks>
        public ExprId Rec(string name, params ExprId[] args)
        {
            ExprId e = Arena.Const(Sub(name, "rec"), [Levels.Literal(1)]);
            foreach (ExprId arg in args) e = Arena.App(e, arg);
            return e;
        }

        public ExprId Apply(ExprId fn, params ExprId[] args)
        {
            foreach (ExprId arg in args) fn = Arena.App(fn, arg);
            return fn;
        }

        /// <summary>A motive that ignores its argument: <c>fun _ =&gt; R</c>.</summary>
        public ExprId ConstMotive(string ind) => Arena.Lam(N("x"), C(ind), C("R"));
    }

    // ---- selecting the minor premise -------------------------------------
    //
    // Criteria 4 and 6. A recursor applied to a constructor reduces to that constructor's minor
    // premise. With one constructor, "the matching minor" and "the only minor" are the same
    // expression, and a kernel that always took the first would pass. Three constructors, each
    // checked against its own minor, is the smallest shape where the rule has content.

    [Theory]
    [InlineData(0)]
    [InlineData(1)]
    [InlineData(2)]
    public void Iota_selects_the_minor_premise_of_the_constructor_it_was_given(int which)
    {
        var f = new Fixture();
        f.Result();

        // T has three fieldless constructors, so each minor premise is a distinct opaque value
        // and the reduct names which one was chosen.
        f.Tc.AddInductive(
            new InductiveDecl(f.N("T"), [], f.Small, 0, 0,
            [
                new ConstructorDecl(f.Sub("T", "c0"), f.C("T")),
                new ConstructorDecl(f.Sub("T", "c1"), f.C("T")),
                new ConstructorDecl(f.Sub("T", "c2"), f.C("T")),
            ]),
            f.Sub("T", "rec"));

        ExprId m0 = f.Ax("m0", f.C("R"));
        ExprId m1 = f.Ax("m1", f.C("R"));
        ExprId m2 = f.Ax("m2", f.C("R"));
        ExprId[] minors = [m0, m1, m2];

        ExprId major = f.C(f.Sub("T", $"c{which}"));
        ExprId reduced = f.Tc.Whnf(f.Rec("T", f.ConstMotive("T"), m0, m1, m2, major));

        Assert.Equal(minors[which], reduced);
    }

    /// <summary>A recursor applied to something that is not a constructor does not reduce.</summary>
    /// <remarks>
    /// Criterion 2, the must-not-reduce side, and it is not idle: this kernel deliberately
    /// rewrites the major premise before matching — numerals are expanded, subsingletons are
    /// replaced by their canonical constructor, and single-constructor types are eta-expanded.
    /// Every one of those is a licence to treat a non-constructor as a constructor, and each is
    /// sound only under its own precondition. T is a three-constructor data type, so none of them
    /// applies and an opaque inhabitant must leave the application stuck.
    /// </remarks>
    [Fact]
    public void Iota_does_not_fire_on_an_opaque_major_premise()
    {
        var f = new Fixture();
        f.Result();

        f.Tc.AddInductive(
            new InductiveDecl(f.N("T"), [], f.Small, 0, 0,
            [
                new ConstructorDecl(f.Sub("T", "c0"), f.C("T")),
                new ConstructorDecl(f.Sub("T", "c1"), f.C("T")),
                new ConstructorDecl(f.Sub("T", "c2"), f.C("T")),
            ]),
            f.Sub("T", "rec"));

        ExprId m0 = f.Ax("m0", f.C("R"));
        ExprId m1 = f.Ax("m1", f.C("R"));
        ExprId m2 = f.Ax("m2", f.C("R"));
        ExprId opaque = f.Ax("t", f.C("T"));

        ExprId application = f.Rec("T", f.ConstMotive("T"), m0, m1, m2, opaque);
        ExprId reduced = f.Tc.Whnf(application);

        // Still headed by the recursor, and in particular not any of the minor premises.
        Assert.NotEqual(m0, reduced);
        Assert.NotEqual(m1, reduced);
        Assert.NotEqual(m2, reduced);
        Assert.Equal(ExprKind.App, f.Arena.Kind(reduced));
    }

    /// <summary>The constructor's fields are handed to the minor premise.</summary>
    /// <remarks>
    /// Criterion 4. Every case above uses fieldless constructors, where "apply the minor to the
    /// fields" and "return the minor" agree because there are no fields. A kernel that selected
    /// the right minor and then stopped would pass all of them.
    /// </remarks>
    [Fact]
    public void Iota_applies_the_minor_premise_to_the_constructors_fields()
    {
        var f = new Fixture();
        f.Result();

        // `T.mk : R -> R -> T`, so the two fields are visible in the reduct and distinguishable
        // from each other — a kernel that passed them in the wrong order would be caught too.
        f.Tc.AddInductive(
            new InductiveDecl(f.N("T"), [], f.Small, 0, 0,
            [
                new ConstructorDecl(f.Sub("T", "mk"),
                    f.Arrow(f.C("R"), f.Arrow(f.C("R"), f.C("T")))),
            ]),
            f.Sub("T", "rec"));

        ExprId minor = f.Ax("m", f.Arrow(f.C("R"), f.Arrow(f.C("R"), f.C("R"))));
        ExprId x = f.C(f.Sub("R", "a"));
        ExprId y = f.C(f.Sub("R", "b"));

        ExprId major = f.Apply(f.C(f.Sub("T", "mk")), x, y);
        ExprId reduced = f.Tc.Whnf(f.Rec("T", f.ConstMotive("T"), minor, major));

        Assert.Equal(f.Apply(minor, x, y), reduced);
    }

    /// <summary>A recursive field arrives with the recursive call alongside it.</summary>
    /// <remarks>
    /// This is the content of iota that the cases above cannot reach, and the one a kernel is most
    /// likely to get subtly wrong: the minor premise of a recursive constructor receives the field
    /// *and* the result of recursing on it. Drop the recursive call and every non-recursive case
    /// still passes, while every proof by induction stops dead somewhere far from here.
    ///
    /// `M` is Nat's shape without Nat's name, so no literal acceleration is in play — this is the
    /// structural path on its own, which the next group then compares the numeral path against.
    /// </remarks>
    [Fact]
    public void Iota_passes_the_recursive_call_to_the_minor_premise()
    {
        var f = new Fixture();
        f.Result();

        f.Tc.AddInductive(
            new InductiveDecl(f.N("M"), [], f.Small, 0, 0,
            [
                new ConstructorDecl(f.Sub("M", "zero"), f.C("M")),
                new ConstructorDecl(f.Sub("M", "succ"), f.Arrow(f.C("M"), f.C("M"))),
            ]),
            f.Sub("M", "rec"));

        ExprId zero = f.C(f.Sub("M", "zero"));
        ExprId succ = f.C(f.Sub("M", "succ"));
        ExprId mz = f.Ax("mz", f.C("R"));
        ExprId ms = f.Ax("ms", f.Arrow(f.C("M"), f.Arrow(f.C("R"), f.C("R"))));

        ExprId one = f.Arena.App(succ, zero);
        ExprId reduced = f.Tc.Whnf(f.Rec("M", f.ConstMotive("M"), mz, ms, one));

        // `ms zero (M.rec ... zero)`: the field, then the recursion on it. The second argument is
        // an unreduced recursor application, which is what makes this iota rather than recursion —
        // whnf stops at the head and does not evaluate arguments.
        ExprId expected = f.Apply(ms, zero, f.Rec("M", f.ConstMotive("M"), mz, ms, zero));
        Assert.Equal(expected, reduced);
    }

    // ---- numerals against the unary interpretation ------------------------
    //
    // Criterion 4, and the one place in this kernel where two independent implementations of the
    // same function exist and can be run against each other. `Nat` literals are held as numerals
    // and reduced by native arithmetic; the same values also exist as `succ` chains, which reduce
    // by ordinary iota. NatOps' own documentation says the two "must agree exactly".
    //
    // A library does not test this, because a library never writes the unary form. `Init` builds
    // numerals and consumes numerals; the two paths meet only where an exported proof happens to
    // force it, which the corpus does not systematically do.

    /// <summary>A synthetic Nat, wired into the literal acceleration.</summary>
    private static Fixture NatFixture()
    {
        var f = new Fixture();
        f.Result();

        f.Tc.AddInductive(
            new InductiveDecl(f.N("Nat"), [], f.Small, 0, 0,
            [
                new ConstructorDecl(f.Sub("Nat", "zero"), f.C("Nat")),
                new ConstructorDecl(f.Sub("Nat", "succ"), f.Arrow(f.C("Nat"), f.C("Nat"))),
            ]),
            f.Sub("Nat", "rec"));

        f.Tc.SetNatOps(new NatOps
        {
            Zero = f.Sub("Nat", "zero"),
            Succ = f.Sub("Nat", "succ"),
        });

        // A numeral's own type has to be nameable before anything can be inferred about it.
        // Omitting this does not make the numeral cases fail — it makes them THROW, which xUnit
        // reports as a failure either way. The first run of this group looked like a defect in
        // both directions at once (a numeral unequal to its own unary form, and equal to its
        // neighbour's), which is not a shape any single bug produces. It was one exception
        // wearing two costumes. There is a `String` here only because the same call registers
        // both; no case in this file uses one.
        f.Tc.SetLiteralTypes(f.N("Nat"), f.N("String"));

        return f;
    }

    /// <summary>The unary form of a number, built one constructor at a time.</summary>
    private static ExprId Unary(Fixture f, int n)
    {
        ExprId e = f.C(f.Sub("Nat", "zero"));
        ExprId succ = f.C(f.Sub("Nat", "succ"));
        for (int i = 0; i < n; i++) e = f.Arena.App(succ, e);
        return e;
    }

    /// <summary>A numeral and its unary form are interchangeable under the recursor.</summary>
    /// <remarks>
    /// Criterion 6, over a range rather than at a point. Zero is the boundary — a numeral zero
    /// must become the *zero constructor* and not a successor of anything — and one is where an
    /// expansion that is off by a single step first shows. The larger values run the same
    /// comparison deep enough that a shortcut taken only near the base case would be visible.
    /// </remarks>
    [Theory]
    [InlineData(0)]
    [InlineData(1)]
    [InlineData(2)]
    [InlineData(5)]
    [InlineData(17)]
    public void A_numeral_and_its_unary_form_recurse_alike(int n)
    {
        Fixture f = NatFixture();

        ExprId mz = f.Ax("mz", f.C("R"));
        ExprId ms = f.Ax("ms", f.Arrow(f.C("Nat"), f.Arrow(f.C("R"), f.C("R"))));
        ExprId motive = f.ConstMotive("Nat");

        ExprId viaLiteral = f.Rec("Nat", motive, mz, ms, f.Arena.NatLit((ulong)n));
        ExprId viaUnary = f.Rec("Nat", motive, mz, ms, Unary(f, n));

        Assert.True(f.Tc.IsDefEq(viaLiteral, viaUnary));
    }

    /// <summary>Different numbers do not become equal by passing through the numeral path.</summary>
    /// <remarks>
    /// Criterion 2. Every case above asserts that two things ARE equal, and a kernel whose
    /// numeral handling collapsed everything to the same term would pass all of them. The pairs
    /// are adjacent, because an off-by-one in expansion is the failure that would produce this.
    /// </remarks>
    [Theory]
    [InlineData(0, 1)]
    [InlineData(1, 2)]
    [InlineData(4, 5)]
    [InlineData(16, 17)]
    public void Adjacent_numbers_do_not_recurse_alike(int n, int m)
    {
        Fixture f = NatFixture();

        ExprId mz = f.Ax("mz", f.C("R"));
        ExprId ms = f.Ax("ms", f.Arrow(f.C("Nat"), f.Arrow(f.C("R"), f.C("R"))));
        ExprId motive = f.ConstMotive("Nat");

        ExprId viaLiteral = f.Rec("Nat", motive, mz, ms, f.Arena.NatLit((ulong)n));
        ExprId viaUnary = f.Rec("Nat", motive, mz, ms, Unary(f, m));

        Assert.False(f.Tc.IsDefEq(viaLiteral, viaUnary));
    }

    /// <summary>The numeral zero reduces to the zero branch, not to a successor branch.</summary>
    /// <remarks>
    /// Stated separately from the agreement cases above because it names the answer rather than
    /// comparing two paths. If both paths were wrong in the same direction — an expansion that
    /// turned 0 into <c>succ</c> of something, used by both — the agreement cases would stay
    /// green. Two implementations agreeing is only evidence when at least one is pinned down.
    /// </remarks>
    [Fact]
    public void The_numeral_zero_takes_the_zero_branch()
    {
        Fixture f = NatFixture();

        ExprId mz = f.Ax("mz", f.C("R"));
        ExprId ms = f.Ax("ms", f.Arrow(f.C("Nat"), f.Arrow(f.C("R"), f.C("R"))));

        ExprId reduced = f.Tc.Whnf(
            f.Rec("Nat", f.ConstMotive("Nat"), mz, ms, f.Arena.NatLit(0UL)));

        Assert.Equal(mz, reduced);
    }
}
