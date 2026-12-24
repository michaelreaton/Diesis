// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Linq;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// Calibration for K-like reduction and the axiom closure.
/// </summary>
/// <remarks>
/// Third instalment of the synthetic set in <c>docs/calibration.md</c>. Both rules here have
/// already been wrong in this kernel once, and in both cases the library corpus did not say so:
/// the K flag disagreed with Lean on 22 recursors while every declaration still checked, and the
/// axiom closure under-reported its dependencies while every closure it printed looked plausible.
///
/// A wrong axiom closure is the worst kind of defect this project can have. The feature exists to
/// answer "does this proof depend on <c>sorryAx</c>", and a closure that under-reports answers
/// "no" convincingly.
/// </remarks>
public abstract class CalibrationRulesTestsBase(ValueKernelClassGuard guard) : DualKernelTestBase(guard)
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
            Tc = new TypeChecker(Env, Arena) { UseValueChecker = useValueChecker };
            Tc.MotiveUniverse = Names.FromParts("u");
        }

        public NameId N(string s) => Names.FromParts(s);
        public NameId Sub(string parent, string child) => Names.Str(N(parent), child);
        public ExprId Prop => Arena.Sort(LevelArena.Zero);
        public ExprId Type(int n) => Arena.Sort(Levels.Literal(n));
        public ExprId C(string s) => Arena.Const(N(s), ReadOnlySpan<LevelId>.Empty);
        public ExprId C(NameId n) => Arena.Const(n, ReadOnlySpan<LevelId>.Empty);
        public ExprId Arrow(ExprId a, ExprId b) => Arena.Forall(N("_"), a, b);

        public void Axiom(string name, ExprId type)
            => Tc.AddDeclaration(ConstantKind.Axiom, N(name), [], type, null);

        public void Carrier(string name)
            => Tc.AddInductive(
                new InductiveDecl(N(name), [], Type(1), 0, 0,
                    [new ConstructorDecl(Sub(name, "mk"), C(name))]),
                Sub(name, "rec"));

        public string[] Closure(string name)
            => Env.AxiomClosure(Arena, N(name)).Select(Names.Format).OrderBy(s => s, StringComparer.Ordinal).ToArray();
    }

    // ---- K-like reduction ------------------------------------------------
    //
    // Criteria 2 and 6. K applies to a proposition with exactly one constructor that has no
    // fields: nothing can be extracted, so any proof is definitionally the canonical one. Widen it
    // by one step in any direction and it becomes unsound or meaningless, so the matrix is run
    // rather than a single point.
    //
    // The field-carrying Prop is the case that matters. This kernel once set K from the
    // subsingleton test — which permits fields that are pinned down by indices — and disagreed
    // with Lean on 22 recursors while the corpus stayed green.

    /// <summary>Sort, constructor count, field count, and whether K may apply.</summary>
    public static TheoryData<int, int, int, bool> KShapes() => new()
    {
        // Prop, one constructor, no fields: K applies. This is Eq.
        { 0, 1, 0, true },
        // Prop, one constructor, WITH a field: it does not. Something could be extracted.
        { 0, 1, 1, false },
        { 0, 1, 2, false },
        // Prop, two constructors: it does not. This is Or.
        { 0, 2, 0, false },
        // Not a proposition: it does not, whatever the shape. These are values.
        { 1, 1, 0, false },
        { 1, 1, 1, false },
        { 2, 1, 0, false },
    };

    [Theory]
    [MemberData(nameof(KShapes))]
    public void K_applies_only_to_a_fieldless_single_constructor_proposition(
        int universe, int ctors, int fields, bool expectK)
    {
        var f = NewFixture();
        f.Carrier("D");

        ExprId sort = universe == 0 ? f.Prop : f.Type(universe);

        var decls = new ConstructorDecl[ctors];
        for (int c = 0; c < ctors; c++)
        {
            ExprId ctorType = f.C("T");
            for (int i = 0; i < fields; i++)
                ctorType = f.Arena.Forall(f.N($"x{i}"), f.C("D"), ctorType);
            decls[c] = new ConstructorDecl(f.Sub("T", $"mk{c}"), ctorType);
        }

        RecursorMeta rec = f.Tc.AddInductive(
            new InductiveDecl(f.N("T"), [], sort, 0, 0, decls), f.Sub("T", "rec"));

        Assert.Equal(expectK, rec.IsK);
    }

    /// <summary>
    /// A proposition whose field is an index still carries a field, so K does not apply.
    /// </summary>
    /// <remarks>
    /// This case is the whole point of the group, and the matrix above cannot replace it. K was
    /// once set from the subsingleton test, which permits a field that is pinned down by an index,
    /// and that disagreed with Lean on 22 recursors. Every type in the matrix has zero indices, so
    /// "no fields" and "subsingleton" coincide there and both rules pass all of it — the matrix
    /// was checked against the reintroduced bug and did not notice.
    ///
    /// Only an INDEXED proposition separates them: `mk (d : D) : T d` is a subsingleton, because
    /// the field is determined, and still has a field, so nothing may be assumed about the proof.
    /// Criterion 4, in the place it is easiest to miss — the discriminating case is absent from an
    /// otherwise thorough matrix.
    /// </remarks>
    [Fact]
    public void K_does_not_apply_to_a_proposition_whose_field_is_an_index()
    {
        var f = NewFixture();
        f.Carrier("D");

        ExprId concl = f.Arena.App(f.C("T"), f.Arena.BVar(0));
        RecursorMeta rec = f.Tc.AddInductive(
            new InductiveDecl(f.N("T"), [], f.Arrow(f.C("D"), f.Prop), 0, 1,
                [new ConstructorDecl(f.Sub("T", "mk"), f.Arena.Forall(f.N("d"), f.C("D"), concl))]),
            f.Sub("T", "rec"));

        Assert.False(rec.IsK);
    }

    // ---- the axiom closure -----------------------------------------------
    //
    // Criterion 4, and the sharpest instance of it in the project. A closure that stops at each
    // axiom it reaches, instead of continuing through that axiom's TYPE, gets the right answer for
    // every axiom whose type mentions nothing — which is most of the axioms anyone writes down by
    // hand, and all of the ones in a small test. The shape that exposes it is an axiom whose type
    // mentions another axiom.

    /// <summary>An axiom's closure includes the axioms its own type depends on.</summary>
    [Fact]
    public void The_closure_follows_an_axioms_type_not_just_its_name()
    {
        var f = NewFixture();

        // A : Prop and B : Prop are axioms. `imp : A -> B` is an axiom whose TYPE mentions both.
        // Assuming `imp` assumes A and B as well, so a closure reporting only `imp` understates
        // what the proof rests on — which is the one thing this feature exists to get right.
        f.Axiom("A", f.Prop);
        f.Axiom("B", f.Prop);
        f.Axiom("imp", f.Arrow(f.C("A"), f.C("B")));

        Assert.Equal(["A", "B", "imp"], f.Closure("imp"));
    }

    /// <summary>The closure reaches through a chain of definitions to the axioms beneath.</summary>
    /// <remarks>
    /// Criterion 6. One hop is the case a naive implementation gets right by accident; the content
    /// of the rule is that it is transitive, so the chain is run at several lengths.
    /// </remarks>
    [Theory]
    [InlineData(1)]
    [InlineData(2)]
    [InlineData(5)]
    [InlineData(12)]
    public void The_closure_is_transitive_through_definitions(int chain)
    {
        var f = NewFixture();
        f.Carrier("D");
        f.Axiom("deep", f.C("D"));

        // d0 := deep, d1 := d0, ... Each is an ordinary definition, so none is itself an axiom
        // and the closure must arrive at `deep` by following values through all of them.
        ExprId value = f.C("deep");
        for (int i = 0; i < chain; i++)
        {
            f.Tc.AddDeclaration(ConstantKind.Definition, f.N($"d{i}"), [], f.C("D"), value);
            value = f.C($"d{i}");
        }

        Assert.Equal(["deep"], f.Closure($"d{chain - 1}"));
    }

    /// <summary>A declaration that depends on nothing assumed has an empty closure.</summary>
    /// <remarks>
    /// Criterion 2, the must-not-report side. A closure that over-reports is as useless as one
    /// that under-reports: if everything depends on everything, nobody reads the answer. Without
    /// this case a closure that simply returned every axiom in the environment would pass all the
    /// cases above.
    /// </remarks>
    [Fact]
    public void A_declaration_resting_on_nothing_assumed_has_an_empty_closure()
    {
        var f = NewFixture();
        f.Carrier("D");

        // Present in the environment but unreachable from `pure`.
        f.Axiom("unrelated", f.C("D"));

        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("pure"), [], f.C("D"), f.C(f.Sub("D", "mk")));

        Assert.Empty(f.Closure("pure"));
    }

    /// <summary>Two branches of a proof both contribute to its closure.</summary>
    /// <remarks>
    /// Criterion 4 once more. A closure that followed only the first dependency of each term would
    /// pass every case above, because each has a single path. This one has two, and the answer is
    /// wrong unless both are walked.
    /// </remarks>
    [Fact]
    public void The_closure_unions_every_branch_of_a_term()
    {
        var f = NewFixture();
        f.Carrier("D");
        f.Axiom("left", f.Arrow(f.C("D"), f.C("D")));
        f.Axiom("right", f.C("D"));

        // `both := left right` mentions one axiom in the function position and another in the
        // argument position.
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("both"), [], f.C("D"),
            f.Arena.App(f.C("left"), f.C("right")));

        Assert.Equal(["left", "right"], f.Closure("both"));
    }
}

public sealed class CalibrationRulesTests(ValueKernelClassGuard guard) : CalibrationRulesTestsBase(guard) { protected override bool UseValueChecker => true; }
public sealed class CalibrationRulesTestsClassic(ValueKernelClassGuard guard) : CalibrationRulesTestsBase(guard) { protected override bool UseValueChecker => false; }
