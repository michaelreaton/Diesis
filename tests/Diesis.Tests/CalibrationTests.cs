// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// The synthetic calibration set: inputs built to catch the kernel out, not to resemble a library.
/// </summary>
/// <remarks>
/// See <c>docs/calibration.md</c> for the rule. In short: a library contains the shapes its authors
/// needed, not the shapes a kernel gets wrong, so checking one measures coverage rather than
/// correctness. An unsound elimination rule passed 3,249 declarations of Lean core here because the
/// one declaration with the dangerous shape happened to wrap its index in an injective function.
///
/// Every case below is adversarial, comes in a must-accept and a must-reject form, asserts *which*
/// check rejected it, and avoids constructions that could pass for the wrong reason.
/// </remarks>
public sealed class CalibrationTests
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
            Tc = new TypeChecker(Env, Arena) { UseValueChecker = false };
            Tc.MotiveUniverse = Names.FromParts("u");
        }

        public NameId N(string s) => Names.FromParts(s);
        public NameId Sub(string parent, string child) => Names.Str(N(parent), child);
        public ExprId Prop => Arena.Sort(LevelArena.Zero);
        public ExprId Type(int n) => Arena.Sort(Levels.Literal(n));
        public ExprId C(string s) => Arena.Const(N(s), ReadOnlySpan<LevelId>.Empty);
        public ExprId C(NameId n) => Arena.Const(n, ReadOnlySpan<LevelId>.Empty);
        public ExprId Arrow(ExprId from, ExprId to) => Arena.Forall(N("_"), from, to);

        /// <summary>Declares a carrier type with one constructor taking no fields.</summary>
        public void Carrier(string name)
        {
            ExprId ty = C(name);
            Tc.AddInductive(
                new InductiveDecl(N(name), [], Type(1), 0, 0,
                    [new ConstructorDecl(Sub(name, "mk"), ty)]),
                Sub(name, "rec"));
        }

        /// <summary>Declares a unary function on a carrier, as an axiom — its body is irrelevant.</summary>
        public void Fn(string name, string carrier)
            => Tc.AddDeclaration(ConstantKind.Axiom, N(name), [], Arrow(C(carrier), C(carrier)), null);
    }

    // ---- 4. no lucky accidents ------------------------------------------
    //
    // The rule under test is whether a non-proof constructor field earns large elimination by
    // being *determined* by an index. The wrapper around the index decides whether the test can
    // see the difference at all, so both are run and they must disagree.

    /// <summary>Index shapes, and whether a correct kernel may eliminate largely through them.</summary>
    public static TheoryData<string, bool> IndexWrappers() => new()
    {
        // The field IS the index: determined, so large elimination is sound. Must accept.
        { "bare", true },
        // The field is wrapped. Whether it is determined depends on the wrapper being injective,
        // which a kernel cannot know — so the rule must refuse regardless. Must reject.
        { "wrapped", false },
    };

    [Theory]
    [MemberData(nameof(IndexWrappers))]
    public void Large_elimination_follows_the_index_not_the_occurrence(string wrapper, bool expectLarge)
    {
        // A Prop indexed by a carrier, whose constructor takes one data field.
        //
        //   bare:     mk (n : D) : P n          -- field is the index
        //   wrapped:  mk (n : D) : P (g n)      -- field merely occurs in the index
        //
        // `g` is opaque. That is the point of case 4 in docs/calibration.md: a concrete injective
        // wrapper such as Int.ofNat makes both the correct and the incorrect rule accept, which is
        // exactly how this bug survived a clean run of Lean core.
        var f = new Fixture();
        f.Carrier("D");
        f.Fn("g", "D");

        ExprId index = wrapper == "bare"
            ? f.Arena.BVar(0)
            : f.Arena.App(f.C("g"), f.Arena.BVar(0));

        ExprId concl = f.Arena.App(f.C("P"), index);
        var decl = new InductiveDecl(f.N("P"), [], f.Arrow(f.C("D"), f.Prop), 0, 1,
            [new ConstructorDecl(f.Sub("P", "mk"), f.Arena.Forall(f.N("n"), f.C("D"), concl))]);

        f.Tc.AddInductive(decl, f.Sub("P", "rec"));

        bool eliminatesLargely = f.Env.Get(f.Sub("P", "rec")).LevelParams.Length > 0;
        Assert.Equal(expectLarge, eliminatesLargely);
    }

    // ---- 2 and 3. both sides, and rejection for the named reason ---------

    /// <summary>A term that is not a type, at a range of universes, may not be a declared type.</summary>
    [Theory]
    [InlineData(0)]
    [InlineData(1)]
    [InlineData(3)]
    [InlineData(17)]
    public void A_declaration_whose_type_is_not_a_sort_is_rejected(int universe)
    {
        var f = new Fixture();
        f.Carrier("D");

        // `D.mk : D` is a value, not a type. Declaring something of type `D.mk` must fail, and
        // must fail as a sort violation rather than for any other reason.
        TypeCheckException ex = Assert.Throws<TypeCheckException>(() =>
            f.Tc.AddDeclaration(ConstantKind.Axiom, f.N($"bad{universe}"), [],
                f.C(f.Sub("D", "mk")), null));

        // The specific message, not merely "something threw". Criterion 3 in docs/calibration.md
        // exists because a case that fails for an unrelated reason is green, looks like coverage,
        // and leaves the rule it was written for untested. This assertion was itself wrong on the
        // first run — it expected the word "sort" — which is the criterion catching its author.
        Assert.Contains("Expected a type", ex.Message, StringComparison.Ordinal);
    }

    /// <summary>The accept side of the same rule, across the same universes.</summary>
    [Theory]
    [InlineData(0)]
    [InlineData(1)]
    [InlineData(3)]
    [InlineData(17)]
    public void A_declaration_whose_type_is_a_sort_is_accepted(int universe)
    {
        var f = new Fixture();
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N($"ok{universe}"), [], f.Type(universe), null);
        Assert.True(f.Env.Contains(f.N($"ok{universe}")));
    }

    /// <summary>A value must have its declared type — checked at several binder depths.</summary>
    [Theory]
    [InlineData(1)]
    [InlineData(2)]
    [InlineData(5)]
    [InlineData(20)]
    public void A_value_of_the_wrong_type_is_rejected_at_any_binder_depth(int depth)
    {
        var f = new Fixture();
        f.Carrier("D");
        f.Carrier("E");

        // `fun _ .. _ => D.mk` declared as `D -> .. -> E`. The mismatch is at the leaf, so the
        // kernel has to carry the disagreement out through `depth` binders to find it.
        ExprId body = f.C(f.Sub("D", "mk"));
        ExprId type = f.C("E");
        for (int i = 0; i < depth; i++)
        {
            body = f.Arena.Lam(f.N($"x{i}"), f.C("D"), body);
            type = f.Arrow(f.C("D"), type);
        }

        TypeCheckException ex = Assert.Throws<TypeCheckException>(() =>
            f.Tc.AddDeclaration(ConstantKind.Definition, f.N($"bad{depth}"), [], type, body));

        Assert.Contains("declared type", ex.Message, StringComparison.OrdinalIgnoreCase);
    }

    /// <summary>The accept side: the same shape, with the types agreeing.</summary>
    [Theory]
    [InlineData(1)]
    [InlineData(2)]
    [InlineData(5)]
    [InlineData(20)]
    public void A_value_of_the_right_type_is_accepted_at_any_binder_depth(int depth)
    {
        var f = new Fixture();
        f.Carrier("D");

        ExprId body = f.C(f.Sub("D", "mk"));
        ExprId type = f.C("D");
        for (int i = 0; i < depth; i++)
        {
            body = f.Arena.Lam(f.N($"x{i}"), f.C("D"), body);
            type = f.Arrow(f.C("D"), type);
        }

        f.Tc.AddDeclaration(ConstantKind.Definition, f.N($"ok{depth}"), [], type, body);
        Assert.True(f.Env.Contains(f.N($"ok{depth}")));
    }

    // ---- 6. fair sized: exercise a rule across its parameter space -------

    /// <summary>
    /// Universe comparison, over every pair in a range rather than at one arbitrary point.
    /// </summary>
    /// <remarks>
    /// `Sort i` is a `Sort (i+1)`, and nothing else. Asserting that for a single `i` tests one
    /// point of a rule whose whole content is how it varies with `i`.
    /// </remarks>
    public static TheoryData<int, int> UniversePairs()
    {
        var data = new TheoryData<int, int>();
        for (int i = 0; i <= 6; i++)
            for (int j = 0; j <= 6; j++)
                data.Add(i, j);
        return data;
    }

    [Theory]
    [MemberData(nameof(UniversePairs))]
    public void A_sort_inhabits_exactly_the_next_sort_up(int i, int j)
    {
        var f = new Fixture();

        // `Sort i : Sort (i+1)`. Declaring `Sort i` at type `Sort j` must be accepted exactly
        // when j = i+1 — universes here are not cumulative.
        bool shouldAccept = j == i + 1;

        if (shouldAccept)
        {
            f.Tc.AddDeclaration(ConstantKind.Definition, f.N($"u{i}_{j}"), [], f.Type(j), f.Type(i));
            Assert.True(f.Env.Contains(f.N($"u{i}_{j}")));
        }
        else
        {
            Assert.Throws<TypeCheckException>(() =>
                f.Tc.AddDeclaration(ConstantKind.Definition, f.N($"u{i}_{j}"), [], f.Type(j), f.Type(i)));
        }
    }

    // ---- 5. no dominant case --------------------------------------------

    /// <summary>
    /// No single calibration case may dominate the set's work.
    /// </summary>
    /// <remarks>
    /// This is the property that makes the set usable for measurement rather than only for
    /// correctness. On the `Init` corpus one accepted declaration accounts for 92% of all
    /// traversal work, so any average over that corpus is a measurement of one proof and a change
    /// improving everything else by half disappears into noise. A calibration set with the same
    /// defect would be no better, so the defect is asserted against here rather than assumed away.
    /// </remarks>
    [Fact]
    public void No_single_calibration_case_dominates_the_measured_work()
    {
        var costs = new List<(string Name, long Steps)>();

        for (int depth = 1; depth <= 24; depth++)
        {
            var f = new Fixture();
            f.Carrier("D");

            ExprId body = f.C(f.Sub("D", "mk"));
            ExprId type = f.C("D");
            for (int i = 0; i < depth; i++)
            {
                body = f.Arena.Lam(f.N($"x{i}"), f.C("D"), body);
                type = f.Arrow(f.C("D"), type);
            }

            long before = Subst.TraverseSteps;
            f.Tc.AddDeclaration(ConstantKind.Definition, f.N($"d{depth}"), [], type, body);
            costs.Add(($"d{depth}", Subst.TraverseSteps - before));
        }

        long total = costs.Sum(c => c.Steps);
        (string Name, long Steps) worst = costs.OrderByDescending(c => c.Steps).First();

        Assert.True(total > 0, "the calibration cases did no measurable work");
        Assert.True(
            worst.Steps * 2 <= total,
            $"'{worst.Name}' is {100.0 * worst.Steps / total:F0}% of the set's work. " +
            "A set with a dominant case measures that case, not the kernel — see docs/calibration.md.");
    }
}
