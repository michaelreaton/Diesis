// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// Projections on the members of a mutual family.
/// </summary>
/// <remarks>
/// Being a structure is a property of a TYPE — one constructor, no indices — and not of the block
/// it was declared in. Mutual recursion is a statement about how the family had to be checked; it
/// says nothing about whether a value of one member can be taken apart.
///
/// An earlier admission path tested <c>types.Length == 1 &amp;&amp; ctors.Length == 1</c>, which
/// reads as "one constructor" and means "the whole family is one type". On the full `Lean`
/// environment that cost 594 declarations. These cases keep the per-member rule.
/// </remarks>
public abstract class MutualStructureTestsBase(ValueKernelClassGuard guard) : DualKernelTestBase(guard)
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
        public NameId Sub(string p, string c) => Names.Str(N(p), c);
        public ExprId Small => Arena.Sort(Levels.Literal(1));
        public ExprId C(string s) => Arena.Const(N(s), ReadOnlySpan<LevelId>.Empty);
        public ExprId C(NameId n) => Arena.Const(n, ReadOnlySpan<LevelId>.Empty);
        public ExprId Arrow(ExprId a, ExprId b) => Arena.Forall(N("_"), a, b);

        /// <summary>An ordinary carrier type, so fields have something to hold.</summary>
        public void Carrier(string name)
            => Tc.AddInductive(
                new InductiveDecl(N(name), [], Small, 0, 0,
                    [new ConstructorDecl(Sub(name, "mk"), C(name))]),
                Sub(name, "rec"));

        public InductiveDecl Type(string name, uint numIndices, params ConstructorDecl[] ctors)
            => new(N(name), [], numIndices == 0 ? Small : Arrow(C("D"), Small), 0, numIndices, ctors);

        public ConstructorDecl Ctor(string ind, string ctor, ExprId type)
            => new(Sub(ind, ctor), type);

        public void Family(params InductiveDecl[] types)
        {
            var recursors = new NameId[types.Length];
            for (int i = 0; i < types.Length; i++) recursors[i] = Names.Str(types[i].Name, "rec");
            Tc.AddInductiveFamily(types, recursors);
        }
    }

    /// <summary>A single-constructor member of a mutual family is still a structure.</summary>
    /// <remarks>
    /// Two types, each with one constructor carrying one field — the shape of
    /// <c>Lean.Meta.Grind.Arith.CommRing.EqCnstr</c>, which is 0 params, 0 indices, 1 constructor
    /// and mutually recursive with <c>EqCnstrProof</c>. Before the fix neither member could be
    /// projected, every projection failed with "is not a single-constructor type and has no
    /// projections", and everything downstream cascaded.
    ///
    /// Both members are checked rather than just the first, because a loop that registered only
    /// <c>types[0]</c> would pass a one-member assertion.
    /// </remarks>
    [Fact]
    public void Every_single_constructor_member_of_a_mutual_family_supports_projections()
    {
        var f = NewFixture();
        f.Carrier("D");

        f.Family(
            f.Type("A", 0, f.Ctor("A", "mk", f.Arrow(f.C("D"), f.C("A")))),
            f.Type("B", 0, f.Ctor("B", "mk", f.Arrow(f.C("D"), f.C("B")))));

        Assert.True(f.Tc.TryStructureConstructor(f.N("A"), out NameId a));
        Assert.Equal(f.Sub("A", "mk"), a);
        Assert.True(f.Tc.TryEtaStructureConstructor(f.N("A"), out _));

        Assert.True(f.Tc.TryStructureConstructor(f.N("B"), out NameId b));
        Assert.Equal(f.Sub("B", "mk"), b);
        Assert.True(f.Tc.TryEtaStructureConstructor(f.N("B"), out _));
    }

    /// <summary>And a projection on such a member can be typed.</summary>
    /// <remarks>
    /// Registration is the mechanism; typing <c>(A.mk d).0</c> is the thing the 594 declarations
    /// needed, and the exact operation the corpus reported failing.
    ///
    /// It asserts <see cref="TypeChecker.Infer"/> rather than <c>Whnf</c>, and the difference is
    /// not cosmetic — the first draft used <c>Whnf</c> and <b>passed against the unfixed
    /// kernel</b>. Reduction finds the constructor through the constructor metadata and never
    /// consults the structure registry, so it worked all along; only inference requires the
    /// registry, which is why the corpus error is "is not a single-constructor type and has no
    /// projections" and not a stuck term. A case that exercises the wrong one of two paths looks
    /// exactly like coverage.
    /// </remarks>
    [Fact]
    public void A_projection_on_a_mutual_family_member_can_be_typed()
    {
        var f = NewFixture();
        f.Carrier("D");

        f.Family(
            f.Type("A", 0, f.Ctor("A", "mk", f.Arrow(f.C("D"), f.C("A")))),
            f.Type("B", 0, f.Ctor("B", "mk", f.Arrow(f.C("D"), f.C("B")))));

        ExprId value = f.Arena.App(f.C(f.Sub("A", "mk")), f.C(f.Sub("D", "mk")));

        Assert.Equal(f.C("D"), f.Tc.Infer(f.Arena.Proj(f.N("A"), 0, value)));
    }

    /// <summary>A member with two constructors is not a structure.</summary>
    /// <remarks>
    /// The must-not side. Registering per member rather than per family is only correct if the
    /// per-member condition is still "one constructor" — a loop that registered every member
    /// unconditionally would pass both cases above and would then let a projection pick a field
    /// off a value that might have been built by the other constructor, which is unsound.
    ///
    /// The family here mixes both: <c>A</c> qualifies and <c>M</c> does not, so a single run
    /// distinguishes "registers per member" from "registers everything".
    /// </remarks>
    [Fact]
    public void A_multi_constructor_member_is_not_registered_as_a_structure()
    {
        var f = NewFixture();
        f.Carrier("D");

        f.Family(
            f.Type("A", 0, f.Ctor("A", "mk", f.Arrow(f.C("D"), f.C("A")))),
            f.Type("M", 0,
                f.Ctor("M", "left", f.Arrow(f.C("D"), f.C("M"))),
                f.Ctor("M", "right", f.Arrow(f.C("D"), f.C("M")))));

        Assert.True(f.Tc.TryStructureConstructor(f.N("A"), out _));
        Assert.False(f.Tc.TryStructureConstructor(f.N("M"), out _));
    }

    /// <summary>An indexed member with one constructor has projections in Lean up to 4.37, and none from 4.38 on.</summary>
    /// <remarks>
    /// The other half of the per-member condition. The type of a field is read off the constructor, whose
    /// arguments are the parameters and the fields. Lean's answers are in the row <c>proj-indexed</c>.
    /// </remarks>
    [Fact]
    public void An_indexed_member_is_registered_as_Lean_does()
    {
        var f = NewFixture();
        f.Carrier("D");

        f.Family(
            f.Type("A", 0, f.Ctor("A", "mk", f.Arrow(f.C("D"), f.C("A")))),
            f.Type("I", 1, f.Ctor("I", "mk",
                f.Arena.Forall(f.N("d"), f.C("D"), f.Arena.App(f.C("I"), f.Arena.BVar(0))))));

        Assert.True(f.Tc.TryStructureConstructor(f.N("A"), out _));
        Assert.Equal(!LeanProfile.Renovated, f.Tc.TryStructureConstructor(f.N("I"), out _));
    }
}

public sealed class MutualStructureTests(ValueKernelClassGuard guard) : MutualStructureTestsBase(guard)
{
    protected override bool UseValueChecker => true;
}

public sealed class MutualStructureTests_TermKernel(ValueKernelClassGuard guard) : MutualStructureTestsBase(guard)
{
    protected override bool UseValueChecker => false;
}
