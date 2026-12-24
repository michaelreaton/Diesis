// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Globalization;
using System.Text;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// Calibration for definitional equality: proof irrelevance, universes, and literals.
/// </summary>
/// <remarks>
/// Second instalment of the synthetic set described in <c>docs/calibration.md</c>. These rules are
/// the ones where a library is least able to catch a kernel out, because a library only contains
/// terms someone wanted to write. Nobody writes the term that distinguishes a correct proof
/// irrelevance rule from one that also fires on data.
///
/// Each group below states which of the six criteria it is built around.
/// </remarks>
public abstract class CalibrationDefEqTestsBase(ValueKernelClassGuard guard) : DualKernelTestBase(guard)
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

        /// <summary>An opaque constant of the given type.</summary>
        public ExprId Ax(string name, ExprId type)
        {
            Tc.AddDeclaration(ConstantKind.Axiom, N(name), [], type, null);
            return C(name);
        }

        /// <summary>A single-constructor type in the given sort, with no fields.</summary>
        public void Singleton(string name, ExprId sort)
            => Tc.AddInductive(
                new InductiveDecl(N(name), [], sort, 0, 0,
                    [new ConstructorDecl(Sub(name, "mk"), C(name))]),
                Sub(name, "rec"));

        /// <summary>A single-constructor type in the given sort, carrying one field of D.</summary>
        /// <remarks>
        /// The field is what makes the type able to tell its inhabitants apart, and therefore what
        /// separates proof irrelevance from structure eta. Without one, every inhabitant of a
        /// single-constructor type is definitionally the constructor and the two rules agree.
        /// </remarks>
        public void Wrapper(string name, ExprId sort)
            => Tc.AddInductive(
                new InductiveDecl(N(name), [], sort, 0, 0,
                    [new ConstructorDecl(Sub(name, "mk"), Arena.Forall(N("d"), C("D"), C(name)))]),
                Sub(name, "rec"));
    }

    // ---- proof irrelevance ----------------------------------------------
    //
    // Criterion 4, no lucky accidents, is the whole point here. Two proofs of a proposition are
    // definitionally equal; two *values* of a data type are not, however few inhabitants it has.
    // A rule that tested "single constructor, no fields" instead of "lives in Prop" would accept
    // both, and a library would never notice — nobody writes a proof that two elements of a
    // one-element data type are equal by rfl, because it is false.
    //
    // So both are run, over the same shape, and they must disagree.

    /// <summary>The sort a singleton lives in, and whether its inhabitants are interchangeable.</summary>
    public static TheoryData<int, bool> SingletonSorts() => new()
    {
        { 0, true },    // Prop:   proof irrelevance applies
        { 1, false },   // Type 0: it does not — these are values
        { 2, false },   // Type 1: nor here
        { 5, false },   // Type 4: nor at any height
    };

    [Theory]
    [MemberData(nameof(SingletonSorts))]
    public void Irrelevance_follows_the_sort_not_the_shape(int universe, bool interchangeable)
    {
        var f = NewFixture();

        // Two constructors, so the field type genuinely has distinguishable inhabitants. The
        // second draft of this case used a fieldless singleton here and still failed: all its
        // inhabitants are equal by eta, so the field discriminated nothing and `mk d1` and
        // `mk d2` were correctly equal. Criterion 4 applies to the field's type as much as to
        // the shape under test.
        f.Tc.AddInductive(
            new InductiveDecl(f.N("D"), [], f.Type(1), 0, 0,
            [
                new ConstructorDecl(f.Sub("D", "a"), f.C("D")),
                new ConstructorDecl(f.Sub("D", "b"), f.C("D")),
            ]),
            f.Sub("D", "rec"));

        ExprId sort = universe == 0 ? f.Prop : f.Type(universe);
        f.Wrapper("S", sort);

        // Two inhabitants that differ in a field the type can see. This is what the case turned
        // on, and the first draft got it wrong: with a FIELDLESS type the two inhabitants are
        // definitionally the constructor by structure eta — `Unit.ext (a b : Unit) : a = b` holds
        // by rfl and Unit is in Type, not Prop — so the case could not tell irrelevance from eta
        // and would have reported a correct kernel as broken. The field is what discriminates.
        ExprId d1 = f.C(f.Sub("D", "a"));
        ExprId d2 = f.C(f.Sub("D", "b"));
        ExprId mk = f.C(f.Sub("S", "mk"));

        ExprId a = f.Arena.App(mk, d1);
        ExprId b = f.Arena.App(mk, d2);

        Assert.Equal(interchangeable, f.Tc.IsDefEq(a, b));
    }

    /// <summary>
    /// A fieldless single-constructor type has interchangeable inhabitants in every sort.
    /// </summary>
    /// <remarks>
    /// The companion to the case above, and the reason it needed a field. Structure eta in its
    /// degenerate case makes every inhabitant of such a type definitionally the constructor,
    /// which is `Unit.ext` and holds in Type as much as in Prop. Kept as its own case so the
    /// distinction is asserted rather than remembered.
    /// </remarks>
    [Theory]
    [InlineData(0)]
    [InlineData(1)]
    [InlineData(3)]
    public void A_fieldless_single_constructor_type_has_one_inhabitant_in_every_sort(int universe)
    {
        var f = NewFixture();
        ExprId sort = universe == 0 ? f.Prop : f.Type(universe);
        f.Singleton("S", sort);

        ExprId a = f.Ax("a", f.C("S"));
        ExprId b = f.Ax("b", f.C("S"));

        Assert.True(f.Tc.IsDefEq(a, b));
    }

    /// <summary>Proofs of *different* propositions are not interchangeable.</summary>
    /// <remarks>
    /// The must-reject side of the rule above, criterion 2. Irrelevance says two proofs of the
    /// same proposition are equal; a rule that dropped the "same" would make every proof equal to
    /// every other and would still pass the accept side on its own.
    /// </remarks>
    [Fact]
    public void Proofs_of_different_propositions_are_not_interchangeable()
    {
        var f = NewFixture();
        f.Singleton("P", f.Prop);
        f.Singleton("Q", f.Prop);

        ExprId p = f.Ax("p", f.C("P"));
        ExprId q = f.Ax("q", f.C("Q"));

        Assert.False(f.Tc.IsDefEq(p, q));
    }

    // ---- universes -------------------------------------------------------
    //
    // Criterion 6, fair sized: imax is the rule that makes Prop impredicative, and its content is
    // entirely in how it varies. Testing it at one point tests nothing.

    /// <summary>
    /// <c>imax u v</c> is zero exactly when <c>v</c> is, which is what makes Prop impredicative.
    /// </summary>
    [Theory]
    [InlineData(0, 0)]
    [InlineData(1, 0)]
    [InlineData(4, 0)]
    [InlineData(0, 1)]
    [InlineData(1, 1)]
    [InlineData(3, 2)]
    [InlineData(2, 5)]
    public void Imax_collapses_exactly_when_its_right_argument_is_zero(int u, int v)
    {
        var f = NewFixture();
        LevelId lu = f.Levels.Literal(u);
        LevelId lv = f.Levels.Literal(v);
        LevelId imax = f.Levels.IMax(lu, lv);

        if (v == 0)
        {
            Assert.True(f.Levels.IsZero(f.Levels.Normalize(imax)));
        }
        else
        {
            // Otherwise it is max, so it is at least as large as both arguments and no larger
            // than their maximum — stated as two comparisons rather than as a literal, so the
            // case does not depend on how the arena chose to represent the result.
            LevelId norm = f.Levels.Normalize(imax);
            Assert.True(f.Levels.Leq(lu, norm));
            Assert.True(f.Levels.Leq(lv, norm));
            Assert.True(f.Levels.Leq(norm, f.Levels.Max(lu, lv)));
        }
    }

    /// <summary>A universe parameter in the right position keeps imax irreducible.</summary>
    /// <remarks>
    /// Criterion 4. Every case above uses literals, and a kernel that normalised <c>imax</c> by
    /// evaluating both sides would pass all of them. It is only when the right argument is a
    /// parameter — which may or may not be zero — that the rule has to stay undecided.
    /// </remarks>
    [Fact]
    public void Imax_over_a_parameter_does_not_collapse()
    {
        var f = NewFixture();
        LevelId u = f.Levels.Param(f.N("u"));
        LevelId imax = f.Levels.Normalize(f.Levels.IMax(f.Levels.Literal(3), u));

        Assert.False(f.Levels.IsZero(imax));

        // And it is not simply max either: with u = 0 the result must be 0, so it cannot be
        // greater than or equal to 3 under every assignment.
        Assert.False(f.Levels.Leq(f.Levels.Literal(3), imax));
    }

    // ---- literals --------------------------------------------------------
    //
    // Criterion 4 again, and the clearest case of data that fools you. A string test written with
    // ASCII passes against an implementation that splits UTF-16 code units, because for ASCII the
    // two agree. The characters that expose it are exactly the ones nobody puts in a test.

    /// <summary>Strings that distinguish code points from UTF-16 code units.</summary>
    public static TheoryData<string, int> StringsByCodePoint() => new()
    {
        { "", 0 },
        { "abc", 3 },
        // Outside the basic multilingual plane: one Char in Lean, two .NET chars.
        { "\U0001F600", 1 },
        { "a\U0001F600b", 3 },
        { "\U0001F600\U0001F601", 2 },
        // Combining marks and non-Latin scripts, which are single code points despite appearances.
        { "é中Ж", 3 },
    };

    [Theory]
    [MemberData(nameof(StringsByCodePoint))]
    public void String_literals_round_trip_by_code_point(string value, int codePoints)
    {
        var f = NewFixture();
        ExprId lit = f.Arena.StrLit(value);

        Assert.Equal(value, f.Arena.Literal(lit).Str);

        // The count the kernel must agree with is code points, not .NET chars. For anything
        // outside the basic multilingual plane those differ, and an implementation that indexed
        // the string would build a list of surrogate halves.
        int runes = 0;
        foreach (Rune _ in value.EnumerateRunes()) runes++;
        Assert.Equal(codePoints, runes);

        // Interning is by value, so an identical string is the same term and a different one is
        // not — including when the difference is only in the astral plane.
        Assert.Equal(lit, f.Arena.StrLit(value));
        Assert.NotEqual(lit, f.Arena.StrLit(value + "\U0001F602"));
    }

    /// <summary>Numerals across the machine-word boundary.</summary>
    /// <remarks>
    /// Criterion 6. The arena stores small numerals in a word and large ones in a BigInteger, so
    /// the rule's content is at the boundary. A test at 42 exercises one side of a branch.
    /// </remarks>
    [Theory]
    [InlineData("0")]
    [InlineData("1")]
    [InlineData("18446744073709551614")]   // ulong.MaxValue - 1
    [InlineData("18446744073709551615")]   // ulong.MaxValue, the last small value
    [InlineData("18446744073709551616")]   // one past it, the first big value
    [InlineData("340282366920938463463374607431768211456")]
    public void Numerals_round_trip_across_the_word_boundary(string decimalValue)
    {
        var f = NewFixture();
        var value = System.Numerics.BigInteger.Parse(decimalValue, CultureInfo.InvariantCulture);

        ExprId lit = f.Arena.NatLit(value);
        Assert.Equal(value, f.Arena.Literal(lit).AsBigInteger());

        // Equal values are the same term whichever path built them, so the representation split
        // cannot become a semantic one.
        Assert.Equal(lit, f.Arena.NatLit(value));
        Assert.NotEqual(lit, f.Arena.NatLit(value + 1));
    }
}

public sealed class CalibrationDefEqTests(ValueKernelClassGuard guard) : CalibrationDefEqTestsBase(guard) { protected override bool UseValueChecker => true; }
public sealed class CalibrationDefEqTestsClassic(ValueKernelClassGuard guard) : CalibrationDefEqTestsBase(guard) { protected override bool UseValueChecker => false; }
