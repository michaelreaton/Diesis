// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// The checks on an inductive declaration, each set against the rule in Lean 4.36's
/// <c>inductive.cpp</c> that it reproduces. A test here fails when Diesis is stricter than that
/// rule as well as when it is laxer.
/// </summary>
public abstract class InductiveConformanceTestsBase(ValueKernelClassGuard guard) : DualKernelTestBase(guard)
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
        public NameId Sub(string parent, string child) => Names.Str(N(parent), child);
        public ExprId Prop => Arena.Sort(LevelArena.Zero);
        public ExprId Type0 => Arena.Sort(Levels.Literal(1));
        public ExprId Type1 => Arena.Sort(Levels.Literal(2));
        public ExprId C(string s) => Arena.Const(N(s), ReadOnlySpan<LevelId>.Empty);
        public ExprId C(NameId n) => Arena.Const(n, ReadOnlySpan<LevelId>.Empty);
        public ExprId V(uint index) => Arena.BVar(index);
        public ExprId Arrow(ExprId from, ExprId to) => Arena.Forall(N("_"), from, to);
        public ExprId Pi(string name, ExprId domain, ExprId body) => Arena.Forall(N(name), domain, body);
        public ExprId Lam(string name, ExprId domain, ExprId body) => Arena.Lam(N(name), domain, body);
        public ExprId App(ExprId f, params ExprId[] args)
        {
            foreach (ExprId arg in args) f = Arena.App(f, arg);
            return f;
        }

        public void Define(string name, ExprId type, ExprId value)
            => Tc.AddDeclaration(ConstantKind.Definition, N(name), [], type, value);

        public void AddNat()
        {
            ExprId nat = C("Nat");
            Tc.AddInductive(new InductiveDecl(N("Nat"), [], Type0, 0, 0,
            [
                new ConstructorDecl(Sub("Nat", "zero"), nat),
                new ConstructorDecl(Sub("Nat", "succ"), Arrow(nat, nat)),
            ]), Sub("Nat", "rec"));
        }

        /// <summary><c>def Set (α : Type) : Type := α → Prop</c></summary>
        public void DefineSet()
            => Define("Set", Arrow(Type0, Type0), Lam("α", Type0, Arrow(V(0), Prop)));

        /// <summary>
        /// <c>def Presieve (X : Type) : Type 1 := ∀ ⦃Y : Type⦄, Set (Y → X)</c>, Mathlib's
        /// shape: the type of an inductive predicate whose two indices are behind two
        /// definitions, the second reached only after the first index is opened.
        /// </summary>
        public void DefinePresieve()
        {
            DefineSet();
            Define("Presieve", Arrow(Type0, Type1),
                Lam("X", Type0, Pi("Y", Type0, App(C("Set"), Arrow(V(0), V(2))))));
        }
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void A_loose_index_is_rejected_before_processing_an_inductive_family(bool inConstructor)
    {
        var f = NewFixture();
        NameId name = f.N("Box"), mk = f.Sub("Box", "mk"), rec = f.Sub("Box", "rec");
        var invalid = new InductiveDecl(name, [], inConstructor ? f.Type0 : f.V(0), 0, 0,
            [new ConstructorDecl(mk, inConstructor ? f.Arrow(f.V(0), f.C(name)) : f.C(name))]);
        var error = Assert.Throws<TypeCheckException>(() => f.Tc.AddInductive(invalid, rec));
        Assert.Contains(inConstructor ? "Loose bound variable in a constructor" : "Loose bound variable in an inductive",
            error.Message, StringComparison.Ordinal);

        // The failed attempt did not leave a name behind. A bound index is legal.
        f.Tc.AddInductive(new InductiveDecl(name, [], f.Type1, 0, 0,
            [new ConstructorDecl(mk, f.Pi("A", f.Type0, f.Arrow(f.V(0), f.C(name))))]), rec);
        Assert.Equal(f.Type1, f.Tc.Infer(f.C(name)));
    }

    // ---- check_inductive_types: the type is read modulo weak head normal form ---------

    /// <summary>
    /// <c>inductive ofArrows (X ι) (Y : ι → Type) (f : ∀ i, Y i → X) : Presieve X
    /// | mk (i : ι) : ofArrows X ι Y f (Y i) (f i)</c>
    /// </summary>
    /// <remarks>
    /// Lean's <c>check_inductive_types</c> puts the type in weak head normal form before and
    /// after every binder while it counts parameters and indices, so <c>Presieve X</c> supplies
    /// two indices. Mathlib's <c>CategoryTheory.Presieve.ofArrows</c> is declared this way and
    /// was rejected with "declared 4 parameters and 2 indices but the type has 4 leading
    /// binders".
    /// </remarks>
    [Fact]
    public void Indices_behind_a_definition_are_counted_after_reduction()
    {
        var f = NewFixture();
        f.DefinePresieve();

        // Parameters X ι Y f, as bound variables seen from inside all four.
        ExprId yFamily(uint iota) => f.Arrow(f.V(iota), f.Type0);

        // ∀ (X : Type) (ι : Type) (Y : ι → Type) (f : ∀ i : ι, Y i → X), Presieve X
        ExprId fType = f.Pi("i", f.V(1), f.Arrow(f.App(f.V(1), f.V(0)), f.V(4)));
        ExprId type = f.Pi("X", f.Type0, f.Pi("ι", f.Type0, f.Pi("Y", yFamily(0),
            f.Pi("f", fType, f.App(f.C("Presieve"), f.V(3))))));

        // ∀ X ι Y f (i : ι), ofArrows X ι Y f (Y i) (f i)
        ExprId conclusion = f.App(f.C("ofArrows"), f.V(4), f.V(3), f.V(2), f.V(1),
            f.App(f.V(2), f.V(0)), f.App(f.V(1), f.V(0)));
        ExprId ctorType = f.Pi("X", f.Type0, f.Pi("ι", f.Type0, f.Pi("Y", yFamily(0),
            f.Pi("f", fType, f.Pi("i", f.V(2), conclusion)))));

        RecursorMeta rec = f.Tc.AddInductive(
            new InductiveDecl(f.N("ofArrows"), [], type, 4, 2,
                [new ConstructorDecl(f.Sub("ofArrows", "mk"), ctorType)]),
            f.Sub("ofArrows", "rec"));

        Assert.Equal(2u, rec.NumIndices);
        Assert.Equal(1u, rec.CtorFieldCounts[0]);

        // The motive is over the two indices exposed by reduction and the major premise.
        ConstantInfo recursor = f.Env.Get(f.Sub("ofArrows", "rec"));
        ExprId motive = recursor.Type;
        for (int i = 0; i < 4; i++) motive = f.Arena.BindingBody(motive);
        motive = f.Arena.BindingDomain(motive);
        int arity = 0;
        while (f.Arena.Kind(motive) == ExprKind.ForallE)
        {
            arity++;
            motive = f.Arena.BindingBody(motive);
        }
        Assert.Equal(3, arity);
    }

    /// <summary>A member of a mutual family other than the first is read the same way.</summary>
    /// <remarks>
    /// For every type but the first, <c>check_inductive_types</c> compares the parameters by
    /// definitional equality after weak head normalisation, and counts the indices after it.
    /// Here <c>B : Fam</c> with <c>def Fam := Type → Type → Type</c> has one parameter and
    /// one index, neither written out.
    /// </remarks>
    [Fact]
    public void A_later_member_of_a_family_may_hide_its_parameters_and_indices()
    {
        var f = NewFixture();
        f.Define("Fam", f.Type1, f.Arrow(f.Type0, f.Arrow(f.Type0, f.Type0)));

        RecursorMeta[] recursors = f.Tc.AddInductiveFamily(
        [
            // A (α : Type) : Type | mk : A α
            new InductiveDecl(f.N("A"), [], f.Arrow(f.Type0, f.Type0), 1, 0,
                [new ConstructorDecl(f.Sub("A", "mk"), f.Pi("α", f.Type0, f.App(f.C("A"), f.V(0))))]),

            // B : Fam | mk : ∀ α, A α → B α α
            new InductiveDecl(f.N("B"), [], f.C("Fam"), 1, 1,
                [new ConstructorDecl(f.Sub("B", "mk"), f.Pi("α", f.Type0,
                    f.Arrow(f.App(f.C("A"), f.V(0)), f.App(f.C("B"), f.V(1), f.V(1)))))]),
        ],
        [f.Sub("A", "rec"), f.Sub("B", "rec")]);

        Assert.Equal(1u, recursors[1].NumIndices);
        Assert.Equal([0], recursors[1].RecursiveFields[0]);
    }

    /// <summary>The indices of a type hidden behind a definition are still counted exactly.</summary>
    [Fact]
    public void A_wrong_index_count_is_still_rejected_after_reduction()
    {
        var f = NewFixture();
        f.DefineSet();

        // inductive I (α : Type) : Set α, declared with no indices: Set α has one.
        ExprId type = f.Pi("α", f.Type0, f.App(f.C("Set"), f.V(0)));
        var ex = Assert.Throws<InductiveException>(() => f.Tc.AddInductive(
            new InductiveDecl(f.N("I"), [], type, 1, 0, []), f.Sub("I", "rec")));
        Assert.Equal(InductiveErrorCode.BadTelescope, ex.Code);
    }

    /// <summary>
    /// The parameters of the first type must be written out: Lean takes them from the type as
    /// written before anything else (<c>get_params</c> in <c>elim_nested_inductive_fn</c>).
    /// </summary>
    [Fact]
    public void Parameters_of_the_first_type_must_be_written_out()
    {
        var f = NewFixture();
        f.DefineSet();

        // inductive I : Set Nat, declared with one parameter and no indices.
        f.AddNat();
        var ex = Assert.Throws<InductiveException>(() => f.Tc.AddInductive(
            new InductiveDecl(f.N("I"), [], f.App(f.C("Set"), f.C("Nat")), 1, 0, []), f.Sub("I", "rec")));
        Assert.Equal(InductiveErrorCode.BadTelescope, ex.Code);
    }

    // ---- check_constructors: constructors are admitted together, after all are checked --

    /// <summary>
    /// <c>inductive I | a : I | b : (fun _ : I => Nat) I.a → I</c>
    /// </summary>
    /// <remarks>
    /// Lean checks every constructor type before it declares any constructor
    /// (<c>check_constructors</c>, then <c>declare_constructors</c>), so a constructor type
    /// cannot mention a sibling constructor: the constant is unknown when it is checked.
    /// </remarks>
    [Fact]
    public void A_constructor_type_cannot_mention_another_constructor()
    {
        var f = NewFixture();
        f.AddNat();
        ExprId i = f.C("I");
        ExprId field = f.App(f.Lam("x", i, f.C("Nat")), f.C(f.Sub("I", "a")));

        Assert.Throws<TypeCheckException>(() => f.Tc.AddInductive(
            new InductiveDecl(f.N("I"), [], f.Type0, 0, 0,
            [
                new ConstructorDecl(f.Sub("I", "a"), i),
                new ConstructorDecl(f.Sub("I", "b"), f.Arrow(field, i)),
            ]),
            f.Sub("I", "rec")));
    }

    /// <summary>The same in a mutual family: no constructor exists while any is checked.</summary>
    [Fact]
    public void A_constructor_in_a_family_cannot_mention_a_constructor_of_another_member()
    {
        var f = NewFixture();
        f.AddNat();
        ExprId field = f.App(f.Lam("x", f.C("A"), f.C("Nat")), f.C(f.Sub("A", "mk")));

        Assert.Throws<TypeCheckException>(() => f.Tc.AddInductiveFamily(
        [
            new InductiveDecl(f.N("A"), [], f.Type0, 0, 0, [new ConstructorDecl(f.Sub("A", "mk"), f.C("A"))]),
            new InductiveDecl(f.N("B"), [], f.Type0, 0, 0,
                [new ConstructorDecl(f.Sub("B", "mk"), f.Arrow(field, f.C("B")))]),
        ],
        [f.Sub("A", "rec"), f.Sub("B", "rec")]));
    }

    // ---- a declaration that fails leaves the environment as it was ---------------------

    /// <summary>
    /// A rejected inductive must not leave its type former or its earlier constructors behind.
    /// </summary>
    /// <remarks>
    /// Lean adds an inductive declaration to a copy of the environment and keeps the copy only
    /// when every check passes. Diesis admitted the type former, and each constructor as it
    /// was checked, into the one environment it has and kept them when a later check failed.
    /// </remarks>
    [Fact]
    public void A_rejected_inductive_leaves_nothing_behind()
    {
        var f = NewFixture();
        ExprId bad = f.C("Bad");

        // inductive Bad | ok : Bad | mk : (Bad → Bad) → Bad      -- not positive
        var ex = Assert.Throws<InductiveException>(() => f.Tc.AddInductive(
            new InductiveDecl(f.N("Bad"), [], f.Type0, 0, 0,
            [
                new ConstructorDecl(f.Sub("Bad", "ok"), bad),
                new ConstructorDecl(f.Sub("Bad", "mk"), f.Arrow(f.Arrow(bad, bad), bad)),
            ]),
            f.Sub("Bad", "rec")));
        Assert.Equal(InductiveErrorCode.NotStrictlyPositive, ex.Code);

        Assert.False(f.Env.Contains(f.N("Bad")));
        Assert.False(f.Env.Contains(f.Sub("Bad", "ok")));
        Assert.Null(f.Tc.FindConstructor(f.Sub("Bad", "ok")));
        Assert.Null(f.Tc.FindInductive(f.N("Bad")));

        // The name is free again, and a valid declaration of it is admitted.
        f.Tc.AddInductive(new InductiveDecl(f.N("Bad"), [], f.Type0, 0, 0,
            [new ConstructorDecl(f.Sub("Bad", "ok"), bad)]), f.Sub("Bad", "rec"));
        Assert.NotNull(f.Tc.FindRecursor(f.Sub("Bad", "rec")));
    }

    /// <summary>The same for a mutual family that fails on its second member.</summary>
    [Fact]
    public void A_rejected_family_leaves_nothing_behind()
    {
        var f = NewFixture();
        ExprId a = f.C("A");
        ExprId b = f.C("B");

        Assert.Throws<InductiveException>(() => f.Tc.AddInductiveFamily(
        [
            new InductiveDecl(f.N("A"), [], f.Type0, 0, 0, [new ConstructorDecl(f.Sub("A", "mk"), f.Arrow(b, a))]),
            new InductiveDecl(f.N("B"), [], f.Type0, 0, 0,
                [new ConstructorDecl(f.Sub("B", "mk"), f.Arrow(f.Arrow(a, b), b))]),
        ],
        [f.Sub("A", "rec"), f.Sub("B", "rec")]));

        foreach (NameId name in new[] { f.N("A"), f.N("B"), f.Sub("A", "mk"), f.Sub("B", "mk") })
            Assert.False(f.Env.Contains(name));
        Assert.Null(f.Tc.FindConstructor(f.Sub("A", "mk")));
    }

    /// <summary>
    /// A caller that rejects a family after the kernel admitted it, as the driver does when the
    /// export states a recursor the family does not have, can withdraw it again.
    /// </summary>
    [Fact]
    public void An_admission_that_is_not_committed_is_withdrawn()
    {
        var f = NewFixture();
        using (f.Tc.OpenAdmission())
        {
            f.AddNat();
            Assert.True(f.Env.Contains(f.Sub("Nat", "rec")));
        }

        Assert.False(f.Env.Contains(f.N("Nat")));
        Assert.False(f.Env.Contains(f.Sub("Nat", "succ")));
        Assert.Null(f.Tc.FindRecursor(f.Sub("Nat", "rec")));

        using (InductiveAdmission admission = f.Tc.OpenAdmission())
        {
            f.AddNat();
            admission.Commit();
        }

        Assert.True(f.Env.Contains(f.Sub("Nat", "rec")));
    }

    /// <summary>
    /// What the kernel keeps from one declaration to the next about a term (the type of a
    /// constant instance, the checked type of a closed term) goes with a withdrawn constant the
    /// term names. Otherwise a later declaration of the same name would be answered with the
    /// withdrawn one's types.
    /// </summary>
    [Fact]
    public void A_withdrawn_declaration_takes_the_types_kept_about_it()
    {
        var f = NewFixture();
        ExprId zero = f.C(f.Sub("Nat", "zero"));
        ExprId one = f.App(f.C(f.Sub("Nat", "succ")), zero);

        using (f.Tc.OpenAdmission())
        {
            f.AddNat();
            Assert.Equal(f.C("Nat"), f.Tc.Infer(zero));
            Assert.Equal(f.C("Nat"), f.Tc.Infer(one));
        }

        // The same names, declared otherwise: zero : Other and succ : Other -> Other.
        ExprId other = f.C("Other");
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("Other"), [], f.Type0, null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("Nat"), [], f.Type0, null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.Sub("Nat", "zero"), [], other, null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.Sub("Nat", "succ"), [], f.Arrow(other, other), null);

        Assert.Equal(other, f.Tc.Infer(zero));
        Assert.Equal(other, f.Tc.Infer(one));
    }

    /// <summary>
    /// The same for the type of a universe instance of a withdrawn constant when that type was
    /// made after the open mark, which is where the instances met while checking usually are.
    /// A family of the same name admitted next, with another type, has its own instance types.
    /// </summary>
    [Fact]
    public void A_withdrawn_declaration_takes_the_instance_types_made_while_it_was_there()
    {
        var f = NewFixture();
        NameId v = f.N("v");
        LevelId param = f.Levels.Param(v);

        // A declaration first, so that a mark has been opened and what is made from here on is
        // above it.
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("Other"), [], f.Type0, null);

        ExprId family = f.Arena.Const(f.N("P"), [param]);
        ExprId atOne = f.Arena.Const(f.N("P"), [f.Levels.Literal(1)]);

        // P.{v} : Sort (v + 1), so P.{1} : Sort 2.
        using (f.Tc.OpenAdmission())
        {
            f.Tc.AddInductive(new InductiveDecl(f.N("P"), [v], f.Arena.Sort(f.Levels.Succ(param)), 0, 0,
                [new ConstructorDecl(f.Sub("P", "mk"), family)]), f.Sub("P", "rec"));
            Assert.Equal(f.Arena.Sort(f.Levels.Literal(2)), f.Tc.Infer(atOne));
        }

        // P.{v} : Sort (v + 2), so P.{1} : Sort 3.
        using InductiveAdmission admission = f.Tc.OpenAdmission();
        f.Tc.AddInductive(new InductiveDecl(f.N("P"), [v], f.Arena.Sort(f.Levels.Succ(f.Levels.Succ(param))), 0, 0,
            [new ConstructorDecl(f.Sub("P", "mk"), family)]), f.Sub("P", "rec"));
        Assert.Equal(f.Arena.Sort(f.Levels.Literal(3)), f.Tc.Infer(atOne));
        admission.Commit();
    }

    /// <summary>
    /// A term recorded in <c>_verifiedTerms</c> while an inductive family was provisionally admitted
    /// must not stay verified after <c>Withdraw</c>: re-admitting the same name with an incompatible
    /// parameter type must reject the now ill-typed application rather than skipping argument checks
    /// via <c>InferOnly</c>.
    /// </summary>
    [Fact]
    public void A_withdrawn_declaration_clears_verified_terms()
    {
        var f = NewFixture();
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("A"), [], f.Type0, null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("a"), [], f.C("A"), null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("B"), [], f.Type0, null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("use"), [], f.Arrow(f.Type0, f.Type0), null);

        ExprId ia = f.App(f.C("I"), f.C("a"));
        ExprId useIa = f.App(f.C("use"), ia);

        using (f.Tc.OpenAdmission())
        {
            f.Tc.AddInductive(new InductiveDecl(
                f.N("I"), [], f.Arrow(f.C("A"), f.Type0), 1, 0,
                [new ConstructorDecl(f.Sub("I", "mk"),
                    f.Pi("x", f.C("A"), f.App(f.C("I"), f.V(0))))]), f.Sub("I", "rec"));
            // Checking `use (I a)` checks `I a` bidirectionally against `Type`, recording `I a` in _verifiedTerms.
            Assert.Equal(f.Type0, f.Tc.Infer(useIa));
        }

        // Re-admit `I : B -> Type`, so `I a` is now ill-typed (`a : A`, not `B`).
        f.Tc.AddInductive(new InductiveDecl(
            f.N("I"), [], f.Arrow(f.C("B"), f.Type0), 1, 0,
            [new ConstructorDecl(f.Sub("I", "mk"),
                f.Pi("x", f.C("B"), f.App(f.C("I"), f.V(0))))]), f.Sub("I", "rec"));

        Assert.Throws<TypeCheckException>(() => f.Tc.Infer(ia));
        Assert.Throws<TypeCheckException>(() => f.Tc.Infer(useIa));
    }

    // ---- check_uniform_ind_occs: every occurrence as written takes the parameters --------

    /// <summary>
    /// <c>inductive I (α : Type) | mk : (fun _ : Type => Nat) (I Nat) → I α</c>
    /// </summary>
    /// <remarks>
    /// Weak head normalisation erases <c>I Nat</c> before positivity looks at the field, so
    /// no later check sees it. Lean 4.36 rejects it first, in <c>check_uniform_ind_occs</c>:
    /// every occurrence of a type being declared, in a constructor type as written, must be
    /// applied to the declaration's parameters and universe parameters.
    /// </remarks>
    [Fact]
    public void An_occurrence_with_other_parameters_is_rejected_even_where_reduction_erases_it()
    {
        var f = NewFixture();
        f.AddNat();
        ExprId field = f.App(f.Lam("_", f.Type0, f.C("Nat")), f.App(f.C("I"), f.C("Nat")));

        var ex = Assert.Throws<InductiveException>(() => f.Tc.AddInductive(
            new InductiveDecl(f.N("I"), [], f.Arrow(f.Type0, f.Type0), 1, 0,
                [new ConstructorDecl(f.Sub("I", "mk"),
                    f.Pi("α", f.Type0, f.Arrow(field, f.App(f.C("I"), f.V(1)))))]),
            f.Sub("I", "rec")));
        Assert.Equal(InductiveErrorCode.NonUniformOccurrence, ex.Code);
    }

    /// <summary>The same rule for the universe arguments of an occurrence.</summary>
    [Fact]
    public void An_occurrence_at_other_universe_arguments_is_rejected()
    {
        var f = NewFixture();
        f.AddNat();
        NameId u = f.N("v");
        LevelId uLevel = f.Levels.Param(u);
        ExprId sortU = f.Arena.Sort(f.Levels.Succ(uLevel));
        ExprId atZero = f.Arena.Const(f.N("I"), [LevelArena.Zero]);
        ExprId atU = f.Arena.Const(f.N("I"), [uLevel]);
        ExprId field = f.App(f.Lam("_", f.Type0, f.C("Nat")), atZero);

        var ex = Assert.Throws<InductiveException>(() => f.Tc.AddInductive(
            new InductiveDecl(f.N("I"), [u], sortU, 0, 0,
                [new ConstructorDecl(f.Sub("I", "mk"), f.Arrow(field, atU))]),
            f.Sub("I", "rec")));
        Assert.Equal(InductiveErrorCode.NonUniformOccurrence, ex.Code);
    }

    /// <summary>A nested occurrence must also pass the family's own parameters.</summary>
    /// <remarks>
    /// The Arena's <c>corner-cases/nested-nonuniform-param</c>: the parameters of the
    /// occurrence inside the container are dropped when the auxiliary type is built, so a
    /// constant there would escape every other check.
    /// </remarks>
    [Fact]
    public void A_nested_occurrence_with_other_parameters_is_rejected()
    {
        var f = NewFixture();
        f.AddNat();

        // inductive Box (α : Type) : Type | mk : Box α          (stores nothing)
        f.Tc.AddInductive(new InductiveDecl(f.N("Box"), [], f.Arrow(f.Type0, f.Type0), 1, 0,
            [new ConstructorDecl(f.Sub("Box", "mk"), f.Pi("α", f.Type0, f.App(f.C("Box"), f.V(0))))]),
            f.Sub("Box", "rec"));

        // inductive E (n : Nat) : Type | mk : Box (E Nat.zero) → E n
        ExprId eZero = f.App(f.C("E"), f.C(f.Sub("Nat", "zero")));
        var ex = Assert.Throws<InductiveException>(() => f.Tc.AddInductiveFamily(
            [new InductiveDecl(f.N("E"), [], f.Arrow(f.C("Nat"), f.Type0), 1, 0,
                [new ConstructorDecl(f.Sub("E", "mk"),
                    f.Pi("n", f.C("Nat"), f.Arrow(f.App(f.C("Box"), eZero), f.App(f.C("E"), f.V(1)))))])],
            [f.Sub("E", "rec")],
            k => f.Sub("E", "rec_" + k)));
        Assert.Equal(InductiveErrorCode.NonUniformOccurrence, ex.Code);
    }

    // ---- mk_rec_rules: the computation rules an export states are compared ---------------

    /// <summary>
    /// Lean's rules for <c>Nat.rec</c>, written as Lean writes them, are the derived ones, and
    /// a rule that computes something else is not, even when it is well typed.
    /// </summary>
    /// <remarks>
    /// The driver compared the constructor and field count of each stated rule and never its
    /// right-hand side, so an export could state any rule at all. Reduction uses only the
    /// derived rules, so such a rule could not be used; but Lean's checker refuses an export
    /// whose recursor is not the one the declaration has, and so must Diesis.
    /// </remarks>
    [Fact]
    public void The_stated_computation_rules_must_be_the_derived_ones()
    {
        var f = NewFixture();
        f.AddNat();
        RecursorMeta rec = f.Tc.FindRecursor(f.Sub("Nat", "rec"))!;
        ExprArena a = f.Arena;
        LevelId u = f.Levels.Param(f.N("u"));
        ExprId nat = f.C("Nat");
        ExprId succ = f.C(f.Sub("Nat", "succ"));
        ExprId natRec = a.Const(f.Sub("Nat", "rec"), [u]);

        // fun (motive : Nat → Sort u) (zero : motive Nat.zero)
        //     (succ : (n : Nat) → motive n → motive (Nat.succ n)) => <body>
        ExprId motiveType = f.Arrow(nat, a.Sort(u));
        ExprId zeroType = f.App(f.V(0), f.C(f.Sub("Nat", "zero")));
        ExprId succType = f.Pi("n", nat, f.Arrow(f.App(f.V(2), f.V(0)), f.App(f.V(3), f.App(succ, f.V(1)))));
        ExprId rule(ExprId body) => f.Lam("motive", motiveType, f.Lam("zero", zeroType, f.Lam("succ", succType, body)));

        // ... (n : Nat) => succ n (Nat.rec motive zero succ n)
        ExprId recursiveCall(ExprId major) => f.App(natRec, f.V(3), f.V(2), f.V(1), major);
        ExprId succRule(ExprId body) => rule(f.Lam("n", nat, body));
        ExprId leanSucc = succRule(f.App(f.V(1), f.V(0), recursiveCall(f.V(0))));

        Assert.True(f.Tc.RuleMatches(rec, 0, rule(f.V(1))));
        Assert.True(f.Tc.RuleMatches(rec, 1, leanSucc));

        // A binder type written differently is another rule, though definitionally equal: Lean
        // compares the rules a file states as they are written.
        ExprId identityOnSorts = f.Lam("T", f.Type1, f.V(0));
        ExprId respelled = f.Lam("motive", f.App(identityOnSorts, motiveType),
            f.Lam("zero", zeroType, f.Lam("succ", succType, f.V(1))));
        Assert.True(f.Tc.IsDefEq(respelled, rule(f.V(1))));
        Assert.False(f.Tc.RuleMatches(rec, 0, respelled));

        // The zero case returned for every successor, which nat-rec-rules in the Arena uses.
        Assert.False(f.Tc.RuleMatches(rec, 1, succRule(f.V(2))));

        // The induction hypothesis taken at the wrong argument.
        Assert.False(f.Tc.RuleMatches(rec, 1,
            succRule(f.App(f.V(1), f.V(0), recursiveCall(f.C(f.Sub("Nat", "zero")))))));

        // A body that is definitionally equal and not the same term is not the derived rule:
        // bodies are compared as terms, so proof irrelevance cannot make a different rule pass.
        ExprId wrapped = f.App(f.Lam("x", f.App(f.V(3), f.App(succ, f.V(0))), f.V(0)),
            f.App(f.V(1), f.V(0), recursiveCall(f.V(0))));
        Assert.True(f.Tc.IsDefEq(succRule(wrapped), leanSucc));
        Assert.False(f.Tc.RuleMatches(rec, 1, succRule(wrapped)));
    }

    /// <summary>
    /// The recursor is written as Lean writes it: annotation gadgets stripped from the type of
    /// each binder, nothing else unfolded, and binder annotations from <c>infer_implicit</c>.
    /// </summary>
    /// <remarks>
    /// Diesis put parameter types in weak head normal form and made every parameter and index
    /// implicit. The result was definitionally equal to Lean's recursor and not the same term,
    /// for 22 of Init's 607 recursors (F-001). Lean strips <c>outParam</c> and the other
    /// gadgets from the type of every local it builds (<c>mk_local_decl_for</c>), keeps a
    /// definition such as <c>Set α</c> folded, and leaves a strict-implicit index strict.
    /// </remarks>
    [Fact]
    public void The_recursor_is_written_as_Lean_writes_it()
    {
        var f = NewFixture();
        TestBuiltins.Reserve(f.Names, f.Arena, f.Tc);
        f.DefineSet();

        // outParam.{u} (α : Sort u) : Sort u := α, as Lean's core library declares it, so that
        // the kernel admits it as the built-in and strips it.
        NameId u = f.N("u");
        ExprId sortU = f.Arena.Sort(f.Levels.Param(u));
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("outParam"), [u],
            f.Arena.Forall(f.N("α"), sortU, sortU), f.Arena.Lam(f.N("α"), sortU, f.V(0)),
            ReducibilityKind.Regular, 1);
        Assert.True(f.Tc.IsTrustedBuiltin(f.N("outParam")));

        // inductive I (α : outParam Type) (s : Set α) : ∀ ⦃x : α⦄, Prop | mk (a : α) : I α s a
        ExprId alphaType = f.Arena.App(f.Arena.Const(f.N("outParam"), [f.Levels.Literal(2)]), f.Type0);
        ExprId type = f.Pi("α", alphaType, f.Pi("s", f.App(f.C("Set"), f.V(0)),
            f.Arena.Forall(f.N("x"), f.V(1), f.Prop, BinderInfo.StrictImplicit)));
        ExprId ctor = f.Pi("α", alphaType, f.Pi("s", f.App(f.C("Set"), f.V(0)),
            f.Pi("a", f.V(1), f.App(f.C("I"), f.V(2), f.V(1), f.V(0)))));
        f.Tc.AddInductive(new InductiveDecl(f.N("I"), [], type, 2, 1,
            [new ConstructorDecl(f.Sub("I", "mk"), ctor)]), f.Sub("I", "rec"));

        ExprId rec = f.Env.Get(f.Sub("I", "rec")).Type;
        ExprArena a = f.Arena;

        // {α : Type} {s : Set α} {motive : ...} (mk : ...) ⦃x : α⦄ (t : I α s x)
        Assert.Equal(f.Type0, a.BindingDomain(rec));
        Assert.Equal(BinderInfo.Implicit, a.Binder(rec));
        rec = a.BindingBody(rec);
        Assert.Equal(f.App(f.C("Set"), f.V(0)), a.BindingDomain(rec));
        Assert.Equal(BinderInfo.Implicit, a.Binder(rec));
        rec = a.BindingBody(rec);
        Assert.Equal(BinderInfo.Implicit, a.Binder(rec));
        rec = a.BindingBody(rec);
        Assert.Equal(BinderInfo.Default, a.Binder(rec));
        rec = a.BindingBody(rec);
        Assert.Equal(BinderInfo.StrictImplicit, a.Binder(rec));
        rec = a.BindingBody(rec);
        Assert.Equal(BinderInfo.Default, a.Binder(rec));
    }

    /// <summary>The motive of a type without constructors stays explicit, as in Lean.</summary>
    [Fact]
    public void The_motive_of_an_empty_type_is_explicit()
    {
        var f = NewFixture();
        f.Tc.AddInductive(new InductiveDecl(f.N("Empty"), [], f.Type0, 0, 0, []), f.Sub("Empty", "rec"));
        Assert.Equal(BinderInfo.Default, f.Arena.Binder(f.Env.Get(f.Sub("Empty", "rec")).Type));
    }

    // ---- is_rec: structure eta follows Lean's syntactic recursion flag ------------------

    /// <summary>
    /// <c>structure S where x : (fun _ : Type => Nat) S</c> has no structure eta.
    /// </summary>
    /// <remarks>
    /// Lean grants structure eta to a non-recursive structure, and decides recursion
    /// syntactically (<c>is_rec</c>: a declared type occurs in the domain of a constructor
    /// binder as written), not by positivity after reduction. Here reduction erases the only
    /// occurrence, so positivity sees no recursive field, while Lean's flag, which the export
    /// also carries, says the structure is recursive. The Arena's
    /// <c>corner-cases/vanishing-occurrence</c> has this shape.
    /// </remarks>
    [Fact]
    public void A_structure_whose_field_mentions_it_only_in_an_erased_position_has_no_eta()
    {
        var f = NewFixture();
        f.AddNat();
        ExprId s = f.C("S");
        ExprId field = f.App(f.Lam("_", f.Type0, f.C("Nat")), s);

        RecursorMeta rec = f.Tc.AddInductive(
            new InductiveDecl(f.N("S"), [], f.Type0, 0, 0,
                [new ConstructorDecl(f.Sub("S", "mk"), f.Arrow(field, s))]),
            f.Sub("S", "rec"));

        Assert.Empty(rec.RecursiveFields[0]);
        Assert.False(f.Tc.TryEtaStructureConstructor(f.N("S"), out _));
    }

    /// <summary>
    /// A stated rule that is the derived one with other binder annotations is the same rule, and
    /// the annotations do not let a different rule through.
    /// </summary>
    /// <remarks>
    /// Annotations take no part in typing or reduction, and the export writes one term for terms
    /// that differ only there. The comparison has to accept them without a conversion check and
    /// still refuse a body, a constant or a binder kind that is not the derived one.
    /// </remarks>
    [Fact]
    public void A_stated_rule_with_other_binder_annotations_is_the_derived_rule()
    {
        var f = NewFixture();
        f.AddNat();
        RecursorMeta rec = f.Tc.FindRecursor(f.Sub("Nat", "rec"))!;
        ExprArena a = f.Arena;
        LevelId u = f.Levels.Param(f.N("u"));
        ExprId nat = f.C("Nat");
        ExprId succ = f.C(f.Sub("Nat", "succ"));
        ExprId natRec = a.Const(f.Sub("Nat", "rec"), [u]);

        ExprId motiveType = f.Arrow(nat, a.Sort(u));
        ExprId zeroType = f.App(f.V(0), f.C(f.Sub("Nat", "zero")));
        // The binder of the successor case's type, written implicit and strict implicit.
        ExprId succType(BinderInfo info, BinderInfo domainInfo) => a.Forall(f.N("n"), nat,
            a.Forall(f.N("_"), f.App(f.V(2), f.V(0)), f.App(f.V(3), f.App(succ, f.V(1))), domainInfo), info);
        ExprId rule(BinderInfo motiveInfo, BinderInfo succInfo, BinderInfo succDomainInfo, ExprId body)
            => a.Lam(f.N("motive"), motiveType,
                a.Lam(f.N("zero"), zeroType,
                    a.Lam(f.N("succ"), succType(succInfo, succDomainInfo), body, succInfo), BinderInfo.Implicit),
                motiveInfo);
        ExprId succBody(ExprId inner) => a.Lam(f.N("n"), nat, inner, BinderInfo.StrictImplicit);
        ExprId recursiveCall(ExprId major) => f.App(natRec, f.V(3), f.V(2), f.V(1), major);

        ExprId respelledZero = rule(BinderInfo.Implicit, BinderInfo.Default, BinderInfo.Default, f.V(1));
        Assert.True(f.Tc.RuleMatches(rec, 0, respelledZero));
        Assert.True(f.Tc.RuleMatches(rec, 0,
            rule(BinderInfo.InstImplicit, BinderInfo.StrictImplicit, BinderInfo.Implicit, f.V(1))));

        ExprId derivedSucc = succBody(f.App(f.V(1), f.V(0), recursiveCall(f.V(0))));
        Assert.True(f.Tc.RuleMatches(rec, 1,
            rule(BinderInfo.Implicit, BinderInfo.StrictImplicit, BinderInfo.Implicit, derivedSucc)));

        // The same annotations around a rule that is not the derived one.
        Assert.False(f.Tc.RuleMatches(rec, 1,
            rule(BinderInfo.Implicit, BinderInfo.StrictImplicit, BinderInfo.Implicit, succBody(f.V(2)))));
        Assert.False(f.Tc.RuleMatches(rec, 1,
            rule(BinderInfo.Implicit, BinderInfo.StrictImplicit, BinderInfo.Implicit,
                succBody(f.App(f.V(1), f.V(0), recursiveCall(f.C(f.Sub("Nat", "zero"))))))));
        Assert.False(f.Tc.RuleMatches(rec, 0,
            rule(BinderInfo.Implicit, BinderInfo.Default, BinderInfo.Default, f.V(0))));
    }

    /// <summary>
    /// What an earlier admission found out about the terms that mention a type must not carry
    /// over to the next one, which declares other types.
    /// </summary>
    [Fact]
    public void A_term_that_mentioned_an_earlier_family_does_not_make_a_later_field_recursive()
    {
        var f = NewFixture();
        f.AddNat();
        ExprId earlier = f.C("A");
        ExprId arrow = f.Arrow(earlier, earlier);
        f.Tc.AddInductive(new InductiveDecl(f.N("A"), [], f.Type0, 0, 0,
            [new ConstructorDecl(f.Sub("A", "mk"), arrow)]), f.Sub("A", "rec"));

        // The field A -> A mentions A, which is not being declared here.
        RecursorMeta rec = f.Tc.AddInductive(new InductiveDecl(f.N("B"), [], f.Type0, 0, 0,
            [new ConstructorDecl(f.Sub("B", "mk"), f.Arrow(arrow, f.C("B")))]), f.Sub("B", "rec"));
        Assert.Empty(rec.RecursiveFields[0]);
        // Nor does it make the structure recursive, which would take away its eta.
        Assert.True(f.Tc.TryEtaStructureConstructor(f.N("B"), out _));

        // And an occurrence behind a definition that unfolds to the type is still found.
        f.Define("Id", f.Arrow(f.Type0, f.Type0), f.Lam("T", f.Type0, f.V(0)));
        RecursorMeta viaDefinition = f.Tc.AddInductive(new InductiveDecl(f.N("C"), [], f.Type0, 0, 0,
            [new ConstructorDecl(f.Sub("C", "mk"), f.Arrow(f.App(f.C("Id"), f.C("C")), f.C("C")))]), f.Sub("C", "rec"));
        Assert.Equal(0, Assert.Single(viaDefinition.RecursiveFields[0]));

        // Under an arrow, behind the same definition, it is not strictly positive.
        var ex = Assert.Throws<InductiveException>(() => f.Tc.AddInductive(
            new InductiveDecl(f.N("D"), [], f.Type0, 0, 0,
                [new ConstructorDecl(f.Sub("D", "mk"),
                    f.Arrow(f.App(f.C("Id"), f.Arrow(f.C("D"), f.C("Nat"))), f.C("D")))]), f.Sub("D", "rec")));
        Assert.Equal(InductiveErrorCode.NotStrictlyPositive, ex.Code);
    }
}

public sealed class InductiveConformanceTests(ValueKernelClassGuard guard) : InductiveConformanceTestsBase(guard)
{
    protected override bool UseValueChecker => true;
}

public sealed class InductiveConformanceTests_TermKernel(ValueKernelClassGuard guard) : InductiveConformanceTestsBase(guard)
{
    protected override bool UseValueChecker => false;
}
