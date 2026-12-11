using System;
using Diesis;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// The checks on an inductive declaration, each set against the rule in Lean 4.36's
/// <c>inductive.cpp</c> that it reproduces. A test here fails when Diesis is stricter than that
/// rule as well as when it is laxer.
/// </summary>
public sealed class InductiveConformanceTests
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
        var f = new Fixture();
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
        var f = new Fixture();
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
        var f = new Fixture();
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
        var f = new Fixture();
        f.DefineSet();

        // inductive I : Set Nat, declared with one parameter and no indices.
        f.AddNat();
        var ex = Assert.Throws<InductiveException>(() => f.Tc.AddInductive(
            new InductiveDecl(f.N("I"), [], f.App(f.C("Set"), f.C("Nat")), 1, 0, []), f.Sub("I", "rec")));
        Assert.Equal(InductiveErrorCode.BadTelescope, ex.Code);
    }
}
