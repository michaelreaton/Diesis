// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using Diesis;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// The type checks of an inductive declaration, which the value kernel may make in the session
/// the surrounding declarations share: the declared types, the constructor types with the
/// universe of each field, and the generated recursor types.
/// </summary>
public abstract class InductiveTypeCheckRouteTestsBase(ValueKernelClassGuard guard) : DualKernelTestBase(guard)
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
        public ExprId Type0 => Arena.Sort(Levels.Literal(1));
        public ExprId Type1 => Arena.Sort(Levels.Literal(2));
        public ExprId C(string s) => Arena.Const(N(s), ReadOnlySpan<LevelId>.Empty);
        public ExprId C(NameId n) => Arena.Const(n, ReadOnlySpan<LevelId>.Empty);
        public ExprId Arrow(ExprId from, ExprId to) => Arena.Forall(N("_"), from, to);

        public void AddNat()
        {
            ExprId nat = C("Nat");
            Tc.AddInductive(new InductiveDecl(N("Nat"), [], Type0, 0, 0,
            [
                new ConstructorDecl(Sub("Nat", "zero"), nat),
                new ConstructorDecl(Sub("Nat", "succ"), Arrow(nat, nat)),
            ]), Sub("Nat", "rec"));
        }

        public void AddList()
        {
            ExprArena a = Arena;
            ExprId listOf(uint alpha) => a.App(C("List"), a.BVar(alpha));
            Tc.AddInductive(new InductiveDecl(N("List"), [], Arrow(Type0, Type0), 1, 0,
            [
                new ConstructorDecl(Sub("List", "nil"), a.Forall(N("α"), Type0, listOf(0))),
                new ConstructorDecl(Sub("List", "cons"),
                    a.Forall(N("α"), Type0,
                        a.Forall(N("head"), a.BVar(0),
                            a.Forall(N("tail"), listOf(1), listOf(2))))),
            ]), Sub("List", "rec"));
        }

        /// <summary>
        /// <c>inductive I (n : Nat) : sort | mk : (n : Nat) → Nat → (t : Type) → I n</c>.
        /// The parameter and the first field live in Type, the last field in Type 1.
        /// </summary>
        public InductiveDecl WideLastField(ExprId sort)
        {
            ExprArena a = Arena;
            ExprId ctor = a.Forall(N("n"), C("Nat"),
                a.Forall(N("m"), C("Nat"),
                    a.Forall(N("t"), Type0, a.App(C("I"), a.BVar(2)))));
            return new InductiveDecl(N("I"), [], Arrow(C("Nat"), sort), 1, 0,
                [new ConstructorDecl(Sub("I", "mk"), ctor)]);
        }
    }

    [Fact]
    public void A_constructor_field_that_is_not_a_type_is_rejected_and_nothing_is_admitted()
    {
        var f = NewFixture();
        f.AddNat();
        // mk : Nat.zero → I, whose domain is a number and not a type.
        var decl = new InductiveDecl(f.N("I"), [], f.Type0, 0, 0,
            [new ConstructorDecl(f.Sub("I", "mk"), f.Arrow(f.C(f.Sub("Nat", "zero")), f.C("I")))]);

        Assert.Throws<TypeCheckException>(() => f.Tc.AddInductive(decl, f.Sub("I", "rec")));
        Assert.False(f.Env.Contains(f.N("I")));
        Assert.False(f.Env.Contains(f.Sub("I", "mk")));

        // The name is free again, and a well-formed declaration of it is admitted.
        f.Tc.AddInductive(new InductiveDecl(f.N("I"), [], f.Type0, 0, 0,
            [new ConstructorDecl(f.Sub("I", "mk"), f.C("I"))]), f.Sub("I", "rec"));
        Assert.True(f.Env.Contains(f.Sub("I", "rec")));
    }

    [Fact]
    public void An_inductive_type_that_is_not_a_type_is_rejected()
    {
        var f = NewFixture();
        f.AddNat();
        var decl = new InductiveDecl(f.N("I"), [], f.C(f.Sub("Nat", "zero")), 0, 0, []);
        Assert.ThrowsAny<Exception>(() => f.Tc.AddInductive(decl, f.Sub("I", "rec")));
        Assert.False(f.Env.Contains(f.N("I")));
    }

    [Fact]
    public void The_universe_of_each_field_is_read_after_the_parameters()
    {
        // The parameter and the first field are in Type, which fits; only the last field is
        // too large. Reading the universes from the wrong binder would accept it.
        var f = NewFixture();
        f.AddNat();
        var ex = Assert.Throws<InductiveException>(
            () => f.Tc.AddInductive(f.WideLastField(f.Type0), f.Sub("I", "rec")));
        Assert.Equal(InductiveErrorCode.UniverseTooLarge, ex.Code);
        Assert.False(f.Env.Contains(f.N("I")));
    }

    [Fact]
    public void Fields_that_fit_the_declared_universe_are_admitted()
    {
        var f = NewFixture();
        f.AddNat();
        InductiveDecl decl = f.WideLastField(f.Type1);
        f.Tc.AddInductive(decl, f.Sub("I", "rec"));
        Assert.Equal(decl.Ctors[0].Type, f.Tc.Infer(f.C(f.Sub("I", "mk"))));
    }

    [Fact]
    public void A_withdrawn_type_former_is_not_remembered_with_its_old_type()
    {
        // The first attempt fails after its constructor types were checked, with I in Type.
        var f = NewFixture();
        f.AddNat();
        var wide = new InductiveDecl(f.N("I"), [], f.Type0, 0, 0,
            [new ConstructorDecl(f.Sub("I", "mk"), f.Arrow(f.Type0, f.C("I")))]);
        var ex = Assert.Throws<InductiveException>(() => f.Tc.AddInductive(wide, f.Sub("I", "rec")));
        Assert.Equal(InductiveErrorCode.UniverseTooLarge, ex.Code);

        // The name now stands for a proposition.
        f.Tc.AddInductive(new InductiveDecl(f.N("I"), [], f.Prop, 0, 0,
            [new ConstructorDecl(f.Sub("I", "mk"), f.C("I"))]), f.Sub("I", "rec"));
        f.Tc.AddDeclaration(ConstantKind.Theorem, f.N("t"), [], f.C("I"), f.C(f.Sub("I", "mk")));
        Assert.Throws<TypeCheckException>(() =>
            f.Tc.AddDeclaration(ConstantKind.Definition, f.N("d"), [], f.Type0, f.C("I")));
    }

    [Fact]
    public void A_nested_occurrence_under_a_binder_of_a_field_is_found()
    {
        // node : (Nat → List Tree) → Tree is nested, so it needs names for the extra recursor.
        var f = NewFixture();
        f.AddNat();
        f.AddList();
        ExprArena a = f.Arena;
        ExprId field = f.Arrow(f.C("Nat"), a.App(f.C("List"), f.C("Tree")));
        var decl = new InductiveDecl(f.N("Tree"), [], f.Type0, 0, 0,
            [new ConstructorDecl(f.Sub("Tree", "node"), f.Arrow(field, f.C("Tree")))]);

        var ex = Assert.Throws<InductiveException>(() => f.Tc.AddInductive(decl, f.Sub("Tree", "rec")));
        Assert.Equal(InductiveErrorCode.NotStrictlyPositive, ex.Code);
        Assert.Contains("no names were supplied", ex.Message);

        RecursorMeta[] recursors = f.Tc.AddInductiveFamily([decl], [f.Sub("Tree", "rec")],
            k => f.Sub("Tree", "rec_" + k));
        Assert.Equal(2, recursors.Length);
        Assert.Equal(f.N("List"), recursors[1].InductiveName);
    }

    [Fact]
    public void A_family_not_inside_another_inductive_is_not_nested()
    {
        // A container that does not mention the family and a recursive field under a binder
        // are both ordinary fields.
        var f = NewFixture();
        f.AddNat();
        f.AddList();
        var decl = new InductiveDecl(f.N("T"), [], f.Type0, 0, 0,
        [
            new ConstructorDecl(f.Sub("T", "leaf"), f.Arrow(f.Arena.App(f.C("List"), f.C("Nat")), f.C("T"))),
            new ConstructorDecl(f.Sub("T", "node"), f.Arrow(f.Arrow(f.C("Nat"), f.C("T")), f.C("T"))),
        ]);
        RecursorMeta rec = f.Tc.AddInductive(decl, f.Sub("T", "rec"));
        Assert.Equal(1u, rec.NumMotives);
        Assert.Equal(0u, f.Tc.FindInductive(f.N("T"))!.NumNested);
    }

    [Fact]
    public void A_finite_traversal_budget_keeps_one_counter_for_the_whole_admission()
    {
        var f = NewFixture();
        f.AddNat();
        f.Tc.MaxTraverseStepsPerDeclaration = 1_000_000;
        long before = f.Tc.ValueCheckerDirectCalls;
        f.AddList();
        Assert.Equal(before, f.Tc.ValueCheckerDirectCalls);
    }

    [Fact]
    public void Every_step_of_an_admission_is_drawn_from_one_allowance()
    {
        // The smallest allowance that admits List covers everything the admission burned.
        long Burned(long allowance)
        {
            var f = NewFixture();
            f.AddNat();
            f.Tc.FuelPerDeclaration = allowance;
            long before = f.Tc.FuelBurned;
            try { f.AddList(); }
            catch (BudgetExceededException) { return -1; }
            return f.Tc.FuelBurned - before;
        }

        long low = 1, high = 1 << 20;
        Assert.True(Burned(high) > 0);
        while (low < high)
        {
            long mid = (low + high) / 2;
            if (Burned(mid) >= 0) high = mid; else low = mid + 1;
        }

        Assert.Equal(-1, Burned(low - 1));
        Assert.InRange(Burned(low), 1, low);
    }
}

public sealed class InductiveTypeCheckRouteTests(ValueKernelClassGuard guard) : InductiveTypeCheckRouteTestsBase(guard)
{
    protected override bool UseValueChecker => true;
}

public sealed class InductiveTypeCheckRouteTests_TermKernel(ValueKernelClassGuard guard) : InductiveTypeCheckRouteTestsBase(guard)
{
    protected override bool UseValueChecker => false;
}
