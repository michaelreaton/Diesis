// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Numerics;
using Diesis.Ref;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// The kernel sets no ceiling on how long a declaration may take; a caller may ask for one, and
/// a declaration that reaches it is declined. Both halves are checked here.
/// </summary>
public abstract class CheckingCeilingTestsBase(ValueKernelClassGuard guard) : DualKernelTestBase(guard)
{

    private Fixture NewFixture(bool withNat = true) => new(UseValueChecker, withNat);

    private sealed class Fixture
    {
        public NameTable Names { get; } = new();
        public LevelArena Levels { get; } = new();
        public ExprArena Arena { get; }
        public Env Env { get; } = new();
        public TypeChecker Tc { get; }

        public Fixture(bool useValueChecker, bool withNat = true)
        {
            Arena = new ExprArena(Levels);
            Tc = new TypeChecker(Env, Arena) { UseValueChecker = useValueChecker };
            Tc.MotiveUniverse = Names.FromParts("u");
            if (!withNat) return;

            // Declared as the built-in, so that numerals have their type.
            TestBuiltins.Reserve(Names, Arena, Tc);
            Tc.AddInductive(NatDecl(), Sub("Nat", "rec"));
        }

        public InductiveDecl NatDecl() => new(N("Nat"), [], Arena.Sort(Levels.Literal(1)), 0, 0,
        [
            new ConstructorDecl(Sub("Nat", "zero"), C("Nat")),
            new ConstructorDecl(Sub("Nat", "succ"), Arrow(C("Nat"), C("Nat"))),
        ]);

        public NameId N(string s) => Names.FromParts(s);
        public NameId Sub(string p, string c) => Names.Str(N(p), c);
        public ExprId C(string s) => Arena.Const(N(s), ReadOnlySpan<LevelId>.Empty);
        public ExprId C(NameId n) => Arena.Const(n, ReadOnlySpan<LevelId>.Empty);
        public ExprId Arrow(ExprId from, ExprId to) => Arena.Forall(N("_"), from, to);
        public ExprId Succ(ExprId n) => Arena.App(C(Sub("Nat", "succ")), n);

        /// <summary><c>fun n : Nat => n</c>, whose check substitutes under a binder.</summary>
        public ConstantInfo DefineIdentity(string name)
            => Tc.AddDeclaration(ConstantKind.Definition, N(name), [], Arrow(C("Nat"), C("Nat")),
                Arena.Lam(N("n"), C("Nat"), Arena.BVar(0)));
    }

    [Fact]
    public void By_default_no_step_or_traversal_ceiling_is_set()
    {
        var f = NewFixture(withNat: false);

        Assert.Equal(TypeChecker.NoLimit, f.Tc.FuelPerDeclaration);
        Assert.Equal(TypeChecker.NoLimit, f.Tc.MaxTraverseStepsPerDeclaration);
        Assert.Equal(long.MaxValue, TypeChecker.NoLimit);
    }

    [Fact]
    public void A_step_ceiling_the_caller_sets_declines_a_definition_that_needs_more()
    {
        var f = NewFixture();
        f.Tc.FuelPerDeclaration = 1;

        var ex = Assert.Throws<BudgetExceededException>(() => f.DefineIdentity("id"));
        Assert.Contains("step ceiling", ex.Message, StringComparison.Ordinal);
        Assert.False(f.Env.Contains(f.N("id")));

        // The same declaration is accepted once the ceiling is lifted.
        f.Tc.FuelPerDeclaration = TypeChecker.NoLimit;
        f.DefineIdentity("id");
        Assert.True(f.Env.Contains(f.N("id")));
    }

    [Fact]
    public void A_step_ceiling_the_caller_sets_applies_to_inductive_families_too()
    {
        // Inductive families reset their count with ResetFuel(), which until 10 December 2026
        // used a fixed default and ignored the ceiling the caller had set.
        var f = NewFixture(withNat: false);
        f.Tc.FuelPerDeclaration = 1;

        Assert.Throws<BudgetExceededException>(() => f.Tc.AddInductive(f.NatDecl(), f.Sub("Nat", "rec")));

        f.Tc.FuelPerDeclaration = TypeChecker.NoLimit;
        f.Tc.AddInductive(f.NatDecl(), f.Sub("Nat", "rec"));
        Assert.True(f.Env.Contains(f.Sub("Nat", "rec")));
    }

    [Fact]
    public void A_traversal_ceiling_the_caller_sets_declines_and_says_which_ceiling()
    {
        // fun n : Nat => succ (succ (succ n)): opening the binder substitutes through the body.
        var f = NewFixture();
        ExprArena a = f.Arena;
        ExprId body = a.BVar(0);
        for (int i = 0; i < 3; i++) body = f.Succ(body);
        ConstantInfo Define() => f.Tc.AddDeclaration(ConstantKind.Definition, f.N("plus3"), [],
            f.Arrow(f.C("Nat"), f.C("Nat")), a.Lam(f.N("n"), f.C("Nat"), body));

        f.Tc.MaxTraverseStepsPerDeclaration = 1;
        var ex = Assert.Throws<BudgetExceededException>(Define);
        Assert.Contains("traversal ceiling", ex.Message, StringComparison.Ordinal);

        f.Tc.MaxTraverseStepsPerDeclaration = TypeChecker.NoLimit;
        Define();
    }

    // ---- the reference checker ------------------------------------------------------------

    private static readonly BigInteger Large = BigInteger.Pow(10, 30);

    [Fact]
    public void The_reference_checker_relates_a_large_numeral_to_its_constructor_form()
    {
        // Until 10 December 2026 the reference checker expanded the whole numeral and refused
        // any above 4,096. It now exposes one constructor at a time, as Lean's kernel does.
        var f = NewFixture();
        var reference = new RefChecker(f.Env, f.Arena, f.Tc);

        Assert.True(reference.IsDefEq(f.Arena.NatLit(Large), f.Succ(f.Arena.NatLit(Large - 1))));
        Assert.False(reference.IsDefEq(f.Arena.NatLit(Large), f.Succ(f.Arena.NatLit(Large))));
        Assert.True(reference.IsDefEq(f.Arena.NatLit(0), f.C(f.Sub("Nat", "zero"))));
    }

    [Fact]
    public void The_reference_checker_compares_a_numeral_with_a_unary_chain_exactly()
    {
        var f = NewFixture();
        var reference = new RefChecker(f.Env, f.Arena, f.Tc);

        ExprId five = f.C(f.Sub("Nat", "zero"));
        for (int i = 0; i < 5; i++) five = f.Succ(five);

        Assert.True(reference.IsDefEq(f.Arena.NatLit(5), five));
        Assert.False(reference.IsDefEq(f.Arena.NatLit(4), five));
        Assert.False(reference.IsDefEq(f.Arena.NatLit(6), five));
    }

    [Fact]
    public void The_reference_checker_eliminates_a_large_numeral()
    {
        // Nat.rec (motive := fun _ => Nat) 0 (fun n _ => n) 10^30 is the predecessor, 10^30 - 1.
        var f = NewFixture();
        var reference = new RefChecker(f.Env, f.Arena, f.Tc);
        ExprArena a = f.Arena;

        ExprId rec = a.Const(f.Sub("Nat", "rec"), [f.Levels.Literal(1)]);
        ExprId motive = a.Lam(f.N("_"), f.C("Nat"), f.C("Nat"));
        ExprId onZero = a.NatLit(0);
        ExprId onSucc = a.Lam(f.N("n"), f.C("Nat"), a.Lam(f.N("ih"), f.C("Nat"), a.BVar(1)));
        ExprId predecessor = a.App(a.App(a.App(a.App(rec, motive), onZero), onSucc), a.NatLit(Large));

        Assert.True(reference.IsDefEq(predecessor, a.NatLit(Large - 1)));
    }

    [Fact]
    public void The_reference_checker_honours_a_step_ceiling_it_is_given()
    {
        var f = NewFixture();
        var reference = new RefChecker(f.Env, f.Arena, f.Tc);

        ExprId five = f.C(f.Sub("Nat", "zero"));
        for (int i = 0; i < 5; i++) five = f.Succ(five);

        reference.ResetFuel(1);
        Assert.Throws<BudgetExceededException>(() => reference.IsDefEq(f.Arena.NatLit(5), five));

        reference.ResetFuel();
        Assert.True(reference.IsDefEq(f.Arena.NatLit(5), five));
    }
}

public sealed class CheckingCeilingTests(ValueKernelClassGuard guard) : CheckingCeilingTestsBase(guard)
{
    protected override bool UseValueChecker => true;
}

public sealed class CheckingCeilingTests_TermKernel(ValueKernelClassGuard guard) : CheckingCeilingTestsBase(guard)
{
    protected override bool UseValueChecker => false;
}
