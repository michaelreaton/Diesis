// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Reflection;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// A declaration that names a free variable is refused wherever it is offered: checked at
/// once, registered for a later check, taken from a manifest, as an inductive family or as a
/// quotient constant. So is one that names a metavariable, which was refused before this rule
/// and is tested here beside it.
/// </summary>
/// <remarks>
/// A free variable is a local of some check in progress. The checker keeps its local context
/// from one call to the next, so a variable an earlier check left there still has a type, and
/// a declaration that names it would be typed from that leftover: a theorem whose proof is a
/// variable of the stated type was accepted. The reader cannot produce such a term; a caller
/// of the library can.
/// </remarks>
public sealed class ClosedDeclarationTests
{
    private sealed class World
    {
        public NameTable Names { get; } = new();
        public LevelArena Levels { get; } = new();
        public ExprArena Arena { get; }
        public Env Env { get; } = new();
        public TypeChecker Tc { get; }
        public TestBuiltins B { get; }

        public World(bool useValueChecker)
        {
            Arena = new ExprArena(Levels);
            Tc = new TypeChecker(Env, Arena) { UseValueChecker = useValueChecker };
            Tc.MotiveUniverse = Names.FromParts("u");
            B = TestBuiltins.Reserve(Names, Arena, Tc).AddNat().AddBool();
            Tc.AddDeclaration(ConstantKind.Axiom, N("Claim"), [], Prop, null);
        }

        public NameId N(string s) => Names.FromParts(s);
        public ExprId C(string s) => Arena.Const(N(s), ReadOnlySpan<LevelId>.Empty);
        public ExprId Prop => Arena.Sort(LevelArena.Zero);
        public ExprId Type0 => Arena.Sort(Levels.Literal(1));
        public ExprId Arrow(ExprId from, ExprId to) => Arena.Forall(N("_"), from, to);

        /// <summary>A variable of the given type, left in the checker's local context.</summary>
        public ExprId Local(ExprId type)
        {
            MethodInfo method = typeof(TypeChecker).GetMethod(
                "PushLocal", BindingFlags.Instance | BindingFlags.NonPublic)
                ?? throw new InvalidOperationException("PushLocal method is missing.");
            return (ExprId)method.Invoke(Tc, [type])!;
        }
    }

    [Theory]
    [InlineData(true, false)]
    [InlineData(true, true)]
    [InlineData(false, false)]
    [InlineData(false, true)]
    public void A_theorem_proved_by_a_variable_left_in_the_local_context_is_refused(
        bool useValueChecker, bool closedBooleanComparedFirst)
    {
        var w = new World(useValueChecker);
        ExprId tt = w.Arena.Const(w.B.Names.BoolTrue, []);
        w.Tc.AddDeclaration(ConstantKind.Definition, w.N("yes"), [], w.B.Bool, tt);
        ExprId proof = w.Local(w.C("Claim"));

        // The comparison goes to the old kernel's machine and back, which keeps the context.
        if (closedBooleanComparedFirst) Assert.True(w.Tc.IsDefEq(w.C("yes"), tt));

        Assert.Throws<TypeCheckException>(() =>
            w.Tc.AddDeclaration(ConstantKind.Theorem, w.N("oops"), [], w.C("Claim"), proof));
        Assert.Null(w.Env.Find(w.N("oops")));
    }

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void A_theorem_proved_by_a_variable_an_admission_left_behind_is_refused(bool useValueChecker)
    {
        var w = new World(useValueChecker);
        w.Tc.AddInductive(new InductiveDecl(w.N("Box"), [], w.Type0, 0, 0,
            [new ConstructorDecl(w.N("pack"), w.Arrow(w.C("Claim"), w.C("Box")))]), w.N("boxrec"));

        // Whatever the admission left in the context: no variable of it proves anything.
        for (uint id = 0; w.Tc.TryLocalType(id, out ExprId type); id++)
        {
            if (type != w.C("Claim")) continue;
            NameId name = w.N("oops" + id);
            Assert.Throws<TypeCheckException>(() =>
                w.Tc.AddDeclaration(ConstantKind.Theorem, name, [], w.C("Claim"), w.Arena.FVar(id)));
            Assert.Null(w.Env.Find(name));
        }
    }

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void A_definition_whose_value_is_a_variable_is_refused(bool useValueChecker)
    {
        var w = new World(useValueChecker);
        ExprId n = w.Local(w.B.Nat);

        Assert.Throws<TypeCheckException>(() =>
            w.Tc.AddDeclaration(ConstantKind.Definition, w.N("open"), [], w.B.Nat, n));
        Assert.Null(w.Env.Find(w.N("open")));
    }

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void An_axiom_whose_type_is_a_variable_is_refused(bool useValueChecker)
    {
        var w = new World(useValueChecker);
        ExprId p = w.Local(w.Prop);

        Assert.Throws<TypeCheckException>(() =>
            w.Tc.AddDeclaration(ConstantKind.Axiom, w.N("given"), [], p, null));
        Assert.Null(w.Env.Find(w.N("given")));
    }

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void A_declaration_that_names_a_variable_is_not_registered(bool useValueChecker)
    {
        // Refused at registration and not at its later check: once registered and scheduled,
        // a declaration can be read, and unfolded, by the check of another on any thread.
        var w = new World(useValueChecker);
        ExprId proof = w.Local(w.C("Claim"));
        Assert.Throws<TypeCheckException>(() =>
            w.Tc.Register(ConstantKind.Theorem, w.N("oops"), [], w.C("Claim"), proof));
        Assert.Null(w.Env.Find(w.N("oops")));

        ExprId p = w.Local(w.Prop);
        Assert.Throws<TypeCheckException>(() =>
            w.Tc.Register(ConstantKind.Axiom, w.N("given"), [], p, null));
        Assert.Null(w.Env.Find(w.N("given")));
        Assert.Empty(w.Tc.ScheduleRest());
    }

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void A_theorem_proved_by_a_variable_is_not_taken_from_a_manifest(bool useValueChecker)
    {
        var w = new World(useValueChecker);
        ExprId proof = w.Local(w.C("Claim"));

        Assert.Throws<TypeCheckException>(() => w.Tc.AdmitPreverified(
            ConstantKind.Theorem, w.N("oops"), [], w.C("Claim"), proof, ReducibilityKind.Regular, null));
        Assert.Null(w.Env.Find(w.N("oops")));

        ExprId p = w.Local(w.Prop);
        Assert.Throws<TypeCheckException>(() => w.Tc.AdmitPreverified(
            ConstantKind.Axiom, w.N("given"), [], p, null, ReducibilityKind.Regular, null));
        Assert.Null(w.Env.Find(w.N("given")));
    }

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void An_inductive_type_whose_constructor_takes_a_variable_is_refused(bool useValueChecker)
    {
        var w = new World(useValueChecker);
        ExprId p = w.Local(w.Prop);

        Assert.Throws<TypeCheckException>(() => w.Tc.AddInductive(
            new InductiveDecl(w.N("Box"), [], w.Type0, 0, 0,
                [new ConstructorDecl(w.N("pack"), w.Arrow(p, w.C("Box")))]),
            w.N("boxrec")));
        Assert.Null(w.Env.Find(w.N("Box")));
        Assert.Null(w.Env.Find(w.N("pack")));
    }

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void An_inductive_type_indexed_by_a_variable_is_refused(bool useValueChecker)
    {
        var w = new World(useValueChecker);
        ExprId p = w.Local(w.Prop);

        Assert.Throws<TypeCheckException>(() => w.Tc.AddInductive(
            new InductiveDecl(w.N("Over"), [], w.Arrow(p, w.Type0), 0, 1, []),
            w.N("overrec")));
        Assert.Null(w.Env.Find(w.N("Over")));
    }

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void A_mutual_family_whose_constructor_takes_a_variable_is_refused(bool useValueChecker)
    {
        var w = new World(useValueChecker);
        ExprId p = w.Local(w.Prop);

        Assert.Throws<TypeCheckException>(() => w.Tc.AddInductiveFamily(
            [
                new InductiveDecl(w.N("Left"), [], w.Type0, 0, 0,
                    [new ConstructorDecl(w.N("left"), w.Arrow(p, w.C("Left")))]),
                new InductiveDecl(w.N("Right"), [], w.Type0, 0, 0,
                    [new ConstructorDecl(w.N("right"), w.Arrow(w.C("Left"), w.C("Right")))]),
            ],
            [w.N("leftrec"), w.N("rightrec")]));
        Assert.Null(w.Env.Find(w.N("Left")));
        Assert.Null(w.Env.Find(w.N("Right")));
    }

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void A_mutual_family_indexed_by_a_variable_is_refused(bool useValueChecker)
    {
        var w = new World(useValueChecker);
        ExprId p = w.Local(w.Prop);

        Assert.Throws<TypeCheckException>(() => w.Tc.AddInductiveFamily(
            [
                new InductiveDecl(w.N("Over"), [], w.Arrow(p, w.Type0), 0, 1, []),
                new InductiveDecl(w.N("Right"), [], w.Type0, 0, 0,
                    [new ConstructorDecl(w.N("right"), w.C("Right"))]),
            ],
            [w.N("overrec"), w.N("rightrec")]));
        Assert.Null(w.Env.Find(w.N("Over")));
        Assert.Null(w.Env.Find(w.N("Right")));
    }

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void A_quotient_constant_whose_type_names_a_variable_is_refused(bool useValueChecker)
    {
        var w = new World(useValueChecker);
        ExprArena a = w.Arena;
        NameId u = w.N("v");
        var names = new QuotNames(
            w.N("Quot"), w.Names.Str(w.N("Quot"), "mk"), w.Names.Str(w.N("Quot"), "lift"),
            w.Names.Str(w.N("Quot"), "ind"), w.N("Eq"), w.Names.Str(w.N("Eq"), "refl"));

        // {α : Sort v} → (α → α → Prop) → Sort v
        ExprId QuotType(ExprId prop)
        {
            ExprId sortU = a.Sort(w.Levels.Param(u));
            ExprId relation = w.Arrow(a.BVar(0), w.Arrow(a.BVar(1), prop));
            return a.Forall(w.N("α"), sortU, w.Arrow(relation, LeanProfile.Renovated ? a.Sort(w.Levels.Max(w.Levels.Literal(1), w.Levels.Param(u))) : sortU));
        }

        // Prop spelt as a function applied to a variable: equal to Quot's own type by
        // reduction, and not a type a constant can have.
        ExprId n = w.Local(w.B.Nat);
        ExprId propOverN = a.App(a.Lam(w.N("_"), w.B.Nat, w.Prop), n);
        Assert.Throws<TypeCheckException>(() =>
            w.Tc.AddQuot(names, QuotConstant.Type, w.N("Quot"), [u], QuotType(propOverN)));
        Assert.Null(w.Env.Find(w.N("Quot")));

        w.Tc.AddQuot(names, QuotConstant.Type, w.N("Quot"), [u], QuotType(w.Prop));
        Assert.NotNull(w.Env.Find(w.N("Quot")));
    }

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void A_declaration_that_names_a_metavariable_is_refused(bool useValueChecker)
    {
        var w = new World(useValueChecker);
        ExprArena a = w.Arena;

        // The metavariable sits where no rule would look at it for the type: an argument
        // thrown away by the function it is given to.
        ExprId constant = a.Lam(w.N("_"), w.B.Nat, a.NatLit(0));
        var ex = Assert.Throws<TypeCheckException>(() => w.Tc.AddDeclaration(
            ConstantKind.Definition, w.N("hole"), [], w.B.Nat, a.App(constant, a.MVar(0))));
        Assert.Contains("metavariable", ex.Message, StringComparison.Ordinal);
        Assert.Null(w.Env.Find(w.N("hole")));

        ex = Assert.Throws<TypeCheckException>(() => w.Tc.AdmitPreverified(
            ConstantKind.Definition, w.N("hole"), [], w.B.Nat, a.MVar(0), ReducibilityKind.Regular, null));
        Assert.Contains("metavariable", ex.Message, StringComparison.Ordinal);
        Assert.Null(w.Env.Find(w.N("hole")));
    }
}
