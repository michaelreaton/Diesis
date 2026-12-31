// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// The type an admission generates for a recursor is checked to be a type. With the value
/// checker, the kernel makes that judgment there instead of in the classic checker. Both kernels must
/// keep one step budget for the admission and leave nothing behind a withdrawal.
/// </summary>
public sealed class GeneratedRecursorTypeTests
{
    private sealed class World
    {
        public NameTable Names { get; } = new();
        public LevelArena Levels { get; } = new();
        public ExprArena Arena { get; }
        public Env Env { get; } = new();
        public TypeChecker Tc { get; }

        public World(bool useValueChecker, long fuel = TypeChecker.NoLimit)
        {
            Arena = new ExprArena(Levels);
            Tc = new TypeChecker(Env, Arena) { UseValueChecker = useValueChecker, FuelPerDeclaration = fuel };
            Tc.MotiveUniverse = Names.FromParts("u");
        }

        public NameId N(string s) => Names.FromParts(s);
        public ExprId C(string s) => Arena.Const(N(s), ReadOnlySpan<LevelId>.Empty);
        public ExprId Prop => Arena.Sort(LevelArena.Zero);
        public ExprId Type0 => Arena.Sort(Levels.Literal(1));
        public ExprId Arrow(ExprId from, ExprId to) => Arena.Forall(N("_"), from, to);
        public ExprId Apps(ExprId f, params ExprId[] args)
        {
            foreach (ExprId a in args) f = Arena.App(f, a);
            return f;
        }

        /// <summary>A family of the given sort whose constructors take nothing.</summary>
        public void Declare(string name, ExprId sort, params string[] constructors)
        {
            var ctors = new ConstructorDecl[constructors.Length];
            for (int i = 0; i < ctors.Length; i++) ctors[i] = new ConstructorDecl(N(constructors[i]), C(name));
            Tc.AddInductive(new InductiveDecl(N(name), [], sort, 0, 0, ctors), N(name + "_rec"));
        }

        /// <summary>Unary numbers, whose recursor has a recursive minor premise.</summary>
        public void DeclareNumbers()
        {
            ExprId n = C("Num");
            Tc.AddInductive(new InductiveDecl(N("Num"), [], Type0, 0, 0,
            [
                new ConstructorDecl(N("Num.zero"), n),
                new ConstructorDecl(N("Num.succ"), Arrow(n, n)),
                new ConstructorDecl(N("Num.add"), Arrow(n, Arrow(n, n))),
            ]), N("Num.rec"));
        }
    }

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void An_admission_has_one_step_budget_whichever_kernel_checks_its_recursor(bool useValueChecker)
    {
        var measured = new World(useValueChecker);
        long before = measured.Tc.FuelBurned;
        measured.DeclareNumbers();
        long steps = measured.Tc.FuelBurned - before;
        Assert.True(steps > 1);
        Assert.NotNull(measured.Env.Find(measured.N("Num.rec")));

        // The same admission with room to spare, and with one step too few. A recursor
        // check given a budget of its own would still fit when the rest had used some.
        var enough = new World(useValueChecker, 2 * steps);
        enough.DeclareNumbers();
        Assert.NotNull(enough.Env.Find(enough.N("Num.rec")));

        var short_ = new World(useValueChecker, steps - 1);
        Assert.Throws<BudgetExceededException>(() => short_.DeclareNumbers());
        Assert.Null(short_.Env.Find(short_.N("Num")));
        Assert.Null(short_.Env.Find(short_.N("Num.rec")));
    }

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void A_withdrawn_family_leaves_no_constant_type_behind(bool useValueChecker)
    {
        var w = new World(useValueChecker);
        using (w.Tc.OpenAdmission())
        {
            // Checking P_rec reads mk at type P.
            w.Declare("P", w.Prop, "mk");
            Assert.NotNull(w.Env.Find(w.N("P_rec")));
        }

        Assert.Null(w.Env.Find(w.N("mk")));
        w.Declare("P", w.Prop);
        w.Declare("Q", w.Prop, "mk");
        Assert.Throws<TypeCheckException>(() =>
            w.Tc.AddDeclaration(ConstantKind.Theorem, w.N("bad"), [], w.C("P"), w.C("mk")));
        w.Tc.AddDeclaration(ConstantKind.Theorem, w.N("good"), [], w.C("Q"), w.C("mk"));
        Assert.Null(w.Env.Find(w.N("bad")));
    }

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void A_generated_recursor_eliminates_at_each_motive_universe(bool useValueChecker)
    {
        var w = new World(useValueChecker);
        w.Declare("B", w.Type0, "B.t", "B.f");
        w.Tc.AddDeclaration(ConstantKind.Axiom, w.N("p"), [], w.Prop, null);

        // Into Type, at u = 2, and into Prop, at u = 1.
        ExprId intoType = w.Arena.Lam(w.N("b"), w.C("B"), w.Apps(
            w.Arena.Const(w.N("B_rec"), [w.Levels.Literal(2)]),
            w.Arena.Lam(w.N("x"), w.C("B"), w.Type0), w.C("B"), w.C("B"), w.Arena.BVar(0)));
        w.Tc.AddDeclaration(ConstantKind.Definition, w.N("k"), [], w.Arrow(w.C("B"), w.Type0), intoType);

        ExprId intoProp = w.Arena.Lam(w.N("b"), w.C("B"), w.Apps(
            w.Arena.Const(w.N("B_rec"), [w.Levels.Literal(1)]),
            w.Arena.Lam(w.N("x"), w.C("B"), w.Prop), w.C("p"), w.C("p"), w.Arena.BVar(0)));
        w.Tc.AddDeclaration(ConstantKind.Definition, w.N("q"), [], w.Arrow(w.C("B"), w.Prop), intoProp);

        // The minor premises are typed by the motive at that universe.
        ExprId wrong = w.Arena.Lam(w.N("b"), w.C("B"), w.Apps(
            w.Arena.Const(w.N("B_rec"), [w.Levels.Literal(1)]),
            w.Arena.Lam(w.N("x"), w.C("B"), w.Prop), w.C("B"), w.C("p"), w.Arena.BVar(0)));
        Assert.Throws<TypeCheckException>(() =>
            w.Tc.AddDeclaration(ConstantKind.Definition, w.N("r"), [], w.Arrow(w.C("B"), w.Prop), wrong));
    }

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void A_motive_universe_named_like_a_family_parameter_is_refused(bool useValueChecker)
    {
        // The motive universe is u, and so is the family's own parameter. A recursor with the
        // parameters u and u would read both from the first, and Lean refuses it as well.
        var w = new World(useValueChecker);
        NameId u = w.N("u");
        LevelId level = w.Levels.Param(u);
        ExprId box = w.Arena.Const(w.N("Box"), [level]);
        var decl = new InductiveDecl(w.N("Box"), [u], w.Arena.Sort(w.Levels.Succ(level)), 0, 0,
            [new ConstructorDecl(w.N("Box.mk"), box)]);
        Assert.Throws<TypeCheckException>(() => w.Tc.AddInductive(decl, w.N("Box_rec")));
        foreach (string name in new[] { "Box", "Box.mk", "Box_rec" }) Assert.Null(w.Env.Find(w.N(name)));

        w.Tc.MotiveUniverse = w.N("v");
        w.Tc.AddInductive(decl, w.N("Box_rec"));
        ConstantInfo? rec = w.Env.Find(w.N("Box_rec"));
        Assert.NotNull(rec);
        Assert.Equal([w.N("v"), u], rec.LevelParams);
    }
}
