// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

#if DIESIS_V5
using System;
using System.Reflection;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// Most traversal steps only count, and the total is compared with the ceiling at the next
/// ordinary step or before the check reports success. A check must still be declined under
/// every ceiling below its total, and succeed from its total on.
/// </summary>
public sealed class Round35ArgumentStepTests
{
    private sealed class World
    {
        public NameTable Names { get; } = new();
        public LevelArena Levels { get; } = new();
        public ExprArena Arena { get; }
        public TypeChecker Tc { get; }

        public World()
        {
            Arena = new ExprArena(Levels);
            Tc = new TypeChecker(new Env(), Arena) { UseValueChecker = true };
            Tc.MotiveUniverse = Names.FromParts("motive_u");
            ExprId type = Arena.Sort(Levels.Literal(1));
            Axiom("A", type);
            Axiom("B", type);
            Axiom("P", Pi(C("A"), type));
            Axiom("pair", Pi(C("A"), Pi(C("A"), C("A"))));
            Axiom("rest", Pi(Pi(C("A"), C("A")), C("A")));
            Axiom("make", Pi(C("A"), App(C("P"), V(0))));
            // seven : A -> ... -> A
            ExprId seven = C("A");
            for (int i = 0; i < 7; i++) seven = Pi(C("A"), seven);
            Axiom("seven", seven);
            // dependent : (a : A) -> P a -> (b : A) -> P b -> P a -> A
            Axiom("dependent", Pi(C("A"), Pi(App(C("P"), V(0)), Pi(C("A"), Pi(App(C("P"), V(0)),
                Pi(App(C("P"), V(3)), C("A")))))));
        }

        public ExprId V(uint index) => Arena.BVar(index);
        public ExprId C(string name) => Arena.Const(Names.FromParts(name), ReadOnlySpan<LevelId>.Empty);
        public ExprId Pi(ExprId domain, ExprId body) => Arena.Forall(Names.FromParts("x"), domain, body);
        public ExprId App(ExprId f, params ExprId[] args)
        {
            foreach (ExprId a in args) f = Arena.App(f, a);
            return f;
        }

        public ExprId Lam(ExprId domain, ExprId body) => Arena.Lam(Names.FromParts("x"), domain, body);

        private void Axiom(string name, ExprId type)
            => Tc.AddDeclaration(ConstantKind.Axiom, Names.FromParts(name), [], type, null);

        // Under (a : A) (b : B). `wrong` puts b in the last place.
        public ExprId Body(string shape, bool wrong)
        {
            ExprId a = V(1), last = wrong ? V(0) : a, made = App(C("make"), a);
            ExprId long7 = App(C("seven"), a, a, a, a, a, a, last);
            return shape switch
            {
                "short" => App(C("pair"), a, last),
                "long" => long7,
                "remembered" => App(C("pair"), App(C("seven"), a, a, a, a, a, a, a), long7),
                "partial" => App(C("rest"), App(C("seven"), a, a, a, a, a, last)),
                "dependent" => App(C("dependent"), a, made, a, made, wrong ? a : made),
                "reduced" => App(C("dependent"), a, made, App(Lam(C("A"), V(0)), a), made, wrong ? a : made),
                "let" => Arena.Let(Names.FromParts("y"), C("A"), long7, App(C("dependent"), V(0), App(C("make"), V(0)), V(2), App(C("make"), V(2)), App(C("make"), wrong ? V(2) : V(0)))),
                "lambda" => App(C("rest"), Lam(C("A"), App(C("seven"), V(0), V(0), V(2), V(0), V(0), V(2), wrong ? V(1) : V(0)))),
                "nested" => App(C("pair"), App(C("pair"), long7, a), App(C("dependent"), a, made, long7, App(C("make"), long7), made)),
                _ => throw new ArgumentOutOfRangeException(nameof(shape)),
            };
        }

        public void Define(ExprId body)
            => Tc.AddDeclaration(ConstantKind.Definition, Names.FromParts("case"), [],
                Pi(C("A"), Pi(C("B"), C("A"))),
                Arena.Lam(Names.FromParts("x"), C("A"), Arena.Lam(Names.FromParts("x"), C("B"), body)));
    }

    [Theory]
    [InlineData("short")]
    [InlineData("long")]
    [InlineData("remembered")]
    [InlineData("partial")]
    [InlineData("dependent")]
    [InlineData("reduced")]
    [InlineData("let")]
    [InlineData("lambda")]
    [InlineData("nested")]
    public void Each_ceiling_below_the_total_declines_and_the_total_accepts(string shape)
    {
        var free = new World();
        free.Tc.MaxTraverseStepsPerDeclaration = 1_000_000;
        free.Define(free.Body(shape, wrong: false));
        long total = free.Tc.TraverseStepsThisDeclaration;
        Assert.True(total > 4, $"{total} steps");

        for (long ceiling = 1; ceiling < total; ceiling++)
        {
            var w = new World();
            w.Tc.MaxTraverseStepsPerDeclaration = ceiling;
            var ex = Assert.Throws<BudgetExceededException>(() => w.Define(w.Body(shape, wrong: false)));
            Assert.Contains("traversal ceiling", ex.Message, StringComparison.Ordinal);
        }

        var exact = new World();
        exact.Tc.MaxTraverseStepsPerDeclaration = total;
        exact.Define(exact.Body(shape, wrong: false));
        Assert.Equal(total, exact.Tc.TraverseStepsThisDeclaration);
    }

    [Theory]
    [InlineData("short")]
    [InlineData("long")]
    [InlineData("remembered")]
    [InlineData("partial")]
    [InlineData("dependent")]
    [InlineData("reduced")]
    [InlineData("let")]
    [InlineData("lambda")]
    [InlineData("nested")]
    public void No_ceiling_lets_a_wrong_argument_through(string shape)
    {
        var free = new World();
        Assert.Throws<TypeCheckException>(() => free.Define(free.Body(shape, wrong: true)));
        for (long ceiling = 1; ceiling < 80; ceiling++)
        {
            var w = new World();
            w.Tc.MaxTraverseStepsPerDeclaration = ceiling;
            Exception ex = Assert.ThrowsAny<Exception>(() => w.Define(w.Body(shape, wrong: true)));
            Assert.True(ex is TypeCheckException or BudgetExceededException, ex.ToString());
        }
    }

    // The questions a caller asks outside a declaration end in ways of their own.
    [Theory]
    [InlineData("whnf")]
    [InlineData("infer")]
    [InlineData("equal")]
    public void A_question_is_declined_below_its_total_too(string question)
    {
        long? first = null;
        for (long ceiling = 1; ceiling < 200; ceiling++)
        {
            var w = new World();
            ExprId k = w.C("k"), made = w.App(w.C("make"), k);
            w.Tc.AddDeclaration(ConstantKind.Axiom, w.Names.FromParts("k"), [], w.C("A"), null);
            ExprId call = w.App(w.C("dependent"), k, made, w.App(w.C("seven"), k, k, k, k, k, k, k),
                w.App(w.C("make"), w.App(w.C("seven"), k, k, k, k, k, k, k)), made);
            ExprId redex = w.App(w.Lam(w.C("A"), w.App(w.C("pair"), w.V(0), call)), k);
            w.Tc.MaxTraverseStepsPerDeclaration = ceiling;
            w.Tc.ResetFuel();
            bool answered = true;
            try
            {
                switch (question)
                {
                    case "whnf": Assert.Equal(w.App(w.C("pair"), k, call), w.Tc.Whnf(redex)); break;
                    case "infer": Assert.Equal(w.C("A"), w.Tc.Infer(redex)); break;
                    default: Assert.True(w.Tc.IsDefEq(redex, w.App(w.C("pair"), k, call))); break;
                }
            }
            catch (BudgetExceededException ex)
            {
                Assert.Contains("traversal ceiling", ex.Message, StringComparison.Ordinal);
                answered = false;
            }
            if (answered) first ??= ceiling;
            // Once a ceiling suffices every higher one does, and the total never exceeds one that did.
            Assert.Equal(first is not null, answered);
            if (answered) Assert.InRange(Total(w.Tc), 1, ceiling);
        }
        Assert.True(first > 4, $"{first} steps");
    }

    // A reduction without an end takes steps that only count and must still meet its ceiling.
    [Theory]
    [InlineData(100)]
    [InlineData(5_000)]
    public void A_reduction_that_never_ends_meets_its_ceiling(long ceiling) => DriverStack.Run(() =>
    {
        foreach (int copies in (int[])[1, 2])
        {
            var w = new World();
            ExprId again = w.App(w.V(0), w.V(0));
            for (int i = 1; i < copies; i++) again = w.App(again, w.V(0));
            ExprId twice = w.Lam(w.C("A"), again);
            w.Tc.MaxTraverseStepsPerDeclaration = ceiling;
            w.Tc.ResetFuel();
            var ex = Assert.Throws<BudgetExceededException>(() => w.Tc.Whnf(w.App(twice, twice)));
            Assert.Contains("traversal ceiling", ex.Message, StringComparison.Ordinal);
            Assert.InRange(Total(w.Tc), ceiling + 1, ceiling + 64);
        }
    });

    private static long Total(TypeChecker tc)
    {
        long most = 0;
        foreach (FieldInfo field in typeof(TypeChecker).GetFields(BindingFlags.Instance | BindingFlags.NonPublic))
            if (field.GetValue(tc) is ValueChecker checker) most = Math.Max(most, checker.TraverseStepsThisDeclaration);
        return most;
    }
}
#endif
