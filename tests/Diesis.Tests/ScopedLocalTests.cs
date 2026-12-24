// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Reflection;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// The variable a binder is given when inference or a comparison enters it. A binder entered
/// again in the same place with the same type gets the variable it had before, so that what
/// was found about its body is found again. The invariants: two binders that are open at once
/// never share a variable; a variable is only given to a binder of the type it was made for;
/// and none outlives the terms its type was made of.
/// </summary>
public sealed class ScopedLocalTests
{
    private sealed class Fixture
    {
        public NameTable Names { get; } = new();
        public LevelArena Levels { get; } = new();
        public ExprArena Arena { get; }
        public TypeChecker Tc { get; }

        public Fixture(bool scoped = true)
        {
            Arena = new ExprArena(Levels);
            Tc = new TypeChecker(new Env(), Arena) { UseScopedLocals = scoped, UseValueChecker = false };

            // T U : Type, a : T, b : U, f : T -> T, h : U -> U, F : T -> Type, G : U -> Type,
            // k : F a -> T; P Q : Prop, p : P.
            Axiom("T", Type0);
            Axiom("U", Type0);
            Axiom("a", C("T"));
            Axiom("b", C("U"));
            Axiom("f", Arrow(C("T"), C("T")));
            Axiom("h", Arrow(C("U"), C("U")));
            Axiom("F", Arrow(C("T"), Type0));
            Axiom("G", Arrow(C("U"), Type0));
            Axiom("k", Arrow(Arena.App(C("F"), C("a")), C("T")));
            Axiom("P", Prop);
            Axiom("Q", Prop);
            Axiom("p", C("P"));
        }

        public ExprId Prop => Arena.Sort(Levels.Literal(0));
        public ExprId Type0 => Arena.Sort(Levels.Literal(1));
        public NameId N(string s) => Names.FromParts(s);
        public ExprId C(string s) => Arena.Const(N(s), ReadOnlySpan<LevelId>.Empty);
        public ExprId Arrow(ExprId a, ExprId b) => Arena.Forall(N("_"), a, b);
        public ExprId Lam(ExprId domain, ExprId body) => Arena.Lam(N("x"), domain, body);
        public ExprId Pi(ExprId domain, ExprId body) => Arena.Forall(N("x"), domain, body);
        public ExprId B(uint index) => Arena.BVar(index);

        public void Axiom(string name, ExprId type)
            => Tc.AddDeclaration(ConstantKind.Axiom, N(name), [], type, null);
    }

    private static void DiscardTermCaches(TypeChecker tc)
    {
        MethodInfo method = typeof(TypeChecker).GetMethod(
            "DiscardAllTermCaches", BindingFlags.Instance | BindingFlags.NonPublic)
            ?? throw new InvalidOperationException("DiscardAllTermCaches method is missing.");
        method.Invoke(tc, null);
    }

    /// <summary>
    /// <c>fun x y : T => x</c> and <c>fun x y : T => y</c> differ. They would be found equal
    /// if the two binders, which have the same type, were given one variable: both bodies
    /// would then be that variable.
    /// </summary>
    [Fact]
    public void Two_open_binders_of_one_type_are_two_variables()
    {
        var f = new Fixture();
        ExprId t = f.C("T");
        ExprId first = f.Lam(t, f.Lam(t, f.B(1)));
        ExprId second = f.Lam(t, f.Lam(t, f.B(0)));

        Assert.False(f.Tc.IsDefEq(first, second));
        Assert.False(f.Tc.IsDefEq(second, first));
        // And once more, now that every variable involved has been made.
        Assert.False(f.Tc.IsDefEq(first, second));

        ExprId piFirst = f.Pi(t, f.Pi(t, f.Arena.App(f.C("F"), f.B(1))));
        ExprId piSecond = f.Pi(t, f.Pi(t, f.Arena.App(f.C("F"), f.B(0))));
        Assert.False(f.Tc.IsDefEq(piFirst, piSecond));
    }

    /// <summary>
    /// The same inside inference: the inner binder is entered while the outer one is open,
    /// both by the function-type case, and the two are told apart.
    /// </summary>
    [Fact]
    public void Inference_tells_two_open_binders_of_one_type_apart()
    {
        var f = new Fixture();
        ExprArena a = f.Arena;
        ExprId t = f.C("T");

        // fun (x : T) (y : T) (z : F x) => z   has type   (x y : T) -> F x -> F x,
        // and is not a function into F y.
        ExprId fx = a.App(f.C("F"), f.B(1));
        ExprId term = f.Lam(t, f.Lam(t, f.Lam(fx, f.B(0))));
        ExprId type = f.Tc.Infer(term);
        ExprId expected = f.Pi(t, f.Pi(t, f.Pi(fx, a.App(f.C("F"), f.B(2)))));
        ExprId wrong = f.Pi(t, f.Pi(t, f.Pi(fx, a.App(f.C("F"), f.B(1)))));
        Assert.True(f.Tc.IsDefEq(type, expected));
        Assert.False(f.Tc.IsDefEq(type, wrong));
    }

    /// <summary>
    /// A binder of type <c>U</c> entered where one of type <c>T</c> was entered before is not
    /// given that one's variable: <c>fun x : U => f x</c> with <c>f : T → T</c> stays ill
    /// typed after <c>fun x : T => f x</c> has been checked.
    /// </summary>
    [Fact]
    public void A_binder_of_another_type_is_another_variable()
    {
        var f = new Fixture();
        ExprArena a = f.Arena;
        ExprId good = f.Lam(f.C("T"), a.App(f.C("f"), f.B(0)));
        ExprId bad = f.Lam(f.C("U"), a.App(f.C("f"), f.B(0)));

        Assert.True(f.Tc.IsDefEq(f.Tc.Infer(good), f.Arrow(f.C("T"), f.C("T"))));
        Assert.Throws<TypeCheckException>(() => f.Tc.Infer(bad));

        ExprId goodPi = f.Pi(f.C("T"), a.App(f.C("F"), f.B(0)));
        ExprId badPi = f.Pi(f.C("U"), a.App(f.C("F"), f.B(0)));
        Assert.True(f.Tc.IsDefEq(f.Tc.Infer(goodPi), f.Type0));
        Assert.Throws<TypeCheckException>(() => f.Tc.Infer(badPi));
    }

    /// <summary>
    /// The same in a comparison. Under <c>x : P</c>, <c>x</c> and the proof <c>p : P</c> are
    /// equal, by proof irrelevance. Under <c>x : Q</c> they are not, and would be if the
    /// binder were given the variable made for <c>P</c>.
    /// </summary>
    [Fact]
    public void A_comparison_under_a_binder_of_another_type_starts_afresh()
    {
        var f = new Fixture();
        ExprId underP = f.Lam(f.C("P"), f.B(0));
        ExprId constP = f.Lam(f.C("P"), f.C("p"));
        ExprId underQ = f.Lam(f.C("Q"), f.B(0));
        ExprId constQ = f.Lam(f.C("Q"), f.C("p"));

        Assert.True(f.Tc.IsDefEq(underP, constP));
        Assert.False(f.Tc.IsDefEq(underQ, constQ));
        Assert.True(f.Tc.IsDefEq(underP, constP));
    }

    /// <summary>
    /// A binder's variable is found by the arena id of its type, so it must not outlive that
    /// id. Here <c>F (f a)</c> is made after a mark, a binder of that type is entered, and
    /// the mark is rolled back; <c>G (h b)</c> then takes the same id. A binder of type
    /// <c>G (h b)</c> is a new variable, not one of type <c>F (f a)</c>:
    /// <c>fun x : G (h b) => (fun y : F (f a) => y) x</c> is ill typed.
    /// </summary>
    [Fact]
    public void A_variable_does_not_outlive_the_terms_of_its_type()
    {
        var f = new Fixture();
        ExprArena a = f.Arena;
        ExprId bigF = f.C("F"), bigG = f.C("G"), fa = a.App(f.C("f"), f.C("a")), hb = a.App(f.C("h"), f.C("b"));

        ExprArena.ArenaMark mark = a.Mark();
        ExprId before = a.App(bigF, fa);
        f.Tc.Infer(f.Lam(before, a.App(f.Lam(before, f.B(0)), f.B(0))));
        DiscardTermCaches(f.Tc);
        a.RollbackTo(mark);

        a.Mark();
        ExprId after = a.App(bigG, hb);
        Assert.Equal(before, after);
        ExprId again = a.App(bigF, fa);
        Assert.NotEqual(after, again);

        // An outermost binder of type F (f a) is entered first, so that the first variable
        // of the list is one that the ill-typed term below would be well typed with.
        f.Tc.Infer(f.Lam(again, f.B(0)));
        Assert.Throws<TypeCheckException>(
            () => f.Tc.Infer(f.Lam(after, a.App(f.Lam(again, f.B(0)), f.B(0)))));
    }

    /// <summary>
    /// What the change is for: the second time a binder is entered in the same place with the
    /// same type it has the variable of the first time, and the type of its body is found
    /// where the first entry left it.
    /// </summary>
    [Fact]
    public void A_binder_entered_again_has_the_same_variable()
    {
        var f = new Fixture();
        ExprArena a = f.Arena;
        ExprId t = f.C("T");
        ExprId body = a.App(f.C("f"), a.App(f.C("f"), f.B(0)));

        a.Mark();
        f.Tc.Infer(f.Lam(t, body));
        long reuses = f.Tc.ScopedLocalReuses;
        long hits = f.Tc.InferCacheHits;

        // Another function with the same binder, whose body holds the first one's body.
        f.Tc.Infer(f.Lam(t, a.App(f.C("f"), body)));
        Assert.Equal(reuses + 1, f.Tc.ScopedLocalReuses);
        Assert.True(f.Tc.InferCacheHits > hits, "the body's type was not found again");
    }

    /// <summary>
    /// A check that fails inside a binder leaves the binder: the next binder entered is
    /// outermost again and has the variable an outermost binder of its type had before.
    /// </summary>
    [Fact]
    public void A_failure_inside_a_binder_leaves_the_binder()
    {
        var f = new Fixture();
        ExprArena a = f.Arena;
        ExprId t = f.C("T");

        a.Mark();
        f.Tc.Infer(f.Lam(t, f.B(0)));
        // h : U -> U applied to x : T, under two binders.
        Assert.Throws<TypeCheckException>(
            () => f.Tc.Infer(f.Lam(t, f.Lam(t, a.App(f.C("h"), f.B(0))))));

        long reuses = f.Tc.ScopedLocalReuses;
        f.Tc.Infer(f.Lam(t, a.App(f.C("f"), f.B(0))));
        Assert.Equal(reuses + 1, f.Tc.ScopedLocalReuses);
    }

    /// <summary>
    /// With the switch off every entry makes a new variable, as before the change, and the
    /// answers are the same.
    /// </summary>
    [Fact]
    public void The_switch_off_makes_a_new_variable_for_every_entry()
    {
        var f = new Fixture(scoped: false);
        ExprArena a = f.Arena;
        ExprId t = f.C("T");

        Assert.False(f.Tc.IsDefEq(f.Lam(t, f.Lam(t, f.B(1))), f.Lam(t, f.Lam(t, f.B(0)))));
        f.Tc.Infer(f.Lam(t, a.App(f.C("f"), f.B(0))));
        f.Tc.Infer(f.Lam(t, a.App(f.C("f"), a.App(f.C("f"), f.B(0)))));
        Assert.Throws<TypeCheckException>(() => f.Tc.Infer(f.Lam(f.C("U"), a.App(f.C("f"), f.B(0)))));
        Assert.Equal(0, f.Tc.ScopedLocalReuses);
    }
}
