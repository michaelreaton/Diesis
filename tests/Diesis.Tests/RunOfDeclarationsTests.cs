// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// Runs of declarations (<see cref="TypeChecker.RunTerms"/>): consecutive accepted
/// declarations that leave their terms and memos to one another. The invariants: nothing is
/// kept that a declaration checked by itself could not have found; a run's terms go when it
/// ends, and only then; a term someone else made is never taken with them; and a "not equal"
/// answers only in the declaration that found it.
/// </summary>
public sealed class RunOfDeclarationsTests
{
    private sealed class Fixture
    {
        public NameTable Names { get; } = new();
        public LevelArena Levels { get; } = new();
        public ExprArena Arena { get; }
        public TypeChecker Tc { get; }

        public Fixture(int runTerms = 1 << 20, IResourceBudget? budget = null)
        {
            Arena = new ExprArena(Levels);
            Tc = new TypeChecker(new Env(), Arena, budget) { UseValueChecker = false };

            // T U : Type, a a2 : T, b : U, f : T -> T, h : U -> U. The name c is declared by
            // no one yet.
            Axiom("T", Type0);
            Axiom("U", Type0);
            Axiom("a", C("T"));
            Axiom("a2", C("T"));
            Axiom("b", C("U"));
            Axiom("f", Arrow(C("T"), C("T")));
            Axiom("h", Arrow(C("U"), C("U")));
            Undeclared = C("c");
            T = C("T");
            TtoT = Arrow(T, T);
            Tc.RunTerms = runTerms;
        }

        // Made here, before any run: a term made or looked up between two declarations of
        // a run ends the run, which is what some of the tests below are about and what the
        // others must not do by accident.
        public ExprId Undeclared { get; }
        public ExprId T { get; }
        public ExprId TtoT { get; }
        public ExprId Type0 => Arena.Sort(Levels.Literal(1));
        public NameId N(string s) => Names.FromParts(s);
        public ExprId C(string s) => Arena.Const(N(s), ReadOnlySpan<LevelId>.Empty);
        public ExprId Arrow(ExprId a, ExprId b) => Arena.Forall(N("_"), a, b);
        public ExprId Lam(ExprId domain, ExprId body) => Arena.Lam(N("x"), domain, body);
        public ExprId B(uint index) => Arena.BVar(index);
        /// <summary><c>fun x : T => f (f ... (f x))</c>, with <paramref name="n"/> applications.</summary>
        public ExprId Iterated(int n)
        {
            ExprId body = B(0);
            for (int i = 0; i < n; i++) body = Arena.App(C("f"), body);
            return Lam(C("T"), body);
        }

        public void Axiom(string name, ExprId type)
            => Tc.AddDeclaration(ConstantKind.Axiom, N(name), [], type, null);

        public void Def(string name, ExprId type, ExprId value)
            => Tc.AddDeclaration(ConstantKind.Definition, N(name), [], type, value);

        /// <summary><c>fun x : T => f (f b)</c>, with <c>b : U</c>: not well typed.</summary>
        public ExprId IllTyped() => Lam(C("T"), Arena.App(C("f"), Arena.App(C("f"), C("b"))));
    }

    /// <summary>Calls back once, at the first step of the declaration it is armed for.</summary>
    private sealed class OnceInADeclaration : IResourceBudget
    {
        public Action? Armed { get; set; }

        public void Check(string phase, long progress)
        {
            if (Armed is not { } action) return;
            Armed = null;
            action();
        }
    }

    /// <summary>
    /// What the change is for. The second definition's body holds the first one's; with a run
    /// its type is found where the first left it, and without one it is inferred again:
    /// fewer types are inferred with a run.
    /// </summary>
    [Fact]
    public void A_declaration_finds_what_the_one_before_it_found()
    {
        long InferredInTheSecond(Fixture f)
        {
            ExprId first = f.Iterated(3), second = f.Iterated(4);
            f.Def("d1", f.TtoT, first);
            long misses = f.Tc.InferCacheMisses;
            f.Def("d2", f.TtoT, second);
            return f.Tc.InferCacheMisses - misses;
        }

        var with = new Fixture();
        var without = new Fixture(runTerms: 0);
        long kept = InferredInTheSecond(with);
        long alone = InferredInTheSecond(without);

        Assert.True(kept < alone, $"with a run {kept} types were inferred, without one {alone}");
        Assert.Equal(1, with.Tc.RunsOfDeclarations);
        Assert.Equal(1, with.Tc.DeclarationsContinuingARun);
        Assert.Equal(0, without.Tc.RunsOfDeclarations);
        Assert.Equal(0, without.Tc.DeclarationsContinuingARun);
    }

    /// <summary>
    /// A run's terms stay while it is open and go when it ends, here by a question put to the
    /// checker from outside. The answer to that question is made after the run has ended and
    /// is not scratch.
    /// </summary>
    [Fact]
    public void The_terms_of_a_run_go_when_it_ends()
    {
        var f = new Fixture();
        ExprId first = f.Iterated(3), second = f.Iterated(4), asked = f.Iterated(2), illTyped = f.IllTyped();
        int loaded = f.Arena.Count;

        f.Def("d1", f.TtoT, first);
        f.Def("d2", f.TtoT, second);
        Assert.True(f.Arena.Count > loaded, "the run kept no terms");

        ExprId type = f.Tc.Infer(asked);
        void IsTheFunctionType()
        {
            Assert.Equal(ExprKind.ForallE, f.Arena.Kind(type));
            Assert.Equal(f.T, f.Arena.BindingDomain(type));
            Assert.Equal(f.T, f.Arena.BindingBody(type));
        }

        IsTheFunctionType();

        // The next declaration opens a run of its own, and the answer outlives that one too.
        f.Def("d3", f.TtoT, first);
        Assert.Throws<TypeCheckException>(() => f.Def("bad", f.TtoT, illTyped));
        Assert.Equal(2, f.Tc.RunsOfDeclarations);
        IsTheFunctionType();
    }

    /// <summary>
    /// A declaration that fails ends the run it was checked in: the arena is back to what was
    /// loaded and the next declaration starts a new run.
    /// </summary>
    [Fact]
    public void A_declaration_that_fails_ends_the_run()
    {
        var f = new Fixture();
        ExprId first = f.Iterated(3), second = f.Iterated(4), illTyped = f.IllTyped();
        int loaded = f.Arena.Count;

        f.Def("d1", f.TtoT, first);
        Assert.Throws<TypeCheckException>(() => f.Def("bad", f.TtoT, illTyped));
        Assert.Equal(loaded, f.Arena.Count);

        long continued = f.Tc.DeclarationsContinuingARun;
        f.Def("d2", f.TtoT, second);
        Assert.Equal(2, f.Tc.RunsOfDeclarations);
        Assert.Equal(continued, f.Tc.DeclarationsContinuingARun);
    }

    /// <summary>
    /// Between two declarations of a run the caller makes a term. It is above the run's mark;
    /// the run must end without taking it, or the caller's id would come to name another term.
    /// </summary>
    [Fact]
    public void A_term_the_caller_makes_between_declarations_stays()
    {
        var f = new Fixture();
        ExprArena a = f.Arena;
        ExprId first = f.Iterated(3), second = f.Iterated(4), illTyped = f.IllTyped();
        ExprId Mine() => a.App(f.C("f"), a.App(f.C("f"), a.App(f.C("f"), f.C("a"))));

        f.Def("d1", f.TtoT, first);
        ExprId mine = Mine();

        long continued = f.Tc.DeclarationsContinuingARun;
        f.Def("d2", f.TtoT, second);
        Assert.Equal(continued, f.Tc.DeclarationsContinuingARun);
        Assert.Throws<TypeCheckException>(() => f.Def("bad", f.TtoT, illTyped));
        f.Def("d3", f.TtoT, first);

        Assert.Equal(mine, Mine());
        Assert.Equal(f.C("f"), a.AppFn(mine));
        Assert.True(f.Tc.IsDefEq(f.Tc.Infer(mine), f.T));
    }

    /// <summary>
    /// The same when the caller only looks a term up: the lookup gives it the id of a term
    /// of the run, which must then not be discarded under it.
    /// </summary>
    [Fact]
    public void A_term_of_the_run_the_caller_looked_up_stays()
    {
        var f = new Fixture();
        ExprArena a = f.Arena;
        ExprId illTyped = f.IllTyped();
        ExprId cf = f.C("f"), ch = f.C("h"), cu = f.C("U");
        // fun x : U => h (h x): its check makes other terms than the first one's, in the
        // places the first one's would be in had they been discarded.
        ExprId later = f.Lam(cu, a.App(ch, a.App(ch, f.B(0))));
        ExprId laterType = f.Arrow(cu, cu);
        // Under the binder the check makes f (f x) for the binder's variable x: a term above
        // the run's mark, which the caller then asks the arena for.
        ExprId value = f.Iterated(2);
        int loaded = a.Count;
        f.Def("d1", f.TtoT, value);
        Assert.True(f.Tc.TryLocalType(0, out ExprId typeOfX) && typeOfX == f.T);

        int count = a.Count;
        ExprId found = a.App(cf, a.App(cf, a.FVar(0)));
        Assert.Equal(count, a.Count);
        Assert.True(found.Value >= (uint)loaded, "the term is not one the run made");

        Assert.Throws<TypeCheckException>(() => f.Def("bad", f.TtoT, illTyped));
        f.Def("d2", laterType, later);
        Assert.Equal(cf, a.AppFn(found));
        Assert.Equal(found, a.App(cf, a.App(cf, a.FVar(0))));
    }

    /// <summary>
    /// A question put to the checker between two declarations ends the run before it is
    /// answered, so nothing the answer leaves in the memos is taken for something a
    /// declaration of the run found. Here the weak head normal form of <c>c</c> is asked for
    /// while <c>c</c> is not declared, which leaves "c is its own normal form"; then
    /// <c>c := T → T</c> is declared and <c>g : c</c> is applied.
    /// </summary>
    [Fact]
    public void A_question_from_outside_ends_the_run_before_it_is_answered()
    {
        var f = new Fixture();
        ExprId ga = f.Arena.App(f.C("g"), f.C("a")), type0 = f.Type0;
        f.Def("d1", f.TtoT, f.Iterated(3));

        Assert.Equal(f.Undeclared, f.Tc.Whnf(f.Undeclared));

        f.Def("c", type0, f.TtoT);
        f.Axiom("g", f.Undeclared);
        f.Def("r", f.T, ga);
    }

    /// <summary>
    /// A run starts with empty memos. What a caller's question left in them before the run
    /// was not found during a declaration of the run, and is not taken into it: here again
    /// "c is its own normal form", from before <c>c</c> was declared.
    /// </summary>
    [Fact]
    public void A_run_starts_with_empty_memos()
    {
        var f = new Fixture();
        ExprId ga = f.Arena.App(f.C("g"), f.C("a")), type0 = f.Type0;

        Assert.Equal(f.Undeclared, f.Tc.Whnf(f.Undeclared));

        f.Def("c", type0, f.TtoT);
        f.Axiom("g", f.Undeclared);
        f.Def("r", f.T, ga);
        Assert.Equal(1, f.Tc.RunsOfDeclarations);
        Assert.Equal(2, f.Tc.DeclarationsContinuingARun);
    }

    /// <summary>
    /// The second line of the argument for runs: a declaration during which a constant was
    /// looked up and found absent keeps nothing, because what was concluded from the absence
    /// stops holding when the constant is declared. No accepted declaration asks about an
    /// absent constant by itself, so the question is put from a callback in the middle of
    /// one.
    /// </summary>
    [Fact]
    public void A_declaration_that_asked_about_an_absent_constant_keeps_nothing()
    {
        var budget = new OnceInADeclaration();
        var f = new Fixture(budget: budget);
        ExprId ga = f.Arena.App(f.C("g"), f.C("a")), type0 = f.Type0;
        ExprId first = f.Iterated(3);

        budget.Armed = () => Assert.Equal(f.Undeclared, f.Tc.Whnf(f.Undeclared));
        f.Def("d1", f.TtoT, first);
        Assert.Null(budget.Armed);

        long runs = f.Tc.RunsOfDeclarations;
        long continued = f.Tc.DeclarationsContinuingARun;
        f.Def("c", type0, f.TtoT);
        Assert.Equal(runs + 1, f.Tc.RunsOfDeclarations);
        Assert.Equal(continued, f.Tc.DeclarationsContinuingARun);

        f.Axiom("g", f.Undeclared);
        f.Def("r", f.T, ga);
    }

    /// <summary>
    /// A "not equal" answers only in the declaration that found it. Two different axioms are
    /// compared from a callback inside one declaration of a run and again inside the next:
    /// the second comparison is made, not looked up.
    /// </summary>
    [Fact]
    public void A_not_equal_is_not_answered_from_an_earlier_declaration()
    {
        var budget = new OnceInADeclaration();
        var f = new Fixture(budget: budget);
        ExprId x = f.C("a"), y = f.C("a2");
        ExprId first = f.Iterated(3), second = f.Iterated(4), third = f.Iterated(5);

        budget.Armed = () => Assert.False(f.Tc.IsDefEq(x, y));
        f.Def("d1", f.TtoT, first);

        long hits = 0, misses = 0;
        budget.Armed = () =>
        {
            hits = f.Tc.DefEqCacheHits;
            misses = f.Tc.DefEqCacheMisses;
            Assert.False(f.Tc.IsDefEq(x, y));
            hits = f.Tc.DefEqCacheHits - hits;
            misses = f.Tc.DefEqCacheMisses - misses;
        };
        f.Def("d2", f.TtoT, second);

        Assert.Equal(1, f.Tc.DeclarationsContinuingARun);
        Assert.Equal(0, hits);
        Assert.Equal(1, misses);

        // Inside one declaration the answer is looked up, as it always was.
        budget.Armed = () =>
        {
            Assert.False(f.Tc.IsDefEq(x, y));
            hits = f.Tc.DefEqCacheHits;
            Assert.False(f.Tc.IsDefEq(x, y));
            hits = f.Tc.DefEqCacheHits - hits;
        };
        f.Def("d3", f.TtoT, third);
        Assert.Equal(1, hits);
    }

    /// <summary>
    /// A run does not grow past the terms it may keep: the declaration that takes it over
    /// ends it.
    /// </summary>
    [Fact]
    public void A_run_ends_when_it_holds_more_terms_than_it_may_keep()
    {
        var f = new Fixture(runTerms: 4);
        ExprId first = f.Iterated(8), second = f.Iterated(9);
        int loaded = f.Arena.Count;

        f.Def("d1", f.TtoT, first);
        Assert.Equal(loaded, f.Arena.Count);
        f.Def("d2", f.TtoT, second);
        Assert.Equal(loaded, f.Arena.Count);
        Assert.Equal(2, f.Tc.RunsOfDeclarations);
        Assert.Equal(0, f.Tc.DeclarationsContinuingARun);
    }

    /// <summary>
    /// A declaration whose name is reserved for a built-in changes which rules the checker
    /// applies once it is admitted. It ends the run before it and is in no run itself.
    /// </summary>
    [Fact]
    public void A_built_in_is_not_part_of_a_run()
    {
        var names = new NameTable();
        var levels = new LevelArena();
        var arena = new ExprArena(levels);
        var tc = new TypeChecker(new Env(), arena) { MotiveUniverse = names.FromParts("u"), UseValueChecker = false };
        TestBuiltins builtins = TestBuiltins.Reserve(names, arena, tc).AddNat();
        ExprId natToNat = builtins.Arrow(builtins.Nat, builtins.Nat);
        ExprId identity = arena.Lam(names.FromParts("x"), builtins.Nat, arena.BVar(0));
        tc.RunTerms = 1 << 20;

        void Def(string name)
            => tc.AddDeclaration(ConstantKind.Definition, names.FromParts(name), [], natToNat, identity);

        Def("d1");
        Def("d2");
        Assert.Equal(1, tc.RunsOfDeclarations);
        Assert.Equal(1, tc.DeclarationsContinuingARun);

        builtins.AddAdd();
        Assert.Equal(1, tc.RunsOfDeclarations);
        Assert.Equal(1, tc.DeclarationsContinuingARun);

        // The built-in left no run open for the next declaration to continue.
        Def("d3");
        Assert.Equal(2, tc.RunsOfDeclarations);
        Assert.Equal(1, tc.DeclarationsContinuingARun);
    }

    /// <summary>
    /// With runs or without, the same declarations are accepted and the same refused.
    /// </summary>
    [Fact]
    public void The_verdicts_are_the_same_with_and_without_runs()
    {
        static string Verdicts(Fixture f)
        {
            ExprArena a = f.Arena;
            (string Name, ExprId Type, ExprId Value)[] declarations =
            [
                ("d1", f.TtoT, f.Iterated(3)),
                ("d2", f.TtoT, f.Iterated(4)),
                ("bad1", f.TtoT, f.Lam(f.C("T"), a.App(f.C("f"), f.C("b")))),
                ("d3", f.T, a.App(f.Iterated(2), f.C("a"))),
                ("bad2", f.C("U"), a.App(f.Iterated(2), f.C("a"))),
                ("d4", f.TtoT, f.Lam(f.C("T"), a.App(f.Iterated(2), a.App(f.Iterated(3), f.B(0))))),
                ("d5", f.TtoT, f.Iterated(6)),
            ];

            string verdicts = "";
            foreach ((string name, ExprId type, ExprId value) in declarations)
            {
                try
                {
                    f.Def(name, type, value);
                    verdicts += "+";
                }
                catch (TypeCheckException)
                {
                    verdicts += "-";
                }
            }

            return verdicts;
        }

        Assert.Equal("++-+-++", Verdicts(new Fixture(runTerms: 0)));
        Assert.Equal("++-+-++", Verdicts(new Fixture()));
    }
}
