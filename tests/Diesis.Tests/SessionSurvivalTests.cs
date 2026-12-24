// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

#if DIESIS_V5
using System;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// What does not end the session that the declarations checked in order share in the value
/// kernel: a question put to the checker from outside a declaration, which is answered in a
/// session of its own, and the constructor types of a family that has no constructors, which
/// are nothing to check.
/// </summary>
public sealed class SessionSurvivalTests
{
    private sealed class Fixture
    {
        public NameTable Names { get; } = new();
        public LevelArena Levels { get; } = new();
        public ExprArena Arena { get; }
        public Env Env { get; } = new();
        public TypeChecker Tc { get; }
        public ExprId T { get; }
        public ExprId A { get; }
        public ExprId TtoT { get; }

        public Fixture(int sessionBudget = -1)
        {
            Arena = new ExprArena(Levels);
            Tc = new TypeChecker(Env, Arena) { MotiveUniverse = Names.FromParts("u"), UseValueChecker = true };
            if (sessionBudget >= 0) Tc.ValueSessionBudget = sessionBudget;

            // T : Type, a : T, f : T -> T, i := fun x : T => x.
            Axiom("T", Type0);
            T = C("T");
            Axiom("a", T);
            A = C("a");
            TtoT = Arrow(T, T);
            Axiom("f", TtoT);
            Def("i", TtoT, Arena.Lam(N("x"), T, Arena.BVar(0)));
        }

        public ExprId Type0 => Arena.Sort(Levels.Literal(1));
        public NameId N(string s) => Names.FromParts(s);
        public NameId Sub(string parent, string child) => Names.Str(N(parent), child);
        public ExprId C(string s) => Arena.Const(N(s), ReadOnlySpan<LevelId>.Empty);
        public ExprId Arrow(ExprId a, ExprId b) => Arena.Forall(N("_"), a, b);
        public ExprId App(string head, ExprId arg) => Arena.App(C(head), arg);

        /// <summary><c>f (f ... (f a))</c>, with <paramref name="n"/> applications.</summary>
        public ExprId Iterated(int n)
        {
            ExprId body = A;
            for (int k = 0; k < n; k++) body = App("f", body);
            return body;
        }

        public void Axiom(string name, ExprId type)
            => Tc.AddDeclaration(ConstantKind.Axiom, N(name), [], type, null);

        public void Def(string name, ExprId type, ExprId value)
            => Tc.AddDeclaration(ConstantKind.Definition, N(name), [], type, value);
    }

    /// <summary>
    /// The three questions are answered, each counted as a direct call, and the declaration
    /// after them goes on in the session of the one before them.
    /// </summary>
    [Fact]
    public void A_question_from_outside_does_not_end_the_session_of_the_declarations()
    {
        var f = new Fixture();
        // Every term is made before the declarations, so that no run of terms is in the way.
        ExprId d1 = f.Iterated(2), d2 = f.Iterated(3), ia = f.App("i", f.A), fa = f.App("f", f.A);
        f.Def("d1", f.T, d1);
        long runs = f.Tc.RunsOfDeclarations;
        long continued = f.Tc.DeclarationsContinuingARun;
        long direct = f.Tc.ValueCheckerDirectCalls;

        Assert.True(f.Tc.IsDefEq(ia, f.A));
        Assert.False(f.Tc.IsDefEq(fa, f.A));
        Assert.Equal(f.T, f.Tc.Infer(fa));
        Assert.Equal(f.A, f.Tc.Whnf(ia));
        Assert.Equal(direct + 4, f.Tc.ValueCheckerDirectCalls);

        f.Def("d2", f.T, d2);
        Assert.Equal(runs, f.Tc.RunsOfDeclarations);
        Assert.Equal(continued + 1, f.Tc.DeclarationsContinuingARun);
    }

    /// <summary>
    /// A "not equal" found for a question is not an answer for a declaration, nor the other
    /// way about: the declaration that needs the two terms equal is refused on its own account,
    /// and the question is answered the same before and after it.
    /// </summary>
    [Fact]
    public void Questions_and_declarations_do_not_answer_for_each_other()
    {
        var f = new Fixture();
        ExprId fa = f.App("f", f.A), ia = f.App("i", f.A);
        // eqT : T -> T -> Type, r : (x : T) -> eqT x x.
        f.Axiom("eqT", f.Arrow(f.T, f.Arrow(f.T, f.Type0)));
        ExprId Eq(ExprId x, ExprId y) => f.Arena.App(f.Arena.App(f.C("eqT"), x), y);
        f.Axiom("r", f.Arena.Forall(f.N("x"), f.T, Eq(f.Arena.BVar(0), f.Arena.BVar(0))));
        ExprId refl = f.App("r", f.A);
        ExprId wrong = Eq(fa, f.A), right = Eq(ia, f.A);

        Assert.False(f.Tc.IsDefEq(fa, f.A));
        Assert.True(f.Tc.IsDefEq(ia, f.A));
        Assert.Throws<TypeCheckException>(() => f.Def("bad", wrong, refl));
        Assert.False(f.Env.Contains(f.N("bad")));
        f.Def("good", right, refl);
        Assert.False(f.Tc.IsDefEq(fa, f.A));
        Assert.True(f.Tc.IsDefEq(ia, f.A));
        Assert.Throws<TypeCheckException>(() => f.Def("bad", wrong, refl));
    }

    /// <summary>
    /// The session of the questions sees what has been admitted since it began: a name that
    /// was unknown when first asked about is known once it is declared, and unfolds.
    /// </summary>
    [Fact]
    public void A_question_sees_the_declarations_admitted_since_the_last_one()
    {
        var f = new Fixture();
        ExprId later = f.C("later"), fa = f.App("f", f.A);

        Assert.True(f.Tc.IsDefEq(f.App("i", f.A), f.A));
        Assert.ThrowsAny<TypeCheckException>(() => f.Tc.Infer(later));
        f.Def("later", f.T, fa);
        Assert.Equal(f.T, f.Tc.Infer(later));
        Assert.Equal(fa, f.Tc.Whnf(later));
        Assert.True(f.Tc.IsDefEq(later, fa));
        Assert.False(f.Tc.IsDefEq(later, f.A));
    }

    /// <summary>
    /// With and without sessions, and so with and without a checker of their own for the
    /// questions, the same questions between the same declarations have the same answers.
    /// </summary>
    [Fact]
    public void The_answers_are_those_of_a_checker_without_sessions()
    {
        string Transcript(int budget)
        {
            var f = new Fixture(budget);
            var log = new System.Text.StringBuilder();
            for (int n = 1; n <= 6; n++)
            {
                ExprId term = f.Iterated(n), wrapped = f.App("i", term), prior = f.C($"d{n - 1}");
                log.Append(f.Tc.IsDefEq(wrapped, term) ? 'e' : 'n');
                log.Append(f.Tc.IsDefEq(wrapped, f.A) ? 'e' : 'n');
                log.Append(f.Tc.Infer(wrapped) == f.T ? 't' : '?');
                log.Append(f.Tc.Whnf(wrapped) == term ? 'w' : '?');
                if (n > 1) log.Append(f.Tc.IsDefEq(prior, f.Iterated(n - 1)) ? 'p' : '?');
                f.Def($"d{n}", f.T, wrapped);
                log.Append(f.Env.Contains(f.N($"d{n}")) ? '+' : '-');
            }
            return log.ToString();
        }

        string with = Transcript(-1);
        Assert.Equal(Transcript(0), with);
        Assert.Equal("entw+entwp+entwp+entwp+entwp+entwp+", with);
    }

    /// <summary>
    /// A family without constructors is admitted in the session of the declarations around
    /// it, and what follows goes on in that session: its constructor types, of which there are
    /// none, take no place in the run that the type of its recursor would then have to share.
    /// </summary>
    [Fact]
    public void A_family_without_constructors_does_not_end_the_session()
    {
        var f = new Fixture();
        ExprId d1 = f.Iterated(2), d2 = f.Iterated(3);
        f.Def("d1", f.T, d1);
        long runs = f.Tc.RunsOfDeclarations;

        f.Tc.AddInductive(new InductiveDecl(f.N("Void"), [], f.Type0, 0, 0, []), f.Sub("Void", "rec"));
        Assert.True(f.Env.Contains(f.N("Void")));
        Assert.True(f.Env.Contains(f.Sub("Void", "rec")));

        f.Def("d2", f.T, d2);
        Assert.Equal(runs, f.Tc.RunsOfDeclarations);

        // The eliminator is the one generated for it: Void.rec.{u} : (motive : Void -> Sort u) -> (t : Void) -> motive t.
        LevelId u = f.Levels.Param(f.N("u"));
        ExprId rec = f.Arena.Const(f.Sub("Void", "rec"), [u]);
        ExprId type = f.Tc.Infer(rec);
        Assert.Equal(ExprKind.ForallE, f.Arena.Kind(type));
        ExprId motive = f.Arena.BindingDomain(type);
        Assert.Equal(ExprKind.ForallE, f.Arena.Kind(motive));
        Assert.Equal(f.C("Void"), f.Arena.BindingDomain(motive));
    }

    /// <summary>
    /// The same in the value kernel itself, where the runs are counted: no types checked at a
    /// place leave that place to the types checked next, and a universe parameter named twice
    /// is refused whether or not there is a type to check.
    /// </summary>
    [Fact]
    public void Checking_no_types_takes_no_place_in_the_run()
    {
        var f = new Fixture();
        var vc = new ValueChecker(f.Tc, f.Env, f.Arena, f.Levels);
        long fuel = 1_000;
        void Check(ReadOnlySpan<ExprId> types, NameId[] levelParams, int order)
            => vc.CheckClosedTypes(types, null, levelParams, order, builtinsMask: 0,
                checkState: null, readableState: 0, cancellation: null, resourceBudget: null,
                nat: null, str: null, natName: NameId.Anonymous, stringName: NameId.Anonymous, ref fuel);

        Check([f.TtoT], [], order: 10);
        Assert.Equal(1, vc.RunsOfDeclarations);
        Assert.Equal(0, vc.DeclarationsContinuingARun);
        long spent = fuel;

        Check([], [], order: 11);
        Assert.Equal(spent, fuel);
        Check([f.Arrow(f.T, f.TtoT)], [], order: 11);
        Assert.Equal(1, vc.RunsOfDeclarations);
        Assert.Equal(1, vc.DeclarationsContinuingARun);

        // Two checks that do check something at one place are still two runs.
        Check([f.TtoT], [], order: 11);
        Assert.Equal(2, vc.RunsOfDeclarations);

        NameId v = f.N("v");
        Assert.Throws<TypeCheckException>(() => Check([], [v, v], order: 12));
        Assert.Throws<TypeCheckException>(() => Check([f.TtoT], [v, v], order: 12));
        // What is not a type is refused after nothing was checked at the same place.
        Check([], [], order: 12);
        Assert.Throws<TypeCheckException>(() => Check([f.A], [], order: 12));
    }

    /// <summary>
    /// A family without constructors whose type is not a type is still refused, and one with
    /// a universe parameter named twice is refused as before.
    /// </summary>
    [Fact]
    public void A_family_without_constructors_is_still_checked()
    {
        var f = new Fixture();
        Assert.ThrowsAny<Exception>(() => f.Tc.AddInductive(
            new InductiveDecl(f.N("Bad"), [], f.A, 0, 0, []), f.Sub("Bad", "rec")));
        Assert.False(f.Env.Contains(f.N("Bad")));

        NameId v = f.N("v");
        Assert.ThrowsAny<Exception>(() => f.Tc.AddInductive(
            new InductiveDecl(f.N("Twice"), [v, v], f.Arena.Sort(f.Levels.Param(v)), 0, 0, []), f.Sub("Twice", "rec")));
        Assert.False(f.Env.Contains(f.N("Twice")));

        f.Tc.AddInductive(new InductiveDecl(f.N("Bad"), [], f.Type0, 0, 0, []), f.Sub("Bad", "rec"));
        Assert.True(f.Env.Contains(f.Sub("Bad", "rec")));
    }
}
#endif
