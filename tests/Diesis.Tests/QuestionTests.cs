// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Runtime.ExceptionServices;
using System.Threading;
using Diesis.Kernel;
using Xunit;

namespace Diesis.Tests;

/// <summary>Terms built in C# mean what they look like, and are judged as any other question.</summary>
public sealed class QuestionTests : IDisposable
{
    private static readonly Term Nat = Term.Constant("Nat"), Zero = Term.Constant("Nat.zero"), Succ = Term.Constant("Nat.succ");

    private readonly string _path = Path.GetTempFileName();

    public void Dispose() => File.Delete(_path);

    private ProofSession OnPrelude()
    {
        File.WriteAllText(_path, LeanCorePrelude.Text());
        ProofSession session = ProofSession.Open(_path);
        Assert.Equal(CheckVerdict.Accepted, session.Base.Verdict);
        return session;
    }

    private static Term Equal(Term type, Term left, Term right) => Term.Constant("Eq", 1)[type, left, right];

    private static Term Refl(Term type, Term value) => Term.Constant("Eq.refl", 1)[type, value];

    private static void Proved(ProofSession session, Question question, string name)
    {
        CheckResult result = session.Check(question);
        Assert.True(result.Verdict == CheckVerdict.Accepted, $"{result.FailedDeclaration} {result.Reason}\n{question}");
        Assert.True(result.Declarations[name].IsProved);
    }

    [Fact]
    public void A_theorem_and_what_uses_it()
    {
        ProofSession session = OnPrelude();
        var question = new Question();
        Term two = question.Definition("two", Nat, Succ[Succ[Zero]]);
        Term same = question.Theorem("mine.same", Term.Pi("n", Nat, n => Equal(Nat, n, n)), Term.Lambda("n", Nat, n => Refl(Nat, n)));
        question.Theorem("mine.two", Equal(Nat, two, Term.Number(2)), same[two]);
        Proved(session, question, "mine.two");
        Assert.Empty(session.Describe("two", "mine.same"));
    }

    [Fact]
    public void Variables_are_the_ones_that_were_named()
    {
        ProofSession session = OnPrelude();
        // fun a b => (a, b) in each order, so that a wrong number of a variable is a wrong type.
        Term Statement(bool first) => Term.Pi("p", Term.Prop, p => Term.Pi("q", Term.Prop, q => Term.Arrow(p, Term.Arrow(q, first ? p : q))));
        Term Proof(bool first) => Term.Lambda("p", Term.Prop, p => Term.Lambda("q", Term.Prop, q => Term.Lambda("h", p, h => Term.Lambda("k", q, k => first ? h : k))));
        foreach (bool first in (bool[])[true, false])
        {
            var right = new Question();
            right.Theorem("t", Statement(first), Proof(first));
            Proved(session, right, "t");
            var wrong = new Question();
            wrong.Theorem("t", Statement(first), Proof(!first));
            CheckResult result = session.Check(wrong);
            Assert.Equal((CheckVerdict.Rejected, "t"), (result.Verdict, result.FailedDeclaration));
        }
    }

    [Fact]
    public void One_term_can_stand_in_many_places()
    {
        ProofSession session = OnPrelude();
        // The same C# object below different numbers of binders, with and without variables in it, and shared so
        // often that a copy for each use would not fit into memory.
        Term big = Zero;
        for (int i = 0; i < 200; i++) big = Term.Lambda("f", Term.Arrow(Nat, Term.Arrow(Nat, Nat)), f => Zero)[Term.Lambda("x", Nat, x => Term.Lambda("y", Nat, y => big))];
        var question = new Question();
        question.Definition("big", Nat, big);
        question.Theorem("shared", Term.Pi("n", Nat, n =>
        {
            Term next = Succ[n];
            return Term.Pi("m", Nat, m => Equal(Nat, Term.Let("k", Nat, next, k => Term.Lambda("z", Nat, _ => next)[m]), next));
        }), Term.Lambda("n", Nat, n => Term.Lambda("m", Nat, m => Refl(Nat, Succ[n]))));
        Proved(session, question, "shared");

        Term twice = Term.Prop;
        for (int i = 0; i < 100; i++) twice = Term.Arrow(twice, twice);
        var wide = new Question();
        wide.Definition("wide", Term.Type, twice);
        Assert.InRange(wide.ToString().Length, 1000, 40_000);
    }

    [Fact]
    public void Universes_and_every_kind_of_term()
    {
        ProofSession session = OnPrelude();
        Universe u = Universe.Parameter("u"), v = Universe.Parameter("v");
        var question = new Question();
        question.Definition("compose", Term.Pi("A", Term.Sort(u), a => Term.Pi("B", Term.Sort(v), b => Term.Arrow(Term.Arrow(a, b), Term.Arrow(a, b)), TermBinder.Implicit), TermBinder.Implicit),
            Term.Lambda("A", Term.Sort(u), a => Term.Lambda("B", Term.Sort(v), b => Term.Lambda("f", Term.Arrow(a, b), f => Term.Lambda("x", a, x => f[x])))), "u", "v");
        question.Theorem("uses", Equal(Nat, Term.Constant("compose", 1, Universe.Max(1, Universe.IMax(0, 1)))[Nat, Nat, Succ, Zero], Term.Number(1)), Refl(Nat, Term.Number(1)));
        question.Definition("words", Term.Constant("String"), Term.Text("a \"line\"\n ünd ∀"));
        Proved(session, question, "uses");
    }

    /// <summary>The larger of two levels, and the one that is zero if the second is: each has to be the one that was asked for.</summary>
    [Fact]
    public void The_two_maxima_of_levels_are_kept_apart()
    {
        ProofSession session = OnPrelude();
        CheckVerdict IsSort(Universe level, int number)
        {
            var question = new Question();
            // Sort l has the type Sort (n + 1) only if l is n.
            question.Definition("sort", Term.Sort(number + 1), Term.Sort(level));
            return session.Check(question).Verdict;
        }
        foreach ((Universe level, int number, int other) in new[] { (Universe.Max(1, 0), 1, 0), (Universe.Max(0, 1), 1, 0), (Universe.IMax(1, 0), 0, 1), (Universe.IMax(0, 1), 1, 0), (Universe.IMax(2, 1), 2, 1) })
        {
            Assert.Equal(CheckVerdict.Accepted, IsSort(level, number));
            Assert.Equal(CheckVerdict.Rejected, IsSort(level, other));
        }
    }

    [Fact]
    public void What_is_assumed_is_not_proved()
    {
        ProofSession session = OnPrelude();
        var question = new Question();
        Term wrong = question.Axiom("assumed", Equal(Nat, Term.Number(0), Term.Number(1)));
        question.Theorem("rests", Equal(Nat, Term.Number(0), Term.Number(1)), wrong);
        CheckResult result = session.Check(question);
        Assert.Equal(CheckVerdict.Accepted, result.Verdict);
        Assert.False(result.Declarations["rests"].IsProved);
        Assert.Equal(["assumed"], result.Axioms.Select(a => a.Name));
    }

    [Fact]
    public void A_structure_is_made_and_read()
    {
        ProofSession session = OnPrelude();
        var question = new Question();
        Term point = question.Structure("Point", ("x", Nat), ("next", Term.Arrow(Nat, Nat)), ("y", Nat)), make = Term.Constant("Point.mk");
        Term empty = question.Structure("Empty.One");
        question.Theorem("one", Term.Pi("a", empty, a => Equal(empty, a, Term.Constant("Empty.One.mk"))), Term.Lambda("a", empty, a => Refl(empty, a)));
        Term known = make[Zero, Succ, Succ[Zero]];
        question.Theorem("x", Equal(Nat, Term.Constant("Point.x")[known], Zero), Refl(Nat, Zero));
        question.Theorem("y", Equal(Nat, Term.Constant("Point.next")[known, Term.Constant("Point.y")[known]], Term.Number(2)), Refl(Nat, Term.Number(2)));
        // An object is what its fields make, and the recursor gives the fields to a function.
        question.Theorem("whole", Term.Pi("p", point, p => Equal(point, make[Term.Constant("Point.x")[p], Term.Constant("Point.next")[p], Term.Constant("Point.y")[p]], p)), Term.Lambda("p", point, p => Refl(point, p)));
        Term read = Term.Constant("Point.rec", 1)[Term.Lambda("_", point, _ => Nat), Term.Lambda("x", Nat, x => Term.Lambda("next", Term.Arrow(Nat, Nat), next => Term.Lambda("y", Nat, y => next[y])))];
        question.Theorem("rec", Equal(Nat, read[known], Term.Number(2)), Refl(Nat, Term.Number(2)));
        Proved(session, question, "rec");

        // A value of another type, and a wrong value.
        void Refused(Action<Question> add, string name)
        {
            var wrong = new Question();
            wrong.Structure("Point", ("x", Nat), ("y", Nat));
            add(wrong);
            CheckResult result = session.Check(wrong);
            Assert.Equal((CheckVerdict.Rejected, name), (result.Verdict, result.FailedDeclaration));
        }
        Refused(wrong => wrong.Theorem("t", Equal(Nat, Term.Constant("Point.x")[make[Zero, Succ]], Zero), Refl(Nat, Zero)), "t");
        Refused(wrong => wrong.Theorem("t", Equal(Nat, Term.Constant("Point.x")[make[Succ[Zero], Zero]], Zero), Refl(Nat, Zero)), "t");
    }

    /// <summary>The kernel makes the recursor itself and compares, so a structure that is not one is refused.</summary>
    [Fact]
    public void A_structure_that_uses_itself_or_is_too_large_is_refused()
    {
        ProofSession session = OnPrelude();
        foreach (Term field in new[] { Term.Type, Term.Number(1) })
        {
            var question = new Question();
            question.Structure("Loop", ("field", field));
            Assert.Equal((CheckVerdict.Rejected, "Loop"), (session.Check(question).Verdict, session.Check(question).FailedDeclaration));
        }

        // Here the question says no. The kernels up to 4.37 accept the one below an abbreviation that forgets it, as a type that uses itself.
        Term loop = Term.Constant("Loop"), forgets = Term.Constant("forgets");
        foreach (Term field in new[] { loop, Term.Arrow(loop, Nat), Term.Arrow(Nat, loop), Term.Constant("\u00abLoop\u00bb"), forgets[loop], Term.Let("n", Nat, Zero, _ => loop), forgets[Term.Projection("Loop", 0, Zero)] })
            NothingIsLeft(question => question.Structure("Loop", ("good", Nat), ("field", field)));
    }

    /// <summary>A name is only wrong at the second field, when the type and the first field could stand there already.</summary>
    [Theory]
    [InlineData("")]
    [InlineData("a..b")]
    public void A_structure_with_a_wrong_name_leaves_nothing_behind(string name)
        => NothingIsLeft(question => question.Structure("Two", ("good", Nat), (name, Nat)));

    private void NothingIsLeft(Action<Question> add)
    {
        var question = new Question();
        question.Definition("forgets", Term.Arrow(Term.Type, Term.Type), Term.Lambda("t", Term.Type, _ => Nat));
        Assert.Throws<ArgumentException>(() => add(question));
        question.Theorem("after", Equal(Nat, Zero, Zero), Refl(Nat, Zero));
        CheckResult result = OnPrelude().Check(question);
        Assert.Equal(CheckVerdict.Accepted, result.Verdict);
        Assert.Equal(["after", "forgets"], result.Declarations.Keys.Order(StringComparer.Ordinal));
    }

    /// <summary>
    /// The runtime calls this handler at every exception, so also in the middle of a check, when the question has declared something and not
    /// taken it back yet. What is asked there is a question of its own.
    /// </summary>
    [Fact]
    public void A_question_in_the_middle_of_another_one_changes_neither()
    {
        ProofSession session = OnPrelude();
        static Question Ask(Action<Question> add)
        {
            var question = new Question();
            add(question);
            return question;
        }
        Question Claim(string name, int a, int b) => Ask(question => question.Theorem(name, Equal(Nat, Term.Number(a), Term.Number(b)), Refl(Nat, Term.Number(b))));
        Question outer = Ask(question =>
        {
            question.Structure("Point", ("x", Nat));
            question.Theorem("first", Equal(Nat, Zero, Zero), Refl(Nat, Zero));
            question.Theorem("wrong", Equal(Nat, Zero, Succ[Zero]), Refl(Nat, Zero));
        });
        // The check runs on a thread of its own, which takes this mark with it. Other tests throw exceptions too.
        var isHere = new AsyncLocal<bool>();
        var inside = new List<(CheckVerdict, string?)>();
        void Handler(object? sender, FirstChanceExceptionEventArgs thrown)
        {
            if (!isHere.Value || inside.Count > 0) return;
            isHere.Value = false;
            foreach (Question question in new[] { Claim("first", 2, 2), Claim("wrong", 2, 3), Ask(static q => q.Theorem("uses", Equal(Nat, Zero, Zero), Term.Constant("first"))), Ask(static q => q.Structure("Point")) })
            {
                CheckResult answer = session.Check(question);
                inside.Add((answer.Verdict, answer.FailedDeclaration));
            }
            isHere.Value = true;
        }

        CheckResult result;
        AppDomain.CurrentDomain.FirstChanceException += Handler;
        try
        {
            isHere.Value = true;
            result = session.Check(outer);
        }
        finally
        {
            isHere.Value = false;
            AppDomain.CurrentDomain.FirstChanceException -= Handler;
        }
        Assert.Equal((CheckVerdict.Rejected, "wrong"), (result.Verdict, result.FailedDeclaration));
        Assert.Equal([(CheckVerdict.Accepted, null), (CheckVerdict.Rejected, "wrong"), (CheckVerdict.Rejected, "uses"), (CheckVerdict.Accepted, null)], inside);
        Proved(session, Claim("wrong", 4, 4), "wrong");
        Assert.Equal(CheckVerdict.Rejected, session.Check(Claim("first", 4, 5)).Verdict);
    }

    [Fact]
    public void Mistakes_are_told_where_they_are_made()
    {
        var question = new Question();
        Term escaped = Zero;
        _ = Term.Lambda("x", Nat, x => escaped = x);
        Assert.Contains("used outside of the binder", Assert.Throws<ArgumentException>(() => question.Definition("d", Nat, escaped)).Message, StringComparison.Ordinal);
        Assert.Throws<ArgumentException>(() => question.Theorem("a..b", Term.Prop, Term.Prop));
        Assert.Throws<ArgumentOutOfRangeException>(() => Term.Number(-1));
        Assert.Throws<ArgumentOutOfRangeException>(() => Term.Sort(-1));
        Assert.Throws<ArgumentNullException>(() => Term.Lambda("x", null!, x => x));

        // Half of a character is no text of Lean, and it is not replaced by another one.
        Assert.Throws<ArgumentException>(() => question.Definition("text", Term.Constant("String"), Term.Text("\ud800")));

        // A term deeper than the stack is refused, and the process goes on.
        Term deepTerm = Zero;
        Universe deepLevel = 0;
        for (int i = 0; i < 1_000_000; i++)
        {
            deepTerm = Term.Constant("Nat.succ")[deepTerm];
            deepLevel = Universe.Max(deepLevel, 0);
        }
        Assert.Throws<InsufficientExecutionStackException>(() => question.Definition("deep", Nat, deepTerm));
        Assert.Throws<InsufficientExecutionStackException>(() => question.Definition("deep", Term.Sort(deepLevel), Nat));

        // An unknown constant is the kernel's to refuse.
        ProofSession session = OnPrelude();
        var unknown = new Question();
        unknown.Theorem("t", Term.Constant("Nowhere"), Zero);
        Assert.Equal(CheckVerdict.Rejected, session.Check(unknown).Verdict);
    }
}
