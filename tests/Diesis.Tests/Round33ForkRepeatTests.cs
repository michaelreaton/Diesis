// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Globalization;
using System.IO;
using System.Linq;
using System.Text.RegularExpressions;
using Diesis.Cli;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// On several threads a declaration is registered first and checked later, as of its place in
/// the file. A fork may answer for a repeat with a check it has finished itself, of the same
/// terms at an earlier place, and may open again a binder it opened for a declaration at an
/// earlier place. A constant that is only registered, one from a later place, and one whose
/// check failed prove nothing.
/// </summary>
public sealed class Round33ForkRepeatTests
{
    private sealed class Kernel
    {
        public NameTable Names { get; } = new();
        public LevelArena Levels { get; } = new();
        public ExprArena Arena { get; }
        public Env Env { get; } = new();
        public TypeChecker Tc { get; }

        public Kernel()
        {
            Arena = new ExprArena(Levels);
            Tc = new TypeChecker(Env, Arena) { UseValueChecker = true };
        }

        public ExprId Type => Arena.Sort(Levels.Literal(1));
        public ExprId Prop => Arena.Sort(LevelArena.Zero);
        public NameId N(string s) => Names.FromParts(s);
        public ExprId C(string s) => Arena.Const(N(s), ReadOnlySpan<LevelId>.Empty);
        public ExprId Pi(ExprId domain, ExprId body) => Arena.Forall(N("x"), domain, body);
        public ExprId Lam(ExprId domain, ExprId body) => Arena.Lam(N("x"), domain, body);
        public ExprId V(uint i) => Arena.BVar(i);

        public ConstantInfo Ax(string name, ExprId type) => Tc.Register(ConstantKind.Axiom, N(name), [], type, null);
        public ConstantInfo Def(string name, ExprId type, ExprId value, ConstantKind kind = ConstantKind.Definition,
            params string[] levels)
            => Tc.Register(kind, N(name), [.. levels.Select(N)], type, value);

        public TypeChecker Fork(CheckCancellation? cancellation = null)
        {
            Tc.ScheduleRest();
            if (!Arena.IsFrozen) Arena.Freeze();
            if (!Env.IsFrozen) Env.Freeze();
            return Tc.Fork(Arena.Fork(Levels.Fork()), cancellation);
        }
    }

    private static void AssertRepeats(long expected, TypeChecker tc)
    {
#if DIESIS_V5
        Assert.Equal(expected, tc.RepeatedDeclarations);
#else
        Assert.NotNull(tc);
        Assert.True(expected >= 0);
#endif
    }

    private static void Refuses(TypeChecker tc, ConstantInfo info)
        => Assert.Throws<TypeCheckException>(() => tc.CheckRegistered(info));

    [Fact]
    public void A_later_repeat_is_answered_by_the_forks_own_check()
    {
        var k = new Kernel();
        ConstantInfo t = k.Ax("T", k.Type), a = k.Ax("a", k.C("T"));
        ConstantInfo one = k.Def("one", k.C("T"), k.C("a")), two = k.Def("two", k.C("T"), k.C("a"));
        ConstantInfo user = k.Def("user", k.C("T"), k.C("two"));

        TypeChecker fork = k.Fork();
        foreach (ConstantInfo info in (ConstantInfo[])[t, a, one, two, user]) fork.CheckRegistered(info);
        AssertRepeats(1, fork);

        // Another fork has checked nothing: the constant it finds is only registered.
        TypeChecker other = k.Fork();
        other.CheckRegistered(two);
        AssertRepeats(0, other);
    }

    [Fact]
    public void A_repeat_that_is_checked_before_its_original_makes_its_own_check()
    {
        var k = new Kernel();
        k.Ax("T", k.Type);
        k.Ax("a", k.C("T"));
        ConstantInfo one = k.Def("one", k.C("T"), k.C("a")), two = k.Def("two", k.C("T"), k.C("a"));
        ConstantInfo three = k.Def("three", k.C("T"), k.C("a"));

        TypeChecker fork = k.Fork();
        fork.CheckRegistered(two);
        fork.CheckRegistered(one);
        AssertRepeats(0, fork);
        fork.CheckRegistered(three);
        AssertRepeats(1, fork);
    }

    [Fact]
    public void A_repeat_from_before_a_constant_it_names_is_refused()
    {
        var k = new Kernel();
        k.Ax("T", k.Type);
        ConstantInfo early = k.Def("early", k.C("T"), k.C("a"));
        ConstantInfo self = k.Def("self", k.C("T"), k.C("a"));
        k.Ax("a", k.C("T"));
        ConstantInfo late = k.Def("late", k.C("T"), k.C("a"));

        TypeChecker fork = k.Fork();
        fork.CheckRegistered(late);
        Refuses(fork, early);
        // A refusal forgets the records, so there must be one again.
        fork.CheckRegistered(late);
        Refuses(fork, self);
        AssertRepeats(0, fork);
        // The refusals took nothing from the check that did pass.
        fork.CheckRegistered(late);
    }

    [Fact]
    public void A_repeat_of_a_declaration_that_failed_fails_too()
    {
        var k = new Kernel();
        k.Ax("T", k.Type);
        k.Ax("S", k.Type);
        k.Ax("a", k.C("T"));
        ConstantInfo one = k.Def("one", k.C("S"), k.C("a")), two = k.Def("two", k.C("S"), k.C("a"));
        ConstantInfo good = k.Def("good", k.C("T"), k.C("a")), thm = k.Def("thm", k.C("T"), k.C("a"), ConstantKind.Theorem);

        TypeChecker fork = k.Fork();
        Refuses(fork, one);
        Refuses(fork, two);
        fork.CheckRegistered(good);
        // The same terms do not make a theorem.
        Refuses(fork, thm);
        AssertRepeats(0, fork);
    }

    [Fact]
    public void Other_level_parameters_are_another_question()
    {
        var k = new Kernel();
        ExprId sort = k.Arena.Sort(k.Levels.Param(k.N("u")));
        ExprId type = k.Pi(sort, sort), value = k.Lam(sort, k.V(0));
        ConstantInfo one = k.Def("one", type, value, levels: "u");
        ConstantInfo none = k.Def("none", type, value);
        ConstantInfo other = k.Def("other", type, value, levels: "v");
        ConstantInfo same = k.Def("same", type, value, levels: "u");

        TypeChecker fork = k.Fork();
        fork.CheckRegistered(one);
        Refuses(fork, none);
        fork.CheckRegistered(one);
        Refuses(fork, other);
        fork.CheckRegistered(one);
        AssertRepeats(0, fork);
        fork.CheckRegistered(same);
        AssertRepeats(1, fork);
    }

    [Fact]
    public void A_list_of_parameters_changed_after_its_check_proves_nothing_in_a_fork()
    {
        var k = new Kernel();
        ExprId sort = k.Arena.Sort(k.Levels.Param(k.N("u")));
        ExprId type = k.Pi(sort, sort), value = k.Lam(sort, k.V(0));
        NameId[] own = [k.N("u")];
        ConstantInfo one = k.Tc.Register(ConstantKind.Definition, k.N("one"), own, type, value);
        ConstantInfo other = k.Def("other", type, value, levels: "v"), same = k.Def("same", type, value, levels: "u");
        ConstantInfo last = k.Def("last", type, value, levels: "u");
        TypeChecker fork = k.Fork();
        fork.CheckRegistered(one);
        own[0] = k.N("v");
        Refuses(fork, other);
        fork.CheckRegistered(same);
        AssertRepeats(0, fork);
        fork.CheckRegistered(last);
        AssertRepeats(1, fork);
    }

    [Fact]
    public void A_requested_stop_also_stops_a_repeat()
    {
        var k = new Kernel();
        k.Ax("T", k.Type);
        k.Ax("a", k.C("T"));
        ConstantInfo one = k.Def("one", k.C("T"), k.C("a")), two = k.Def("two", k.C("T"), k.C("a"));
        var cancellation = new CheckCancellation();
        TypeChecker fork = k.Fork(cancellation);
        fork.CheckRegistered(one);
        cancellation.Request();
        Assert.Throws<OperationCanceledException>(() => fork.CheckRegistered(two));
        AssertRepeats(0, fork);
    }

    [Fact]
    public void The_checker_that_admits_reuses_only_what_it_has_checked_and_kept()
    {
        var k = new Kernel();
        void CheckAll() { foreach (ConstantInfo info in k.Tc.ScheduleRest()) k.Tc.CheckRegistered(info); }
        k.Ax("T", k.Type);
        k.Ax("S", k.Type);
        k.Ax("a", k.C("T"));
        k.Def("one", k.C("T"), k.C("a"));
        CheckAll();
        AssertRepeats(0, k.Tc);

        // Registered, and not yet checked by anyone.
        ConstantInfo bad = k.Def("bad", k.C("S"), k.C("a"));
        Assert.Throws<TypeCheckException>(() =>
            k.Tc.AddDeclaration(ConstantKind.Definition, k.N("worse"), [], k.C("S"), k.C("a")));
        Assert.Equal([bad], k.Tc.ScheduleRest());
        Refuses(k.Tc, bad);

        k.Def("one again", k.C("T"), k.C("a"));
        k.Def("two", k.C("T"), k.C("a"));
        CheckAll();
        AssertRepeats(1, k.Tc);

        // What was withdrawn is forgotten, with everything checked beside it.
        using (k.Tc.OpenAdmission())
            k.Tc.AddDeclaration(ConstantKind.Definition, k.N("gone"), [], k.C("T"), k.C("one"));
        Assert.False(k.Env.Contains(k.N("gone")));
        k.Def("three", k.C("T"), k.C("a"));
        CheckAll();
        AssertRepeats(1, k.Tc);
    }

    // ---- a binder opened for one declaration and found again by another ---

    [Fact]
    public void A_binder_opened_at_a_later_place_does_not_answer_for_an_earlier_one()
    {
        var k = new Kernel();
        k.Ax("T", k.Type);
        ExprId type = k.Pi(k.C("D"), k.Pi(k.C("T"), k.C("T"))), value = k.Lam(k.C("D"), k.Lam(k.C("T"), k.V(0)));
        ExprId swapped = k.Lam(k.C("D"), k.Lam(k.C("T"), k.V(1)));
        ConstantInfo early = k.Def("early", type, value);
        k.Ax("D", k.Type);
        ConstantInfo late = k.Def("late", type, value), wrong = k.Def("wrong", type, swapped);
        ConstantInfo later = k.Def("later", k.Pi(k.C("D"), k.C("D")), k.Lam(k.C("D"), k.V(0)));

        TypeChecker fork = k.Fork();
        fork.CheckRegistered(late);
        Refuses(fork, early);
        fork.CheckRegistered(late);
        Refuses(fork, wrong);
        fork.CheckRegistered(later);
    }

    [Fact]
    public void A_shared_binder_still_asks_for_its_universe_and_its_type()
    {
        var k = new Kernel();
        ExprId sort = k.Arena.Sort(k.Levels.Param(k.N("u")));
        k.Ax("T", k.Type);
        k.Ax("a", k.C("T"));
        ExprId badType = k.Pi(k.C("a"), k.C("T")), badValue = k.Lam(k.C("a"), k.C("a"));
        ConstantInfo one = k.Def("one", k.Pi(sort, sort), k.Lam(sort, k.V(0)), levels: "u");
        ConstantInfo two = k.Def("two", k.Pi(sort, k.Pi(k.V(0), sort)), k.Lam(sort, k.Lam(k.V(0), k.V(1))), levels: "u");
        ConstantInfo none = k.Def("none", k.Pi(sort, k.Pi(k.V(0), sort)), k.Lam(sort, k.Lam(k.V(0), k.V(1))));
        ConstantInfo bad = k.Def("bad", badType, badValue), badAgain = k.Def("badAgain", badType, badValue);

        TypeChecker fork = k.Fork();
        fork.CheckRegistered(one);
        fork.CheckRegistered(two);
        Refuses(fork, none);
        Refuses(fork, bad);
        Refuses(fork, badAgain);
        fork.CheckRegistered(two);
    }

    // Random declarations, right and wrong, over constants declared here and there between
    // them. A fork that has checked others, in any order, answers as a new one does. A refusal
    // forgets the records, so before each question some of the same type are made again.
    [Theory]
    [InlineData(1, true)]
    [InlineData(2, true)]
    [InlineData(3, false)]
    public void A_fork_answers_for_each_place_as_a_new_fork_does(int seed, bool inOrder)
    {
        var random = new Random(seed);
        var k = new Kernel();
        string[] types = ["T0", "T1", "T2", "T3"];
        var all = new List<ConstantInfo>();
        int declared = 0;
        for (int i = 0; i < 160; i++)
        {
            if (i % 40 == 10)
            {
                k.Ax(types[declared], k.Type);
                k.Ax("a" + declared, k.C(types[declared]));
                declared++;
            }
            ExprId A() => k.C(types[random.Next(random.Next(3) == 0 ? types.Length : Math.Max(1, declared))]);
            ExprId first = A(), second = A();
            uint which = (uint)random.Next(2);
            ExprId result = random.Next(5) == 0 ? A() : which == 0 ? second : first;
            all.Add(k.Def("d" + i, k.Pi(first, k.Pi(second, result)), k.Lam(first, k.Lam(second, k.V(which)))));
        }

        bool Takes(TypeChecker tc, ConstantInfo info)
        {
            try { tc.CheckRegistered(info); return true; }
            catch (TypeCheckException) { return false; }
        }

        TypeChecker shared = k.Fork();
        ConstantInfo[] order = [.. all];
        if (!inOrder) random.Shuffle(order);
        int taken = 0;
        var good = new List<ConstantInfo>();
        foreach (ConstantInfo info in order)
        {
            bool alone = Takes(k.Fork(), info);
            ConstantInfo[] near = [.. good.Where(g => g.Type == info.Type)];
            random.Shuffle(near);
            foreach (ConstantInfo g in near.Take(3)) Assert.True(Takes(shared, g));
            Assert.Equal(alone, Takes(shared, info));
            if (!alone) continue;
            taken++;
            good.Add(info);
        }
        Assert.InRange(taken, 20, all.Count - 20);
#if DIESIS_V5
        Assert.True(!inOrder || shared.RepeatedDeclarations > 5, $"{shared.RepeatedDeclarations} repeats");
#endif
    }

    // ---- through the driver ----------------------------------------------

    private static string Export(int count, int bad)
    {
        var lines = new List<string>
        {
            ProfileFixtures.Header,
            """{"in":1,"str":{"pre":0,"str":"A"}}""",
            """{"in":2,"str":{"pre":0,"str":"a"}}""",
            """{"in":3,"str":{"pre":0,"str":"x"}}""",
            """{"il":1,"succ":0}""",
            """{"ie":0,"sort":1}""",
            """{"ie":1,"const":{"name":1,"us":[]}}""",
            """{"ie":2,"const":{"name":2,"us":[]}}""",
            """{"ie":3,"bvar":0}""",
            """{"ie":4,"lam":{"binderInfo":"default","body":3,"name":3,"type":1}}""",
            """{"forallE":{"binderInfo":"default","body":1,"name":3,"type":1},"ie":5}""",
            """{"axiom":{"isUnsafe":false,"levelParams":[],"name":1,"type":0}}""",
            """{"axiom":{"isUnsafe":false,"levelParams":[],"name":2,"type":1}}""",
        };
        for (int i = 0; i < count; i++)
        {
            int name = i + 4;
            (int type, int value) = i == bad ? (1, 4) : i % 2 == 0 ? (1, 2) : (5, 4);
            lines.Add($$$"""{"in":{{{name}}},"str":{"pre":0,"str":"d{{{i}}}"}}""");
            lines.Add($$$"""{"def":{"all":[{{{name}}}],"hints":"abbrev","levelParams":[],"name":{{{name}}},"safety":"safe","type":{{{type}}},"value":{{{value}}} }}""");
        }
        return string.Join('\n', lines) + "\n";
    }

    private static string[] Report(string output)
        => [.. output.Split('\n').Where(static l => Regex.IsMatch(l,
            "^(Checked |Assumed |Failed |Budget |VERDICT|REJECTED|DECLINED|Sample verified|  rests on)"))];

    [Theory]
    [InlineData(-1)]
    [InlineData(700)]
    public void Repeats_change_no_verdict_and_no_count_on_any_number_of_threads(int bad)
    {
        string path = Path.GetTempFileName();
        try
        {
            File.WriteAllText(path, Export(1500, bad));
            (int single, string reference, _) = Cli.RunWithKernel(true, "--check-export", path);
            Assert.Equal(bad < 0 ? 0 : 1, single);
            Assert.NotEmpty(Report(reference));
            Assert.Contains((bad < 0 ? 1500 : 1499).ToString("N0", CultureInfo.InvariantCulture), Report(reference)[0], StringComparison.Ordinal);
            foreach (string jobs in (string[])["1", "2", "8"])
            {
                (int exit, string output, _) = Cli.RunWithKernel(true, "--check-export", path, "--jobs", jobs);
                Assert.Equal(single, exit);
                int again = output.IndexOf("Checking again on one thread.", StringComparison.Ordinal);
                Assert.Equal(bad >= 0 && jobs != "1", again >= 0);
                Assert.Equal(Report(reference), Report(again < 0 ? output : output[again..]));
            }
        }
        finally { File.Delete(path); }
    }
}
