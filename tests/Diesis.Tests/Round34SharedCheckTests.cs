// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

#if DIESIS_V5
using System;
using System.Collections.Generic;
using System.Linq;
using System.Threading;
using System.Threading.Tasks;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// Forks that share their finished checks answer a repeat by the check of any of them. A check
/// that has not returned, one that failed, one made before any failure, one of a later place,
/// and one that rests on constants the reader may not read yet answer nothing.
/// </summary>
public sealed class Round34SharedCheckTests
{
    private sealed class Kernel
    {
        public NameTable Names { get; } = new();
        public LevelArena Levels { get; } = new();
        public ExprArena Arena { get; }
        public Env Env { get; } = new();
        public TypeChecker Tc { get; }

        public Kernel(bool share = true)
        {
            Arena = new ExprArena(Levels);
            Tc = new TypeChecker(Env, Arena) { UseValueChecker = true };
            if (share) Tc.ShareFinishedChecks();
        }

        public ExprId Type => Arena.Sort(Levels.Literal(1));
        public NameId N(string s) => Names.FromParts(s);
        public ExprId C(string s) => Arena.Const(N(s), ReadOnlySpan<LevelId>.Empty);
        public ExprId Pi(ExprId domain, ExprId body) => Arena.Forall(N("x"), domain, body);
        public ConstantInfo Ax(string name, ExprId type) => Tc.Register(ConstantKind.Axiom, N(name), [], type, null);
        public ConstantInfo Def(string name, ExprId type, ExprId value, ConstantKind kind = ConstantKind.Definition,
            params string[] levels)
            => Tc.Register(kind, N(name), [.. levels.Select(N)], type, value);

        public void Freeze()
        {
            Tc.ScheduleRest();
            Arena.Freeze();
            Env.Freeze();
        }

        public void Thaw()
        {
            Env.Thaw();
            Arena.Thaw();
        }

        public TypeChecker Fork(CheckCancellation? cancellation = null)
            => Tc.Fork(Arena.Fork(Levels.Fork()), cancellation);
    }

    private static void Refuses(TypeChecker tc, ConstantInfo info)
        => Assert.Throws<TypeCheckException>(() => tc.CheckRegistered(info));

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void A_repeat_is_answered_by_another_forks_finished_check_only_when_asked_for(bool share)
    {
        var k = new Kernel(share);
        k.Ax("T", k.Type);
        k.Ax("a", k.C("T"));
        ConstantInfo one = k.Def("one", k.C("T"), k.C("a")), two = k.Def("two", k.C("T"), k.C("a"));
        k.Freeze();
        TypeChecker first = k.Fork(), second = k.Fork();

        // Registered and scheduled is not checked.
        second.CheckRegistered(two);
        Assert.Equal(0, second.RepeatedDeclarations);
        first.CheckRegistered(one);
        Assert.Equal(0, first.RepeatedDeclarations);
        second.CheckRegistered(two);
        Assert.Equal(share ? 1 : 0, second.RepeatedDeclarations);
        TypeChecker third = k.Fork();
        third.CheckRegistered(two);
        Assert.Equal(share ? 1 : 0, third.RepeatedDeclarations);
    }

    [Fact]
    public void A_later_place_another_kind_and_other_parameters_answer_nothing()
    {
        var k = new Kernel();
        k.Ax("T", k.Type);
        ConstantInfo early = k.Def("early", k.C("T"), k.C("a"));
        k.Ax("a", k.C("T"));
        ConstantInfo late = k.Def("late", k.C("T"), k.C("a"));
        ConstantInfo theorem = k.Def("theorem", k.C("T"), k.C("a"), ConstantKind.Theorem);
        ExprId su = k.Arena.Sort(k.Levels.Param(k.N("u"))), ssu = k.Arena.Sort(k.Levels.Succ(k.Levels.Param(k.N("u"))));
        ConstantInfo withU = k.Def("withU", ssu, su, ConstantKind.Definition, "u");
        ConstantInfo withV = k.Def("withV", ssu, su, ConstantKind.Definition, "v");
        k.Freeze();
        k.Fork().CheckRegistered(late);
        Refuses(k.Fork(), early);

        // The refusal turned the table off. The next schedule makes it ready again.
        k.Thaw();
        k.Def("more", k.C("T"), k.C("a"));
        k.Freeze();
        TypeChecker good = k.Fork();
        good.CheckRegistered(withU);
        good.CheckRegistered(late);
        Refuses(k.Fork(), theorem);
        k.Fork().CheckRegistered(late);
        good.CheckRegistered(withU);
        Refuses(k.Fork(), withV);
    }

    [Fact]
    public void An_array_changed_after_the_check_does_not_change_what_was_checked()
    {
        var k = new Kernel();
        ExprId su = k.Arena.Sort(k.Levels.Param(k.N("u"))), ssu = k.Arena.Sort(k.Levels.Succ(k.Levels.Param(k.N("u"))));
        NameId[] mine = [k.N("u")];
        ConstantInfo one = k.Tc.Register(ConstantKind.Definition, k.N("one"), mine, ssu, su);
        ConstantInfo two = k.Def("two", ssu, su, ConstantKind.Definition, "v");
        k.Freeze();
        k.Fork().CheckRegistered(one);
        mine[0] = k.N("v");
        Refuses(k.Fork(), two);
    }

    [Fact]
    public void After_any_failure_every_fork_makes_its_own_checks_until_the_next_schedule()
    {
        var k = new Kernel();
        k.Ax("T", k.Type);
        k.Ax("S", k.Type);
        k.Ax("a", k.C("T"));
        ConstantInfo one = k.Def("one", k.C("T"), k.C("a")), two = k.Def("two", k.C("T"), k.C("a"));
        ConstantInfo bad = k.Def("bad", k.C("S"), k.C("a")), worse = k.Def("worse", k.C("S"), k.C("a"));
        k.Freeze();
        TypeChecker first = k.Fork(), second = k.Fork();
        first.CheckRegistered(one);
        Refuses(first, bad);
        second.CheckRegistered(two);
        Assert.Equal(0, second.RepeatedDeclarations);
        Refuses(second, worse);
        Refuses(first, worse);
        k.Thaw();

        // The next schedule starts from an empty table.
        ConstantInfo three = k.Def("three", k.C("T"), k.C("a"));
        k.Freeze();
        TypeChecker third = k.Fork();
        third.CheckRegistered(three);
        Assert.Equal(0, third.RepeatedDeclarations);
        TypeChecker fourth = k.Fork();
        ConstantInfo[] same = [three];
        foreach (ConstantInfo info in same) fourth.CheckRegistered(info);
        Refuses(fourth, worse);
    }

    [Fact]
    public void A_requested_stop_reaches_a_repeat()
    {
        var k = new Kernel();
        k.Ax("T", k.Type);
        k.Ax("a", k.C("T"));
        ConstantInfo one = k.Def("one", k.C("T"), k.C("a")), two = k.Def("two", k.C("T"), k.C("a"));
        k.Freeze();
        var stop = new CheckCancellation();
        TypeChecker first = k.Fork(stop), second = k.Fork(stop);
        first.CheckRegistered(one);
        stop.Request();
        Assert.Throws<OperationCanceledException>(() => second.CheckRegistered(two));
        Assert.Equal(0, second.RepeatedDeclarations);
    }

    [Fact]
    public void The_checker_that_admits_takes_nothing_that_is_not_confirmed()
    {
        var k = new Kernel();
        ConstantInfo t = k.Ax("T", k.Type), a = k.Ax("a", k.C("T"));
        ConstantInfo one = k.Def("one", k.C("T"), k.C("a")), two = k.Def("two", k.C("T"), k.C("a"));
        k.Freeze();
        k.Fork().CheckRegistered(one);
        k.Thaw();

        // `one` was checked against constants nobody has checked. A fork may do that, this may not.
        Assert.Throws<InvalidOperationException>(() => k.Tc.CheckRegistered(two));
        Assert.Equal(0, k.Tc.RepeatedDeclarations);

        foreach (ConstantInfo info in (ConstantInfo[])[t, a, one, two]) k.Tc.CheckRegistered(info);
        Assert.Equal(0, k.Tc.RepeatedDeclarations);
        ConstantInfo three = k.Def("three", k.C("T"), k.C("a"));
        k.Tc.ScheduleRest();
        k.Tc.CheckRegistered(three);
        // The refused read had turned the table off, so nothing before it answers.
        Assert.Equal(0, k.Tc.RepeatedDeclarations);
        ConstantInfo four = k.Def("four", k.C("T"), k.C("a"));
        k.Tc.ScheduleRest();
        k.Tc.CheckRegistered(four);
        Assert.Equal(1, k.Tc.RepeatedDeclarations);
    }

    [Fact]
    public void Confirmed_checks_answer_in_later_rounds_but_not_after_a_withdrawal_or_for_a_new_term()
    {
        var k = new Kernel();
        ConstantInfo t = k.Ax("T", k.Type), s = k.Ax("S", k.Type), a = k.Ax("a", k.C("T"));
        ConstantInfo one = k.Def("one", k.C("T"), k.C("a"));
        k.Freeze();
        TypeChecker fork = k.Fork();
        ConstantInfo[] round = [t, s, a, one];
        foreach (ConstantInfo info in round) fork.CheckRegistered(info);
        k.Thaw();
        k.Tc.ConfirmChecked(round);

        ConstantInfo two = k.Def("two", k.C("T"), k.C("a"));
        ExprId st = k.C("S"), tt = k.C("T");
        ExprArena.ArenaMark mark = k.Arena.Mark();
        ExprId young = k.Pi(tt, tt), id = k.Arena.Lam(k.N("x"), tt, k.Arena.BVar(0));
        ConstantInfo f = k.Def("f", young, id);
        k.Freeze();
        TypeChecker next = k.Fork();
        next.CheckRegistered(two);
        Assert.Equal(1, next.RepeatedDeclarations);
        next.CheckRegistered(f);
        k.Thaw();
        k.Tc.ConfirmChecked([two, f]);

        k.Env.Withdraw(k.N("f"));
        k.Arena.RollbackTo(mark);
        ExprId reused = k.Pi(tt, st), sameId = k.Arena.Lam(k.N("x"), tt, k.Arena.BVar(0));
        Assert.Equal(young, reused);
        ConstantInfo g = k.Def("g", reused, sameId), three = k.Def("three", k.C("T"), k.C("a"));
        k.Freeze();
        TypeChecker last = k.Fork();
        last.CheckRegistered(three);
        Assert.Equal(0, last.RepeatedDeclarations);
        Refuses(k.Fork(), g);
    }

    [Fact]
    public void Entries_that_meet_in_one_place_are_told_apart()
    {
        var k = new Kernel();
        var table = new SharedChecks();
        ExprId t = k.C("T");
        static int Home(ExprId type, ExprId value)
            => (int)(((((ulong)type.Value << 32) | value.Value) * 0x9E3779B97F4A7C15UL) >> 32) & 1023;

        // Forty pairs of terms that all start at one place of a table of 1,024.
        var meeting = new List<ExprId>();
        int home = -1;
        for (uint i = 0; meeting.Count < 40; i++)
        {
            ExprId v = k.Arena.BVar(i);
            if (home < 0) home = Home(t, v);
            if (Home(t, v) == home) meeting.Add(v);
        }

        ConstantInfo Info(string name, ExprId value)
        {
            var info = new ConstantInfo(ConstantKind.Opaque, k.N(name), [], t, value, ReducibilityKind.Regular, 0);
            k.Env.Add(info);
            return info;
        }

        ConstantInfo[] originals = [.. meeting.Select((v, i) => Info("o" + i, v))];
        ConstantInfo[] repeats = [.. meeting.Select((v, i) => Info("r" + i, v))];
        table.Prepare(k.Arena, k.Env, [.. originals]);
        int answered = 0;
        for (int i = 0; i < originals.Length; i++)
        {
            Assert.False(table.Find(k.Env, repeats[i], meeting[i], [], 0, out _, out _));
            Assert.False(table.Find(k.Env, originals[i], meeting[i], [], 0, out int place, out long seen));
            if (place >= 0) table.Enter(place, seen, originals[i], []);
            for (int j = 0; j < repeats.Length; j++)
            {
                bool found = table.Find(k.Env, repeats[j], meeting[j], [], 0, out _, out _);
                Assert.False(found && j > i);
                if (j == i && found) answered++;
            }
        }
        // As many as a search looks at. The rest found no place and answer nothing.
        Assert.Equal(16, answered);
        table.Fail();
        Assert.All(repeats, r => Assert.False(table.Find(k.Env, r, r.Value!.Value, [], 0, out _, out _)));
    }

    [Theory]
    [InlineData(1)]
    [InlineData(2)]
    [InlineData(3)]
    public void Eight_threads_accept_every_valid_repeat_and_never_an_invalid_one(int seed)
    {
        var random = new Random(seed);
        var k = new Kernel();
        var good = new List<ConstantInfo>();
        for (int i = 0; i < 12; i++)
        {
            good.Add(k.Ax("T" + i, k.Type));
            good.Add(k.Ax("a" + i, k.C("T" + i)));
        }
        var bad = new List<ConstantInfo>();
        for (int i = 0; i < 6_000; i++)
        {
            int at = random.Next(12);
            ExprId type = k.C("T" + at), value = k.C("a" + at);
            for (int depth = random.Next(5); depth > 0; depth--)
            {
                ExprId d = k.C("T" + random.Next(3));
                type = k.Pi(d, type);
                value = k.Arena.Lam(k.N("x"), d, value);
            }
            good.Add(k.Def("d" + i, type, value));
            if (i % 40 == 0) bad.Add(k.Def("bad" + i, k.C("T" + at), k.C("a" + (at + 1) % 12)));
        }

        k.Freeze();
        TypeChecker[] forks = [.. Enumerable.Range(0, 8).Select(_ => k.Fork())];
        int next = 0;
        Parallel.For(0, 8, new ParallelOptions { MaxDegreeOfParallelism = 8 }, w =>
        {
            for (int i; (i = Interlocked.Increment(ref next) - 1) < good.Count;) forks[w].CheckRegistered(good[i]);
        });
        Assert.True(forks.Sum(f => f.RepeatedDeclarations) > 4_000);

        // Each invalid one is refused, with a full table before the first failure and after it.
        next = 0;
        int refused = 0;
        Parallel.For(0, 8, new ParallelOptions { MaxDegreeOfParallelism = 8 }, w =>
        {
            for (int i; (i = Interlocked.Increment(ref next) - 1) < bad.Count;)
            {
                try { forks[w].CheckRegistered(bad[i]); }
                catch (TypeCheckException) { Interlocked.Increment(ref refused); }
            }
        });
        Assert.Equal(bad.Count, refused);
    }
}
#endif
