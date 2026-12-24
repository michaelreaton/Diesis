// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

#if DIESIS_V5
using System;
using System.Collections.Generic;
using System.Linq;
using System.Threading;
using Diesis.Cli;
using Diesis.Load;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// What is done before the last round begins: the search for repeats, the order, and what of both is
/// worked out on other threads. None of it may depend on whether there are any.
/// </summary>
public sealed class Round39Slot309SerialTests
{
    // Real threads, all of them at once, and the first exception that one lets through.
    private static void OnThreads(Action<int> work)
    {
        Exception? failure = null;
        using var together = new Barrier(4);
        Thread[] others = [.. Enumerable.Range(1, 3).Select(w => new Thread(() =>
        {
            together.SignalAndWait();
            try { work(w); }
            catch (Exception e) { failure = e; }
        }))];
        foreach (Thread t in others) t.Start();
        together.SignalAndWait();
        work(0);
        foreach (Thread t in others) t.Join();
        Assert.Null(failure);
    }

    private sealed class Registered
    {
        public readonly LevelArena Levels = new();
        public readonly NameTable Names = new();
        public readonly ExprArena Arena;
        public readonly TypeChecker Checker;
        public readonly List<ConstantInfo> All = [];
        private readonly ExprId[] _terms;

        public Registered(int terms)
        {
            Arena = new ExprArena(Levels);
            Checker = new TypeChecker(new Env(), Arena) { UseValueChecker = true };
            _terms = [.. Enumerable.Range(0, terms).Select(i => Arena.Const(Names.Num(NameId.Anonymous, i), []))];
        }

        public void Add(int type, int value, ConstantKind kind = ConstantKind.Theorem, int levels = 0)
            => All.Add(Checker.Register(kind, Names.Num(NameId.Anonymous, 1_000_000 + All.Count),
                [.. Enumerable.Range(0, levels).Select(i => Names.Num(NameId.Anonymous, 2_000_000 + i))],
                _terms[type], value < 0 ? null : _terms[value]));
    }

    private static bool Repeats(ConstantInfo c, ConstantInfo earlier)
        => c.Value is not null && c.Kind == earlier.Kind && c.Type == earlier.Type && c.Value == earlier.Value
            && c.LevelParams.AsSpan().SequenceEqual(earlier.LevelParams);

    [Theory]
    [InlineData(1, 400, false)]
    [InlineData(2, 9_000, false)]
    [InlineData(3, 9_000, true)]
    [InlineData(4, 9_000, true)]
    public void The_round_lacks_exactly_the_repeats(int seed, int count, bool ascending)
    {
        foreach (bool threads in new[] { false, true })
        {
            var random = new Random(seed);
            var r = new Registered(count);
            for (int i = 0; i < count; i++)
            {
                // As a file has it, mostly a new value, or any at all.
                int value = random.Next(20) == 0 ? -1 : ascending && random.Next(4) != 0 ? i : random.Next(ascending ? i + 1 : count / 3);
                r.Add(random.Next(2), value);
            }
            var kept = new List<ConstantInfo>();
            var seen = new HashSet<(ExprId, ExprId)>();
            foreach (ConstantInfo c in r.All)
                if (c.Value is not { } v || seen.Add((c.Type, v))) kept.Add(c);
            Assert.InRange(r.All.Count - kept.Count, 100, count);

            int runs = 0, scheduled = 0;
            List<ConstantInfo> round = r.Checker.ScheduleRestWithoutRepeats(
                onThreads: threads ? work => { runs++; OnThreads(work); } : null, scheduled: () => scheduled++);
            Assert.Equal(kept, round);
            Assert.Equal(1, scheduled);
            Assert.Equal(threads && count > 1000 ? 1 : 0, runs);
        }
    }

    [Fact]
    public void What_is_set_aside_always_repeats_one_of_the_round()
    {
        for (int seed = 0; seed < 30; seed++)
        {
            var random = new Random(seed);
            var r = new Registered(60);
            for (int i = 0; i < 500; i++)
                r.Add(random.Next(3), random.Next(60), random.Next(2) == 0 ? ConstantKind.Theorem : ConstantKind.Definition, random.Next(2));
            List<ConstantInfo> round = r.Checker.ScheduleRestWithoutRepeats();
            Assert.Equal(round.OrderBy(c => c.Order), round);
            var here = new HashSet<ConstantInfo>(round);
            Assert.Equal(round.Count, here.Count);
            foreach (ConstantInfo c in r.All.Where(c => !here.Contains(c)))
                Assert.Contains(round, earlier => earlier.Order < c.Order && Repeats(c, earlier));
            Assert.NotEqual(r.All.Count, round.Count);
        }
    }

    [Fact]
    public void A_repeat_of_one_that_was_checked_before_is_set_aside_too()
    {
        var r = new Registered(10);
        ExprId sort = r.Arena.Sort(r.Levels.Literal(1)), type = r.Arena.Sort(r.Levels.Literal(2)), term = r.Arena.Sort(r.Levels.Literal(3));
        ConstantInfo Define(string name) => r.Checker.Register(ConstantKind.Definition, r.Names.FromParts(name), [], type, sort);
        ConstantInfo first = Define("first");
        ConstantInfo user = r.Checker.Register(ConstantKind.Axiom, r.Names.FromParts("user"), [], r.Arena.Const(first.Name, []), null);
        Assert.Equal([first], r.Checker.ScheduleCone([r.Arena.Const(first.Name, [])]));
        r.Checker.CheckRegistered(first);
        Define("again");
        ConstantInfo last = r.Checker.Register(ConstantKind.Axiom, r.Names.FromParts("last"), [], term, null);
        Assert.Equal([user, last], r.Checker.ScheduleRestWithoutRepeats());
    }

    // ---- the order ----

    private static (NameTable Names, List<ConstantInfo> File, List<ExportedDeclaration> All, ExprArena Arena) RandomFile(Random random, int count)
    {
        var names = new NameTable();
        var levels = new LevelArena();
        var arena = new ExprArena(levels);
        var env = new Env();
        var known = new List<NameId> { NameId.Anonymous };
        ExprId[] heads = [.. Enumerable.Range(0, 5).Select(i => arena.Const(names.Num(NameId.Anonymous, i), []))];
        var file = new List<ConstantInfo>();
        var all = new List<ExportedDeclaration>();
        for (int i = 0; i < count; i++)
        {
            NameId name = names.Str(known[random.Next(known.Count)], "n" + i);
            known.Add(name);
            ExprId type = arena.Forall(NameId.Anonymous, heads[random.Next(5)], arena.BVar((uint)i));
            if (random.Next(3) != 0) type = arena.Forall(NameId.Anonymous, heads[random.Next(5)], type, BinderInfo.InstImplicit);
            all.Add(new ExportedAxiom(name, [], type, false));
            // Some are not of the round: admitted in full, or checked before.
            if (random.Next(5) == 0) continue;
            var c = new ConstantInfo(ConstantKind.Axiom, name, [], type, null, ReducibilityKind.Regular, 0);
            env.Add(c);
            file.Add(c);
        }
        return (names, file, all, arena);
    }

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void The_order_is_the_same_with_threads_and_with_the_places_known_before(bool back)
    {
        var random = new Random(309);
        int moved = 0;
        for (int n = 0; n < 60; n++)
        {
            // Some of more than one piece of keys.
            int count = n < 57 ? random.Next(20, 400) : 3 * RelatedOrder.KeysTogether;
            var (names, file, all, arena) = RandomFile(random, count);
            int from = random.Next(2) == 0 ? 0 : random.Next(file.Count);
            (List<ConstantInfo>, uint[]?) Order(Action<Action<int>>? threads, Func<RelatedOrder.NamePlaces?>? places)
            {
                var round = new List<ConstantInfo>(file);
                return (round, RelatedOrder.Apply(round, names, from, 1, () => back, out _, arena, threads, places));
            }
            var (expected, work) = Order(null, null);
            if (work is not null && !expected.SequenceEqual(file)) moved++;
            RelatedOrder.NamePlaces? known = RelatedOrder.Places(names, all, names.Count);
            int asked = 0;
            foreach (Action<Action<int>>? threads in new Action<Action<int>>?[] { null, OnThreads })
                foreach (Func<RelatedOrder.NamePlaces?>? places in new Func<RelatedOrder.NamePlaces?>?[] { null, () => { asked++; return known; }, () => null })
                {
                    var (round, its) = Order(threads, places);
                    Assert.Equal(expected, round);
                    Assert.Equal(work, its);
                }
            Assert.Equal(work is null ? 0 : 2, asked);
        }
        Assert.InRange(moved, 50, 60);
    }

    [Theory]
    [InlineData(100)]
    [InlineData(20_000)]
    [InlineData(30_000)]
    public void Groups_are_those_of_the_first_instance_wherever_the_round_begins(int from)
    {
        var (names, file, _, arena) = RandomFile(new Random(from), 3 * RelatedOrder.KeysTogether);
        Assert.InRange(from, 0, file.Count - 1000);
        List<ConstantInfo> byName = [.. file], round = [.. file];
        Assert.NotNull(RelatedOrder.Apply(byName, names, from, 1, () => true, out _));
        Assert.NotNull(RelatedOrder.Apply(round, names, from, 1, () => true, out _, arena, OnThreads));
        int first = file.Count(c => c.Order < from);
        // The first binder of these types is the instance, or there is none. The first term of all counts as none.
        uint Head(ConstantInfo c) => arena[c.Type].Binder == BinderInfo.InstImplicit ? arena[c.Type].A : 0;
        Assert.Equal(byName.Take(first).Concat(byName.Skip(first).GroupBy(Head).OrderBy(g => g.Key == 0).SelectMany(g => g)), round);
    }

    [Fact]
    public void Declarations_with_the_same_instance_come_together_within_its_head()
    {
        var names = new NameTable();
        var arena = new ExprArena(new LevelArena());
        var env = new Env();
        var random = new Random(20);
        ExprId[] atoms = [.. Enumerable.Range(0, 400).Select(i => arena.Const(names.Num(NameId.Anonymous, i), []))];
        // Far more instances than 16 bits tell apart, and all of them terms whose 20 bits differ. The first term of all counts as none.
        ExprId[] instances = [.. Enumerable.Range(0, 100_000).Select(i => arena.App(arena.App(atoms[1 + i % 7], atoms[i / 400]), atoms[i % 400]))];
        var file = new List<ConstantInfo>();
        for (int i = 0; i < 60_000; i++)
        {
            ExprId type = arena.Forall(NameId.Anonymous, instances[random.Next(instances.Length)], atoms[0], BinderInfo.InstImplicit);
            var c = new ConstantInfo(ConstantKind.Axiom, names.Num(NameId.Anonymous, 1_000 + i), [], type, null, ReducibilityKind.Regular, 0);
            env.Add(c);
            file.Add(c);
        }
        var round = new List<ConstantInfo>(file);
        Assert.NotNull(RelatedOrder.Apply(round, names, 0, 1, () => true, out _, arena, OnThreads));
        Assert.Equal(
            file.GroupBy(c => arena.AppHead(new ExprId(arena[c.Type].A))).SelectMany(g => g.GroupBy(c => arena[c.Type].A).SelectMany(same => same)),
            round);
        Assert.True(arena.Count < 1 << 20);
        Assert.True(file.Select(c => (ushort)arena[c.Type].A).Distinct().Count() < file.Select(c => arena[c.Type].A).Distinct().Count());
    }

    [Fact]
    public void Places_from_before_a_name_was_added_are_not_used()
    {
        var (names, file, all, arena) = RandomFile(new Random(1), 200);
        var expected = new List<ConstantInfo>(file);
        Assert.NotNull(RelatedOrder.Apply(expected, names, 0, 1, () => true, out _, arena));
        // Wrong ones, all in the place of another: these are used as long as they seem to be of now.
        RelatedOrder.NamePlaces now = RelatedOrder.Places(names, all, names.Count)!;
        var wrong = new RelatedOrder.NamePlaces([.. now.ByName.Select(p => all.Count - 1 - p)], now.Count, now.Names);
        var round = new List<ConstantInfo>(file);
        Assert.NotNull(RelatedOrder.Apply(round, names, 0, 1, () => true, out _, arena, null, () => wrong));
        Assert.NotEqual(expected, round);
        Assert.Equal(file.OrderBy(c => c.Order), round.OrderBy(c => c.Order));

        names.FromParts("added");
        round = [.. file];
        Assert.NotNull(RelatedOrder.Apply(round, names, 0, 1, () => true, out _, arena, null, () => wrong));
        Assert.Equal(expected, round);
    }

    [Fact]
    public void Places_that_are_no_places_leave_the_round_as_it_is()
    {
        var (names, file, all, arena) = RandomFile(new Random(2), 200);
        RelatedOrder.NamePlaces good = RelatedOrder.Places(names, all, names.Count)!;
        foreach (Func<int, int> change in new Func<int, int>[] { _ => 0, p => p / 2, p => p + 100, p => p - 100, p => -p - 1 })
        {
            var round = new List<ConstantInfo>(file);
            var bad = new RelatedOrder.NamePlaces([.. good.ByName.Select(change)], good.Count, good.Names);
            Assert.Null(RelatedOrder.Apply(round, names, 0, 1, () => true, out bool back, arena, null, () => bad));
            Assert.False(back);
            Assert.Equal(file, round);
        }
        var few = new List<ConstantInfo>(file);
        Assert.Null(RelatedOrder.Apply(few, names, 0, 1, () => true, out _, arena, null, () => new([.. good.ByName.Take(20)], good.Count, good.Names)));
        Assert.Equal(file, few);
        Assert.Null(RelatedOrder.Places(names, [new ExportedAxiom(new NameId(names.Count), [], default, false)], names.Count));
    }

    [Fact]
    public void What_a_question_throws_reaches_the_caller()
    {
        var (names, file, _, arena) = RandomFile(new Random(3), 200);
        foreach (Action<Action<int>>? threads in new Action<Action<int>>?[] { null, OnThreads })
        {
            var round = new List<ConstantInfo>(file);
            Assert.Throws<ArithmeticException>(() => RelatedOrder.Apply(round, names, 0, 1, () => throw new ArithmeticException(), out _, arena, threads));
            Assert.Throws<ArithmeticException>(() => RelatedOrder.Apply(round, names, 0, 1, () => true, out _, arena, threads, () => throw new ArithmeticException()));
            Assert.Equal(file, round);
        }
    }

    [Fact]
    public void An_answer_ahead_is_that_of_the_work()
    {
        using var go = new ManualResetEventSlim();
        int caller = Environment.CurrentManagedThreadId, on = caller, times = 0;
        var ahead = new Ahead<int>(() => { go.Wait(); on = Environment.CurrentManagedThreadId; return ++times; });
        Assert.Equal(0, times);
        go.Set();
        ahead.Wait();
        Assert.Equal(1, times);
        Assert.Equal(1, ahead.Result());
        Assert.Equal(1, ahead.Result());
        Assert.NotEqual(caller, on);

        // Asked for while the work goes on.
        Assert.Equal(7, new Ahead<int>(() => { Thread.Sleep(50); return 7; }).Result());

        var failing = new Ahead<int>(() => throw new ArithmeticException());
        failing.Wait();
        Assert.Throws<ArithmeticException>(() => failing.Result());
        Assert.Throws<ArithmeticException>(() => failing.Result());
    }
}
#endif
