// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Threading;
using Diesis.Cli;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// Admissions ahead of the checks of what they read, repeats set aside for the last round, and
/// shares of about the same work.
/// </summary>
public sealed class Round36Slot276Tests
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
            Tc = new TypeChecker(Env, Arena) { MotiveUniverse = Names.FromParts("u"), UseValueChecker = true };
        }

        public ExprId Type => Arena.Sort(Levels.Literal(1));
        public NameId N(string s) => Names.FromParts(s);
        public ExprId C(string s) => Arena.Const(N(s), ReadOnlySpan<LevelId>.Empty);
        public ConstantInfo Ax(string name, ExprId type) => Tc.Register(ConstantKind.Axiom, N(name), [], type, null);
        public ConstantInfo Def(string name, ExprId type, ExprId value, ConstantKind kind = ConstantKind.Definition, NameId[]? levels = null)
            => Tc.Register(kind, N(name), levels ?? [], type, value);

        // inductive <name> : <type>, without constructors, ahead of all checks.
        public void Ahead(string name, ExprId type, long milliseconds = 60_000)
        {
            Tc.BeginAdmissionAhead([type], milliseconds);
            try { Family(name, type); }
            finally { Tc.EndAdmissionAhead(); }
        }

        public void Family(string name, ExprId type)
            => Tc.AddInductive(new InductiveDecl(N(name), [], type, 0, 0, []), Names.FromParts(name, "rec"));

        public TypeChecker Fork()
        {
            if (!Arena.IsFrozen) Arena.Freeze();
            if (!Env.IsFrozen) Env.Freeze();
            return Tc.Fork(Arena.Fork(Levels.Fork()));
        }

        public void Thaw()
        {
            Env.Thaw();
            Arena.Thaw();
        }
    }

    [Fact]
    public void An_admission_ahead_reads_what_is_registered_and_only_until_it_ends()
    {
        var k = new Kernel();
        ConstantInfo alias = k.Def("alias", k.Arena.Sort(k.Levels.Literal(2)), k.Type);
        Assert.Throws<InvalidOperationException>(() => k.Family("I", k.C("alias")));
        Assert.False(k.Env.Contains(k.N("I")));

        k.Ahead("I", k.C("alias"));
        Assert.True(k.Env.Contains(k.N("I")));
        Assert.Equal(1, k.Tc.UncheckedCount);

        // The next one waits for the checks again.
        Assert.Throws<InvalidOperationException>(() => k.Family("J", k.C("alias")));
        Assert.Equal([alias], k.Tc.ScheduleCone([k.C("alias")]));
        k.Tc.CheckRegistered(alias);
        k.Family("J", k.C("alias"));
        Assert.Equal(0, k.Tc.UncheckedCount);
    }

    [Fact]
    public void What_was_admitted_ahead_is_a_debt_of_the_next_round()
    {
        var k = new Kernel();
        ConstantInfo wrong = k.Def("wrong", k.Arena.Sort(k.Levels.Literal(3)), k.Type); // Type : Type 1
        ConstantInfo other = k.Ax("other", k.Type);
        ConstantInfo later = k.Ax("later", k.Type);
        k.Ahead("I", k.C("wrong"));

        // Nothing in this term names it, and the round holds it all the same, first.
        Assert.Equal([wrong, other], k.Tc.ScheduleCone([k.C("other")]));
        Assert.Throws<TypeCheckException>(() => k.Tc.CheckRegistered(wrong));
        Assert.Equal(3, k.Tc.UncheckedCount);
        Assert.Equal([later], k.Tc.ScheduleRest());
    }

    [Fact]
    public void An_admission_ahead_that_does_not_end_is_stopped_and_leaves_nothing()
    {
        var k = new Kernel();
        ConstantInfo loop = k.Def("loop", k.Type, k.C("loop"));
        Assert.ThrowsAny<Exception>(() => k.Ahead("I", k.C("loop"), milliseconds: 100));
        Assert.False(k.Env.Contains(k.N("I")));
        Assert.False(k.Env.Contains(k.Names.FromParts("I", "rec")));

        Assert.Equal([loop], k.Tc.ScheduleCone([k.C("loop")]));
        Assert.Throws<TypeCheckException>(() => k.Tc.CheckRegistered(loop));
        Assert.Equal(1, k.Tc.UncheckedCount);
    }

    [Fact]
    public void An_admission_ahead_out_of_time_is_withdrawn_and_passes_after_the_checks()
    {
        var k = new Kernel();
        ConstantInfo alias = k.Def("alias", k.Arena.Sort(k.Levels.Literal(2)), k.Type);
        Assert.Throws<OperationCanceledException>(() => k.Ahead("I", k.C("alias"), milliseconds: 0));
        Assert.False(k.Env.Contains(k.N("I")));
        Assert.Equal([alias], k.Tc.ScheduleCone([k.C("alias")]));
        k.Tc.CheckRegistered(alias);
        k.Family("I", k.C("alias"));
        Assert.True(k.Env.Contains(k.N("I")));
        Assert.Equal(0, k.Tc.UncheckedCount);
    }

    [Fact]
    public void Only_the_checker_that_admits_goes_ahead_and_schedules_nothing_meanwhile()
    {
        var k = new Kernel();
        k.Ax("T", k.Type);
        k.Tc.BeginAdmissionAhead([], 60_000);
        Assert.Throws<InvalidOperationException>(() => k.Tc.BeginAdmissionAhead([], 60_000));
        Assert.Throws<InvalidOperationException>(() => k.Tc.ScheduleCone([k.C("T")]));
        k.Tc.EndAdmissionAhead();
        k.Tc.ScheduleRest();
        TypeChecker fork = k.Fork();
        Assert.Throws<InvalidOperationException>(() => fork.BeginAdmissionAhead([], 60_000));
        Assert.Throws<InvalidOperationException>(fork.EndAdmissionAhead);
    }

    // ---- repeats --------------------------------------------------------

    [Fact]
    public void Only_true_repeats_of_an_earlier_declaration_are_set_aside()
    {
        var k = new Kernel();
        ConstantInfo t = k.Ax("T", k.Type), t2 = k.Ax("T2", k.Type), a = k.Ax("a", k.C("T")), b = k.Ax("b", k.C("T"));
        ConstantInfo first = k.Def("first", k.C("T"), k.C("a"));
        ConstantInfo same = k.Def("same", k.C("T"), k.C("a"));
        ConstantInfo kind = k.Def("kind", k.C("T"), k.C("a"), ConstantKind.Opaque);
        ConstantInfo levels = k.Def("levels", k.C("T"), k.C("a"), levels: [k.N("u")]);
        ConstantInfo type = k.Def("type", k.C("T2"), k.C("a"));
        ConstantInfo value = k.Def("value", k.C("T"), k.C("b"));
        ConstantInfo user = k.Def("user", k.C("T"), k.C("same"));

        List<ConstantInfo> round = k.Tc.ScheduleRestWithoutRepeats();
        Assert.Equal([t, t2, a, b, first, kind, levels, type, value, user], round);
        Assert.Equal(11, k.Tc.UncheckedCount);
        TypeChecker fork = k.Fork();
        foreach (ConstantInfo c in round.Where(c => c != type)) fork.CheckRegistered(c);
        Assert.Throws<TypeCheckException>(() => fork.CheckRegistered(type));
        k.Thaw();

        // Nothing is settled before the earlier one is.
        Assert.Throws<InvalidOperationException>(k.Tc.ConfirmRepeats);
        k.Tc.ConfirmChecked([.. round.Where(c => c != type)]);
        k.Tc.ConfirmRepeats();
        Assert.Equal(1, k.Tc.UncheckedCount);
        Assert.NotEqual(first, same);
    }

    [Fact]
    public void Repeats_of_an_invalid_declaration_are_never_confirmed()
    {
        var k = new Kernel();
        ConstantInfo t = k.Ax("T", k.Type);
        ConstantInfo wrong = k.Def("wrong", k.C("T"), k.C("T"));
        k.Def("again", k.C("T"), k.C("T"));
        List<ConstantInfo> round = k.Tc.ScheduleRestWithoutRepeats();
        Assert.Contains(wrong, round);
        TypeChecker fork = k.Fork();
        fork.CheckRegistered(t);
        Assert.Throws<TypeCheckException>(() => fork.CheckRegistered(wrong));
        k.Thaw();
        k.Tc.ConfirmChecked([t]);
        Assert.Throws<InvalidOperationException>(k.Tc.ConfirmRepeats);
        Assert.Equal(2, k.Tc.UncheckedCount);
    }

    [Fact]
    public void Every_declaration_is_in_the_round_or_repeats_one_that_is()
    {
        // Far more pairs than a short search tells apart, so places in the table collide.
        var k = new Kernel();
        k.Ax("T", k.Type);
        var random = new Random(276);
        for (int i = 0; i < 40; i++) k.Ax("a" + i, k.C("T"));
        for (int i = 0; i < 3_000; i++) k.Def("d" + i, k.C("T"), k.C("a" + random.Next(40)));
        int all = k.Tc.UncheckedCount;
        List<ConstantInfo> round = k.Tc.ScheduleRestWithoutRepeats();
        Assert.Equal(round.OrderBy(c => c.Order), round);
        TypeChecker fork = k.Fork();
        foreach (ConstantInfo c in round) fork.CheckRegistered(c);
        k.Thaw();
        k.Tc.ConfirmChecked(round);
        k.Tc.ConfirmRepeats();
        Assert.Equal(0, k.Tc.UncheckedCount);
        Assert.True(round.Count <= all);
        Assert.Equal(81, round.Count);
    }

    // ---- shares ---------------------------------------------------------

    private static void OnThreads(int threads, Action<int> work)
    {
        Exception? failure = null;
        Thread[] all = [.. Enumerable.Range(0, threads).Select(t => new Thread(() =>
        {
            try { work(t); }
            catch (Exception ex) { Interlocked.CompareExchange(ref failure, ex, null); }
        }) { IsBackground = true })];
        foreach (Thread t in all) t.Start();
        foreach (Thread t in all) Assert.True(t.Join(TimeSpan.FromSeconds(60)), "A thread did not end.");
        Assert.Null(failure);
    }

    private static uint[] Work(int count, int seed)
    {
        // Seed 0 is no work at all, 1 all of it in one place, and the rest is mixed.
        var random = new Random(seed);
        var upTo = new uint[count];
        uint sum = 0;
        for (int i = 0; i < count; i++)
            upTo[i] = sum += seed == 0 ? 0u : seed == 1 ? (i == count / 3 ? 4_000_000_000u : 0u) : random.Next(50) == 0 ? 10_000u : (uint)random.Next(3);
        return upTo;
    }

    [Theory]
    [InlineData(0, 8)]
    [InlineData(1, 8)]
    [InlineData(5, 8)]
    [InlineData(20_011, 8)]
    [InlineData(20_011, 3)]
    [InlineData(20_011, 1)]
    public void Shares_by_work_hand_out_every_index_once(int count, int threads)
    {
        for (int seed = 0; seed < 6; seed++)
        {
            var pieces = new RoundPieces(Work(count, seed), threads);
            var visits = new int[count];
            OnThreads(threads, t =>
            {
                var random = new Random(seed * 100 + t);
                while (pieces.TryTake(t, out int i))
                {
                    Interlocked.Increment(ref visits[i]);
                    if (random.Next(64) == 0) Thread.SpinWait(random.Next(1 + 4_000 * (t % 3)));
                }
            });
            Assert.All(visits, n => Assert.Equal(1, n));
            // Only now: while the threads run, one that finds nothing may find something a moment later, when another has just taken half of a piece.
            for (int t = 0; t < threads; t++) Assert.False(pieces.TryTake(t, out _));
        }
    }

    [Fact]
    public void Shares_by_work_reach_the_earliest_invalid_declaration()
    {
        const int count = 3_000, threads = 8;
        var random = new Random(36);
        for (int round = 0; round < 60; round++)
        {
            int invalid = random.Next(count);
            var pieces = new RoundPieces(Work(count, round), threads);
            using var stop = new ManualResetEventSlim();
            OnThreads(threads, t =>
            {
                while (!stop.IsSet && pieces.TryTake(t, out int i))
                {
                    if (i == invalid) stop.Set();
                    else if (i > invalid) Assert.True(stop.Wait(TimeSpan.FromSeconds(30)), $"Never reached {invalid}.");
                    else if ((i & 63) == 0) Thread.Yield();
                }
            });
            Assert.True(stop.IsSet);
        }
    }

    [Fact]
    public void Shares_are_of_the_same_work_and_not_of_the_same_length()
    {
        // Ten units in each of the first hundred, one in each of the thousand after them.
        uint sum = 0;
        uint[] work = [.. Enumerable.Range(0, 1_100).Select(i => sum += i < 100 ? 10u : 1u)];
        var pieces = new RoundPieces(work, 2);
        Assert.True(pieces.TryTake(0, out int first));
        Assert.True(pieces.TryTake(1, out int second));
        Assert.Equal((0, 100), (first, second));

        // The second thread ends first and takes half of the work that is left, not of the indices.
        for (int i = 101; i < 1_100; i++) Assert.True(pieces.TryTake(1, out int n) && n == i);
        Assert.True(pieces.TryTake(1, out int taken));
        Assert.InRange(taken, 50, 51);
    }

    [Fact]
    public void Room_made_at_once_changes_nothing_that_is_registered()
    {
        static (Kernel Kernel, List<ConstantInfo> Round) Fill(bool room)
        {
            var k = new Kernel();
            if (room) k.Tc.MakeRoomToRegister(4, 1_500);
            for (int i = 0; i < 3_000; i++)
                k.Def("c" + i, k.Type, i == 0 ? k.Arena.Sort(k.Levels.Literal(0)) : k.C("c" + (i - 1)), i == 2_000 ? ConstantKind.Theorem : ConstantKind.Opaque);
            Assert.Throws<TypeCheckException>(() => k.Ax("c7", k.Type));
            Assert.False(k.Env.Contains(k.N("not there")));
            return (k, k.Tc.ScheduleRest());
        }

        (Kernel small, List<ConstantInfo> expected) = Fill(room: false);
        (Kernel large, List<ConstantInfo> found) = Fill(room: true);
        Assert.Equal(expected.Select(c => (c.Name.Value, c.Order)), found.Select(c => (c.Name.Value, c.Order)));
        Assert.Equal(small.Env.Count, large.Env.Count);
        foreach (Kernel k in new[] { small, large })
        {
            TypeChecker fork = k.Fork();
            foreach (ConstantInfo c in found.Take(2_000)) fork.CheckRegistered(k.Env.Get(c.Name));
            // A theorem whose statement is not a proposition, past the room that was made.
            Assert.Throws<TypeCheckException>(() => fork.CheckRegistered(k.Env.Get(found[2_000].Name)));
            k.Thaw();
        }
    }

    [Fact]
    public void Room_is_made_only_while_the_environment_may_change()
    {
        var k = new Kernel();
        k.Ax("T", k.Type);
        k.Env.Freeze();
        Assert.Throws<InvalidOperationException>(() => k.Tc.MakeRoomToRegister(10, 100_000));
        k.Env.Thaw();
        Assert.Throws<ArgumentOutOfRangeException>(() => k.Tc.MakeRoomToRegister(-1, 10));
        Assert.Throws<ArgumentOutOfRangeException>(() => k.Tc.MakeRoomToRegister(10, -1));
        k.Tc.MakeRoomToRegister(10, 100_000);
        k.Tc.MakeRoomToRegister(0, 0);
        Assert.NotNull(k.Env.Find(k.N("T")));
        Assert.Equal(2, k.Ax("U", k.Type).Order + 1);
        Assert.Equal(2, k.Tc.ScheduleRest().Count);
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void A_fork_of_a_large_file_starts_with_full_tables_and_gives_the_same_answers(bool large)
    {
        var k = new Kernel();
        if (large)
        {
            // Terms of a file, which are the ones that count.
            k.Arena.BeginBulkLoad();
            ExprId e = k.C("a");
            while (k.Arena.Count < 1_400_000) e = k.Arena.App(k.C("id"), e);
            k.Arena.EndBulkLoad();
            Assert.True(k.Arena.CompactLoadedBlocks());
        }
        ConstantInfo t = k.Ax("T", k.Type);
        ConstantInfo a = k.Ax("a", k.C("T"));
        ConstantInfo id = k.Def("id", k.Arena.Forall(k.N("x"), k.C("T"), k.C("T")), k.Arena.Lam(k.N("x"), k.C("T"), k.Arena.BVar(0)));
        ConstantInfo use = k.Def("use", k.C("T"), k.Arena.App(k.C("id"), k.Arena.App(k.C("id"), k.C("a"))));
        ConstantInfo bad = k.Def("bad", k.C("T"), k.C("id"));
        k.Tc.ScheduleRest();
        TypeChecker fork = k.Fork();
        foreach (ConstantInfo c in new[] { t, a, id, use }) fork.CheckRegistered(c);
        Assert.Throws<TypeCheckException>(() => fork.CheckRegistered(bad));
        Assert.NotNull(fork.ValueCheckerForTesting);
        Assert.Equal(large ? 1 << 20 : 65_536, fork.ValueCheckerForTesting!.TelescopeIndexSize);
        k.Thaw();
    }

    [Theory]
    [InlineData(65_536, 0, 65_536)]
    [InlineData(65_536, 100_000, 131_072)]
    [InlineData(65_536, 917_504, 1 << 20)]
    [InlineData(65_536, int.MaxValue, 1 << 20)]
    [InlineData(65_536, 10, 65_536)]
    [InlineData(2_048, 917_504, 2_048)]
    public void A_value_store_starts_at_the_size_of_a_session(int capacity, int sessionValues, int expected)
        => Assert.Equal(expected, new ValueStore(capacity, sessionValues: sessionValues).Nodes.Length);
}
