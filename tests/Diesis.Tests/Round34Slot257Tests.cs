// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Threading;
using System.Threading.Tasks;
using Diesis.Cli;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// What a worker keeps from one round to the next, how it reads the levels it shares, and how
/// a round is cut into pieces.
/// </summary>
public sealed class Round34Slot257Tests
{
    private sealed class Kernel
    {
        private LevelArena? _spentLevels;
        private ExprArena? _spentArena;
        private TypeChecker? _spent;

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
        public NameId N(string s) => Names.FromParts(s);
        public ExprId C(string s) => Arena.Const(N(s), ReadOnlySpan<LevelId>.Empty);
        public ExprId Pi(ExprId domain, ExprId body) => Arena.Forall(N("x"), domain, body);
        public ExprId App(ExprId f, params ExprId[] args)
        {
            foreach (ExprId a in args) f = Arena.App(f, a);
            return f;
        }

        public ConstantInfo Ax(string name, ExprId type) => Tc.Register(ConstantKind.Axiom, N(name), [], type, null);
        public ConstantInfo Def(string name, ExprId type, ExprId value)
            => Tc.Register(ConstantKind.Definition, N(name), [], type, value);

        /// <summary>One round of a worker that takes over what it had in the round before.</summary>
        public void Round(Action<TypeChecker> work)
        {
            Tc.ScheduleRest();
            Arena.Freeze();
            Env.Freeze();
            try
            {
                LevelArena levels = Levels.ForkReusable(_spentLevels);
                ExprArena arena = Arena.Fork(levels, _spentArena);
                TypeChecker fork = Tc.Fork(arena, spent: _spent);
                (_spentLevels, _spentArena, _spent) = (levels, arena, fork);
                try { work(fork); }
                finally { fork.FinishFork(); }
            }
            finally
            {
                Env.Thaw();
                Arena.Thaw();
            }
        }
    }

#if DIESIS_V5
    [Fact]
    public void A_worker_keeps_its_compiled_code_over_a_round_and_a_reset()
    {
        var k = new Kernel();
        ConstantInfo d = k.Ax("D", k.Type), e = k.Ax("E", k.Type);
        ConstantInfo x = k.Ax("d", k.C("D")), y = k.Ax("e", k.C("E"));
        ConstantInfo f = k.Ax("f", k.Pi(k.C("D"), k.Pi(k.C("E"), k.C("D"))));
        ConstantInfo early = k.Def("early", k.C("D"), k.App(k.C("f"), k.C("d"), k.C("e")));
        ConstantInfo nested = k.Def("nested", k.C("D"), k.App(k.C("f"), k.App(k.C("f"), k.C("d"), k.C("e")), k.C("e")));

        int compiled = 0;
        k.Round(fork =>
        {
            foreach (ConstantInfo info in (ConstantInfo[])[d, e, x, y, f, early, nested]) fork.CheckRegistered(info);
            compiled = fork.ValueCheckerForTesting!.CompiledTelescopeCountForTesting;
        });
        Assert.True(compiled > 0);

        // The earlier place ends the session. What was compiled holds terms alone and stays.
        ConstantInfo bad = k.Def("bad", k.C("D"), k.App(k.C("f"), k.C("e"), k.C("e")));
        k.Round(fork =>
        {
            fork.CheckRegistered(early);
            Assert.Equal(compiled, fork.ValueCheckerForTesting!.CompiledTelescopeCountForTesting);
            Assert.Throws<TypeCheckException>(() => fork.CheckRegistered(bad));
            fork.CheckRegistered(nested);
        });
    }

    [Fact]
    public void Code_for_a_term_discarded_between_rounds_does_not_answer_for_the_next_term_of_that_id()
    {
        var k = new Kernel();
        k.Ax("D", k.Type);
        k.Ax("E", k.Type);
        k.Ax("d", k.C("D"));
        k.Ax("e", k.C("E"));
        ExprId dd = k.C("D"), ee = k.C("E"), dv = k.C("d"), ev = k.C("e");
        ConstantInfo kept = k.Ax("kept", k.Pi(dd, dd));
        ConstantInfo useKept = k.Def("useKept", dd, k.App(k.C("kept"), dv));
        ExprArena.ArenaMark mark = k.Arena.Mark();

        ExprId young = k.Pi(ee, dd);
        k.Ax("g", young);
        ConstantInfo user = k.Def("user", dd, k.App(k.C("g"), ev));
        k.Round(fork =>
        {
            fork.CheckRegistered(useKept);
            fork.CheckRegistered(user);
            Assert.True(fork.ValueCheckerForTesting!.CompiledTelescopeCountForTesting >= 2);
        });

        k.Env.Withdraw(k.N("user"));
        k.Env.Withdraw(k.N("g"));
        k.Arena.RollbackTo(mark);
        ExprId reused = k.Pi(ee, ee);
        Assert.Equal(young, reused);
        k.Ax("g2", reused);
        ConstantInfo right = k.Def("right", ee, k.App(k.C("g2"), ev));
        ConstantInfo wrong = k.Def("wrong", dd, k.App(k.C("g2"), ev));
        ConstantInfo wrongKept = k.Def("wrongKept", dd, k.App(k.C("kept"), ev));
        k.Round(fork =>
        {
            Assert.Throws<TypeCheckException>(() => fork.CheckRegistered(wrong));
            fork.CheckRegistered(right);
            Assert.Throws<TypeCheckException>(() => fork.CheckRegistered(wrong));
            Assert.Throws<TypeCheckException>(() => fork.CheckRegistered(wrongKept));
            fork.CheckRegistered(useKept);
        });
        Assert.Same(kept, k.Env.Find(k.N("kept")));
    }

    [Fact]
    public void A_fork_refuses_an_unscheduled_constant_also_after_a_withdrawal_and_a_new_registration()
    {
        var k = new Kernel();
        ConstantInfo d = k.Ax("D", k.Type), x = k.Ax("d", k.C("D"));
        ConstantInfo gone = k.Ax("gone", k.C("D"));
        k.Env.Withdraw(k.N("gone"));
        ConstantInfo pending = k.Def("pending", k.C("D"), k.C("d"));
        ConstantInfo user = k.Def("user", k.C("D"), k.C("pending"));

        // Everything the cone of `D` holds is scheduled. `pending` is not, and `user` neither.
        List<ConstantInfo> round = k.Tc.ScheduleCone([k.C("d")]);
        Assert.Equal([d, x], round);
        k.Arena.Freeze();
        k.Env.Freeze();
        TypeChecker fork = k.Tc.Fork(k.Arena.Fork(k.Levels.ForkReusable()));
        fork.CheckRegistered(d);
        fork.CheckRegistered(x);
        Assert.Throws<InvalidOperationException>(() => fork.CheckRegistered(user));
        // Asked past that first guard, the value checker itself refuses to read the constant.
        ValueChecker values = fork.ValueCheckerForTesting!;
        Assert.Throws<InvalidOperationException>(() => values.CheckDeclaration(
            ConstantKind.Definition, k.N("user"), [], user.Type, user.Value, user.Order, user.Order, 0,
            checkState: StateOf(k.Tc), readableState: 1, cancellation: null, resourceBudget: null, nat: null, str: null,
            natName: NameId.Anonymous, stringName: NameId.Anonymous));
        k.Env.Thaw();
        k.Arena.Thaw();
        k.Tc.ConfirmChecked(round);

        // Once the rest is scheduled a fork reads all of it, and still nothing of a later place.
        ConstantInfo early = k.Def("early", k.C("D"), k.C("late"));
        k.Def("late", k.C("D"), k.C("d"));
        k.Round(f =>
        {
            f.CheckRegistered(user);
            f.CheckRegistered(pending);
            Assert.Throws<TypeCheckException>(() => f.CheckRegistered(early));
        });
        Assert.NotNull(gone);
    }

    private static byte[] StateOf(TypeChecker tc)
        => (byte[])typeof(TypeChecker).GetField("_checkState",
            System.Reflection.BindingFlags.Instance | System.Reflection.BindingFlags.NonPublic)!.GetValue(tc)!;

    [Fact]
    public void A_built_in_is_trusted_on_a_fork_from_its_own_place_on_in_any_order()
    {
        var k = new Kernel();
        FieldInfoOf("_validatedAt", out System.Reflection.FieldInfo at);
        FieldInfoOf("_currentBuiltinsMask", out System.Reflection.FieldInfo mask);
        k.Tc.ReserveBuiltins(CheckExport.BuiltinNamesOf(k.Names));
        ConstantInfo[] all = new ConstantInfo[40];
        for (int i = 0; i < all.Length; i++) all[i] = k.Ax("c" + i, k.Type);
        // Built-ins 0 and 3, as if admitted at places 10 and 25.
        int[] places = (int[])at.GetValue(k.Tc)!;
        places[0] = 10;
        places[3] = 25;
        mask.SetValue(k.Tc, 0b1001u);
        uint Slow(int order) => (order >= 10 ? 1u : 0u) | (order >= 25 ? 8u : 0u);

        k.Tc.ScheduleRest();
        k.Arena.Freeze();
        k.Env.Freeze();
        TypeChecker fork = k.Tc.Fork(k.Arena.Fork(k.Levels.ForkReusable()));
        FieldInfoOf("_validated", out System.Reflection.FieldInfo trusted);
        foreach (int order in (int[])[0, 9, 10, 11, 24, 25, 26, 39, 24, 30, 9, 39, 38, 10, 25])
        {
            Assert.Equal(Slow(order), fork.BuiltinsMaskAsOf(order));
            Assert.Equal(Slow(order), k.Tc.BuiltinsMaskAsOf(order));
            fork.CheckRegistered(all[order]);
            var now = (bool[])trusted.GetValue(fork)!;
            for (int b = 0; b < now.Length; b++) Assert.Equal((Slow(order) >> b & 1) != 0, now[b]);
        }

        static void FieldInfoOf(string name, out System.Reflection.FieldInfo field)
            => field = typeof(TypeChecker).GetField(name,
                System.Reflection.BindingFlags.Instance | System.Reflection.BindingFlags.NonPublic)!;
    }

    [Fact]
    public void Two_forks_share_only_what_their_arena_kept_between_them()
    {
        var levels = new LevelArena();
        var arena = new ExprArena(levels);
        var other = new ExprArena(levels);
        ExprId a = arena.BVar(0), b = arena.BVar(1);
        other.BVar(0);
        ExprArena.ArenaMark mark = arena.Mark();
        ExprId young = arena.App(a, b);

        ExprArena ForkOf(ExprArena source)
        {
            source.Freeze();
            levels.Freeze();
            try { return source.Fork(levels.ForkReusable()); }
            finally { levels.Thaw(); source.Thaw(); }
        }

        ExprArena first = ForkOf(arena), foreign = ForkOf(other), second = ForkOf(arena);
        Assert.Equal((int)young.Value + 1, second.SharedWithEarlierFork(first));
        Assert.Equal(0, second.SharedWithEarlierFork(foreign));
        Assert.Equal(0, foreign.SharedWithEarlierFork(first));
        Assert.Equal(0, arena.SharedWithEarlierFork(first));
        Assert.Equal(0, second.SharedWithEarlierFork(arena));

        // Terms added later are no part of what the earlier fork saw.
        ExprId later = arena.App(b, a);
        Assert.Equal((int)later.Value, ForkOf(arena).SharedWithEarlierFork(second));

        // The count is as high as before, but the ids above the mark name other terms.
        arena.RollbackTo(mark);
        arena.App(b, b);
        arena.App(a, a);
        arena.App(arena.App(a, a), a);
        ExprArena third = ForkOf(arena);
        Assert.Equal((int)young.Value, third.SharedWithEarlierFork(first));
        Assert.Equal((int)young.Value, third.SharedWithEarlierFork(second));
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void A_fork_reads_its_parents_levels_and_no_id_past_them(bool reusable)
    {
        var levels = new LevelArena();
        LevelId u = levels.Param(new NameId(1)), v = levels.Param(new NameId(2));
        LevelId shared = levels.IMax(levels.Succ(u), v);
        int bound = levels.Count;
        levels.Freeze();
        LevelArena fork = reusable ? levels.ForkReusable() : levels.Fork();
        Assert.Equal(LevelKind.IMax, fork.Kind(shared));
        Assert.Equal(levels.Flags(shared), fork.Flags(shared));
        Assert.Throws<ArgumentOutOfRangeException>(() => fork.Kind(new LevelId(bound)));
        Assert.Throws<ArgumentOutOfRangeException>(() => fork.Flags(new LevelId(-1)));

        LevelId own = fork.Max(shared, fork.Succ(fork.Succ(u)));
        Assert.Equal(LevelKind.Max, fork.Kind(own));
        Assert.Throws<ArgumentOutOfRangeException>(() => fork.Kind(new LevelId(own.Value + 1)));
        Assert.Throws<ArgumentOutOfRangeException>(() => levels.Kind(new LevelId(1 << 30)));
        Assert.Throws<ArgumentOutOfRangeException>(() => levels.Kind(new LevelId(bound)));
        levels.Thaw();

        // Enough new levels to move the parent's array. An old fork sees none of them.
        LevelId top = u;
        for (int i = 0; i < 200; i++) top = levels.Succ(top);
        Assert.Equal(LevelKind.Succ, levels.Kind(top));
        Assert.Equal(LevelKind.IMax, levels.Kind(shared));
        Assert.Equal(LevelKind.IMax, fork.Kind(shared));
        if (reusable) Assert.Throws<ArgumentOutOfRangeException>(() => fork.Kind(new LevelId(bound)));
    }

    // The level's value where the parameters u1 to u4 are the base-3 digits of `at`.
    private static int ValueAt(LevelArena arena, LevelId level, int at)
    {
        switch (arena.Kind(level))
        {
            case LevelKind.Zero: return 0;
            case LevelKind.Succ: return ValueAt(arena, arena.ChildA(level), at) + 1;
            case LevelKind.Param:
                int digit = at;
                for (int p = arena.ParamName(level).Value; p > 1; p--) digit /= 3;
                return digit % 3;
            default:
                int a = ValueAt(arena, arena.ChildA(level), at), b = ValueAt(arena, arena.ChildB(level), at);
                return arena.Kind(level) == LevelKind.IMax && b == 0 ? 0 : Math.Max(a, b);
        }
    }

    [Fact]
    public void Normal_forms_kept_over_rounds_are_those_of_a_fresh_fork()
    {
        var random = new Random(257);
        var levels = new LevelArena();
        var pool = new List<LevelId> { LevelArena.Zero };
        for (int p = 1; p <= 4; p++) pool.Add(levels.Param(new NameId(p)));

        LevelArena? spent = null;
        for (int round = 0; round < 40; round++)
        {
            for (int i = 0; i < 12; i++)
            {
                LevelId a = pool[random.Next(pool.Count)], b = pool[random.Next(pool.Count)];
                pool.Add(random.Next(3) switch { 0 => levels.Succ(a), 1 => levels.Max(a, b), _ => levels.IMax(a, b) });
            }
            levels.Freeze();
            LevelArena worker = levels.ForkReusable(spent), fresh = levels.ForkReusable();
            for (int i = 0; i < 60; i++)
            {
                LevelId a = pool[random.Next(pool.Count)], b = pool[random.Next(pool.Count)];
                // Operands stand in the order of their ids, which depend on what a fork made
                // before. So compare what the forms mean, at every small assignment.
                LevelId normal = worker.Normalize(a);
                Assert.Equal(normal, worker.Normalize(a));
                Assert.Equal(normal, worker.Normalize(normal));
                for (int at = 0; at < 81; at++) Assert.Equal(ValueAt(levels, a, at), ValueAt(worker, normal, at));
                Assert.Equal(fresh.Leq(a, b), worker.Leq(a, b));
                Assert.Equal(fresh.Equiv(a, b), worker.Equiv(a, b));
            }
            levels.Thaw();
            spent = worker;
        }
    }
#endif

    [Theory]
    [InlineData(1, 8)]
    [InlineData(7, 8)]
    [InlineData(65_537, 8)]
    [InlineData(65_537, 1)]
    public void Whole_shares_cover_a_round_once_in_ascending_ranges(int count, int jobs)
    {
        var visits = new int[count];
        int next = 0;
        Parallel.For(0, jobs, _ =>
        {
            int lastEnd = 0;
            while (CheckExport.TryClaimRange(ref next, count, jobs, int.MaxValue, out int start, out int end, pieces: 1))
            {
                Assert.InRange(start, lastEnd, count - 1);
                Assert.InRange(end, start + 1, count);
                for (int i = start; i < end; i++) Interlocked.Increment(ref visits[i]);
                lastEnd = end;
            }
        });
        Assert.Equal(count, next);
        Assert.All(visits, n => Assert.Equal(1, n));

        next = 0;
        Assert.True(CheckExport.TryClaimRange(ref next, count, jobs, int.MaxValue, out _, out int first, pieces: 1));
        Assert.Equal(Math.Max(1, count / jobs), first);
        next = 0;
        Assert.True(CheckExport.TryClaimRange(ref next, count, jobs, 16, out _, out first, pieces: 1));
        Assert.InRange(first, 1, 16);
    }
}
