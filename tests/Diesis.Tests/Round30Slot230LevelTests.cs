// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Threading;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// Replacing universe parameters gives what a plain walk over the level gives, in an arena of
/// its own and in a fork, and a level too deep for the thread is declined, not a crash.
/// </summary>
public sealed class Round30Slot230LevelTests
{
    internal static LevelId Reference(LevelArena lv, LevelId l, NameId[] ps, LevelId[] args)
    {
        switch (lv.Kind(l))
        {
            case LevelKind.Param:
                int at = Array.IndexOf(ps, lv.ParamName(l));
                return at < 0 ? l : args[at];
            case LevelKind.Succ:
                return lv.Succ(Reference(lv, lv.ChildA(l), ps, args));
            case LevelKind.Max:
            case LevelKind.IMax:
                LevelId a = Reference(lv, lv.ChildA(l), ps, args), b = Reference(lv, lv.ChildB(l), ps, args);
                if (a == lv.ChildA(l) && b == lv.ChildB(l)) return l;
                return lv.Kind(l) == LevelKind.Max ? MkMax(lv, a, b) : MkIMax(lv, a, b);
            default:
                return l;
        }
    }

    // Lean's mk_max, mk_imax, to_offset, is_explicit and is_not_zero, line by line from kernel/level.cpp:
    // a level whose parameters are replaced is put together again with these.
    private static (LevelId Of, int Offset) ToOffset(LevelArena lv, LevelId l)
    {
        int k = 0;
        for (; lv.Kind(l) == LevelKind.Succ; l = lv.ChildA(l)) k++;
        return (l, k);
    }

    private static bool Is(LevelArena lv, LevelId l, LevelKind kind) => lv.Kind(l) == kind;
    private static bool IsNumber(LevelArena lv, LevelId l) => Is(lv, ToOffset(lv, l).Of, LevelKind.Zero);
    private static bool HasSide(LevelArena lv, LevelId max, LevelId side)
        => Is(lv, max, LevelKind.Max) && (lv.ChildA(max) == side || lv.ChildB(max) == side);

    private static LevelId MkMax(LevelArena lv, LevelId a, LevelId b)
    {
        (LevelId Of, int Offset) p = ToOffset(lv, a), q = ToOffset(lv, b);
        if (IsNumber(lv, a) && IsNumber(lv, b)) return p.Offset >= q.Offset ? a : b;
        if (a == b) return a;
        if (Is(lv, a, LevelKind.Zero)) return b;
        if (Is(lv, b, LevelKind.Zero)) return a;
        if (HasSide(lv, b, a)) return b;
        if (HasSide(lv, a, b)) return a;
        if (p.Of == q.Of) return p.Offset > q.Offset ? a : b;
        return lv.MaxAsWritten(a, b);
    }

    private static bool IsNotZero(LevelArena lv, LevelId l) => lv.Kind(l) switch
    {
        LevelKind.Succ => true,
        LevelKind.Max => IsNotZero(lv, lv.ChildA(l)) || IsNotZero(lv, lv.ChildB(l)),
        LevelKind.IMax => IsNotZero(lv, lv.ChildB(l)),
        _ => false,
    };

    private static LevelId MkIMax(LevelArena lv, LevelId a, LevelId b)
    {
        if (IsNotZero(lv, b)) return MkMax(lv, a, b);
        if (Is(lv, b, LevelKind.Zero)) return b;
        if (IsNumber(lv, a) && ToOffset(lv, a).Offset <= 1) return b;
        return a == b ? a : lv.IMaxAsWritten(a, b);
    }

    private static void Grow(LevelArena lv, List<LevelId> pool, Random random, int count)
    {
        for (int i = 0; i < count; i++)
        {
            LevelId a = pool[random.Next(pool.Count)], b = pool[random.Next(pool.Count)];
            pool.Add(random.Next(3) switch { 0 => lv.Succ(a), 1 => lv.Max(a, b), _ => lv.IMax(a, b) });
        }
    }

    private static void Compare(LevelArena lv, List<LevelId> pool, NameId[] names, Random random)
    {
        int count = pool.Count;
        for (int round = 0; round < 40; round++)
        {
            // Names may repeat, in which case the first one counts, and may be missing.
            var ps = new NameId[random.Next(6)];
            var args = new LevelId[ps.Length];
            for (int i = 0; i < ps.Length; i++)
            {
                ps[i] = names[random.Next(names.Length)];
                args[i] = pool[random.Next(count)];
            }
            for (int i = 0; i < count; i++)
                Assert.Equal(Reference(lv, pool[i], ps, args), lv.InstantiateParams(pool[i], ps, args));
        }
    }

    [Theory]
    [InlineData(1)]
    [InlineData(2)]
    [InlineData(3)]
    public void Parameters_are_replaced_as_a_plain_walk_replaces_them(int seed)
    {
        var random = new Random(seed);
        var table = new NameTable();
        var names = new NameId[5];
        for (int i = 0; i < names.Length; i++) names[i] = table.FromParts("u" + i);
        var lv = new LevelArena();
        var pool = new List<LevelId> { LevelArena.Zero, lv.MVar(0), lv.MVar(7) };
        for (int i = 0; i < 4; i++) pool.Add(lv.Param(names[i]));
        Grow(lv, pool, random, 60);
        Compare(lv, pool, names, random);

        lv.Freeze();
        LevelArena fork = lv.Fork();
        pool.Add(fork.Param(names[4]));
        Grow(fork, pool, random, 30);
        Compare(fork, pool, names, random);
        lv.Thaw();
    }

    [Fact]
    public void A_level_of_another_arena_is_refused_wherever_it_comes_up()
    {
        var table = new NameTable();
        NameId u = table.FromParts("u");
        var lv = new LevelArena();
        LevelId pu = lv.Param(u);
        var foreign = new LevelId(1000);
        Assert.Throws<ArgumentOutOfRangeException>(() => lv.InstantiateParams(foreign, [u], [pu]));
        Assert.Throws<ArgumentOutOfRangeException>(() => lv.InstantiateParams(foreign, [], []));
        Assert.Throws<ArgumentOutOfRangeException>(() => lv.InstantiateParams(lv.Succ(pu), [u], [foreign]));
        Assert.Throws<ArgumentOutOfRangeException>(() => lv.InstantiateParams(lv.Max(lv.Succ(pu), pu), [u], [foreign]));
        // The refusals leave nothing behind.
        Assert.Equal(lv.Succ(LevelArena.Zero), lv.InstantiateParams(lv.Succ(pu), [u], [LevelArena.Zero]));
    }

    [Theory]
    [InlineData(0)]
    [InlineData(1)]
    [InlineData(2)]
    public void A_level_too_deep_for_the_thread_is_declined(int shape)
    {
        var table = new NameTable();
        NameId u = table.FromParts("u"), v = table.FromParts("v");
        var lv = new LevelArena();
        LevelId pu = lv.Param(u), pv = lv.Param(v), deep = pu;
        for (int i = 0; i < 200_000; i++)
            deep = shape switch { 0 => lv.Succ(deep), 1 => lv.Max(deep, i % 2 == 0 ? pv : pu), _ => lv.IMax(pv, lv.Succ(deep)) };

        Exception? seen = null;
        LevelId after = default;
        var thread = new Thread(() =>
        {
            try { lv.InstantiateParams(deep, [u], [pv]); }
            catch (BudgetExceededException e) { seen = e; }
            after = lv.InstantiateParams(lv.Succ(pu), [u], [pv]);
        }, maxStackSize: 512 * 1024);
        thread.Start();
        thread.Join();
        Assert.NotNull(seen);
        Assert.Equal(lv.Succ(pv), after);
    }

    [Fact]
    public void A_maximum_too_long_for_the_thread_is_declined_when_it_is_flattened()
    {
        var table = new NameTable();
        var lv = new LevelArena();
        var row = new List<LevelId>();
        // Far more levels than the small stack below has room for, however little each one takes.
        for (int i = 0; i < 24_000; i++) row.Add(lv.Param(table.FromParts("u" + i)));
        while (row.Count > 1)
        {
            var next = new List<LevelId>();
            for (int i = 0; i < row.Count; i += 2) next.Add(i + 1 < row.Count ? lv.Max(row[i], row[i + 1]) : row[i]);
            row = next;
        }
        LevelId normal = default;
        // The normal form is one long chain of maxima.
        On(1 << 30, () => normal = lv.Normalize(row[0]));
        LevelId longer = lv.Max(normal, lv.Param(table.FromParts("v")));
        Exception? seen = null;
        On(256 * 1024, () =>
        {
            try { lv.Normalize(longer); }
            catch (BudgetExceededException e) { seen = e; }
        });
        Assert.NotNull(seen);
        LevelId again = default;
        On(1 << 30, () => again = lv.Normalize(longer));
        Assert.NotEqual(normal, again);
    }

    private static void On(int stack, Action work)
    {
        var thread = new Thread(() => work(), maxStackSize: stack);
        thread.Start();
        thread.Join();
    }
}
