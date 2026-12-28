// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using Xunit;

namespace Diesis.Tests;

public sealed class LevelV5Tests
{
#if DIESIS_V5
    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void Positive_levels_respect_imax_and_substitution_across_forks(bool reusable)
    {
        var names = new NameTable();
        NameId u = names.FromParts("u"), v = names.FromParts("v");
        var parent = new LevelArena();
        LevelId zero = LevelArena.Zero;
        LevelId x = parent.Param(u);
        LevelId one = parent.Succ(zero);
        LevelId conditional = parent.IMax(one, x);
        LevelId positive = parent.Max(one, x);
        parent.Freeze();
        LevelArena fork = reusable ? parent.ForkReusable() : parent.Fork();
        LevelId y = fork.Param(v);
        Assert.False(fork.IsAlwaysPositive(zero));
        Assert.False(fork.IsAlwaysPositive(fork.MVar(0)));
        Assert.False(fork.IsAlwaysPositive(fork.Max(x, y)));
        Assert.False(fork.IsAlwaysPositive(conditional));
        Assert.True(fork.IsAlwaysPositive(positive));
        Assert.True(fork.IsAlwaysPositive(fork.Max(y, one)));
        Assert.True(fork.IsAlwaysPositive(fork.IMax(y, positive)));
        Assert.False(fork.IsAlwaysPositive(fork.IMax(positive, fork.Max(x, y))));
        Assert.True(fork.IsAlwaysPositive(fork.Succ(conditional)));
        Assert.Equal(zero, fork.InstantiateParams(conditional, [u], [zero]));
        Assert.True(fork.IsAlwaysPositive(fork.InstantiateParams(conditional, [u], [one])));
        Assert.False(fork.IsAlwaysPositive(conditional));
        parent.Thaw();
    }

    [Fact]
    public void Shared_level_graphs_keep_their_lower_bound()
    {
        var names = new NameTable();
        var lv = new LevelArena();
        LevelId x = lv.Param(names.FromParts("u"));
        LevelId y = lv.Param(names.FromParts("v"));
        for (int i = 0; i < 64; i++)
            (x, y) = (lv.Max(x, y), lv.Max(y, x));

        Assert.False(lv.IsAlwaysPositive(x));
        Assert.True(lv.IsAlwaysPositive(lv.Max(x, lv.Succ(y))));
    }

    // Two ways to put a maximum together: one merges the operands of two normal forms, the other
    // takes operands in any order. Both must find the same level, not only an equal one.
    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void Merged_operands_make_the_level_that_the_general_way_makes(bool reusable)
    {
        const System.Reflection.BindingFlags Hidden = System.Reflection.BindingFlags.NonPublic | System.Reflection.BindingFlags.Instance;
        var random = new Random(418);
        int merged = 0, given = 0;
        for (int round = 0; round < 40; round++)
        {
            var parent = new LevelArena();
            int parameters = 2 + round % 7 * 9;
            var levels = new System.Collections.Generic.List<LevelId> { LevelArena.Zero };
            for (int i = 1; i <= parameters; i++) levels.Add(parent.Param(new NameId(i)));
            LevelArena arena = parent;
            for (int step = 0; step < 400; step++)
            {
                if (step == 150)
                {
                    parent.Freeze();
                    arena = reusable ? parent.ForkReusable() : parent.Fork();
                }

                LevelId x = levels[random.Next(levels.Count)], y = levels[random.Next(levels.Count)];
                levels.Add(arena.Normalize(random.Next(5) switch
                {
                    0 => arena.Succ(x),
                    1 => arena.IMax(x, y),
                    _ => arena.Max(x, y),
                }));
            }

            var short_ = typeof(LevelArena).GetMethod("MaxNormalized", Hidden)!.CreateDelegate<Func<LevelId, LevelId, LevelId>>(arena);
            var general = typeof(LevelArena).GetMethod("MaxOfAny", Hidden)!.CreateDelegate<Func<LevelId, LevelId, LevelId>>(arena);
            var asked = new System.Collections.Generic.List<(LevelId A, LevelId B, LevelId Expected)>();
            for (int pair = 0; pair < 2000; pair++)
            {
                LevelId a = levels[random.Next(levels.Count)], b = pair % 5 == 0 ? a : levels[random.Next(levels.Count)];
                // The successor of a maximum is no normal form, but this is how one is found.
                if (pair % 7 == 0) (a, b) = (arena.Succ(a), arena.Succ(b));
                LevelId expected = general(a, b);
                Assert.Equal(expected, short_(a, b));
                // The second answer is the one that was kept.
                Assert.Equal(expected, short_(a, b));
                asked.Add((a, b, expected));
                if (expected == a || expected == b) given++; else merged++;
            }

            // What was kept goes on to the next fork together with the levels.
            if (!reusable) continue;
            LevelArena next = parent.ForkReusable(arena);
            Assert.True(next.ReusedForkLevelsFrom(arena));
            var later = typeof(LevelArena).GetMethod("MaxNormalized", Hidden)!.CreateDelegate<Func<LevelId, LevelId, LevelId>>(next);
            for (int i = asked.Count - 1; i >= 0; i--)
                Assert.Equal(asked[i].Expected, later(asked[i].A, asked[i].B));
        }

        Assert.True(merged > 1000 && given > 1000, $"{merged} merged, {given} given");
    }

    // Names and levels are small numbers of one range here, so an operand of any other level
    // would pass for the name of a parameter.
    [Fact]
    public void The_short_way_to_a_parameter_finds_what_the_ordinary_one_finds()
    {
        var parent = new LevelArena();
        LevelId last = LevelArena.Zero;
        for (int i = 1; i <= 8; i++)
        {
            LevelId p = parent.Param(new NameId(i));
            LevelId next = parent.Succ(p);
            last = parent.Max(parent.IMax(next, last), parent.Succ(parent.Succ(p)));
            parent.Succ(parent.Max(p, last));
            parent.Succ(parent.IMax(last, p));
        }
        parent.Freeze();
        LevelArena fork = parent.Fork();
        for (int i = 5; i <= 12; i++) last = fork.Max(fork.Succ(fork.Param(new NameId(i))), last);
        int found = 0;
        foreach (LevelArena levels in (LevelArena[])[parent, fork])
            for (int i = 0; i < levels.Count; i++)
            {
                var level = new LevelId(i);
                bool early = levels.TryGetEarlyParam(level, out int name, out bool isSucc);
                bool ordinary = levels.TryGetParamOrSuccParam(level, out int expected, out bool expectedSucc);
                if (i < parent.Count) Assert.Equal(ordinary, early);
                if (!early) continue;
                Assert.Equal((expected, expectedSucc), (name, isSucc));
                found++;
            }
        Assert.Equal(32, found);
        parent.Thaw();
    }

    // The short ways of an inner maximum answer without looking at a level, so the level has to be tested first.
    [Fact]
    public void An_inner_maximum_refuses_a_level_of_another_arena()
    {
        var parent = new LevelArena();
        LevelId u = parent.Param(new NameId(1));
        parent.Freeze();
        LevelArena fork = parent.ForkReusable();
        LevelId own = fork.Param(new NameId(2)), foreign = new(500);
        Assert.Equal(LevelArena.Zero, fork.IMax(own, LevelArena.Zero));
        Assert.Equal(own, fork.IMax(own, own));
        Assert.Equal(own, fork.IMax(LevelArena.Zero, own));
        Assert.Equal(fork.IMax(u, own), fork.IMax(u, own));
        foreach (LevelArena levels in (LevelArena[])[parent, fork])
        {
            Assert.Throws<ArgumentOutOfRangeException>(() => levels.IMax(foreign, LevelArena.Zero));
            Assert.Throws<ArgumentOutOfRangeException>(() => levels.IMax(LevelArena.Zero, foreign));
            Assert.Throws<ArgumentOutOfRangeException>(() => levels.IMax(foreign, foreign));
            Assert.Throws<ArgumentOutOfRangeException>(() => levels.IMax(u, foreign));
        }
        parent.Thaw();
    }
#endif

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void Parameter_instantiation_across_fork_preserves_positions_and_scope(bool reusable)
    {
        var names = new NameTable();
        NameId u = names.FromParts("u"), v = names.FromParts("v");
        var parent = new LevelArena();
        LevelId a = parent.Param(u);
        LevelId b = parent.Param(v);
        LevelId inherited = parent.Succ(a);
        parent.Freeze();
        LevelArena fork = reusable ? parent.ForkReusable() : parent.Fork();
        LevelId local = fork.Param(names.FromParts("w"));
        LevelId tree = fork.IMax(fork.Max(inherited, local), b);

        // A swap must be simultaneous, including when a replacement is
        // itself a parameter. Keep the unmatched local parameter intact.
        LevelId expected = fork.IMax(fork.Max(fork.Succ(b), local), a);
        Assert.Equal(expected, fork.InstantiateParams(tree, [v, u], [a, b]));
        Assert.Equal(tree, fork.InstantiateParams(tree, [], []));
        Assert.Equal(b, fork.InstantiateParams(a, [u, u], [b, local]));
        Assert.Throws<ArgumentException>(() => fork.InstantiateParams(tree, [u], []));
        Assert.Throws<ArgumentOutOfRangeException>(() => parent.InstantiateParams(local, [u], [b]));
        parent.Thaw();
    }

    [Fact]
    public void Interning_grows_across_many_levels_and_preserves_identity()
    {
        var names = new NameTable();
        var lv = new LevelArena();
        var ps = new LevelId[80];
        for (int i = 0; i < ps.Length; i++)
            ps[i] = lv.Param(names.FromParts("u" + i));
        for (int i = 0; i < ps.Length; i++)
            Assert.Equal(ps[i], lv.Param(names.FromParts("u" + i)));

        // Exceed the 16-entry stackalloc buffer in MaxNormalized.
        LevelId acc = LevelArena.Zero;
        for (int i = 0; i < 24; i++)
            acc = lv.Max(acc, lv.Succ(ps[i]));
        LevelId norm = lv.Normalize(acc);
        Assert.True(lv.Equiv(acc, norm));
        Assert.Equal(norm, lv.Normalize(norm));
        for (int i = 0; i < 24; i++)
            Assert.True(lv.Leq(lv.Succ(ps[i]), norm));
    }

    [Fact]
    public void Normalized_level_is_zero_iff_level_is_Zero()
    {
        var names = new NameTable();
        var lv = new LevelArena();
        LevelId u = lv.Param(names.FromParts("u"));
        LevelId v = lv.Param(names.FromParts("v"));
        LevelId one = lv.Literal(1);
        LevelId two = lv.Literal(2);

        LevelId[] samples =
        [
            LevelArena.Zero,
            one,
            two,
            u,
            v,
            lv.Succ(u),
            lv.Max(u, v),
            lv.Max(LevelArena.Zero, LevelArena.Zero),
            lv.IMax(u, LevelArena.Zero),
            lv.IMax(LevelArena.Zero, u),
            lv.IMax(u, v),
            lv.IMax(u, one),
            lv.IMax(u, lv.Max(u, v)),
            lv.IMax(u, lv.IMax(v, LevelArena.Zero)),
            lv.IMax(u, lv.IMax(v, u)),
        ];

        foreach (LevelId l in samples)
        {
            Assert.Equal(l == LevelArena.Zero, lv.IsZero(lv.Normalize(l)));
        }
    }

    [Fact]
    public void Equiv_rejects_out_of_range_identical_id()
    {
        var lv = new LevelArena();
        Assert.Throws<ArgumentOutOfRangeException>(() => lv.Equiv(new LevelId(99), new LevelId(99)));
    }

    [Fact]
    public void Fork_and_ForkReusable_preserve_normal_cache_and_overlap_isolation()
    {
        var names = new NameTable();
        var lv = new LevelArena();
        LevelId u = lv.Param(names.FromParts("u"));
        LevelId v = lv.Param(names.FromParts("v"));
        LevelId two = lv.Literal(2);
        LevelId unseen = lv.IMax(u, lv.Max(u, lv.Literal(1)));
        lv.Freeze();

        LevelArena f1 = lv.ForkReusable();
        LevelId n1 = f1.Normalize(unseen);
        Assert.Equal(n1, f1.Normalize(unseen));
        LevelId local1 = f1.Max(v, two);
        Assert.Equal(local1, f1.Max(v, two));
        Assert.True(f1.Equiv(local1, f1.Normalize(local1)));

        lv.Thaw();
        // Add same key on parent to trigger HasParentOverlap on reuse.
        _ = lv.Max(v, two);
        lv.Freeze();

        LevelArena f2 = lv.ForkReusable(f1);
        Assert.False(f2.ReusedForkLevelsFrom(f1));
        Assert.True(f2.Equiv(unseen, f2.Normalize(unseen)));
        lv.Thaw();
    }

    [Theory]
    [InlineData(15)]
    [InlineData(16)]
    [InlineData(17)]
    [InlineData(18)]
    public void Fork_maxima_keep_the_largest_offset_across_inline_capacity(int width)
    {
        var parent = new LevelArena();
        var first = parent.Param(new NameId(1));
        parent.Freeze();
        var fork = parent.ForkReusable();
        LevelId maximum = first;
        LevelId expected = fork.Succ(fork.Succ(first));
        for (int i = 2; i <= width; i++)
        {
            var p = fork.Param(new NameId(i));
            maximum = fork.Max(p, maximum);
            expected = fork.Max(expected, p);
        }
        maximum = fork.Max(maximum, fork.Succ(first));
        maximum = fork.Max(maximum, fork.Succ(fork.Succ(first)));
        maximum = fork.Max(maximum, fork.Literal(2));
        Assert.Equal(expected, fork.Normalize(maximum));
        Assert.Equal(2, parent.Count);
    }
}
