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
