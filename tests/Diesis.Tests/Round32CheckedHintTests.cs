// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

#if DIESIS_V5
using System;
using System.Collections.Generic;
using System.Numerics;
using System.Reflection;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// Round 32: the hint that a term was checked before. It may answer yes for a term that was not,
/// which costs a lookup, but never no for one that was: the bound on repeated checks rests on it.
/// </summary>
public sealed class Round32CheckedHintTests
{
    private const BindingFlags Hidden = BindingFlags.Instance | BindingFlags.NonPublic;

    private static ulong[] Bits(ValueStore store)
        => (ulong[])typeof(ValueStore).GetField("_checkedOpenBits", Hidden)!.GetValue(store)!;

    [Theory]
    [InlineData(1, 100)]
    [InlineData(2, 20_000)]
    [InlineData(3, 400_000)]
    public void A_marked_term_always_answers_yes(int seed, int count)
    {
        var random = new Random(seed);
        var store = new ValueStore();
        if (seed != 2) store.WidenCheckedOpen(int.MaxValue);
        var marked = new HashSet<uint>();
        for (int i = 0; i < count; i++)
        {
            // Runs of neighbours, terms one filter apart, and any others.
            uint expr = random.Next(3) switch
            {
                0 => (uint)random.Next(1 << 14),
                1 => 77u + ((uint)random.Next(1 << 12) << 19),
                _ => (uint)random.Next(),
            };
            store.MarkCheckedOpen(new ExprId(expr));
            marked.Add(expr);
        }
        foreach (uint expr in marked) Assert.True(store.MayHaveCheckedOpen(new ExprId(expr)));
        foreach (uint expr in (uint[])[0, 63, 64, uint.MaxValue, uint.MaxValue - 1, 1u << 31])
        {
            store.MarkCheckedOpen(new ExprId(expr));
            Assert.True(store.MayHaveCheckedOpen(new ExprId(expr)));
        }
    }

    // Each way to record a judgment sets the hint in full.
    [Fact]
    public void Every_recorded_judgment_sets_the_hint()
    {
        var store = new ValueStore();
        int recent = 0;
        for (uint expr = 1; expr < 3_000_000; expr += 99_991)
        {
            Assert.False(store.MayHaveCheckedOpen(new ExprId(expr)));
            int id = store.FindOrAddClosure(new ExprId(expr), ValueStore.EmptyEnv, ValueStore.EmptySub, ref recent);
            Assert.False(store.MayHaveCheckedOpen(new ExprId(expr)));
            store.CheckClosure(id, 1, 0, 0);
            Assert.True(store.MayHaveCheckedOpen(new ExprId(expr)));
        }
        for (uint expr = 2; expr < 3_000_000; expr += 99_991)
        {
            store.PutInferCheckOpen(new ExprId(expr), ValueStore.EmptyEnv, ValueStore.EmptySub, 1, 0, 0);
            Assert.True(store.MayHaveCheckedOpen(new ExprId(expr)));
        }
    }

    // Terms within one filter length never share a bit, also across the place
    // where the filter of earlier rounds began again.
    [Fact]
    public void Unmarked_terms_within_the_filter_are_told_apart()
    {
        var store = new ValueStore();
        store.WidenCheckedOpen(3_000_000);
        uint size = (uint)Bits(store).Length * 64;
        Assert.True(BitOperations.IsPow2(size) && size >= 1u << 21);
        for (uint i = 0; i < size; i += 1_021) store.MarkCheckedOpen(new ExprId(i));
        for (uint i = 0; i < size; i += 7)
            Assert.Equal(i % 1_021 == 0, store.MayHaveCheckedOpen(new ExprId(i)));
    }

    // Small stores for direct requests keep a small filter, with the same rule.
    [Fact]
    public void A_scratch_store_keeps_every_mark()
    {
        var store = new ValueStore(cacheShift: 1);
        Assert.True(Bits(store).Length < Bits(new ValueStore()).Length);
        for (uint i = 1; i < 40_000_000; i += 99_991) store.MarkCheckedOpen(new ExprId(i));
        for (uint i = 1; i < 40_000_000; i += 99_991) Assert.True(store.MayHaveCheckedOpen(new ExprId(i)));
    }

    // The filter grows in the middle of a session. No mark may be lost.
    [Fact]
    public void Growth_keeps_every_mark()
    {
        var store = new ValueStore();
        var marked = new List<uint>();
        int length = Bits(store).Length, grown = 0;
        uint next = 5;
        foreach (int terms in (int[])[0, 1, 64, 1 << 19, (1 << 19) + 1, 1_100_000, 700, 2_900_000, int.MaxValue])
        {
            for (int i = 0; i < 500; i++, next = next * 1_103_515_245 + 12_345)
            {
                store.MarkCheckedOpen(new ExprId(next));
                marked.Add(next);
            }
            store.WidenCheckedOpen(terms);
            foreach (uint expr in marked) Assert.True(store.MayHaveCheckedOpen(new ExprId(expr)));
            Assert.True(Bits(store).Length >= length);
            if (Bits(store).Length > length) grown++;
            length = Bits(store).Length;
        }
        Assert.Equal(2, grown);
        Assert.Equal(1 << 15, length);
    }

    // Terms a whole wide filter apart share a bit. The hint then says yes, but
    // only the term with the full key has a judgment.
    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void A_collision_in_the_wide_filter_finds_no_judgment(bool compact)
    {
        var store = new ValueStore();
        store.WidenCheckedOpen(int.MaxValue);
        uint size = (uint)Bits(store).Length * 64;
        ExprId first = new(63), collision = new(63 + size), near = new(63 + size / 4);
        uint type = store.MkSort(LevelArena.Zero);
        uint env = store.EnvPush(ValueStore.EmptyEnv, type);
        store.PutInferCheckOpen(first, env, 0, type, 7, 3);
        Assert.True(store.MayHaveCheckedOpen(first));
        Assert.True(store.MayHaveCheckedOpen(collision));
        Assert.False(store.MayHaveCheckedOpen(near));
        Assert.False(store.TryGetInferCheckOpenCandidate(collision, env, 0, out _));
        Assert.True(store.TryGetInferCheckOpenCandidate(first, env, 0, out var hit));
        Assert.Equal(type, hit.TypeVal);
        if (compact) store.ResetForCompaction();
        else store.ResetSession();
        Assert.False(store.MayHaveCheckedOpen(first));
        Assert.False(store.TryGetInferCheckOpenCandidate(first, env, 0, out _));
    }

    [Fact]
    public void Both_kinds_of_reset_forget_the_hint()
    {
        var store = new ValueStore();
        store.WidenCheckedOpen(int.MaxValue);
        for (int round = 0; round < 2; round++)
        {
            for (uint i = 1; i < 5_000; i += 7) store.MarkCheckedOpen(new ExprId(i * 1_013));
            if (round == 0) store.ResetSession(1_024); else store.ResetForCompaction();
            Assert.DoesNotContain(Bits(store), word => word != 0);
        }
    }
}
#endif
