// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

#if DIESIS_V5
using System;
using System.Collections.Generic;
using Xunit;

namespace Diesis.Tests;

/// <summary>The working storage of a walk over a term, emptied in constant time.</summary>
public sealed class TermWalkTests
{
    [Fact]
    public void A_key_is_new_once_per_walk()
    {
        var walk = new TermWalk();
        for (int round = 0; round < 10; round++)
        {
            walk.Begin();
            Assert.True(walk.Add(0));
            Assert.False(walk.Add(0));
            Assert.True(walk.Add(1UL << 40));
            Assert.False(walk.Add(1UL << 40));
            Assert.True(walk.Add(ulong.MaxValue));
            Assert.False(walk.Add(ulong.MaxValue));
        }
    }

    [Fact]
    public void Nothing_survives_the_start_of_the_next_walk()
    {
        var walk = new TermWalk();
        walk.Begin();
        for (ulong k = 0; k < 5_000; k++)
        {
            Assert.True(walk.Add(k));
            walk.Set(k + 10_000_000, k % 2 == 0);
        }

        walk.Push(7);
        walk.Begin();
        Assert.Equal(0, walk.Pending);
        for (ulong k = 0; k < 5_000; k++)
        {
            Assert.False(walk.TryGet(k + 10_000_000, out _));
            Assert.True(walk.Add(k));
        }
    }

    [Fact]
    public void Bits_are_remembered_replaced_and_told_from_absence()
    {
        var walk = new TermWalk().Begin();
        Assert.False(walk.TryGet(3, out bool missing));
        Assert.False(missing);
        walk.Set(3, true);
        Assert.True(walk.TryGet(3, out bool bit));
        Assert.True(bit);
        walk.Set(3, false);
        Assert.True(walk.TryGet(3, out bit));
        Assert.False(bit);
        walk.Set(4, false);
        Assert.True(walk.TryGet(4, out bit));
        Assert.False(bit);
    }

    [Fact]
    public void A_walk_may_grow_far_past_the_first_table_and_still_answer()
    {
        var walk = new TermWalk();
        var rng = new Random(12345);
        for (int round = 0; round < 8; round++)
        {
            walk.Begin();
            int count = round % 2 == 0 ? 200_000 : 30;
            var reference = new Dictionary<ulong, bool>();
            for (int i = 0; i < count; i++)
            {
                ulong key = (ulong)rng.NextInt64() % 400_000;
                bool bit = (key & 4) != 0;
                if (reference.TryGetValue(key, out bool had))
                {
                    Assert.True(walk.TryGet(key, out bool got));
                    Assert.Equal(had, got);
                    Assert.False(walk.Add(key));
                }
                else
                {
                    Assert.False(walk.TryGet(key, out _));
                    walk.Set(key, bit);
                    reference[key] = bit;
                }
            }

            foreach (var (key, bit) in reference)
            {
                Assert.True(walk.TryGet(key, out bool got));
                Assert.Equal(bit, got);
            }

            walk.End();
        }
    }

    [Fact]
    public void The_stack_gives_back_keys_last_in_first_out_and_empties_with_the_walk()
    {
        var walk = new TermWalk().Begin();
        for (ulong k = 0; k < 1_000; k++) walk.Push(k * 3);
        Assert.Equal(1_000, walk.Pending);
        for (ulong k = 1_000; k > 0; k--) Assert.Equal((k - 1) * 3, walk.Pop());
        Assert.Equal(0, walk.Pending);

        walk.Push(1);
        walk.End();
        Assert.Equal(0, walk.Pending);
    }

    [Fact]
    public void A_walk_after_a_large_one_has_ended_starts_empty()
    {
        var walk = new TermWalk().Begin();
        for (ulong k = 0; k < 300_000; k++) walk.Add(k);
        walk.End();
        walk.Begin();
        for (ulong k = 0; k < 300_000; k += 1_000) Assert.True(walk.Add(k));
    }
}
#endif
