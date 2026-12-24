// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

#if DIESIS_V5
using System;
using Xunit;

namespace Diesis.Tests;

public sealed class FrameProjectionTests
{
    [Fact]
    public void Pushes_and_dense_tails_intern_the_same_masked_frame_as_registers()
    {
        var store = new ValueStore();
        uint open = store.MkMVar(7);
        uint[] source = [store.MkNatSmall(11), store.MkNatSmall(12), open, store.MkNatSmall(13), store.MkNatSmall(14)];
        uint[] registers = (uint[])source.Clone();
        Array.Reverse(registers);
        for (int split = 0; split <= source.Length; split++)
        {
            uint env = store.EnvFrame(source.AsSpan(split));
            for (int i = split - 1; i >= 0; i--) env = store.EnvPush(env, source[i]);
            for (uint mask = 16; mask < 32; mask++)
            {
                uint[] expected = new uint[source.Length];
                for (int i = 0; i < expected.Length; i++)
                    if ((mask & (1u << i)) != 0) expected[i] = source[i];
                uint projected = store.TryProjectFrame(env, source.Length, mask);
                Assert.NotEqual(ValueStore.EmptyEnv, projected);
                int used = store.EnvPoolCount;
                Assert.Equal(projected, store.EnvFrame(expected));
                Assert.Equal(projected, store.TryRegisterFrame(registers, mask));
                Assert.Equal(used, store.EnvPoolCount);
                Assert.Equal((mask & 4) != 0, store.Envs[projected].IsOpen);
            }
        }
    }

    [Theory]
    [InlineData(1)]
    [InlineData(8)]
    [InlineData(9)]
    [InlineData(31)]
    [InlineData(32)]
    public void Register_frames_preserve_the_outermost_read_and_ignore_unused_locals(int length)
    {
        var store = new ValueStore();
        uint[] registers = new uint[length];
        Array.Fill(registers, store.MkMVar(3));
        registers[0] = store.MkNatSmall(73);
        uint frame = store.TryRegisterFrame(registers, 1u << (length - 1));
        Assert.NotEqual(ValueStore.EmptyEnv, frame);
        Assert.False(store.Envs[frame].IsOpen);
        Assert.Equal(registers[0], store.EnvLookup(frame, (uint)length - 1));
        for (uint i = 0; i < length - 1; i++)
            Assert.Equal(ValueStore.DummyVal, store.EnvLookup(frame, i));
        uint[] expected = new uint[length];
        expected[^1] = registers[0];
        Assert.Equal(frame, store.EnvFrame(expected));
    }

    [Fact]
    public void Incomplete_projections_do_not_publish_a_partial_frame()
    {
        var store = new ValueStore();
        uint x = store.MkMVar(5);
        uint y = store.MkNatSmall(1);
        uint sparse = store.EnvPush(store.EnvFrameSparse([1u, y]), x);
        uint shortEnv = store.EnvPush(store.EnvFrame([y]), x);
        int before = store.EnvPoolCount;
        int count = store.EnvCount;
        Assert.Equal(ValueStore.EmptyEnv, store.TryProjectFrame(sparse, 3, 5));
        Assert.Equal(ValueStore.EmptyEnv, store.TryProjectFrame(shortEnv, 3, 7));
        Assert.Equal(count, store.EnvCount);
        Assert.Equal(before, store.EnvPoolCount);
        uint frame = store.TryRegisterFrame([y, x, x], 4);
        Assert.Equal(before + 3, store.EnvPoolCount);
        Assert.Equal(store.EnvFrame([0u, 0u, y]), frame);
        Assert.False(store.Envs[frame].IsOpen);
        Assert.Equal(y, store.EnvLookup(sparse, 2));
        Assert.Throws<TypeCheckException>(() => store.EnvLookup(sparse, 1));
    }

    [Fact]
    public void Full_pool_hits_do_not_grow_and_retries_after_growth_keep_their_ids()
    {
        var store = new ValueStore();
        uint x = store.MkNatSmall(1), y = store.MkNatSmall(2);
        uint frame = store.TryRegisterFrame([x, y], 3);
        uint[] pool = store.EnvPool;
        store.EnvFrame(new uint[pool.Length - store.EnvPoolCount - 2]);
        uint last = store.TryProjectFrame(frame, 2, 2);
        Assert.NotEqual(ValueStore.EmptyEnv, last);
        Assert.Equal(pool.Length, store.EnvPoolCount);
        Assert.Equal(ValueStore.EmptyEnv, store.TryRegisterFrame([x, y], 3));
        Assert.Equal(ValueStore.EmptyEnv, store.TryProjectFrame(frame, 2, 2));
        Assert.Equal(frame, store.EnvFrame([y, x]));
        Assert.Same(pool, store.EnvPool);
        uint fresh = store.EnvFrame([x, y]);
        Assert.NotSame(pool, store.EnvPool);
        Assert.Equal(fresh, store.TryRegisterFrame([y, x], 3));
        Assert.Equal(last, store.TryProjectFrame(frame, 2, 2));
        Assert.Equal(x, store.EnvLookup(last, 1));
    }
}
#endif
