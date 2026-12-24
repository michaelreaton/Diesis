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
/// A captured key takes its values from the environment in blocks of eight. Each key is set
/// beside single lookups here, for every kind of environment and around every edge of a block.
/// </summary>
public sealed class Round35CaptureBlockTests
{
    private const BindingFlags Hidden = BindingFlags.Instance | BindingFlags.NonPublic | BindingFlags.Public;

    private static T Field<T>(ValueStore store, string name) => (T)typeof(ValueStore).GetField(name, Hidden)!.GetValue(store)!;

    // The values that a node was keyed by, as they lie in the pool.
    private static uint[] Key(ValueStore store, int id, int count)
    {
        ref readonly ValueStore.Closure node = ref store.Graph[id];
        Assert.Equal(ValueStore.CaptureTag, node.Sub);
        return Field<uint[]>(store, "_captures").AsSpan((int)(node.Env & ~ValueStore.CaptureTag) + 1, count).ToArray();
    }

    private static uint Environment(ValueStore store, int pushes, int framed, uint sparse, int seed)
    {
        uint env = ValueStore.EmptyEnv;
        if (sparse != 0)
        {
            var pairs = new List<uint>();
            for (uint m = sparse; m != 0; m &= m - 1)
            {
                pairs.Add((uint)BitOperations.TrailingZeroCount(m));
                pairs.Add(store.MkNatSmall((ulong)(seed + 5_000 + pairs.Count)));
            }
            env = store.EnvFrameSparse(pairs.ToArray());
        }
        else if (framed != 0)
        {
            var frame = new uint[framed];
            for (int i = 0; i < framed; i++) frame[i] = store.MkNatSmall((ulong)(seed + 1_000 + i));
            env = store.EnvFrame(frame);
        }
        for (int i = 0; i < pushes; i++) env = store.EnvPush(env, store.MkNatSmall((ulong)(seed + i)));
        return env;
    }

    // Any support gives exactly the values of single lookups, or a refusal if one is missing.
    private static void Check(ValueStore store, uint env, uint other, Random random, int rounds)
    {
        for (int round = 0; round < rounds; round++)
        {
            ulong support = (ulong)random.NextInt64() << 1 ^ (ulong)random.NextInt64();
            for (int thin = random.Next(5); thin > 0; thin--) support &= (ulong)random.NextInt64() << 1 ^ (ulong)random.NextInt64();
            support >>= random.Next(64);
            if (support == 0) support = 1UL << random.Next(64);
            var expected = new List<uint>();
            bool complete = true;
            for (ulong m = support; m != 0; m &= m - 1)
            {
                complete &= store.TryEnvLookup(env, (uint)BitOperations.TrailingZeroCount(m), out uint value);
                expected.Add(value);
            }
            // The view of the environment may be the first, the second or none.
            if (round % 3 != 0) store.SyncFlatEnv(other);
            int before = Field<int>(store, "_captureCount");
            int id = store.FindOrAddCaptured(77, env, support, create: true);
            // A block that ends at the outermost push begins in the buffer.
            if (store.FlatPushLen != 0) Assert.InRange(store.FlatTop - store.FlatPushLen + 1, 8, store.FlatPool.Length - 1);
            if (!complete)
            {
                Assert.Equal(-1, id);
                Assert.Equal(before, Field<int>(store, "_captureCount"));
                continue;
            }
            Assert.True(id > 0);
            Assert.Equal(expected, Key(store, id, expected.Count));
            Assert.Equal(id, store.FindOrAddCaptured(77, env, support, create: false));
            Assert.Equal(0, store.FindOrAddCaptured(78, env, support, create: false));
            var values = new uint[64];
            Assert.True(store.TryReadValues(env, support, ref values[0]));
            Assert.Equal(expected, values.AsSpan(0, expected.Count).ToArray());
        }
    }

    [Theory]
    [InlineData(1)]
    [InlineData(7)]
    [InlineData(8)]
    [InlineData(9)]
    [InlineData(31)]
    [InlineData(63)]
    [InlineData(64)]
    [InlineData(65)]
    [InlineData(200)]
    [InlineData(257)]
    public void Keys_hold_the_values_of_single_lookups(int pushes)
    {
        var random = new Random(pushes);
        foreach (int framed in (int[])[0, 1, 2, 7, 8, 9, 20, 64, 80])
        {
            var store = new ValueStore();
            store.MkSort(LevelArena.Zero);
            uint other = Environment(store, 3, 2, 0, 90_000);
            Check(store, Environment(store, pushes, framed, 0, 10_000), other, random, 60);
        }
    }

    [Theory]
    [InlineData(0x1u)]
    [InlineData(0x8000_0000u)]
    [InlineData(0x1000_0001u)]
    [InlineData(0x1FFF_FFFFu)]
    [InlineData(0xFFFF_FFFFu)]
    [InlineData(0x0A51_0C33u)]
    public void Sparse_frames_give_the_value_and_not_the_position(uint held)
    {
        var random = new Random((int)(held % 1000));
        foreach (int pushes in (int[])[0, 1, 5, 8, 31, 35, 63, 64])
        {
            var store = new ValueStore();
            store.MkSort(LevelArena.Zero);
            uint other = Environment(store, 3, 2, 0, 90_000);
            uint env = Environment(store, pushes, 0, held, 10_000);
            Check(store, env, other, random, 80);
            // Exactly the positions that the frame has, and one that it lacks.
            if (pushes > 32) continue;
            ulong all = (ulong)held << pushes;
            int id = store.FindOrAddCaptured(5, env, all, create: true);
            Assert.True(id > 0);
            ulong lacking = ~(ulong)held << pushes & (pushes == 0 ? uint.MaxValue : (1UL << (pushes + 32)) - 1);
            for (; lacking != 0; lacking &= lacking - 1)
                Assert.Equal(-1, store.FindOrAddCaptured(5, env, all | (lacking & (0 - lacking)), create: true));
        }
    }

    // A frame that ends with the pool has no whole block behind it.
    [Theory]
    [InlineData(0)]
    [InlineData(1)]
    [InlineData(8)]
    [InlineData(63)]
    [InlineData(64)]
    [InlineData(65)]
    public void A_frame_at_the_end_of_the_pool_is_read_within_the_pool(int spare)
    {
        var store = new ValueStore();
        store.MkSort(LevelArena.Zero);
        uint other = Environment(store, 3, 2, 0, 90_000);
        uint env = Environment(store, 4, 11, 0, 10_000);
        store.EnvPool = store.EnvPool.AsSpan(0, store.EnvPoolCount + spare).ToArray();
        Check(store, env, other, new Random(spare), 200);
    }

    // Both the graph and the pool of values grow many times, each time while a key is being
    // added. Every key is found again under its own id, also those that came before.
    [Fact]
    public void Growth_while_a_key_is_added_loses_no_key()
    {
        var store = new ValueStore();
        store.MkSort(LevelArena.Zero);
        int graph = store.Graph.Length, pool = Field<uint[]>(store, "_captures").Length;
        var envs = new List<(uint Env, ulong Support, int Id)>();
        uint env = Environment(store, 64, 0, 0, 100);
        var random = new Random(3);
        var ids = new HashSet<int>();
        while (store.Graph.Length <= graph * 4 || Field<uint[]>(store, "_captures").Length <= pool * 16)
        {
            env = store.EnvPush(env, store.MkNatSmall((ulong)(1_000 + envs.Count)));
            ulong support = 1 | (ulong)random.NextInt64();
            int id = store.FindOrAddCaptured(9, env, support, create: true);
            Assert.True(ids.Add(id));
            Assert.Equal(id, store.FindOrAddCaptured(9, env, support, create: false));
            envs.Add((env, support, id));
        }
        foreach (var (known, support, id) in envs)
            Assert.Equal(id, store.FindOrAddCaptured(9, known, support, create: false));
        // There is room for the largest key at any time.
        Assert.True(Field<uint[]>(store, "_captures").Length - Field<int>(store, "_captureCount") > 73);
        store.ResetSession();
        Assert.Equal(0, store.FindOrAddCaptured(9, Environment(store, 64, 0, 0, 100), ulong.MaxValue, create: false));
    }

    // What an earlier, longer request left behind the staged values belongs to no key.
    [Fact]
    public void Words_left_by_a_longer_request_do_not_count()
    {
        var store = new ValueStore();
        store.MkSort(LevelArena.Zero);
        uint one = Environment(store, 64, 0, 0, 100), two = Environment(store, 64, 0, 0, 500);
        for (int count = 1; count <= 63; count++)
        {
            ulong support = (1UL << count) - 1;
            int id = store.FindOrAddCaptured((uint)(1_000 + count), one, support, create: true);
            Assert.Equal(0, store.FindOrAddCaptured(3, two, ulong.MaxValue, create: false));
            Assert.Equal(id, store.FindOrAddCaptured((uint)(1_000 + count), one, support, create: false));
            Assert.Equal(0, store.FindOrAddCaptured(4, one, ulong.MaxValue, create: false));
            Assert.Equal(id, store.FindOrAddCaptured((uint)(1_000 + count), one, support, create: false));
            Assert.Equal(0, store.FindOrAddCaptured((uint)(1_000 + count), two, support, create: false));
        }
    }
}
#endif
