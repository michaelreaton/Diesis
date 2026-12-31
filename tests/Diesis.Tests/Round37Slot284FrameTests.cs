// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Numerics;
using System.Reflection;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// The frame of a trimmed or renamed environment is made from whole blocks. Each one is set
/// beside the frame that single lookups give, which has to be the same node.
/// </summary>
public sealed class Round37Slot284FrameTests
{
    private const BindingFlags Hidden = BindingFlags.Instance | BindingFlags.NonPublic | BindingFlags.Public;

    private static ValueStore Store()
    {
        var store = new ValueStore();
        store.MkSort(LevelArena.Zero);
        return store;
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
            for (int i = 0; i < framed; i++) frame[i] = Value(store, seed + 1_000 + i);
            env = store.EnvFrame(frame);
        }
        for (int i = 0; i < pushes; i++) env = store.EnvPush(env, Value(store, seed + i));
        return env;
    }

    // Every third value is open, so that frames of both kinds occur.
    private static uint Value(ValueStore store, int n)
        => n % 3 == 0 ? store.GetOrCreateLooseBVar((uint)n) : store.MkNatSmall((ulong)n);

    // The frame by single lookups, or null where a value is missing.
    private static uint? Plain(ValueStore store, uint env, ulong support, ulong places, bool wide)
    {
        int length = 64 - BitOperations.LeadingZeroCount(places), count = BitOperations.PopCount(places);
        var values = new List<uint>();
        for (ulong m = support; m != 0; m &= m - 1)
        {
            if (!store.TryEnvLookup(env, (uint)BitOperations.TrailingZeroCount(m), out uint value)) return null;
            values.Add(value);
        }
        if (2 * count >= length || (length <= 8 && !wide))
        {
            var words = new uint[length];
            int next = 0;
            for (int i = 0; i < length; i++) words[i] = (places >> i & 1) != 0 ? values[next++] : ValueStore.DummyVal;
            return store.EnvFrame(words);
        }
        var pairs = new List<uint>();
        for (ulong m = places; m != 0; m &= m - 1)
        {
            pairs.Add((uint)BitOperations.TrailingZeroCount(m));
            pairs.Add(values[pairs.Count / 2]);
        }
        return store.EnvFrameSparse(pairs.ToArray());
    }

    private static ulong Mask(Random random, int width)
    {
        ulong mask = (ulong)random.NextInt64() << 1 ^ (ulong)random.NextInt64();
        for (int thin = random.Next(5); thin > 0; thin--) mask &= (ulong)random.NextInt64() << 1 ^ (ulong)random.NextInt64();
        mask >>= 64 - width;
        return mask != 0 ? mask : 1UL << random.Next(width);
    }

    private static ulong OfSize(Random random, int count)
    {
        ulong mask = 0;
        while (BitOperations.PopCount(mask) != count) mask |= 1UL << random.Next(64);
        return mask;
    }

    private static int Check(ValueStore store, uint env, uint other, Random random, int rounds)
    {
        int made = 0;
        for (int round = 0; round < rounds; round++)
        {
            ulong support = Mask(random, 1 + random.Next(64));
            ulong places = round % 2 == 0 ? support : OfSize(random, BitOperations.PopCount(support));
            bool wide = random.Next(2) == 0;
            // Either one may come first. The second must find it.
            bool plainFirst = round % 4 < 2;
            uint? expected = plainFirst ? Plain(store, env, support, places, wide) : null;
            if (round % 3 != 0) store.SyncFlatEnv(other);
            int pool = store.EnvPoolCount;
            uint frame = store.TryFrame(env, support, places, wide);
            if (frame == ValueStore.EmptyEnv) Assert.Equal(pool, store.EnvPoolCount);
            if (!plainFirst) expected = Plain(store, env, support, places, wide);
            if (expected is null || places == 1)
            {
                Assert.Equal(ValueStore.EmptyEnv, frame);
                continue;
            }
            if (frame == ValueStore.EmptyEnv) continue;
            Assert.Equal(expected.Value, frame);
            made++;
            // The frame gives the value of each rank at its place, says whether it is
            // open, and has nothing anywhere else.
            bool open = false;
            ulong from = support;
            for (int i = 0; i < 64; i++)
            {
                bool read = (places >> i & 1) != 0;
                bool found = store.TryEnvLookup(frame, (uint)i, out uint value);
                if (!read)
                {
                    Assert.True(!found || value == ValueStore.DummyVal);
                    continue;
                }
                Assert.True(found);
                Assert.True(store.TryEnvLookup(env, (uint)BitOperations.TrailingZeroCount(from), out uint wanted));
                Assert.Equal(wanted, value);
                open |= store.Nodes[value].IsOpen;
                from &= from - 1;
            }
            Assert.Equal(open, store.Envs[frame].IsOpen);
        }
        return made;
    }

    [Theory]
    [InlineData(0)]
    [InlineData(1)]
    [InlineData(7)]
    [InlineData(8)]
    [InlineData(9)]
    [InlineData(31)]
    [InlineData(63)]
    [InlineData(64)]
    [InlineData(65)]
    [InlineData(200)]
    public void Frames_are_those_of_single_lookups(int pushes)
    {
        var random = new Random(pushes);
        foreach (int framed in (int[])[0, 2, 7, 8, 9, 20, 64, 80])
        {
            if (pushes + framed == 0) continue;
            ValueStore store = Store();
            uint other = Environment(store, 3, 2, 0, 90_000);
            int made = Check(store, Environment(store, pushes, framed, 0, 10_000), other, random, 150);
            if (pushes + framed > 60 && !BlocksMissing) Assert.True(made > 50);
        }
    }

    private static bool BlocksMissing => !System.Runtime.Intrinsics.X86.Avx2.IsSupported || !System.Runtime.Intrinsics.X86.Bmi2.X64.IsSupported;

    [Theory]
    [InlineData(0x3u)]
    [InlineData(0x8000_0001u)]
    [InlineData(0x1000_0001u)]
    [InlineData(0x1FFF_FFFFu)]
    [InlineData(0xFFFF_FFFFu)]
    [InlineData(0x0A51_0C33u)]
    public void Sparse_frames_are_read_by_position(uint held)
    {
        var random = new Random((int)(held % 1000));
        foreach (int pushes in (int[])[0, 1, 5, 8, 31, 35, 63, 64])
        {
            ValueStore store = Store();
            uint other = Environment(store, 3, 2, 0, 90_000);
            uint env = Environment(store, pushes, 0, held, 10_000);
            Check(store, env, other, random, 150);
            if (pushes > 32) continue;
            // All that the frame has, and with each one that it lacks.
            ulong all = (ulong)held << pushes;
            ulong places = OfSize(random, BitOperations.PopCount(all));
            uint frame = store.TryFrame(env, all, places, wide: false);
            if (frame != ValueStore.EmptyEnv) Assert.Equal(Plain(store, env, all, places, wide: false), frame);
            ulong lacking = ~(ulong)held << pushes & (pushes == 0 ? uint.MaxValue : (1UL << (pushes + 32)) - 1);
            for (; lacking != 0; lacking &= lacking - 1)
            {
                ulong more = all | (lacking & (0 - lacking));
                Assert.Equal(ValueStore.EmptyEnv, store.TryFrame(env, more, more, wide: false));
            }
        }
    }

    // A sparse frame is its own trimmed form only for the same places.
    [Fact]
    public void A_sparse_frame_stands_for_itself_only_at_its_own_places()
    {
        if (!ProcessorParts.FramesByBlocks) return;
        ValueStore store = Store();
        uint env = Environment(store, 0, 0, 0x0110_0801u, 10_000);
        Assert.Equal(env, store.TryFrame(env, 0x0110_0801, 0x0110_0801, wide: false));
        uint moved = store.TryFrame(env, 0x0110_0801, 0x0210_0801, wide: false);
        Assert.NotEqual(env, moved);
        Assert.Equal(Plain(store, env, 0x0110_0801, 0x0210_0801, wide: false), moved);
        // Its own places, asked for variables that it does not have.
        Assert.Equal(ValueStore.EmptyEnv, store.TryFrame(env, 0x0110_0802, 0x0110_0801, wide: false));
        uint fewer = store.TryFrame(env, 0x0110_0800, 0x0110_0800, wide: false);
        Assert.NotEqual(env, fewer);
        Assert.Equal(Plain(store, env, 0x0110_0800, 0x0110_0800, wide: false), fewer);
    }

    // The pool may have any room left, and may grow while a frame is entered.
    [Fact]
    public void Frames_survive_a_full_pool_and_the_growth_of_every_table()
    {
        if (!ProcessorParts.FramesByBlocks) return;
        ValueStore store = Store();
        uint env = Environment(store, 40, 30, 0, 10_000);
        var random = new Random(5);
        var known = new Dictionary<(uint, ulong, ulong), uint>();
        int pool = store.EnvPool.Length, nodes = store.Envs.Length;
        while (store.EnvPool.Length < pool * 8 || store.Envs.Length < nodes * 8 || known.Count < 3_000)
        {
            env = store.EnvPush(env, Value(store, 20_000 + known.Count));
            ulong support = Mask(random, 64) | 1UL << random.Next(64), places = OfSize(random, BitOperations.PopCount(support));
            uint frame = store.TryFrame(env, support, places, wide: false);
            uint? expected = Plain(store, env, support, places, wide: false);
            if (frame == ValueStore.EmptyEnv) continue;
            Assert.Equal(expected, frame);
            known[(env, support, places)] = frame;
        }
        foreach (((uint from, ulong support, ulong places), uint frame) in known)
            Assert.Equal(frame, Plain(store, from, support, places, wide: false));
    }

    // Two keys with one hash stay two frames. The checksum is linear, so a pair of words
    // that leaves it unchanged can be found by trying.
    [Fact]
    public void A_colliding_frame_is_not_taken_for_another()
    {
        if (!ProcessorParts.FramesByBlocks) return;
        ValueStore store = Store();
        var slots = (Array)typeof(ValueStore).GetField("_envFrameSlots", Hidden)!.GetValue(store)!;
        FieldInfo hash = slots.GetType().GetElementType()!.GetField("Hash", Hidden)!;
        uint a = Environment(store, 20, 0, 0, 10_000), b = Environment(store, 20, 0, 0, 40_000);
        foreach (ulong places in (ulong[])[0xFFF, 0x8_0101])
        {
            uint first = store.TryFrame(a, places, places, wide: false);
            Assert.NotEqual(ValueStore.EmptyEnv, first);
            uint before = store.EnvFrame([.. Words(store, a, places)]);
            // Every entered slot claims the hash that the second frame will have.
            ValueStore twin = Store();
            uint c = Environment(twin, 20, 0, 0, 10_000), d = Environment(twin, 20, 0, 0, 40_000);
            uint wanted = twin.TryFrame(d, places, places, wide: false);
            var twinSlots = (Array)typeof(ValueStore).GetField("_envFrameSlots", Hidden)!.GetValue(twin)!;
            uint claim = 0; int at = -1;
            for (int i = 0; i < twinSlots.Length; i++)
                if ((uint)twinSlots.GetType().GetElementType()!.GetField("Id", Hidden)!.GetValue(twinSlots.GetValue(i))! == wanted)
                    (claim, at) = ((uint)hash.GetValue(twinSlots.GetValue(i))!, i);
            Assert.True(at >= 0);
            for (int i = 0; i < slots.Length; i++)
            {
                object slot = slots.GetValue(i)!;
                if ((uint)slot.GetType().GetField("Id", Hidden)!.GetValue(slot)! != first) continue;
                hash.SetValue(slot, claim);
                slots.SetValue(Activator.CreateInstance(slot.GetType()), i);
                slots.SetValue(slot, at);
            }
            uint second = store.TryFrame(b, places, places, wide: false);
            Assert.NotEqual(ValueStore.EmptyEnv, second);
            Assert.NotEqual(first, second);
            for (ulong m = places; m != 0; m &= m - 1)
            {
                uint i = (uint)BitOperations.TrailingZeroCount(m);
                Assert.Equal(store.EnvLookup(b, i), store.EnvLookup(second, i));
                Assert.Equal(store.EnvLookup(a, i), store.EnvLookup(first, i));
            }
            Assert.NotEqual(ValueStore.EmptyEnv, before);
            Assert.NotEqual(c, d);
        }
    }

    private static IEnumerable<uint> Words(ValueStore store, uint env, ulong places)
    {
        for (int i = 0; i < 64 - BitOperations.LeadingZeroCount(places); i++)
            yield return (places >> i & 1) != 0 ? store.EnvLookup(env, (uint)i) : ValueStore.DummyVal;
    }
}
