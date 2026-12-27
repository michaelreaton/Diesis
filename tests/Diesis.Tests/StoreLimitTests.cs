// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

#if DIESIS_V5
using System;
using System.Collections.Generic;
using System.Reflection;
using Xunit;
using static Diesis.Tests.TermArrays;

namespace Diesis.Tests;

/// <summary>
/// One number stands for several questions about room: whether an array, and the table that finds its entries again,
/// can take one more. A number that is too low only costs a look at the slow road. One that is too high would let the
/// store write past an array, so none may ever be.
/// </summary>
public sealed class StoreLimitTests
{
    private const BindingFlags Hidden = BindingFlags.Instance | BindingFlags.NonPublic | BindingFlags.Public;

    private static T Field<T>(ValueStore store, string name) => (T)typeof(ValueStore).GetField(name, Hidden)!.GetValue(store)!;

    // How many more entries a table takes before it has to grow, written out from what the table says of itself.
    private static long RoomOf(ValueStore store, string table, string count)
    {
        int places = Field<Array>(store, table).Length;
        return (places < ValueStore.MaxTableSlots ? places / 2 - 1 : places - 1) - Field<int>(store, count);
    }

    private static void HoldsNoLimitTooHigh(ValueStore store)
    {
        int next = store.NextEnv, envs = store.EnvUnits.Length;
        Assert.True(Field<int>(store, "_envLimit") <= envs);
        foreach ((string limit, string table, string count) in new[]
        {
            ("_pushLimit", "_pushSlots", "_pushCount"), ("_frameLimit", "_envFrameSlots", "_envFrameCount"),
        })
        {
            int last = Field<int>(store, limit);
            Assert.True(last <= envs, limit);
            long left = last <= next ? 0 : (last - next + EnvNodes.Step - 1) / EnvNodes.Step;
            Assert.True(left == 0 || left <= RoomOf(store, table, count), $"{limit}: {left} more, room for {RoomOf(store, table, count)}");
        }
        foreach ((string most, string table, string count) in new[]
        {
            ("_polyMost", "_constPolySlots", "_constPolyCount"), ("_localMost", "_canonLocalSlots", "_canonLocalCount"),
        })
            Assert.True(Field<int>(store, most) - Field<int>(store, count) <= RoomOf(store, table, count), most);
        Assert.True(Field<int>(store, "_spineLimit") <= store.SpinePool.Length - 8);
        Assert.True(Field<int>(store, "_closureLimit") < store.ClosureUnits.Length);
        Assert.True(Field<int>(store, "_captureLimit") < Field<uint[]>(store, "_captures").Length);
    }

    [Theory]
    [InlineData(1, 0)]
    [InlineData(2, 6)]
    [InlineData(3, 1)]
    [InlineData(4, 90)]
    public void No_limit_is_ever_too_high(int seed, int framesIn100)
    {
        var random = new Random(seed);
        ValueStore store = new(initialCapacity: 2048), other = new(initialCapacity: 2048);
        for (int round = 0; round < 12; round++)
        {
            var envs = new List<uint> { ValueStore.EmptyEnv };
            var known = new Dictionary<(uint, uint), uint>();
            int steps = random.Next(40, 9_000);
            for (int step = 0; step < steps; step++)
            {
                uint value = store.MkNatSmall((ulong)random.Next(1, 3_000));
                if (random.Next(100) < framesIn100)
                {
                    var frame = new uint[random.Next(1, 12)];
                    foreach (ref uint slot in frame.AsSpan()) slot = store.MkNatSmall((ulong)random.Next(1, 3_000));
                    uint made = store.EnvFrame(frame);
                    for (uint i = 0; i < frame.Length; i++) Assert.Equal(frame[i], store.EnvLookup(made, i));
                    envs.Add(made);
                }
                else
                {
                    uint parent = envs[random.Next(Math.Max(0, envs.Count - 40), envs.Count)];
                    uint made = store.EnvPush(parent, value);
                    Assert.Equal((parent, value), (store.Envs[made].A, store.Envs[made].B));
                    if (known.TryGetValue((parent, value), out uint before)) Assert.Equal(before, made);
                    else known.Add((parent, value), made);
                    if (random.Next(3) == 0) envs.Add(made);
                }
                store.MkApp(value, [value, value, value]);
                store.MkConst(new NameId(random.Next(1, 4_000)), (uint)random.Next(1, 6));
                store.GetOrCreateCanonicalLocal((uint)random.Next(1, 4_000), value);
                if (step % 13 == 0) HoldsNoLimitTooHigh(store);
            }
            HoldsNoLimitTooHigh(store);
            switch (round % 4)
            {
                case 0: store.ResetSession(1 << 20); break;
                case 1: store.ResetForCompaction(); break;
                case 2: store.ResetSession(1); break;
                default:
                    store.Exchange(other);
                    HoldsNoLimitTooHigh(other);
                    store.ResetSession(random.Next(1, 20_000), keepLevels: true);
                    break;
            }
            HoldsNoLimitTooHigh(store);
        }
    }

    [Fact]
    public void A_frame_is_open_if_one_of_its_values_is()
    {
        var store = new ValueStore();
        uint closed = store.MkNatSmall(5), open = store.GetOrCreateCanonicalLocal(3, store.MkSort(LevelArena.Zero));
        Assert.True(store.Nodes[open].IsOpen);
        for (int length = 1; length <= 21; length++)
        {
            var frame = new uint[length];
            Array.Fill(frame, closed);
            Assert.False(store.Envs[store.EnvFrame(frame)].IsOpen);
            for (int at = 0; at < length; at++)
            {
                frame[at] = open;
                Assert.True(store.Envs[store.EnvFrame(frame)].IsOpen);
                frame[at] = closed;
            }
        }
    }
}
#endif
