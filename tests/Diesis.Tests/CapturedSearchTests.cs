// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Numerics;
using System.Reflection;
using Xunit;
using static Diesis.Tests.TermArrays;

namespace Diesis.Tests;

/// <summary>
/// The search for a captured key asks the first node of a chain in place and leaves the rest of the
/// chain, a full array and a view that has to be built to methods of their own. Each way gives the
/// same node.
/// </summary>
public sealed class CapturedSearchTests
{
    private const BindingFlags Hidden = BindingFlags.Instance | BindingFlags.NonPublic | BindingFlags.Public;

    private static T Field<T>(ValueStore store, string name) => (T)typeof(ValueStore).GetField(name, Hidden)!.GetValue(store)!;

    private static uint[] Key(ValueStore store, int id, int count)
        => Field<uint[]>(store, "_captures").AsSpan((int)(store.Graph[id].Env & ~ValueStore.CaptureTag) + 1, count).ToArray();

    // Keys of one to twelve values until both arrays have grown more than once. Other closures lie
    // in the same chains. Every key is found again, wherever in its chain it lies.
    [Theory]
    [InlineData(1)]
    [InlineData(5)]
    [InlineData(12)]
    public void Every_key_is_found_again_after_both_arrays_have_grown(int width)
    {
        var store = new ValueStore();
        store.MkSort(LevelArena.Zero);
        int graphs = store.Graph.Length, pool = Field<uint[]>(store, "_captures").Length;
        int graphGrowths = 0, poolGrowths = 0;
        var known = new List<(uint Expr, uint Env, ulong Support, int Id, uint[] Values)>();
        for (int i = 0; graphGrowths < 2 || poolGrowths < 2; i++)
        {
            Assert.InRange(i, 0, 2_000_000);
            var values = new uint[width];
            for (int k = 0; k < width; k++) values[k] = store.MkNatSmall((ulong)(i * 7 + k));
            uint env = store.EnvFrame(values);
            env = store.EnvPush(env, values[0]);
            ulong support = ((1UL << width) - 1) << 1;
            uint expr = (uint)(i % 3 + 1);
            int before = Field<int>(store, "_lastClosure");
            Assert.Equal(0, store.FindOrAddCaptured(expr, env, support, create: false));
            Assert.Equal(before, Field<int>(store, "_lastClosure"));
            int id = store.FindOrAddCaptured(expr, env, support, create: true);
            Assert.Equal(before + Closures.Step, id);
            Assert.Equal(id, store.FindOrAddCaptured(expr, env, support, create: true));
            // The next name has the same values and is another node.
            Assert.Equal(0, store.FindOrAddCaptured(expr + 100, env, support, create: false));
            if (i % 4 == 0) store.FindOrAddClosureNoRecent(Nth(expr), env, ValueStore.EmptySub);
            known.Add((expr, env, support, id, values));
            if (store.Graph.Length != graphs) { graphs = store.Graph.Length; graphGrowths++; }
            int now = Field<uint[]>(store, "_captures").Length;
            if (now != pool) { pool = now; poolGrowths++; }
        }
        int behind = 0;
        int[] index = Field<int[]>(store, "_graphIndex");
        uint[] captures = Field<uint[]>(store, "_captures");
        foreach (var k in known)
        {
            Assert.Equal(k.Id, store.FindOrAddCaptured(k.Expr, k.Env, k.Support, create: false));
            Assert.Equal(k.Values, Key(store, k.Id, k.Values.Length));
            uint hash = captures[store.Graph[k.Id].Env & ~ValueStore.CaptureTag];
            if (index[hash & (uint)(index.Length - 1)] != k.Id) behind++;
        }
        Assert.True(behind > 100, $"only {behind} keys lie behind the first node of a chain");
    }

    // Three names under the same values whose hashes fall into one place of the index. Only the
    // name tells them apart, in the first node and behind it.
    [Fact]
    public void Names_that_share_a_chain_and_their_values_stay_apart()
    {
        var store = new ValueStore();
        store.MkSort(LevelArena.Zero);
        uint a = store.MkNatSmall(3), b = store.MkNatSmall(4), env = store.EnvPush(store.EnvFrame([b]), a);
        uint mask = (uint)Field<int[]>(store, "_graphIndex").Length - 1;
        uint Place(uint expr) => BitOperations.Crc32C(unchecked(expr * 0x9E3779B1u), a | (ulong)b << 32) & mask;
        var names = new List<uint> { 7 };
        for (uint expr = 8; names.Count < 4; expr++) if (Place(expr) == Place(7)) names.Add(expr);

        var nodes = new int[3];
        for (int i = 0; i < 3; i++)
        {
            Assert.Equal(0, store.FindOrAddCaptured(names[i], env, 0b11, create: false));
            nodes[i] = store.FindOrAddCaptured(names[i], env, 0b11, create: true);
            Assert.Equal(names[i], store.Graph[nodes[i]].Expr);
            Assert.Equal(i == 0 ? 0 : nodes[i - 1], store.Graph[nodes[i]].Previous);
        }
        for (int i = 0; i < 3; i++) Assert.Equal(nodes[i], store.FindOrAddCaptured(names[i], env, 0b11, create: true));
        Assert.Equal(0, store.FindOrAddCaptured(names[3], env, 0b11, create: false));
        Assert.Equal(nodes[2] + Closures.Step, store.FindOrAddCaptured(names[3], env, 0b11, create: true));
    }

    // The view may be the first, the second, one push above it, or none. The answer is the same.
    [Fact]
    public void The_state_of_the_view_does_not_matter()
    {
        var store = new ValueStore();
        store.MkSort(LevelArena.Zero);
        uint V(int i) => store.MkNatSmall((ulong)i);
        uint frame = store.EnvFrame([V(1), V(2), V(3)]);
        uint one = store.EnvPush(frame, V(4)), two = store.EnvPush(one, V(5)), far = frame;
        for (int i = 0; i < 40; i++) far = store.EnvPush(far, V(100 + i));
        uint deep = frame;
        for (int i = 0; i < 700; i++) deep = store.EnvPush(deep, V(1_000 + i));
        Action[] states = [() => { }, () => store.SyncFlatEnv(two), () => { store.SyncFlatEnv(two); store.SyncFlatEnv(far); },
            () => store.SyncFlatEnv(one), () => { store.SyncFlatEnv(far); store.SyncFlatEnv(one); }, () => store.SyncFlatEnv(far)];
        foreach ((uint env, ulong support, uint[] values) in new (uint, ulong, uint[])[]
        {
            (two, 0b10111, [V(5), V(4), V(1), V(3)]), (frame, 0b101, [V(1), V(3)]), (one, 0b1001, [V(4), V(3)]),
            (far, 1UL << 39 | 1UL << 40 | 1, [V(139), V(100), V(1)]), (deep, 1UL << 63 | 1, [V(1_699), V(1_636)]),
        })
        {
            int first = store.FindOrAddCaptured(9, env, support, create: true);
            Assert.Equal(values, Key(store, first, values.Length));
            foreach (Action state in states)
            {
                state();
                Assert.Equal(first, store.FindOrAddCaptured(9, env, support, create: true));
                state();
                Assert.Equal(first, store.FindOrAddCaptured(9, env, support, create: false));
            }
        }
        Assert.Equal(-1, store.FindOrAddCaptured(9, two, 1UL << 5, create: true));
        Assert.Equal(-1, store.FindOrAddCaptured(9, far, 1UL << 43, create: true));
    }
}
