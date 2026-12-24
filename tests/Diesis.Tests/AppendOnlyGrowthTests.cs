// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

#if DIESIS_V5
using System;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// The V5 store grows its append-only pools without zeroing the new tail, and the arena copies
/// its loaded blocks into an uninitialised array. These tests fill memory with garbage first,
/// so that a slot read before it is written would show up as a wrong answer.
/// </summary>
public sealed class AppendOnlyGrowthTests
{
    private static void DirtyHeap(int bytes)
    {
        for (int round = 0; round < 2; round++)
        {
            byte[] garbage = GC.AllocateUninitializedArray<byte>(bytes, pinned: round == 1);
            Array.Fill(garbage, (byte)0xA5);
            garbage = null!;
            GC.Collect();
            GC.WaitForPendingFinalizers();
        }
    }

    [Fact]
    public void Values_memos_and_environments_survive_growth_and_start_empty()
    {
        DirtyHeap(8 << 20);
        var store = new ValueStore();
        const int count = 40_000;
        uint[] values = new uint[count];
        uint[] envs = new uint[count];
        uint env = ValueStore.EmptyEnv;
        for (int i = 0; i < count; i++)
        {
            values[i] = store.MkNatSmall((ulong)i + 1_000_000);
            ref ValMemo memo = ref store.Memos[values[i]];
            Assert.Equal(0u, memo.WhnfPlus1);
            Assert.Equal(0u, memo.WhnfCorePlus1);
            Assert.Equal(0u, memo.TypePlus1);
            Assert.Equal(0u, memo.DeltaOrDomain);
            memo.WhnfPlus1 = values[i] + 1;
            env = store.EnvPush(env, values[i]);
            envs[i] = env;
            if (i % 7 == 0)
                Assert.Equal(store.EnvFrame([values[i], values[i / 2]]), store.EnvFrame([values[i], values[i / 2]]));
        }

        Assert.True(store.Nodes.Length > 2_048);
        Assert.True(store.Envs.Length > 2_048);
        for (int i = 0; i < count; i++)
        {
            Assert.Equal(values[i], store.MkNatSmall((ulong)i + 1_000_000));
            Assert.Equal(values[i] + 1, store.Memos[values[i]].WhnfPlus1);
            Assert.Equal(envs[i], store.EnvPush(i == 0 ? ValueStore.EmptyEnv : envs[i - 1], values[i]));
            if (i % 1_000 == 0 && i + 40 < count)
                Assert.Equal(values[i], store.EnvLookup(envs[i + 40], 40));
        }
    }

    [Fact]
    public void Slots_reused_after_a_session_reset_do_not_inherit_old_memos()
    {
        DirtyHeap(8 << 20);
        var store = new ValueStore();
        for (int round = 0; round < 3; round++)
        {
            int count = 20_000 * (round + 1);
            for (int i = 0; i < count; i++)
            {
                uint v = store.MkNatSmall((ulong)(round * 1_000_000 + i));
                ref ValMemo memo = ref store.Memos[v];
                Assert.Equal(default(ValMemo), memo);
                memo.TypePlus1 = 0xFFFF_FFFFu;
                memo.DeltaOrDomain = 1;
            }
            store.ResetSession(maxRetainedValues: 4_096);
        }
    }

    [Fact]
    public void Closures_keep_their_keys_and_chains_across_graph_growth()
    {
        DirtyHeap(8 << 20);
        var store = new ValueStore();
        const int count = 30_000;
        int[] ids = new int[count];
        for (int i = 0; i < count; i++)
        {
            var expr = new ExprId((uint)(i % 997));
            uint env = (uint)(i / 997 + 1);
            Assert.Equal(0, store.FindClosure(expr, env, 0, out uint bucket));
            ids[i] = store.AddClosure(expr, env, 0, bucket);
            ref readonly var node = ref store.Graph[ids[i]];
            Assert.Equal(0u, node.ValuePlusOne);
            Assert.Equal(0u, node.CheckedType);
        }

        Assert.True(store.Graph.Length > count);
        for (int i = 0; i < count; i++)
        {
            var expr = new ExprId((uint)(i % 997));
            uint env = (uint)(i / 997 + 1);
            Assert.Equal(ids[i], store.FindClosure(expr, env, 0, out _));
        }
    }

    [Theory]
    [InlineData(1)]
    [InlineData(4_096)]
    [InlineData((1 << 22) + 3)]
    public void Uninitialised_large_arrays_are_exactly_as_long_as_asked(int length)
    {
        DirtyHeap(32 << 20);
        uint[] array = LargePages.AllocateUninitialized<uint>(length);
        Assert.Equal(length, array.Length);
        Array.Fill(array, 7u);
        Assert.True(Array.TrueForAll(array, v => v == 7u));
    }

    [Fact]
    public void Compacted_blocks_hold_every_loaded_node_over_a_dirty_pinned_heap()
    {
        // Large enough for the pinned path: 300,000 nodes of 20 bytes.
        DirtyHeap(32 << 20);
        var a = new ExprArena(new LevelArena(), blockShift: 12);
        a.BeginBulkLoad();
        const int count = 300_000;
        for (int i = 0; i < count; i++) a.BVar((uint)(i % 4_093));
        a.EndBulkLoad();
        Assert.True(a.CompactLoadedBlocks());
        for (uint i = 0; i < count; i++)
        {
            var id = new ExprId(i);
            Assert.Equal(ExprKind.BVar, a.Kind(id));
            Assert.Equal(i % 4_093, a.BVarIndex(id));
        }
    }
}
#endif
