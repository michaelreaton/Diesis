// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Numerics;
using Xunit;
using static Diesis.Tests.TermArrays;

namespace Diesis.Tests;

/// <summary>
/// A method that adds an entry makes room by leaving to its cold form, which starts it again.
/// Nothing may be added twice, lost or numbered differently on that way.
/// </summary>
public sealed class FullTablesTests
{
    private const int Kinds = 6;

    // One value by each constructor that starts again when something is full.
    private static uint Make(ValueStore store, int kind, uint head, uint i) => kind switch
    {
        0 => store.MkMVar(i + 2),
        1 => store.MkProj(new NameId(3), i, head),
        2 => store.MkForall(head, Nth(i), ValueStore.EmptyEnv, ValueStore.EmptySub, namesVariable: true),
        3 => store.GetOrCreateCanonicalLocal(i, head),
        4 => store.PutNewEvalConst(Nth(i), ValueStore.EmptySub, i + 5, levels: 1),
        _ => store.MkApp1(store.MkApp1(head, head), store.MkNatSmall(i + 1_000)),
    };

    // A store whose frame pool is full declines, and the caller takes the ordinary way.
    private static uint Frame(ValueStore store, ReadOnlySpan<uint> registers)
    {
        uint id = store.TryRegisterFrame(registers, reads: (1u << registers.Length) - 1);
        if (id != ValueStore.EmptyEnv) return id;
        uint[] words = registers.ToArray();
        Array.Reverse(words);
        return store.EnvFrame(words);
    }

    private static List<uint> Fill(ValueStore store, uint count)
    {
        var ids = new List<uint>();
        uint head = store.MkConstMono(new NameId(1)), open = store.MkMVar(1);
        uint root = store.EnvPush(ValueStore.EmptyEnv, head);
        store.EnvPush(root, head);    // The first child stands on its parent, all others in the index.
        uint grown = store.MkApp1(head, head);
        Span<uint> registers = stackalloc uint[5];
        for (uint i = 0; i < count; i++)
        {
            for (int kind = 0; kind < Kinds; kind++) ids.Add(Make(store, kind, head, i));
            // In place at the end of the pool, then as a copy, because the end has moved on.
            uint before = i % 40 == 0 ? store.MkApp1(head, ids[^1]) : grown;
            grown = store.MkApp1(before, i % 3 == 0 ? open : head);
            ids.Add(grown);
            ids.Add(store.MkApp1(before, ids[^2]));
            ids.Add(store.EnvPush(root, ids[^1]));
            registers.Fill(head);
            registers[(int)(i % 5)] = ids[^2];
            ids.Add(Frame(store, registers));
            ids.Add(Frame(store, registers[..1]));
            registers[(int)((i + 1) % 5)] = ids[^5];
            ids.Add(store.EnvFrame(registers));
        }
        return ids;
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void A_store_that_grows_numbers_everything_as_one_with_room(bool compaction)
    {
        var small = new ValueStore(initialCapacity: 2_048);
        var large = new ValueStore(initialCapacity: 1 << 18);
        foreach (uint count in (uint[])[1_500, 6_000, 3_000])
        {
            List<uint> ids = Fill(small, count);
            Assert.Equal(Fill(large, count), ids);
            int values = small.ValueCount, environments = small.EnvCount;
            Assert.Equal(large.ValueCount, values);
            Assert.Equal(large.EnvCount, environments);
            Assert.Equal(ids, Fill(small, count));
            Assert.Equal(values, small.ValueCount);
            Assert.Equal(environments, small.EnvCount);
            Assert.Equal(large.SpinePool.AsSpan(0, large.SpinePoolCount), small.SpinePool.AsSpan(0, small.SpinePoolCount));
            Assert.Equal(large.EnvPool.AsSpan(0, large.EnvPoolCount), small.EnvPool.AsSpan(0, small.EnvPoolCount));
            for (int i = ValNodes.Step; i < values * ValNodes.Step; i += ValNodes.Step)
            {
                ref readonly ValNode a = ref large.Nodes[i], b = ref small.Nodes[i];
                Assert.Equal((a.Meta, a.A, a.B, a.C, a.Memo.Type, a.Memo.DeltaOrDomain), (b.Meta, b.A, b.B, b.C, b.Memo.Type, b.Memo.DeltaOrDomain));
            }
            for (int i = EnvNodes.Step; i < large.NextEnv; i += EnvNodes.Step)
            {
                ref readonly EnvNode a = ref large.Envs[i], b = ref small.Envs[i];
                Assert.Equal((a.Meta, a.A, a.B, a.FirstChild), (b.Meta, b.A, b.B, b.FirstChild));
            }
            foreach (ValueStore store in (ValueStore[])[small, large])
            {
                if (compaction) store.ResetForCompaction();
                else store.ResetSession(maxRetainedValues: 4_096);
            }
        }
    }

    [Theory]
    [InlineData(0)]
    [InlineData(1)]
    [InlineData(2)]
    [InlineData(3)]
    [InlineData(4)]
    [InlineData(5)]
    public void A_full_store_refuses_a_new_value_and_still_finds_the_old_ones(int kind)
    {
        var store = new ValueStore(initialCapacity: 2_048, maxValues: 400);
        uint head = store.MkConstMono(new NameId(1));
        var known = new List<uint>();
        Assert.Throws<BudgetExceededException>(() =>
        {
            for (uint i = 0; i < 1_000; i++) known.Add(Make(store, kind, head, i));
        });
        Assert.Equal(400, store.ValueCount);
        Assert.NotEmpty(known);
        for (int i = 0; i < known.Count; i++) Assert.Equal(known[i], Make(store, kind, head, (uint)i));
        Assert.Throws<BudgetExceededException>(() => Make(store, kind, head, 2_000));
        Assert.Equal(400, store.ValueCount);
    }

    private static uint Environment(ValueStore store, int kind, uint root, uint value)
    {
        switch (kind)
        {
            case 0:
                return store.EnvPush(root, value);
            case 1:
                return store.EnvFrame([value, value]);
            case 2:
                return Frame(store, [value, value, value]);
            default:
                return store.EnvFrameSparse([2, value, 40, value]);
        }
    }

    // With one kind alone it is this kind that meets the end of the array.
    [Theory]
    [InlineData(0)]
    [InlineData(1)]
    [InlineData(2)]
    [InlineData(3)]
    public void Each_kind_of_environment_sees_the_end_of_the_array(int kind)
    {
        var small = new ValueStore(initialCapacity: 2_048);
        var large = new ValueStore(initialCapacity: 1 << 18);
        var ids = new List<uint>();
        uint[] roots = new uint[2];
        foreach (ValueStore store in (ValueStore[])[small, large])
            for (uint i = 0; i < 9; i++) roots[store == small ? 0 : 1] = store.EnvPush(roots[store == small ? 0 : 1], store.MkNatSmall(i + 1));
        for (uint i = 0; i < 40_000; i++)
        {
            uint value = small.MkNatSmall(i + 1_000);
            Assert.Equal(value, large.MkNatSmall(i + 1_000));
            ids.Add(Environment(small, kind, roots[0], value));
            Assert.Equal(ids[^1], Environment(large, kind, roots[1], value));
            Assert.True(small.EnvCount <= small.Envs.Length);
        }
        uint index = kind == 3 ? 2u : 0;
        for (int i = 0; i < ids.Count; i++)
        {
            Assert.Equal(small.MkNatSmall((ulong)i + 1_000), small.EnvLookup(ids[i], index));
            Assert.Equal(ids[i], Environment(small, kind, roots[0], small.EnvLookup(ids[i], index)));
        }
        Assert.Equal(large.EnvCount, small.EnvCount);
    }

    // The view of the last environment has a fixed length, and doubles it when it is full.
    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void A_second_child_of_an_environment_with_a_full_view_extends_the_view(bool known)
    {
        for (int depth = 60; depth <= 132; depth++)
        {
            var store = new ValueStore();
            uint env = ValueStore.EmptyEnv;
            var values = new List<uint>();
            for (int i = 0; i < depth; i++)
            {
                values.Add(store.MkNatSmall((ulong)i + 1_000));
                env = store.EnvPush(env, values[^1]);
            }
            uint first = store.MkNatSmall(5_000), second = store.MkNatSmall(6_000);
            // The other view begins where the full one ends.
            uint other = ValueStore.EmptyEnv;
            for (int i = 0; i < 5; i++) other = store.EnvPush(other, store.MkNatSmall((ulong)i + 7_000));
            store.SyncFlatEnv(other);
            uint[] kept = store.FlatPushSpan.ToArray();
            Assert.Equal(5, kept.Length);
            store.EnvPush(env, first);
            uint child = known ? store.EnvPush(env, second) : 0;
            store.SyncFlatEnv(env);
            int before = store.EnvCount;
            uint again = store.EnvPush(env, second);
            Assert.Equal(known ? before : before + 1, store.EnvCount);
            if (known) Assert.Equal(child, again);
            values.Add(second);
            Assert.Equal(again, store.FlatEnvId);
            Assert.Equal(values.ToArray(), store.FlatPushSpan.ToArray());
            for (int i = 0; i <= depth; i++) Assert.Equal(values[depth - i], store.EnvLookup(again, (uint)i));
            store.SyncFlatEnv(other);
            Assert.Equal(kept, store.FlatPushSpan.ToArray());
        }
    }

    [Fact]
    public void The_largest_table_is_the_largest_power_of_two_an_array_can_have()
        => Assert.Equal(ValueStore.MaxTableSlots, 1 << BitOperations.Log2((uint)Array.MaxLength));
}
