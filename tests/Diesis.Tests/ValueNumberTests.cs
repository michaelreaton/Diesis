// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Reflection;
using System.Runtime.CompilerServices;

using Xunit;
using static Diesis.Tests.TermArrays;

namespace Diesis.Tests;

/// <summary>
/// The numbers of values count in steps, so that an address needs no shift. One number names one value,
/// a store is full after as many values as before, and nothing written beside a number can be taken for one.
/// </summary>
public sealed class ValueNumberTests
{
    private static int SizeOfOne<T>(T[] array) => array.Length == 0 ? 0 : Unsafe.SizeOf<T>();

    [Fact]
    public void A_step_is_one_record()
    {
        var store = new ValueStore();
        Assert.Equal(Unsafe.SizeOf<ValNode>(), ValNodes.Step * SizeOfOne(store.NodeUnits));
        Assert.Equal(1, store.ValueCount);
        uint before = ValueStore.DummyVal;
        for (uint i = 0; i < 100; i++)
        {
            uint value = store.MkNatSmall(1_000 + i);
            Assert.Equal(before + ValNodes.Step, value);
            Assert.Equal((int)i + 2, store.ValueCount);
            before = value;
        }
        Assert.True(Unsafe.AreSame(ref store.Nodes[before], ref ValNodes.At(ref store.NodeUnits[0], (nuint)before)));
        Assert.True(Unsafe.AreSame(ref store.Nodes[before], ref ValNodes.At(ref store.NodeUnits[0], (nint)before)));
        Assert.True(Unsafe.AreSame(ref store.Nodes[before - ValNodes.Step], ref Unsafe.Subtract(ref store.Nodes[before], 1)));
        Assert.True(Unsafe.AreSame(ref store.Nodes[before], ref store.Nodes[(int)before]));
        Assert.True(Unsafe.AreSame(ref store.Nodes[before].Memo, ref store.Memos[before]));
        Assert.True(Unsafe.AreSame(ref store.Nodes[before].Memo, ref store.Memos[(int)before]));
    }

    [Fact]
    public void The_last_number_of_the_largest_store_leaves_the_highest_bit_free()
    {
        long end = (long)ValueStore.DefaultMaxValues * ValNodes.Step;
        Assert.InRange(ValueStore.DefaultMaxValues, (1 << 29) - 16, 1 << 29);
        Assert.True(end <= Array.MaxLength, "the array of the values cannot be that long");
        // A closure marks a captured value by the highest bit, and keeps a value plus one or two.
        Assert.True(end + 2 < 0x8000_0000L);
    }

    // The store says it is full without a look at its arrays, so the real limit needs no memory here.
    [Fact]
    public void At_the_real_limit_a_new_value_is_refused_and_nothing_changes()
    {
        var store = new ValueStore();
        uint known = store.MkNatSmall(77), type = store.MkConstMono(new NameId(5));
        Array units = store.NodeUnits;
        store.NextValue = ValueStore.DefaultMaxValues * ValNodes.Step;
        Assert.Throws<BudgetExceededException>(() => store.MkNatSmall(78));
        Assert.Throws<BudgetExceededException>(() => store.MkApp(type, [known]));
        Assert.Throws<BudgetExceededException>(() => store.MkConstMono(new NameId(6)));
        Assert.Throws<BudgetExceededException>(() => store.GetOrCreateCanonicalLocal(1, type));
        Assert.Equal(ValueStore.DefaultMaxValues, store.ValueCount);
        Assert.Same(units, store.NodeUnits);
        Assert.Equal(known, store.MkNatSmall(77));
    }

    private static uint Make(ValueStore store, int i, uint a, uint b) => (i % 7) switch
    {
        0 => store.MkNatSmall(1_000_000UL + (ulong)i),
        1 => store.MkMVar((uint)i),
        2 => store.MkConstMono(new NameId(i + 10)),
        3 => store.MkApp(store.MkConstMono(new NameId(3)), [a, b, store.MkNatSmall(5)]),
        4 => store.MkForallConst(a, b),
        5 => store.GetOrCreateCanonicalLocal((uint)i, a),
        _ => store.MkProj(new NameId(4), (uint)i, b),
    };

    // One value more than an array that doubles holds, one less, and one in the middle of a growth.
    [Theory]
    [InlineData(2_047)]
    [InlineData(2_049)]
    [InlineData(5_000)]
    [InlineData(8_191)]
    [InlineData(8_193)]
    public void A_store_takes_exactly_its_limit_and_mixes_no_two_values(int limit)
    {
        var store = new ValueStore(initialCapacity: 2_048, maxValues: limit);
        store.MkConstMono(new NameId(3));
        store.MkNatSmall(5);
        var ids = new uint[limit - 3];
        var nodes = new (uint Meta, uint A, uint B, uint C)[ids.Length];
        for (int i = 0; i < ids.Length; i++)
        {
            uint a = i < 2 ? store.MkNatSmall(5) : ids[i - 1], b = i < 2 ? a : ids[i / 2];
            int before = store.ValueCount;
            ids[i] = Make(store, i, a, b);
            Assert.Equal(before + 1, store.ValueCount);
            store.Memos[ids[i]].Whnf = ids[i];
            ValNode node = store.Nodes[ids[i]];
            nodes[i] = (node.Meta, node.A, node.B, node.C);
        }
        Assert.Equal(limit, store.ValueCount);
        Assert.Equal(Math.Max(limit, 2_048), store.Nodes.Length);

        for (int kind = 0; kind < 7; kind++)
        {
            int fresh = 700_000 + kind;
            Assert.Throws<BudgetExceededException>(() => Make(store, fresh, ids[^1], ids[^2]));
            Assert.Equal(limit, store.ValueCount);
        }
        for (int i = 0; i < ids.Length; i++)
        {
            Assert.Equal((uint)(i + 3) * ValNodes.Step, ids[i]);
            ValNode node = store.Nodes[ids[i]];
            Assert.Equal(nodes[i], (node.Meta, node.A, node.B, node.C));
            Assert.Equal(ids[i], store.Memos[ids[i]].Whnf);
            Assert.Equal(ids[i], Make(store, i, i < 2 ? store.MkNatSmall(5) : ids[i - 1], i < 2 ? store.MkNatSmall(5) : ids[i / 2]));
        }
    }

    // A value is made in many places, one for each number of arguments. Each gives the next number and moves on by one record.
    [Fact]
    public void Every_way_to_make_a_value_takes_one_step()
    {
        var store = new ValueStore(initialCapacity: 65_536);
        uint next = ValNodes.Step;
        uint Fresh(uint value, string way)
        {
            Assert.True(next == value, $"{way}: {value}, not {next}");
            next += ValNodes.Step;
            Assert.True(next == (uint)store.NextValue, $"{way} goes on at {store.NextValue}, not {next}");
            return value;
        }

        uint head = Fresh(store.MkConstMono(new NameId(1)), "a constant");
        uint type = Fresh(store.MkSort(LevelArena.Zero), "a sort");
        uint list = store.InternLevelList([LevelArena.Zero]);
        Fresh(store.MkConst(new NameId(2), list), "a constant with levels");
        var args = new uint[12];
        for (int i = 0; i < args.Length; i++) args[i] = Fresh(store.MkNatSmall((ulong)i), "a small number");
        Fresh(store.MkNatSmall(1UL << 40), "a large number");
        Fresh(store.MkLiteral(LiteralValue.OfString("text")), "a text");
        uint open = Fresh(store.MkMVar(3), "a metavariable");
        for (int count = 1; count <= args.Length; count++)
        {
            args[0] = Fresh(store.MkNatSmall(100UL + (ulong)count), "a small number");
            Fresh(store.ConstantApplication(head, args.AsSpan(0, count)), $"a constant with {count} arguments");
            args[0] = open;
            Fresh(store.MkApp(head, args.AsSpan(0, count)), $"an open application to {count}");
        }
        for (int count = 1; count <= 6; count++)
        {
            uint part = Fresh(store.MkApp(head, [args[3], args[2], args[1], args[4 + count]]), "a part");
            Fresh(store.MkApp(part, args.AsSpan(1, count)), $"{count} more arguments");
            Fresh(store.MkApp1(part, args[4 + count]), "one more argument");
        }
        Fresh(store.MkLam(Nth(7), ValueStore.EmptyEnv, ValueStore.EmptySub, namesVariable: true), "a function");
        Fresh(store.MkForall(type, Nth(7), ValueStore.EmptyEnv, ValueStore.EmptySub, namesVariable: true), "a product");
        Fresh(store.MkForallLam(type, Nth(7), ValueStore.EmptyEnv, ValueStore.EmptySub, namesVariable: true), "a product of a function");
        Fresh(store.MkForallConst(type, head), "an arrow");
        Fresh(store.MkProj(new NameId(4), 1, open), "a projection");
        Fresh(store.GetOrCreateCanonicalLocal(5, type), "a local");
        Fresh(store.GetOrCreateLooseBVar(5), "a loose variable");
        Fresh(store.GetOrCreateExternalFVar(5, type), "an external variable");
        Assert.Equal(next / ValNodes.Step, (uint)store.ValueCount);
    }

    // The type stands beside the kind of a local. 0x4000_0000 is a number that a large store gives.
    [Fact]
    public void A_local_of_a_type_is_no_loose_variable_and_no_external_one()
    {
        var store = new ValueStore();
        uint last = (uint)(ValueStore.DefaultMaxValues - 1) * ValNodes.Step;
        Assert.Equal(0u, ValueStore.LooseTag & ValueStore.ExternalTag);
        foreach (uint tag in new[] { ValueStore.LooseTag, ValueStore.ExternalTag })
            Assert.True(tag > last || tag % ValNodes.Step != 0, $"{tag:x} is the number of a value");

        for (int bit = 0; bit < 32; bit++)
        {
            uint type = 1u << bit;
            if (type > last || type % ValNodes.Step != 0) continue;
            uint typed = store.GetOrCreateCanonicalLocal(7, type), loose = store.GetOrCreateLooseBVar(7), external = store.GetOrCreateExternalFVar(7, type);
            Assert.NotEqual(typed, loose);
            Assert.NotEqual(typed, external);
            Assert.NotEqual(loose, external);
            Assert.Equal((type, ValueStore.DummyVal, type), (store.Nodes[typed].B, store.Nodes[loose].B, store.Nodes[external].B));
            Assert.Equal(typed, store.GetOrCreateCanonicalLocal(7, type));
            Assert.Equal(external, store.GetOrCreateExternalFVar(7, type));
        }
    }

    // What is known of a type has a place for each value and question while the table is large enough.
    [Fact]
    public void Facts_of_neighbours_have_places_of_their_own()
    {
        var store = new ValueStore();
        const uint values = 8_000;
        for (uint i = 1; i < values; i++)
            for (byte kind = 0; kind < 2; kind++) store.PutTypeFact(i * ValNodes.Step, kind, (i + kind) % 3 == 0);
        for (uint i = 1; i < values; i++)
            for (byte kind = 0; kind < 2; kind++)
            {
                Assert.True(store.TryGetTypeFact(i * ValNodes.Step, kind, out bool holds));
                Assert.Equal((i + kind) % 3 == 0, holds);
            }
    }

    // The table grows when half as many values are there as it has slots, not earlier and not later.
    [Fact]
    public void The_table_grows_by_the_count_of_values()
    {
        var store = new ValueStore(initialCapacity: 2_048);
        FieldInfo field = typeof(ValueStore).GetField("_valSlots", BindingFlags.Instance | BindingFlags.NonPublic)!;
        int Slots() => ((Array)field.GetValue(store)!).Length;
        Assert.Equal(4_096, Slots());
        Assert.Equal(2_048, store.Nodes.Length);
        while (store.ValueCount < 2_046) store.MkMVar((uint)store.ValueCount);
        Assert.Equal((4_096, 2_048), (Slots(), store.Nodes.Length));
        while (store.ValueCount < 2_100) store.MkMVar((uint)store.ValueCount);
        Assert.Equal((16_384, 8_192), (Slots(), store.Nodes.Length));
        while (store.ValueCount < 8_190) store.MkMVar((uint)store.ValueCount);
        Assert.Equal((16_384, 8_192), (Slots(), store.Nodes.Length));
        while (store.ValueCount < 8_300) store.MkMVar((uint)store.ValueCount);
        Assert.Equal((65_536, 32_768), (Slots(), store.Nodes.Length));
    }
}
