// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

#if DIESIS_V5
using System;
using System.Collections.Generic;
using System.Linq;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// The flat environment views are caches over the environment graph. These tests
/// interleave every reader, so views are traded, extended, popped and rebuilt, and
/// compare each answer with a plain list of the bindings.
/// </summary>
public sealed class Round29EnvironmentViewTests
{
    private const uint Missing = uint.MaxValue;

    private sealed class Model
    {
        public ValueStore Store { get; } = new(cacheShift: 3);
        public List<uint> Envs { get; } = [];
        // Index zero is the innermost binding. Missing marks an absent position.
        public List<uint[]> Bindings { get; } = [];
        public uint[] Values { get; } = new uint[6];

        public Model()
        {
            Store.MkSort(LevelArena.Zero);
            for (int i = 0; i < Values.Length; i++) Values[i] = Store.MkNatSmall((ulong)(100 + i));
            Add(ValueStore.EmptyEnv, []);
        }

        private void Add(uint env, uint[] bindings)
        {
            int known = Envs.IndexOf(env);
            if (known >= 0)
            {
                // Interning may only return an environment with the same content.
                Assert.Equal(Bindings[known], bindings);
                return;
            }
            Envs.Add(env);
            Bindings.Add(bindings);
        }

        public void Push(int parent, uint value)
            => Add(Store.EnvPush(Envs[parent], value), [value, .. Bindings[parent]]);

        public void Frame(uint[] values) => Add(Store.EnvFrame(values), values);

        public void Sparse(uint[] positions, uint[] values)
        {
            var pairs = new uint[positions.Length * 2];
            var bindings = new uint[positions[^1] + 1];
            Array.Fill(bindings, Missing);
            for (int i = 0; i < positions.Length; i++)
            {
                pairs[2 * i] = positions[i];
                pairs[2 * i + 1] = values[i];
                bindings[positions[i]] = values[i];
            }
            Add(Store.EnvFrameSparse(pairs), bindings);
        }

        public uint Expected(int env, int index)
            => index < Bindings[env].Length ? Bindings[env][index] : Missing;

        public void Check(Random random, int env)
        {
            uint id = Envs[env];
            int length = Bindings[env].Length;
            uint first = (uint)random.Next(length + 2);
            uint last = first + 1 + (uint)random.Next(3);
            uint a = Expected(env, (int)first);
            uint b = Expected(env, (int)last);
            switch (random.Next(7))
            {
                case 0:
                    Assert.Equal(a != Missing, Store.TryEnvLookup(id, first, out uint found));
                    if (a != Missing) Assert.Equal(a, found);
                    break;
                case 1:
                    Assert.Equal(a == Missing ? -1L : a, Store.TryEnvLookupPacked(id, first));
                    break;
                case 2:
                    bool both = a != Missing && b != Missing;
                    Assert.Equal(both, Store.TryEnvLookup2(id, first, last, out uint v0, out uint v1));
                    if (both) Assert.Equal((a, b), (v0, v1));
                    break;
                case 3:
                    Assert.Equal(a == Missing || b == Missing ? -1L : ((long)b << 32) | a,
                        Store.TryEnvLookup2Packed(id, first, last));
                    break;
                case 4:
                    if (a != Missing) Assert.Equal(a, Store.EnvLookup(id, first));
                    else Assert.Throws<TypeCheckException>(() => Store.EnvLookup(id, first));
                    break;
                case 5:
                    // Only push environments are ever synchronized.
                    if (Store.Envs[id].IsFrame) break;
                    Store.SyncFlatEnv(id);
                    for (int i = 0; i < Store.FlatPushLen; i++)
                        Assert.Equal(Bindings[env][i], Store.FlatPool[Store.FlatTop - i]);
                    Assert.True(Store.FlatPushLen + Store.FlatBaseLen <= length || Store.FlatBaseLen == 0);
                    for (int i = 0; i < Store.FlatBaseLen; i++)
                        Assert.Equal(Bindings[env][Store.FlatPushLen + i], Store.EnvPool[Store.FlatBaseStart + i]);
                    break;
                default:
                    CheckAgreement(random, env);
                    break;
            }
        }

        private void CheckAgreement(Random random, int env)
        {
            int other = random.Next(Envs.Count);
            uint mask = (uint)random.Next(1, 1 << 10);
            bool expected = true;
            for (int i = 0; i < 10; i++)
            {
                if ((mask & (1u << i)) == 0) continue;
                uint x = Expected(env, i), y = Expected(other, i);
                // Equal ids agree even where the mask reads past the end.
                if (Envs[env] != Envs[other]) expected &= x != Missing && y != Missing && x == y;
            }
            bool actual = Store.EnvsAgreeOnSupport(Envs[env], Envs[other], mask);
            // A common tail proves agreement without reading its positions.
            if (expected) Assert.True(actual);
            else if (actual)
            {
                for (int i = 0; i < 10; i++)
                    if ((mask & (1u << i)) != 0) Assert.Equal(Expected(env, i), Expected(other, i));
            }
        }
    }

    private static void Grow(Model model, Random random, int steps)
    {
        for (int step = 0; step < steps; step++)
        {
            uint Value() => model.Values[random.Next(model.Values.Length)];
            int kind = random.Next(20);
            // Favor the newest environments, so chains become deep and a
            // view is often one push below the next request.
            int parent = random.Next(2) == 0 ? model.Envs.Count - 1 : random.Next(model.Envs.Count);
            if (kind < 7) model.Push(parent, Value());
            else if (kind == 7)
            {
                var values = new uint[random.Next(2, 9)];
                for (int i = 0; i < values.Length; i++) values[i] = Value();
                model.Frame(values);
            }
            else if (kind == 8)
                model.Sparse([1, (uint)random.Next(3, 7), (uint)random.Next(30, 34)], [Value(), Value(), Value()]);
            else
            {
                int env = random.Next(3) == 0 ? random.Next(model.Envs.Count) : parent;
                model.Check(random, env);
            }
        }
    }

    [Theory]
    [InlineData(1)]
    [InlineData(2)]
    [InlineData(7)]
    [InlineData(29)]
    [InlineData(222)]
    public void Interleaved_reads_match_the_binding_lists(int seed)
    {
        var model = new Model();
        Grow(model, new Random(seed), 6_000);
    }

    [Fact]
    public void A_view_extended_by_one_push_keeps_its_parent_and_the_other_view()
    {
        var model = new Model();
        var random = new Random(3);
        // A chain longer than the initial buffer, then a branch from its middle.
        int tip = 0;
        for (int i = 0; i < 100; i++)
        {
            model.Push(tip, model.Values[i % 6]);
            tip = model.Envs.Count - 1;
        }
        model.Frame([model.Values[0], model.Values[1], model.Values[2]]);
        int frame = model.Envs.Count - 1;
        model.Push(frame, model.Values[3]);
        int above = model.Envs.Count - 1;
        model.Push(above, model.Values[4]);
        int twice = model.Envs.Count - 1;
        foreach (int env in new[] { tip, above, twice, tip - 1, tip, tip / 2, above, twice, 1, above })
        {
            model.Store.SyncFlatEnv(model.Envs[env]);
            Assert.Equal(model.Envs[env], model.Store.FlatEnvId);
            for (int i = 0; i < 40; i++) model.Check(random, env);
        }
    }

    [Fact]
    public void Substitutions_with_colliding_hashes_stay_distinct()
    {
        var store = new ValueStore();
        uint list = store.InternLevelList1(new LevelId(1));
        uint otherList = store.InternLevelList1(new LevelId(2));
        Assert.NotEqual(list, otherList);

        // The table's multiplicative hash, solved for exact collisions.
        static uint Seed(uint levelList, int length)
            => unchecked((levelList * 0x9E3779B1u) ^ ((uint)length * 0x85EBCA77u));
        static uint Step(uint hash, uint name) => unchecked((hash ^ name) * 0xC2B2AE3Du);
        static NameId[] Names(params uint[] values)
            => [.. values.Select(value => new NameId(unchecked((int)value)))];

        uint lastName = Step(Seed(list, 2), 5) ^ 9 ^ Step(Seed(list, 2), 6);
        Assert.Equal(Step(Step(Seed(list, 2), 5), 9), Step(Step(Seed(list, 2), 6), lastName));
        uint first = store.InternSub(Names(5, 9), list);
        uint second = store.InternSub(Names(6, lastName), list);
        Assert.NotEqual(first, second);
        // Equal names in another array are the same substitution.
        Assert.Equal(first, store.InternSub(Names(5, 9), list));
        Assert.Equal(second, store.InternSub(Names(6, lastName), list));

        // A shorter name list with the same hash.
        NameId[] shorter = Names(Seed(list, 1) ^ Seed(list, 2) ^ 7);
        NameId[] longer = Names(3, Step(Seed(list, 2), 3) ^ Seed(list, 2) ^ 7);
        Assert.Equal(Step(Seed(list, 1), (uint)shorter[0].Value),
            Step(Step(Seed(list, 2), (uint)longer[0].Value), (uint)longer[1].Value));
        Assert.NotEqual(store.InternSub(longer, list), store.InternSub(shorter, list));

        // The same hash under another level list.
        uint moved = 11 ^ Seed(list, 1) ^ Seed(otherList, 1);
        uint underList = store.InternSub(Names(11), list);
        uint underOther = store.InternSub(Names(moved), otherList);
        Assert.NotEqual(underList, underOther);
        Assert.Equal(underList, store.InternSub(Names(11), list));
        Assert.Equal(underOther, store.InternSub(Names(moved), otherList));
        Assert.Equal(ValueStore.EmptySub, store.InternSub([], list));
    }

    [Fact]
    public void A_new_frame_is_open_exactly_when_some_slot_is_open()
    {
        var store = new ValueStore();
        uint head = store.MkConstMono(new NameId(1));
        uint open = store.GetOrCreateCanonicalLocal(0, head);
        ulong next = 100;
        for (int length = 2; length <= 14; length++)
            for (int at = -1; at < length; at++)
            {
                var slots = new uint[length];
                for (int i = 0; i < length; i++)
                    slots[i] = i == at ? open : store.MkNatSmall(next++);
                Assert.Equal(at >= 0, store.Envs[store.EnvFrame(slots)].IsOpen);
            }
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void No_view_survives_a_reset(bool compact)
    {
        var model = new Model();
        Grow(model, new Random(11), 2_000);
        ValueStore store = model.Store;
        store.SyncFlatEnv(model.Envs.FindLast(env => !store.Envs[env].IsFrame));
        if (compact) store.ResetForCompaction();
        else store.ResetSession();
        Assert.Equal(ValueStore.EmptyEnv, store.FlatEnvId);
        Assert.Equal(0, store.FlatPushLen);
        Assert.Equal(0, store.FlatBaseLen);

        // The same ids now name other bindings.
        uint a = store.MkNatSmall(7), b = store.MkNatSmall(8);
        uint one = store.EnvPush(ValueStore.EmptyEnv, b);
        uint two = store.EnvPush(one, a);
        store.SyncFlatEnv(two);
        Assert.Equal(a, store.EnvLookup(two, 0));
        Assert.Equal(b, store.EnvLookup(two, 1));
        Assert.False(store.TryEnvLookup(two, 2, out _));
        Assert.Equal(b, store.EnvLookup(one, 0));
        Assert.False(store.TryEnvLookup(one, 1, out _));
    }
}
#endif
