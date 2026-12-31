// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Reflection;
using Xunit;
using static Diesis.Tests.TermArrays;

namespace Diesis.Tests;

/// <summary>
/// Some tables are read with a place that is kept doubled, and refilled with the place itself when
/// they grow. Both must name the same entry, or what was entered before is not found afterwards.
/// </summary>
public sealed class DoubledPlacesTests
{
    private static int Places(ValueStore store, string table)
        => ((Array)typeof(ValueStore).GetField(table, BindingFlags.Instance | BindingFlags.NonPublic)!.GetValue(store)!).Length;

    [Fact]
    public void Closed_values_are_found_after_their_table_has_grown()
    {
        var store = new ValueStore(initialCapacity: 2048);
        int places = Places(store, "_evalClosedSlots");
        uint count = 0;
        while (Places(store, "_evalClosedSlots") < places * 4)
        {
            store.PutEvalClosed(Nth(++count), count % 3, count + 7);
            Assert.True(count < places * 4);
        }
        for (uint i = 1; i <= count; i++)
        {
            Assert.True(store.TryGetEvalClosed(Nth(i), i % 3, out uint value));
            Assert.Equal(i + 7, value);
            Assert.Equal(i + 7, store.KnownClosed(Nth(i), i % 3));
            Assert.False(store.TryGetEvalClosed(Nth(i), i % 3 + 3, out _));
            Assert.Equal(0u, store.KnownClosed(Nth(i), i % 3 + 3));
        }
    }

    [Fact]
    public void Constants_with_levels_keep_their_numbers_when_their_table_grows()
    {
        var store = new ValueStore(initialCapacity: 2048);
        int places = Places(store, "_constPolySlots");
        var ids = new List<uint>();
        while (Places(store, "_constPolySlots") < places * 4)
        {
            ids.Add(store.MkConst(new NameId(ids.Count + 1), (uint)ids.Count % 5 + 1));
            Assert.True(ids.Count < places * 4);
        }
        Assert.Equal(ids.Count, new HashSet<uint>(ids).Count);
        for (int i = 0; i < ids.Count; i++)
        {
            Assert.Equal(ids[i], store.MkConst(new NameId(i + 1), (uint)i % 5 + 1));
            Assert.Equal((uint)i + 1, store.Nodes[ids[i]].A);
            Assert.Equal((uint)i % 5 + 1, store.Nodes[ids[i]].B);
        }
    }

    [Fact]
    public void Bindings_keep_their_environments_when_their_table_grows()
    {
        var store = new ValueStore(initialCapacity: 2048);
        int places = Places(store, "_pushSlots");
        // Below one parent, values with consecutive numbers never meet in one place. Several parents do.
        var parents = new uint[16];
        for (int i = 0; i < parents.Length; i++) parents[i] = store.EnvPush(ValueStore.EmptyEnv, store.MkNatSmall((ulong)i * 1_000_003 + 1));
        var ids = new List<uint>();
        var keys = new List<(uint Parent, uint Value)>();
        while (Places(store, "_pushSlots") == places)
        {
            keys.Add((parents[keys.Count * 7 % 16], store.MkNatSmall((ulong)keys.Count * 31 + 10)));
            ids.Add(store.EnvPush(keys[^1].Parent, keys[^1].Value));
            Assert.True(ids.Count < places * 4);
        }
        Assert.Equal(ids.Count, new HashSet<uint>(ids).Count);
        for (int i = 0; i < ids.Count; i++) Assert.Equal(ids[i], store.EnvPush(keys[i].Parent, keys[i].Value));
    }

    // The place is half of a doubled number. An odd one would name the end of one entry and the
    // beginning of the next, and past the last entry memory that is not of the table.
    [Fact]
    public void The_entry_of_a_closure_is_one_entry_of_its_table()
    {
        var store = new ValueStore(initialCapacity: 2048);
        var slots = (ValueStore.ExactClosure[])typeof(ValueStore).GetField("_exactClosures", BindingFlags.Instance | BindingFlags.NonPublic)!.GetValue(store)!;
        for (uint i = 1; i < 500; i++)
        {
            Array.Clear(slots);
            var term = Nth(i * 7919);
            store.RememberExactClosure(term, i, (int)i);
            Assert.Equal((int)i, store.ExactClosureFor(term, i));
            Assert.Single(slots, slot => slot.Expr == term.Value && slot.Env == i && slot.Epoch == store.Epoch && slot.Closure == (int)i);
            Assert.Equal(slots.Length - 1, Array.FindAll(slots, slot => slot.Expr == 0 && slot.Env == 0 && slot.Epoch == 0 && slot.Closure == 0).Length);
        }
    }

    // Tables that never grow and keep one entry for a place: a full table tells keys and entries apart.
    [Fact]
    public void Every_entry_of_a_direct_table_is_its_own()
    {
        var store = new ValueStore(initialCapacity: 2048);
        int places = Places(store, "_constValSlots");
        int found = 0;
        for (int i = 1; i <= places; i++)
        {
            store.PutConstValue(new NameId(i), 3, (uint)i);
            store.PutConstType(new NameId(i), 4, (uint)i + 1);
            store.PutLevelListSubst((uint)i, 5, (uint)i + 2);
        }
        for (int i = 1; i <= places; i++)
        {
            if (store.TryGetConstValue(new NameId(i), 3, out uint value)) { found++; Assert.Equal((uint)i, value); }
            if (store.TryGetConstType(new NameId(i), 4, out value)) { found++; Assert.Equal((uint)i + 1, value); }
            if (store.TryGetLevelListSubst((uint)i, 5, out value)) { found++; Assert.Equal((uint)i + 2, value); }
            Assert.False(store.TryGetConstValue(new NameId(i), 4, out _));
        }
        // The places are spread by a hash, so about two thirds of the keys keep their entry.
        Assert.InRange(found, places * 3 / 2, places * 3);
    }
}
