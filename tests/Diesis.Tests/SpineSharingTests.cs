// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

#if DIESIS_V5
using System;
using System.Collections.Generic;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// An application extending the newest spine slice continues that slice in place, and every
/// value keeps its memo inside its node. Keys, ids and slices must match the copying layout.
/// </summary>
public sealed class SpineSharingTests
{
    private static uint[] Spine(ValueStore store, uint app)
    {
        ref readonly ValNode n = ref store.Nodes[app];
        Assert.Equal(ValKind.NeuApp, n.Kind);
        return store.SpinePool.AsSpan((int)n.B, (int)n.C).ToArray();
    }

    [Fact]
    public void Extending_the_newest_slice_shares_its_prefix_and_keeps_the_flat_key()
    {
        var store = new ValueStore();
        uint f = store.MkConstMono(new NameId(10));
        uint a = store.MkNatSmall(1), b = store.MkNatSmall(2), c = store.MkNatSmall(3);
        uint p = store.MkApp1(f, a);
        int used = store.SpinePoolCount;
        uint q = store.MkApp(p, [b, c]);
        Assert.Equal(store.Nodes[p].B, store.Nodes[q].B);
        Assert.Equal(used + 2, store.SpinePoolCount);
        Assert.Equal(new[] { a }, Spine(store, p));
        Assert.Equal(new[] { a, b, c }, Spine(store, q));
        Assert.Equal(f, store.Nodes[q].A);
        Assert.Equal(q, store.MkApp(f, [a, b, c]));
        Assert.Equal(q, store.MkApp(p, [b, c]));
        Assert.Equal(q, store.MkApp(store.MkApp1(p, b), [c]));
        Assert.Equal(used + 4, store.SpinePoolCount);
    }

    [Fact]
    public void A_second_extension_of_a_shared_prefix_copies_instead_of_overwriting()
    {
        var store = new ValueStore();
        uint f = store.MkConstMono(new NameId(10));
        uint a = store.MkNatSmall(1), b = store.MkNatSmall(2), c = store.MkNatSmall(3);
        uint p = store.MkApp1(f, a);
        uint q1 = store.MkApp1(p, b);
        uint q2 = store.MkApp1(p, c);
        Assert.NotEqual(q1, q2);
        Assert.Equal(store.Nodes[p].B, store.Nodes[q1].B);
        Assert.NotEqual(store.Nodes[p].B, store.Nodes[q2].B);
        Assert.Equal(new[] { a }, Spine(store, p));
        Assert.Equal(new[] { a, b }, Spine(store, q1));
        Assert.Equal(new[] { a, c }, Spine(store, q2));
        Assert.Equal(q1, store.MkApp2(f, a, b));
        Assert.Equal(q2, store.MkApp2(f, a, c));
    }

    [Fact]
    public void Extending_an_older_slice_copies_it()
    {
        var store = new ValueStore();
        uint f = store.MkConstMono(new NameId(10));
        uint g = store.MkConstMono(new NameId(11));
        uint a = store.MkNatSmall(1), b = store.MkNatSmall(2);
        uint p = store.MkApp1(f, a);
        uint other = store.MkApp1(g, b);
        uint q = store.MkApp2(p, b, a);
        Assert.NotEqual(store.Nodes[p].B, store.Nodes[q].B);
        Assert.Equal(new[] { a, b, a }, Spine(store, q));
        Assert.Equal(new[] { b }, Spine(store, other));
        Assert.Equal(q, store.MkApp(f, [a, b, a]));
    }

    [Fact]
    public void Long_chains_share_one_slice_through_pool_growth()
    {
        var store = new ValueStore();
        uint f = store.MkConstMono(new NameId(10));
        const int count = 20_000;
        var args = new uint[count];
        for (int i = 0; i < count; i++) args[i] = store.MkNatSmall((ulong)i + 7);
        int before = store.SpinePoolCount;
        var chain = new List<uint> { store.MkApp1(f, args[0]) };
        for (int i = 1; i < count; i++)
            chain.Add(i % 3 == 0
                ? store.MkApp2(chain[^1], args[i], args[i])
                : store.MkApp1(chain[^1], args[i]));
        Assert.True(store.SpinePool.Length > 4_096);
        int expected = 1;
        for (int i = 1; i < count; i++) expected += i % 3 == 0 ? 2 : 1;
        Assert.Equal(before + expected, store.SpinePoolCount);

        var flat = new List<uint> { args[0] };
        for (int i = 0; i < count; i++)
        {
            if (i > 0)
            {
                flat.Add(args[i]);
                if (i % 3 == 0) flat.Add(args[i]);
            }
            uint app = chain[i];
            Assert.Equal((uint)flat.Count, store.Nodes[app].C);
            if (i % 997 == 0 || i == count - 1)
            {
                Assert.Equal(flat.ToArray(), Spine(store, app));
                Assert.Equal(app, store.MkApp(f, flat.ToArray()));
            }
        }
    }

    [Fact]
    public void Memos_live_in_the_node_and_start_empty_on_every_path()
    {
        var store = new ValueStore();
        for (int round = 0; round < 3; round++)
        {
            uint f = store.MkConstMono(new NameId(10));
            uint a = store.MkNatSmall(1), b = store.MkNatSmall(2), c = store.MkNatSmall(3);
            uint lam = store.MkLam(new ExprId(5), 0, 0, false);
            uint[] values =
            [
                f, a, lam,
                store.MkApp1(f, a),
                store.MkApp2(f, a, b),
                store.MkApp(f, [a, b, c]),
                store.MkApp(store.MkApp1(f, b), [c]),
                store.MkApp(store.MkApp1(f, c), [a, b, c, a]),
            ];
            foreach (uint v in values)
            {
                Assert.Equal(default(ValMemo), store.Memos[v]);
                ValNode key = store.Nodes[v];
                ref ValMemo memo = ref store.Memos[v];
                memo.WhnfPlus1 = 0xFFFF_FFF0u;
                memo.WhnfCorePlus1 = 0xFFFF_FFF1u;
                memo.TypePlus1 = 0xFFFF_FFF2u;
                memo.DeltaOrDomain = 0xFFFF_FFF3u;
                Assert.Equal(key.Meta, store.Nodes[v].Meta);
                Assert.Equal(key.A, store.Nodes[v].A);
                Assert.Equal(key.B, store.Nodes[v].B);
                Assert.Equal(key.C, store.Nodes[v].C);
                Assert.Equal(0xFFFF_FFF0u, store.Nodes[v].Memo.WhnfPlus1);
            }
            Assert.Equal(values[5], store.MkApp(f, [a, b, c]));
            Assert.Equal(values[6], store.MkApp2(f, b, c));
            Assert.Equal(0xFFFF_FFF2u, store.Memos[values[7]].TypePlus1);
            store.ResetSession(maxRetainedValues: 4_096);
        }
    }

    [Fact]
    public void A_reused_id_does_not_inherit_a_memo_after_growth_or_compaction()
    {
        for (int pass = 0; pass < 2; pass++)
        {
            var store = new ValueStore();
            for (int round = 0; round < 3; round++)
            {
                uint f = store.MkConstMono(new NameId(10));
                uint prev = store.MkApp1(f, store.MkNatSmall(0));
                for (int i = 1; i < 5_000; i++)
                {
                    uint next = store.MkApp1(prev, store.MkNatSmall((ulong)i));
                    Assert.Equal(default(ValMemo), store.Memos[next]);
                    store.Memos[next].DeltaOrDomain = 1;
                    store.Memos[next].WhnfPlus1 = next + 1;
                    prev = next;
                }
                if (pass == 0) store.ResetSession(maxRetainedValues: 4_096);
                else store.ResetForCompaction();
            }
        }
    }
}
#endif
