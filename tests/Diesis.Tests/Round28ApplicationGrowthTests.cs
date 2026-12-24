// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using Xunit;

namespace Diesis.Tests;

/// <summary>Growth, reset and refusal on the shared fixed-arity insertion path.</summary>
public sealed class Round28ApplicationGrowthTests
{
#if DIESIS_V5
    private static uint Make(ValueStore store, uint head, int i, uint last)
    {
        int arity = i % 8 + 1;
        Span<uint> args = stackalloc uint[8];
        args.Fill(head);
        args[0] = store.MkNatSmall((ulong)i);
        if (arity > 1) args[arity - 1] = last;
        return store.ConstantApplication(head, args[..arity]);
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void Applications_stay_canonical_across_growth_and_both_resets(bool compaction)
    {
        var store = new ValueStore(initialCapacity: 2_048);
        for (int session = 0; session < 3; session++)
        {
            // Constants take ids without table entries and move the growth point.
            for (int i = 0; i < 700 * session; i++) store.MkConstMono(new NameId(i + 10));
            uint head = store.MkConstMono(new NameId(1)), open = store.MkMVar(1);
            var ids = new uint[20_000];
            for (int i = 0; i < ids.Length; i++) ids[i] = Make(store, head, i, open);
            int count = store.ValueCount;
            for (int i = 0; i < ids.Length; i++)
            {
                Assert.Equal(ids[i], Make(store, head, i, open));
                Assert.Equal(i % 8 != 0, store.Nodes[ids[i]].IsOpen);
            }
            Assert.Equal(count, store.ValueCount);
            Assert.NotEqual(ids[9], Make(store, head, 9, head));
            if (compaction) store.ResetForCompaction();
            else store.ResetSession(maxRetainedValues: 4_096);
            // A stale table entry would answer this with an id that no longer exists.
            uint again = store.MkConstMono(new NameId(1));
            uint fresh = Make(store, again, 1, store.MkMVar(1));
            Assert.InRange(fresh, 1u, (uint)store.ValueCount - 1);
            Assert.Equal(again, store.Nodes[fresh].A);
        }
    }

    [Theory]
    [InlineData(1)]
    [InlineData(2)]
    [InlineData(3)]
    [InlineData(4)]
    [InlineData(5)]
    [InlineData(6)]
    [InlineData(7)]
    [InlineData(8)]
    public void A_full_store_refuses_new_applications_and_still_finds_old_ones(int arity)
    {
        var store = new ValueStore(initialCapacity: 2_048, maxValues: 40);
        uint head = store.MkConstMono(new NameId(1));
        var args = new uint[arity];
        Array.Fill(args, head);
        uint known = store.ConstantApplication(head, args);
        Assert.Throws<BudgetExceededException>(() =>
        {
            for (int i = 0; i < 100; i++)
            {
                args[^1] = store.MkConstMono(new NameId(i + 2));
                store.ConstantApplication(head, args);
            }
        });
        int full = store.ValueCount;
        Assert.Equal(40, full);
        Array.Fill(args, head);
        Assert.Equal(known, store.ConstantApplication(head, args));
        args[0] = known;
        Assert.Throws<BudgetExceededException>(() => store.ConstantApplication(head, args));
        Assert.Equal(full, store.ValueCount);
    }
#endif
}
