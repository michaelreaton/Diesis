// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// ConstantRow reads eight words whatever the number of arguments. It has to give the ids of
/// ConstantApplication, in the same order, and nothing behind the arguments may count.
/// </summary>
public sealed class RowsByBlocksTests
{
    // Different words behind the arguments on every call.
    private static uint Row(ValueStore store, uint head, ReadOnlySpan<uint> args, uint noise)
    {
        Span<uint> frame = stackalloc uint[64];
        for (int i = 0; i < frame.Length; i++) frame[i] = noise + (uint)i;
        args.CopyTo(frame);
        return store.ConstantRow(head, ref frame[0], args.Length);
    }

    private static void Same(ValueStore one, ValueStore two, uint id)
    {
        ref readonly ValNode a = ref one.Nodes[id];
        ref readonly ValNode b = ref two.Nodes[id];
        Assert.Equal((a.Meta, a.A, a.B, a.C), (b.Meta, b.A, b.B, b.C));
        Assert.True(one.SpinePool.AsSpan((int)a.B, (int)a.C).SequenceEqual(two.SpinePool.AsSpan((int)b.B, (int)b.C)));
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void Rows_get_the_ids_of_the_ordinary_method_across_growth_and_resets(bool compaction)
    {
        ValueStore rows = new(initialCapacity: 2_048), plain = new(initialCapacity: 2_048);
        Span<uint> args = stackalloc uint[12];
        for (int session = 0; session < 3; session++)
        {
            for (int i = 0; i < 700 * session; i++) Assert.Equal(plain.MkConstMono(new NameId(i + 10)), rows.MkConstMono(new NameId(i + 10)));
            uint head = plain.MkConstMono(new NameId(1)), open = plain.MkMVar(1);
            Assert.Equal((head, open), (rows.MkConstMono(new NameId(1)), rows.MkMVar(1)));
            for (int i = 0; i < 20_000; i++)
            {
                int count = i % 13;
                args.Fill(head);
                if (count > 0)
                {
                    args[0] = plain.MkNatSmall((ulong)i);
                    Assert.Equal(args[0], rows.MkNatSmall((ulong)i));
                    if (i % 3 != 0) args[i / 13 % count] = open;
                }
                ReadOnlySpan<uint> row = args[..count];
                uint expected = plain.ConstantApplication(head, row);
                Assert.Equal(expected, Row(rows, head, row, (uint)i));
                Assert.Equal(expected, Row(rows, head, row, (uint)i * 7 + 1));
                Assert.Equal(expected, rows.ConstantApplication(head, row));
                Assert.Equal(plain.ValueCount, rows.ValueCount);
                Assert.Equal(plain.SpinePoolCount, rows.SpinePoolCount);
                if (count > 0) Same(plain, rows, expected);
            }
            foreach (ValueStore store in new[] { rows, plain })
                if (compaction) store.ResetForCompaction();
                else store.ResetSession(maxRetainedValues: 4_096);
        }
    }

    [Fact]
    public void Every_argument_counts_and_every_open_one_opens_the_row()
    {
        var store = new ValueStore(initialCapacity: 2_048);
        uint head = store.MkConstMono(new NameId(1)), other = store.MkConstMono(new NameId(2)), open = store.MkMVar(1);
        Span<uint> args = stackalloc uint[8];
        for (int count = 1; count <= 8; count++)
        {
            args.Fill(head);
            uint plain = Row(store, head, args[..count], 5);
            Assert.False(store.Nodes[plain].IsOpen);
            Assert.NotEqual(plain, Row(store, other, args[..count], 5));
            if (count > 1) Assert.NotEqual(plain, Row(store, head, args[..(count - 1)], head));
            for (int at = 0; at < count; at++)
            {
                args.Fill(head);
                args[at] = other;
                uint changed = Row(store, head, args[..count], 5);
                Assert.NotEqual(plain, changed);
                Assert.False(store.Nodes[changed].IsOpen);
                args[at] = open;
                Assert.True(store.Nodes[Row(store, head, args[..count], 5)].IsOpen);
            }
        }
    }

    // The keys of two rows can be the same. Then the words decide, all of them.
    [Fact]
    public void Two_rows_with_one_key_stay_apart()
    {
        var store = new ValueStore(initialCapacity: 2_048);
        uint head = store.MkConstMono(new NameId(1)), last = head;
        for (int i = 0; i < 40; i++) last = store.MkConstMono(new NameId(i + 2));
        // Turn the slot of a known row into that of another one, which the key alone would then find.
        Span<uint> args = stackalloc uint[8];
        for (int count = 1; count <= 8; count++)
            for (int at = 0; at < count; at++)
            {
                args.Fill(head);
                uint known = Row(store, head, args[..count], 9);
                uint[] pool = store.SpinePool;
                int start = (int)store.Nodes[known].B;
                pool[start + at] = last;
                uint fresh = Row(store, head, args[..count], 9);
                Assert.NotEqual(known, fresh);
                pool[start + at] = head;
                // Both rows are the same now, and the first in the table answers.
                Assert.Equal(known, Row(store, head, args[..count], 9));
            }
    }

    // The same for the head, which the key alone does not settle either.
    [Fact]
    public void Two_heads_with_one_key_stay_apart()
    {
        var store = new ValueStore(initialCapacity: 2_048);
        uint head = store.MkConstMono(new NameId(1)), other = store.MkConstMono(new NameId(2));
        Span<uint> args = stackalloc uint[8];
        args.Fill(head);
        for (int count = 1; count <= 8; count++)
        {
            uint known = Row(store, head, args[..count], 9);
            store.Nodes[known].A = other;
            uint fresh = Row(store, head, args[..count], 9);
            Assert.NotEqual(known, fresh);
            Assert.Equal(head, store.Nodes[fresh].A);
            Assert.Equal(fresh, Row(store, head, args[..count], 9));
            store.Nodes[known].A = head;
            Assert.Equal(known, Row(store, head, args[..count], 9));
        }
    }

    [Theory]
    [InlineData(1)]
    [InlineData(4)]
    [InlineData(5)]
    [InlineData(8)]
    public void A_full_store_refuses_new_rows_and_still_finds_old_ones(int count)
    {
        var store = new ValueStore(initialCapacity: 2_048, maxValues: 40);
        uint head = store.MkConstMono(new NameId(1));
        var args = new uint[count];
        Array.Fill(args, head);
        uint known = Row(store, head, args, 3);
        Assert.Throws<BudgetExceededException>(() =>
        {
            for (int i = 0; i < 100; i++)
            {
                args[^1] = store.MkConstMono(new NameId(i + 2));
                Row(store, head, args, 3);
            }
        });
        Assert.Equal(40, store.ValueCount);
        Array.Fill(args, head);
        Assert.Equal(known, Row(store, head, args, 4));
        args[0] = known;
        Assert.Throws<BudgetExceededException>(() => Row(store, head, args, 3));
        Assert.Equal(40, store.ValueCount);
    }
}
