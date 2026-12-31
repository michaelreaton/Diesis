// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// An argument appended to an application that is known already gives the id of the application
/// built at once, whether the words are added at the end of the pool or copied there.
/// </summary>
public sealed class AppendedArgumentsTests
{
    private static void Holds(ValueStore store, uint id, uint head, ReadOnlySpan<uint> args, bool open)
    {
        ref readonly ValNode n = ref store.Nodes[id];
        Assert.Equal((ValKind.NeuApp, head, (uint)args.Length, open), (n.Kind, n.A, n.C, n.IsOpen));
        Assert.True(store.SpinePool.AsSpan((int)n.B, args.Length).SequenceEqual(args));
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void Appending_gives_the_application_built_at_once_across_growth_and_resets(bool compaction)
    {
        var store = new ValueStore(initialCapacity: 2_048);
        Span<uint> args = stackalloc uint[11];
        for (int session = 0; session < 3; session++)
        {
            uint head = store.MkConstMono(new NameId(1)), open = store.MkMVar(1);
            for (int i = 0; i < 6_000; i++)
            {
                args.Fill(head);
                args[0] = store.MkNatSmall((ulong)i + 500);
                int opened = i % 4 == 0 ? 1 + i % (args.Length - 1) : args.Length;    // The first word tells the rows apart.
                if (opened < args.Length) args[opened] = open;
                uint id = store.MkApp1(head, args[0]);
                for (int count = 2; count <= args.Length; count++)
                {
                    // Now and then something else stands at the end, so that the words have to be copied.
                    if ((i + count) % 3 == 0) store.MkApp2(head, args[0], id);
                    int values = store.ValueCount, words = store.SpinePoolCount;
                    bool atEnd = store.Nodes[id].B + store.Nodes[id].C == (uint)words;
                    uint longer = store.MkApp1(id, args[count - 1]);
                    Assert.Equal((uint)values * ValNodes.Step, longer);
                    Assert.Equal(words + (atEnd ? 1 : count), store.SpinePoolCount);
                    Holds(store, longer, head, args[..count], opened < count);
                    Holds(store, id, head, args[..(count - 1)], opened < count - 1);
                    Assert.Equal(longer, store.MkApp1(id, args[count - 1]));
                    Assert.Equal(longer, store.ConstantApplication(head, args[..count]));
                    Assert.Equal(values + 1, store.ValueCount);
                    id = longer;
                }
            }
            if (compaction) store.ResetForCompaction();
            else store.ResetSession(maxRetainedValues: 4_096);
        }
    }

    // One word of a known row is changed in the pool. Its key still finds it, and the words must refuse it.
    [Fact]
    public void An_application_with_the_same_key_and_other_words_is_another_one()
    {
        var store = new ValueStore(initialCapacity: 2_048);
        uint head = store.MkConstMono(new NameId(1)), other = store.MkConstMono(new NameId(2)), last = store.MkConstMono(new NameId(3));
        for (int count = 2; count <= 8; count++)
            for (int at = 0; at < count; at++)
            {
                var args = new uint[count];
                Array.Fill(args, head);
                args[^1] = last;
                uint known = store.ConstantApplication(head, args);
                uint shorter = store.ConstantApplication(head, args.AsSpan(0, count - 1));
                Assert.NotEqual(store.Nodes[known].B, store.Nodes[shorter].B);
                Assert.Equal(known, store.MkApp1(shorter, last));
                ref uint word = ref store.SpinePool[(int)store.Nodes[known].B + at];
                uint before = word;
                word = other;
                uint fresh = store.MkApp1(shorter, last);
                Assert.NotEqual(known, fresh);
                Holds(store, fresh, head, args, open: false);
                word = before;
                Assert.Equal(known, store.MkApp1(shorter, last));
            }
    }

    // The same for the head of the known row.
    [Fact]
    public void An_application_with_the_same_key_and_another_head_is_another_one()
    {
        var store = new ValueStore(initialCapacity: 2_048);
        uint head = store.MkConstMono(new NameId(1)), other = store.MkConstMono(new NameId(2));
        for (int count = 2; count <= 8; count++)
        {
            var args = new uint[count];
            Array.Fill(args, head);
            uint known = store.ConstantApplication(head, args);
            uint shorter = store.ConstantApplication(head, args.AsSpan(0, count - 1));
            store.Nodes[known].A = other;
            uint fresh = store.MkApp1(shorter, head);
            Assert.NotEqual(known, fresh);
            Holds(store, fresh, head, args, open: false);
            store.Nodes[known].A = head;
            Assert.Equal(known, store.MkApp1(shorter, head));
        }
    }

    [Fact]
    public void Another_head_or_another_last_argument_gives_another_application()
    {
        var store = new ValueStore(initialCapacity: 2_048);
        uint head = store.MkConstMono(new NameId(1)), other = store.MkConstMono(new NameId(2));
        uint one = store.MkApp1(head, head), two = store.MkApp1(other, head);
        for (int count = 2; count <= 9; count++)
        {
            uint a = store.MkApp1(one, head), b = store.MkApp1(two, head), c = store.MkApp1(one, other);
            Assert.True(a != b && b != c && a != c);
            (one, two) = (a, b);
        }
    }
}
