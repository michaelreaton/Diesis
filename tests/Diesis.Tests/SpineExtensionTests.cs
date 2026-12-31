// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Numerics;
using Xunit;

namespace Diesis.Tests;

// Extending an interned application reads its spine in place instead of
// staging the flattened key. Identity must not depend on the route.
public sealed class SpineExtensionTests
{
    private static uint[] Naturals(ValueStore store, int count)
    {
        var values = new uint[count];
        for (int i = 0; i < count; i++) values[i] = store.MkNatSmall((ulong)i + 1000);
        return values;
    }

    [Theory]
    [InlineData(1)]
    [InlineData(2)]
    [InlineData(3)]
    [InlineData(4)]
    [InlineData(5)]
    [InlineData(9)]
    [InlineData(33)]
    [InlineData(40)]
    public void Every_route_to_an_application_interns_one_value(int length)
    {
        var store = new ValueStore();
        uint head = store.MkConstMono(new NameId(5));
        uint[] args = Naturals(store, length);
        args[length / 2] = store.MkMVar(9);

        uint flat = store.MkApp(head, args);
        Assert.Equal(ValKind.NeuApp, store.Kind(flat));
        Assert.True(store.IsOpen(flat));
        int pool = store.SpinePoolCount;
        int values = store.ValueCount;

        // One argument at a time, two at a time, and every split point.
        uint single = head;
        foreach (uint arg in args) single = store.MkApp1(single, arg);
        for (int split = 0; split <= length; split++)
        {
            uint partial = store.MkApp(head, args.AsSpan(0, split));
            Assert.Equal(flat, store.MkApp(partial, args.AsSpan(split)));
            if (split + 2 <= length)
                Assert.Equal(store.MkApp(head, args.AsSpan(0, split + 2)),
                    store.MkApp2(partial, args[split], args[split + 1]));
        }
        Assert.Equal(flat, single);

        // Only the prefixes are new. The full application was a hit
        // on every route and never wrote another spine. Each prefix of
        // the one-at-a-time chain extended the newest slice in place,
        // so the chain wrote one word per new prefix.
        int prefixes = length - 1;
        Assert.Equal(values + prefixes, store.ValueCount);
        Assert.Equal(pool + prefixes, store.SpinePoolCount);
        Assert.Equal(args, store.SpinePool.AsSpan((int)store.Nodes[flat].B, length).ToArray());
    }

    [Fact]
    public void Extension_carries_openness_from_the_partial_application_and_new_arguments()
    {
        var store = new ValueStore();
        uint head = store.MkConstMono(new NameId(6));
        uint[] closed = Naturals(store, 3);
        uint open = store.MkMVar(1);
        uint partial = store.MkApp(head, closed);
        Assert.False(store.IsOpen(partial));
        Assert.False(store.IsOpen(store.MkApp1(partial, closed[0])));
        Assert.True(store.IsOpen(store.MkApp1(partial, open)));
        uint openPartial = store.MkApp2(head, open, closed[1]);
        Assert.True(store.IsOpen(store.MkApp1(openPartial, closed[2])));
        Assert.True(store.IsOpen(store.MkApp(openPartial, closed)));
    }

    // One CRC32C step is linear in the state and the word together, so a
    // difference (d, crc(d, 0)) in two consecutive words leaves every later
    // state unchanged whatever came before. Find such a difference inside
    // the ids of a store holding enough values, then pick two pairs.
    private static (uint A, uint B, uint C, uint D) CollidingPairs(ValueStore store)
    {
        uint limit = (uint)store.NextValue;
        for (uint d = ValNodes.Step; d < limit; d += ValNodes.Step)
        {
            // A literal zero would select the one-byte overload.
            uint e = BitOperations.Crc32C(d, 0u);
            if (e >= limit || e % ValNodes.Step != 0) continue;
            for (uint a = ValNodes.Step; a < limit; a += ValNodes.Step)
            {
                uint c = a ^ d;
                if (c == 0 || c >= limit) continue;
                for (uint b = ValNodes.Step; b < limit; b += ValNodes.Step)
                {
                    uint f = b ^ e;
                    if (f != 0 && f < limit) return (a, b, c, f);
                }
            }
        }
        throw new InvalidOperationException("the store is too small for a collision");
    }

    private static ValueStore Populated()
    {
        var store = new ValueStore();
        for (ulong i = 0; i < 70_000; i++) store.MkNatSmall(i + 10_000);
        return store;
    }

    private static uint Fingerprint(uint head, ReadOnlySpan<uint> args)
    {
        var key = new ValueStore.SpineHash(head, args.Length);
        foreach (uint arg in args) key.Add(arg);
        return key.Finish();
    }

    [Fact]
    public void A_shared_spine_fingerprint_does_not_merge_extended_applications()
    {
        var store = Populated();
        uint head = store.MkConstMono(new NameId(7));
        var (a0, a1, b0, b1) = CollidingPairs(store);
        Assert.Equal(Fingerprint(head, [a0, a1]), Fingerprint(head, [b0, b1]));

        // Build the first flat and the second by extension, then each
        // the other way. The fingerprint and probe chain are shared.
        uint first = store.MkApp2(head, a0, a1);
        uint second = store.MkApp1(store.MkApp1(head, b0), b1);
        Assert.NotEqual(first, second);
        Assert.Equal(first, store.MkApp1(store.MkApp1(head, a0), a1));
        Assert.Equal(second, store.MkApp(head, [b0, b1]));
        Assert.Equal(new[] { a0, a1 }, store.SpinePool.AsSpan((int)store.Nodes[first].B, 2).ToArray());
        Assert.Equal(new[] { b0, b1 }, store.SpinePool.AsSpan((int)store.Nodes[second].B, 2).ToArray());
    }

    [Fact]
    public void A_shared_fingerprint_behind_a_common_prefix_still_compares_every_word()
    {
        var store = Populated();
        uint head = store.MkConstMono(new NameId(8));
        var (a0, a1, b0, b1) = CollidingPairs(store);
        uint lead = store.MkMVar(2);
        uint[] x = [lead, lead, lead, a0, a1];
        uint[] y = [lead, lead, lead, b0, b1];
        Assert.Equal(Fingerprint(head, x), Fingerprint(head, y));

        // The extension splits each key between the stored prefix and the
        // new words. Try a split inside the colliding pair and one before it.
        uint first = store.MkApp1(store.MkApp(head, x.AsSpan(0, 4)), a1);
        uint second = store.MkApp2(store.MkApp(head, y.AsSpan(0, 3)), b0, b1);
        Assert.NotEqual(first, second);
        Assert.True(store.IsOpen(first));
        Assert.Equal(first, store.MkApp(head, x));
        Assert.Equal(second, store.MkApp(head, y));
        Assert.Equal(second, store.MkApp1(store.MkApp(head, y.AsSpan(0, 4)), b1));
        Assert.Equal(first, store.MkApp2(store.MkApp(head, x.AsSpan(0, 3)), a0, a1));
    }

    [Fact]
    public void A_shared_fingerprint_inside_the_stored_prefix_is_not_a_hit()
    {
        var store = Populated();
        uint head = store.MkConstMono(new NameId(9));
        var (a0, a1, b0, b1) = CollidingPairs(store);
        uint tail = store.MkMVar(4);
        uint[] x = [a0, a1, tail, tail];
        uint[] y = [b0, b1, tail, tail];
        Assert.Equal(Fingerprint(head, x), Fingerprint(head, y));

        // Every new word agrees. Only the stored prefixes differ.
        uint first = store.MkApp(head, x);
        uint second = store.MkApp1(store.MkApp(head, y.AsSpan(0, 3)), tail);
        Assert.NotEqual(first, second);
        Assert.Equal(second, store.MkApp2(store.MkApp(head, y.AsSpan(0, 2)), tail, tail));
        Assert.Equal(second, store.MkApp(head, y));
        Assert.Equal(first, store.MkApp2(store.MkApp(head, x.AsSpan(0, 2)), tail, tail));
        Assert.Equal(y, store.SpinePool.AsSpan((int)store.Nodes[second].B, 4).ToArray());
    }

    // The dense frame key: a seed from the length, then one CRC32C step per word.
    private static uint FrameFingerprint(uint[] slots)
    {
        uint hash = unchecked((uint)slots.Length * 0x9E3779B1u);
        foreach (uint value in slots) hash = BitOperations.Crc32C(hash, value);
        return hash;
    }

    [Fact]
    public void A_shared_frame_fingerprint_does_not_merge_frames()
    {
        var store = Populated();
        var (a0, a1, b0, b1) = CollidingPairs(store);
        for (int lead = 0; lead < 4; lead++)
        {
            uint[] x = new uint[lead + 2], y = new uint[lead + 2];
            x[lead] = a0; x[lead + 1] = a1;
            y[lead] = b0; y[lead + 1] = b1;
            Assert.Equal(FrameFingerprint(x), FrameFingerprint(y));
            uint first = store.EnvFrame(x);
            uint second = store.EnvFrame(y);
            Assert.NotEqual(first, second);
            Assert.Equal(first, store.EnvFrame((uint[])x.Clone()));
            Assert.Equal(second, store.EnvFrame((uint[])y.Clone()));
            Assert.Equal(a1, store.EnvLookup(first, (uint)lead + 1));
            Assert.Equal(b1, store.EnvLookup(second, (uint)lead + 1));
        }
    }

    [Theory]
    [InlineData(1)]
    [InlineData(2)]
    [InlineData(3)]
    [InlineData(4)]
    [InlineData(5)]
    [InlineData(8)]
    public void Frames_of_every_short_length_are_found_again_and_kept_apart(int length)
    {
        var store = new ValueStore();
        uint[] values = Naturals(store, length + 1);
        uint frame = store.EnvFrame(values.AsSpan(0, length));
        Assert.Equal(frame, store.EnvFrame(values.AsSpan(0, length).ToArray()));
        for (int i = 0; i < length; i++)
        {
            uint[] changed = values.AsSpan(0, length).ToArray();
            changed[i] = values[length];
            Assert.NotEqual(frame, store.EnvFrame(changed));
        }
    }
}
