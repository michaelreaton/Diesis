// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// Copies and comparisons of a few words are written out in blocks that overlap. Every word must
/// arrive, none beside the target may change, and a single differing word must always be seen.
/// </summary>
public sealed class Round39Slot317CopyTests
{
    [Fact]
    public void Every_length_copies_its_words_and_nothing_else()
    {
        for (int length = 0; length <= 40; length++)
            for (int room = 0; room <= 3; room++)
            {
                uint[] from = [.. Enumerable.Range(1, length + 2).Select(i => (uint)i * 0x01010101u)];
                var to = new uint[length + room + 2];
                Array.Fill(to, 7u);
                ReadOnlySpan<uint> words = from.AsSpan(1, length);
                words.CopyWords(to.AsSpan(1, length + room));
                Assert.Equal(from.AsSpan(1, length).ToArray(), to.AsSpan(1, length).ToArray());
                Assert.Equal(7u, to[0]);
                Assert.All(to[(length + 1)..], w => Assert.Equal(7u, w));
            }
    }

    // The two ends may lie in one pool, on either side and at any distance.
    [Fact]
    public void Overlapping_ends_give_what_CopyTo_gives()
    {
        for (int length = 0; length <= 24; length++)
            for (int from = 0; from <= 26; from++)
                for (int to = 0; to <= 26; to++)
                {
                    uint[] mine = [.. Enumerable.Range(100, 52).Select(i => (uint)i)], known = [.. mine];
                    mine.AsSpan(from, length).CopyWords(mine.AsSpan(to));
                    known.AsSpan(from, length).CopyTo(known.AsSpan(to));
                    Assert.Equal(known, mine);
                }
    }

    [Fact]
    public void A_target_that_is_too_short_is_refused_and_nothing_beside_it_changes()
    {
        for (int length = 1; length <= 24; length++)
            for (int room = 0; room < length; room++)
            {
                var from = new uint[length];
                Array.Fill(from, 9u);
                var to = new uint[length + 2];
                int size = room;
                Exception? refused = Record.Exception(() => from.AsSpan().CopyWords(to.AsSpan(1, size)));
                Assert.True(refused is ArgumentException or IndexOutOfRangeException, $"{length} into {room}: {refused}");
                Assert.Equal(0u, to[0]);
                Assert.All(to[(room + 1)..], w => Assert.Equal(0u, w));
            }
    }

    // One list for each length, and one for each place where a single level differs.
    [Fact]
    public void Level_lists_that_differ_in_one_place_stay_apart()
    {
        var store = new ValueStore(initialCapacity: 2_048);
        var levels = new LevelArena();
        LevelId[] some = [.. Enumerable.Range(0, 60).Select(i => levels.Literal(i))];
        var known = new Dictionary<string, uint>();
        for (int round = 0; round < 2; round++)
            for (int length = 1; length <= 20; length++)
                for (int place = -1; place < length; place++)
                    for (int other = 40; other < (place < 0 ? 41 : 60); other++)
                    {
                        LevelId[] list = some[..length];
                        if (place >= 0) list[place] = some[other];
                        uint id = store.InternLevelList(list);
                        string key = string.Join(' ', list);
                        if (known.TryGetValue(key, out uint before)) Assert.Equal(before, id);
                        else known.Add(key, id);
                        Assert.Equal(list, store.LevelPool.AsSpan(store.LevelListStart[id], store.LevelListLen[id]).ToArray());
                    }
        Assert.Equal(known.Count, known.Values.Distinct().Count());
    }

    // The hash takes one level after the other, so the last one can make up for an earlier
    // difference. The two lists then ask at the same place with the same hash.
    [Fact]
    public void Level_lists_with_one_hash_stay_apart()
    {
        static uint Before(LevelId[] list)
        {
            uint h = unchecked((uint)list.Length * 0x9E3779B1u);
            foreach (LevelId l in list[..^1]) h = unchecked((h ^ (uint)l.Value) * 0x85EBCA77u);
            return h;
        }

        var store = new ValueStore(initialCapacity: 2_048);
        for (int length = 2; length <= 20; length++)
            for (int place = 0; place < length - 1; place++)
            {
                LevelId[] a = [.. Enumerable.Range(1, length).Select(i => new LevelId(i))], b = [.. a];
                b[place] = new LevelId(1000 + place);
                b[^1] = new LevelId((int)(Before(a) ^ Before(b) ^ (uint)a[^1].Value));
                Assert.Equal(Before(a) ^ (uint)a[^1].Value, Before(b) ^ (uint)b[^1].Value);
                uint first = store.InternLevelList(a), second = store.InternLevelList(b);
                Assert.NotEqual(first, second);
                Assert.Equal(first, store.InternLevelList(a));
                Assert.Equal(second, store.InternLevelList(b));
                Assert.Equal(b, store.LevelPool.AsSpan(store.LevelListStart[second], length).ToArray());
            }
    }

#if DIESIS_V5
    // Lists of one length with one hash are rare, so the comparison is asked directly.
    [Fact]
    public void One_differing_word_is_always_seen()
    {
        for (int length = 1; length <= 24; length++)
        {
            uint[] a = [.. Enumerable.Range(1, length).Select(i => (uint)i)], b = [.. a];
            Assert.True(ValueStore.SameWords(a, b));
            for (int i = 0; i < length; i++)
                for (int bit = 0; bit < 32; bit++)
                {
                    b[i] ^= 1u << bit;
                    Assert.False(ValueStore.SameWords(a, b));
                    b[i] ^= 1u << bit;
                }
        }
    }
#endif
}
