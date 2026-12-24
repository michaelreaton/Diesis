// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Reflection;
using System.Runtime.InteropServices;
using Xunit;

namespace Diesis.Tests;

/// <summary>The tables and pools of a checker, whichever heap of the collector they are in.</summary>
public sealed class Round35Slot268Tests
{
    private static void CollectAll()
        => GC.Collect(2, GCCollectionMode.Forced, blocking: true, compacting: true);

    [Theory]
    [InlineData(0)]
    [InlineData(1)]
    [InlineData(84_999)]
    [InlineData(85_000)]
    [InlineData(1_000_000)]
    [InlineData(9_000_000)]
    public void A_new_array_has_its_length_and_is_zero_even_where_a_full_one_was_before(int bytes)
    {
        for (int round = 0; round < 6; round++)
        {
            byte[] array = LargePages.NewArray<byte>(bytes);
            Assert.Equal(bytes, array.Length);
            Assert.Equal(-1, array.AsSpan().IndexOfAnyExcept((byte)0));
            Array.Fill(array, (byte)0xA5);
            // Half of them go back to the system before the collector finds them dead.
            if (round % 2 == 0) LargePages.Discard(array);
            array = null!;
            if (round % 3 == 2) CollectAll();
        }
    }

    [Fact]
    public void Only_an_array_of_large_elements_and_length_counts_as_large_and_all_survive_a_compaction()
    {
        ulong[] wide = LargePages.NewArray<ulong>(10_625);
        byte[] narrow = LargePages.NewArray<byte>(10_625);
        for (int i = 0; i < wide.Length; i++) { wide[i] = (ulong)i * 3; narrow[i] = (byte)i; }
#if DIESIS_V5
        long before = Marshal.UnsafeAddrOfPinnedArrayElement(wide, 0);
        CollectAll();
        Assert.Equal(before, (long)Marshal.UnsafeAddrOfPinnedArrayElement(wide, 0));
#else
        CollectAll();
#endif
        for (int i = 0; i < wide.Length; i++)
        {
            Assert.Equal((ulong)i * 3, wide[i]);
            Assert.Equal((byte)i, narrow[i]);
        }
    }

    [Fact]
    public void A_length_no_array_can_have_is_refused()
    {
        Assert.ThrowsAny<Exception>(() => LargePages.NewArray<uint>(-1));
#if DIESIS_V5
        Assert.ThrowsAny<Exception>(() => LargePages.NewUninitializedArray<uint>(-1));
#endif
    }

#if DIESIS_V5
    private static byte[]? Room
        => (byte[]?)typeof(LargePages).GetField("_pinnedRoom", BindingFlags.Static | BindingFlags.NonPublic)!.GetValue(null);

    /// <summary>One array for the whole process, however many files are read and by how many threads.</summary>
    [Fact]
    public void The_room_in_the_pinned_heap_is_made_once_and_is_a_small_part_of_the_memory()
    {
        System.Threading.Tasks.Parallel.For(0, 16, _ => new ExprArena(new LevelArena()).BeginBulkLoad(expectedNodes: 100));
        byte[] first = Room!;
        Assert.NotNull(first);
        Assert.True(first.Length <= GC.GetGCMemoryInfo().TotalAvailableMemoryBytes / 32);
        LargePages.EnsurePinnedRoom();
        new ExprArena(new LevelArena()).BeginBulkLoad(expectedNodes: 1_000);
        CollectAll();
        Assert.Same(first, Room);
    }

    [Theory]
    [InlineData(100, 400)]
    [InlineData(10_000, 40_000)]
    [InlineData(1_000_000, 4_000_000)]
    public void A_grown_pool_keeps_what_was_used_and_leaves_the_old_one_whole(int from, int to)
    {
        uint[] old = LargePages.NewArray<uint>(from);
        for (int i = 0; i < from; i++) old[i] = (uint)i + 1;
        ReadOnlySpan<uint> reader = old;
        uint[] grown = ValueStore.GrownPrefix(old, to, from - 7);
        CollectAll();
        Assert.Equal(to, grown.Length);
        for (int i = 0; i < from; i++) Assert.Equal((uint)i + 1, reader[i]);
        for (int i = 0; i < from - 7; i++) Assert.Equal((uint)i + 1, grown[i]);
        Array.Fill(grown, 5u, from - 7, to - from + 7);
        for (int i = 0; i < from; i++) Assert.Equal((uint)i + 1, reader[i]);
    }

    /// <summary>
    /// A store takes over memory a store before it used. An entry of that one, read as its own,
    /// would answer for another term, so a new store must find nothing at all.
    /// </summary>
    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void A_new_store_finds_nothing_of_the_one_whose_memory_it_took(bool abandoned)
    {
        const int Count = 40_000;
        for (int round = 0; round < 4; round++)
        {
            var store = new ValueStore(initialCapacity: 65_536);
            var levels = new LevelArena();
            uint list = store.InternLevelList([levels.Succ(LevelArena.Zero)]);
            for (int i = 0; i < Count; i++)
            {
                var expr = new ExprId((uint)i + 1);
                Assert.False(store.TryGetEvalClosed(expr, ValueStore.EmptySub, out _));
            }
            Assert.Equal(1, store.ValueCount);
            for (int i = 0; i < Count; i++)
            {
                uint value = store.MkConst(new NameId(i + 1), list);
                // Every constant is new here, so each takes the next id.
                Assert.Equal(i + 2, store.ValueCount);
                store.PutEvalClosed(new ExprId((uint)i + 1), ValueStore.EmptySub, value);
            }
            for (int i = 0; i < Count; i++)
            {
                Assert.True(store.TryGetEvalClosed(new ExprId((uint)i + 1), ValueStore.EmptySub, out uint value));
                Assert.Equal(value, store.MkConst(new NameId(i + 1), list));
            }
            if (abandoned) store.Abandon();
            store = null!;
            if (round != 1) CollectAll();
        }
    }
#endif
}
