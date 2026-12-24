// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Numerics;
using System.Reflection;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// The table of universe lists gives one index to one list, whatever the hashes of other lists,
/// and taking lists back leaves the table as it was before them.
/// </summary>
public sealed class Round30Slot230LevelListTests
{
    private const BindingFlags Hidden = BindingFlags.NonPublic | BindingFlags.Instance | BindingFlags.Static;

    private delegate uint Hasher(ReadOnlySpan<LevelId> levels);

    private static readonly Hasher HashOf =
        typeof(ExprArena).GetMethod("HashLevelList", Hidden)!.CreateDelegate<Hasher>();

    private static ulong[] Slots(ExprArena arena)
        => (ulong[])typeof(ExprArena).GetField("_levelListSlots", Hidden)!.GetValue(arena)!;

    private sealed class World
    {
        public readonly LevelArena Levels = new();
        public readonly LevelId[] Pool;
        public readonly ExprArena Arena;
        public readonly NameId Name;

        public World(int pool, int blockShift = 12)
        {
            var names = new NameTable();
            Name = names.FromParts("c");
            Pool = new LevelId[pool];
            for (int i = 0; i < pool; i++) Pool[i] = Levels.Param(names.FromParts("u" + i));
            Arena = new ExprArena(Levels, blockShift: blockShift);
        }
    }

    // The constants are one per list, so two that are the same term have the same list.
    private static uint Intern(ExprArena arena, NameId name, LevelId[] list)
        => arena.ConstLevelsId(arena.Const(name, list));

    private static void Holds(ExprArena arena, NameId name, LevelId[] list, uint index)
    {
        Assert.Equal(list, arena.LevelList((int)index).ToArray());
        Assert.Equal(index, Intern(arena, name, list));
    }

    /// <summary>
    /// Pairs of different lists with the same hash, so with the same slot at every size. Two lists
    /// of three whose states differ only in the low byte are brought together by a fourth level.
    /// </summary>
    private static List<(LevelId[] A, LevelId[] B)> SameHash(LevelId[] pool, int wanted)
    {
        var random = new Random(1);
        var seen = new Dictionary<uint, (LevelId[] List, uint State)>();
        var pairs = new List<(LevelId[], LevelId[])>();
        for (int i = 0; i < 300_000 && pairs.Count < wanted; i++)
        {
            LevelId[] list = [pool[random.Next(pool.Length)], pool[random.Next(pool.Length)], pool[random.Next(pool.Length)]];
            uint state = 4;
            foreach (LevelId l in list)
                state = unchecked((BitOperations.RotateLeft(state, 5) ^ (uint)l.Value) * 0x9E3779B1u);
            state = BitOperations.RotateLeft(state, 5);
            if (seen.TryAdd(state >> 8, (list, state))) continue;
            (LevelId[] other, uint before) = seen[state >> 8];
            if (other.AsSpan().SequenceEqual(list)) continue;
            // The first list ends in level zero, and this level is what the second then needs.
            pairs.Add(([.. other, LevelArena.Zero], [.. list, new LevelId((int)((state ^ before) & 255))]));
            Assert.Equal(HashOf(pairs[^1].Item1), HashOf(pairs[^1].Item2));
        }
        Assert.Equal(wanted, pairs.Count);
        return pairs;
    }

    [Fact]
    public void Lists_with_the_same_hash_are_told_apart()
    {
        var w = new World(256);
        foreach ((LevelId[] a, LevelId[] b) in SameHash(w.Pool, 12))
        {
            Assert.Equal(HashOf(a), HashOf(b));
            ExprArena.ArenaMark before = w.Arena.Mark();
            ulong[] table = [.. Slots(w.Arena)];
            uint first = Intern(w.Arena, w.Name, a);
            ExprArena.ArenaMark between = w.Arena.Mark();
            uint second = Intern(w.Arena, w.Name, b);
            Assert.NotEqual(first, second);
            Holds(w.Arena, w.Name, a, first);
            Holds(w.Arena, w.Name, b, second);

            // Without the second the first is still there, and the second is a new list again.
            w.Arena.RollbackTo(between);
            Holds(w.Arena, w.Name, a, first);
            Assert.Throws<ArgumentOutOfRangeException>(() => w.Arena.LevelList((int)second).Length);
            Assert.Equal(second, Intern(w.Arena, w.Name, b));
            Holds(w.Arena, w.Name, b, second);
            w.Arena.RollbackTo(before);
            if (table.Length == Slots(w.Arena).Length) Assert.Equal(table, Slots(w.Arena));

            // The other one first.
            Assert.Equal(first, Intern(w.Arena, w.Name, b));
            Assert.Equal(second, Intern(w.Arena, w.Name, a));
        }
    }

    [Theory]
    [InlineData(1)]
    [InlineData(2)]
    [InlineData(3)]
    public void Every_list_keeps_one_index_through_growth_and_rollback(int seed)
    {
        var random = new Random(seed);
        var w = new World(24);
        var model = new Dictionary<string, uint>();
        var lists = new List<LevelId[]>();
        var marks = new Stack<(ExprArena.ArenaMark Mark, int Lists, ulong[] Table)>();
        for (int step = 0; step < 12_000; step++)
        {
            int what = random.Next(200);
            if (what == 0 && marks.Count < 6)
            {
                marks.Push((w.Arena.Mark(), lists.Count, [.. Slots(w.Arena)]));
            }
            else if (what == 1 && marks.Count > 0 && step < 9_000)
            {
                (ExprArena.ArenaMark mark, int count, ulong[] table) = marks.Pop();
                w.Arena.RollbackTo(mark);
                foreach (LevelId[] gone in lists.Skip(count)) model.Remove(string.Join(",", gone));
                lists.RemoveRange(count, lists.Count - count);
                if (table.Length == Slots(w.Arena).Length) Assert.Equal(table, Slots(w.Arena));
            }
            else
            {
                var list = new LevelId[1 + random.Next(random.Next(8) == 0 ? 9 : 3)];
                for (int i = 0; i < list.Length; i++) list[i] = w.Pool[random.Next(w.Pool.Length)];
                string key = string.Join(",", list);
                uint index = Intern(w.Arena, w.Name, list);
                if (model.TryGetValue(key, out uint known)) Assert.Equal(known, index);
                else
                {
                    Assert.Equal((uint)lists.Count + 1u, index);
                    model.Add(key, index);
                    lists.Add(list);
                }
            }
            Assert.True(2 * lists.Count <= Math.Max(2, Slots(w.Arena).Length));
        }
        Assert.True(Slots(w.Arena).Length > 256);
        for (int i = 0; i < lists.Count; i++) Holds(w.Arena, w.Name, lists[i], (uint)i + 1u);
        Assert.Equal(0u, Intern(w.Arena, w.Name, []));
    }

    [Fact]
    public void A_large_rollback_shrinks_the_table_and_keeps_the_lists_before_it()
    {
        var w = new World(60, blockShift: 8);
        for (int i = 0; i < 40; i++) Assert.Equal((uint)i + 1u, Intern(w.Arena, w.Name, [w.Pool[i], w.Pool[i + 1]]));
        ExprArena.ArenaMark mark = w.Arena.Mark();
        for (int i = 0; i < 3_600; i++) Intern(w.Arena, w.Name, [w.Pool[i % 60], w.Pool[i / 60], w.Pool[0]]);
        Assert.True(Slots(w.Arena).Length >= 7_200);
        long large = w.Arena.RetainedBytes.LevelSideTableBytes;
        w.Arena.RollbackTo(mark);
        Assert.Equal(256, Slots(w.Arena).Length);
        Assert.True(w.Arena.RetainedBytes.LevelSideTableBytes < large);
        for (int i = 0; i < 40; i++) Holds(w.Arena, w.Name, [w.Pool[i], w.Pool[i + 1]], (uint)i + 1u);
        for (int i = 0; i < 300; i++) Intern(w.Arena, w.Name, [w.Pool[i % 60], w.Pool[i / 60], w.Pool[1]]);
        for (int i = 0; i < 40; i++) Holds(w.Arena, w.Name, [w.Pool[i], w.Pool[i + 1]], (uint)i + 1u);
    }

    [Theory]
    [InlineData(0)]
    [InlineData(50)]
    [InlineData(700)]
    public void Forks_share_the_lists_of_their_parent_and_keep_their_own(int inherited)
    {
        var w = new World(256);
        for (int i = 0; i < inherited; i++) Intern(w.Arena, w.Name, [w.Pool[i % 60], w.Pool[i / 60]]);
        List<(LevelId[] A, LevelId[] B)> pairs = SameHash(w.Pool, 1);
        uint shared = Intern(w.Arena, w.Name, pairs[0].A);
        ulong[] table = [.. Slots(w.Arena)];
        w.Levels.Freeze();
        w.Arena.Freeze();
        ExprArena one = w.Arena.Fork(w.Levels.Fork()), two = w.Arena.Fork(w.Levels.Fork());
        foreach (ExprArena fork in new[] { one, two })
        {
            Assert.Equal(shared, Intern(fork, w.Name, pairs[0].A));
            // The same hash as an inherited list, and another list.
            ExprArena.ArenaMark mark = fork.Mark();
            Assert.Equal(shared + 1u, Intern(fork, w.Name, pairs[0].B));
            for (int i = 0; i < 400; i++) Intern(fork, w.Name, [w.Pool[i % 60], w.Pool[i / 60], w.Pool[2]]);
            Holds(fork, w.Name, pairs[0].A, shared);
            Holds(fork, w.Name, pairs[0].B, shared + 1u);
            fork.RollbackTo(mark);
            Assert.All(Slots(fork), slot => Assert.Equal(0ul, slot));
            Assert.Equal(shared + 1u, Intern(fork, w.Name, [w.Pool[5]]));
            Assert.Equal(shared + 2u, Intern(fork, w.Name, pairs[0].B));
            for (int i = 0; i < inherited; i++) Holds(fork, w.Name, [w.Pool[i % 60], w.Pool[i / 60]], (uint)i + 1u);
        }
        Assert.Equal(table, Slots(w.Arena));
        w.Arena.Thaw();
        w.Levels.Thaw();
    }

    [Fact]
    public void A_frozen_arena_finds_a_list_and_refuses_a_new_one()
    {
        var w = new World(4);
        uint known = Intern(w.Arena, w.Name, [w.Pool[0], w.Pool[1]]);
        w.Arena.Freeze();
        Assert.Equal(known, Intern(w.Arena, w.Name, [w.Pool[0], w.Pool[1]]));
        Assert.Throws<InvalidOperationException>(() => Intern(w.Arena, w.Name, [w.Pool[1], w.Pool[0]]));
        w.Arena.Thaw();
        Assert.Equal(known + 1u, Intern(w.Arena, w.Name, [w.Pool[1], w.Pool[0]]));
    }
}
