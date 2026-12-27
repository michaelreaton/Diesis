// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

#if DIESIS_V5
using System;
using System.Collections.Generic;
using System.Numerics;
using System.Reflection;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// A frame of registers is reversed, masked, hashed and compared in blocks. It has to be the
/// same environment as the frame that is made word by word, for every length and every mask.
/// </summary>
public sealed class Round35FrameBlockTests
{
    private const BindingFlags Hidden = BindingFlags.Instance | BindingFlags.NonPublic | BindingFlags.Public;

    private static ValueStore Store(out uint[] values, int count, int seed = 1_000)
    {
        var store = new ValueStore();
        store.MkSort(LevelArena.Zero);
        values = new uint[count];
        for (int i = 0; i < count; i++) values[i] = store.MkNatSmall((ulong)(seed + i));
        return store;
    }

    private static uint[] Expected(ReadOnlySpan<uint> registers, uint reads)
    {
        var frame = new uint[registers.Length];
        for (int i = 0; i < frame.Length; i++)
            frame[i] = (reads >> i & 1) != 0 ? registers[registers.Length - 1 - i] : ValueStore.DummyVal;
        return frame;
    }

    private static uint[] Words(ValueStore store, uint env)
    {
        ref readonly EnvNode node = ref store.Envs[env];
        Assert.True(node.IsFrame && !node.IsSparse);
        return store.EnvPool.AsSpan((int)node.A, (int)node.B).ToArray();
    }

    public static TheoryData<int> Lengths()
    {
        var data = new TheoryData<int>();
        for (int i = 2; i <= 32; i++) data.Add(i);
        return data;
    }

    [Theory]
    [MemberData(nameof(Lengths))]
    public void A_frame_of_registers_is_the_frame_of_its_words(int length)
    {
        ValueStore store = Store(out uint[] values, 40);
        uint all = length == 32 ? uint.MaxValue : (1u << length) - 1;
        var random = new Random(length);
        var masks = new List<uint> { all, 1, 1u << (length - 1), all & 0x5555_5555, all & 0xAAAA_AAAA };
        for (int i = 0; i < 40; i++) masks.Add((uint)random.NextInt64() & all);
        // The registers stand at the very start and the very end of their array.
        foreach (int lead in (int[])[0, 40 - length])
            foreach (uint reads in masks)
            {
                uint[] expected = Expected(values.AsSpan(lead, length), reads);
                bool wordsFirst = random.Next(2) == 0;
                uint words = wordsFirst ? store.EnvFrame(expected) : 0;
                uint blocks = store.TryRegisterFrame(values.AsSpan(lead, length), reads);
                Assert.NotEqual(ValueStore.EmptyEnv, blocks);
                Assert.Equal(expected, Words(store, blocks));
                if (!wordsFirst) words = store.EnvFrame(expected);
                Assert.Equal(words, blocks);
                int used = store.EnvPoolCount, envs = store.EnvCount;
                Assert.Equal(blocks, store.TryRegisterFrame(values.AsSpan(lead, length), reads));
                Assert.Equal((used, envs), (store.EnvPoolCount, store.EnvCount));
                Assert.False(store.Envs[blocks].IsOpen);
            }
    }

    // One word decides, wherever it stands, and a longer frame with the same start is another one.
    [Theory]
    [MemberData(nameof(Lengths))]
    public void Frames_that_differ_in_one_word_or_in_length_stay_apart(int length)
    {
        ValueStore store = Store(out uint[] values, 40);
        uint all = length == 32 ? uint.MaxValue : (1u << length) - 1;
        uint[] registers = values.AsSpan(0, length).ToArray();
        var seen = new HashSet<uint> { store.TryRegisterFrame(registers, all) };
        for (int i = 0; i < length; i++)
        {
            uint[] changed = (uint[])registers.Clone();
            changed[i] = values[39];
            Assert.True(seen.Add(store.TryRegisterFrame(changed, all)));
            Assert.True(seen.Add(store.TryRegisterFrame(registers, all & ~(1u << i))));
        }
        if (length < 32) Assert.True(seen.Add(store.TryRegisterFrame(values.AsSpan(0, length + 1), (all << 1) | 1)));
        // An odd length is hashed with a zero behind it, as the even length above it may end.
        if (length < 32) Assert.True(seen.Add(store.EnvFrame(Expected(values.AsSpan(0, length + 1), all))));
    }

    // Near the end of the pool the words go one by one, and a full pool leaves the frame to the caller.
    [Theory]
    [InlineData(5)]
    [InlineData(8)]
    [InlineData(13)]
    [InlineData(32)]
    public void The_end_of_the_pool_changes_no_answer(int length)
    {
        uint all = length == 32 ? uint.MaxValue : (1u << length) - 1;
        for (int spare = 0; spare <= 56; spare++)
        {
            ValueStore store = Store(out uint[] values, 40);
            uint known = store.TryRegisterFrame(values.AsSpan(0, length), all);
            store.EnvPool = store.EnvPool.AsSpan(0, store.EnvPoolCount + spare).ToArray();
            uint again = store.TryRegisterFrame(values.AsSpan(0, length), all);
            Assert.Equal(spare >= length ? known : ValueStore.EmptyEnv, again);
            int used = store.EnvPoolCount;
            uint other = store.TryRegisterFrame(values.AsSpan(1, length), all);
            if (spare < length)
            {
                Assert.Equal(ValueStore.EmptyEnv, other);
                Assert.Equal(used, store.EnvPoolCount);
            }
            else Assert.Equal(Expected(values.AsSpan(1, length), all), Words(store, other));
        }
    }

    // The table fills up with frames of all lengths and sparse ones beside them. Growth and a reset in between lose and revive nothing.
    [Fact]
    public void Growth_and_reset_keep_frames_exact()
    {
        FieldInfo slots = typeof(ValueStore).GetField("_envFrameSlots", Hidden)!;
        ValueStore store = Store(out uint[] values, 40);
        int before = ((Array)slots.GetValue(store)!).Length;
        var random = new Random(5);
        var made = new Dictionary<string, uint>();
        for (int i = 0; ((Array)slots.GetValue(store)!).Length <= before * 4; i++)
        {
            int length = random.Next(2, 33);
            uint reads = (uint)random.NextInt64() & (length == 32 ? uint.MaxValue : (1u << length) - 1);
            uint[] registers = new uint[length];
            for (int k = 0; k < length; k++) registers[k] = values[random.Next(40)];
            int room = store.EnvPool.Length - store.EnvPoolCount;
            uint env = store.TryRegisterFrame(registers, reads);
            uint[] expected = Expected(registers, reads);
            // Only a full pool leaves the frame to the caller, whose way makes the pool grow.
            Assert.Equal(room < length, env == ValueStore.EmptyEnv);
            if (env == ValueStore.EmptyEnv) env = store.EnvFrame(expected);
            Assert.Equal(expected, Words(store, env));
            string key = string.Join(',', expected);
            if (made.TryGetValue(key, out uint known)) Assert.Equal(known, env);
            else made.Add(key, env);
            if (i % 7 == 0) store.EnvFrameSparse([1, registers[0], 9, registers[1]]);
        }
        Assert.Equal(made.Count, new HashSet<uint>(made.Values).Count);
        foreach (var (key, env) in made) Assert.Equal(env, store.EnvFrame(Array.ConvertAll(key.Split(','), uint.Parse)));
        store.ResetSession();
        store.MkSort(LevelArena.Zero);
        uint first = store.MkNatSmall(77), second = store.MkNatSmall(78);
        int empty = store.EnvPoolCount;
        uint fresh = store.TryRegisterFrame([first, second, first, second, second], 31);
        Assert.Equal(empty + 5, store.EnvPoolCount);
        Assert.Equal([second, second, first, second, first], Words(store, fresh));
    }

    // The place and hash of a frame in the index.
    private static (int Place, uint Hash) Indexed(ValueStore store, uint env)
    {
        var slots = (Array)typeof(ValueStore).GetField("_envFrameSlots", Hidden)!.GetValue(store)!;
        Type kind = slots.GetType().GetElementType()!;
        Assert.NotEqual(ValueStore.EmptyEnv, env);
        for (int i = 0; i < slots.Length; i++)
        {
            object slot = slots.GetValue(i)!;
            if ((uint)kind.GetField("Id", Hidden)!.GetValue(slot)! == env)
                return (i, (uint)kind.GetField("Hash", Hidden)!.GetValue(slot)!);
        }
        throw new InvalidOperationException();
    }

    // The exact tables have no stamp. Reusing an id is safe only when its old
    // entry is gone. A reset that keeps levels must leave just those entries.
    [Theory]
    [InlineData(false, false)]
    [InlineData(false, true)]
    [InlineData(true, false)]
    public void An_index_keeps_exactly_the_ids_that_are_still_in_use(bool compact, bool levels)
    {
        var store = new ValueStore(2_048);
        var arena = new LevelArena();
        NameId[] names = [new(1)];
        const int Count = 4_000;
        uint first = store.MkNatSmall(11);
        for (int i = 1; i <= Count; i++)
        {
            uint arg = store.MkNatSmall((ulong)i + 1_000);
            _ = store.EnvFrame([first, arg]);
            uint list = store.InternLevelList1(arena.Literal(i));
            _ = store.InternSub(names, list);
        }

        int Occupied(string field)
        {
            var table = (Array)typeof(ValueStore).GetField(field, Hidden)!.GetValue(store)!;
            Type kind = table.GetType().GetElementType()!;
            Assert.Equal(8, System.Runtime.InteropServices.Marshal.SizeOf(kind));
            FieldInfo id = kind.GetField("Id", Hidden)!;
            int count = 0;
            foreach (object slot in table)
                if ((uint)id.GetValue(slot)! != 0) count++;
            return count;
        }

        Assert.Equal(Count, Occupied("_envFrameSlots"));
        Assert.Equal(Count, Occupied("_lvlListSlots"));
        Assert.Equal(Count, Occupied("_subSlots"));
        if (compact) store.ResetForCompaction();
        else store.ResetSession(keepLevels: levels);
        Assert.Equal(0, Occupied("_envFrameSlots"));
        Assert.Equal(levels ? Count : 0, Occupied("_lvlListSlots"));
        Assert.Equal(levels ? Count : 0, Occupied("_subSlots"));

        uint left = store.MkNatSmall(22);
        uint right = store.GetOrCreateLooseBVar(0);
        Assert.Equal(first, left);
        uint frame = store.EnvFrame([left, right]);
        Assert.Equal([left, right], Words(store, frame));
        Assert.True(store.Envs[frame].IsOpen);
        for (int i = Count; i > 0; i--)
        {
            uint list = store.InternLevelList1(arena.Literal(i));
            Assert.Equal((uint)(levels ? i : Count - i + 1), list);
            Assert.Equal(list, store.InternSub(names, list));
        }
        Assert.Equal(Count, Occupied("_lvlListSlots"));
        Assert.Equal(Count, Occupied("_subSlots"));
    }

    // Another environment stands where the frame belongs, under the same hash.
    // It begins with the same words, so only its length or kind tells it apart.
    [Theory]
    [InlineData(2, false)]
    [InlineData(5, false)]
    [InlineData(8, false)]
    [InlineData(13, false)]
    [InlineData(24, false)]
    [InlineData(2, true)]
    public void A_colliding_environment_of_another_length_or_kind_is_told_apart(int length, bool sparse)
    {
        ValueStore alone = Store(out uint[] values, 40);
        uint[] longer = values.AsSpan(0, length + 1).ToArray();
        if (sparse) longer = [1, values[0], 3, values[1]];
        uint[] registers = longer.AsSpan(0, length).ToArray();
        Array.Reverse(registers);
        uint all = (1u << length) - 1;
        (int place, uint hash) = Indexed(alone, alone.TryRegisterFrame(registers, all));

        ValueStore store = Store(out _, 40);
        uint other = sparse ? store.EnvFrameSparse(longer) : store.EnvFrame(longer);
        var slots = (Array)typeof(ValueStore).GetField("_envFrameSlots", Hidden)!.GetValue(store)!;
        object slot = slots.GetValue(Indexed(store, other).Place)!;
        slot.GetType().GetField("Hash", Hidden)!.SetValue(slot, hash);
        slots.SetValue(slot, place);

        uint env = store.TryRegisterFrame(registers, all);
        Assert.NotEqual(other, env);
        Assert.Equal(longer.AsSpan(0, length).ToArray(), Words(store, env));
        Assert.Equal(hash, Indexed(store, env).Hash);
        Assert.Equal(env, store.TryRegisterFrame(registers, all));
    }

    // A frame is open if one of the words it keeps is. A masked one does not count.
    [Theory]
    [InlineData(3)]
    [InlineData(6)]
    [InlineData(17)]
    public void Only_kept_words_make_a_frame_open(int length)
    {
        ValueStore store = Store(out uint[] values, 40);
        uint open = store.GetOrCreateLooseBVar(0);
        Assert.True(store.Nodes[open].IsOpen);
        for (int at = 0; at < length; at++)
        {
            uint[] registers = values.AsSpan(0, length).ToArray();
            registers[length - 1 - at] = open;
            uint all = (1u << length) - 1;
            Assert.True(store.Envs[store.TryRegisterFrame(registers, all)].IsOpen);
            Assert.False(store.Envs[store.TryRegisterFrame(registers, all & ~(1u << at))].IsOpen);
        }
    }
}
#endif
