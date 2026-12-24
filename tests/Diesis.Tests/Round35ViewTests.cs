// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

#if DIESIS_V5
using System;
using System.Collections.Generic;
using System.Numerics;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// Views, copied bindings and comparisons of whole environments, each set beside a list of the
/// bindings that the environment was built from.
/// </summary>
public sealed class Round35ViewTests
{
    private const uint Untouched = 0xDEAD_BEEF;

    // An environment and what each of its variables stands for. Zero marks a missing one.
    private sealed record Case(uint Env, uint[] Bindings, bool Sparse, int Pushes);

    // A frame of the wanted kind under some pushes. Values repeat, so different
    // environments agree on many positions.
    private static Case Build(ValueStore store, Random random, int pushes, int kind)
    {
        uint Value() => store.MkNatSmall((ulong)random.Next(3));
        uint env = ValueStore.EmptyEnv;
        uint[] frame = [];
        if (kind == 1)
        {
            frame = new uint[random.Next(1, 90)];
            for (int i = 0; i < frame.Length; i++) frame[i] = Value();
            env = store.EnvFrame(frame);
        }
        else if (kind == 2)
        {
            frame = new uint[90];
            var pairs = new List<uint>();
            for (uint at = (uint)random.Next(3); at < frame.Length; at += (uint)random.Next(1, 1 + random.Next(1, 12)))
            {
                frame[at] = Value();
                pairs.AddRange([at, frame[at]]);
            }
            env = store.EnvFrameSparse(pairs.ToArray());
        }
        var bindings = new uint[pushes + frame.Length];
        frame.CopyTo(bindings, pushes);
        for (int i = pushes - 1; i >= 0; i--) env = store.EnvPush(env, bindings[i] = Value());
        return new Case(env, bindings, kind == 2, pushes);
    }

    private static uint At(Case c, int i) => i < c.Bindings.Length ? c.Bindings[i] : 0;

    private static readonly int[] Depths = [0, 1, 2, 7, 8, 9, 15, 16, 17, 40, 63, 64, 65, 130];

    private static List<Case> Cases(ValueStore store, Random random)
    {
        store.MkSort(LevelArena.Zero);
        var cases = new List<Case>();
        foreach (int pushes in Depths)
            for (int kind = pushes == 0 ? 1 : 0; kind < 3; kind++) cases.Add(Build(store, random, pushes, kind));
        return cases;
    }

    [Theory]
    [InlineData(1)]
    [InlineData(2)]
    public void A_view_holds_every_push_and_the_frame_below(int seed)
    {
        var random = new Random(seed);
        var store = new ValueStore();
        List<Case> cases = Cases(store, random);
        for (int round = 0; round < 600; round++)
        {
            Case c = cases[random.Next(cases.Count)];
            if (c.Pushes == 0) continue;
            if (store.FlatEnvId != c.Env) store.SyncFlatEnv(c.Env);
            Assert.Equal(c.Env, store.FlatEnvId);
            Assert.InRange(store.FlatPushLen, 1, c.Pushes);
            for (int i = 0; i < store.FlatPushLen; i++) Assert.Equal(c.Bindings[i], store.FlatPool[store.FlatTop - i]);
            // Every read goes on from the view into what lies below.
            for (int i = 0; i < c.Bindings.Length + 2; i++)
            {
                Assert.Equal(At(c, i) != 0, store.TryEnvLookup(c.Env, (uint)i, out uint value));
                if (At(c, i) != 0) Assert.Equal(At(c, i), value);
            }
        }
    }

    [Theory]
    [InlineData(0)]
    [InlineData(64)]
    public void Copied_bindings_are_exact_and_stay_inside_the_room(int room)
    {
        var random = new Random(3);
        var store = new ValueStore();
        List<Case> cases = Cases(store, random);
        for (int round = 0; round < 6_000; round++)
        {
            Case c = cases[random.Next(cases.Count)];
            int count = random.Next(0, 65);
            var target = new uint[80];
            Array.Fill(target, Untouched);
            if (round % 3 == 0 && c.Pushes != 0 && store.FlatEnvId != c.Env) store.SyncFlatEnv(c.Env);
            // A sparse frame is refused as soon as one of its bindings is wanted.
            bool possible = c.Sparse ? count <= c.Pushes && c.Pushes != 0 : count <= c.Bindings.Length;
            Assert.Equal(possible, store.TryReadBindings(c.Env, ref target[8], count, room));
            if (possible) for (int i = 0; i < count; i++) Assert.Equal(c.Bindings[i], target[8 + count - 1 - i]);
            Assert.Equal(-1, target.AsSpan(0, 8).IndexOfAnyExcept(Untouched));
            Assert.Equal(-1, target.AsSpan(8 + Math.Max(count, room)).IndexOfAnyExcept(Untouched));
        }
    }

    [Theory]
    [InlineData(4)]
    [InlineData(5)]
    public void Environments_agree_only_when_every_wanted_binding_is_there_and_equal(int seed)
    {
        var random = new Random(seed);
        var store = new ValueStore();
        List<Case> cases = Cases(store, random);
        int agreed = 0, differed = 0;
        for (int round = 0; round < 40_000; round++)
        {
            Case a = cases[random.Next(cases.Count)], b = cases[random.Next(cases.Count)];
            if (a.Env == b.Env) continue;
            ulong support = 0;
            for (int bits = random.Next(1, 6); bits > 0; bits--) support |= 1UL << random.Next(64);
            if (round % 2 == 0)
            {
                // Keep what is equal, and add at most one position that is not.
                for (int i = 0; i < 64; i++) if (At(a, i) == 0 || At(a, i) != At(b, i)) support &= ~(1UL << i);
                if (round % 4 == 0) support |= 1UL << random.Next(64);
            }
            bool expected = true;
            for (ulong m = support; m != 0; m &= m - 1)
            {
                int i = BitOperations.TrailingZeroCount(m);
                expected &= At(a, i) != 0 && At(a, i) == At(b, i);
            }
            // Two different environments may share their outer part, which stands for
            // itself. A variable missing from both is never found equal by value.
            Assert.Equal(expected, store.EnvsAgreeOnWideSupport(a.Env, b.Env, [support]));
            Assert.Equal(expected, store.EnvsAgreeOnWideSupport(a.Env, b.Env, [support, 0]));
            if (expected) agreed++; else differed++;
        }
        Assert.True(agreed > 1_000 && differed > 1_000, $"{agreed} {differed}");
    }

    [Theory]
    [InlineData(6)]
    [InlineData(7)]
    public void Values_behind_the_bitmap_of_a_sparse_frame_are_found_or_refused(int seed)
    {
        var random = new Random(seed);
        var store = new ValueStore();
        List<Case> cases = Cases(store, random).FindAll(c => c.Sparse);
        int read = 0, refused = 0;
        for (int round = 0; round < 20_000; round++)
        {
            Case c = cases[random.Next(cases.Count)];
            ulong support = (ulong)random.NextInt64() << 1 ^ (ulong)random.NextInt64();
            if (round % 2 == 0)
                for (int i = 0; i < 64; i++) if (At(c, i) == 0) support &= ~(1UL << i);
            if (round % 8 == 0) support |= 1UL << random.Next(64);
            for (int thin = random.Next(4); thin > 0; thin--) support &= (ulong)random.NextInt64() << 1 ^ (ulong)random.NextInt64();
            if (support == 0) continue;
            int count = BitOperations.PopCount(support), n = 0;
            var expected = new uint[count];
            for (ulong m = support; m != 0; m &= m - 1) expected[n++] = At(c, BitOperations.TrailingZeroCount(m));
            bool complete = Array.IndexOf(expected, 0u) < 0;
            var target = new uint[count + 1];
            Array.Fill(target, Untouched);
            Assert.Equal(complete, store.TryReadValues(c.Env, support, ref target[0]));
            Assert.Equal(Untouched, target[count]);
            if (complete) Assert.Equal(expected, target.AsSpan(0, count).ToArray());
            Assert.Equal(complete, store.FindOrAddCaptured(9, c.Env, support, create: true) > 0);
            if (complete) read++; else refused++;
        }
        Assert.True(read > 1_000 && refused > 1_000, $"{read} {refused}");
    }
}
#endif
