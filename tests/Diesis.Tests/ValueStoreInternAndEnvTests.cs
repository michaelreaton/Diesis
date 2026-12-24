// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

#if DIESIS_V5
using System;
using System.Collections.Generic;
using System.Numerics;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// Collision, stale-ID, reset/compaction, rollback, sparse-graph-clear, and
/// Myers skew-binary jump-pointer tests for V5 <see cref="ValueStore"/> interning
/// tables and environment lookups.
/// </summary>
public sealed class ValueStoreInternAndEnvTests
{
    [Theory]
    [InlineData(false, 0, 65_536)]
    [InlineData(true, 0, 65_536)]
    [InlineData(false, 3, 512)]
    [InlineData(true, 3, 512)]
    public void Monomorphic_heads_survive_table_growth_but_not_id_reuse(bool compact, int shift, int boundary)
    {
        var store = new ValueStore(cacheShift: shift);
        var inside = new NameId(boundary - 1);
        var outside = new NameId(boundary);
        uint a = store.MkConstMono(inside);
        uint b = store.MkConstMono(outside);
        Assert.NotEqual(a, b);

        for (int i = 0; i < 2_000; ++i)
            store.MkConstMono(new NameId(boundary + i + 1));
        store.NextDeclaration();
        Assert.Equal(a, store.MkConst(inside, ValueStore.EmptyLevelList));
        Assert.Equal(b, store.MkConstMono(outside));
        uint levels = store.InternLevelList1(LevelArena.Zero);
        Assert.NotEqual(a, store.MkConst(inside, levels));

        if (compact) store.ResetForCompaction();
        else store.ResetSession();
        Assert.Equal(a, store.MkMVar(42));
        Assert.Equal(b, store.MkNatSmall(3));
        uint freshA = store.MkConstMono(inside);
        uint freshB = store.MkConstMono(outside);
        Assert.NotEqual(a, freshA);
        Assert.NotEqual(b, freshB);
        Assert.Equal(ValKind.NeuConst, store.Kind(freshA));
        Assert.Equal((uint)inside.Value, store.Nodes[freshA].A);
        Assert.Equal((uint)outside.Value, store.Nodes[freshB].A);
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void Sparse_value_ids_preserve_application_identity_until_reset(bool compact)
    {
        var store = new ValueStore();
        uint head = store.MkConstMono(new NameId(1));
        uint arg = store.MkNatSmall(2);
        uint first = store.MkApp2(head, arg, arg);
        uint prefix = store.MkApp1(head, arg);

        // These constants allocate ids without publishing value slots. Cross
        // several growth thresholds before publishing the next application.
        for (int i = 0; i < 40_000; ++i)
            store.MkConstMono(new NameId(i + 10));
        uint open = store.GetOrCreateCanonicalLocal(0, head);
        uint second = store.MkApp1(prefix, open);
        Assert.NotEqual(first, second);
        Assert.True(store.IsOpen(second));
        Assert.False(store.IsOpen(first));

        // Then drive the same table through growth with densely published keys.
        for (uint i = 0; i < 140_000; ++i)
            store.MkMVar(i);
        Assert.Equal(first, store.MkApp1(prefix, arg));
        Assert.Equal(second, store.InternApp2(head, arg, open, headClosed: true));
        Assert.Equal(prefix, store.MkApp1(head, arg));

        if (compact) store.ResetForCompaction();
        else store.ResetSession(maxRetainedValues: 4_096, compactNow: false);

        // Reuse the same head and argument ids. Neither the old id nor its
        // closed flag may survive. A new constant occupies the old app id.
        Assert.Equal(head, store.MkConstMono(new NameId(9)));
        Assert.Equal(arg, store.GetOrCreateCanonicalLocal(1, head));
        Assert.Equal(first, store.MkConstMono(new NameId(10)));
        uint newPrefix = store.MkApp1(head, arg);
        Assert.True(store.IsOpen(newPrefix));
        uint fresh = store.MkApp2(head, arg, arg);
        Assert.NotEqual(first, fresh);
        Assert.True(store.IsOpen(fresh));
        Assert.Equal(fresh, store.MkApp1(newPrefix, arg));
    }

    [Fact]
    public void Last_available_id_can_grow_the_table_and_reject_the_next_miss()
    {
        const int limit = 2_049;
        var store = new ValueStore(initialCapacity: 2_048, maxValues: limit);
        uint head = store.MkConstMono(new NameId(1));
        uint a = store.MkNatSmall(1);
        uint b = store.MkNatSmall(2);
        while (store.ValueCount < limit - 1)
            store.MkMVar((uint)store.ValueCount);
        uint last = store.InternApp3(head, a, b, a, headClosed: true);
        Assert.Equal((uint)limit - 1, last);
        int used = store.SpinePoolCount;
        Assert.Throws<BudgetExceededException>(() => store.MkApp(head, [a, b, b]));
        Assert.Equal(limit, store.ValueCount);
        Assert.Equal(used, store.SpinePoolCount);
        Assert.Equal(last, store.MkApp(head, [a, b, a]));
    }

    [Fact]
    public void Interned_slice_equality_checks_every_word_and_ignores_neighbors()
    {
        var stored = new uint[17];
        var probe = new uint[17];
        for (int i = 0; i < stored.Length; i++)
            stored[i] = (uint)i * 123456789u;

        for (int n = 0; n <= 12; n++)
        {
            ReadOnlySpan<uint> key = stored.AsSpan(1, n);
            Span<uint> other = probe.AsSpan(3, n);
            key.CopyTo(other);
            probe[2] = probe[n + 3] = uint.MaxValue;
            Assert.True(ValueStore.SameWords(key, other));
            for (int i = 0; i < n; i++)
            {
                other[i] ^= 0x80000000u;
                Assert.False(ValueStore.SameWords(key, other));
                other[i] = key[i];
            }
        }
    }

    private static uint StartHash(uint a, uint b)
        => BitOperations.Crc32C(unchecked(a * 0x9E3779B1u), b);

    private static uint Hash2(uint a, uint b)
    {
        uint h = unchecked((a * 0x9E3779B1u) ^ (b * 0x85EBCA77u));
        h ^= h >> 16;
        h *= 0x85EBCA6Bu;
        h ^= h >> 13;
        h *= 0xC2B2AE35u;
        return h ^ (h >> 16);
    }

    private static void DirtyHeap(int bytes)
    {
        for (int round = 0; round < 2; round++)
        {
            byte[] garbage = GC.AllocateUninitializedArray<byte>(bytes, pinned: round == 1);
            Array.Fill(garbage, (byte)0xA5);
            garbage = null!;
            GC.Collect();
            GC.WaitForPendingFinalizers();
        }
    }

    [Fact]
    public void ConstMono_hash_collisions_do_not_merge_and_survive_growth()
    {
        var store = new ValueStore();
        // Bucket hash for _constMonoSlots is (key ^ (key >> 11)) & mask.
        // Adding (k << 11) ^ k cancels in (key ^ (key >> 11)) for the low 11 bits,
        // forcing every generated NameId into the exact same bucket across 512, 1024, and 2048.
        const int baseKey = 17;
        var colliding = new List<int>();
        for (int k = 0; k < 32; k++)
            colliding.Add(baseKey ^ (k << 11) ^ k);

        // Verify all collide in initial 512-slot table (mask 511) and 2048-slot table (mask 2047).
        uint expectedBucket = (uint)(baseKey ^ (baseKey >> 11)) & 2047u;
        foreach (int key in colliding)
            Assert.Equal(expectedBucket, (uint)(key ^ (key >> 11)) & 2047u);

        var ids = new Dictionary<int, uint>();
        foreach (int key in colliding)
        {
            uint id = store.MkConstMono(new NameId(key));
            Assert.DoesNotContain(id, ids.Values);
            ids[key] = id;
            // MkConst with EmptyLevelList must route to the exact same monomorphic ID.
            Assert.Equal(id, store.MkConst(new NameId(key), ValueStore.EmptyLevelList));
        }

        // Force multiple _constMonoSlots growths (512 -> 1024 -> 2048 -> 4096).
        var extras = new uint[1_600];
        for (int i = 0; i < extras.Length; i++)
            extras[i] = store.MkConstMono(new NameId(100_000 + i));

        // Re-verify all colliding keys and extras after growth.
        foreach ((int key, uint expected) in ids)
        {
            Assert.Equal(expected, store.MkConstMono(new NameId(key)));
            Assert.Equal(expected, store.MkConst(new NameId(key), ValueStore.EmptyLevelList));
            ref readonly ValNode node = ref store.Nodes[expected];
            Assert.Equal(ValKind.NeuConst, node.Kind);
            Assert.Equal((uint)key, node.A);
            Assert.Equal(ValueStore.EmptyLevelList, node.B);
        }
        for (int i = 0; i < extras.Length; i++)
            Assert.Equal(extras[i], store.MkConstMono(new NameId(100_000 + i)));
    }

    [Fact]
    public void ForallConst_App1_and_App2_collisions_preserve_exact_equality_and_openness_across_growth()
    {
        var store = new ValueStore();
        uint closedHead = store.MkConstMono(new NameId(1));
        uint openArg = store.GetOrCreateCanonicalLocal(0, closedHead);
        Assert.True(store.Nodes[openArg].IsOpen);
        Assert.False(store.Nodes[closedHead].IsOpen);

        // Build a pool of distinct values to find genuine StartHash and App2 CRC32C collisions.
        uint[] vals = new uint[1_200];
        for (int i = 0; i < vals.Length; i++)
            vals[i] = store.MkConstMono(new NameId(10 + i));

        // 1. Find two distinct (a, b) pairs with identical StartHash(a, b) & 511 (colliding in _forallConstSlots and _app1Slots).
        var seen2 = new Dictionary<uint, (uint A, uint B)>();
        (uint A, uint B) p1 = default, p2 = default;
        bool found2 = false;
        for (int i = 0; i < 64 && !found2; i++)
        {
            for (int j = 0; j < 64 && !found2; j++)
            {
                uint bucket = StartHash(vals[i], vals[j]) & 1023u;
                if (seen2.TryGetValue(bucket, out var prev))
                {
                    p1 = prev;
                    p2 = (vals[i], vals[j]);
                    found2 = true;
                }
                else
                {
                    seen2[bucket] = (vals[i], vals[j]);
                }
            }
        }
        Assert.True(found2);

        uint fc1 = store.MkForallConst(p1.A, p1.B);
        uint fc2 = store.MkForallConst(p2.A, p2.B);
        Assert.NotEqual(fc1, fc2);
        Assert.Equal(fc1, store.MkForallConst(p1.A, p1.B));
        Assert.Equal(fc2, store.MkForallConst(p2.A, p2.B));

        uint fcOpen = store.MkForallConst(p1.A, openArg);
        Assert.True(store.Nodes[fcOpen].IsOpen);
        Assert.False(store.Nodes[fc1].IsOpen);

        uint a1x = store.MkApp1(p1.A, p1.B);
        uint a1y = store.MkApp1(p2.A, p2.B);
        Assert.NotEqual(a1x, a1y);
        Assert.Equal(a1x, store.MkApp(p1.A, [p1.B]));
        Assert.Equal(a1y, store.ConstantApplication(p2.A, [p2.B]));

        // 2. Find two distinct (h, a, b) triples with identical App2 hash mod 2048.
        var seen3 = new Dictionary<uint, (uint H, uint A, uint B)>();
        (uint H, uint A, uint B) t1 = default, t2 = default;
        bool found3 = false;
        for (int i = 0; i < 40 && !found3; i++)
        {
            for (int j = 0; j < 64 && !found3; j++)
            {
                uint bucket = BitOperations.Crc32C(StartHash(closedHead, vals[i]), vals[j]) & 2047u;
                if (seen3.TryGetValue(bucket, out var prev))
                {
                    t1 = prev;
                    t2 = (closedHead, vals[i], vals[j]);
                    found3 = true;
                }
                else
                {
                    seen3[bucket] = (closedHead, vals[i], vals[j]);
                }
            }
        }
        Assert.True(found3);

        // Test ExtendApp2 in-place sharing and exact identity with MkApp2 / MkApp / ConstantApplication.
        uint partial1 = store.MkApp1(t1.H, t1.A);
        int poolBeforeExtend = store.SpinePoolCount;
        uint app2First = store.MkApp1(partial1, t1.B);
        Assert.Equal(poolBeforeExtend + 1, store.SpinePoolCount);
        Assert.Equal(store.Nodes[partial1].B, store.Nodes[app2First].B);

        uint app2Second = store.MkApp2(t2.H, t2.A, t2.B);
        Assert.NotEqual(app2First, app2Second);
        Assert.Equal(app2First, store.MkApp2(t1.H, t1.A, t1.B));
        Assert.Equal(app2First, store.MkApp(t1.H, [t1.A, t1.B]));
        Assert.Equal(app2First, store.ConstantApplication(t1.H, [t1.A, t1.B]));
        Assert.Equal(app2Second, store.MkApp1(store.MkApp1(t2.H, t2.A), t2.B));

        uint app2Open = store.MkApp1(store.MkApp1(closedHead, vals[0]), openArg);
        Assert.True(store.Nodes[app2Open].IsOpen);
        Assert.Equal(app2Open, store.MkApp2(closedHead, vals[0], openArg));

        // 3. Force table growth on _forallConstSlots, _app1Slots, and _app2Slots and re-verify all entries.
        var fcGrow = new uint[700];
        var a1Grow = new uint[1_200];
        var a2Grow = new uint[2_200];
        for (int i = 0; i < fcGrow.Length; i++)
            fcGrow[i] = store.MkForallConst(vals[i], vals[(i + 1) % vals.Length]);
        for (int i = 0; i < a1Grow.Length; i++)
            a1Grow[i] = store.MkApp1(closedHead, vals[i]);
        for (int i = 0; i < a2Grow.Length; i++)
            a2Grow[i] = store.MkApp2(closedHead, vals[i / 64], vals[i % 64]);

        Assert.Equal(fc1, store.MkForallConst(p1.A, p1.B));
        Assert.Equal(fc2, store.MkForallConst(p2.A, p2.B));
        Assert.Equal(a1x, store.MkApp1(p1.A, p1.B));
        Assert.Equal(a1y, store.MkApp1(p2.A, p2.B));
        Assert.Equal(app2First, store.MkApp2(t1.H, t1.A, t1.B));
        Assert.Equal(app2Second, store.MkApp2(t2.H, t2.A, t2.B));
        for (int i = 0; i < fcGrow.Length; i++)
            Assert.Equal(fcGrow[i], store.MkForallConst(vals[i], vals[(i + 1) % vals.Length]));
        for (int i = 0; i < a1Grow.Length; i++)
            Assert.Equal(a1Grow[i], store.MkApp1(closedHead, vals[i]));
        for (int i = 0; i < a2Grow.Length; i++)
            Assert.Equal(a2Grow[i], store.MkApp2(closedHead, vals[i / 64], vals[i % 64]));
    }

    [Fact]
    public void InternApp3_InternSimple2_InternSimple3_and_InternLocal_collisions_never_merge()
    {
        var store = new ValueStore();
        uint head = store.MkConstMono(new NameId(1));
        uint a = store.MkConstMono(new NameId(2));
        uint b = store.MkConstMono(new NameId(3));

        // 1. Exact 32-bit SpineHash(head, 3) collision:
        // Choose c so Crc32C(seed, c) == 0 for two different middle arguments x != y.
        uint h0 = StartHash(3u, head);
        uint c1 = BitOperations.Crc32C(BitOperations.Crc32C(h0, a), b);
        uint c2 = BitOperations.Crc32C(BitOperations.Crc32C(h0, b), a);
        Assert.NotEqual(c1, c2);
        uint v1 = store.MkConstMono(new NameId(100));
        uint v2 = store.MkConstMono(new NameId(101));
        // Find two distinct (a_i, b_j, c_k) with identical full 32-bit SpineHash(head, 3) by CRC inversion.
        // For any state s, Crc32C(s, s) == 0 because Crc32C(s, x) = Crc32C(0, s ^ x).
        uint s1 = BitOperations.Crc32C(BitOperations.Crc32C(h0, v1), v2);
        uint s2 = BitOperations.Crc32C(BitOperations.Crc32C(h0, v2), v1);
        // Ensure values exist at ids >= max(s1, s2) isn't feasible for arbitrary 32-bit s1,
        // so construct an exact 32-bit collision in the 2nd & 3rd args using small ids via birthday search on 14-bit bucket.
        uint[] smallVals = new uint[300];
        for (int i = 0; i < smallVals.Length; i++)
            smallVals[i] = store.MkConstMono(new NameId(200 + i));

        var seenApp3 = new Dictionary<uint, (uint X, uint Y, uint Z)>();
        (uint X, uint Y, uint Z) app3A = default, app3B = default;
        bool foundApp3 = false;
        for (int i = 0; i < 40 && !foundApp3; i++)
        {
            for (int j = 0; j < 40 && !foundApp3; j++)
            {
                uint x = smallVals[i], y = smallVals[j], z = smallVals[(i + j) % 40];
                var sh = new ValueStore.SpineHash(head, 3);
                sh.Add(x);
                sh.Add(y);
                sh.Add(z);
                uint bucket = sh.Finish() & 4095u;
                if (seenApp3.TryGetValue(bucket, out var prev) && prev != (x, y, z))
                {
                    app3A = prev;
                    app3B = (x, y, z);
                    foundApp3 = true;
                }
                else
                {
                    seenApp3[bucket] = (x, y, z);
                }
            }
        }
        Assert.True(foundApp3);

        uint id3A = store.InternApp3(head, app3A.X, app3A.Y, app3A.Z);
        uint id3B = store.InternApp3(head, app3B.X, app3B.Y, app3B.Z);
        Assert.NotEqual(id3A, id3B);
        // Must match MkApp, ConstantApplication, and ExtendSpine (from 1+2 and 2+1).
        Assert.Equal(id3A, store.MkApp(head, [app3A.X, app3A.Y, app3A.Z]));
        Assert.Equal(id3A, store.ConstantApplication(head, [app3A.X, app3A.Y, app3A.Z]));
        Assert.Equal(id3A, store.MkApp2(store.MkApp1(head, app3A.X), app3A.Y, app3A.Z));
        Assert.Equal(id3A, store.MkApp1(store.MkApp2(head, app3A.X, app3A.Y), app3A.Z));
        Assert.Equal(id3B, store.MkApp(head, [app3B.X, app3B.Y, app3B.Z]));
        Assert.Equal(id3B, store.MkApp1(store.MkApp2(head, app3B.X, app3B.Y), app3B.Z));

        // 2. InternSimple2 (polymorphic NeuConst) exact CRC32C collision:
        // Hash is Crc32C(StartHash(NeuConst, name), lvlList).
        // With lvlList = StartHash(NeuConst, name), Crc32C(h, h) == 0; test bucket collision with valid level lists.
        uint lvl1 = store.InternLevelList([LevelArena.Zero]);
        uint lvl2 = store.InternLevelList([LevelArena.Zero, LevelArena.Zero]);
        var seenConst = new Dictionary<uint, (int Name, uint Lvl)>();
        (int Name, uint Lvl) cA = default, cB = default;
        bool foundConst = false;
        for (int n = 1; n < 20_000 && !foundConst; n++)
        {
            foreach (uint lvl in new[] { lvl1, lvl2 })
            {
                uint bucket = BitOperations.Crc32C(StartHash((uint)ValKind.NeuConst, (uint)n), lvl) & 4095u;
                if (seenConst.TryGetValue(bucket, out var prev) && prev != (n, lvl))
                {
                    cA = prev;
                    cB = (n, lvl);
                    foundConst = true;
                    break;
                }
                seenConst[bucket] = (n, lvl);
            }
        }
        Assert.True(foundConst);
        uint pcA = store.MkConst(new NameId(cA.Name), cA.Lvl);
        uint pcB = store.MkConst(new NameId(cB.Name), cB.Lvl);
        Assert.NotEqual(pcA, pcB);
        Assert.Equal(pcA, store.MkConst(new NameId(cA.Name), cA.Lvl));
        Assert.Equal(pcB, store.MkConst(new NameId(cB.Name), cB.Lvl));

        // 3. InternSimple3 (MkProj) bucket collision and openness propagation.
        uint openTarget = store.GetOrCreateCanonicalLocal(0, head);
        uint projClosed = store.MkProj(new NameId(42), 0, head);
        uint projOpen = store.MkProj(new NameId(42), 0, openTarget);
        Assert.NotEqual(projClosed, projOpen);
        Assert.False(store.Nodes[projClosed].IsOpen);
        Assert.True(store.Nodes[projOpen].IsOpen);
        Assert.Equal(projClosed, store.MkProj(new NameId(42), 0, head));
        Assert.Equal(projOpen, store.MkProj(new NameId(42), 0, openTarget));

        // 4. InternLocal Hash2 bucket collision + survival across _canonLocalSlots growth.
        var seenLocal = new Dictionary<uint, uint>();
        uint idxA = 0, idxB = 0;
        bool foundLocal = false;
        for (uint i = 0; i < 4096 && !foundLocal; i++)
        {
            uint bucket = Hash2(i, head) & 511u;
            if (seenLocal.TryGetValue(bucket, out uint prev))
            {
                idxA = prev;
                idxB = i;
                foundLocal = true;
            }
            else
            {
                seenLocal[bucket] = i;
            }
        }
        Assert.True(foundLocal);
        uint locA = store.GetOrCreateCanonicalLocal(idxA, head);
        uint locB = store.GetOrCreateCanonicalLocal(idxB, head);
        uint looseA = store.GetOrCreateLooseBVar(idxA);
        uint extA = store.GetOrCreateExternalFVar(idxA, head);
        Assert.NotEqual(locA, locB);
        Assert.NotEqual(locA, looseA);
        Assert.NotEqual(locA, extA);

        // Force both _valSlots and _canonLocalSlots growth and re-verify everything.
        for (uint i = 0; i < 3_000; i++)
        {
            store.MkProj(new NameId(500 + (int)i), i % 3, head);
            store.GetOrCreateCanonicalLocal(10_000 + i, head);
        }
        Assert.Equal(id3A, store.InternApp3(head, app3A.X, app3A.Y, app3A.Z));
        Assert.Equal(id3B, store.InternApp3(head, app3B.X, app3B.Y, app3B.Z));
        Assert.Equal(pcA, store.MkConst(new NameId(cA.Name), cA.Lvl));
        Assert.Equal(pcB, store.MkConst(new NameId(cB.Name), cB.Lvl));
        Assert.Equal(locA, store.GetOrCreateCanonicalLocal(idxA, head));
        Assert.Equal(locB, store.GetOrCreateCanonicalLocal(idxB, head));
        Assert.Equal(looseA, store.GetOrCreateLooseBVar(idxA));
        Assert.Equal(extA, store.GetOrCreateExternalFVar(idxA, head));
    }

    [Theory]
    [InlineData(0)] // ResetSession without trim
    [InlineData(1)] // ResetSession with aggressive trim
    [InlineData(2)] // ResetForCompaction
    public void Reset_and_compaction_expire_interned_values_and_small_nats_without_stale_ids(int mode)
    {
        DirtyHeap(4 << 20);
        var store = new ValueStore();

        void Reset()
        {
            if (mode == 0) store.ResetSession();
            else if (mode == 1) store.ResetSession(maxRetainedValues: 256, compactNow: true);
            else store.ResetForCompaction();
        }

        // Round 1: populate every table, grow past trim thresholds, and dirty memos.
        uint c1 = store.MkConstMono(new NameId(1));
        uint c2 = store.MkConstMono(new NameId(2));
        uint fc = store.MkForallConst(c1, c2);
        uint a1 = store.MkApp1(c1, c2);
        uint a2 = store.MkApp2(c1, c2, fc);
        uint a3 = store.InternApp3(c1, c2, fc, a1);
        uint loc = store.GetOrCreateCanonicalLocal(3, c1);
        uint n0 = store.MkNatSmall(0);
        uint n63 = store.MkNatSmall(63);
        uint n64 = store.MkNatSmall(64);
        store.PutEvalClosed(new ExprId(7), ValueStore.EmptySub, a2);

        for (int i = 0; i < 1_000; i++)
        {
            uint ci = store.MkConstMono(new NameId(100 + i));
            store.MkForallConst(c1, ci);
            store.MkApp1(c1, ci);
            store.MkApp2(c1, c2, ci);
        }

        // Stamp memos on all Round 1 values.
        foreach (uint id in new[] { c1, c2, fc, a1, a2, a3, loc, n0, n63, n64 })
        {
            ref ValMemo m = ref store.Memos[id];
            m.WhnfPlus1 = 0xDEAD_0001u;
            m.TypePlus1 = 0xDEAD_0002u;
        }

        Reset();

        // EvalClosed must not return stale value from Round 1.
        Assert.False(store.TryGetEvalClosed(new ExprId(7), ValueStore.EmptySub, out _));

        // Round 2: insert in a completely different order so fresh IDs differ from Round 1.
        // If any stale epoch entry survived, it would return an out-of-range or mismatched Node!
        uint r2n63 = store.MkNatSmall(63);
        uint r2n64 = store.MkNatSmall(64);
        uint r2n0 = store.MkNatSmall(0);
        uint r2c2 = store.MkConstMono(new NameId(2));
        uint r2c1 = store.MkConstMono(new NameId(1));
        uint r2fc = store.MkForallConst(r2c1, r2c2);
        uint r2a1 = store.MkApp1(r2c1, r2c2);
        uint r2a2 = store.MkApp2(r2c1, r2c2, r2fc);
        uint r2a3 = store.InternApp3(r2c1, r2c2, r2fc, r2a1);
        uint r2loc = store.GetOrCreateCanonicalLocal(3, r2c1);

        // Every fresh ID must be < NodeCount and have clean metadata and memos.
        uint[] fresh = [r2n63, r2n64, r2n0, r2c2, r2c1, r2fc, r2a1, r2a2, r2a3, r2loc];
        foreach (uint id in fresh)
        {
            Assert.True(id > 0 && id < (uint)store.ValueCount);
            Assert.Equal(0u, store.Memos[id].WhnfPlus1);
            if (id != r2loc)
                Assert.Equal(0u, store.Memos[id].TypePlus1);
        }

        Assert.Equal(ValKind.LitNatSmall, store.Nodes[r2n0].Kind);
        Assert.Equal(0u, store.Nodes[r2n0].A);
        Assert.Equal(ValKind.LitNatSmall, store.Nodes[r2n63].Kind);
        Assert.Equal(63u, store.Nodes[r2n63].A);
        Assert.Equal(ValKind.LitNatSmall, store.Nodes[r2n64].Kind);
        Assert.Equal(64u, store.Nodes[r2n64].A);
        Assert.Equal(r2n0, store.MkNatSmall(0));
        Assert.Equal(r2n63, store.MkNatSmall(63));
        Assert.Equal(r2n64, store.MkNatSmall(64));
        Assert.Equal(r2c1, store.MkConstMono(new NameId(1)));
        Assert.Equal(r2fc, store.MkForallConst(r2c1, r2c2));
        Assert.Equal(r2a1, store.MkApp1(r2c1, r2c2));
        Assert.Equal(r2a2, store.MkApp2(r2c1, r2c2, r2fc));
        Assert.Equal(r2a3, store.MkApp(r2c1, [r2c2, r2fc, r2a1]));
        Assert.Equal(r2loc, store.GetOrCreateCanonicalLocal(3, r2c1));
    }

    [Theory]
    [InlineData(12, false)]     // Sparse clear on both _graphIndex and _recentClosure
    [InlineData(250, false)]    // Sparse clear on _graphIndex, full/sparse boundary on _recentClosure
    [InlineData(3_000, false)]  // Full clear on both after GrowGraph
    [InlineData(12, true)]      // Sparse clear via ResetForCompaction
    [InlineData(3_000, true)]   // Full clear via ResetForCompaction
    public void Sparse_and_full_graph_reset_leave_no_stale_closures_or_recent_entries(int closureCount, bool compaction)
    {
        var store = new ValueStore();
        var keys = new (ExprId Expr, uint Env, uint Sub)[closureCount];

        for (int i = 0; i < closureCount; i++)
        {
            var expr = new ExprId((uint)(i + 1));
            uint env = (i & 1) == 0 ? (uint)(i + 1) : ((uint)(i + 1) | ValueStore.CaptureTag);
            uint sub = (uint)(i % 5);
            keys[i] = (expr, env, sub);

            Assert.Equal(0, store.FindClosure(expr, env, sub, out uint bucket));
            int id = (i & 1) == 0
                ? store.AddClosure(expr, env, sub, bucket)
                : store.AddClosureNoRecent(expr, env, sub, bucket);
            Assert.True(id > 0);
            store.ForceClosure(id, (uint)(i + 10));
            store.CheckClosure(id, (uint)(i + 20), 1, 0);
        }

        // Verify hits before reset.
        for (int i = 0; i < closureCount; i++)
        {
            var (expr, env, sub) = keys[i];
            int found = store.FindClosure(expr, env, sub, out _);
            Assert.True(found > 0);
            Assert.Equal((uint)(i + 11), store.Graph[found].ValuePlusOne);
            Assert.Equal((uint)(i + 20), store.Graph[found].CheckedType);
            Assert.True(store.MayHaveCheckedOpen(expr));
        }

        if (compaction) store.ResetForCompaction();
        else store.ResetSession();

        // After reset, NO stale closures, recent entries, or checked-open bits may remain.
        for (int i = 0; i < closureCount; i++)
        {
            var (expr, env, sub) = keys[i];
            Assert.Equal(0, store.FindClosure(expr, env, sub, out _));
            Assert.Equal(0, store.RecentClosure(expr, sub));
            Assert.False(store.MayHaveCheckedOpen(expr));
        }

        // Re-inserting one key must start completely fresh with empty ValuePlusOne and CheckedType.
        var first = keys[0];
        Assert.Equal(0, store.FindClosure(first.Expr, first.Env, first.Sub, out uint b0));
        int freshId = store.AddClosure(first.Expr, first.Env, first.Sub, b0);
        Assert.Equal(1, freshId);
        Assert.Equal(0u, store.Graph[freshId].ValuePlusOne);
        Assert.Equal(0u, store.Graph[freshId].CheckedType);
    }

    [Fact]
    public void Myers_jump_pointers_match_linear_lookup_across_deep_chains_frames_and_branches()
    {
        DirtyHeap(4 << 20);
        var store = new ValueStore();

        const int totalVals = 220;
        uint[] vals = new uint[totalVals];
        for (int i = 0; i < totalVals; i++)
            vals[i] = i == 77
                ? store.GetOrCreateCanonicalLocal(0, store.MkConstMono(new NameId(1)))
                : store.MkConstMono(new NameId(10 + i));

        // 1. Deep push chain over EmptyEnv, dense frames (1, 5, 17), and sparse frame (with narrow + wide indices).
        uint dense1 = store.EnvFrame([vals[0]]);
        uint dense5 = store.EnvFrame(vals.AsSpan(0, 5));
        uint dense17 = store.EnvFrame(vals.AsSpan(0, 17));
        uint sparse = store.EnvFrameSparse([0u, vals[1], 3u, vals[2], 28u, vals[3], 35u, vals[4]]);

        (uint RootEnv, Dictionary<uint, uint> BaseMap, uint MaxBaseIdx)[] roots =
        [
            (ValueStore.EmptyEnv, new Dictionary<uint, uint>(), 0u),
            (dense1, new Dictionary<uint, uint> { [0] = vals[0] }, 1u),
            (dense5, new Dictionary<uint, uint> { [0] = vals[0], [1] = vals[1], [2] = vals[2], [3] = vals[3], [4] = vals[4] }, 5u),
            (dense17, BuildDenseMap(vals, 17), 17u),
            (sparse, new Dictionary<uint, uint> { [0] = vals[1], [3] = vals[2], [28] = vals[3], [35] = vals[4] }, 36u),
        ];

        foreach (var (rootEnv, baseMap, maxBaseIdx) in roots)
        {
            uint env = rootEnv;
            var pushed = new List<uint>();

            for (int depth = 0; depth <= 140; depth++)
            {
                if (depth > 0)
                {
                    uint v = vals[(depth * 3) % totalVals];
                    env = store.EnvPush(env, v);
                    pushed.Add(v);
                }

                // Check at selected depths (every depth <= 35, then every 7th) for fast runtime + complete coverage.
                if (depth > 35 && depth % 7 != 0 && depth != 140) continue;

                uint checkLimit = (uint)depth + maxBaseIdx + 3;
                for (uint idx = 0; idx < checkLimit; idx++)
                {
                    bool expectedOk = TryLinearLookup(pushed, baseMap, idx, out uint expectedVal);
                    bool actualOk = store.TryEnvLookup(env, idx, out uint actualVal);
                    Assert.Equal(expectedOk, actualOk);
                    if (expectedOk)
                    {
                        Assert.Equal(expectedVal, actualVal);
                        Assert.Equal(expectedVal, store.EnvLookup(env, idx));
                    }
                    else
                    {
                        Assert.Equal(0u, actualVal);
                        Assert.Throws<TypeCheckException>(() => store.EnvLookup(env, idx));
                    }
                }

                // Check TryEnvLookup2 across pairs spanning bvar 0, bvar 1, cached reads, jumps, and frames.
                uint[] probeIndices = [0u, 1u, 2u, 3u, 7u, 15u, 31u, (uint)depth, (uint)depth + 3u, checkLimit];
                for (int i = 0; i < probeIndices.Length; i++)
                {
                    for (int j = i + 1; j < probeIndices.Length; j++)
                    {
                        uint first = probeIndices[i];
                        uint last = probeIndices[j];
                        if (first >= last) continue;
                        bool ok0 = TryLinearLookup(pushed, baseMap, first, out uint e0);
                        bool ok1 = TryLinearLookup(pushed, baseMap, last, out uint e1);
                        bool expectedBoth = ok0 && ok1;
                        bool actualBoth = store.TryEnvLookup2(env, first, last, out uint a0, out uint a1);
                        Assert.Equal(expectedBoth, actualBoth);
                        if (expectedBoth)
                        {
                            Assert.Equal(e0, a0);
                            Assert.Equal(e1, a1);
                        }
                    }
                }
            }
        }

        // 2. Branching push tree: multiple siblings under the same parent (exercises FirstChild + _pushIndex overflow).
        uint trunk = ValueStore.EmptyEnv;
        for (int i = 0; i < 40; i++)
            trunk = store.EnvPush(trunk, vals[i]);

        uint branchA = trunk;
        uint branchB = trunk;
        uint branchC = trunk;
        for (int i = 0; i < 25; i++)
        {
            branchA = store.EnvPush(branchA, vals[50 + i]);
            branchB = store.EnvPush(branchB, vals[90 + i]);
            branchC = store.EnvPush(branchC, vals[130 + i]);
        }

        // Verify openness: vals[77] is open, so branchB (which pushes vals[90..114]) is closed unless trunk had 77,
        // while a branch pushing vals[77] must be open.
        Assert.False(store.Envs[branchA].IsOpen);
        uint openBranch = store.EnvPush(branchA, vals[77]);
        Assert.True(store.Envs[openBranch].IsOpen);
        uint openChild = store.EnvPush(openBranch, vals[0]);
        Assert.True(store.Envs[openChild].IsOpen);

        for (uint idx = 0; idx < 65; idx++)
        {
            uint expA = idx < 25 ? vals[50 + 24 - (int)idx] : vals[39 - (int)(idx - 25)];
            uint expB = idx < 25 ? vals[90 + 24 - (int)idx] : vals[39 - (int)(idx - 25)];
            uint expC = idx < 25 ? vals[130 + 24 - (int)idx] : vals[39 - (int)(idx - 25)];
            Assert.Equal(expA, store.EnvLookup(branchA, idx));
            Assert.Equal(expB, store.EnvLookup(branchB, idx));
            Assert.Equal(expC, store.EnvLookup(branchC, idx));
        }
    }

    [Fact]
    public void Checker_rollback_and_withdrawal_do_not_leak_monomorphic_constants_or_checked_open_types()
    {
        var f = new Fixture();
        ExprArena a = f.Arena;
        ExprId P = f.C("P");
        ExprId Q = f.C("Q");
        ExprId F3 = f.C("F3");
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("P"), [], f.Prop, null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("Q"), [], f.Prop, null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("F3"), [],
            f.Arrow(f.Prop, f.Arrow(f.Prop, f.Arrow(f.Prop, f.Prop))), null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("p1"), [], a.App(a.App(a.App(F3, P), Q), P), null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("p2"), [], a.App(a.App(a.App(F3, Q), P), Q), null);

        // Monomorphic definition returning F3 P Q P.
        ExprId target1 = a.App(a.App(a.App(F3, P), Q), P);
        ExprId target2 = a.App(a.App(a.App(F3, Q), P), Q);
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("sel"), [], f.Prop, target1);

        // Open body under a binder so TryInferCheckOpen / MayHaveCheckedOpen is exercised.
        ExprId goal = f.Arrow(f.Prop, f.C("sel"));
        ExprId proof1 = a.Lam(f.N("x"), f.Prop, f.C("p1"));
        ExprId proof2 = a.Lam(f.N("x"), f.Prop, f.C("p2"));

        var vc = new ValueChecker(f.Tc, f.Env, a, f.Levels);
        void Check(ExprId ty, ExprId val) =>
            vc.CheckDeclaration(ConstantKind.Theorem, f.N("thm"), [], ty, val,
                f.Env.NextOrder, f.Env.NextOrder, 0, null, 0, null, null, null, null, NameId.Anonymous, NameId.Anonymous);

        // Valid check succeeds; wrong proof fails and rolls back cleanly.
        Check(goal, proof1);
        Assert.Throws<TypeCheckException>(() => Check(goal, proof2));

        // Withdraw monomorphic constant 'sel' and redefine it to target2.
        f.Env.Withdraw(f.N("sel"));
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("sel"), [], f.Prop, target2);

        // Stale _constMonoSlots or MayHaveCheckedOpen entries must not allow proof1 or block proof2.
        Assert.Throws<TypeCheckException>(() => Check(goal, proof1));
        Check(goal, proof2);
    }

    private sealed class Fixture
    {
        public NameTable Names { get; } = new();
        public LevelArena Levels { get; } = new();
        public ExprArena Arena { get; }
        public Env Env { get; } = new();
        public TypeChecker Tc { get; }

        public Fixture()
        {
            Arena = new ExprArena(Levels);
            Tc = new TypeChecker(Env, Arena) { MotiveUniverse = Names.FromParts("u"), UseValueChecker = true };
        }

        public ExprId Prop => Arena.Sort(LevelArena.Zero);
        public NameId N(string s) => Names.FromParts(s);
        public ExprId C(string s) => Arena.Const(N(s), ReadOnlySpan<LevelId>.Empty);
        public ExprId Arrow(ExprId a, ExprId b) => Arena.Forall(N("_"), a, b);
    }

    private static Dictionary<uint, uint> BuildDenseMap(uint[] vals, int count)
    {
        var map = new Dictionary<uint, uint>(count);
        for (int i = 0; i < count; i++) map[(uint)i] = vals[i];
        return map;
    }

    private static bool TryLinearLookup(List<uint> pushed, Dictionary<uint, uint> baseMap, uint idx, out uint value)
    {
        if (idx < (uint)pushed.Count)
        {
            value = pushed[pushed.Count - 1 - (int)idx];
            return true;
        }
        return baseMap.TryGetValue(idx - (uint)pushed.Count, out value);
    }
}
#endif
