// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Buffers.Binary;
using System.IO;
using System.Runtime.CompilerServices;
using System.Runtime.InteropServices;
using System.Runtime.Intrinsics;
using System.Runtime.Intrinsics.X86;
using System.Threading;
using Microsoft.Win32.SafeHandles;

namespace Diesis.Cli.Changed;

/// <summary>
/// The SHA-256 of every 64 KiB of some data. Two pieces of data of one length with the same digests
/// are the same bytes, and where they differ the first digest that differs says from where on.
/// </summary>
/// <remarks>
/// Every digest is plain SHA-256, whoever computes it. A processor without instructions for SHA-256
/// takes four times as long with one block after another as with eight side by side, so there the
/// eight leaves of a group are hashed together.
/// </remarks>
internal static class LeafDigests
{
    public const int LeafBytes = 1 << 16;
    public const int GroupLeaves = 8;
    public const int GroupBytes = LeafBytes * GroupLeaves;

    public static int CountFor(long bytes, int leafBytes = LeafBytes) => checked((int)((bytes + leafBytes - 1) / leafBytes));

    /// <summary>Whether eight leaves are hashed side by side here.</summary>
    internal static bool SideBySide { get; } =
        Vector256.IsHardwareAccelerated && !(X86Base.IsSupported && (X86Base.CpuId(7, 0).Ebx & (1 << 29)) != 0);

    /// <summary>The digests of data that begins at a leaf, one for each leaf begun.</summary>
    public static void Hash(ReadOnlySpan<byte> data, Span<Fingerprint> digests, int leafBytes = LeafBytes)
    {
        int leaf = 0, groupBytes = leafBytes * GroupLeaves;
        if (SideBySide)
            for (; data.Length - (long)leaf * leafBytes >= groupBytes; leaf += GroupLeaves)
                HashEight(data.Slice(leaf * leafBytes, groupBytes), digests.Slice(leaf, GroupLeaves));
        for (; (long)leaf * leafBytes < data.Length; leaf++)
            digests[leaf] = Fingerprint.Of(data.Slice(leaf * leafBytes, Math.Min(leafBytes, data.Length - leaf * leafBytes)));
    }

    /// <summary>
    /// How many leaves of a file, from its beginning on, are the ones with these digests. Their
    /// digests, and maybe some after them, are in <paramref name="digests"/> then.
    /// </summary>
    public static int CountSame(SafeFileHandle file, long length, ReadOnlyMemory<Fingerprint> recorded, Fingerprint[] digests, int jobs)
    {
        int same = Math.Min(digests.Length, recorded.Length);
        int next = -GroupLeaves;
        Workers.Run(jobs, _ =>
        {
            byte[] buffer = GC.AllocateUninitializedArray<byte>(GroupBytes);
            int leaf;
            while ((leaf = Interlocked.Add(ref next, GroupLeaves)) < Volatile.Read(ref same))
            {
                long at = (long)leaf * LeafBytes;
                Span<byte> part = buffer.AsSpan(0, (int)Math.Min(GroupBytes, length - at));
                ReadExactly(file, part, at);
                Span<Fingerprint> found = digests.AsSpan(leaf, CountFor(part.Length));
                Hash(part, found);
                int equal = found.CommonPrefixLength(recorded.Span.Slice(leaf, Math.Min(found.Length, recorded.Length - leaf)));
                int seen;
                while (leaf + equal < (seen = Volatile.Read(ref same)) && equal < found.Length)
                    if (Interlocked.CompareExchange(ref same, leaf + equal, seen) == seen) break;
            }
        });
        return same;
    }

    public static void ReadExactly(SafeFileHandle file, Span<byte> into, long at)
    {
        while (into.Length > 0)
        {
            int read = RandomAccess.Read(file, into, at);
            if (read == 0) throw new EndOfStreamException("the file became shorter while it was read");
            into = into[read..];
            at += read;
        }
    }

    // ---- eight messages of one length side by side (FIPS 180-4) -----------------------------

    private static ReadOnlySpan<uint> RoundConstants =>
    [
        0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
        0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
        0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
        0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
        0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
        0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
        0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
        0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
    ];

    private static ReadOnlySpan<uint> InitialState =>
        [0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19];

    internal static void HashEight(ReadOnlySpan<byte> data, Span<Fingerprint> digests)
    {
        if (data.Length % (64 * GroupLeaves) != 0 || digests.Length < GroupLeaves)
            throw new ArgumentException("Eight messages of whole blocks are needed.", nameof(data));
        int length = data.Length / GroupLeaves;
        Span<Vector256<uint>> state = stackalloc Vector256<uint>[8];
        for (int i = 0; i < 8; i++) state[i] = Vector256.Create(InitialState[i]);
        Span<Vector256<uint>> w = stackalloc Vector256<uint>[16];
        for (int at = 0; at < length; at += 64)
        {
            LoadWords(data, length, at, w);
            LoadWords(data, length, at + 32, w[8..]);
            Compress(state, w);
        }

        // The padding of a message of whole blocks is one more block, the same for all eight.
        w.Clear();
        w[0] = Vector256.Create(0x80000000u);
        w[14] = Vector256.Create((uint)((ulong)length >> 29));
        w[15] = Vector256.Create((uint)length << 3);
        Compress(state, w);

        Span<byte> digest = stackalloc byte[Fingerprint.Size];
        for (int lane = 0; lane < GroupLeaves; lane++)
        {
            for (int i = 0; i < 8; i++) BinaryPrimitives.WriteUInt32BigEndian(digest[(4 * i)..], state[i].GetElement(lane));
            digests[lane] = Fingerprint.FromBytes(digest);
        }
    }

    // Eight words of each of the eight messages, word i of all of them in w[i].
    private static void LoadWords(ReadOnlySpan<byte> data, int length, int at, Span<Vector256<uint>> w)
    {
        Vector256<byte> bigEndian = Vector256.Create(
            (byte)3, 2, 1, 0, 7, 6, 5, 4, 11, 10, 9, 8, 15, 14, 13, 12,
            19, 18, 17, 16, 23, 22, 21, 20, 27, 26, 25, 24, 31, 30, 29, 28);
        Vector256<uint> Row(ReadOnlySpan<byte> from, int lane)
            => Vector256.Shuffle(Vector256.Create(from.Slice(lane * length + at, 32)), bigEndian).AsUInt32();
        Vector256<uint> r0 = Row(data, 0), r1 = Row(data, 1), r2 = Row(data, 2), r3 = Row(data, 3);
        Vector256<uint> r4 = Row(data, 4), r5 = Row(data, 5), r6 = Row(data, 6), r7 = Row(data, 7);
        if (Avx2.IsSupported)
        {
            Vector256<ulong> a0 = Avx2.UnpackLow(r0, r1).AsUInt64(), a1 = Avx2.UnpackHigh(r0, r1).AsUInt64();
            Vector256<ulong> a2 = Avx2.UnpackLow(r2, r3).AsUInt64(), a3 = Avx2.UnpackHigh(r2, r3).AsUInt64();
            Vector256<ulong> a4 = Avx2.UnpackLow(r4, r5).AsUInt64(), a5 = Avx2.UnpackHigh(r4, r5).AsUInt64();
            Vector256<ulong> a6 = Avx2.UnpackLow(r6, r7).AsUInt64(), a7 = Avx2.UnpackHigh(r6, r7).AsUInt64();
            Vector256<uint> b0 = Avx2.UnpackLow(a0, a2).AsUInt32(), b1 = Avx2.UnpackHigh(a0, a2).AsUInt32();
            Vector256<uint> b2 = Avx2.UnpackLow(a1, a3).AsUInt32(), b3 = Avx2.UnpackHigh(a1, a3).AsUInt32();
            Vector256<uint> b4 = Avx2.UnpackLow(a4, a6).AsUInt32(), b5 = Avx2.UnpackHigh(a4, a6).AsUInt32();
            Vector256<uint> b6 = Avx2.UnpackLow(a5, a7).AsUInt32(), b7 = Avx2.UnpackHigh(a5, a7).AsUInt32();
            w[0] = Avx2.Permute2x128(b0, b4, 0x20);
            w[1] = Avx2.Permute2x128(b1, b5, 0x20);
            w[2] = Avx2.Permute2x128(b2, b6, 0x20);
            w[3] = Avx2.Permute2x128(b3, b7, 0x20);
            w[4] = Avx2.Permute2x128(b0, b4, 0x31);
            w[5] = Avx2.Permute2x128(b1, b5, 0x31);
            w[6] = Avx2.Permute2x128(b2, b6, 0x31);
            w[7] = Avx2.Permute2x128(b3, b7, 0x31);
            return;
        }

        for (int i = 0; i < 8; i++)
            w[i] = Vector256.Create(
                r0.GetElement(i), r1.GetElement(i), r2.GetElement(i), r3.GetElement(i),
                r4.GetElement(i), r5.GetElement(i), r6.GetElement(i), r7.GetElement(i));
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static Vector256<uint> Rotate(Vector256<uint> x, int by) => (x >>> by) | (x << (32 - by));

    private static void Compress(Span<Vector256<uint>> state, Span<Vector256<uint>> w)
    {
        Vector256<uint> a = state[0], b = state[1], c = state[2], d = state[3];
        Vector256<uint> e = state[4], f = state[5], g = state[6], h = state[7];
        ref Vector256<uint> words = ref MemoryMarshal.GetReference(w[..16]);
        ReadOnlySpan<uint> k = RoundConstants;
        for (int t = 0; t < 64; t++)
        {
            ref Vector256<uint> word = ref Unsafe.Add(ref words, t & 15);
            if (t >= 16)
            {
                Vector256<uint> x = Unsafe.Add(ref words, (t + 1) & 15), y = Unsafe.Add(ref words, (t + 14) & 15);
                word += (Rotate(x, 7) ^ Rotate(x, 18) ^ (x >>> 3))
                    + Unsafe.Add(ref words, (t + 9) & 15)
                    + (Rotate(y, 17) ^ Rotate(y, 19) ^ (y >>> 10));
            }

            Vector256<uint> t1 = h + (Rotate(e, 6) ^ Rotate(e, 11) ^ Rotate(e, 25)) + (g ^ (e & (f ^ g)))
                + Vector256.Create(k[t]) + word;
            Vector256<uint> t2 = (Rotate(a, 2) ^ Rotate(a, 13) ^ Rotate(a, 22)) + ((a & b) | (c & (a | b)));
            h = g; g = f; f = e; e = d + t1;
            d = c; c = b; b = a; a = t1 + t2;
        }

        state[0] += a; state[1] += b; state[2] += c; state[3] += d;
        state[4] += e; state[5] += f; state[6] += g; state[7] += h;
    }
}
