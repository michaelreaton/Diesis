// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;

namespace Diesis.Proving;

/// <summary>What the library has as <c>Dotnet.Instruction</c>, for runs of models: instructions of the processor that are no calculation with each pair of numbers alone. They are written here without them, so that a run says the same on each processor.</summary>
internal static class ProcessorInstructions
{
    public const string Names = "Dotnet.Instruction.";

    /// <summary>The tables of AES, made as the standard says it: the inverse of a byte in the field with 256 numbers, and then a sum of its bits.</summary>
    private static readonly (byte[] There, byte[] Back) s_aes = Tables();

    public static UInt128 Run(string name, UInt128[] given)
    {
        (ulong a, ulong b) = ((ulong)given[0], given.Length > 1 ? (ulong)given[1] : 0);
        return name switch
        {
            "sumsOfBytes" => Lanes(16, i => (ulong)Math.Clamp(((byte)(a >> (16 * i)) * (sbyte)(b >> (16 * i))) + ((byte)(a >> ((16 * i) + 8)) * (sbyte)(b >> ((16 * i) + 8))), short.MinValue, short.MaxValue)),
            "sumsOfWords" => Lanes(32, i => (ulong)unchecked(((short)(a >> (32 * i)) * (short)(b >> (32 * i))) + ((short)(a >> ((32 * i) + 16)) * (short)(b >> ((32 * i) + 16))))),
            "distances" => Distances(a, b),
            "carryless" => Carryless(a, b),
            "aesEncrypt" => Mixed(Changed(given[0], s_aes.There, 4), [2, 3, 1, 1]),
            "aesEncryptLast" => Changed(given[0], s_aes.There, 4),
            "aesDecrypt" => Mixed(Changed(given[0], s_aes.Back, 12), [14, 11, 13, 9]),
            "aesDecryptLast" => Changed(given[0], s_aes.Back, 12),
            "aesInverseMix" => Mixed(given[0], [14, 11, 13, 9]),
            "aesKeygen" => Keygen(given[0], (byte)given[1]),
            _ => throw new InvalidOperationException($"No instruction {name}."),
        };
    }

    private static UInt128 Lanes(int width, Func<int, ulong> lane)
    {
        ulong all = 0;
        for (int i = 0; i < 64 / width; i++) all |= (lane(i) & ((1UL << width) - 1)) << (i * width);
        return all;
    }

    private static UInt128 Distances(ulong a, ulong b)
    {
        int sum = 0;
        for (int at = 0; at < 64; at += 8) sum += Math.Abs((byte)(a >> at) - (byte)(b >> at));
        return (UInt128)(uint)sum;
    }

    private static UInt128 Carryless(ulong a, ulong b)
    {
        UInt128 product = 0;
        for (int i = 0; i < 64; i++)
            if ((a >> i & 1) != 0) product ^= (UInt128)b << i;
        return product;
    }

    /// <summary>Each row of the four goes on by so many bytes for its number, and each byte gives the one of a table.</summary>
    private static UInt128 Changed(UInt128 state, byte[] table, int further)
    {
        UInt128 all = 0;
        for (int i = 0; i < 16; i++) all |= (UInt128)table[(byte)(state >> (8 * ((i + (further * (i % 4))) % 16)))] << (8 * i);
        return all;
    }

    /// <summary>Each byte is a sum of the four of its column, each times a number.</summary>
    private static UInt128 Mixed(UInt128 state, ReadOnlySpan<byte> times)
    {
        UInt128 all = 0;
        for (int i = 0; i < 16; i++)
        {
            byte sum = 0;
            for (int n = 0; n < 4; n++) sum ^= Product((byte)(state >> (8 * ((4 * (i / 4)) + ((i + n) % 4)))), times[n]);
            all |= (UInt128)sum << (8 * i);
        }
        return all;
    }

    private static UInt128 Keygen(UInt128 key, byte constant)
    {
        UInt128 all = 0;
        for (int half = 0; half < 2; half++)
        {
            uint number = (uint)(key >> ((64 * half) + 32)), other = 0;
            for (int at = 0; at < 32; at += 8) other |= (uint)s_aes.There[(byte)(number >> at)] << at;
            all |= (UInt128)(other | (ulong)(uint.RotateRight(other, 8) ^ constant) << 32) << (64 * half);
        }
        return all;
    }

    private static byte Product(byte a, byte b)
    {
        int product = 0, by = a;
        for (int i = 0; i < 8; i++, by = (by << 1) ^ ((by & 0x80) != 0 ? 0x11b : 0))
            if ((b >> i & 1) != 0) product ^= by;
        return (byte)product;
    }

    private static (byte[], byte[]) Tables()
    {
        (byte[] there, byte[] back) = (new byte[256], new byte[256]);
        for (int i = 0; i < 256; i++)
        {
            byte inverse = 0;
            for (int j = 1; j < 256 && inverse == 0; j++)
                if (Product((byte)i, (byte)j) == 1) inverse = (byte)j;
            byte to = (byte)(inverse ^ byte.RotateLeft(inverse, 1) ^ byte.RotateLeft(inverse, 2) ^ byte.RotateLeft(inverse, 3) ^ byte.RotateLeft(inverse, 4) ^ 0x63);
            (there[i], back[to]) = (to, (byte)i);
        }
        return (there, back);
    }
}
