// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

namespace Diesis.Largo;

/// <summary>Finds the pair of a value.</summary>
internal sealed class PairTable : NumberTable
{
    /// <summary>No two values have the same mark.</summary>
    private static uint Mark(int value)
    {
        uint mark = ((uint)value ^ (uint)value >> 15) * 0x9E3779B1u;
        return mark ^ mark >> 16;
    }

    /// <summary>The pair of this value, or zero.</summary>
    public int Find(int value)
    {
        ulong[] slots = Slots;
        uint mark = Mark(value);
        for (uint at = mark; ; at++)
        {
            ulong slot = slots[(int)(at & (uint)(slots.Length - 1))];
            if (slot == 0 || (uint)(slot >> 32) == mark) return (int)slot;
        }
    }

    /// <summary>Adds a pair for a value that has none.</summary>
    public void Add(int value, int pair) => Add(((ulong)Mark(value) << 32) | (uint)pair);
}
