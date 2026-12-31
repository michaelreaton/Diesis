// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System.Runtime.CompilerServices;
using Diesis.Rules;

namespace Diesis.Largo;

/// <summary>Finds terms again by their parts.</summary>
internal sealed class TermTable(Rules.Rules rules) : NumberTable
{
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static uint Mark(int kind, int first, int second, int third = 0)
    {
        ulong hash = (((ulong)(uint)first << 32 | (uint)second) + (ulong)(uint)third * 0x165667B19E3779F9UL ^ (ulong)kind << 58) * 0x9E3779B97F4A7C15UL;
        return (uint)((hash ^ hash >> 32) * 0xD6E8FEB86659FD93UL >> 32);
    }

    /// <summary>The term with this mark and these parts, or zero. For most kinds the third part follows from the other two, so nobody has to say it.</summary>
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public int Find(uint mark, int kind, int first, int second, int third = -1)
    {
        ulong[] slots = Slots;
        for (uint at = mark; ; at++)
        {
            ulong slot = slots[(int)(at & (uint)(slots.Length - 1))];
            if (slot == 0) return 0;
            if ((uint)(slot >> 32) != mark) continue;
            Node node = rules.Term((int)slot);
            if (node.First == first && node.Second == second && node.Kind == kind && (third == -1 || node.Third == third)) return (int)slot;
        }
    }

    public void Add(uint mark, int term) => Add(((ulong)mark << 32) | (uint)term);
}
