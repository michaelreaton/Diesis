// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;

namespace Diesis.Cli.Changed;

/// <summary>Names of one file from some name on: for each its prefix and its last component.</summary>
/// <param name="Before">How many names stand before the first. The first of the list has the next id.</param>
/// <param name="TextBefore">Where the text of the first begins.</param>
internal readonly record struct NameParts(uint Before, uint[] Prefix, ulong[] End, byte[] Text, ulong TextBefore)
{
    public int Count => Prefix.Length;

    public ReadOnlySpan<byte> Component(int i, out bool number)
    {
        ulong end = End[i];
        number = (end & ExportLines.NumericComponent) != 0;
        end &= ~ExportLines.NumericComponent;
        ulong start = i == 0 ? TextBefore : End[i - 1] & ~ExportLines.NumericComponent;
        return Text.AsSpan((int)(start - TextBefore), (int)(end - start));
    }
}

/// <summary>
/// Which names after the common beginning of two files are the same: the same components in the
/// same order. A hash finds the candidates and the components decide.
/// </summary>
internal sealed class NameMatch
{
    /// <summary>For a name of the new file that the old one does not have.</summary>
    public const uint None = uint.MaxValue;

    private readonly uint _before;
    private readonly uint[] _to;

    /// <summary>The ids of the new file's names that the old file does not have, ascending.</summary>
    public List<uint> New { get; } = [];

    /// <summary>The id in the old file of a name of the new one, or <see cref="None"/>.</summary>
    public uint this[uint name] => name <= _before ? name : _to[name - _before - 1];

    /// <summary>
    /// Compares the names. Every name of the old file is stated once. The new file is checked to be
    /// like that too, because a constant that is declared twice under two ids of one name would
    /// otherwise pass for two constants.
    /// </summary>
    public NameMatch(NameParts old, NameParts now, CheckRecord.Column<uint>? earlierPrefix, Func<uint, NameParts> earlier, int jobs)
    {
        _before = now.Before;
        _to = new uint[now.Count];
        var oldNames = new Table(old, null);
        for (int i = 0; i < old.Count; i++) oldNames.Add(i);

        var hashes = new int[now.Count];
        var taken = new ulong[(old.Count + 63) / 64];
        Table? added = null;
        for (int i = 0; i < now.Count; i++)
        {
            ReadOnlySpan<byte> component = now.Component(i, out bool number);
            uint prefix = now.Prefix[i];
            int hash = hashes[i] = Hash(prefix <= _before ? (int)prefix : hashes[prefix - _before - 1], component, number);
            uint oldPrefix = this[prefix];
            int found = oldPrefix == None ? -1 : oldNames.Find(hash, oldPrefix, component, number);
            if (found >= 0)
            {
                if ((taken[found >> 6] >> found & 1) != 0) throw StatedTwice();
                taken[found >> 6] |= 1UL << found;
                _to[i] = old.Before + (uint)found + 1;
                continue;
            }
            _to[i] = None;
            added ??= new Table(now, hashes);
            if (added.Find(hash, prefix, component, number) >= 0) throw StatedTwice();
            added.Add(i);
            New.Add(_before + (uint)i + 1);
        }
        if (earlierPrefix is not null) RequireNewBeforeToo(now, earlierPrefix, earlier, jobs);
    }

    private static NotCoveredException StatedTwice() => new("the export states a name twice");

    // A name that is new after the common beginning must not be one of the beginning.
    private void RequireNewBeforeToo(NameParts now, CheckRecord.Column<uint> earlierPrefix, Func<uint, NameParts> earlier, int jobs)
    {
        var byPrefix = new Dictionary<uint, List<int>>();
        foreach (uint name in New)
        {
            int i = (int)(name - _before - 1);
            if (now.Prefix[i] > _before) continue;
            if (!byPrefix.TryGetValue(now.Prefix[i], out List<int>? list)) byPrefix.Add(now.Prefix[i], list = []);
            list.Add(i);
        }
        if (byPrefix.Count == 0 || _before == 0) return;

        var wanted = new ulong[(_before >> 6) + 1];
        foreach (uint prefix in byPrefix.Keys) wanted[prefix >> 6] |= 1UL << (int)(prefix & 63);
        const int Step = 1 << 16;
        Workers.Each(jobs, (int)((_before + Step - 1) / Step), k =>
        {
            uint end = Math.Min(_before, (uint)(k + 1) * Step);
            for (uint i = (uint)k * Step; i < end; i++)
            {
                uint prefix = earlierPrefix[i];
                if ((wanted[prefix >> 6] >> (int)(prefix & 63) & 1) == 0) continue;
                ReadOnlySpan<byte> component = earlier(i + 1).Component(0, out bool number);
                foreach (int candidate in byPrefix[prefix])
                    if (now.Component(candidate, out bool alsoNumber).SequenceEqual(component) && alsoNumber == number)
                        throw StatedTwice();
            }
        });
    }

    /// <summary>Gives every name the same hash, so that only the comparison tells them apart.</summary>
    internal static bool SameHashForTesting { get; set; }

    private static int Hash(int prefix, ReadOnlySpan<byte> component, bool number)
    {
        if (SameHashForTesting) return 0;
        var hash = new HashCode();
        hash.Add(prefix);
        hash.Add(number);
        hash.AddBytes(component);
        return hash.ToHashCode();
    }

    // Open addressing over the places in one list of names.
    private sealed class Table
    {
        private readonly NameParts _names;
        private readonly int[] _hashes;
        private readonly bool _hashed;
        private int[] _slots;
        private int _count;

        public Table(NameParts names, int[]? hashes)
        {
            _names = names;
            _hashed = hashes is not null;
            _hashes = hashes ?? new int[names.Count];
            _slots = new int[_hashed ? 64 : (int)System.Numerics.BitOperations.RoundUpToPowerOf2((uint)names.Count * 2 + 2)];
        }

        public void Add(int i)
        {
            if (!_hashed)
            {
                uint prefix = _names.Prefix[i];
                ReadOnlySpan<byte> component = _names.Component(i, out bool number);
                _hashes[i] = Hash(prefix <= _names.Before ? (int)prefix : _hashes[prefix - _names.Before - 1], component, number);
            }
            if (2 * (++_count) > _slots.Length)
            {
                int[] smaller = _slots;
                _slots = new int[2 * smaller.Length];
                foreach (int kept in smaller)
                    if (kept != 0) Enter(kept - 1);
            }
            Enter(i);
        }

        private void Enter(int i)
        {
            int slot = _hashes[i] & (_slots.Length - 1);
            while (_slots[slot] != 0) slot = (slot + 1) & (_slots.Length - 1);
            _slots[slot] = i + 1;
        }

        public int Find(int hash, uint prefix, ReadOnlySpan<byte> component, bool number)
        {
            for (int slot = hash & (_slots.Length - 1); _slots[slot] != 0; slot = (slot + 1) & (_slots.Length - 1))
            {
                int i = _slots[slot] - 1;
                if (_hashes[i] == hash && _names.Prefix[i] == prefix
                    && _names.Component(i, out bool alsoNumber).SequenceEqual(component) && alsoNumber == number)
                    return i;
            }
            return -1;
        }
    }
}
