// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections;
using System.Collections.Generic;

namespace Diesis.Proving;

/// <summary>What the variables of a method hold at one point of its code. A method with others in it can have thousands, and a copy is made at each jump, so copies share what nobody has written to since.</summary>
internal sealed class MemoryVariables : IEnumerable<MemorySlot?>
{
    private const int Size = 32;
    private readonly MemorySlot?[][] _parts;
    private readonly bool[] _isOwn;

    public MemoryVariables(int length)
    {
        Length = length;
        _parts = new MemorySlot?[(length + Size - 1) / Size][];
        _isOwn = new bool[_parts.Length];
        // All of them share one part without a value.
        var empty = new MemorySlot?[Size];
        Array.Fill(_parts, empty);
    }

    private MemoryVariables(MemoryVariables from)
    {
        Length = from.Length;
        _parts = [.. from._parts];
        _isOwn = new bool[_parts.Length];
        Array.Clear(from._isOwn);
    }

    public int Length { get; }

    public MemorySlot? this[int variable]
    {
        get => _parts[variable / Size][variable % Size];
        set
        {
            int part = variable / Size;
            if (!_isOwn[part])
            {
                _parts[part] = [.. _parts[part]];
                _isOwn[part] = true;
            }
            _parts[part][variable % Size] = value;
        }
    }

    public MemoryVariables Copy() => new(this);

    public IEnumerator<MemorySlot?> GetEnumerator()
    {
        for (int i = 0; i < Length; i++) yield return this[i];
    }

    IEnumerator IEnumerable.GetEnumerator() => GetEnumerator();
}
