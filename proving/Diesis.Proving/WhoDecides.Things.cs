// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections;
using System.Collections.Generic;
using System.Linq;
using System.Numerics;

namespace Diesis.Proving;

internal sealed partial class WhoDecides
{
    /// <summary>
    /// Some of the things, with one bit for each. Most of the work is to put whole sets into others, again and again until nothing is new, and here 64 of them go at once.
    /// </summary>
    /// <param name="all">All things that there are, each at its number.</param>
    private sealed class ThingSet(List<Thing> all) : IReadOnlyCollection<Thing>
    {
        private ulong[] _bits = [];

        public int Count => _bits.Sum(static b => BitOperations.PopCount(b));

        public bool IsEmpty => !_bits.AsSpan().ContainsAnyExcept(0ul);

        public bool Contains(Thing one) => one.Id >> 6 < _bits.Length && (_bits[one.Id >> 6] >> one.Id & 1) != 0;

        public void Add(Thing one)
        {
            Widen((one.Id >> 6) + 1);
            _bits[one.Id >> 6] |= 1ul << one.Id;
        }

        /// <summary>Takes what is in another one as well.</summary>
        /// <returns>Whether there is more in it than before.</returns>
        public bool UnionWith(ThingSet other)
        {
            Widen(other._bits.Length);
            ulong more = 0;
            for (int i = 0; i < other._bits.Length; i++)
            {
                more |= other._bits[i] & ~_bits[i];
                _bits[i] |= other._bits[i];
            }
            return more != 0;
        }

        public void UnionWith(IEnumerable<Thing> others)
        {
            if (others is ThingSet set) UnionWith(set);
            else foreach (Thing one in others) Add(one);
        }

        /// <summary>Those that are in another one as well.</summary>
        public ThingSet And(ThingSet other)
        {
            var found = new ThingSet(all) { _bits = new ulong[Math.Min(_bits.Length, other._bits.Length)] };
            for (int i = 0; i < found._bits.Length; i++) found._bits[i] = _bits[i] & other._bits[i];
            return found;
        }

        /// <summary>Those that are not in another one.</summary>
        public ThingSet Without(ThingSet other)
        {
            var found = new ThingSet(all) { _bits = [.. _bits] };
            for (int i = 0; i < Math.Min(_bits.Length, other._bits.Length); i++) found._bits[i] &= ~other._bits[i];
            return found;
        }

        public IEnumerator<Thing> GetEnumerator()
        {
            for (int i = 0; i < _bits.Length; i++)
                for (ulong left = _bits[i]; left != 0; left &= left - 1) yield return all[(i << 6) + BitOperations.TrailingZeroCount(left)];
        }

        IEnumerator IEnumerable.GetEnumerator() => GetEnumerator();

        private void Widen(int length)
        {
            if (length > _bits.Length) Array.Resize(ref _bits, length);
        }
    }

    /// <summary>All things, each at its number. The first two are the same for every method.</summary>
    private readonly List<Thing> _all = [s_outside, s_anyNumber];

    /// <summary>Those that are a number of which it is known which one, and those that are objects.</summary>
    private readonly ThingSet _numbers, _objects;

    /// <summary>A set of these things.</summary>
    private ThingSet SetOf(params IEnumerable<Thing> things)
    {
        var found = new ThingSet(_all);
        found.UnionWith(things);
        return found;
    }
}
