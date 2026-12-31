// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Numerics;
using System.Reflection;
using System.Runtime.InteropServices;
using Xunit;
using static Diesis.Tests.TermArrays;

namespace Diesis.Tests;

/// <summary>
/// A plain account of which loaded terms are copies of each other, with sets of any size and a
/// dictionary, and what the names of all terms say beside it.
/// </summary>
internal sealed class WideWords
{
    private readonly record struct Key(uint Kind, uint X, uint Y, int First, BigInteger FirstRanks, int Second, BigInteger SecondRanks);

    private readonly Node[] _terms;

    /// <summary>The loose variables of each term, by the words of the terms alone.</summary>
    internal BigInteger[] Sets { get; }

    /// <summary>The first term of which each one is a copy.</summary>
    internal int[] First { get; }

    /// <summary>After <see cref="Near"/>, of the terms past the 63rd variable: those named by another one, those that could have been, those without a name, and those for whose set there was no room.</summary>
    internal int Copies, Missed, Unnamed, Wide, Full;

    internal WideWords(ReadOnlySpan<Node> terms)
    {
        _terms = terms.ToArray();
        Sets = new BigInteger[terms.Length];
        First = new int[terms.Length];
        var known = new Dictionary<Key, int>();
        for (int id = 0; id < _terms.Length; id++)
        {
            Node n = _terms[id];
            BigInteger own = n.Tag switch
            {
                ExprKind.BVar => BigInteger.One << (int)n.A,
                ExprKind.App => Sets[n.A] | Sets[n.B],
                ExprKind.Lam or ExprKind.ForallE => Sets[n.A] | (Sets[n.B] >> 1),
                ExprKind.LetE => Sets[n.A] | Sets[n.B] | (Sets[n.C] >> 1),
                ExprKind.Proj => Sets[n.C],
                _ => BigInteger.Zero,
            };
            Sets[id] = own;
            // The words of the term say the same.
            Assert.Equal(own.GetBitLength(), n.LooseBVars);
            // A variable past the 63rd sets the last bit, which then stays until the term is closed. Besides
            // it nothing is claimed about the others, but no bit is set in vain.
            if (n.Reads < PlainNodes.Far) Assert.Equal(own, n.Reads);
            else if (n.LooseBVars < Node.Most) Assert.Equal((BigInteger)(n.Reads - PlainNodes.Far), (n.Reads - PlainNodes.Far) & own);
            First[id] = id;
            uint kind = (uint)n.Tag | ((uint)n.Binder << 8);
            Key key;
            switch (n.Tag)
            {
                case ExprKind.App: key = new((uint)n.Tag, 0, 0, First[n.A], Ranks(Sets[n.A], own), First[n.B], Ranks(Sets[n.B], own)); break;
                case ExprKind.Lam or ExprKind.ForallE:
                    key = new(kind, 0, 0, First[n.A], Ranks(Sets[n.A], own), First[n.B], (Ranks(Sets[n.B] >> 1, own) << 1) | (Sets[n.B] & 1));
                    break;
                case ExprKind.Proj: key = new(kind, n.A, n.B, First[n.C], Ranks(Sets[n.C], own), 0, default); break;
                // Its ranks tell one variable from another, not its name.
                case ExprKind.BVar: First[id] = int.MaxValue; continue;
                default: continue;
            }
            if (!known.TryAdd(key, id)) First[id] = known[key];
        }
    }

    private static BigInteger Ranks(BigInteger part, BigInteger own)
    {
        if (part.IsZero) return part;
        if (own < ulong.MaxValue)
        {
            ulong all = (ulong)own, its = (ulong)part, small = 0;
            for (int rank = 0; all != 0; all &= all - 1, rank++)
                if ((its & all & (0 - all)) != 0) small |= 1UL << rank;
            return small;
        }
        // Byte by byte, since a set may have a million places.
        byte[] every = own.ToByteArray(isUnsigned: true), some = part.ToByteArray(isUnsigned: true);
        var found = new List<byte>();
        int place = 0;
        for (int i = 0; i < every.Length; i++)
        {
            for (int left = every[i]; left != 0; left &= left - 1, place++)
            {
                if (place >> 3 == found.Count) found.Add(0);
                if (i < some.Length && (some[i] & left & -left) != 0) found[place >> 3] |= (byte)(1 << (place & 7));
            }
        }
        return new BigInteger(found.ToArray(), isUnsigned: true);
    }

    private static int Size(BigInteger set)
    {
        int count = 0;
        foreach (byte b in set.ToByteArray(isUnsigned: true)) count += BitOperations.PopCount((uint)b);
        return count;
    }

    /// <summary>
    /// Compares all that is said about the terms past the 63rd variable, and returns the numbers
    /// as they would be if nothing were: such a term has its own id there, and only the others repeat.
    /// </summary>
    internal uint[] Near(uint[] numbers, ShapeNumbers.WideNames wide)
    {
        Copies = Missed = Unnamed = Wide = Full = 0;
        var near = numbers.AsSpan(0, _terms.Length).ToArray();
        var names = new uint[_terms.Length];
        // The sets past the 64th variable have as many words as there are terms, and two each at least.
        long room = numbers.Length - 1;
        bool[] some = new bool[_terms.Length], byNear = new bool[_terms.Length], none = new bool[_terms.Length];
        for (int id = 0; id < near.Length; id++)
        {
            uint word = near[id];
            Node n = _terms[id];
            if (!IsFar(id))
            {
                if ((word & ShapeNumbers.Named) != 0) Assert.Fail($"{id}, {n.Tag}: {word:x} for a term that reads near variables only");
                names[id] = word & ShapeNumbers.Name;
                if (n.Tag != ExprKind.BVar && names[id] != id) some[names[id]] = byNear[names[id]] = true;
                continue;
            }
            Wide++;
            near[id] = (uint)id;
            uint place = word & (ShapeNumbers.Named - 1);
            if ((word & ShapeNumbers.Named) == 0 || place >= (uint)wide.Count) Assert.Fail($"{id}, {n.Tag}: {word:x} is no place of {wide.Count}");
            // No name exactly where a part has none or where the ranks do not fit.
            bool open = n.Tag switch
            {
                ExprKind.App or ExprKind.Lam or ExprKind.ForallE => none[n.A] || none[n.B],
                ExprKind.LetE => none[n.A] || none[n.B] || none[n.C],
                ExprKind.Proj => none[n.C],
                _ => false,
            };
            if (!open && n.Tag is not (ExprKind.BVar or ExprKind.LetE)) open = Size(Sets[id]) > 63;
            none[id] = place == 0;
            bool far = n.LooseBVars > 64 || Sets[id] == ulong.MaxValue;
            long size = Math.Max((n.LooseBVars + 63) >> 6, 2);
            // Without room for a set there is no name.
            bool full = size > room;
            if (full && none[id]) Full++;
            else if (open != none[id]) Assert.Fail($"{id}, {n.Tag}: {(open ? "no name" : "a name")} is expected, with {Size(Sets[id])} variables, and {word:x} found");
            if (none[id])
            {
                Unnamed++;
                if ((int)word < 0) Assert.Fail($"{id}, {n.Tag}: a term without a name is repeated");
                continue;
            }
            ShapeNumbers.WideName entry = wide.Entries[place];
            BigInteger set = entry.Support;
            if (entry.Support == ulong.MaxValue)
            {
                Assert.True(entry.Far != 0 || Sets[id].GetBitLength() <= 128, $"{id}, {n.Tag}: no set");
                int count = (int)((n.LooseBVars + 63) >> 6);
                set = new BigInteger(MemoryMarshal.AsBytes(wide.Far.AsSpan((int)entry.Far, count)), isUnsigned: true);
            }
            if (far) room -= size;
            if (set != Sets[id]) Assert.Fail($"{id}, {n.Tag}: {Sets[id]:x} is expected and {set:x} found");
            names[id] = entry.Name;
            if (n.Tag == ExprKind.BVar)
            {
                Assert.Equal(ShapeNumbers.BareVar, entry.Name);
                continue;
            }
            if (entry.Name != id)
            {
                Copies++;
                some[entry.Name] = true;
            }
            else if (First[id] != id) Missed++;
        }
        for (int id = 0; id < near.Length; id++)
        {
            Node n = _terms[id];
            bool wideOne = IsFar(id);
            if (n.Tag == ExprKind.BVar)
            {
                if (!wideOne) Assert.Equal(ShapeNumbers.BareVar, near[id]);
                continue;
            }
            if (wideOne && none[id]) continue;
            uint name = names[id];
            // A name is an earlier term, or this one, that has its own name, and of which it is a copy.
            if (name > (uint)id || First[name] != First[id] || names[name] != name)
                Assert.Fail($"{id}, {n.Tag}: named {name}, which is a copy of {(name < near.Length ? First[name] : -1)}, not of {First[id]}");
            bool repeated = (int)numbers[id] < 0;
            if (repeated != (some[id] || (wideOne && name != id))) Assert.Fail($"{id}, {n.Tag}: {numbers[id]:x}, repeated: {some[id]}");
            if (!wideOne) near[id] = (near[id] & ~ShapeNumbers.Repeated) | (byNear[id] ? ShapeNumbers.Repeated : 0);
        }
        return near;
    }

    /// <summary>Whether the term reads a variable past the 63rd, or did before it was bound so far.</summary>
    internal bool IsFar(int id) => _terms[id].Reads >= PlainNodes.Far;

    /// <summary>The numbers of these terms, with as many slots as a file of them has.</summary>
    internal static uint[] Number(ReadOnlySpan<Node> terms, out ShapeNumbers.WideNames wide)
        => TermArrays.Number(terms, ShapeNumbers.SlotsFor(terms.Length), out wide);

    /// <inheritdoc cref="Number(ReadOnlySpan{Node}, out ShapeNumbers.WideNames)"/>
    internal static uint[] Number(ReadOnlySpan<Node> terms) => Number(terms, out _);

    /// <summary>
    /// Gives the terms of an arena their numbers, whatever their number, and the far ones their names, or
    /// not, as when there was no memory for them.
    /// </summary>
    internal static void Give(ExprArena arena, bool named = true)
    {
        const BindingFlags Hidden = BindingFlags.Instance | BindingFlags.NonPublic;
        ushort[] numbers = ShapeNumbers.Number(arena.LoadedNodes, ShapeNumbers.SlotsFor(arena.LoadedCount), out ShapeNumbers.WideNames wide);
        if (!named)
        {
            for (int id = 0; id < numbers.Length; id += TermNodes.Step)
            {
                Span<byte> word = MemoryMarshal.AsBytes(numbers.AsSpan(id, 2));
                if ((MemoryMarshal.Read<uint>(word) & ShapeNumbers.Named) != 0) MemoryMarshal.Write(word, ShapeNumbers.Named);
            }
            wide = ShapeNumbers.WideNames.None;
        }
        typeof(ExprArena).GetField("_shapeNumbers", Hidden)!.SetValue(arena, numbers);
        typeof(ExprArena).GetField("_wideNames", Hidden)!.SetValue(arena, wide);
    }
}
