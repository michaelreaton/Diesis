// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

global using TermUnit = System.UInt64;

using System;
using System.Runtime.InteropServices;

namespace Diesis.Tests;

/// <summary>
/// Terms by their place, for tests that write down which term they mean. The numbers that an
/// arena gives out have gaps (see <see cref="TermNodes"/>), and places have none.
/// </summary>
internal static class TermArrays
{
    /// <summary>The term that has so many before it, whether there is one or not.</summary>
    internal static ExprId Nth(long place) => new(unchecked((uint)place * TermNodes.Step));

    /// <summary>These terms with places for parts, one to an element, as an arena holds them.</summary>
    internal static TermUnit[] Numbered(ReadOnlySpan<Node> terms)
    {
        var numbered = new Node[terms.Length];
        for (int i = 0; i < terms.Length; i++) numbered[i] = WithParts(in terms[i], part => part * TermNodes.Step);
        return MemoryMarshal.Cast<Node, TermUnit>(numbered).ToArray();
    }

    /// <summary>The loaded terms of an arena with places for parts.</summary>
    internal static Node[] PlacedTerms(this ExprArena arena) => Placed(arena.LoadedNodes);

    internal static Node[] Placed(ReadOnlySpan<TermUnit> terms)
    {
        Node[] placed = MemoryMarshal.Cast<TermUnit, Node>(terms).ToArray();
        for (int i = 0; i < placed.Length; i++) placed[i] = WithParts(in placed[i], Place);
        return placed;
    }

    /// <summary>The term by its number, with places for parts.</summary>
    internal static Node PlacedTerm(this ExprArena arena, ExprId term) => WithParts(in arena[term], Place);

    /// <summary>The loaded array that has the first terms of an arena.</summary>
    internal static TermUnit[] FirstTerms(this ExprArena arena, int count)
    {
        var terms = new Node[count];
        for (int i = 0; i < count; i++) terms[i] = arena[Nth(i)];
        return MemoryMarshal.Cast<Node, TermUnit>(terms).ToArray();
    }

    /// <summary>How many terms begin in so many blocks. A block of 2^shift terms has twice as many words.</summary>
    internal static int TermsIn(int blocks, int shift = 8) => TermNodes.From((long)blocks << (shift + TermNodes.BlockShift)) / TermNodes.Step;

    /// <summary>Whether the next term begins a block.</summary>
    internal static bool FillsBlocks(this ExprArena arena, int shift = 8) => (arena.End & ((1 << (shift + TermNodes.BlockShift)) - 1)) < TermNodes.Step;

    internal static long BlockBytes(int shift = 8) => ((1L << (shift + TermNodes.BlockShift)) + TermNodes.Spill) * TermNodes.UnitBytes;

    /// <summary>For how many terms the blocks have room that hold so many.</summary>
    internal static long RoomFor(int terms, int shift = 8)
    {
        int size = 1 << (shift + TermNodes.BlockShift);
        return terms == 0 ? 0 : (((terms - 1L) * TermNodes.Step / size) + 1) * size / TermNodes.Step;
    }

    /// <summary>How many terms are before the one with this number.</summary>
    internal static uint Place(uint number)
    {
        if (number % TermNodes.Step != 0) throw new InvalidOperationException($"{number} is the number of no term.");
        return number / TermNodes.Step;
    }

    private static Node WithParts(ref readonly Node n, Func<uint, uint> part) => n.Tag switch
    {
        ExprKind.App or ExprKind.LetE => Like(in n, part(n.A), part(n.B), part(n.C)),
        ExprKind.Lam or ExprKind.ForallE => Like(in n, part(n.A), part(n.B), n.C),
        ExprKind.Proj => Like(in n, n.A, n.B, part(n.C)),
        // A leaf holds its own number there.
        _ => Like(in n, n.A, n.B, part(n.C)),
    };

    private static Node Like(ref readonly Node n, uint a, uint b, uint c) => new(n.Tag, n.Binder, n.Flags, n.LooseBVars, n.Reads, a, b, c);

    /// <summary><see cref="ShapeNumbers.Number"/> for terms with places for parts, and the names it gives as places.</summary>
    internal static uint[] Number(ReadOnlySpan<Node> terms, int slots, out ShapeNumbers.WideNames wide)
    {
        uint[] numbers = PlacedNames(ShapeNumbers.Number(Numbered(terms), slots, out wide));
        wide = PlacedNames(wide);
        return numbers;
    }

    internal static uint[] PlacedShapes(this ExprArena arena) => PlacedNames(arena.LoadedShapes);

    internal static ShapeNumbers.WideNames PlacedWideShapes(this ExprArena arena) => PlacedNames(arena.LoadedWideShapes);

    internal static uint[] PlacedNames(ushort[] numbers)
    {
        var placed = new uint[numbers.Length / TermNodes.Step];
        for (int i = 0; i < placed.Length; i++)
        {
            uint number = MemoryMarshal.Read<uint>(MemoryMarshal.AsBytes(numbers.AsSpan(i * TermNodes.Step, 2)));
            uint name = number & ShapeNumbers.Name;
            placed[i] = (number & ShapeNumbers.Named) != 0 || name == ShapeNumbers.BareVar ? number : (number & ShapeNumbers.Repeated) | Place(name);
        }
        return placed;
    }

    internal static ShapeNumbers.WideNames PlacedNames(ShapeNumbers.WideNames wide)
    {
        if (TermNodes.Step == 1 || ReferenceEquals(wide, ShapeNumbers.WideNames.None)) return wide;
        var entries = (ShapeNumbers.WideName[])wide.Entries.Clone();
        for (int i = 0; i < Math.Min(wide.Count, entries.Length); i++)
            if (entries[i].Name is not (ShapeNumbers.Named or ShapeNumbers.BareVar)) entries[i].Name = Place(entries[i].Name);
        return new ShapeNumbers.WideNames { Entries = entries, Far = wide.Far, Count = wide.Count, FarCount = wide.FarCount, Closed = wide.Closed };
    }
}
