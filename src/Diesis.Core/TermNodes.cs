// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

global using TermUnit = System.UInt64;

using System.Runtime.CompilerServices;

namespace Diesis;

/// <summary>
/// The numbers of the terms of an arena, and the terms by their numbers.
/// </summary>
/// <remarks>
/// <para>
/// A term takes 24 bytes, and no address can scale an index by 24. The number of a term
/// therefore counts the words of eight bytes before it: 0, 3, 6 and so on, and the address needs
/// no multiplication. A number names one term as before. Arrays of terms are arrays of words, so
/// a place that forgets <see cref="At(ref TermUnit, nint)"/> does not compile.
/// </para>
/// <para>
/// A block of terms has a power of two of words, which three does not divide. The term that begins
/// in the last words of a block goes on into <see cref="Spill"/> words that only it uses.
/// </para>
/// </remarks>
internal static class TermNodes
{
    /// <summary>How far apart the numbers of two neighbours are.</summary>
    internal const int Step = 3;

    /// <summary>How many words a block has behind its last number.</summary>
    internal const int Spill = Step - 1;

    /// <summary>How many times more numbers than terms a block is made for, as a power of two.</summary>
    internal const int BlockShift = Step == 1 ? 0 : 1;

    /// <summary>The bytes from one number to the next.</summary>
    internal const int UnitBytes = ExprArena.NodeBytes / Step;

    /// <summary>The term that has so many before it.</summary>
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static ExprId Nth(uint index) => new(index * Step);

    /// <summary>The first number of a term that is not below a place.</summary>
    internal static int From(long place) => checked((int)((place + Spill) / Step * Step));

    /// <summary>How many terms are before a number.</summary>
    /// <remarks>Three times the factor is one more than 2^32, and every number is a multiple of three.</remarks>
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static uint Before(uint number) => Step == 1 ? number : unchecked(number * 0xAAAAAAABu);

    /// <summary>Whether a term can begin at a number. Three times <see cref="Before"/> is the number again just for multiples of three.</summary>
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static bool Begins(uint number) => Step == 1 || Before(number) <= uint.MaxValue / 3;

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static ref Node At(TermUnit[] terms, uint number) => ref Unsafe.As<TermUnit, Node>(ref terms[number]);

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static ref Node At(ref TermUnit first, nint number) => ref Unsafe.As<TermUnit, Node>(ref Unsafe.Add(ref first, number));

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static ref Node At(ref TermUnit first, nuint number) => ref Unsafe.As<TermUnit, Node>(ref Unsafe.Add(ref first, number));
}
