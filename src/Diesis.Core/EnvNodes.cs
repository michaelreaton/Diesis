// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

global using EnvUnit = System.UInt64;

using System;
using System.Runtime.CompilerServices;

namespace Diesis;

/// <summary>
/// The environments of a store by their numbers.
/// </summary>
/// <remarks>The numbers count in steps of two, for the reason that <see cref="ValNodes"/> gives.</remarks>
internal readonly struct EnvNodes(EnvUnit[] units)
{
    /// <summary>How far apart the numbers of two neighbours are.</summary>
    internal const int Step = 2;

    /// <summary>How many records an array can have.</summary>
    internal static int Most { get; } = Array.MaxLength / Step;

    private readonly EnvUnit[] _units = units;

    /// <summary>How many records the array has room for.</summary>
    public int Length => _units.Length / Step;

    public ref EnvNode this[uint number]
    {
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        get => ref Unsafe.As<EnvUnit, EnvNode>(ref _units[number]);
    }

    public ref EnvNode this[int number]
    {
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        get => ref Unsafe.As<EnvUnit, EnvNode>(ref _units[number]);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static ref EnvNode At(ref EnvUnit first, nuint number)
        => ref Unsafe.As<EnvUnit, EnvNode>(ref Unsafe.Add(ref first, number));

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static ref EnvNode At(ref EnvUnit first, nint number)
        => ref Unsafe.As<EnvUnit, EnvNode>(ref Unsafe.Add(ref first, number));

    /// <summary>The same for the array that <see cref="Table.Before"/> has given.</summary>
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static ref EnvNode After(ref EnvUnit before, nuint number)
        => ref Unsafe.As<EnvUnit, EnvNode>(ref Unsafe.Add(ref Table.After(ref before, 0), number));

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static ref EnvNode After(ref EnvUnit before, nint number)
        => ref Unsafe.As<EnvUnit, EnvNode>(ref Unsafe.Add(ref Table.After(ref before, 0), number));
}
