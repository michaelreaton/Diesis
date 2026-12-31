// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0
global using ClosureUnit = System.UInt64;

using System;
using System.Runtime.CompilerServices;

namespace Diesis;

/// <summary>
/// The closures of a store by their numbers.
/// </summary>
/// <remarks>The numbers count in steps of four, for the reason that <see cref="ValNodes"/> gives.</remarks>
internal readonly struct Closures(ClosureUnit[] units)
{
    /// <summary>How far apart the numbers of two neighbours are.</summary>
    internal const int Step = 4;

    /// <summary>How many records an array can have.</summary>
    internal static int Most { get; } = Math.Min(ValueStore.MaxTableSlots / 2, Array.MaxLength / Step);

    private readonly ClosureUnit[] _units = units;

    /// <summary>How many records the array has room for.</summary>
    public int Length => _units.Length / Step;

    public ref ValueStore.Closure this[uint number]
    {
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        get => ref Unsafe.As<ClosureUnit, ValueStore.Closure>(ref _units[number]);
    }

    public ref ValueStore.Closure this[int number]
    {
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        get => ref Unsafe.As<ClosureUnit, ValueStore.Closure>(ref _units[number]);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static ref ValueStore.Closure At(ref ClosureUnit first, nuint number)
        => ref Unsafe.As<ClosureUnit, ValueStore.Closure>(ref Unsafe.Add(ref first, number));

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static ref ValueStore.Closure At(ref ClosureUnit first, nint number)
        => ref Unsafe.As<ClosureUnit, ValueStore.Closure>(ref Unsafe.Add(ref first, number));

    /// <summary>The same for the array that <see cref="Table.Before"/> has given.</summary>
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static ref ValueStore.Closure After(ref ClosureUnit before, nuint number)
        => ref Unsafe.As<ClosureUnit, ValueStore.Closure>(ref Unsafe.Add(ref Table.After(ref before, 0), number));

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static ref ValueStore.Closure After(ref ClosureUnit before, nint number)
        => ref Unsafe.As<ClosureUnit, ValueStore.Closure>(ref Unsafe.Add(ref Table.After(ref before, 0), number));
}
