// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System.Numerics;
using System.Runtime.CompilerServices;
using System.Runtime.Intrinsics.X86;

namespace Diesis;

/// <summary>
/// Inlining that pays in the Arena's native build only. The jit compiles the enlarged methods anew
/// in every run, which costs more than it gains on all but the largest files.
/// </summary>
internal static class NativeCode
{
#if DIESIS_NATIVE
    public const MethodImplOptions Inline = MethodImplOptions.AggressiveInlining;
    public const MethodImplOptions InlineOnlyThere = MethodImplOptions.AggressiveInlining;
#else
    public const MethodImplOptions Inline = 0;
    public const MethodImplOptions InlineOnlyThere = MethodImplOptions.NoInlining;
#endif
}

/// <summary>Numbers of bits in the width of an address.</summary>
internal static class Bits
{
    /// <summary>
    /// The number of the lowest bit that is set, or 64. <see cref="BitOperations"/> gives the same as
    /// a number of 32 bits, which an address has to widen first.
    /// </summary>
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static nint Lowest(ulong bits)
        => Bmi1.X64.IsSupported ? (nint)Bmi1.X64.TrailingZeroCount(bits) : BitOperations.TrailingZeroCount(bits);
}
