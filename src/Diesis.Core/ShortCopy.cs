// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Runtime.CompilerServices;
using System.Runtime.Intrinsics;

namespace Diesis;

/// <summary>Copies of a few words. Most applications and environments have no more.</summary>
internal static class ShortCopy
{
    /// <summary>
    /// The same as CopyTo. Up to sixteen words are all read before the first is written, so the two
    /// spans may overlap. The first and the last block cover every length between one block and two.
    /// </summary>
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static void CopyWords(this ReadOnlySpan<uint> from, Span<uint> to)
    {
        int n = from.Length;
        if (Vector128.IsHardwareAccelerated && (uint)(n - 4) <= 4)
        {
            Vector128<uint> last = Vector128.Create(from[(n - 4)..]);
            Vector128.Create(from).CopyTo(to);
            last.CopyTo(to[(n - 4)..]);
            return;
        }
        if (Vector256.IsHardwareAccelerated && (uint)(n - 9) <= 7)
        {
            Vector256<uint> last = Vector256.Create(from[(n - 8)..]);
            Vector256.Create(from).CopyTo(to);
            last.CopyTo(to[(n - 8)..]);
            return;
        }
        if (n == 1) { to[0] = from[0]; return; }
        if (n == 2)
        {
            uint second = from[1];
            to[0] = from[0];
            to[1] = second;
            return;
        }
        if (n == 3)
        {
            uint second = from[1], third = from[2];
            to[0] = from[0];
            to[1] = second;
            to[2] = third;
            return;
        }
        from.CopyTo(to);
    }
}
