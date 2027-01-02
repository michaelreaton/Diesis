// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System.Runtime.CompilerServices;

namespace Diesis.Samples.Memory;

[InlineArray(4)] internal struct FourWords { private string? _first; }
[InlineArray(7)] internal struct SevenWords { private string? _first; }

/// <summary>Copies of structs with references in them to places that lie partly over the ones where they are read. In which order .NET copies the parts, nobody says.</summary>
internal static unsafe class TornWords
{
    private const MethodImplOptions AtOnce = MethodImplOptions.AggressiveOptimization | MethodImplOptions.NoInlining;

    private static SevenWords Words() { SevenWords all = default; for (int i = 0; i < 7; i++) all[i] = (i & 1) == 0 ? "even" : "odd"; return all; }

    /// <summary>The first ones are read from before the place that is written to, so they are as they were.</summary>
    [MethodImpl(AtOnce)] public static string? First(int by) { SevenWords all = Words(); Unsafe.AsRef<FourWords>(Unsafe.AsPointer(ref all[by & 3])) = Unsafe.AsRef<FourWords>(Unsafe.AsPointer(ref all[0])); return all[by & 3]; }
    [MethodImpl(AtOnce)] public static string? Before(int by) { SevenWords all = Words(); Unsafe.AsRef<FourWords>(Unsafe.AsPointer(ref all[by & 3])) = Unsafe.AsRef<FourWords>(Unsafe.AsPointer(ref all[0])); return (by & 3) == 0 ? "none" : all[0]; }
    [MethodImpl(AtOnce)] public static string? Backwards(int by) { SevenWords all = Words(); Unsafe.AsRef<FourWords>(Unsafe.AsPointer(ref all[0])) = Unsafe.AsRef<FourWords>(Unsafe.AsPointer(ref all[by & 3])); return all[3]; }
    [MethodImpl(AtOnce)] public static string? Halves(string? word) { SevenWords all = default; all[1] = word; Unsafe.AsRef<TwoWords>(Unsafe.AsPointer(ref all[2])) = Unsafe.AsRef<TwoWords>(Unsafe.AsPointer(ref all[0])); return all[3]; }
    public static string? Whole(FourWords[] all, int i, int j) { all[i & 1][3] = "own"; all[j & 1] = all[i & 1]; return all[j & 1][3]; }
}

/// <summary>Here it can be seen. .NET 10 copies one word after the other and gives the first one, and .NET 11 reads all of them before it writes.</summary>
internal static unsafe class TornWord
{
    [MethodImpl(MethodImplOptions.AggressiveOptimization | MethodImplOptions.NoInlining)]
    public static string? Last()
    {
        SevenWords all = default;
        all[0] = "first";
        all[1] = "second";
        Unsafe.AsRef<FourWords>(Unsafe.AsPointer(ref all[1])) = Unsafe.AsRef<FourWords>(Unsafe.AsPointer(ref all[0]));
        return all[2];
    }
}
