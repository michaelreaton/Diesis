// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Runtime.CompilerServices;
using System.Runtime.InteropServices;

namespace Diesis.Samples.Memory;

internal unsafe struct OnlyPointer
{
    public int* At;
    public int Count;
}

internal struct Loose { public int First; public byte Last; }
[StructLayout(LayoutKind.Sequential, Pack = 1)] internal struct Tight { public int First; public byte Last; }
internal struct OfAny { public object? It; }
internal struct OfWord(string? it) { public string? It = it; }
[InlineArray(2)] internal struct TwoOfAny { private object? _first; }
[InlineArray(2)] internal struct TwoWords { private string? _first; }
internal enum Fruit { Apple = 1, Pear }
internal enum Coin { Cent = 1, Crown }

/// <summary>Values and arrays of one type that are taken for those of another one.</summary>
internal static unsafe class TakenForAnother
{
    public static int HasReferences() => (RuntimeHelpers.IsReferenceOrContainsReferences<OnlyPointer>() ? 1 : 0) + (RuntimeHelpers.IsReferenceOrContainsReferences<OfWord>() ? 2 : 0) + (RuntimeHelpers.IsReferenceOrContainsReferences<TwoWords>() ? 4 : 0)
        + (RuntimeHelpers.IsReferenceOrContainsReferences<Loose>() ? 8 : 0) + (RuntimeHelpers.IsReferenceOrContainsReferences<(int, OnlyPointer)>() ? 16 : 0) + (RuntimeHelpers.IsReferenceOrContainsReferences<(int, string)>() ? 32 : 0);
    public static int OfAnotherSize(int first, byte last) { Tight t = Unsafe.BitCast<Loose, Tight>(new Loose { First = first, Last = last }); return t.First + t.Last; }
    public static int LengthOf(object? it) => Unsafe.BitCast<OfAny, OfWord>(new OfAny { It = it }).It?.Length ?? -1;
    public static int LengthOfSecond(object? a, object? b) { TwoOfAny two = default; two[0] = a; two[1] = b; TwoWords words = Unsafe.BitCast<TwoOfAny, TwoWords>(two); return words[1]?.Length ?? -1; }
    public static int CoinsOf(Fruit[] all, int i) { ReadOnlySpan<Coin> coins = Unsafe.BitCast<ReadOnlySpan<Fruit>, ReadOnlySpan<Coin>>(all); return (int)coins[i] + coins.Length; }
    public static int WordsOf(object?[] all, int i) { ReadOnlySpan<string?> words = Unsafe.BitCast<ReadOnlySpan<object?>, ReadOnlySpan<string?>>(all); return words[i]?.Length ?? -1; }
    public static bool IsOfCoins(bool isFruit, int n) { object all = isFruit ? new Fruit[n & 3] : new int[n & 3]; return all is Coin[]; }
    public static int AsCoins(int n) { object all = new Fruit[] { (Fruit)n }; return (int)((Coin[])all)[0]; }
    public static bool IsExact(int n) => IsOfFruit((Fruit[])(object)new int[n & 3]);
    [MethodImpl(MethodImplOptions.NoInlining)] private static bool IsOfFruit(Fruit[] all) => all.GetType() == typeof(Fruit[]);
    public static int OfPointers(int n) { object all = new int*[n & 3]; return (all is object[] ? 1 : 2) + (all is uint*[] ? 10 : 20) + (all is int*[] ? 100 : 200); }
    public static int OfFunctions(int n) { object all = new delegate*<int, int>[n & 3][]; return (all is object[] ? 1 : 2) + (all is object[][] ? 10 : 20); }
    public static bool IsExactOfStructs(int n) => IsOfLoose(new Loose[n & 3]);
    [MethodImpl(MethodImplOptions.NoInlining)] private static bool IsOfLoose(Loose[] all) => all.GetType() == typeof(Loose[]);
}

/// <summary>.NET clears no array of these that is asked for so, and nobody knows where the pointers in it lead.</summary>
internal static unsafe class NotCleared
{
    public static bool IsNull(int n) { OnlyPointer[] all = GC.AllocateUninitializedArray<OnlyPointer>((n & 7) + 2048); return all[0].At == null; }
}
