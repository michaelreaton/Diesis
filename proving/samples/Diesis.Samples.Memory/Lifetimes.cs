// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Runtime.CompilerServices;

namespace Diesis.Samples.Memory;

/// <summary>An object with an address.</summary>
internal sealed unsafe class PointerBox
{
    public int* At;
    public nint Number;
}

/// <summary>Pointers to objects that only a <c>fixed</c> holds. Behind it the collector may move the object at any time, and then a pointer that somebody still has leads anywhere.</summary>
internal static unsafe class Lifetimes
{
    public static int Inside(int[] all) { int sum = 0; fixed (int* at = all) { int* next = at; for (int i = 0; i < all.Length; i++) sum += *next++; } return sum; }
    public static int InnerAndOuter(int[] a, int[] b) { fixed (int* x = a) { int* outer = x; int sum; fixed (int* y = b) sum = b.Length == 0 ? 0 : *y; return sum + (a.Length == 0 ? 0 : *outer); } }
    public static bool AsNumber(int[] all) { nint kept; fixed (int* at = all) kept = (nint)at; return kept == 0; }
    public static int OfTheStack(int[] all, int n) { int own = n; int* kept = &own; int sum; fixed (int* at = all) sum = all.Length == 0 ? 0 : *at; return sum + *kept; }
    public static int InEachRound(int[] all) { int sum = 0; for (int i = 0; i < all.Length; i++) fixed (int* at = &all[i]) sum += *at; return sum; }

    /// <summary>A number that was a pointer stands where a number belongs.</summary>
    public static bool AsNumberInAPlace(int n) { nint at = 0; PutAddress(ref n, ref at); return at == (nint)Unsafe.AsPointer(ref n); }
    [MethodImpl(MethodImplOptions.NoInlining)] private static void PutAddress(ref int of, ref nint at) => at = (nint)Unsafe.AsPointer(ref of);
}

/// <summary>The same, with a pointer that goes on for too long.</summary>
internal static unsafe class AfterFixed
{
    public static bool InAVariable(int[] all) { int* kept; fixed (int* at = all) kept = at; fixed (int* at = all) return at == kept; }
    public static bool InAStruct(int[] all) { OnlyPointer kept = default; fixed (int* at = all) { kept.At = at; kept.Count = all.Length; } fixed (int* at = all) return at == kept.At && kept.Count > 0; }
    public static bool InALoop(int[] all, int n) { int* kept = null; bool isSame = true; for (int i = 0; i < (n & 3); i++) fixed (int* at = all) { isSame &= kept == null || kept == at; kept = at; } return isSame; }
    public static bool OfASmallMethod(int[] all) { int* kept = Begin(all); GC.Collect(); fixed (int* at = all) return at == kept; }
    private static int* Begin(int[] all) { fixed (int* at = all) return at; }
}

/// <summary>Pointers that somebody else can have for longer. Whether they are still good then, the method does not know.</summary>
internal static unsafe class GivenAway
{
    public static int* AsResult(int[] all) { fixed (int* at = all) return at; }
    public static OnlyPointer InAResult(int[] all) { fixed (int* at = all) return new OnlyPointer { At = at, Count = all.Length }; }
    public static void InAField(PointerBox box, int[] all) { fixed (int* at = all) box.At = at; }
    public static void Given(PointerBox box, int* at) => box.At = at;

    public static void OfNothing(PointerBox box) => box.At = null;
    public static void OfANumber(PointerBox box, nint at) => box.At = (int*)at;
    public static void OfAnother(PointerBox box, PointerBox other) => box.At = other.At;
    public static void AsNumber(PointerBox box, int[] all) { fixed (int* at = all) box.Number = (nint)at; }
    public static int* GivenBack(int* at) => at + 1;
}
