// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;

namespace Diesis.Samples;

internal enum SmallStep : byte { None, One }

internal struct Mixed<T> { public bool Flag; public T Small; public long Large; }

internal struct MixedTwice { public Mixed<ushort> In; public char Beside; }

/// <summary>
/// One way leaves a zero in a number of 8 or 16 bits, and another one a number that is 1 or 0, as a <c>bool</c> says. The first way calls a method that can throw, so the two meet in a place of its own and not in a choice.
/// </summary>
internal static class MeetingWays
{
    private static int Checked(int n) => n < 0 ? throw new ArgumentOutOfRangeException(nameof(n)) : n;

    public static Mixed<byte> AByte(bool one, int a) { Mixed<byte> p = default; if (a > 5) Checked(a - 9); else p.Small = (byte)(one ? 0 : 1); p.Flag = true; return p; }
    public static Mixed<sbyte> AnSByte(bool one, int a) { Mixed<sbyte> p = default; if (a > 5) Checked(a - 9); else p.Small = (sbyte)(one ? 1 : 0); p.Flag = true; return p; }
    public static Mixed<short> AShort(bool one, int a) { Mixed<short> p = default; if (a > 5) Checked(a - 9); else p.Small = (short)(one ? 0 : 1); return p; }
    public static Mixed<char> AChar(bool one, int a) { Mixed<char> p = default; if (a > 5) Checked(a - 9); else p.Small = (char)(one ? 1 : 0); return p; }
    public static Mixed<SmallStep> AnEnum(bool one, int a) { Mixed<SmallStep> p = default; if (a > 5) Checked(a - 9); else p.Small = (SmallStep)(one ? 1 : 0); return p; }
    public static Mixed<bool> ABool(bool one, int a) { Mixed<bool> p = default; if (a > 5) Checked(a - 9); else p.Small = !one; return p; }
    public static Mixed<uint> AnInt(bool one, int a) { Mixed<uint> p = default; if (a > 5) Checked(a - 9); else p.Small = one ? 1u : 0u; return p; }
    public static Mixed<long> ALong(bool one, int a) { Mixed<long> p = default; if (a > 5) Checked(a - 9); else p.Small = one ? 0 : 1; return p; }
    public static MixedTwice Inside(bool one, int a) { MixedTwice p = default; if (a > 5) Checked(a - 9); else { p.In.Small = (ushort)(one ? 0 : 1); p.Beside = (char)(one ? 1 : 0); } p.In.Flag = one; return p; }
    public static (byte, int) OfATuple(bool one, int a) { (byte, int) p = (0, 0); if (a > 5) Checked(a - 9); else p.Item1 = (byte)(one ? 0 : 1); p.Item2 = a; return p; }
    public static long ReadAfterwards(bool one, int a) { Mixed<short> p = default; if (a > 5) Checked(a - 9); else p.Small = (short)(one ? 0 : 1); return p.Small - 2L; }
    public static Mixed<byte> OnBothWays(bool one, int a) { Mixed<byte> p = default; if (a > 5) { p.Small = (byte)(one ? 1 : 0); Checked(a - 9); } else { p.Small = (byte)(one ? 0 : 1); } return p; }
    public static byte InRounds(bool one, int a, int rounds) { byte p = 0; if (a > 5) Checked(a - 9); else p = (byte)(one ? 0 : 1); for (int i = 0; i < (rounds & 7); i++) p += 90; return p; }
    public static Mixed<sbyte> FieldInRounds(bool one, int a, int rounds) { Mixed<sbyte> p = default; if (a > 5) Checked(a - 9); else p.Small = (sbyte)(one ? 0 : 1); for (int i = 0; i < (rounds & 7); i++) { p.Large += p.Small; p.Small += 90; } return p; }
}

/// <summary>A <c>long</c> that is 1 or 0 because of a condition has 64 bits in every calculation. Only what comes down from above the 32 lowest bits shows it.</summary>
internal static class WideBools
{
    private static long One(int n) { long x = n is 1 or 2 ? 1L : 0L; return x; }

    public static uint And(bool a, bool b, int k) { long x, y; if (a) { k++; x = 1L; } else { x = 0L; } if (b) { k++; y = 1L; } else { y = 0L; } return (uint)((ulong)~(x & y) >> 1) + (uint)k; }
    public static uint Or(bool a, bool b, int k) { long x, y; if (a) { k++; x = 1L; } else { x = 0L; } if (b) { k++; y = 1L; } else { y = 0L; } return (uint)((ulong)~(x | y) >> 1) - (uint)k; }
    public static uint Xor(bool a, bool b, int k) { long x, y; if (a) { k++; x = 1L; } else { x = 0L; } if (b) { k++; y = 1L; } else { y = 0L; } return (uint)((ulong)~(x ^ y) >> 1) ^ (uint)k; }
    public static uint WithAConstant(int n) { long x = n is 1 or 2 ? 1L : 0L; return (uint)((ulong)~(x ^ 1L) >> 1); }
    public static ulong Unsigned(int n, int m) { ulong x = n is 1 or 2 ? 1UL : 0UL, y = m is 1 or 2 ? 1UL : 0UL; return ~(x | y) >> 3; }
    public static long Returned(int n, int m) { long x = n is 1 or 2 ? 1L : 0L, y = m is 1 or 2 ? 1L : 0L; return x & y; }
    public static long Added(int n, int m) { long x = n is 1 or 2 ? 1L : 0L, y = m is 1 or 2 ? 1L : 0L; return (x | y) - 2L; }
    public static bool Compared(int n, int m) { long x = n is 1 or 2 ? 1L : 0L, y = m is 1 or 2 ? 1L : 0L; return (x ^ y) == 0L; }
    public static long Chosen(bool c, int n, int m) { long x = n is 1 or 2 ? 1L : 0L, y = m is 1 or 2 ? 1L : 0L; return c ? x & y : 5L; }
    public static long OfACall(int n, int m) => ~(One(n) & One(m));
    public static int Narrow(int n, int m) { int x = n is 1 or 2 ? 1 : 0, y = m is 1 or 2 ? 1 : 0; return ~(x & y) >> 1; }
}
