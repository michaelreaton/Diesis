// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System.Runtime.CompilerServices;

namespace Diesis.Samples.Memory;

[InlineArray(16)]
internal struct Sixteen { private uint _first; }

internal struct Wrapped(Sixteen all) { public Sixteen All = all; }

/// <summary>
/// Copies of structs to places that lie partly over the ones where they are read. .NET copies these in pieces, and sees through variables and small methods: with optimization, the last numbers are others than the code says.
/// </summary>
internal static class Copies
{
    private const MethodImplOptions AtOnce = MethodImplOptions.AggressiveOptimization | MethodImplOptions.NoInlining;

    private static uint[] Numbers() { uint[] all = new uint[48]; for (int i = 0; i < all.Length; i++) all[i] = (uint)i * 7; return all; }
    private static ref Sixteen At(uint[] all, int place) => ref Unsafe.As<uint, Sixteen>(ref all[place & 31]);

    [MethodImpl(AtOnce)] public static uint[] Direct(int by) { uint[] all = Numbers(); At(all, by) = At(all, 0); return all; }
    [MethodImpl(AtOnce)] public static uint[] Back(int by) { uint[] all = Numbers(); At(all, 0) = At(all, by); return all; }
    [MethodImpl(AtOnce)] public static uint[] ByVariables(int by) { uint[] all = Numbers(); Sixteen some = At(all, 0); Sixteen same = some; At(all, by) = same; return all; }
    [MethodImpl(AtOnce)] public static uint[] ByMethod(int by) { uint[] all = Numbers(); At(all, by) = Read(ref At(all, 0)); return all; }
    [MethodImpl(AtOnce)] public static uint[] ByParameter(int by) { uint[] all = Numbers(); Write(ref At(all, by), At(all, 0)); return all; }
    [MethodImpl(AtOnce)] public static uint[] Unwrapped(int by) { uint[] all = Numbers(); Wrapped one = Unsafe.As<Sixteen, Wrapped>(ref At(all, 0)); At(all, by) = one.All; return all; }
    [MethodImpl(AtOnce)] public static uint[] Wrapped(int by) { uint[] all = Numbers(); Wrapped one = new(At(all, 0)); Unsafe.As<Sixteen, Wrapped>(ref At(all, by)) = one; return all; }
    [MethodImpl(AtOnce)] public static uint[] OnTwoWays(int by, bool isFirst) { uint[] all = Numbers(); Sixteen some = isFirst ? At(all, 0) : At(all, 1); At(all, by) = some; return all; }
    [MethodImpl(AtOnce)] public static uint[] Part(int by) { uint[] all = Numbers(); (Sixteen, uint) two = (At(all, 0), 1); At(all, by) = two.Item1; return all; }

    /// <summary>These two go through a method that has a model of its own. The one says from where it reads, and the other does not say what becomes of its value.</summary>
    [MethodImpl(AtOnce)] public static uint[] ByLongMethod(int by) { uint[] all = Numbers(); At(all, 16 + (by & 15)) = ReadChecked(all, 0); return all; }
    [MethodImpl(AtOnce)] public static uint[] ByLongParameter(int by) { uint[] all = Numbers(); WriteChecked(all, 16 + (by & 15), At(all, 0)); return all; }

    /// <summary>Whole values of their type lie apart, whatever way they go.</summary>
    public static Sixteen[] Elements(int i, int j) { var all = new Sixteen[4]; all[i & 3][5] = 7; all[j & 3] = all[i & 3]; Sixteen some = all[j & 3]; all[(i + 1) & 3] = some; return all; }

    private static Sixteen Read(ref Sixteen of) => of;
    private static void Write(ref Sixteen to, Sixteen value) => to = value;
    private static Sixteen ReadChecked(uint[] all, int place) { if (all.Length != 48) throw new System.ArgumentException("There are not enough numbers.", nameof(all)); return At(all, place); }
    private static void WriteChecked(uint[] all, int place, Sixteen value) { if (all.Length != 48) throw new System.ArgumentException("There are not enough numbers.", nameof(all)); At(all, place) = value; }
}
