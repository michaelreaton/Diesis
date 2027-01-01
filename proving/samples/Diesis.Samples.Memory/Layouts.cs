// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Runtime.CompilerServices;
using System.Runtime.InteropServices;

namespace Diesis.Samples.Memory;

/// <summary>Seven bytes that belong to no field stand before the number and six behind the last field.</summary>
internal struct Spread { public byte First; public long Number; public short Last; }

[StructLayout(LayoutKind.Sequential, Pack = 1)]
internal struct Packed { public byte First; public long Number; public short Last; }

[StructLayout(LayoutKind.Sequential, Pack = 2)]
internal struct HalfPacked { public byte First; public long Number; public byte Last; }

/// <summary>.NET does not round this size up, so in an array the second key begins at byte 20.</summary>
[StructLayout(LayoutKind.Explicit, Size = 20)]
internal struct Key { [FieldOffset(0)] public ulong Low; [FieldOffset(8)] public ulong Middle; [FieldOffset(16)] public uint High; }

[StructLayout(LayoutKind.Sequential, Size = 13)]
internal struct Longer { public int Number; public byte Last; }

/// <summary>A size that is too small for the fields says nothing but that the size is not rounded up.</summary>
[StructLayout(LayoutKind.Sequential, Size = 1)]
internal struct Shorter { public long Number; public byte Last; }

[StructLayout(LayoutKind.Explicit)]
internal struct Overlaid { [FieldOffset(0)] public ulong Whole; [FieldOffset(0)] public uint Low; [FieldOffset(4)] public uint High; [FieldOffset(7)] public byte Top; }

[InlineArray(5)]
internal struct FiveShorts { private short _first; }

internal unsafe struct Buffered { public int Count; public fixed byte Bytes[12]; }

/// <summary>With a reference in it .NET chooses the order of the fields, so a model does not say where they stand.</summary>
internal struct Named { public byte Mark; public string? Name; public long Number; }

internal struct Outer { public Spread Inside; public byte Mark; public Key Key; }

/// <summary>An enum in a generic type has the type parameters of that type, and is a number as any other.</summary>
internal static class Lamp<T>
{
    internal enum State : short { Off, On = 5, Dim }

    public static State Next(State now) => now switch { State.Off => State.On, State.On => State.Dim, _ => State.Off };
}

internal static class LampOfText { public static Lamp<string>.State Next(Lamp<string>.State now) => Lamp<string>.Next(now); }

/// <summary>Where the fields of a struct stand, seen through the bytes of an array and through references of other types.</summary>
internal static unsafe class Layouts
{
    public static int Sizes(int which) => which switch
    {
        0 => sizeof(Spread), 1 => sizeof(Packed), 2 => sizeof(HalfPacked), 3 => sizeof(Key), 4 => sizeof(Longer), 5 => sizeof(Shorter),
        6 => sizeof(Overlaid), 7 => sizeof(FiveShorts), 8 => sizeof(Buffered), 9 => sizeof(Outer), 10 => sizeof(decimal), 11 => sizeof(Int128), 12 => sizeof(DateTime), 13 => sizeof(Guid), _ => sizeof(bool),
    };

    /// <summary>A value on the stack may have anything between its fields, and this writes all of it.</summary>
    public static byte SpreadByte(byte first, long number, short last, int at)
    {
        Span<Spread> one = stackalloc Spread[1];
        one.Clear();
        (one[0].First, one[0].Number, one[0].Last) = (first, number, last);
        return MemoryMarshal.AsBytes(one)[at];
    }

    public static byte ByteOf(Packed[] all, int at) => MemoryMarshal.AsBytes<Packed>(all)[at];
    public static byte ByteOf(HalfPacked[] all, int at) => MemoryMarshal.AsBytes<HalfPacked>(all)[at];
    public static byte ByteOf(Key[] all, int at) => MemoryMarshal.AsBytes<Key>(all)[at];
    public static byte ByteOf(Longer[] all, int at) => MemoryMarshal.AsBytes<Longer>(all)[at];
    public static byte ByteOf(Shorter[] all, int at) => MemoryMarshal.AsBytes<Shorter>(all)[at];
    public static byte ByteOf(FiveShorts[] all, int at) => MemoryMarshal.AsBytes<FiveShorts>(all)[at];
    public static byte ByteOf(Buffered[] all, int at) => MemoryMarshal.AsBytes<Buffered>(all)[at];

    public static ulong Middle(Key[] all, int at) => all[at].Middle;
    public static void SetHigh(Key[] all, int at, uint high) => all[at].High = high;
    public static uint HighOf(Overlaid it) => it.High;
    public static ulong WithTop(Overlaid it, byte top) { it.Top = top; return it.Whole; }
    public static ulong WithLow(ref Overlaid it, uint low) { it.Low = low; return it.Whole; }
    public static short Third(ref FiveShorts it) => it[2];
    public static short At(ref FiveShorts it, int at) => it[at];
    public static void Set(ref FiveShorts it, int at, short to) => it[at] = to;
    public static int Sum(FiveShorts it) { int sum = 0; foreach (short one in it) sum += one; return sum; }
    public static byte Sixth(ref Buffered it) => it.Bytes[6];
    public static void Put(ref Buffered it, byte to) { it.Bytes[it.Count & 7] = to; it.Count++; }
    public static Outer Changed(Outer it, long number) { it.Inside.Number = number; it.Key.High++; return it; }
    public static void ChangeInside(ref Outer it, long number) { ref Spread inside = ref it.Inside; inside.Number = number; it.Mark = (byte)inside.Number; }
    public static Named Swapped(Named a, Named b) => new() { Mark = a.Mark, Name = b.Name, Number = a.Number };
    public static void Move(Named[] all, int from, int to) => all[to] = all[from];
    public static string? NameAt(Named[] all, int at) => all[at].Name;
    public static bool AreSame(Key a, Key b) => MemoryMarshal.AsBytes(new ReadOnlySpan<Key>(ref a)).SequenceEqual(MemoryMarshal.AsBytes(new ReadOnlySpan<Key>(ref b)));

    /// <summary>The lower half stands first.</summary>
    public static uint HalfOf(ulong[] all, int at) => MemoryMarshal.Cast<ulong, uint>(all.AsSpan())[at];
    public static void SetHalf(ulong[] all, int at, uint to) => MemoryMarshal.Cast<ulong, uint>(all.AsSpan())[at] = to;
    public static ulong Bits(double it) => *(ulong*)&it;
    public static ulong Halves(uint low, uint high) { uint* two = stackalloc uint[2] { low, high }; return *(ulong*)two; }
}
