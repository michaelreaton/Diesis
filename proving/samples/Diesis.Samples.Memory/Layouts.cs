// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Runtime.CompilerServices;
using System.Runtime.InteropServices;
using System.Runtime.Intrinsics;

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

/// <summary>The vector stands at a multiple of 64 bytes, with a pointer behind it or without.</summary>
internal struct WithVector { public byte Mark; public Vector512<int> Numbers; }

internal unsafe struct WithVectorAndPointer { public byte Mark; public Vector512<int> Numbers; public int* Place; }

/// <summary>.NET takes the size that the code gives as it is, so long as nothing ends behind it. Two bytes stand behind the pointer, and the whole is 10 bytes long.</summary>
[StructLayout(LayoutKind.Sequential, Size = 1)]
internal unsafe struct ShorterWithPointer { public int* Place; public short Mark; }

internal unsafe struct AroundShorter { public ShorterWithPointer Shorter; public byte Mark; }

internal struct Outer { public Spread Inside; public byte Mark; public Key Key; }

/// <summary>It leaves the order of its fields to .NET, and has only one.</summary>
[StructLayout(LayoutKind.Auto)]
internal struct Alone { public short Number; }

/// <summary>.NET puts the long number first, then the short one and the mark, and the struct last.</summary>
[StructLayout(LayoutKind.Auto)]
internal struct Free { public byte Mark; public Key Key; public short Number; public long Long; }

/// <summary>These three keep their order, though .NET chooses the order in one of them.</summary>
internal struct AroundAlone { public byte Mark; public Alone Alone; public DateTime Time; }

/// <summary>A time is one number, so it can lie over others.</summary>
[StructLayout(LayoutKind.Explicit)]
internal struct Several { [FieldOffset(0)] public long Number; [FieldOffset(0)] public DateTime Time; [FieldOffset(0)] public TimeSpan Span; [FieldOffset(0)] public double Real; [FieldOffset(8)] public string? Name; }

/// <summary>A class with fields over each other: two numbers in part, and arrays of several types, of which nobody asks .NET which one is there.</summary>
[StructLayout(LayoutKind.Explicit)]
internal sealed class Buffers { [FieldOffset(0)] public int Count; [FieldOffset(2)] public ushort High; [FieldOffset(8)] public byte[]? Bytes; [FieldOffset(8)] public float[]? Reals; [FieldOffset(8)] public object? Any; }

[InlineArray(300)]
internal struct ManyNumbers { private int _first; }

/// <summary>It has more parts than the evaluation stack of a model takes, and three bytes behind the first one that belong to none.</summary>
internal struct Many { public byte Mark; public ManyNumbers Numbers; public Spread Spread; }

internal struct ManyNamed { public byte Mark; public ManyNumbers Numbers; public string? Name; public Spread Spread; }

internal sealed class HasMany { public Many Own; public ManyNamed Named; }

internal struct NamedSpread { public string? Name; public Spread Spread; }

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
        6 => sizeof(Overlaid), 7 => sizeof(FiveShorts), 8 => sizeof(Buffered), 9 => sizeof(Outer), 10 => sizeof(decimal), 11 => sizeof(Int128), 12 => sizeof(DateTime), 13 => sizeof(Guid), 14 => sizeof(Alone), 15 => sizeof(AroundAlone), 16 => sizeof(Free), 17 => sizeof((byte, int, short)), 18 => sizeof(WithVector), 19 => sizeof(WithVectorAndPointer),
        20 => sizeof(ShorterWithPointer), 21 => sizeof(AroundShorter), _ => sizeof(bool),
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

    public static long NumberOf(DateTime time) => new Several { Time = time }.Number;
    public static DateTime TimeOf(long number, string? name) { var it = new Several { Number = number & long.MaxValue / 4, Name = name }; return it.Name is null ? it.Time : it.Time.AddTicks(1); }
    public static TimeSpan SpanIn(ref Several it, DateTime time) { it.Time = time; return it.Span; }
    public static string? NameIn(Several[] all, int at) { all[at].Real = 1; return all[at].Number == 0x3FF0000000000000 ? all[at].Name : ""; }
    public static byte ByteOf(DateTime[] all, int at) => MemoryMarshal.AsBytes(MemoryMarshal.Cast<DateTime, long>(all.AsSpan()))[at];
    public static ulong Seen(ref DateTime time) => Unsafe.As<DateTime, ulong>(ref time);
    public static AroundAlone Around(AroundAlone it, short number, DateTime time) { it.Alone.Number = number; it.Mark++; it.Time = time; return it; }
    public static byte ByteOf(Free[] all, int at) => MemoryMarshal.AsBytes<Free>(all)[at];
    public static byte ByteOf(AroundAlone[] all, int at) => MemoryMarshal.AsBytes<AroundAlone>(all)[at];
    public static byte ByteOf((byte, int, short)[] all, int at) => MemoryMarshal.AsBytes<(byte, int, short)>(all)[at];
    public static byte ByteOf(WithVector[] all, int at) => MemoryMarshal.AsBytes<WithVector>(all)[at];
    public static WithVector Marked(byte mark, Vector512<int> numbers) => new() { Mark = mark, Numbers = numbers };
    public static int LastOf(int first, int last) { int* two = stackalloc int[2] { first, last }; var it = new WithVectorAndPointer { Mark = 1, Numbers = Vector512.Create(first), Place = two + 1 }; return it.Mark + it.Numbers[3] + *it.Place; }
    public static int EndOf(short mark, byte behind)
    {
        AroundShorter it = default;
        (it.Shorter.Mark, it.Mark) = (mark, behind);
        return it.Shorter.Mark + (it.Mark << 16);
    }

    public static int PlaceOfVector(ref WithVector it) => (int)Unsafe.ByteOffset(ref it.Mark, ref Unsafe.As<Vector512<int>, byte>(ref it.Numbers));
    public static long BothOf((int, int) pair) => Unsafe.As<(int, int), long>(ref pair);
    public static (int, int) PairIn(ref long both) => Unsafe.As<long, (int, int)>(ref both);
    public static int Fill(Buffers it, byte[] all) { it.Bytes = all; it.Count = all.Length; it.High++; return it.Count; }
    public static int LengthIn(Buffers it) => it.Any is byte[] ? it.Bytes!.Length : it.Any is float[] ? it.Reals!.Length : -1;
    public static float RealAt(Buffers it, int at) => it.Reals![at];
    public static Buffers Copied(Buffers it) => new() { Any = it.Any, Count = it.Count };

    /// <summary>The evaluation stack has a value here with more parts than a model writes down.</summary>
    public static int Parts(Many[] all, int at) { Many one = all[at]; all[at].Mark++; return one.Mark + one.Numbers[5] + one.Spread.Last; }
    public static void Put(HasMany to, Many[] all, int at) => to.Own = all[at];
    public static void Make(HasMany to, byte mark, Spread spread, string? name) { to.Own = new Many { Mark = mark, Spread = spread }; to.Named = new ManyNamed { Mark = mark, Numbers = to.Own.Numbers, Name = name, Spread = spread }; }
    public static string? PutNamed(HasMany to, ref ManyNamed it) { to.Named = it; it.Name = ""; return to.Named.Name; }
    public static int Twice(HasMany at, int number) { Many one = at.Own; one.Numbers[299] += number; at.Own = one; Many other = at.Own; return other.Numbers[299] + other.Mark; }

    /// <summary>Nobody says whether .NET copies what lies between two fields, so a model knows nothing of it afterwards.</summary>
    public static byte Between(NamedSpread[] all, int from, int to)
    {
        all[from].Name = "from";
        MemoryMarshal.AsBytes(new Span<Spread>(ref all[from].Spread))[3] = 7;
        all[to] = all[from];
        return MemoryMarshal.AsBytes(new Span<Spread>(ref all[to].Spread))[3];
    }

    public static byte BetweenMany(Many[] all, int from, int to)
    {
        MemoryMarshal.AsBytes(all.AsSpan(from, 1))[2] = 7;
        all[to] = all[from];
        return MemoryMarshal.AsBytes(all.AsSpan(to, 1))[2];
    }

    /// <summary>The lower half stands first.</summary>
    public static uint HalfOf(ulong[] all, int at) => MemoryMarshal.Cast<ulong, uint>(all.AsSpan())[at];
    public static void SetHalf(ulong[] all, int at, uint to) => MemoryMarshal.Cast<ulong, uint>(all.AsSpan())[at] = to;
    public static ulong Bits(double it) => *(ulong*)&it;
    public static ulong Halves(uint low, uint high) { uint* two = stackalloc uint[2] { low, high }; return *(ulong*)two; }
}
