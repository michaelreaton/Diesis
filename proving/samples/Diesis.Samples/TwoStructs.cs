// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Collections.Immutable;
using System.Numerics;
using System.Runtime.InteropServices;

namespace Diesis.Samples;

internal struct Seat { public string Name; public int Row; }
internal struct Coupon { public string Text; public int Worth; }
internal struct TwoNames { public string First; public string Last; }
internal struct OneName { public string Name; }
internal struct OneRow { public int Row; }
internal struct NoRow;
internal struct Sealed(string name, int row) { public string Name = name; private int _row = row; public readonly int Row => _row; public void Next() => _row++; }
internal struct Labeled<T> { public T Label; public int Row; }
internal struct Folder { public Seat In; public long Beside; }
internal struct PerhapsARow { public int? Row; }

[StructLayout(LayoutKind.Explicit)]
internal struct Color { [FieldOffset(0)] public int All; [FieldOffset(0)] public byte Red; }

[StructLayout(LayoutKind.Explicit)]
internal struct SeatOrCoupon { [FieldOffset(0)] public Seat Seat; [FieldOffset(0)] public Coupon Coupon; }

internal struct Duo
{
    public int First, Second;

    /// <summary>Gives each the number of the other.</summary>
    public void Turned(int[] from) { First = from[1]; Second = from[0]; }
}

/// <summary>A model is silent about the color: its fields lie over each other. But a struct is written with all that is in it.</summary>
internal struct Paint { public Color Color; public string Name; }

internal struct Booth { public SeatOrCoupon In; public string Name; }
internal sealed class Lobby { public Paint Paint; public Booth Booth; }

/// <summary>
/// Two places of different types can be one in a type with <c>LayoutKind.Explicit</c>, which needs no <c>unsafe</c>. Each method writes to the one and looks at the other, and <c>Is</c> beside it gives what it gives when both are one.
/// </summary>
internal static class PlacesOfTwoTypes
{
    public static int ByReference(ref Seat a, ref Coupon b) { b.Worth = 9; return a.Row; }
    public static int GivenOut(in Seat a, out Coupon b) { b = default; return a.Row; }
    public static int TheText(in Seat a, ref Coupon b) { b.Text = "longer"; return a.Name.Length; }
    public static int ATextAndAStruct(ref string a, ref Seat b) { b.Name = "longer"; return a.Length; }
    public static int OnlyATextAndAStruct(ref OneName a, ref Seat b) { b.Name = "longer"; return a.Name.Length; }
    public static int BehindTwoTexts(ref TwoNames a, ref Seat b) { b.Name = "longer"; return a.Last.Length; }
    public static int APrivateNumber(ref Sealed a, ref int b) { b = 9; return a.Row; }
    public static int WhetherThereIsOne(ref OneName? a, ref int b) { b = 0; return a.HasValue ? 1 : 9; }
    public static int OfAGenericStruct(ref Labeled<string> a, ref Seat b) { b.Row = 9; return a.Row; }
    public static int OfATuple(ref (string, int) a, ref Seat b) { b.Row = 9; return a.Item2; }
    public static int OneInside(ref Folder a, ref Coupon b) { b.Worth = 9; return a.In.Row; }
    public static int ADate(ref Seat a, ref DateTime b) { b = default; return a.Row; }
    public static int ALargeNumber(ref BigInteger a, ref OneRow b) { b.Row = 9; return a.IsZero ? 1 : 9; }
    public static int TwoSpans(ReadOnlySpan<Seat> a, Span<Coupon> b) { b[0] = new Coupon { Worth = 9 }; return a[0].Row; }
    public static int ASpanAndAReference(ReadOnlySpan<Seat> a, ref Coupon b) { b.Worth = 9; return a[0].Row; }
    public static int NumbersOfTwoTypes(ref PerhapsARow a, ref long b) { b = 0; return a.Row ?? 9; }
    public static int AllOfItWithWhatIsLeftOut(ref Paint a, ref int b) { a = default; return b + 9; }
    public static int AnElementWithWhatIsLeftOut(Paint[] a, ref int b) { a[0] = default; return b + 9; }
    public static int AFieldWithWhatIsLeftOut(Lobby a, ref int b) { a.Paint = default; return b + 9; }
    public static int AnElementWithTwoInOne(Booth[] a, ref Coupon b) { a[0] = default; return b.Worth + 9; }
    public static int AFieldWithTwoInOne(Lobby a, ref Coupon b) { a.Booth = default; return b.Worth + 9; }

    public static int TheValueOfANullable(OneName?[] a, in OneName b) { a[0] = null; return b.Name is null ? 9 : 1; }
    public static int ItselfAndNumbers(int[] a, ref Duo b) { b.Turned(a); return b.Second + 2; }

    public static int ByReferenceIs() { SeatOrCoupon u = One(); return ByReference(ref u.Seat, ref u.Coupon); }
    public static int GivenOutIs() { SeatOrCoupon u = One(); return GivenOut(in u.Seat, out u.Coupon) + 9; }
    public static int TheTextIs() { SeatOrCoupon u = One(); return TheText(in u.Seat, ref u.Coupon) + 3; }
    public static int ATextAndAStructIs() { Text u = default; u.Name = "a"; return ATextAndAStruct(ref u.Name, ref u.Seat) + 3; }
    public static int OnlyATextAndAStructIs() { Text u = default; u.Seat.Name = "a"; return OnlyATextAndAStruct(ref u.Only, ref u.Seat) + 3; }
    public static int BehindTwoTextsIs() { Text u = default; u.Behind.Name = "a"; return BehindTwoTexts(ref u.Two, ref u.Behind) + 3; }
    public static int APrivateNumberIs() { Number u = default; u.Sealed = new Sealed("a", 1); return APrivateNumber(ref u.Sealed, ref u.Behind); }
    public static int WhetherThereIsOneIs() { Number u = default; u.Perhaps = new OneName { Name = "a" }; return WhetherThereIsOne(ref u.Perhaps, ref u.First); }
    public static int OfAGenericStructIs() { Text u = default; u.Seat.Row = 1; return OfAGenericStruct(ref u.Labeled, ref u.Seat); }
    public static int OfATupleIs() { Text u = default; u.Seat.Row = 1; return OfATuple(ref u.Tuple, ref u.Seat); }
    public static int OneInsideIs() { Inside u = default; u.Folder.In.Row = 1; return OneInside(ref u.Folder, ref u.Coupon); }
    public static int ADateIs() { Number u = default; u.Seat.Row = 1; return ADate(ref u.Seat, ref u.Date) + 9; }
    public static int ALargeNumberIs() { Large u = default; return ALargeNumber(ref u.Number, ref u.Row); }
    public static int TwoSpansIs() { SeatOrCoupon u = One(); return TwoSpans(new ReadOnlySpan<Seat>(ref u.Seat), new Span<Coupon>(ref u.Coupon)); }
    public static int ASpanAndAReferenceIs() { SeatOrCoupon u = One(); return ASpanAndAReference(new ReadOnlySpan<Seat>(ref u.Seat), ref u.Coupon); }
    public static int NumbersOfTwoTypesIs() { Numbers u = default; u.Perhaps.Row = 1; return NumbersOfTwoTypes(ref u.Perhaps, ref u.Long); }
    public static int AllOfItWithWhatIsLeftOutIs() { Paint p = default; p.Color.All = 1; return AllOfItWithWhatIsLeftOut(ref p, ref p.Color.All); }
    public static int AnElementWithWhatIsLeftOutIs() { Paint[] p = [default]; p[0].Color.All = 1; return AnElementWithWhatIsLeftOut(p, ref p[0].Color.All); }
    public static int AFieldWithWhatIsLeftOutIs() { var p = new Lobby(); p.Paint.Color.All = 1; return AFieldWithWhatIsLeftOut(p, ref p.Paint.Color.All); }
    public static int AnElementWithTwoInOneIs() { Booth[] p = [default]; p[0].In.Coupon.Worth = 1; return AnElementWithTwoInOne(p, ref p[0].In.Coupon); }
    public static int AFieldWithTwoInOneIs() { var p = new Lobby(); p.Booth.In.Coupon.Worth = 1; return AFieldWithTwoInOne(p, ref p.Booth.In.Coupon); }

    public static int TheValueOfANullableIs() { OneName?[] p = [new OneName { Name = "a" }]; return TheValueOfANullable(p, in Nullable.GetValueRefOrDefaultRef(ref p[0])); }
    public static int ItselfAndNumbersIs() { int[] p = [1, 7]; return ItselfAndNumbers(p, ref MemoryMarshal.Cast<int, Duo>(p.AsSpan())[0]); }

    private static SeatOrCoupon One() => new() { Seat = new Seat { Name = "a", Row = 1 } };

    [StructLayout(LayoutKind.Explicit)]
    private struct Text
    {
        [FieldOffset(0)] public string Name;
        [FieldOffset(0)] public OneName Only;
        [FieldOffset(0)] public Seat Seat;
        [FieldOffset(0)] public Labeled<string> Labeled;
        [FieldOffset(0)] public (string, int) Tuple;
        [FieldOffset(24)] public TwoNames Two;
        [FieldOffset(32)] public Seat Behind;
    }

    [StructLayout(LayoutKind.Explicit)]
    private struct Number
    {
        [FieldOffset(0)] public Sealed Sealed;
        [FieldOffset(0)] public Seat Seat;
        [FieldOffset(8)] public int Behind;
        [FieldOffset(8)] public DateTime Date;
        [FieldOffset(16)] public OneName? Perhaps;
        [FieldOffset(16)] public int First;
    }

    [StructLayout(LayoutKind.Explicit)]
    private struct Inside { [FieldOffset(0)] public Folder Folder; [FieldOffset(8)] public Coupon Coupon; }

    [StructLayout(LayoutKind.Explicit)]
    private struct Large { [FieldOffset(0)] public BigInteger Number; [FieldOffset(8)] public OneRow Row; }

    [StructLayout(LayoutKind.Explicit)]
    private struct Numbers { [FieldOffset(0)] public PerhapsARow Perhaps; [FieldOffset(0)] public long Long; }
}

/// <summary>Here no field of a class or a struct lets both be one place: an object is never where a number is, and an array or an object has what its type says. Only two references to other types in one place could, and the guide says that nobody does that.</summary>
internal static class PlacesOfTwoTypesThatAreApart
{
    public static int ATextAndANumber(ref string a, ref int b) { b = 9; return a.Length; }
    public static int TextsAndNumbers(ref TwoNames a, ref OneRow b) { b.Row = 9; return a.Last.Length; }
    public static int ATextAndNoRow(ref string a, ref NoRow b) { b = default; return a.Length; }
    public static int ATextAndADate(in OneName a, out DateTime b) { b = default; return a.Name.Length; }
    public static int AnArrayAndAnotherStruct(Seat[] a, ref Coupon b) { b.Worth = 9; return a[0].Row; }
    public static int AListAndAnotherStruct(List<Seat> a, Span<Coupon> b) { b[0] = new Coupon { Worth = 9 }; return a[0].Row; }
    public static int TextsAndAStruct(string[] a, ref Seat b) { b.Name = "longer"; return a[0].Length; }
    public static int AnObjectAndAStruct(Keeps<string> a, ref Seat b) { b.Name = "longer"; return a.It.Length; }
    public static int NumbersAndAStruct(int[] a, ref Seat b) { b.Row = 9; return a[0]; }
    public static int AMemoryAndWhatIsLeftOut(Memory<int> a, ref Paint b) { b = default; return a.Span[0]; }
}

/// <summary>A type for each way in which objects and numbers can stand in a variable. Any two of them are laid over each other, as far as .NET lets them.</summary>
internal sealed class TypesOfPlaces
{
    public string? Text;
    public object? Object;
    public int[]? Array;
    public int[,]? Table;
    public Action? Action;
    public IComparable? Interface;
    public byte Byte;
    public char Char;
    public long Long;
    public double Double;
    public DayOfWeek Day;
    public decimal Decimal;
    public Int128 Wide;
    public DateTime Date;
    public Guid Guid;
    public BigInteger Large;
    public Memory<int> Memory;
    public ImmutableArray<int> Immutable;
    public ArraySegment<byte> Segment;
    public KeyValuePair<string, int> Pair;
    public KeyValuePair<string, string> PairOfTexts;
    public (string, string) Texts;
    public (int, long) Numbers;
    public int? Perhaps;
    public Seat Seat;
    public TwoNames TwoNames;
    public OneName OneName;
    public OneName? PerhapsAName;
    public OneRow OneRow;
    public NoRow NoRow;
    public Labeled<string> Labeled;
    public Labeled<NoRow> LabeledByNothing;
    public Labeled<Seat> LabeledByASeat;
    public Folder Folder;
    public Color Color;
    public SeatOrCoupon SeatOrCoupon;
    public NameWithNothing NameWithNothing;
    public FarName FarName;
    public WideName WideName;
    public TextPair TextPair;
    public NumberQuad NumberQuad;
    public WithRoom WithRoom;
}

/// <summary>Between the two are 15 bytes that are no field, and an object needs 8.</summary>
internal struct WithRoom { public byte One; public Int128 Wide; }

internal struct NameWithNothing { public string Name; public NoRow Nothing; }

[StructLayout(LayoutKind.Explicit)]
internal struct FarName { [FieldOffset(8)] public string Name; }

[StructLayout(LayoutKind.Sequential, Size = 24)]
internal struct WideName { public string Name; }

[System.Runtime.CompilerServices.InlineArray(3)]
internal struct TextPair { private string _first; }

[System.Runtime.CompilerServices.InlineArray(4)]
internal struct NumberQuad { private int _first; }
