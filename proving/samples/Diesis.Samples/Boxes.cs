// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Runtime.CompilerServices;

namespace Diesis.Samples;

internal interface IMarbleRun { int After(object? other); int Inside(object? other); }

/// <summary>A struct that is called by way of an interface is called in its box, so <c>this</c> leads into the object.</summary>
internal struct Marble : IMarbleRun
{
    public int Row;
    public int After(object? other) { Row = 9; return other is Marble marble ? marble.Row : 0; }
    public int Inside(object? other) => other is Marble ? PlacesInABox.AField(other, ref Row) : 0;
}

internal struct NamedMarble { public string Name; }

internal sealed class Pouch { public Marble Marble; public int[] Rows = []; }

/// <summary>
/// What an <c>object</c> with a struct in it has can change, too. Each method writes to a place and then looks into the object, and <c>Is</c> beside it gives what it gives when the place is the one in the object.
/// </summary>
internal static class PlacesInABox
{
    public static int AStruct(object? a, ref Marble b) { b.Row = 9; return a is Marble marble ? marble.Row : 0; }
    public static int AField(object? a, ref int b) { b = 9; return a is Marble marble ? marble.Row : 0; }
    public static int ANumber(object? a, ref int b) { b = 9; return a is int number ? number : 0; }
    public static int GivenOut(object? a, out Marble b) { b = new Marble { Row = 9 }; return a is Marble marble ? marble.Row : 0; }
    public static int ASpan(object? a, Span<int> b) { b[0] = 9; return a is Marble marble ? marble.Row : 0; }
    public static int AnEnumeration(object? a, ref DayOfWeek b) { b = (DayOfWeek)9; return a is DayOfWeek day ? (int)day : 0; }
    public static int ADate(object? a, ref DateTime b) { b = default; return a is DateTime date ? date.Year + 8 : 0; }
    public static int HandedOn(object? a, ref int b) => a is Marble ? AField(a, ref b) : 0;
    public static int HandedOnInside(object? a, ref Marble b) => a is Marble ? AField(a, ref b.Row) : 0;

    public static int AfterAQuestion(object? a, ref int b) { if (a is null) return -1; return a is Marble ? AField(a, ref b) : 0; }
    public static int InALoop(object? a, ref int b) { int all = 0; for (int i = 0; i < 1; i++) all += a is Marble ? AField(a, ref b) : 0; return all; }
    public static int AnElementOfASpan(object? a, Span<Marble> b) { ref Marble first = ref b[0]; return a is Marble ? first.After(a) : 0; }
    public static int TheOtherWayRound(object? a, ref Marble b) => a is Marble ? Turned(ref b.Row, a) : 0;
    internal static int Turned(ref int b, object? a) { b = 9; return a is Marble marble ? marble.Row : 0; }
    public static int WithATextInIt(object? a, ref string b) { b = "nine"; return a is NamedMarble named ? named.Name.Length + 5 : 0; }

    public static int AStructIs() { object o = One(); return AStruct(o, ref Unsafe.Unbox<Marble>(o)); }
    public static int AFieldIs() { object o = One(); return AField(o, ref Unsafe.Unbox<Marble>(o).Row); }
    public static int ANumberIs() { object o = 1; return ANumber(o, ref Unsafe.Unbox<int>(o)); }
    public static int GivenOutIs() { object o = One(); return GivenOut(o, out Unsafe.Unbox<Marble>(o)); }
    public static int ASpanIs() { object o = One(); return ASpan(o, new Span<int>(ref Unsafe.Unbox<Marble>(o).Row)); }
    public static int AnEnumerationIs() { object o = DayOfWeek.Monday; return AnEnumeration(o, ref Unsafe.Unbox<DayOfWeek>(o)); }
    public static int ADateIs() { object o = new DateTime(2000, 1, 1); return ADate(o, ref Unsafe.Unbox<DateTime>(o)); }
    public static int HandedOnIs() { object o = One(); return HandedOn(o, ref Unsafe.Unbox<Marble>(o).Row); }
    public static int HandedOnInsideIs() { object o = One(); return HandedOnInside(o, ref Unsafe.Unbox<Marble>(o)); }
    public static int AfterAQuestionIs() { object o = One(); return AfterAQuestion(o, ref Unsafe.Unbox<Marble>(o).Row); }
    public static int InALoopIs() { object o = One(); return InALoop(o, ref Unsafe.Unbox<Marble>(o).Row); }
    public static int AnElementOfASpanIs() { object o = One(); return AnElementOfASpan(o, new Span<Marble>(ref Unsafe.Unbox<Marble>(o))); }
    public static int TheOtherWayRoundIs() { object o = One(); return TheOtherWayRound(o, ref Unsafe.Unbox<Marble>(o)); }
    public static int WithATextInItIs() { object o = new NamedMarble { Name = "a" }; return WithATextInIt(o, ref Unsafe.Unbox<NamedMarble>(o).Name); }

    // And without Unsafe.
    public static int AfterIs() { object o = One(); return ((IMarbleRun)o).After(o); }
    public static int InsideIs() { object o = One(); return ((IMarbleRun)o).Inside(o); }

    private static Marble One() => new() { Row = 1 };
}

/// <summary>Here the place is in no case the one in the object, or nobody would see it.</summary>
internal static class PlacesOutsideOfABox
{
    public static int InAnArray(object? a, int[] b) { b[0] = 9; return a is Marble marble ? marble.Row : 0; }
    public static int InAnObject(object? a, Pouch b) { b.Marble.Row = 9; return a is Marble marble ? marble.Row : 0; }
    public static int AText(object? a, ref string b) { b = ""; return a is Marble marble ? marble.Row : 0; }
    public static int OnlyLookedAt(object? a, in int b) => a is Marble marble ? marble.Row + b : 0;
    public static int PutIntoItHere(Marble a, ref int b) => PlacesInABox.AField(a, ref b);
    public static int PutIntoItBefore(Marble a, ref int b) { object o = a; b = 3; return PlacesInABox.AField(o, ref b); }
    public static int OfAVariable(object? a) { int b = 0; int it = a is Marble ? PlacesInABox.AField(a, ref b) : 0; return it + b; }
    public static int HandedOnInAnObject(object? a, Pouch b) => a is Marble ? PlacesInABox.AField(a, ref b.Marble.Row) : 0;
    public static int HandedOnInAnArray(object? a, int[] b) => a is Marble ? PlacesInABox.AField(a, ref b[0]) : 0;
    public static int AfterAQuestion(object? a) { if (a is null) return -1; Marble mine = default; return a is Marble ? mine.After(a) : 0; }
    public static int AfterAQuestionInAnObject(object? a, Pouch b) { if (a is null) return -1; return a is Marble ? PlacesInABox.Turned(ref b.Marble.Row, a) : 0; }
    public static int AfterAQuestionInAnArray(object? a, int[] b) { if (a is null) return -1; return a is Marble ? PlacesInABox.Turned(ref b[0], a) : 0; }
    public static int InALoop(object? a, int n) { Marble mine = default; int all = 0; for (int i = 0; i < (n & 7); i++) all += a is Marble ? mine.After(a) : 0; return all; }
    public static int InALoopAndAnObject(object? a, Pouch b, int n) { int all = 0; for (int i = 0; i < (n & 7); i++) all += a is Marble ? b.Marble.After(a) : 0; return all; }
}
