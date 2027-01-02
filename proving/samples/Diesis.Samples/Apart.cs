// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;

namespace Diesis.Samples;

/// <summary>An object with two arrays, which can be one.</summary>
internal sealed class TwoRows
{
    public int[] Upper = [];
    public int[] Lower = [];
}

/// <summary>The same with arrays that may be null, and one that is not.</summary>
internal sealed class Halves
{
    public int[]? Upper;
    public int[]? Lower;
    public int[] Whole = [];
}

internal sealed class Rack
{
    public int[] Items = [];
}

internal struct MapCorner
{
    public int X;
    public int Y;
    public (int Left, int Right) Sides;
}

internal sealed class SiteMap
{
    public MapCorner From;
    public MapCorner To;
}

/// <summary>Helpers that write to one of two places. What they do depends on whether the two are one, so only their callers can have a model.</summary>
internal static class Helpers
{
    internal static void Into(int[] from, int[] into) { for (int i = 0; i < from.Length; i++) into[i] = from[i] + i; }
    internal static int IntoIfGiven(int[]? from, int[]? into) { if (from is null || into is null) return 0; Into(from, into); return from.Length; }
    internal static void Append(List<int> from, List<int> into) { foreach (int value in from) into.Add(value); }
    internal static void Exchange(ref int a, ref int b) { a ^= b; b ^= a; a ^= b; }
    internal static int Further(int[] from, int[] into, int more) { Into(from, into); into[0] += more; return from[0]; }
    internal static void Between(int[] from, int[] into) => Into(from, into);
    internal static void SetBoth(int[] a, int[] b) { a[0] = 1; b[0] = 2; }
    internal static void Lift(Rack rack, int[] by) { for (int i = 0; i < by.Length; i++) rack.Items[i] += by[i]; }
}

/// <summary>Methods that give a helper two places which cannot be one.</summary>
internal static class Apart
{
    public static int[] Copied(int[] values) { var copy = new int[values.Length]; Helpers.Into(values, copy); return copy; }
    public static int[] TooShort(int[] values) { var copy = new int[3]; Helpers.Into(values, copy); return copy; }
    public static int[] OverTwoCalls(int[] values, int more) { var copy = new int[values.Length + 1]; copy[0] = Helpers.Further(values, copy, more); return copy; }
    public static List<int> OfLists(List<int> values) { var copy = new List<int>(); Helpers.Append(values, copy); Helpers.Append(values, copy); return copy; }
    public static int OfVariables(int x, int y) { Helpers.Exchange(ref x, ref y); return x - y; }
    public static int[] OfOneNewObject(int[] values) { var both = new TwoRows { Upper = new int[2], Lower = new int[4] }; both.Upper[0] = values.Length; Helpers.Into(both.Upper, both.Lower); return both.Lower; }
    public static int WithANewArray(Rack rack, int by) { var each = new int[2]; each[0] = by; each[1] = by * 2; Helpers.Lift(rack, each); return each[0]; }
    public static int OfGiven(int[]? values) { var copy = new int[4]; int count = Helpers.IntoIfGiven(values, copy) + Helpers.IntoIfGiven(null, copy); return copy[0] + count; }
    public static int OfTwoFieldsOfAStruct(MapCorner spot) { Helpers.Exchange(ref spot.X, ref spot.Y); Helpers.Exchange(ref spot.Sides.Right, ref spot.X); return spot.X - spot.Y * 3; }
    public static void OfTwoFieldsOfAnObject(SiteMap map) { Helpers.Exchange(ref map.From.X, ref map.To.X); Helpers.Exchange(ref map.To.Sides.Left, ref map.To.Y); }
    public static int BothAreNew() { int[] a = new int[1], b = new int[1]; Helpers.SetBoth(a, b); return a[0]; }
    private static int[] Fresh(int[] values) { var copy = new int[values.Length]; Helpers.Between(values, copy); return copy; }
    public static int[] OfAResult(int[] values) { int[] first = Fresh(values), second = Fresh(first); Helpers.Into(first, second); return second; }
}

internal static class RefusedApart
{
    public static void OneArray(int[] values) => Helpers.Into(values, values);
    public static void OneArrayIfGiven(int[]? values) => Helpers.IntoIfGiven(values, values);
    public static void TwoOfTheCaller(int[] from, int[] into) => Helpers.Into(from, into);
    public static void AFieldAndAnArray(TwoRows rows, int[] into) => Helpers.Into(rows.Upper, into);
    public static void OneOfTwoFields(TwoRows rows, int by) { rows.Upper[0] += by; }
    public static void TwoFields(TwoRows rows) => Helpers.Into(rows.Upper, rows.Lower);
    public static void TheOldArray(TwoRows rows, int[] into) { int[] old = rows.Upper; rows.Upper = new int[1]; Helpers.Into(old, into); }
    public static int OneVariable(int x) { Helpers.Exchange(ref x, ref x); return x; }
    public static int OneField(MapCorner spot) { Helpers.Exchange(ref spot.X, ref spot.X); return spot.X; }
    public static void TwoElements(int[] values) => Helpers.Exchange(ref values[0], ref values[1]);
    public static int ElementsOfANewArray(int x, int i, int j) { int[] made = [x, 2]; Helpers.Exchange(ref made[i & 1], ref made[j & 1]); return made[0]; }
    public static int APartOfIt(int[] values) => values.Length < 3 ? 0 : LookedAt(values, values.AsSpan(0, 2));
    public static int WhileItIsWalked(List<int> values) { int sum = 0; foreach (int value in values) { sum += value; WriteTheSame(values); } return sum; }
    private static int LookedAt(int[] values, ReadOnlySpan<int> part) { int old = values[0]; values[0] = 5; int seen = part[0]; values[0] = old; return seen; }
    private static void WriteTheSame(List<int> values) { if (values.Count > 0) values[0] = values[0]; }
    public static int[] ANewArrayTwice(int n) { var one = new int[3]; one[0] = n; Helpers.Into(one, one); return one; }
}

/// <summary>Methods that write to one of two places which a caller gives them. Each has a model for calls with different ones.</summary>
internal static class TwoPlaces
{
    public static void Into(int[] from, int[] into) { for (int i = 0; i < from.Length; i++) into[i] = from[i] + i; }
    public static void Sums(int[] a, int[] b, int[] into) { for (int i = 0; i < into.Length; i++) into[i] = a[i] + b[i]; }
    public static void Exchange(ref int a, ref int b) { a ^= b; b ^= a; a ^= b; }
    public static bool First(int[] values, out int first) { first = values.Length == 0 ? -1 : values[0]; return values.Length > 0; }
    public static void Append(List<int> from, List<int> into) { foreach (int value in from) into.Add(value); }
    public static void OfAField(TwoRows rows, int[] into) => Helpers.Into(rows.Upper, into);
    public static void OfTwoFields(TwoRows rows) => Helpers.Into(rows.Upper, rows.Lower);
    public static void OneOfTwoFields(TwoRows rows, int by) { rows.Upper[0] += by; }
    public static int OverACall(int[] from, int[] into, int more) => Helpers.Further(from, into, more);
    public static void Turned(int[] into, int[] from) => Helpers.Into(from, into);
    public static void OfFieldsThatMayBeNull(Halves halves) { if (halves.Upper is not null && halves.Lower is not null) Helpers.Into(halves.Upper, halves.Lower); }
    public static void OfOneThatMayBeNull(Halves halves, int[] into) { if (halves.Upper is null) return; Helpers.Into(halves.Upper, into); }
    public static int OneThatMayBeNull(Halves halves, int by) { if (halves.Upper is not { Length: > 0 }) return -1; return halves.Upper[0] += by; }
    public static int BothMayBeNull(int[]? from, int[]? into) => Helpers.IntoIfGiven(from, into);
    public static int OneMayBeNull(int[]? from, int[] into) => Helpers.IntoIfGiven(from, into);
    public static int OfAnObjectThatMayBeNull(Halves? halves, int[]? into) { if (halves?.Upper is null || into is null) return -1; return Helpers.IntoIfGiven(halves.Upper, into); }
    public static int OfAFieldThatGoesOn(Halves halves, int[]? into) => Helpers.IntoIfGiven(halves.Upper, into);
    public static int[]? OrNull(int[] from, int[] into) { if (into.Length < from.Length) return null; Helpers.Into(from, into); return new int[from.Length]; }
    public static void PartOfTheOther(int[] from, int i, int[] into, int j, int n) => from.AsSpan(i, n).CopyTo(into.AsSpan(j));
    public static int AnotherForAParameter(int[] a, int[] b) { a[0] = 1; a = b; a[0] = 2; return a[0]; }
    public static Stamp? StampOrNull(ref int a, ref int b) { Helpers.Exchange(ref a, ref b); return a > b ? new Stamp(a, b) : null; }
}

/// <summary>An object with a number, an array and an object.</summary>
internal sealed class Workbench
{
    public int Count;
    public int[] Marks = [];
    public int[]? Notes;
    public Rack Rack = new();
}

/// <summary>
/// Methods that write to a place and have no trace of it in the end: they put back what was there, or throw an exception. For one place under both names they still do something else, since they look in between.
/// </summary>
internal static class PutBack
{
    private static void Set(Workbench bench, int count) => bench.Count = count;

    public static int Between(Workbench a, Workbench b) { int old = a.Count; a.Count = 5; int seen = b.Count; a.Count = old; return seen; }
    public static int ByReference(ref int a, ref int b) { int old = a; a = 5; int seen = b; a = old; return seen; }
    public static int OneOfThem(ref int a, Workbench b) { int old = a; a = 5; int seen = b.Count; a = old; return seen; }
    public static int TheSameAgain(Workbench a, Workbench b, int count) { int old = a.Count; a.Count = count; int seen = b.Count; a.Count = old; return seen; }
    public static int BeforeExceptions(Workbench a, Workbench b) { a.Count = 5; if (b.Count == 5) throw new InvalidOperationException(); throw new ArgumentException("other"); }
    public static int BeforeOneException(Workbench a, Workbench b, int count) { a.Count = 5; if (b.Count == 5) throw new InvalidOperationException(); a.Count = count; return count; }
    public static int OnOneWay(Workbench a, Workbench b, bool looks) { if (!looks) return 0; int old = a.Count; a.Count = 5; int seen = b.Count; a.Count = old; return seen; }
    public static int InALoop(Workbench a, Workbench b, int times) { int sum = 0; for (int i = 0; i < (times & 7); i++) { a.Count ^= 1; sum += b.Count; a.Count ^= 1; } return sum; }
    public static int OverCalls(Workbench a, Workbench b) { int old = a.Count; Set(a, 5); int seen = b.Count; Set(a, old); return seen; }
    public static int InACall(Workbench a, Workbench b) => Between(a, b) + 1;
    public static int Finally(Workbench a, Workbench b) { int old = a.Count; try { a.Count = 5; if (b.Count == 5) throw new InvalidOperationException(); return 1; } catch (InvalidOperationException) { return 2; } finally { a.Count = old; } }
    public static int OfElements(int[] a, int[] b) { if (a.Length == 0 || b.Length == 0) return 0; int old = a[0]; a[0] = 5; int seen = b[0]; a[0] = old; return seen; }
    public static int OfAnInnerObject(Workbench a, Rack rack) { int[] old = rack.Items; rack.Items = []; int seen = a.Rack.Items.Length; rack.Items = old; return seen; }
    public static int OfAnArrayThatWasTaken(Workbench bench) { int[]? taken = bench.Notes; bench.Notes = null; if (taken is not { Length: > 0 }) return -1; taken[0] = 7; return bench.Marks is { Length: > 0 } marks ? marks[0] : -1; }
}

/// <summary>Methods that give a field another array and write into none. Whether two of the fields had one array does not matter then.</summary>
internal static class Replaced
{
    public static void Cleared(Halves halves) => halves.Upper = null;
    public static void Filled(Halves halves, int length) => halves.Upper ??= new int[length & 7];
    public static int LeftByACall(Halves halves) { Cleared(halves); return halves.Lower?.Length ?? -1; }
    public static int Twice(Halves halves) { halves.Upper = null; halves.Upper = new int[1]; halves.Lower = null; return halves.Upper.Length; }
    public static void InTheObjectWithin(Workbench bench) => bench.Rack.Items = [];
}

/// <summary>An object with two lists and two objects.</summary>
internal sealed class Pantry
{
    public List<int> Front = [];
    public List<int> Back = [];
    public Rack? First;
    public Rack? Second;
}

/// <summary>
/// Methods that take an array or object out of a field and hand it on. If a second field had it too, whoever gets it has the same one as that field. So the methods and all who call them ask whether the fields had two.
/// </summary>
internal static class TakenOut
{
    public static int[]? Taken(Halves halves) { int[]? taken = halves.Upper; halves.Upper = null; return taken; }
    public static int[] Emptied(TwoRows rows) { int[] taken = rows.Upper; rows.Upper = []; return taken; }
    public static List<int> OfAList(Pantry pantry) { List<int> taken = pantry.Front; pantry.Front = []; return taken; }
    public static Rack? OfAnObject(Pantry pantry) { Rack? taken = pantry.First; pantry.First = null; return taken; }
    public static int[]? FromWithin(Pantry pantry) { int[]? taken = pantry.First?.Items; pantry.First = null; return taken; }
    public static Pantry InANewObject(Pantry pantry) { Rack? taken = pantry.First; pantry.First = null; return new Pantry { First = taken }; }
    public static void InAnotherObject(Halves halves, TwoRows rows) { int[] taken = halves.Whole; halves.Whole = []; rows.Upper = taken; }

    // The callers write to the result.
    public static int Length(Halves halves) => Taken(halves)?.Length ?? -1;
    public static int WrittenAfterwards(TwoRows rows) { int[] taken = Emptied(rows); if (taken.Length > 0) taken[0] = 5; return rows.Lower.Length > 0 ? rows.Lower[0] : -1; }
    public static int WrittenAndAnotherRead(TwoRows rows, int[] other) { int[] taken = Emptied(rows); if (taken.Length > 0) taken[0] = 5; return other.Length > 0 ? other[0] : -1; }
    public static int OverTwoCalls(TwoRows rows) { int[] taken = Again(rows); if (taken.Length > 0) taken[0] = 5; return rows.Lower.Length > 0 ? rows.Lower[0] : -1; }
    public static int AnotherWritten(TwoRows rows) { int[] taken = Emptied(rows); if (rows.Lower.Length > 0) rows.Lower[0] = 5; return taken.Length > 0 ? taken[0] : -1; }
    public static int AddedAfterwards(Pantry pantry) { List<int> taken = OfAList(pantry); taken.Add(3); return pantry.Back.Count; }
    public static int ObjectWritten(Pantry pantry) { Rack? taken = OfAnObject(pantry); if (taken is { Items.Length: > 0 }) taken.Items[0] = 5; return pantry.Second is { Items.Length: > 0 } ? pantry.Second.Items[0] : -1; }
    public static int WrittenInTheNewObject(Pantry pantry) { Pantry made = InANewObject(pantry); if (made.First is { Items.Length: > 0 }) made.First.Items[0] = 5; return pantry.Second is { Items.Length: > 0 } ? pantry.Second.Items[0] : -1; }
    private static int[] Again(TwoRows rows) => Emptied(rows);
}

/// <summary>Ways out of a field that have no model at all.</summary>
internal static class RefusedTakenOut
{
    public static void ByOut(Halves halves, out int[]? taken) { taken = halves.Upper; halves.Upper = null; }
    public static void ByRef(TwoRows rows, ref int[] taken) { taken = rows.Upper; rows.Upper = []; }
    public static void Exchanged(TwoRows rows) { int[] upper = rows.Upper; rows.Upper = rows.Lower; rows.Lower = upper; }
    public static int ExchangedAndWritten(TwoRows rows) { Exchanged(rows); if (rows.Upper.Length > 0) rows.Upper[0] = 5; return rows.Lower.Length > 0 ? rows.Lower[0] : -1; }
}
