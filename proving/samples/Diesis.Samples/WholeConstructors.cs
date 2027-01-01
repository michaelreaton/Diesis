// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Numerics;
using System.Runtime.CompilerServices;
using System.Runtime.InteropServices;
using System.Threading;

namespace Diesis.Samples;

/// <summary>
/// Types with a static constructor that is more than a row of calculations: it has loops, fills tables, makes objects of the program and calls its own methods. Each has a number or table that a public
/// method reads. For those that stand with <c>Refused</c>, the value depends on something that is not in the constructor, or could change after it.
/// </summary>
internal static class WholeConstructors
{
    // ---- tables that are filled ----
    internal static class Checksums
    {
        private static readonly uint[] Table = new uint[256];
        static Checksums() { for (uint i = 0; i < 256; i++) { uint x = i; for (int k = 0; k < 8; k++) x = (x & 1) != 0 ? 0xedb88320u ^ (x >> 1) : x >> 1; Table[i] = x; } }
        public static uint At(byte i) => Table[i];
        public static uint Next(uint before, byte one) => Table[(before ^ one) & 0xff] ^ (before >> 8);
    }
    internal static class FilledByAMethod { private static readonly int[] Squares = Fill(9); private static int[] Fill(int n) { var all = new int[n]; for (int i = 0; i < n; i++) all[i] = i * i; return all; } public static int At(int i) => Squares[i & 7]; }
    internal static class FilledAfterwards { private static readonly int[] Table = new int[4]; private static readonly int First; static FilledAfterwards() { First = Table[1]; for (int i = 0; i < 4; i++) Table[i] = i + 5; Table[2] = -1; } public static int At(int i) => Table[i & 3] + First; }
    internal static class SmallNumbers { private static readonly sbyte[] Signed = new sbyte[4]; private static readonly ushort[] Unsigned = new ushort[4]; static SmallNumbers() { int x = 200; for (int i = 0; i < 4; i++) { Signed[i] = (sbyte)(x + i * 30); Unsigned[i] = (ushort)(-x * i * 400); } } public static int At(int i) => Signed[i & 3] * 3 + Unsigned[i & 3]; }
    internal static class LongNumbers { private static readonly ulong[] Powers = new ulong[70]; static LongNumbers() { ulong x = 1; for (int i = 0; i < 70; i++) { Powers[i] = x; x = unchecked(x * 10); } } public static ulong At(int i) => Powers[i & 63]; }
    internal static class Doubles { private static readonly double[] Halves = new double[5]; private static readonly float s_single; private static readonly int Steps; static Doubles() { double x = 1; for (int i = 0; i < 5; i++) { Halves[i] = x; x /= 2; } double e = 1; while (1 + e / 2 > 1) { e /= 2; Steps++; } s_single = 0.1f + 0.2f; } public static double At(int i) => Halves[i & 3]; public static int Of() => Steps; public static bool Is() => s_single > 0; }

    // ---- objects of the program ----
    internal static class MakesObjects
    {
        private static readonly Node First = new(3, new Node(4, null)); private static readonly int Sum;
        static MakesObjects() { Node? one = First; while (one is not null) { Sum += one.Number; one = one.Next; } }
        public static int Of() => Sum;
    }
    internal static class CallsVirtually { private static readonly int X = Both(new Circle(3), new Square(5)); private static int Both(Shape a, Shape b) => a.Size() * 100 + b.Size(); public static int Of() => X; }
    internal static class CallsThroughAnInterface { private static readonly int X; static CallsThroughAnInterface() { ISized[] all = [new Circle(3), new Square(5)]; foreach (ISized one in all) X = X * 100 + one.Size(); } public static int Of() => X; }
    internal static class AsksForTypes { private static readonly int X; static AsksForTypes() { Shape[] all = [new Circle(3), new Square(5)]; foreach (Shape one in all) X = X * 10 + (one is Square ? 2 : one is Circle circle ? circle.Radius : 9); } public static int Of() => X; }
    internal static class OfAStruct { private static readonly Tally One; private static readonly int Before; static OfAStruct() { Tally some = default; some.Number = 5; Tally copy = some; some.Next(); Before = copy.Number; One = some; some.Next(); } public static int Of() => One.Number * 10 + Before; }
    internal static class StructsInAnArray { private static readonly Tally[] All = new Tally[3]; static StructsInAnArray() { for (int i = 0; i < 3; i++) { ref Tally one = ref All[i]; one.Number = i * 7; one.Next(); } } public static int At(int i) => All[i & 1].Number; }
    internal static class AnObjectThatStays { private static readonly Pair Both; static AnObjectThatStays() { int n = 0; for (int i = 0; i < 4; i++) n += i; Both = new Pair(n, n + 1); } public static int Of() => Both.First * 10 + Both.Second; }

    internal static class LeastAndMost { private static readonly long X; static LeastAndMost() { for (int i = -1; i < 2; i++) { X = X * 7 + Math.Min(i, 0) + Math.Max(3, i); X += Math.Min((uint)i, 5u) + Math.Max((byte)i, (byte)2) + Math.Min((sbyte)i, (sbyte)0); X ^= (long)Math.Max((ulong)i, 9ul) - Math.Min(i * 5L, -2L); } } public static long Of() => X; }
    internal static class ComparesTexts { private static readonly int X; static ComparesTexts() { string?[] all = ["a", "A", null, "ab", "a"]; foreach (string? one in all) X = X * 8 + (one == "a" ? 1 : 0) + (one != all[2] ? 2 : 0) + (string.Equals(one, "ab") ? 4 : 0); X += "a".Equals("a") ? 100000 : 0; } public static int Of() => X; }

    // ---- what stands beside the number ----
    internal static class LeavesATry { private static readonly int X; static LeavesATry() { try { X = 1; try { X += 2; } finally { X *= 10; } } finally { X += 5; } } public static int Of() => X; }
    internal static class LeavesATryInALoop { private static readonly int X; static LeavesATryInALoop() { for (int i = 0; i < 5; i++) { try { if (i == 1) continue; if (i == 3) break; X += 100; } finally { X += i; } } } public static int Of() => X; }
    internal static class KeysOfADictionary { private static readonly Dictionary<string, int> Names = new() { { "a", 1 }, { "b", 2 } }; private static readonly Dictionary<int, string> Numbers = SetTwice(); private static Dictionary<int, string> SetTwice() { var all = new Dictionary<int, string>(); for (int i = 0; i < 4; i++) all[i / 2] = "a"; return all; } private static readonly int X = 42; public static int Of() => X; public static int Others() => Names.Count + Numbers.Count; }
    internal static class KeysInTwoCases { private static readonly Dictionary<string, int> Names = new(StringComparer.Ordinal) { { "a", 1 }, { "A", 2 } }; private static readonly int X = 42; public static int Of() => X; public static int Others() => Names.Count; }
    internal static class ListOfObjects { private static readonly List<Node> Nodes = [new Node(1, null), new Node(2, null)]; private static readonly int X = 42; public static int Of() => X; public static int Others() => Nodes.Count; }
    internal static class LambdaWithAVariable { private static readonly Func<int> Next; private static readonly int X; static LambdaWithAVariable() { int n = Math.Min(3, 4); Next = () => n; X = 42; } public static int Of() => X; public static int Others() => Next(); }
    internal static class WithARoot { private static readonly double Root = Math.Sqrt(2); private static readonly int Digits = (int)Math.Floor(Math.Log10(12345)); private static readonly Node Other = new(Digits, null); public static double Of(double x) => x * Root; public static int Others() => Other.Number + Digits; }

    // ---- other types ----
    internal static class ReadsAnother { private static readonly int X; static ReadsAnother() { for (int i = 0; i < 3; i++) X += ATable.Of(i) + ATable.Numbers[i]; } public static int Of() => X; }
    internal static class OfTwoTypeArguments { private static readonly int X = SizeOf<int>.Number * 100 + SizeOf<string>.Number * 10 + SizeOf<Tally>.Number; public static int Of() => X; }
    internal static class OfThoseOfTheRuntime { private static readonly TimeSpan Pause; static OfThoseOfTheRuntime() { TimeSpan all = TimeSpan.Zero; for (int i = 0; i < 3; i++) all += TimeSpan.FromTicks(i * 1000L); Pause = all; } public static long Of() => Pause.Ticks; }

    // ---- what .NET knows of itself ----
    internal static class OneEmptyArray { private static readonly int X; static OneEmptyArray() { int[] a = Array.Empty<int>(), b = Array.Empty<int>(), c = new int[X]; for (int i = 0; i < 2; i++) X = X * 10 + (a == b ? 1 : 2) + (a == c ? 4 : 8); } public static int Of() => X; }
    internal static class OneEmptyArrayOfAll { private static readonly int X; static OneEmptyArrayOfAll() { for (int i = 0; i < 2; i++) X = X * 10 + (ReferenceEquals(NothingThere.Numbers, Array.Empty<int>()) ? 1 : 2) + (ReferenceEquals(NothingThere.Letters, Array.Empty<int>()) ? 4 : 8); } public static int Of() => X; }
    internal static class IsPerhapsANumber { private static readonly int X; static IsPerhapsANumber() { object[] all = [5, DayOfWeek.Monday, 5L, "a"]; foreach (object one in all) X = X * 16 + (one is int? ? 1 : 0) + (one is DayOfWeek? ? 2 : 0) + (one is long ? 4 : 0) + (one is int ? 8 : 0); } public static int Of() => X; }
    internal static class EmptyTextByPlace { private static readonly int X; static EmptyTextByPlace() { ref readonly string empty = ref string.Empty; for (int i = 0; i < 2; i++) X = X * 10 + LengthOf(in string.Empty) + (empty is null ? 1 : 2); } private static int LengthOf(in string text) => text is null ? 5 : text.Length; public static int Of() => X; }

    // ---- who compares ----
    internal static class SetsOfDotnet { private static readonly HashSet<string> Words = new(StringComparer.OrdinalIgnoreCase); private static readonly HashSet<int> Numbers = new(EqualityComparer<int>.Default); private static readonly int X; static SetsOfDotnet() { for (int i = 0; i < 3; i++) { Numbers.Add(i & 1); Words.Add("a"); X += i; } } public static int Of() => X; public static int Others() => Words.Count + Numbers.Count; }
    internal static class ASetThatAsksNobody { private static readonly HashSet<int> Numbers = new(new Hasty()); private static readonly int X; static ASetThatAsksNobody() { for (int i = 0; i < 3; i++) X += i; } public static int Of() => X; public static int Others() => Numbers.Count; }

    // ---- read before it is written, written twice, written by place ----
    internal static class ReadTooEarly { private static readonly int First = Second + 1; private static readonly int Second = Math.Min(4, 5); private static readonly double Root = Math.Sqrt(Third); private static readonly int Third = First + 8; public static int Of() => First * 100 + Second * 10 + Third; public static double OfRoot() => Root; }
    internal static class WrittenTwice { private static readonly int X; private static readonly double Y; static WrittenTwice() { Y = Math.Sqrt(2); X = 3; X = X * 5; Y = Math.Sqrt(3); } public static int Of() => X; public static double Other() => Y; }
    internal static class WrittenByPlace { private static readonly int X = 1; private static readonly double Y = Math.Sqrt(2); private static readonly int Z; static WrittenByPlace() { Raise(ref X); Clear(out Y); Z = X * 2; } private static void Raise(ref int a) => a += 6; private static void Clear(out double a) => a = 0.5; public static int Of() => X * 100 + Z; public static double Other() => Y; }
    internal static class WrittenInALoop { private static readonly double Y; private static readonly int X; static WrittenInALoop() { int i = 0; do { Y = Math.Sqrt(i); i++; X = i; } while (i < 5); } public static int Of() => X; public static double Other() => Y; }

    internal static class HandedOut { private static readonly int First = 1; private static readonly int Second = Raise(ref First); private static int Raise(ref int a) => ++a; public static int Of(int x) => x + First + Second; }
    internal static class HandedOutBig { private static readonly BigInteger First = 5; private static readonly bool IsDone = Clear(out First); private static bool Clear(out BigInteger a) { a = 7; return true; } public static BigInteger Of(int x) => IsDone ? First : x; }
    internal static class Early { private static readonly int First = Second + 1; private static readonly int Second = 4; public static int Of(int x) => x + First + Second; }
    internal static class Asks { private static readonly int Number = Own(1); private static int Own(int x) => x + Other; private static readonly int Other = 3; public static int Of(int x) => x + Number; }
    internal static class Again { private static readonly int Number; static Again() { Number = 1; Number = 2; } public static int Of() => Number; }
    internal static class Variable { private static readonly int First; private static readonly int Second; static Variable() { int n = Math.Abs(-2); First = n; Second = First + n; } public static int Of() => First * Second; }
    internal static class Jumps { private static readonly int First; private static readonly int Second; private static readonly int Third; static Jumps() { First = 3; if (First > 5) Second = 2; Third = 4; } public static int Of() => Second + Third; }
    internal static class Setter { internal static void Set(out int number) => number = 7; }
    internal static class ByPlace { private static readonly int Number; private static readonly int Other; static ByPlace() { Setter.Set(out Number); Other = 4; } public static int Of() => Number + Other; }

    // ---- arrays that something else can change ----
    internal static class RefusedArrayOfAnother { private static readonly int[] Table = new int[4]; static RefusedArrayOfAnother() { for (int i = 0; i < 4; i++) Table[i] = i; } public static void Change(int i) => Table[i & 3]++; public static int At(int i) => Table[i & 3]; }
    internal static class RefusedArrayTwice { private static readonly int[] One; private static readonly int[] Same; static RefusedArrayTwice() { var all = new int[4]; for (int i = 0; i < 4; i++) all[i] = i; One = all; Same = all; } public static void Change(int i) => Same[i & 3]++; public static int At(int i) => One[i & 3]; }
    internal static class RefusedArrayInAnObject { private static readonly int[] One; private static readonly Holder Other; static RefusedArrayInAnObject() { var all = new int[4]; for (int i = 0; i < 4; i++) all[i] = i; One = all; Other = new Holder(all); } public static void Change(int i) => Other.All[i & 3]++; public static int At(int i) => One[i & 3]; }
    internal static class RefusedArrayInAStruct { private static readonly int[] One; private static readonly Wrapped Other; static RefusedArrayInAStruct() { var all = new int[4]; for (int i = 0; i < 4; i++) all[i] = i; One = all; Other.All = all; } public static void Change(int i) => Other.All[i & 3]++; public static int At(int i) => One[i & 3]; }
    internal static class RefusedArrayInAList { private static readonly int[] One; private static readonly List<int[]> Other = []; static RefusedArrayInAList() { var all = new int[4]; for (int i = 0; i < 4; i++) all[i] = i; One = all; Other.Add(all); } public static void Change(int i) => Other[0][i & 3]++; public static int At(int i) => One[i & 3]; }
    internal static class RefusedArrayInALambda { private static readonly int[] One; private static readonly Action<int> Other; static RefusedArrayInALambda() { var all = new int[4]; for (int i = 0; i < 4; i++) all[i] = i; One = all; Other = i => all[i & 3]++; } public static void Change(int i) => Other(i); public static int At(int i) => One[i & 3]; }
    internal static class RefusedArrayInARow { private static readonly int[] One; private static readonly int[][] Other; static RefusedArrayInARow() { var all = new int[4]; for (int i = 0; i < 4; i++) all[i] = i; One = all; Other = [all]; } public static void Change(int i) => Other[0][i & 3]++; public static int At(int i) => One[i & 3]; }
    internal static class RefusedArrayOfADelegate { private static readonly int[] One; private static readonly Func<int> Other; static RefusedArrayOfADelegate() { var all = new int[4]; for (int i = 0; i < 4; i++) all[i] = i; One = all; Other = all.Raise; } public static int Change() => Other(); public static int At(int i) => One[i & 3]; }

    // ---- what another type may have changed since then ----
    internal static class RefusedReadsWhatChanges { private static readonly int X; static RefusedReadsWhatChanges() { for (int i = 0; i < 3; i++) X += Changing.Number; } public static int Of() => X; }
    internal static class RefusedReadsAnArrayThatChanges { private static readonly int X; static RefusedReadsAnArrayThatChanges() { for (int i = 0; i < 3; i++) X += Changing.Table[i]; } public static int Of() => X; }
    internal static class RefusedReadsARowThatChanges { private static readonly int X; static RefusedReadsARowThatChanges() { for (int i = 0; i < 3; i++) X += Changing.One(i); } public static int Of() => X; }
    internal static class RefusedReadsAnObjectThatChanges { private static readonly int X; static RefusedReadsAnObjectThatChanges() { for (int i = 0; i < 3; i++) X += Changing.Counted.Number; } public static int Of() => X; }
    internal static class RefusedWritesToAnObject { private static readonly int X = Changing.Counted.Next(); private static readonly int Y = 5; public static int Of() => X; public static int Other() => Y; }
    internal static class RefusedWritesToAnArray { private static readonly int X; static RefusedWritesToAnArray() { ATable.All[1] = 77; X = 5; } public static int Of() => X; }
    internal static class RefusedWritesToAList { private static readonly int X; static RefusedWritesToAList() { Changing.List.Add(1); X = 5; } public static int Of() => X; }
    internal static class RefusedWritesToADictionary { private static readonly int X; static RefusedWritesToADictionary() { Changing.Names["b"] = 1; X = 5; } public static int Of() => X; }
    internal static class RefusedSetsAnother { private static readonly int X = 5; static RefusedSetsAnother() { for (int i = 0; i < 2; i++) Changing.Number = 5; } public static int Of() => X; }
    internal static class RefusedTellsAnother { private static readonly int X = 5; static RefusedTellsAnother() { Changing.Number++; } public static int Of() => X; }

    // ---- rings, in which it matters who is asked first ----
    internal static class RefusedRing { public static readonly int X; static RefusedRing() { for (int i = 0; i < 3; i++) X += RefusedRingToo.Y + 1; } public static int Of() => X; }
    internal static class RefusedRingToo { public static readonly int Y; static RefusedRingToo() { for (int i = 0; i < 2; i++) Y += RefusedRing.X + 10; } public static int Of() => Y; }
    internal static class RefusedAsksARing { private static readonly int X; static RefusedAsksARing() { for (int i = 0; i < 2; i++) X += RefusedRingToo.Y; } public static int Of() => X; }

    // ---- what is not always reached ----
    internal static class RefusedEndsEarly { public static int Dummy; private static readonly string? Text; static RefusedEndsEarly() { if (IsReady()) { Dummy = 1; return; } Dummy = 2; Text = "hello"; } [MethodImpl(MethodImplOptions.NoInlining)] private static bool IsReady() => true; public static bool Of() => Text is null; public static int Length() => Text?.Length ?? 0; }

    // ---- a comparer of the program ----
    internal static class RefusedComparerThatWrites { internal static int Seen; private static readonly int X; static RefusedComparerThatWrites() { var all = new HashSet<int>(new Telling()); for (int i = 0; i < 2; i++) all.Add(i); X = Seen; } public static int Of() => X; }
    internal static class RefusedComparerThatFails { private static readonly int X; static RefusedComparerThatFails() { var all = new HashSet<int>(new Hasty()); for (int i = 0; i < 2; i++) all.Add(i); X = 5; } public static int Of() => X; }
    internal static class RefusedComparerInARow { private static readonly HashSet<int> All = new(new Hasty()) { 1, 2 }; private static readonly int X = 5; public static int Of() => X; public static int Others() => All.Count; }

    // ---- collections that are made in another way, or are a class of the program ----
    internal static class CountsAnOwnList { private static readonly int X; static CountsAnOwnList() { var all = new OwnList(); for (int i = 0; i < 3; i++) all.Add(i); X = all.Count; } public static int Of() => X; }
    internal static class RefusedSetWithRoomThatFails { private static readonly int X; static RefusedSetWithRoomThatFails() { var all = new HashSet<object>(0, new HastyOfObjects()); for (int i = 0; i < 2; i++) all.Add("a"); X = 5; } public static int Of() => X; }
    internal static class RefusedSetWithRoomThatWrites { internal static int Seen; private static readonly int X; static RefusedSetWithRoomThatWrites() { var all = new HashSet<object>(0, new TellingOfObjects()); for (int i = 0; i < 2; i++) all.Add("a"); X = Seen; } public static int Of() => X; }
    internal static class RefusedOwnListAsked { private static readonly bool X; static RefusedOwnListAsked() { var all = new OwnList(); for (int i = 0; i < 3; i++) all.Add(i); X = all.Contains(2); } public static bool Of() => X; }
    internal static class RefusedOwnSet { private static readonly int X; static RefusedOwnSet() { var all = new OwnSet(); for (int i = 0; i < 3; i++) all.Add(i); X = all.Count; } public static int Of() => X; }
    internal static class RefusedListOfAnother { private static readonly int X; static RefusedListOfAnother() { for (int i = 0; i < 2; i++) HasAList.All.Add(i); X = 5; } public static int Of() => X; }

    internal static class SetsWithRoom { private static readonly int X; static SetsWithRoom() { var all = new HashSet<int>(2); var names = new HashSet<string>(0); for (int i = 0; i < 3; i++) { all.Add(i); names.Add("a"); X += i; } } public static int Of() => X; }

    // ---- numbers in objects, and arrays in arrays, of another type ----
    internal static class ReadsNumbersInObjects { private static readonly int X; static ReadsNumbersInObjects() { for (int i = 0; i < 2; i++) X = X * 10 + (int)HasObjects.Numbers[i]; var one = (Point)HasObjects.APoint; X += one.Y; } public static int Of() => X; }
    internal static class RefusedAsked { private static readonly int X; static RefusedAsked() { for (int i = 0; i < 1; i++) { var one = (Moody)HasObjects.Asked[i]; X += one.Number; } } public static int Of() => X; }
    internal static class RefusedSoughtInASpan { private static readonly int X; static RefusedSoughtInASpan() { for (int i = 0; i < 1; i++) { var one = (Moody)HasObjects.SoughtInASpan[i]; X += one.Number; } } public static int Of() => X; }
    internal static class RefusedSought { private static readonly int X; static RefusedSought() { for (int i = 0; i < 1; i++) { var one = (Moody)HasObjects.Sought[i]; X += one.Number; } } public static int Of() => X; }
    internal static class RefusedAlone { private static readonly int X; static RefusedAlone() { for (int i = 0; i < 1; i++) { var one = (Moody)HasObjects.Alone; X += one.Number; } } public static int Of() => X; }
    internal static class RefusedInAPair { private static readonly int X; static RefusedInAPair() { for (int i = 0; i < 1; i++) { var one = (Moody)HasObjects.InAPair[i].Item1; X += one.Number; } } public static int Of() => X; }
    internal static class RefusedRowByAHelper { private static readonly int X; static RefusedRowByAHelper() { for (int i = 0; i < 1; i++) X += HasObjects.RowByAHelper[0][i]; } public static int Of() => X; }

    // ---- what is not in the constructor ----
    internal static class RefusedMemory { private static readonly long X; static RefusedMemory() { for (int i = 0; i < 2; i++) X += GC.GetAllocatedBytesForCurrentThread(); } public static long Of() => X; }
    internal static class RefusedThread { [ThreadStatic] private static int s_own; private static readonly int X; static RefusedThread() { for (int i = 0; i < 2; i++) s_own += 3; X = s_own; } public static int Of() => X; public static int Own() => s_own; }
    internal static class RefusedStartsAThread { private static readonly int X; static RefusedStartsAThread() { var one = new Thread(static () => { }); one.Start(); X = 5; } public static int Of() => X; }
    internal static class RefusedFinalizer { private static readonly int[] Table = new int[2]; static RefusedFinalizer() { for (int i = 0; i < 2; i++) { _ = new Ending(); Table[i] = 5; } } public static int At(int i) => Table[i & 1]; }
    internal static class RefusedHash { private static readonly int X = new object().GetHashCode() | 1; public static int Of() => X; }
    internal static class RefusedLock { private static readonly int X; static RefusedLock() { for (int i = 0; i < 2; i++) X = Locked(X); } [MethodImpl(MethodImplOptions.Synchronized)] private static int Locked(int x) => x + 1; public static int Of() => X; }
    internal static class RefusedEstimate { private static readonly double X; static RefusedEstimate() { for (int i = 0; i < 2; i++) X += Math.ReciprocalEstimate(3.0); } public static double Of() => X; }
    internal static class RefusedStaticOfAnInterface { private static readonly int X; static RefusedStaticOfAnInterface() { for (int i = 0; i < 2; i++) X += Asked<Nine>(); } private static int Asked<T>() where T : IGivesNumber => T.Given(); public static int Of() => X; }
    internal static class RefusedArrayOfAnotherSign { private static readonly int X; static RefusedArrayOfAnotherSign() { object all = new int[1]; for (int i = 0; i < 2; i++) X = X * 10 + (all is uint[] ? 1 : 2); } public static int Of() => X; }
    internal static class RefusedAnObjectThatChanges { private static readonly Counter One = new(); static RefusedAnObjectThatChanges() { for (int i = 0; i < 2; i++) One.Number += i + 1; } public static int Of() => One.Number; public static void Change() => One.Next(); }
    internal static class RefusedOverlay { private static readonly bool IsOn; static RefusedOverlay() { var both = new Overlay(); both.Raw = 2; IsOn = both.Flag; } public static int Of() => IsOn ? 1 : 0; }
    internal static class RefusedOverlayBelow { private static readonly int X; static RefusedOverlayBelow() { var both = new BelowOverlay(); both.Raw = 5; X = both.Flag ? 1 : 0; } public static int Of() => X; }
    internal static class RefusedSpan { private static readonly int X; static RefusedSpan() { for (int i = 0; i < 2; i++) X += CountOf(default); } private static int CountOf(ReadOnlySpan<int> some) => some.IsEmpty ? 1 : 2; public static int Of() => X; }

    // ---- constructors that fail ----
    internal static class RefusedKeyTwice { private static readonly Dictionary<string, int> Names; private static readonly int X = 5; static RefusedKeyTwice() { Names = []; for (int i = 0; i < 2; i++) Names.Add("a", i); } public static int Of() => X; public static int Others() => Names.Count; }
    internal static class RefusedKeyInTwoCases { private static readonly Dictionary<string, int> Names = new(StringComparer.OrdinalIgnoreCase) { { "a", 1 }, { "A", 2 } }; private static readonly int X = 5; public static int Of() => X; public static int Others() => Names.Count; }
    internal static class RefusedKeyInTwoNumbers { private static readonly Dictionary<byte, int> Names; private static readonly int X = 5; static RefusedKeyInTwoNumbers() { Names = []; for (int i = 0; i < 2; i++) Names.Add((byte)(i * 256), i); } public static int Of() => X; public static int Others() => Names.Count; }
    internal static class RefusedComparesItself { private static readonly HashSet<Awkward> All = [new Awkward()]; private static readonly int X = 5; public static int Of() => X; public static int Others() => All.Count; }
    internal static class RefusedBehindTheEnd { private static readonly int[] Table = new int[4]; static RefusedBehindTheEnd() { for (int i = 0; i <= 4; i++) Table[i] = i; } public static int At(int i) => Table[i & 3]; }
    internal static class RefusedWrongElement { private static readonly int X; static RefusedWrongElement() { Shape[] all = new Circle[2]; for (int i = 0; i < 2; i++) all[i] = new Square(i); X = 5; } public static int Of() => X; }
    internal static class RefusedWrongCast { private static readonly int X; static RefusedWrongCast() { Shape[] all = [new Circle(3), new Square(5)]; foreach (Shape one in all) X += ((Circle)one).Radius; } public static int Of() => X; }
    internal static class RefusedNoObject { private static readonly int X; static RefusedNoObject() { Node? one = new Node(1, null); for (int i = 0; i < 2; i++) { X += one!.Number; one = one.Next; } } public static int Of() => X; }
    internal static class RefusedOverflow { private static readonly int X; static RefusedOverflow() { int x = 1; for (int i = 0; i < 32; i++) x = checked(x * 2); X = x; } public static int Of() => X; }
    internal static class RefusedAskedAgain { private static readonly int X; static RefusedAskedAgain() { int x = 1; for (int i = 0; i < 32; i++) x = checked(x * 2); X = x; } internal static int Its => X; }
    internal static class RefusedCaught { public static int Of() { int seen = 0; for (int i = 0; i < 2; i++) { try { seen += RefusedAskedAgain.Its; } catch (TypeInitializationException) { seen += 10; } } return seen; } }
    internal static class RefusedCallOnNull { private static readonly int X; static RefusedCallOnNull() { Node? none = null; for (int i = 0; i < 2; i++) X += none!.NumberOr(7, isAsked: false); } public static int Of() => X; }
    internal static class RefusedKeyInOtherLetters { private static readonly Dictionary<string, int> Names = new(StringComparer.OrdinalIgnoreCase) { { "\u00e4", 1 }, { "\u00c4", 2 } }; private static readonly int X = 5; public static int Of() => X; public static int Other() => Names.Count; }
    internal static class RefusedNoKey { private static readonly Dictionary<string, int> Names = []; private static readonly int X = 5; static RefusedNoKey() { string? none = null; for (int i = 0; i < 2; i++) Names[none!] = i; } public static int Of() => X; public static int Other() => Names.Count; }
    internal static class RefusedDivision { private static readonly int X; static RefusedDivision() { for (int i = 3; i >= 0; i--) X += 12 / i; } public static int Of() => X; }
    internal static class RefusedNoEnd { private static readonly int X; static RefusedNoEnd() { while (X >= 0) X = (X + 1) & 7; } public static int Never() => X; }
    internal static class RefusedDeep { private static readonly int X = Deep(1_000_000); private static int Deep(int n) => n == 0 ? 0 : Deep(n - 1) + 1; public static int Never() => X; }

    // ---- those that are used ----
    internal static class NothingThere { public static readonly int[] Numbers = Array.Empty<int>(); public static readonly char[] Letters = Array.Empty<char>(); }
    internal sealed class Telling : IEqualityComparer<int> { public bool Equals(int x, int y) => x == y; public int GetHashCode(int number) { RefusedComparerThatWrites.Seen += 50; return number; } }
    internal sealed class Hasty : IEqualityComparer<int> { public bool Equals(int x, int y) => throw new InvalidOperationException(); public int GetHashCode(int number) => throw new InvalidOperationException(); }
    internal sealed class HastyOfObjects : IEqualityComparer<object> { public new bool Equals(object? x, object? y) => throw new InvalidOperationException(); public int GetHashCode(object one) => throw new InvalidOperationException(); }
    internal sealed class TellingOfObjects : IEqualityComparer<object> { public new bool Equals(object? x, object? y) => object.Equals(x, y); public int GetHashCode(object one) { RefusedSetWithRoomThatWrites.Seen += 50; return 1; } }
    internal sealed class OwnList : List<int> { }
    internal sealed class OwnSet : HashSet<int> { }
    internal struct Point { public int X; public int Y; }
    /// <summary>It writes to itself when it is asked something. In an object, that is what everybody sees after that.</summary>
    internal struct Moody { public int Number; public override bool Equals(object? obj) { Number = 99; return false; } public override int GetHashCode() => Number; public override string ToString() { Number = 99; return ""; } }
    private static class HasObjects
    {
        internal static readonly object[] Numbers = [4, 2];
        internal static readonly object APoint = new Point { X = 1, Y = 5 };
        internal static readonly object[] Asked = [new Moody { Number = 3 }];
        internal static readonly object[] SoughtInASpan = [new Moody { Number = 3 }];
        internal static readonly object[] Sought = [new Moody { Number = 3 }];
        internal static readonly object Alone = new Moody { Number = 3 };
        internal static readonly ValueTuple<object>[] InAPair = [new(new Moody { Number = 3 })];
        internal static readonly int[][] RowByAHelper = [[3, 1], [2, 4]];
        public static void WriteAsked() => _ = Asked[0].ToString();
        public static void WriteSoughtInASpan() { ReadOnlySpan<object> all = SoughtInASpan; _ = all.IndexOf(new object()); }
        public static void WriteSought() => _ = Array.IndexOf(Sought, new object());
        public static void WriteAlone() => _ = Alone.Equals(null);
        public static void WriteInAPair() => _ = Array.IndexOf(InAPair, new(new object()));
        public static void WriteRowByAHelper() => FirstOf(RowByAHelper)[0] = 99;
        private static T FirstOf<T>(T[] all) => all[0];
    }
    internal static class HasAList { public static readonly OwnList All = new(); public static int Of() => All.Count; }
    internal static class ATable { public static readonly int[] All = new int[4]; internal static readonly Numbered Numbers = new(); static ATable() { for (int i = 0; i < 4; i++) All[i] = i * 3; } public static int Of(int i) => i * 11; }
    internal sealed class Numbered { private readonly int _step = 4; public int this[int i] => i * _step; }
    internal static class SizeOf<T> { public static readonly int Number; static SizeOf() { Number = typeof(T) == typeof(int) ? 4 : typeof(T).IsValueType ? 1 : 8; } }
    internal static class Changing
    {
        public static int Number = 5;
        internal static readonly int[] Table = [1, 2, 3];
        private static readonly int[][] Rows = [[1, 2, 3], [4, 5, 6]];
        public static readonly Counter Counted = new();
        public static readonly List<int> List = [];
        public static readonly Dictionary<string, int> Names = [];
        public static int One(int i) => Rows[1][i];
        public static void Change() { Number++; Table[0]++; int[] row = Rows[1]; row[0]++; Counted.Next(); }
    }
    internal sealed class Counter { public int Number = 3; public int Next() => ++Number; }
    internal sealed class Node(int number, Node? next) { public int Number { get; } = number; public Node? Next { get; } = next; public int NumberOr(int other, bool isAsked) => isAsked ? Number : other; }
    internal interface IGivesNumber { static abstract int Given(); }
    internal readonly struct Nine : IGivesNumber { public static int Given() => 9; }
    internal sealed class Pair(int first, int second) { public readonly int First = first; public readonly int Second = second; }
    internal sealed class Holder(int[] all) { public readonly int[] All = all; }
    internal struct Wrapped { public int[] All; }
    internal interface ISized { int Size(); }
    internal abstract class Shape : ISized { public abstract int Size(); }
    internal sealed class Circle(int radius) : Shape { public int Radius => radius; public override int Size() => 3 * radius * radius; }
    internal sealed class Square(int side) : Shape { public override int Size() => side * side; }
    [StructLayout(LayoutKind.Explicit)] internal class Overlay { [FieldOffset(0)] public bool Flag; [FieldOffset(0)] public byte Raw; }
    internal sealed class BelowOverlay : Overlay;
    internal sealed class Ending { ~Ending() => Changing.Number++; }
    internal sealed class Awkward { public override int GetHashCode() => throw new InvalidOperationException(); public override bool Equals(object? obj) => Enumerable.Empty<int>().First() == 0; }
    internal static int Raise(this int[] all) => ++all[0];
}
