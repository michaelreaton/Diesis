// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Runtime.InteropServices;
using System.Text;
using System.Text.RegularExpressions;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>
/// A method can write to an object and put back what was there. Nothing has changed for its caller then, and only a condition says what the model knows: that the other things it reads are different ones. So every way in which a caller can
/// come by such a thing is tried here with one thing that is given twice. .NET says whether the method sees it twice, and then the model has to have a condition, or there is none.
/// </summary>
public sealed class ConditionsOfCallsTests
{
    private const string Code = """
        using System;
        using System.Buffers;
        using System.Collections.Generic;
        using System.Linq;
        using System.Runtime.CompilerServices;
        using System.Runtime.InteropServices;
        using System.Text;

        public sealed class Box { public int It; public int Other; }
        public sealed class Holder(Box item) { public Box Item = item; }
        public sealed class Pocket { public Memory<int> All; }
        public struct PocketValue { public Memory<int> All; }
        public struct Seat { public string Name; public int Row; }
        public struct PocketSeat { public Memory<Seat> All; }
        public class Base { public int It; }
        public sealed class Red : Base;
        public sealed class Blue : Base;

        public struct Pair
        {
            public Box First;
            public int Peek(Holder h) => Samples.Peek(First, h.Item);
            public int Peek(Box b) => Samples.Peek(First, b);
            public int PeekTurned(Box b) => Samples.Peek(b, First);
            public int PeekOther(Pair b) => b.Peek(First);
            public int PeekObject(object b) => Samples.PeekTested(First, b);
            public int PeekPart(ReadOnlySpan<int> b) => Samples.PeekSpan(First, b);
            public int Risk(int n) { Samples.Risk(First, n); return First.It; }
        }

        public sealed class Over<T>(Func<Span<T>> shows) : MemoryManager<T>
        {
            public override Span<T> GetSpan() => shows();
            public override MemoryHandle Pin(int elementIndex = 0) => throw new NotSupportedException();
            public override void Unpin() { }
            protected override void Dispose(bool disposing) { }
        }

        public static class Samples
        {
            private static readonly int[] Table = [1, 2, 3], Other = [1, 2];

            // Each of these writes to the first thing, reads the second one, and puts back what was there.
            public static int Peek(Box a, Box b) { int old = a.It; a.It = 9; int seen = b.It; a.It = old; return seen; }
            public static int PeekMaybe(Box a, Box? b) { int old = a.It; a.It = 9; int seen = b is null ? 1 : b.It; a.It = old; return seen; }
            public static int PeekBase(Base a, Base b) { int old = a.It; a.It = 9; int seen = b.It; a.It = old; return seen; }
            public static int PeekNumber(ref int a, Box b) { int old = a; a = 9; int seen = b.It; a = old; return seen; }
            public static int PeekNumbers(ref int a, ref int b) { int old = a; a = 9; int seen = b; a = old; return seen; }
            public static int PeekHeld(ref int a, Holder b) { int old = a; a = 9; int seen = b.Item.It; a = old; return seen; }
            public static int PeekInAnObject(ref int a, object b) { int old = a; a = 9; int seen = b is int x ? x : 0; a = old; return seen; }
            public static int PeekSeat(ref Seat a, object b) { int old = a.Row; a.Row = 9; int seen = b is Seat x ? x.Row : 0; a.Row = old; return seen; }
            public static int PeekTested(Box a, object b) { int old = a.It; a.It = 9; int seen = b is Box x ? x.It : 0; a.It = old; return seen; }
            public static int PeekPocket(Box a, Pocket b) { int old = a.It; a.It = 9; int seen = b.All.Span[0]; a.It = old; return seen; }
            public static int PeekSpan(Box a, ReadOnlySpan<int> b) { int old = a.It; a.It = 9; int seen = b[0]; a.It = old; return seen; }
            public static int PeekArrays(int[] a, int[] b) { int old = a[0]; a[0] = 9; int seen = b[0]; a[0] = old; return seen; }
            public static int PeekSpans(Span<int> a, Span<int> b) { int old = a[0]; a[0] = 9; int seen = b[0]; a[0] = old; return seen; }
            public static int PeekMemory(Memory<int> a, int[] b) { int old = a.Span[0]; a.Span[0] = 9; int seen = b[0]; a.Span[0] = old; return seen; }
            public static int PeekText(Span<char> a, ReadOnlySpan<char> b) { char old = a[0]; a[0] = '9'; int seen = b[0] - '0'; a[0] = old; return seen; }
            public static void Risk(Box a, int n) { int old = a.It; a.It = 9; if (n == 0) throw new InvalidOperationException(); a.It = old; }

            // A struct that is handed over by its value, with an object in it.
            public static int Direct(Pair a, Box b) => a.Peek(b);
            public static int DirectIs() { var x = One(); return Direct(new Pair { First = x }, x); }
            public static int DirectTurned(Pair a, Box b) => a.PeekTurned(b);
            public static int DirectTurnedIs() { var x = One(); return DirectTurned(new Pair { First = x }, x); }
            public static int OfAHolder(Holder a, Box b) => Peek(a.Item, b);
            public static int OfAHolderIs() { var x = One(); return OfAHolder(new Holder(x), x); }
            public static int TwoPairs(Pair a, Pair b) => a.PeekOther(b);
            public static int TwoPairsIs() { var x = One(); return TwoPairs(new Pair { First = x }, new Pair { First = x }); }
            public static int WholePairs(Pair a, Pair b) => TwoPairs(a, b);
            public static int WholePairsIs() { var x = One(); return WholePairs(new Pair { First = x }, new Pair { First = x }); }
            public static int OnePairTwice(Pair a) => TwoPairs(a, a);
            public static int OnePairTwiceIs() => OnePairTwice(new Pair { First = One() });
            public static int OfThis(Pair a, Holder b) => a.Peek(b);
            public static int OfThisIs() { var x = One(); return OfThis(new Pair { First = x }, new Holder(x)); }
            public static int AMethodOfThePair(Pair a, Box b) { var h = new Holder(b); return a.Peek(h); }
            public static int AMethodOfThePairIs() { var x = One(); return AMethodOfThePair(new Pair { First = x }, x); }
            public static int AMemoryInAStruct(PocketValue a, Box b) => PeekNumber(ref a.All.Span[0], b);
            public static int AMemoryInAStructIs() { var x = One(); return AMemoryInAStruct(new PocketValue { All = Show(x) }, x); }
            public static int AMemoryInAStructAndAHolder(PocketValue a, Box b) { var h = new Holder(b); return PeekHeld(ref a.All.Span[0], h); }
            public static int AMemoryInAStructAndAHolderIs() { var x = One(); return AMemoryInAStructAndAHolder(new PocketValue { All = Show(x) }, x); }

            // A number or struct in an object.
            public static int AMemoryAndAnObject(PocketValue a, object b) => b is int ? PeekInAnObject(ref a.All.Span[0], b) : 0;
            public static int AMemoryAndAnObjectIs() { object x = 1; return AMemoryAndAnObject(new PocketValue { All = Inside<int>(x) }, x); }
            public static int SeatsAndAnObject(PocketSeat a, object b) => b is Seat ? PeekSeat(ref a.All.Span[0], b) : 0;
            public static int SeatsAndAnObjectIs() { object x = new Seat { Name = "a", Row = 1 }; return SeatsAndAnObject(new PocketSeat { All = Inside<Seat>(x) }, x); }
            public static int AListAndAnObject(List<Pocket> a, object b) { var copy = new List<Pocket>(a); return b is int ? PeekInAnObject(ref copy[0].All.Span[0], b) : 0; }
            public static int AListAndAnObjectIs() { object x = 1; return AListAndAnObject([new Pocket { All = Inside<int>(x) }], x); }
            public static int NotAskedYet(PocketValue a, object b) => PeekInAnObject(ref a.All.Span[0], b);
            public static int NotAskedYetIs() { object x = 1; return NotAskedYet(new PocketValue { All = Inside<int>(x) }, x); }
            public static int ATestedClass(Pair a, object b) => a.PeekObject(b);
            public static int ATestedClassIs() { var x = One(); return ATestedClass(new Pair { First = x }, x); }
            public static int ATestedClassInAHolder(Holder a, object b) => b is Box ? PeekTested(a.Item, b) : 0;
            public static int ATestedClassInAHolderIs() { var x = One(); return ATestedClassInAHolder(new Holder(x), x); }

            // An object that was made here has in its field what the method was given.
            public static int AListAndAHolder(List<Box> a, Box b) { var copy = new List<Box>(a); var h = new Holder(b); return Peek(copy[0], h.Item); }
            public static int AListAndAHolderIs() { var x = One(); return AListAndAHolder([x], x); }
            public static int AnArrayAndAHolder(Box[] a, Box b) { var copy = new List<Box>(a); var h = new Holder(b); return Peek(copy[0], h.Item); }
            public static int AnArrayAndAHolderIs() { var x = One(); return AnArrayAndAHolder([x], x); }
            public static int TheListItself(List<Box> a, Box b) { var h = new Holder(b); return Peek(a[0], h.Item); }
            public static int TheListItselfIs() { var x = One(); return TheListItself([x], x); }
            public static int AListAndAPocket(List<Box> a, Memory<int> b) { var copy = new List<Box>(a); var p = new Pocket { All = b }; return PeekPocket(copy[0], p); }
            public static int AListAndAPocketIs() { var x = One(); return AListAndAPocket([x], Show(x)); }
            public static int AHolderOfAnother(Holder a, Box b) { var h = new Holder(a.Item); return Peek(b, h.Item); }
            public static int AHolderOfAnotherIs() { var x = One(); return AHolderOfAnother(new Holder(x), x); }
            public static int AHolderOfAHolder(Holder a, Box b) { var h = new Holder(a.Item); var g = new Holder(h.Item); return Peek(b, g.Item); }
            public static int AHolderOfAHolderIs() { var x = One(); return AHolderOfAHolder(new Holder(x), x); }
            public static int AHolderThatIsWritten(Box a, Box b) { var h = new Holder(a); return Peek(h.Item, b); }
            public static int AHolderThatIsWrittenIs() { var x = One(); return AHolderThatIsWritten(x, x); }
            public static int AfterALambda(List<int> n, Holder a) { var all = n.Select(_ => a.Item).ToList(); return Peek(all[0], a.Item); }
            public static int AfterALambdaIs() => AfterALambda([1], new Holder(One()));
            public static int LaterInALoop(Box a, Box b, int n) { var h = new Holder(new Box { It = 1 }); int seen = 0; for (int i = 0; i < n; i++) { seen = Peek(a, h.Item); h.Item = b; } return seen; }
            public static int LaterInALoopIs() { var x = One(); return LaterInALoop(x, x, 2); }
            public static int BeforeItWasReplaced(Holder a, Box b) { var old = a.Item; a.Item = new Box(); return Peek(old, b); }
            public static int BeforeItWasReplacedIs() { var x = One(); return BeforeItWasReplaced(new Holder(x), x); }
            public static int InAListHere(int n) { var x = new Box { It = n }; var all = new List<Box>(); all.Add(x); return Peek(all[0], x); }
            public static int InAListHereIs() => InAListHere(1);

            public static int AndAThird(Pair a, Box b, Box c) => a.Peek(b) + c.It - 1;
            public static int AndAThirdIs() { var x = One(); return AndAThird(new Pair { First = x }, x, One()); }
            public static int TwoElements(int[] a, int i, int j) => PeekNumbers(ref a[i], ref a[j]);
            public static int TwoElementsIs() => TwoElements([1], 0, 0);
            public static int TheTableIsWritten(int[] a) => PeekArrays(Other, a);
            public static int TheTableIsWrittenIs() => TheTableIsWritten(Other);

            // A part of an array.
            public static int APart(Box a, Memory<int> b) => PeekSpan(a, b.Span.Slice(0, 1));
            public static int APartIs() { var x = One(); return APart(x, Show(x)); }
            public static int APartAndAList(List<Box> a, Memory<int> b) { var copy = new List<Box>(a); return PeekSpan(copy[0], b.Span.Slice(0, 1)); }
            public static int APartAndAListIs() { var x = One(); return APartAndAList([x], Show(x)); }
            public static int APartInAPocket(List<Box> a, Memory<int> b) { var copy = new List<Box>(a); var p = new Pocket { All = b.Slice(0, 1) }; return PeekPocket(copy[0], p); }
            public static int APartInAPocketIs() { var x = One(); return APartInAPocket([x], Show(x)); }
            public static int APartAndAPair(Pair a, Memory<int> b) => a.PeekPart(b.Span.Slice(0, 1));
            public static int APartAndAPairIs() { var x = One(); return APartAndAPair(new Pair { First = x }, Show(x)); }
            public static int APartInAList(Memory<int> a, int[] b) { var all = new List<Memory<int>> { a.Slice(0, 1) }; return PeekMemory(all[0], b); }
            public static int APartInAListIs() { int[] x = [1]; return APartInAList(x, x); }
            public static int APartInAListHere(int n) { int[] x = [n]; var all = new List<Memory<int>> { x.AsMemory(0, 1) }; return PeekMemory(all[0], x); }
            public static int APartInAListHereIs() => APartInAListHere(1);
            public static int APartInAListThatIsRead(Memory<int> a, Box b) { var all = new List<Memory<int>> { a.Slice(0, 1) }; return PeekSpan(b, all[0].Span); }
            public static int APartInAListThatIsReadIs() { var x = One(); return APartInAListThatIsRead(Show(x), x); }
            public static int APartInAPocketAlone(Box a, Memory<int> b) { var p = new Pocket { All = b.Slice(0, 1) }; return PeekPocket(a, p); }
            public static int APartInAPocketAloneIs() { var x = One(); return APartInAPocketAlone(x, Show(x)); }
            public static int APartOfATextOrAnArray(Span<char> a, string b, bool c) { ReadOnlySpan<char> s = c ? a.Slice(0, 1) : b.AsSpan(0, 1); return PeekText(a, s); }
            public static int APartOfATextOrAnArrayIs() => APartOfATextOrAnArray(new[] { '1' }, "1", true);
            public static int APartOfOneHere(int n) { int[] x = [n]; var all = new List<int[]>(); var s = x.AsSpan(0, 1); all.Add(x); return PeekSpans(all[0], s); }
            public static int APartOfOneHereIs() => APartOfOneHere(1);
            public static int ATrimmedPart(Span<char> a, int n) { var s = a.Trim(); return PeekText(a, s); }
            public static int ATrimmedPartIs() => ATrimmedPart(new[] { '1' }, 1);

            // An exception before the old value is back. What is there afterwards is given here.
            public static int AfterAnException(Pair a, int n) => a.Risk(n);
            public static int AfterAnExceptionLeaves() { var x = One(); try { AfterAnException(new Pair { First = x }, 0); } catch (InvalidOperationException) { } return x.It; }
            public static int AfterACaughtException(Pair a, Box b, int n) { try { a.Risk(n); } catch (InvalidOperationException) { } return b.It; }
            public static int AfterACaughtExceptionIs() { var x = One(); return AfterACaughtException(new Pair { First = x }, x, 0); }
            public static int AfterAnExceptionInAList(List<Box> a, int n) { var copy = new List<Box>(a); Risk(copy[0], n); return 1; }
            public static int AfterAnExceptionInAListLeaves() { var x = One(); try { AfterAnExceptionInAList([x], 0); } catch (InvalidOperationException) { } return x.It; }
            public static int AfterAnExceptionInTheList(List<Box> a, int n) { Risk(a[0], n); return 1; }
            public static int AfterAnExceptionInTheListLeaves() { var x = One(); try { AfterAnExceptionInTheList([x], 0); } catch (InvalidOperationException) { } return x.It; }

            // A method without parameters gives a new array each time, and a method of .NET writes.
            public static int ANewSpan() { var s = NewNumbers(); return PeekSpans(s, s); }
            public static int ANewSpanIs() => ANewSpan();
            public static int PartsOfANewSpan() { var s = NewNumbers(); return PeekSpans(s.Slice(0, 1), s.Slice(0, 2)); }
            public static int PartsOfANewSpanIs() => PartsOfANewSpan();
            public static int LowerCase(ReadOnlySpan<char> a, Span<char> b) => Ascii.IsValid(a) ? MemoryExtensions.ToLowerInvariant(a, b) : 0;
            public static int LowerCaseIs() { char[] x = ['B', 'A']; return LowerCase(x, x); }
            public static int LowerCaseOfANewSpan() { var s = NewSpan(); return Ascii.IsValid(s) ? MemoryExtensions.ToLowerInvariant(s, s) : 0; }
            public static int LowerCaseOfANewSpanIs() => LowerCaseOfANewSpan();
            public static int LowerCaseOfAPart() { var s = NewSpan(); return Ascii.IsValid(s) ? MemoryExtensions.ToLowerInvariant(s.Slice(0, 1), s.Slice(0, 2)) : 0; }
            public static int LowerCaseOfAPartIs() => LowerCaseOfAPart();
            public static int LowerCaseWithoutRoom() { var s = NewSpan(); return Ascii.IsValid(s) ? MemoryExtensions.ToLowerInvariant(s, s.Slice(0, 1)) : 0; }
            public static int LowerCaseWithoutRoomIs() => LowerCaseWithoutRoom();

            // Here no two things can be one, and each has another reason.
            public static int WithNull(Box a) => PeekMaybe(a, null);
            public static int WithNullIs() => WithNull(One());
            public static int TwoParts(Span<int> a) => PeekSpans(a.Slice(0, 1), a.Slice(1, 1));
            public static int TwoPartsIs() => TwoParts(new[] { 1, 1 });
            public static int TwoFields(Box a) => PeekNumbers(ref a.It, ref a.Other);
            public static int TwoFieldsIs() => TwoFields(new Box { It = 1, Other = 1 });
            public static int TwoTypes(List<Red> a, Blue b) { var copy = new List<Red>(a); return PeekBase(b, copy[0]); }
            public static int TwoTypesIs() => TwoTypes([new Red { It = 1 }], new Blue { It = 1 });
            public static int TwoObjects(Box a, object b) => b is int ? PeekInAnObject(ref a.It, b) : 0;
            public static int TwoObjectsIs() => TwoObjects(One(), 1);
            public static int AVariable(Box b) { int here = 1; return PeekNumber(ref here, b); }
            public static int AVariableIs() => AVariable(One());
            public static int ANewOne(Box b) => Peek(new Box { It = 1 }, b);
            public static int ANewOneIs() => ANewOne(One());
            public static int ANewOneAndAList(List<Box> a) { var copy = new List<Box>(a); return Peek(new Box { It = 1 }, copy[0]); }
            public static int ANewOneAndAListIs() => ANewOneAndAList([One()]);
            public static int AListOfNewOnes(Box b) { var all = new List<Box> { new Box { It = 1 } }; return Peek(all[0], b); }
            public static int AListOfNewOnesIs() => AListOfNewOnes(One());
            public static int ANewObject(Box a) => PeekInAnObject(ref a.It, 1);
            public static int ANewObjectIs() => ANewObject(One());
            public static int ATable(int[] a) => PeekArrays(a, Table);
            public static int ATableIs() => ATable([1]);
            public static int AText(Span<char> a) => PeekText(a, "1");
            public static int ATextIs() => AText(new[] { '1' });

            public static int TwoNewSpans() { Span<int> s = NewNumbers(), t = NewNumbers(); return PeekSpans(s, t); }
            public static int TwoNewSpansIs() => TwoNewSpans();
            public static int LowerCaseOfTwo() { Span<char> s = NewSpan(), t = NewSpan(); return Ascii.IsValid(s) ? MemoryExtensions.ToLowerInvariant(s, t) : 0; }
            public static int LowerCaseOfTwoIs() => LowerCaseOfTwo();
            public static int ATableOfAMethod(Span<int> a) => PeekRead(a, NewRead());
            public static int ATableOfAMethodIs() => ATableOfAMethod(new[] { 1 });
            public static int WrittenByAnother() { var s = NewNumbers(); Put(s, 2); return s[0]; }
            public static int WrittenByAnotherIs() => WrittenByAnother();

            private static Box One() => new() { It = 1 };
            private static Span<char> NewSpan() => new[] { 'B', 'A' };
            private static Span<int> NewNumbers() => new[] { 1, 1 };
            private static ReadOnlySpan<int> NewRead() { int[] made = [1, 1]; return made; }
            private static void Put(Span<int> a, int n) => a[0] = n;
            private static int PeekRead(Span<int> a, ReadOnlySpan<int> b) { int old = a[0]; a[0] = 9; int seen = b[0]; a[0] = old; return seen; }
            public static Memory<int> Show(Box x) => new Over<int>(() => new Span<int>(ref x.It)).Memory;
            private static Memory<T> Inside<T>(object x) where T : struct => new Over<T>(() => new Span<T>(ref Unsafe.Unbox<T>(x))).Memory;
        }
        """;

    /// <summary>What .NET gives when one thing is given twice, and what has to be different in the model. Without a condition the answer of the model is 1 each time.</summary>
    private const string Expected = """
        Direct: 9, a.First and b
        DirectTurned: 9, a.First and b
        OfAHolder: 9, a.Item and b
        TwoPairs: 9, no model: a copy of a struct that has an array or object
        WholePairs: 9, no model: a copy of a struct that has an array or object
        OnePairTwice: 9, no model: a copy of a struct that has an array or object
        OfThis: 9, a.First and b.Item
        AMethodOfThePair: 9, a.First and b
        AMemoryInAStruct: 9, no model: two references that may be to one place
        AMemoryInAStructAndAHolder: 9, no model: two references that may be to one place
        AMemoryAndAnObject: 9, a.All and b
        SeatsAndAnObject: 9, a.All and b
        AListAndAnObject: 9, no model: two references that may be to one place
        NotAskedYet: 9, no model: two references that may be to one place
        ATestedClass: 9, no model: a text that is read
        ATestedClassInAHolder: 9, a.Item and b
        AListAndAHolder: 9, no model: two references that may be to one place
        AnArrayAndAHolder: 9, no model: two references that may be to one place
        TheListItself: 9, no model: two references that may be to one place
        AListAndAPocket: 9, no model: two references that may be to one place
        AHolderOfAnother: 9, a.Item and b
        AHolderOfAHolder: 9, no model: a field for an array or object that others have
        AHolderThatIsWritten: 9, no model: a field for an array or object that others have
        AfterALambda: 9, no model: an array or object that others have in a list or dictionary
        LaterInALoop: 9, no model: a field for an array or object that others have
        BeforeItWasReplaced: 9, no model: two references that may be to one place
        InAListHere: 9, no model: two references that may be to one place
        AndAThird: 9, a.First and b; a.First and c
        TwoElements: 9, no model: two references that may be to one place
        TheTableIsWritten: 9, no model: a static field for an array that other code can change
        APart: 9, a and b
        APartAndAList: 9, no model: two references that may be to one place
        APartInAPocket: 9, no model: a field for an array or object that others have
        APartAndAPair: 9, a.First and b
        APartInAList: 9, no model: an array or object that others have in a list or dictionary
        APartInAListHere: 9, no model: an array or object that others have in a list or dictionary
        APartInAListThatIsRead: 9, no model: an array or object that others have in a list or dictionary
        APartInAPocketAlone: 9, no model: a field for an array or object that others have
        APartOfATextOrAnArray: 9, no model: two references that may be to one place
        APartOfOneHere: 9, no model: two references that may be to one place
        ATrimmedPart: 9, no model: two references that may be to one place
        AfterACaughtException: 9, no model: a call that can fail in a try block
        ANewSpan: 9, no model: two references that may be to one place
        PartsOfANewSpan: 9, no model: two references that may be to one place
        LowerCase: InvalidOperationException, a and b
        LowerCaseOfANewSpan: InvalidOperationException, no model: two references that may be to one place
        LowerCaseOfAPart: InvalidOperationException, no model: two references that may be to one place
        LowerCaseWithoutRoom: InvalidOperationException, no model: two references that may be to one place
        WithNull: 1, no condition
        TwoParts: 1, no condition
        TwoFields: 1, no condition
        TwoTypes: 1, no condition
        TwoObjects: 1, no condition
        AVariable: 1, no condition
        ANewOne: 1, no condition
        ANewOneAndAList: 1, no condition
        AListOfNewOnes: 1, no condition
        ANewObject: 1, no condition
        ATable: 1, no condition
        AText: 1, no condition
        TwoNewSpans: 1, no condition
        LowerCaseOfTwo: 2, no condition
        ATableOfAMethod: 1, no condition
        WrittenByAnother: 2, no condition
        """;

    [Fact]
    public void A_condition_of_a_called_method_goes_to_the_caller_or_holds_for_a_reason() => Run(Code, static (running, assembly) =>
    {
        var found = new StringBuilder();
        List<string> wrong = [];
        foreach (MethodInfo caller in running.GetType("Samples")!.GetMethods(BindingFlags.Static | BindingFlags.Public).Where(static m => m.Name.EndsWith("Is", StringComparison.Ordinal)))
        {
            string name = caller.Name[..^2], needs;
            object? gives;
            try
            {
                gives = caller.Invoke(null, null);
            }
            catch (TargetInvocationException problem)
            {
                gives = problem.InnerException!.GetType().Name;
            }
            try
            {
                needs = Needs(CodeModels.ModelOf(Assert.Single(CodeModels.Find(assembly, "Samples." + name))));
            }
            catch (NotModeledException problem)
            {
                needs = $"no model: {problem.Construct}";
            }
            found.AppendLine(null, $"{name}: {gives}, {needs}");
            if ((Equals(gives, 9) || gives is string) && needs == Nothing) wrong.Add(name);
        }
        Assert.Empty(wrong);
        Assert.Equal(Expected, found.ToString().TrimEnd().ReplaceLineEndings("\n"), ignoreLineEndingDifferences: true);
    });

    private const string Nothing = "no condition";

    private static string Needs(MethodModel model) => model.Apart.Count == 0 ? Nothing : string.Join("; ", model.DifferentPlaces().Select(static p => $"{p.First} and {p.Second}"));

    /// <summary>Whoever calls a method that ends with an exception finds what it has written until then. So a model has to say which of the things it may have changed, also when it changes none that it returns from.</summary>
    [Fact]
    public void What_a_call_can_leave_behind_an_exception_is_known() => Run(Code, static (running, assembly) =>
    {
        Assert.Equal((9, 9, 9), (Left("AfterAnException"), Left("AfterAnExceptionInAList"), Left("AfterAnExceptionInTheList")));
        MethodModel model = CodeModels.ModelOf(Method("AfterAnException"));
        WrittenPlace written = Assert.Single(model.WrittenPlaces);
        Assert.Equal((0, "0", 0), (written.Parameter, string.Join(",", written.Path), model.Written.Count));
        // Which of the boxes of a list it is, the model has no word for.
        foreach (string name in (string[])["AfterAnExceptionInAList", "AfterAnExceptionInTheList"])
            Assert.Equal("a change of an object in an array", Assert.Throws<NotModeledException>(() => CodeModels.ModelOf(Method(name))).Construct);

        object? Left(string name) => running.GetType("Samples")!.GetMethod(name + "Leaves")!.Invoke(null, null);

        CilMethod Method(string name) => Assert.Single(CodeModels.Find(assembly, "Samples." + name));
    });

    /// <summary>A method that writes into fields of a struct asks for each of them. One condition about the struct says it of all, but not of an object that is in a field.</summary>
    [Fact]
    public void A_condition_about_a_struct_is_one_about_its_fields_as_well() => Run("""
        public struct Two
        {
            public int A, B;

            public Two(byte[] bytes) => Read(bytes, out A, out B);

            public void Fill(byte[] bytes) => Read(bytes, out A, out B);

            private static void Read(byte[] bytes, out int a, out int b) { a = bytes[0]; b = bytes[1]; }
        }

        public struct Three
        {
            public int A;
            public Box Item;

            public int Peek(ref int other) => Samples.Exchange(ref A, ref other) + Samples.Exchange(ref Item.It, ref other);
        }

        public sealed class Box { public int It; }

        public static class Samples
        {
            public static int Exchange(ref int a, ref int b) { int old = a; a = 9; int seen = b; a = old; return seen; }
        }
        """, static (_, assembly) =>
    {
        Assert.Equal("self and bytes", Needs("Two.new"));
        Assert.Equal("self and bytes", Needs("Two.Fill"));
        Assert.Equal("self and other; self.Item and other", Needs("Three.Peek"));

        string Needs(string name) => ConditionsOfCallsTests.Needs(CodeModels.ModelOf(Assert.Single(CodeModels.Find(assembly, name))));
    });

    /// <summary>
    /// Methods of a few pieces: they copy a list, make a holder, hand on a field or replace one, and ask <c>Peek</c> about two boxes. They run with two boxes, which are behind the parameters in all ways. Whenever a method sees in one box what was
    /// written to the other, its model has to know that the two can be one: one of its conditions does not hold then.
    /// </summary>
    [Fact]
    public void A_method_of_a_few_pieces_sees_one_box_twice_only_where_a_condition_does_not_hold()
    {
        const int Count = 600;
        var random = new Random(319);
        string code = string.Concat(Enumerable.Range(0, Count).Select(i => OfPieces(random, i)));
        Run($"{Code}\npublic static class Made\n{{\n{code}}}\n", (running, assembly) =>
        {
            Type box = running.GetType("Box")!, holder = running.GetType("Holder")!, pair = running.GetType("Pair")!;
            (int models, int conditions, int seenTwice, int notNamed) = (0, 0, 0, 0);
            List<string> wrong = [];
            foreach (MethodInfo method in running.GetType("Made")!.GetMethods(BindingFlags.Static | BindingFlags.Public))
            {
                if (!method.Name.StartsWith('M')) continue;
                MethodModel model;
                try
                {
                    model = CodeModels.ModelOf(Assert.Single(CodeModels.Find(assembly, "Made." + method.Name)));
                }
                catch (NotModeledException)
                {
                    continue;
                }
                models++;
                if (model.Apart.Count > 0) conditions++;
                string[] names = [.. method.GetParameters().Select(static p => p.Name!)];
                for (int way = 0; way < 1 << names.Length; way++)
                {
                    object[] boxes = [NewBox(), NewBox()];
                    object[] given = [.. names.Select((n, i) => For(n, boxes[(way >> i) & 1]))];
                    bool holds = Hold(static name => name);
                    // `Peek` gives 1 for two boxes, and the sum of all that is taken away.
                    if (Equals(0, method.Invoke(null, given))) continue;
                    seenTwice++;
                    if (holds) wrong.Add($"{method.Name}, {Convert.ToString(way, 2)}: {Needs(model)}");
                    // A model that says `h` in place of `h.Item` has to be found here as well.
                    if (Hold(static name => name.Split('.')[0])) notNamed++;

                    bool Hold(Func<string, string> named) => model.DifferentPlaces().All(p => !Behind(At(named(p.First)), boxes).Intersect(Behind(At(named(p.Second)), boxes), ReferenceEqualityComparer.Instance).Any());

                    // What a condition says by its name, as `h.Item`.
                    object At(string name) => name.Split('.').Skip(1).Aggregate(given[Array.IndexOf(names, name.Split('.')[0])], static (whole, field) => whole.GetType().GetField(field)!.GetValue(whole)!);
                }
            }
            Assert.True(wrong.Count == 0, $"{wrong.Count} times a box is seen twice and the conditions hold:\n{string.Join('\n', wrong.Take(20))}\n{code}");
            // Otherwise nothing was asked.
            Assert.Equal((205, 147, 418, 338), (models, conditions, seenTwice, notNamed));

            object For(string name, object one) => name switch
            {
                "l" => Listed(one),
                "r" => InAnArray(one),
                "p" => With(pair, "First", one),
                "b" => one,
                "m" => Shown(one),
                "k" => With(running.GetType("Pocket")!, "All", Shown(one)),
                _ => Activator.CreateInstance(holder, one)!,
            };

            object NewBox()
            {
                object made = Activator.CreateInstance(box)!;
                box.GetField("It")!.SetValue(made, 1);
                return made;
            }

            object Listed(object one)
            {
                var list = (IList)Activator.CreateInstance(typeof(List<>).MakeGenericType(box))!;
                list.Add(one);
                return list;
            }

            object InAnArray(object one)
            {
                Array array = Array.CreateInstance(box, 1);
                array.SetValue(one, 0);
                return array;
            }

            object With(Type type, string field, object one)
            {
                object made = Activator.CreateInstance(type)!;
                type.GetField(field)!.SetValue(made, one);
                return made;
            }

            object Shown(object one) => running.GetType("Samples")!.GetMethod("Show")!.Invoke(null, [one])!;

            // What a condition says with a name, and no more. Of an object that is the object and not what is in its fields, which have names of their own. The elements of a list have none. A struct is no object that two could have, and a memory is
            // over the number of one of the boxes.
            IEnumerable<object> Behind(object whole, object[] boxes)
            {
                switch (whole)
                {
                    case IList some: return some.Cast<object>().Prepend(whole);
                    case Memory<int> memory:
                        memory.Span[0]++;
                        object[] over = [.. boxes.Where(b => Equals(2, box.GetField("It")!.GetValue(b)))];
                        memory.Span[0]--;
                        return over;
                    default: return whole is ValueType ? [] : [whole];
                }
            }
        });
    }

    /// <summary>A method of a few pieces. It gives 0 when each call of <c>Peek</c> has seen two boxes.</summary>
    private static string OfPieces(Random random, int number)
    {
        List<string> lists = ["l"], copies = [], holders = ["h", "g"], boxes = ["b", "b"], lines = [];
        int asked = 0, pieces = random.Next(4);
        for (int i = 0; i < pieces; i++)
        {
            switch (random.Next(8))
            {
                case 0:
                    lines.Add($"var b{i} = {Box()};");
                    boxes.Add($"b{i}");
                    break;
                case 1 or 2 or 3:
                    lines.Add($"var h{i} = new Holder({Box()});");
                    holders.Add($"h{i}");
                    break;
                case 4:
                    lines.Add($"var l{i} = new List<Box>({OneOf([.. lists, "r"])});");
                    copies.Add($"l{i}");
                    lists.Add($"l{i}");
                    break;
                case 5:
                    lines.Add($"var l{i} = new List<Box> {{ {New} }};");
                    copies.Add($"l{i}");
                    lists.Add($"l{i}");
                    break;
                case 6:
                    lines.Add(copies.Count > 0 ? $"{OneOf(copies)}.Add({Box()});" : $"{OneOf(holders)}.Item = {Box()};");
                    break;
                default:
                    Ask();
                    break;
            }
        }
        Ask();
        // A box that is written can be each one in a list that the method is given, so it only takes what it uses.
        string code = string.Join(' ', lines), takes = string.Join(", ", Parameters.Where(t => Regex.IsMatch(code, $@"\b{t.Split(' ')[1]}\b")));
        return $"    public static int M{number}({takes}) {{ int seen = 0; {code} return seen - {asked}; }}\n";

        // The struct has the same question as a method of its own, and a memory shows the number of a box.
        void Ask()
        {
            string written = Box(), into = written.Contains('[', StringComparison.Ordinal) && copies.Count == 0 ? OneOf(boxes) : written;
            lines.Add("seen += " + random.Next(8) switch
            {
                0 or 1 => $"p.Peek({Box()});",
                2 => $"Samples.PeekSpan({into}, {OneOf(["m.Span", "m.Span.Slice(0, 1)", "k.All.Span"])});",
                3 => $"Samples.PeekPocket({into}, {OneOf(["k", "new Pocket { All = m }", "new Pocket { All = m.Slice(0, 1) }"])});",
                4 => $"Samples.PeekTested({into}, {Box()});",
                _ => $"Samples.Peek({into}, {Box()});",
            });
            asked++;
        }

        string Box() => random.Next(8) switch
        {
            0 => $"{OneOf(lists)}[0]",
            1 => "r[0]",
            2 => New,
            3 or 4 or 5 => $"{OneOf(holders)}.Item",
            _ => OneOf(boxes),
        };

        string OneOf(List<string> all) => all[random.Next(all.Count)];
    }

    private const string New = "new Box { It = 1 }";

    private static readonly string[] Parameters = ["List<Box> l", "Box[] r", "Box b", "Pair p", "Holder h", "Holder g", "Memory<int> m", "Pocket k"];

    /// <summary>
    /// The same with arrays and spans, and with the methods of .NET that write: what is written and what is read comes from the parameters, from the method itself, or from a method without parameters, and may be a part of something. Each method in
    /// <c>Writers</c> writes, sees whether what it reads is another now, and puts back what was there. Whenever the conditions hold, the model has to end as .NET does, also with an exception since the two overlap.
    /// </summary>
    [Fact]
    public void A_method_that_writes_with_a_method_of_NET_ends_as_its_model_where_the_conditions_hold()
    {
        const int Count = 600;
        var random = new Random(319);
        string code = string.Concat(Enumerable.Range(0, Count).Select(i => OfSpans(random, i)));
        Run($"{Writers}\npublic static class Made\n{{\n{code}}}\n", (running, assembly) =>
        {
            Type sheet = running.GetType("Sheet")!, leaf = running.GetType("Leaf")!;
            var models = new CodeModels();
            List<(MethodInfo, MethodModel)> asked = [];
            foreach (MethodInfo method in running.GetType("Made")!.GetMethods(BindingFlags.Static | BindingFlags.Public).Where(static m => m.Name.StartsWith('M')))
            {
                CilMethod read = Assert.Single(CodeModels.Find(assembly, "Made." + method.Name));
                try
                {
                    models.AddWithCallees(read);
                    asked.Add((method, CodeModels.ModelOf(read)));
                }
                catch (NotModeledException)
                {
                    // Nothing is said about it.
                }
            }
            var runner = new ModelRunner(models);
            (int conditions, int differs, int notNamed) = (0, 0, 0);
            List<string> wrong = [];
            foreach ((MethodInfo method, MethodModel model) in asked)
            {
                if (model.Apart.Count > 0) conditions++;
                object?[] leaves = CompiledCodeSupport.Inputs(CompiledCodeSupport.LeavesOf(model, method), new Random(1), 1).First();
                string[] names = [.. method.GetParameters().Select(static p => p.Name!)];
                for (int way = 0; way < 1 << names.Length; way++)
                {
                    char[][] arrays = [['C', 'B', 'A'], ['C', 'B', 'A']];
                    object[] given = [.. names.Select((n, i) => For(n, arrays[(way >> i) & 1]))];
                    bool holds = Hold(static name => name), holdsOfWhole = Hold(static name => name.Split('.')[0]);
                    int next = 0;
                    string? changed = null;
                    (ModelValue[] inputs, ModelValue? result, string? exception) = CompiledCodeSupport.RunCompiled(model, method, leaves, place => changed = place, instead: _ => given[next++]);
                    if (runner.Agrees(model, inputs, result, exception, out string ends) && changed is null) continue;
                    differs++;
                    if (holds) wrong.Add($"{method.Name}, {Convert.ToString(way, 2)}: {Needs(model)}: the model {ends}, .NET {exception ?? "gives something else"}{(changed is null ? "" : $" and changes {changed}")}");
                    if (holdsOfWhole) notNamed++;

                    bool Hold(Func<string, string> named) => model.DifferentPlaces().All(p => !Behind(At(named(p.First))).Intersect(Behind(At(named(p.Second))), ReferenceEqualityComparer.Instance).Any());

                    object At(string name) => name.Split('.').Skip(1).Aggregate(given[Array.IndexOf(names, name.Split('.')[0])], static (whole, field) => whole.GetType().GetField(field)!.GetValue(whole)!);
                }
            }
            Assert.True(wrong.Count == 0, $"{wrong.Count} times a model ends in another way and the conditions hold:\n{string.Join('\n', wrong.Take(20))}\n{code}");
            Assert.Equal((215, 105, 222, 92), (asked.Count, conditions, differs, notNamed));

            object For(string name, char[] one) => name switch
            {
                "a" or "c" => one,
                "m" => one.AsMemory(),
                "l" => new List<char[]> { one },
                _ => With(name == "s" ? sheet : leaf, one),
            };

            static object With(Type type, char[] one)
            {
                object made = Activator.CreateInstance(type)!;
                FieldInfo all = type.GetField("All")!;
                all.SetValue(made, all.FieldType == typeof(char[]) ? (object)one : one.AsMemory());
                return made;
            }

            // As above.
            static IEnumerable<object> Behind(object whole) => whole switch
            {
                List<char[]> some => some.Cast<object>().Prepend(whole),
                Memory<char> memory => MemoryMarshal.TryGetArray(memory, out ArraySegment<char> shown) ? [shown.Array!] : [],
                ValueType => [],
                _ => [whole],
            };
        });
    }

    /// <summary>Such a method. Everything in it has three elements, and a part of it two or more.</summary>
    private static string OfSpans(Random random, int number)
    {
        List<string> arrays = ["a", "a", "c", "s.All", "l[0]"], spans = ["m.Span", "f.All.Span"], lines = [];
        int pieces = random.Next(4);
        for (int i = 0; i < pieces; i++)
        {
            switch (random.Next(9))
            {
                case 0 or 1 or 2:
                    lines.Add($"Span<char> t{i} = {Span()};");
                    spans.Add($"t{i}");
                    spans.Add($"t{i}");
                    break;
                case 3:
                    lines.Add($"char[] x{i} = {OneOf(["Writers.NewArray()", "['C', 'B', 'A']", $"{Span()}.ToArray()"])};");
                    arrays.Add($"x{i}");
                    arrays.Add($"x{i}");
                    break;
                case 4:
                    lines.Add($"var s{i} = new Sheet {{ All = {OneOf(arrays)} }};");
                    arrays.Add($"s{i}.All");
                    break;
                case 5:
                    lines.Add($"var l{i} = new List<char[]> {{ {OneOf(arrays)} }};");
                    arrays.Add($"l{i}[0]");
                    break;
                case 6:
                    lines.Add($"{Span()}.{OneOf(["Clear()", "Fill('x')", "Reverse()", "Sort()"])};");
                    break;
                default:
                    // Often the same one, or a part of it. Of the two that a method without parameters gives, .NET has made two.
                    string to = $"t{i}", from = random.Next(2) == 0 ? Read() : random.Next(2) == 0 ? to : $"{to}.Slice(0, 2)";
                    lines.Add($"Span<char> {to} = {Span()}; if (Ascii.IsValid({from})) MemoryExtensions.{OneOf(["ToLowerInvariant", "ToUpperInvariant"])}({from}, {to});");
                    spans.Add(to);
                    break;
            }
        }
        lines.Add(random.Next(3) == 0 ? $"seen += Writers.{OneOf(OfArrays)}({OneOf(arrays)}, {Read()});" : $"seen += Writers.{OneOf(OfParts)}({Span()}, {Read()});");
        lines.Add($"return (seen * 7) + Writers.Sum({Read()});");
        string code = string.Join(' ', lines), takes = string.Join(", ", SpanParameters.Where(t => Regex.IsMatch(code, $@"\b{t.Split(' ')[1]}\b(?!\()")));
        return $"    public static int M{number}({takes}) {{ int seen = 0; {code} }}\n";

        string Span() => random.Next(8) switch
        {
            0 or 1 => "Writers.NewSpan()",
            2 => $"{OneOf(arrays)}.AsSpan()",
            3 => $"{OneOf(arrays)}.AsSpan(0, 2)",
            4 => $"{OneOf(arrays)}.AsSpan(1, 2)",
            5 => $"{OneOf(spans)}.Slice(0, 2)",
            _ => OneOf(spans),
        };

        string Read() => random.Next(8) switch
        {
            0 => "Writers.NewRead()",
            1 => "Writers.Table",
            2 => "\"CBA\"",
            _ => Span(),
        };

        string OneOf(IReadOnlyList<string> all) => all[random.Next(all.Count)];
    }

    private static readonly string[] SpanParameters = ["char[] a", "char[] c", "Memory<char> m", "Sheet s", "Leaf f", "List<char[]> l"],
        OfParts = ["Fill", "Clear", "Reverse", "Sort", "CopyTo", "TryCopyTo", "TextCopyTo", "Lower", "Upper"], OfArrays = ["ArrayFill", "ArrayClear", "ArrayReverse", "ArraySort", "ArrayCopy", "ArrayCopyTo"];

    private const string Writers = """
        using System;
        using System.Collections.Generic;
        using System.Text;

        public sealed class Sheet { public char[] All; }
        public struct Leaf { public Memory<char> All; }

        public static class Writers
        {
            public static Span<char> NewSpan() => new[] { 'C', 'B', 'A' };
            public static char[] NewArray() => ['C', 'B', 'A'];
            public static ReadOnlySpan<char> NewRead() { char[] made = ['C', 'B', 'A']; return made; }
            public static ReadOnlySpan<char> Table => ['C', 'B', 'A'];

            public static int Fill(Span<char> a, ReadOnlySpan<char> b) { char[] old = a.ToArray(); int seen = Sum(b); a.Fill('x'); seen -= Sum(b); old.AsSpan().CopyTo(a); return seen; }
            public static int Clear(Span<char> a, ReadOnlySpan<char> b) { char[] old = a.ToArray(); int seen = Sum(b); a.Clear(); seen -= Sum(b); old.AsSpan().CopyTo(a); return seen; }
            public static int Reverse(Span<char> a, ReadOnlySpan<char> b) { int seen = Sum(b); a.Reverse(); seen -= Sum(b); a.Reverse(); return seen; }
            public static int Sort(Span<char> a, ReadOnlySpan<char> b) { char[] old = a.ToArray(); int seen = Sum(b); a.Sort(); seen -= Sum(b); old.AsSpan().CopyTo(a); return seen; }
            public static int CopyTo(Span<char> a, ReadOnlySpan<char> b) { char[] old = a.ToArray(), other = new char[a.Length]; int seen = Sum(b); other.AsSpan().CopyTo(a); seen -= Sum(b); old.AsSpan().CopyTo(a); return seen; }
            public static int TryCopyTo(Span<char> a, ReadOnlySpan<char> b) { char[] old = a.ToArray(); int seen = Sum(b); "xy".AsSpan().TryCopyTo(a); seen -= Sum(b); old.AsSpan().CopyTo(a); return seen; }
            public static int TextCopyTo(Span<char> a, ReadOnlySpan<char> b) { char[] old = a.ToArray(); int seen = Sum(b); "xy".CopyTo(a); seen -= Sum(b); old.AsSpan().CopyTo(a); return seen; }
            public static int ArrayFill(char[] a, ReadOnlySpan<char> b) { char[] old = a.AsSpan().ToArray(); int seen = Sum(b); Array.Fill(a, 'x'); seen -= Sum(b); old.CopyTo(a, 0); return seen; }
            public static int ArrayClear(char[] a, ReadOnlySpan<char> b) { char[] old = a.AsSpan().ToArray(); int seen = Sum(b); Array.Clear(a); seen -= Sum(b); old.CopyTo(a, 0); return seen; }
            public static int ArrayReverse(char[] a, ReadOnlySpan<char> b) { int seen = Sum(b); Array.Reverse(a); seen -= Sum(b); Array.Reverse(a); return seen; }
            public static int ArraySort(char[] a, ReadOnlySpan<char> b) { char[] old = a.AsSpan().ToArray(); int seen = Sum(b); Array.Sort(a); seen -= Sum(b); old.CopyTo(a, 0); return seen; }
            public static int ArrayCopy(char[] a, ReadOnlySpan<char> b) { char[] old = a.AsSpan().ToArray(), other = new char[a.Length]; int seen = Sum(b); Array.Copy(other, a, a.Length); seen -= Sum(b); Array.Copy(old, a, a.Length); return seen; }
            public static int ArrayCopyTo(char[] a, ReadOnlySpan<char> b) { char[] old = a.AsSpan().ToArray(), other = new char[a.Length]; int seen = Sum(b); other.CopyTo(a, 0); seen -= Sum(b); old.CopyTo(a, 0); return seen; }

            // .NET throws when the two overlap.
            public static int Lower(Span<char> a, ReadOnlySpan<char> b) { char[] old = a.ToArray(); if (!Ascii.IsValid(b)) return 0; MemoryExtensions.ToLowerInvariant(b, a); old.AsSpan().CopyTo(a); return 0; }
            public static int Upper(Span<char> a, ReadOnlySpan<char> b) { char[] old = a.ToArray(); if (!Ascii.IsValid(b)) return 0; MemoryExtensions.ToUpperInvariant(b, a); old.AsSpan().CopyTo(a); return 0; }

            public static int Sum(ReadOnlySpan<char> b) { int sum = 0; for (int i = 0; i < b.Length; i++) sum = (sum * 31) + b[i]; return sum; }
        }
        """;

    private static void Run(string code, Action<Assembly, CodeAssembly> ask)
    {
        string folder = Directory.CreateTempSubdirectory("conditions").FullName;
        try
        {
            string path = WrittenCSharp.Compile(code, folder, "Conditions");
            using var library = CodeLibrary.Beside(path);
            ask(Assembly.Load(File.ReadAllBytes(path)), library.Open(path));
        }
        finally
        {
            Directory.Delete(folder, recursive: true);
        }
    }
}
