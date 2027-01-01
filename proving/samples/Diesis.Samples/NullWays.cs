// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;

namespace Diesis.Samples;

/// <summary>
/// Where an object can come from without anybody saying whether it is there, how it can be handed on, and who can ask. A test puts one of each together, so that every question is asked
/// of every object in every way. There is one class for an object that nothing can change, one for an object that can change and one for an array, all with the same names in them.
/// </summary>
internal static class NullWays
{
    internal sealed record One(int Number);
    internal sealed class Box { public int Number; }

    internal interface IHas<T> { T Value { get; } }
    internal sealed class Keeps<T>(T value) : IHas<T> { public readonly T Field = value; public T Value { get; } = value; public T Get() => Field; }
    internal sealed class Holds<T>(T value) { public T Value = value; }
    internal sealed record Kept<T>(T Value);
    internal readonly struct Wrap<T>(T value) { public readonly T Field = value; public T Value { get; } = value; public T Get() => Field; }

    internal static T ReadRef<T>(ref T x) => x;
    internal static T ReadIn<T>(in T x) => x;
    internal static void ReadOut<T>(T x, out T y) => y = x;
    internal static void PutRef<T>(ref T x, T y) => x = y;

    internal static class OfAFixedObject
    {
#nullable disable
        internal sealed class Old { public One Field; public One Value { get; set; } public One Get() => Field; }
#nullable restore
        internal sealed class New(One sure)
        {
            public One Sure = sure;
            public One SureValue { get; set; } = sure;
            public One GetSure() => Sure;
            public One? Perhaps;
            public One? PerhapsValue { get; set; }
            public One? GetPerhaps() => Perhaps;
        }

        // C# says that the object in each of these is there.
        internal readonly struct Sheet(One value) { public readonly One Item = value; public One Get() => Item; }
        internal readonly struct Folder(Sheet inner) { public readonly Sheet Inner = inner; public One Get() => Inner.Item; }
        internal sealed class Card(One value) { public readonly One Item = value; public One Get() => Item; }
        internal sealed class Drawer(Card inner) { public readonly Card Inner = inner; public Card Same() => Inner; }
        internal sealed class Case(Sheet inner, int number) { public Sheet Inner = inner; public int Number = number; }

        internal sealed record Note(One Item, int Number);
        internal class Base(One value) { public readonly One Item = value; }
        internal sealed class Derived(One value, int number) : Base(value) { public readonly int Number = number; }

        // ---- ways ----
        public static Sheet SameSheet(Sheet x) => x;
        public static Folder SameFolder(Folder x) => x;
        public static Card SameCard(Card x) => x;
        public static Drawer SameDrawer(Drawer x) => x;
        public static Sheet OfFolder(Folder x) => x.Inner;
        public static Card OfDrawer(Drawer x) => x.Inner;
        public static Sheet EitherSheet(bool flag, Sheet x, Sheet y) => flag ? x : y;
        public static Card EitherCard(bool flag, Card x, Card y) => flag ? x : y;
        public static Sheet OftenSheet(int count, Sheet x) { Sheet y = x; for (int i = 0; i < count; i++) y = SameSheet(x); return y; }
        public static Card OftenCard(int count, Card x) { Card y = x; for (int i = 0; i < count; i++) y = SameCard(x); return y; }
        public static One? MadeBeside(bool flag, Holds<One?> holds) => flag ? new One(5) : null;
        public static One? TakenOut(bool flag, Holds<One?> holds) { One? before = holds.Value; holds.Value = new One(5); return before; }
        public static Sheet FirstSheet(Sheet[] all) => all[0];
        public static Sheet OfTwoSheets((Sheet A, int B) two) => two.A;
        public static Note Renumbered(Note note) => note with { Number = 3 };
        public static One OfNote(Note note) => note.Item;
        public static One OfBase(Base x) => x.Item;
        public static Base AsBase(Derived x) => x;
        public static One LastOf(int count, One x) { One y = new One(5); for (int i = 0; i < count; i++) y = x; return y; }
        public static One Swapped(int count, One x) { One y = new One(5); for (int i = 0; i < count; i++) (x, y) = (y, x); return y; }
        public static One LastInSheet(int count, One x) { var y = new Sheet(new One(5)); for (int i = 0; i < count; i++) y = new Sheet(x); return y.Item; }
        public static One LastInCase(int count, One x) { var y = new Case(new Sheet(new One(5)), 1); for (int i = 0; i < count; i++) { y.Number = i; y.Inner = new Sheet(x); } return y.Inner.Item; }
        public static One LastNote(int count, One x) { var y = new Note(new One(5), 0); for (int i = 0; i < count; i++) y = y with { Item = x }; return y.Item; }
        public static One EchoIn(One x) => ReadIn(in x);
        public static One EchoRef(One x) => ReadRef(ref x);
        public static One EchoOut(One x) { ReadOut(x, out One y); return y; }
        public static One EchoPut(One x) { One y = new One(5); PutRef(ref y, x); return y; }
        public static Case InCase(Sheet x) => new(x, 1);
        public static void Number(Case made) => made.Number = 2;
        public static One Same(One x) => x;
        public static One? OrNull(One? x) => x;
        public static One Made() => new One(5);
        public static One MadeUnless(bool flag, One x) => flag ? x : new One(5);
        public static One MadeWhen(bool flag, One x) => flag ? new One(5) : x;
        public static One? When(bool flag, One x) => flag ? x : null;
        public static One Either(bool flag, One x, One y) => flag ? x : y;
        public static New Make(One x) => new(x);
        public static New MakePerhaps(One x) => new(new One(5)) { Perhaps = x };
        public static void Fill(New made, One x) => made.Sure = x;
        public static void FillPerhaps(New made, One x) => made.Perhaps = x;
        public static One Often(int count, One x) { One y = x; for (int i = 0; i < count; i++) y = x; return y; }
        public static One First(One[] all) => all.First();
        public static One OfTwo((One A, int B) two) => two.A;
        public static One Checked(One x) => x ?? throw new InvalidOperationException();
        public static One Instead(One x) => x ?? new One(5);
        public static One? Found(object? x) => x is One y ? y : null;
        public static One? FoundAs(object? x) => x as One;
        public static One Cast(object? x) => (One)x!;

        // ---- questions ----
        public static int IsNull(One x) => x is null ? 1 : 0;
        public static int IsNullOr(One? x) => x is null ? 1 : 0;
        public static int NumberOf(One x) => x is null ? -1 : x.Number;
        public static int NumberOr(One? x) => x?.Number ?? -1;
        public static int SureIsNull(New made) => made.Sure is null ? 1 : 0;
        public static int PerhapsIsNull(New made) => made.Perhaps is null ? 1 : 0;
        public static int AnyNull(One[] all) { foreach (One x in all) if (x is null) return 1; return 0; }
        public static int CountNull(One[] all) => all.Count(static x => x is null);
        public static int AllThere(One[] all) => all.All(static x => x is not null) ? 1 : 0;
        public static int Ask(One x) => IsNull(Same(x));
        public static int IsKind(object? x) => x is One ? 1 : 0;
        public static int NullOrKind(object? x) => x is null ? 1 : x is One ? 2 : 3;
        public static int NumberOfKind(object? x) => x is One y ? y.Number : -1;
        public static int NumberByCast(object? x) => ((One)x!).Number;
        public static int Need(One x) { ArgumentNullException.ThrowIfNull(x); return 1; }

        // ---- whole methods ----
        // ---- one step further away: what a second method, a base class, a list of structs, a static field or a second round makes of it. Each group is refused for one reason of its own.
#nullable disable
        internal sealed class OneOfTwo(One a, One b, bool first)
        {
            public One A = a;
            public One B = b;
            public bool First = first;
            public One Chosen => First ? A : B;
            public One Other => First ? B : A;
        }
        /// <summary>Has everything, or nothing. C# does not say so, for it has no marks.</summary>
        internal sealed class Loose
        {
            public Derived Low;
            public Case In;
            public Keeps<int> Has;

            public static Loose Full() => new() { Low = new Derived(new One(5), 2), In = new Case(new Sheet(new One(5)), 1), Has = new Keeps<int>(5) };
        }
        internal sealed class WithBase(Derived low) { public Derived Low = low; public Base Lower => Low; }
#nullable restore
        internal sealed class ForABase(Base of) { public Base Of = of; public Base Value { get; set; } = of; }
        private static int BaseIsNull(Base x) => x is null ? 1 : 0;
        private static int HasIsNull(IHas<int> x) => x is null ? 1 : 0;

        // A base class.
        public static int DerivedAsBase(Loose loose) => BaseIsNull(loose.Low);
        public static int DerivedGivenBackAsBase(Loose loose) => AsBase(loose.Low) is null ? 1 : 0;
        public static int DerivedAsBaseByAProperty(Loose loose) => new WithBase(loose.Low).Lower is null ? 1 : 0;
        public static int DerivedOrAnother(bool flag, Loose loose) => BaseIsNull(flag ? new Derived(new One(5), 2) : loose.Low);
        public static int DerivedInAFieldForItsBase(Loose loose) { var x = new ForABase(new Base(new One(5))); x.Of = loose.Low; return x.Of is null ? 1 : 0; }
        public static int DerivedInAPropertyForItsBase(Loose loose) { var x = new ForABase(new Base(new One(5))); x.Value = loose.Low; return x.Value is null ? 1 : 0; }
        public static int DerivedGivenToAConstructor(Loose loose) => new ForABase(loose.Low).Of is null ? 1 : 0;
        public static int DerivedInAListOfItsBase(Loose loose) { var all = new List<Base> { loose.Low }; return all[0] is null ? 1 : 0; }
        public static int DerivedInATuple(Loose loose) { (Base A, int B) two = (loose.Low, 1); return two.A is null ? two.B : 0; }
        public static int DerivedInAStruct(Loose loose) => new Wrap<Base>(loose.Low).Field is null ? 1 : 0;
        public static int DerivedByOut(Loose loose) { Give(loose, out Base x); return x is null ? 1 : 0; }
        private static void Give(Loose loose, out Base x) => x = loose.Low;
        public static int AsAnInterface(Loose loose) => HasIsNull(loose.Has);

        // A method that calls itself with a struct.
        private static int DownSheet(Sheet x, int depth) => depth <= 0 ? (x.Item is null ? 1 : 0) : DownSheet(default, depth - 1);
        public static int SheetToItself(int depth) => DownSheet(new Sheet(new One(5)), depth & 3);
        private static int DownWith(Sheet x, Wrap<One> y, int depth) => depth <= 0 ? (x.Item is null ? 1 : 0) : DownWith(new Sheet(y.Field), y, depth - 1);
        public static int OldForItself(Old old, int depth) => DownWith(new Sheet(new One(5)), new Wrap<One>(old.Get()), depth & 3);
        private static int DownSame(Wrap<One> x, int depth) => depth <= 0 ? new Sheet(x.Field).Item is null ? 1 : 0 : DownSame(x, depth - 1);
        public static int OldInAStructForItself(Old old, int depth) => DownSame(new Wrap<One>(old.Get()), depth & 3);

        // A field of what another method makes.
        private static Sheet SheetFrom(Old old) => new(old.Get());
        private static Card CardFrom(Old old) => new(old.Get());
        private static Note NoteFrom(Old old) => new(old.Value, 3);
        private static Case CaseFrom(Old old) => new(new Sheet(old.Value), 3);
        private static New NewFrom(Old old) => new(old.Get());
        private static List<Sheet> SheetsFrom(Old old) => [new(old.Get())];
        private static Sheet NoSheet() => default;
        private static Sheet SheetWhen(bool flag, Old old) => flag ? new Sheet(new One(5)) : new Sheet(old.Get());
        public static int SheetOfAMethod(Old old) => SheetFrom(old).Item is null ? 1 : 0;
        public static int CardOfAMethod(Old old) => CardFrom(old).Item is null ? 1 : 0;
        public static int NoteOfAMethod(Old old) => NoteFrom(old).Item is null ? 1 : 0;
        public static int CaseOfAMethod(Old old) => CaseFrom(old).Inner.Item is null ? 1 : 0;
        public static int NewOfAMethod(Old old) => NewFrom(old).Sure is null ? 1 : 0;
        public static int SheetsOfAMethod(Old old) => SheetsFrom(old)[0].Item is null ? 1 : 0;
        public static int NoSheetOfAMethod() => NoSheet().Item is null ? 1 : 0;
        public static int SheetOfAMethodWhen(bool flag, Old old) => SheetWhen(flag, old).Item is null ? 1 : 0;

        // A write into an object, or into one that is in it.
        public static int AfterAWrite(Loose loose) { loose.In.Number = 3; return loose.In is null ? 1 : 0; }
        public static int AfterAWriteByAVariable(Loose loose) { Case x = loose.In; x.Number = 3; return x is null ? 1 : 0; }
        public static int AfterAWriteByAMethod(Loose loose) { Number(loose.In); return loose.In is null ? 1 : 0; }
        public static int AfterAWriteOnOneWay(bool flag, Loose loose) { if (flag) loose.In.Number = 3; return loose.In is null ? 1 : 0; }
        public static int AfterAWriteThatIsCaught(Loose loose) { try { loose.In.Number = 3; } catch (NullReferenceException) { } return loose.In is null ? 1 : 0; }
        public static int AfterAWriteBesideIt(Old old) { var y = new New(old.Get()); y.Perhaps = new One(3); return y.Sure is null ? 1 : 0; }
        public static int AfterAWriteOfAPart(Old old) { var y = new Case(new Sheet(old.Get()), 1); y.Number = 3; return y.Inner.Item is null ? 1 : 0; }

        // A static field.
        private static class NoneOfAPair { public static readonly One It = default(KeyValuePair<int, One?>).Value!; }
        private static One ValueOf(KeyValuePair<int, One?> pair) => pair.Value!;
        private static class OfAPairByAMethod { public static readonly One It = ValueOf(default); }
        private static class OfAWrap { public static readonly One It = default(Wrap<One?>).Get()!; }
        public static int StaticOfAPairByAMethod() => OfAPairByAMethod.It is null ? 1 : 0;
        public static int StaticOfAWrap() => OfAWrap.It is null ? 1 : 0;
        public static int StaticOfAPair() => NoneOfAPair.It is null ? 1 : 0;

        // One of two, each of them first.
        public static int OldUnless(bool flag, One x, Old old) { One y = flag ? x : old.Field; return y is null ? 1 : 0; }
        public static int OldWhen(bool flag, One x, Old old) { One y = flag ? old.Field : x; return y is null ? 1 : 0; }
        public static int OldUnlessByAMethod(bool flag, One x, Old old) => IsNull(flag ? x : old.Field);
        public static int OldIsReplaced(bool flag, Old old) { if (flag) old.Field = new One(5); return old.Field is null ? 1 : 0; }
        public static int OldIsReplacedUnless(bool flag, Old old) { if (!flag) old.Field = new One(5); return old.Field is null ? 1 : 0; }
        public static int ChosenByAProperty(bool flag, Old old) => new OneOfTwo(old.Get(), new One(5), flag).Chosen is null ? 1 : 0;
        public static int OtherByAProperty(bool flag, Old old) => new OneOfTwo(old.Get(), new One(5), flag).Other is null ? 1 : 0;

        // Structs in a list that is one list on every way.
        private static void PutSheet(List<Sheet> all, Old old) => all[0] = new Sheet(old.Get());
        public static int ElementOnOneWay(bool flag, Old old) { var all = new List<Sheet> { new(new One(5)) }; if (flag) all[0] = new Sheet(old.Get()); return all[0].Item is null ? 1 : 0; }
        public static int ElementOnTheOtherWay(bool flag, Old old) { var all = new List<Sheet> { new(old.Get()) }; if (flag) all[0] = new Sheet(new One(5)); return all[0].Item is null ? 1 : 0; }
        public static int ElementByAMethodOnOneWay(bool flag, Old old) { var all = new List<Sheet> { new(new One(5)) }; if (flag) PutSheet(all, old); return all[0].Item is null ? 1 : 0; }
        public static int ElementOfThreeWays(int which, Old old) { var all = new List<Sheet> { new(new One(5)) }; switch (which) { case 0: all[0] = new Sheet(new One(6)); break; case 1: PutSheet(all, old); all[0] = new Sheet(new One(7)); break; case 2: PutSheet(all, old); break; } return all[0].Item is null ? 1 : 0; }
        public static int ElementAfterALoop(Old old, int count) { var all = new List<Sheet> { new(new One(5)) }; for (int i = 0; i < count; i++) all[0] = new Sheet(old.Get()); return all[0].Item is null ? 1 : 0; }

        // The second round.
        public static int ElementOfTheRoundBefore(Old old, int count) { var all = new List<Sheet> { new(new One(5)) }; int found = 0; for (int i = 0; i < (count & 3); i++) { if (all[0].Item is null) found++; all[0] = new Sheet(old.Get()); } return found; }
        public static int ElementOfTheRoundBeforeByAMethod(Old old, int count) { var all = new List<Sheet> { new(new One(5)) }; int found = 0; for (int i = 0; i < (count & 3); i++) { if (all[0].Item is null) found++; PutSheet(all, old); } return found; }
        public static int ListOfTheRoundBefore(Old old, int count) { var all = new List<Sheet> { new(new One(5)) }; int found = 0; for (int i = 0; i < (count & 3); i++) { if (all[^1].Item is null) found++; all.Add(new Sheet(old.Get())); } return found; }

        public static int DefaultPair() { KeyValuePair<int, One?> pair = default; return pair.Value is null ? 1 : 0; }
        public static int DefaultWrap() { Wrap<One?> wrap = default; return wrap.Get() is null ? 1 : 0; }
        public static int NewOld() { var old = new Old(); return old.Get() is null ? 1 : 0; }
        public static int NewOldValue() { var old = new Old(); return old.Value is null ? 1 : 0; }
        public static int KeptNull() { var kept = new Kept<One?>(null); return kept.Value is null ? 1 : 0; }
        public static int InterfaceValue(IHas<One?> has) => has.Value is null ? 1 : 0;
        public static int InterfaceNumber(IHas<One?> has) => has.Value is null ? -1 : has.Value.Number;
        public static int SetFromOld(Old old) { var made = new New(new One(5)); made.Sure = old.Get(); return made.Sure is null ? 1 : 0; }
        public static int SetValueFromOld(Old old) { var made = new New(new One(5)) { SureValue = old.Value }; return made.SureValue is null ? 1 : 0; }
        public static int PerhapsFromOld(Old old) { var made = new New(new One(5)); made.PerhapsValue = old.Get(); return made.PerhapsValue is null ? 1 : 0; }
        public static int EitherOld(bool flag, Old a, Old b) { One x = flag ? a.Value : b.Value; return x is null ? 1 : 0; }
        public static int OldInALoop(Old old, byte count) { int found = 0; for (int i = 0; i < count; i++) if (old.Get() is null) found++; return found; }
        public static int LocalFunction(Old old) { return Asks(old.Value); static int Asks(One x) => x is null ? 1 : 0; }
        public static int Lambda(Old old) { return Apply(old.Value, static x => x is null ? 1 : 0); }
        private static int Apply(One x, Func<One, int> of) => of(x);
        public static int Itself(Old old, int depth) => Down(old.Get(), depth);
        private static int Down(One x, int depth) => depth <= 0 ? (x is null ? 1 : 0) : Down(x, depth - 1);
        public static int UsedThenAsked(Old old) { int number = old.Get().Number; return old.Get() is null ? -1 : number; }
        public static int Captured(Old old, int count) { One x = old.Get(); Func<int, bool> asks = i => i >= 0 && x is null; return asks(count) ? 1 : 0; }
        public static int CapturedInAnArray(Old old, int[] numbers) { One x = old.Value; return numbers.Count(i => i > 0 && x is null); }
        public static int InADictionary(Old old) { var all = new Dictionary<int, One> { [1] = old.Value }; return all[1] is null ? 1 : 0; }
        public static int NotInADictionary(int key) { var all = new Dictionary<int, One>(); return all.TryGetValue(key, out One? x) && x is null ? 1 : x is null ? 2 : 3; }
        public static int TriedInADictionary(Old old, int key) { var all = new Dictionary<int, One> { [1] = old.Get() }; return !all.TryGetValue(key, out One? x) ? 2 : x is null ? 1 : 0; }
        public static int InAList(Old old) { var all = new List<One> { old.Get() }; return all[0] is null ? 1 : 0; }
        public static int FoundInAList(Old old, int number) { var all = new List<One> { old.Value }; return all.Find(x => x is null || x.Number == number) is null ? 1 : 0; }
        public static int FirstOrDefaultOfNone() { One[] none = []; return none.FirstOrDefault() is null ? 1 : 0; }
        public static int SingleOfOld(Old old) { One[] one = [old.Value]; return one.SingleOrDefault() is null ? 1 : 0; }
        public static int SelectedOfOld(Old[] all) => all.Select(static o => o.Value).Count(static x => x is null);
        public static int WhereThere(Old[] all) => all.Where(static o => o.Get() is not null).Count();
        public static int GivenOut(Old old) { Give(old, out One x); return x is null ? 1 : 0; }
        private static void Give(Old old, out One x) => x = old.Value;
        public static int ByReference(Old old) { One x = new One(5); Put(old, ref x); return x is null ? 1 : 0; }
        private static void Put(Old old, ref One x) => x = old.Get();
        public static int ByIn(Old old) { One x = old.Get(); return AsksIn(in x); }
        private static int AsksIn(in One x) => x is null ? 1 : 0;
        public static int Pattern(Old old) => old.Value is { Number: > 3 } ? 1 : 0;
        public static int PatternOfNothing(Old old) => old.Get() is { } ? 1 : 0;
        public static int PatternOfAType(Old old) => old.Get() is One x ? x.Number : -1;
        public static int Switched(Old old) => old.Value switch { null => -1, { Number: 0 } => 0, _ => 1 };
        public static int IsOneWithNull(Old old) => ReferenceEquals(old.Value, null) ? 1 : 0;
        public static int EqualsStatic(Old old) => Equals(old.Get(), null) ? 1 : 0;
        public static int Compared(Old old) => EqualityComparer<One>.Default.Equals(old.Value, null) ? 1 : 0;
        public static int InGenericCode(Old old) => IsNothing(old.Value) ? 1 : 0;
        private static bool IsNothing<T>(T x) => x is null;
        public static int InGenericCodeOfAClass(Old old) => IsNoObject(old.Get()) ? 1 : 0;
        private static bool IsNoObject<T>(T? x) where T : class => x is null;
        public static int TakenApart(Old old) { (One x, int number) = (old.Value, 1); return x is null ? number : 0; }
        public static int FromTwo(Old old) { (One A, int B) two = Two(old); return two.A is null ? 1 : 0; }
        private static (One A, int B) Two(Old old) => (old.Get(), 2);
        public static int FromAStruct(Old old) => new Wrap<One>(old.Get()).Get() is null ? 1 : 0;
        public static int EqualKept(Old a, Old b) => new Kept<One>(a.Value) == new Kept<One>(b.Value) ? 1 : 0;
        public static int LastInALoop(Old[] all) { One x = new One(5); foreach (Old old in all) x = old.Value; return x is null ? 1 : 0; }
        public static int SetInALoop(Old old, int count) { var made = new New(new One(5)); for (int i = 0; i < count; i++) { if (made.Sure is null) return i; made.Sure = old.Value; } return -1; }
        public static int SetInALoopByFill(Old old, int count) { var made = new New(new One(5)); for (int i = 0; i < count; i++) { if (made.Sure is null) return i; Fill(made, old.Get()); } return -1; }
        public static int LostInAnotherWay(bool flag, Old old) { var made = new New(new One(5)); if (flag) made.SureValue = old.Value; return made.SureValue is null ? 1 : 0; }
        public static int AfterACatch(Old old) { One x = new One(5); try { x = old.Value; } catch (InvalidOperationException) { } return x is null ? 1 : 0; }
        public static int NewOldByAMethod() => MakeOld().Value is null ? 1 : 0;
        private static Old MakeOld() => new();
        public static int KeptByAMethod() => MakeKept().Value is null ? 1 : 0;
        private static Kept<One?> MakeKept() => new(null);
        public static int OrNullOfOld(bool flag, Old old) => WhenOld(flag, old) is null ? 1 : 0;
        private static One? WhenOld(bool flag, Old old) => flag ? old.Value : null;
        public static int OldBeforeNew(Old old) { One before = old.Field; old.Field = new One(5); return before is null ? 1 : 0; }
        public static int OldValueBeforeNew(Old old) { One before = old.Value; old.Value = new One(5); return before is null ? -1 : before.Number; }
        public static int OldBeforeNull(Old old) { One before = old.Field; old.Field = null!; return before is null ? 1 : 0; }
        public static int KeptBeforeNew(Holds<One?> holds) { One? before = holds.Value; holds.Value = new One(5); return before is null ? -1 : before.Number; }
        public static int SureBeforeNew(Old old) { var made = new New(old.Get()); One before = made.Sure; made.Sure = new One(5); return before is null ? 1 : 0; }
        public static int ElementBeforeNew(One[] all) { One before = all[0]; all[0] = new One(5); return before is null ? 1 : 0; }
        public static int KeptAfterItIsGivenAway(Old old) { One x = old.Get(); var all = new List<One> { x }; return x is null ? -1 : all.Count; }
        public static int OldOrOther(bool flag, Old old, One? other) => OrNull(flag ? old.Value : other) is null ? 1 : 0;
        public static int OtherUnlessOld(bool flag, Old old, One? other) { One? x = other; if (flag) x = old.Get(); return x is null ? -1 : x.Number; }
        public static int OldForNew(bool flag, Old old) { var made = new New(new One(5)); made.Perhaps = flag ? old.Value : null; return made.Perhaps is null ? 1 : 0; }
        // One call that is reached on two ways: one delegate gives a new object or null, and the other one what it takes out of another object.
        public static int ByTwoDelegates(bool flag, Holds<One?> holds)
        {
            int[]? beside;
            Func<bool, Holds<One?>, One?> gives;
            if (flag) { beside = null; gives = MadeBeside; }
            else { beside = [7]; gives = TakenOut; }
            One? x = gives(flag, holds);
            return (x is null ? 1 : 0) + (beside is null ? 0 : beside.Length);
        }

        public static int ByTwoDelegatesTheOtherWay(bool flag, Holds<One?> holds)
        {
            int[]? beside;
            Func<bool, Holds<One?>, One?> gives;
            if (flag) { beside = [7]; gives = TakenOut; }
            else { beside = null; gives = MadeBeside; }
            One? x = gives(!flag, holds);
            return (x is null ? 1 : 0) + (beside is null ? 0 : beside.Length);
        }

        public static int ByTwoDelegatesInALoop(Holds<One?> holds, int count)
        {
            for (int i = 0; i < count; i++)
            {
                int[]? beside;
                Func<bool, Holds<One?>, One?> gives;
                if (i == 0) { beside = null; gives = MadeBeside; }
                else { beside = [7]; gives = TakenOut; }
                One? x = gives(true, holds);
                if (x is null) return i + (beside is null ? 0 : beside.Length);
            }
            return -1;
        }

        public static int ByTwoDelegatesInALoopTheOtherWay(Holds<One?> holds, int count)
        {
            for (int i = 0; i < count; i++)
            {
                int[]? beside;
                Func<bool, Holds<One?>, One?> gives;
                if (i != 0) { beside = null; gives = MadeBeside; }
                else { beside = [7]; gives = TakenOut; }
                One? x = gives(true, holds);
                if (x is null) return i + (beside is null ? 0 : beside.Length);
            }
            return -1;
        }

        private static readonly One OfOld = new Old().Get();
        private static readonly One? Nothing = OrNull(null);
        private static readonly One Something = new One(5);
        public static int StaticOfOld() => OfOld is null ? 1 : 0;
        public static int StaticNothing() => Nothing is null ? 1 : 0;
        public static int StaticSomething() => Something is null ? 1 : 0;
        public static int ArrayOfOld(Old old) { One[] all = [old.Get()]; return all.Any(static x => x is null) ? 1 : 0; }
        public static int CopiedOrAsked(bool flag, Old old) => flag ? (old.Field with { }).Number : old.Field is null ? -1 : old.Field.Number;
        public static int CopiedOrAskedValue(bool flag, Old old) => flag ? (old.Value with { }).Number : old.Value is null ? -1 : old.Value.Number;
        public static int MadeOrAsked(bool flag, Old old) => flag ? new One(old.Value.Number).Number : IsNull(old.Value);
        public static int OfTheBase(Old old) => AsksBase(new Special(old.Value, 1).Below) ;
        private static int AsksBase(One x) => x is null ? 1 : 0;
        public sealed record Special(One Below, int More) { public One Same() => Below; }
        public static int FromSpecial(Old old) => new Special(old.Get(), 1).Same() is null ? 1 : 0;
        public static int WithAnother(Old old) => (new Special(new One(1), 1) with { Below = old.Value }).Below is null ? 1 : 0;
        public static int EqualsNull(Old old) => old.Value == null ? 1 : 0;
        public static int NullEquals(Old old) => null != old.Get() ? 1 : 0;
        public static int BothAreOne(Old a, Old b) => a.Value == b.Value ? 1 : 0;
    }

    internal static class OfAnObject
    {
#nullable disable
        internal sealed class Old { public Box Field; public Box Value { get; set; } public Box Get() => Field; }
#nullable restore
        internal sealed class New(Box sure)
        {
            public Box Sure = sure;
            public Box SureValue { get; set; } = sure;
            public Box GetSure() => Sure;
            public Box? Perhaps;
            public Box? PerhapsValue { get; set; }
            public Box? GetPerhaps() => Perhaps;
        }

        // C# says that the object in each of these is there.
        internal readonly struct Sheet(Box value) { public readonly Box Item = value; public Box Get() => Item; }
        internal readonly struct Folder(Sheet inner) { public readonly Sheet Inner = inner; public Box Get() => Inner.Item; }
        internal sealed class Card(Box value) { public readonly Box Item = value; public Box Get() => Item; }
        internal sealed class Drawer(Card inner) { public readonly Card Inner = inner; public Card Same() => Inner; }
        internal sealed class Case(Sheet inner, int number) { public Sheet Inner = inner; public int Number = number; }

        internal sealed record Note(Box Item, int Number);
        internal class Base(Box value) { public readonly Box Item = value; }
        internal sealed class Derived(Box value, int number) : Base(value) { public readonly int Number = number; }

        // ---- ways ----
        public static Sheet SameSheet(Sheet x) => x;
        public static Folder SameFolder(Folder x) => x;
        public static Card SameCard(Card x) => x;
        public static Drawer SameDrawer(Drawer x) => x;
        public static Sheet OfFolder(Folder x) => x.Inner;
        public static Card OfDrawer(Drawer x) => x.Inner;
        public static Sheet EitherSheet(bool flag, Sheet x, Sheet y) => flag ? x : y;
        public static Card EitherCard(bool flag, Card x, Card y) => flag ? x : y;
        public static Sheet OftenSheet(int count, Sheet x) { Sheet y = x; for (int i = 0; i < count; i++) y = SameSheet(x); return y; }
        public static Card OftenCard(int count, Card x) { Card y = x; for (int i = 0; i < count; i++) y = SameCard(x); return y; }
        public static Box? MadeBeside(bool flag, Holds<Box?> holds) => flag ? new Box() : null;
        public static Box? TakenOut(bool flag, Holds<Box?> holds) { Box? before = holds.Value; holds.Value = new Box(); return before; }
        public static Sheet FirstSheet(Sheet[] all) => all[0];
        public static Sheet OfTwoSheets((Sheet A, int B) two) => two.A;
        public static Note Renumbered(Note note) => note with { Number = 3 };
        public static Box OfNote(Note note) => note.Item;
        public static Box OfBase(Base x) => x.Item;
        public static Base AsBase(Derived x) => x;
        public static Box LastOf(int count, Box x) { Box y = new Box(); for (int i = 0; i < count; i++) y = x; return y; }
        public static Box Swapped(int count, Box x) { Box y = new Box(); for (int i = 0; i < count; i++) (x, y) = (y, x); return y; }
        public static Box LastInSheet(int count, Box x) { var y = new Sheet(new Box()); for (int i = 0; i < count; i++) y = new Sheet(x); return y.Item; }
        public static Box LastInCase(int count, Box x) { var y = new Case(new Sheet(new Box()), 1); for (int i = 0; i < count; i++) { y.Number = i; y.Inner = new Sheet(x); } return y.Inner.Item; }
        public static Box LastNote(int count, Box x) { var y = new Note(new Box(), 0); for (int i = 0; i < count; i++) y = y with { Item = x }; return y.Item; }
        public static Box EchoIn(Box x) => ReadIn(in x);
        public static Box EchoRef(Box x) => ReadRef(ref x);
        public static Box EchoOut(Box x) { ReadOut(x, out Box y); return y; }
        public static Box EchoPut(Box x) { Box y = new Box(); PutRef(ref y, x); return y; }
        public static Case InCase(Sheet x) => new(x, 1);
        public static void Number(Case made) => made.Number = 2;
        public static Box Same(Box x) => x;
        public static Box? OrNull(Box? x) => x;
        public static Box Made() => new Box();
        public static Box MadeUnless(bool flag, Box x) => flag ? x : new Box();
        public static Box MadeWhen(bool flag, Box x) => flag ? new Box() : x;
        public static Box? When(bool flag, Box x) => flag ? x : null;
        public static Box Either(bool flag, Box x, Box y) => flag ? x : y;
        public static New Make(Box x) => new(x);
        public static New MakePerhaps(Box x) => new(new Box()) { Perhaps = x };
        public static void Fill(New made, Box x) => made.Sure = x;
        public static void FillPerhaps(New made, Box x) => made.Perhaps = x;
        public static Box Often(int count, Box x) { Box y = x; for (int i = 0; i < count; i++) y = x; return y; }
        public static Box First(Box[] all) => all.First();
        public static Box OfTwo((Box A, int B) two) => two.A;
        public static Box Checked(Box x) => x ?? throw new InvalidOperationException();
        public static Box Instead(Box x) => x ?? new Box();
        public static Box? Found(object? x) => x is Box y ? y : null;
        public static Box? FoundAs(object? x) => x as Box;
        public static Box Cast(object? x) => (Box)x!;

        // ---- questions ----
        public static int IsNull(Box x) => x is null ? 1 : 0;
        public static int IsNullOr(Box? x) => x is null ? 1 : 0;
        public static int NumberOf(Box x) => x is null ? -1 : x.Number;
        public static int NumberOr(Box? x) => x?.Number ?? -1;
        public static int SureIsNull(New made) => made.Sure is null ? 1 : 0;
        public static int PerhapsIsNull(New made) => made.Perhaps is null ? 1 : 0;
        public static int AnyNull(Box[] all) { foreach (Box x in all) if (x is null) return 1; return 0; }
        public static int CountNull(Box[] all) => all.Count(static x => x is null);
        public static int AllThere(Box[] all) => all.All(static x => x is not null) ? 1 : 0;
        public static int Ask(Box x) => IsNull(Same(x));
        public static int IsKind(object? x) => x is Box ? 1 : 0;
        public static int NullOrKind(object? x) => x is null ? 1 : x is Box ? 2 : 3;
        public static int NumberOfKind(object? x) => x is Box y ? y.Number : -1;
        public static int NumberByCast(object? x) => ((Box)x!).Number;
        public static int Need(Box x) { ArgumentNullException.ThrowIfNull(x); return 1; }

        // ---- whole methods ----
        public static int AfterAWrite(Old old) { old.Field.Number = 3; return old.Field is null ? 1 : 0; }
        public static int AfterAWriteByAVariable(Old old) { Box x = old.Field; x.Number = 3; return x is null ? 1 : 0; }
        public static int AfterAWriteOnOneWay(bool flag, Old old) { if (flag) old.Field.Number = 3; return old.Field is null ? 1 : 0; }
        public static int AfterAWriteThatIsCaught(Old old) { try { old.Field.Number = 3; } catch (NullReferenceException) { } return old.Field is null ? 1 : 0; }
        public static int DefaultPair() { KeyValuePair<int, Box?> pair = default; return pair.Value is null ? 1 : 0; }
        public static int DefaultWrap() { Wrap<Box?> wrap = default; return wrap.Get() is null ? 1 : 0; }
        public static int NewOld() { var old = new Old(); return old.Get() is null ? 1 : 0; }
        public static int NewOldValue() { var old = new Old(); return old.Value is null ? 1 : 0; }
        public static int KeptNull() { var kept = new Kept<Box?>(null); return kept.Value is null ? 1 : 0; }
        public static int InterfaceValue(IHas<Box?> has) => has.Value is null ? 1 : 0;
        public static int InterfaceNumber(IHas<Box?> has) => has.Value is null ? -1 : has.Value.Number;
        public static int SetFromOld(Old old) { var made = new New(new Box()); made.Sure = old.Get(); return made.Sure is null ? 1 : 0; }
        public static int SetValueFromOld(Old old) { var made = new New(new Box()) { SureValue = old.Value }; return made.SureValue is null ? 1 : 0; }
        public static int PerhapsFromOld(Old old) { var made = new New(new Box()); made.PerhapsValue = old.Get(); return made.PerhapsValue is null ? 1 : 0; }
        public static int EitherOld(bool flag, Old a, Old b) { Box x = flag ? a.Value : b.Value; return x is null ? 1 : 0; }
        public static int OldInALoop(Old old, byte count) { int found = 0; for (int i = 0; i < count; i++) if (old.Get() is null) found++; return found; }
        public static int LocalFunction(Old old) { return Asks(old.Value); static int Asks(Box x) => x is null ? 1 : 0; }
        public static int Lambda(Old old) { return Apply(old.Value, static x => x is null ? 1 : 0); }
        private static int Apply(Box x, Func<Box, int> of) => of(x);
        public static int Itself(Old old, int depth) => Down(old.Get(), depth);
        private static int Down(Box x, int depth) => depth <= 0 ? (x is null ? 1 : 0) : Down(x, depth - 1);
        public static int UsedThenAsked(Old old) { int number = old.Get().Number; return old.Get() is null ? -1 : number; }
        public static int Captured(Old old, int count) { Box x = old.Get(); Func<int, bool> asks = i => i >= 0 && x is null; return asks(count) ? 1 : 0; }
        public static int CapturedInAnArray(Old old, int[] numbers) { Box x = old.Value; return numbers.Count(i => i > 0 && x is null); }
        public static int InADictionary(Old old) { var all = new Dictionary<int, Box> { [1] = old.Value }; return all[1] is null ? 1 : 0; }
        public static int NotInADictionary(int key) { var all = new Dictionary<int, Box>(); return all.TryGetValue(key, out Box? x) && x is null ? 1 : x is null ? 2 : 3; }
        public static int TriedInADictionary(Old old, int key) { var all = new Dictionary<int, Box> { [1] = old.Get() }; return !all.TryGetValue(key, out Box? x) ? 2 : x is null ? 1 : 0; }
        public static int InAList(Old old) { var all = new List<Box> { old.Get() }; return all[0] is null ? 1 : 0; }
        public static int FoundInAList(Old old, int number) { var all = new List<Box> { old.Value }; return all.Find(x => x is null || x.Number == number) is null ? 1 : 0; }
        public static int FirstOrDefaultOfNone() { Box[] none = []; return none.FirstOrDefault() is null ? 1 : 0; }
        public static int SingleOfOld(Old old) { Box[] one = [old.Value]; return one.SingleOrDefault() is null ? 1 : 0; }
        public static int SelectedOfOld(Old[] all) => all.Select(static o => o.Value).Count(static x => x is null);
        public static int WhereThere(Old[] all) => all.Where(static o => o.Get() is not null).Count();
        public static int GivenOut(Old old) { Give(old, out Box x); return x is null ? 1 : 0; }
        private static void Give(Old old, out Box x) => x = old.Value;
        public static int ByReference(Old old) { Box x = new Box(); Put(old, ref x); return x is null ? 1 : 0; }
        private static void Put(Old old, ref Box x) => x = old.Get();
        public static int ByIn(Old old) { Box x = old.Get(); return AsksIn(in x); }
        private static int AsksIn(in Box x) => x is null ? 1 : 0;
        public static int Pattern(Old old) => old.Value is { Number: > 3 } ? 1 : 0;
        public static int PatternOfNothing(Old old) => old.Get() is { } ? 1 : 0;
        public static int PatternOfAType(Old old) => old.Get() is Box x ? x.Number : -1;
        public static int Switched(Old old) => old.Value switch { null => -1, { Number: 0 } => 0, _ => 1 };
        public static int IsOneWithNull(Old old) => ReferenceEquals(old.Value, null) ? 1 : 0;
        public static int EqualsStatic(Old old) => Equals(old.Get(), null) ? 1 : 0;
        public static int Compared(Old old) => EqualityComparer<Box>.Default.Equals(old.Value, null) ? 1 : 0;
        public static int InGenericCode(Old old) => IsNothing(old.Value) ? 1 : 0;
        private static bool IsNothing<T>(T x) => x is null;
        public static int InGenericCodeOfAClass(Old old) => IsNoObject(old.Get()) ? 1 : 0;
        private static bool IsNoObject<T>(T? x) where T : class => x is null;
        public static int TakenApart(Old old) { (Box x, int number) = (old.Value, 1); return x is null ? number : 0; }
        public static int FromTwo(Old old) { (Box A, int B) two = Two(old); return two.A is null ? 1 : 0; }
        private static (Box A, int B) Two(Old old) => (old.Get(), 2);
        public static int FromAStruct(Old old) => new Wrap<Box>(old.Get()).Get() is null ? 1 : 0;
        public static int EqualKept(Old a, Old b) => new Kept<Box>(a.Value) == new Kept<Box>(b.Value) ? 1 : 0;
        public static int LastInALoop(Old[] all) { Box x = new Box(); foreach (Old old in all) x = old.Value; return x is null ? 1 : 0; }
        public static int SetInALoop(Old old, int count) { var made = new New(new Box()); for (int i = 0; i < count; i++) { if (made.Sure is null) return i; made.Sure = old.Value; } return -1; }
        public static int SetInALoopByFill(Old old, int count) { var made = new New(new Box()); for (int i = 0; i < count; i++) { if (made.Sure is null) return i; Fill(made, old.Get()); } return -1; }
        public static int LostInAnotherWay(bool flag, Old old) { var made = new New(new Box()); if (flag) made.SureValue = old.Value; return made.SureValue is null ? 1 : 0; }
        public static int AfterACatch(Old old) { Box x = new Box(); try { x = old.Value; } catch (InvalidOperationException) { } return x is null ? 1 : 0; }
        public static int NewOldByAMethod() => MakeOld().Value is null ? 1 : 0;
        private static Old MakeOld() => new();
        public static int KeptByAMethod() => MakeKept().Value is null ? 1 : 0;
        private static Kept<Box?> MakeKept() => new(null);
        public static int OrNullOfOld(bool flag, Old old) => WhenOld(flag, old) is null ? 1 : 0;
        private static Box? WhenOld(bool flag, Old old) => flag ? old.Value : null;
        public static int OldBeforeNew(Old old) { Box before = old.Field; old.Field = new Box(); return before is null ? 1 : 0; }
        public static int OldValueBeforeNew(Old old) { Box before = old.Value; old.Value = new Box(); return before is null ? -1 : before.Number; }
        public static int OldBeforeNull(Old old) { Box before = old.Field; old.Field = null!; return before is null ? 1 : 0; }
        public static int KeptBeforeNew(Holds<Box?> holds) { Box? before = holds.Value; holds.Value = new Box(); return before is null ? -1 : before.Number; }
        public static int SureBeforeNew(Old old) { var made = new New(old.Get()); Box before = made.Sure; made.Sure = new Box(); return before is null ? 1 : 0; }
        public static int ElementBeforeNew(Box[] all) { Box before = all[0]; all[0] = new Box(); return before is null ? 1 : 0; }
        public static int KeptAfterItIsGivenAway(Old old) { Box x = old.Get(); var all = new List<Box> { x }; return x is null ? -1 : all.Count; }
        public static int OldOrOther(bool flag, Old old, Box? other) => OrNull(flag ? old.Value : other) is null ? 1 : 0;
        public static int OtherUnlessOld(bool flag, Old old, Box? other) { Box? x = other; if (flag) x = old.Get(); return x is null ? -1 : x.Number; }
        public static int OldForNew(bool flag, Old old) { var made = new New(new Box()); made.Perhaps = flag ? old.Value : null; return made.Perhaps is null ? 1 : 0; }
        // One call that is reached on two ways: one delegate gives a new object or null, and the other one what it takes out of another object.
        public static int ByTwoDelegates(bool flag, Holds<Box?> holds)
        {
            int[]? beside;
            Func<bool, Holds<Box?>, Box?> gives;
            if (flag) { beside = null; gives = MadeBeside; }
            else { beside = [7]; gives = TakenOut; }
            Box? x = gives(flag, holds);
            return (x is null ? 1 : 0) + (beside is null ? 0 : beside.Length);
        }

        public static int ByTwoDelegatesTheOtherWay(bool flag, Holds<Box?> holds)
        {
            int[]? beside;
            Func<bool, Holds<Box?>, Box?> gives;
            if (flag) { beside = [7]; gives = TakenOut; }
            else { beside = null; gives = MadeBeside; }
            Box? x = gives(!flag, holds);
            return (x is null ? 1 : 0) + (beside is null ? 0 : beside.Length);
        }

        public static int ByTwoDelegatesInALoop(Holds<Box?> holds, int count)
        {
            for (int i = 0; i < count; i++)
            {
                int[]? beside;
                Func<bool, Holds<Box?>, Box?> gives;
                if (i == 0) { beside = null; gives = MadeBeside; }
                else { beside = [7]; gives = TakenOut; }
                Box? x = gives(true, holds);
                if (x is null) return i + (beside is null ? 0 : beside.Length);
            }
            return -1;
        }

        public static int ByTwoDelegatesInALoopTheOtherWay(Holds<Box?> holds, int count)
        {
            for (int i = 0; i < count; i++)
            {
                int[]? beside;
                Func<bool, Holds<Box?>, Box?> gives;
                if (i != 0) { beside = null; gives = MadeBeside; }
                else { beside = [7]; gives = TakenOut; }
                Box? x = gives(true, holds);
                if (x is null) return i + (beside is null ? 0 : beside.Length);
            }
            return -1;
        }

        private static readonly Box OfOld = new Old().Get();
        private static readonly Box? Nothing = OrNull(null);
        private static readonly Box Something = new Box();
        public static int StaticOfOld() => OfOld is null ? 1 : 0;
        public static int StaticNothing() => Nothing is null ? 1 : 0;
        public static int StaticSomething() => Something is null ? 1 : 0;
        public static int ArrayOfOld(Old old) { Box[] all = [old.Get()]; return all.Any(static x => x is null) ? 1 : 0; }
    }

    internal static class OfAnArray
    {
#nullable disable
        internal sealed class Old { public int[] Field; public int[] Value { get; set; } public int[] Get() => Field; }
#nullable restore
        internal sealed class New(int[] sure)
        {
            public int[] Sure = sure;
            public int[] SureValue { get; set; } = sure;
            public int[] GetSure() => Sure;
            public int[]? Perhaps;
            public int[]? PerhapsValue { get; set; }
            public int[]? GetPerhaps() => Perhaps;
        }

        // C# says that the object in each of these is there.
        internal readonly struct Sheet(int[] value) { public readonly int[] Item = value; public int[] Get() => Item; }
        internal readonly struct Folder(Sheet inner) { public readonly Sheet Inner = inner; public int[] Get() => Inner.Item; }
        internal sealed class Card(int[] value) { public readonly int[] Item = value; public int[] Get() => Item; }
        internal sealed class Drawer(Card inner) { public readonly Card Inner = inner; public Card Same() => Inner; }
        internal sealed class Case(Sheet inner, int number) { public Sheet Inner = inner; public int Number = number; }

        internal sealed record Note(int[] Item, int Number);
        internal class Base(int[] value) { public readonly int[] Item = value; }
        internal sealed class Derived(int[] value, int number) : Base(value) { public readonly int Number = number; }

        // ---- ways ----
        public static Sheet SameSheet(Sheet x) => x;
        public static Folder SameFolder(Folder x) => x;
        public static Card SameCard(Card x) => x;
        public static Drawer SameDrawer(Drawer x) => x;
        public static Sheet OfFolder(Folder x) => x.Inner;
        public static Card OfDrawer(Drawer x) => x.Inner;
        public static Sheet EitherSheet(bool flag, Sheet x, Sheet y) => flag ? x : y;
        public static Card EitherCard(bool flag, Card x, Card y) => flag ? x : y;
        public static Sheet OftenSheet(int count, Sheet x) { Sheet y = x; for (int i = 0; i < count; i++) y = SameSheet(x); return y; }
        public static Card OftenCard(int count, Card x) { Card y = x; for (int i = 0; i < count; i++) y = SameCard(x); return y; }
        public static int[]? MadeBeside(bool flag, Holds<int[]?> holds) => flag ? [5] : null;
        public static int[]? TakenOut(bool flag, Holds<int[]?> holds) { int[]? before = holds.Value; holds.Value = [5]; return before; }
        public static Sheet FirstSheet(Sheet[] all) => all[0];
        public static Sheet OfTwoSheets((Sheet A, int B) two) => two.A;
        public static Note Renumbered(Note note) => note with { Number = 3 };
        public static int[] OfNote(Note note) => note.Item;
        public static int[] OfBase(Base x) => x.Item;
        public static Base AsBase(Derived x) => x;
        public static int[] LastOf(int count, int[] x) { int[] y = [5]; for (int i = 0; i < count; i++) y = x; return y; }
        public static int[] Swapped(int count, int[] x) { int[] y = [5]; for (int i = 0; i < count; i++) (x, y) = (y, x); return y; }
        public static int[] LastInSheet(int count, int[] x) { var y = new Sheet([5]); for (int i = 0; i < count; i++) y = new Sheet(x); return y.Item; }
        public static int[] LastInCase(int count, int[] x) { var y = new Case(new Sheet([5]), 1); for (int i = 0; i < count; i++) { y.Number = i; y.Inner = new Sheet(x); } return y.Inner.Item; }
        public static int[] LastNote(int count, int[] x) { var y = new Note([5], 0); for (int i = 0; i < count; i++) y = y with { Item = x }; return y.Item; }
        public static int[] EchoIn(int[] x) => ReadIn(in x);
        public static int[] EchoRef(int[] x) => ReadRef(ref x);
        public static int[] EchoOut(int[] x) { ReadOut(x, out int[] y); return y; }
        public static int[] EchoPut(int[] x) { int[] y = [5]; PutRef(ref y, x); return y; }
        public static Case InCase(Sheet x) => new(x, 1);
        public static void Number(Case made) => made.Number = 2;
        public static int[] Same(int[] x) => x;
        public static int[]? OrNull(int[]? x) => x;
        public static int[] Made() => [5];
        public static int[] MadeUnless(bool flag, int[] x) => flag ? x : [5];
        public static int[] MadeWhen(bool flag, int[] x) => flag ? [5] : x;
        public static int[]? When(bool flag, int[] x) => flag ? x : null;
        public static int[] Either(bool flag, int[] x, int[] y) => flag ? x : y;
        public static New Make(int[] x) => new(x);
        public static New MakePerhaps(int[] x) => new([5]) { Perhaps = x };
        public static void Fill(New made, int[] x) => made.Sure = x;
        public static void FillPerhaps(New made, int[] x) => made.Perhaps = x;
        public static int[] Often(int count, int[] x) { int[] y = x; for (int i = 0; i < count; i++) y = x; return y; }
        public static int[] First(int[][] all) => all.First();
        public static int[] OfTwo((int[] A, int B) two) => two.A;
        public static int[] Checked(int[] x) => x ?? throw new InvalidOperationException();
        public static int[] Instead(int[] x) => x ?? [5];
        public static int[]? Found(object? x) => x is int[] y ? y : null;
        public static int[]? FoundAs(object? x) => x as int[];
        public static int[] Cast(object? x) => (int[])x!;

        // ---- questions ----
        public static int IsNull(int[] x) => x is null ? 1 : 0;
        public static int IsNullOr(int[]? x) => x is null ? 1 : 0;
        public static int NumberOf(int[] x) => x is null ? -1 : x.Length;
        public static int NumberOr(int[]? x) => x?.Length ?? -1;
        public static int SureIsNull(New made) => made.Sure is null ? 1 : 0;
        public static int PerhapsIsNull(New made) => made.Perhaps is null ? 1 : 0;
        public static int AnyNull(int[][] all) { foreach (int[] x in all) if (x is null) return 1; return 0; }
        public static int CountNull(int[][] all) => all.Count(static x => x is null);
        public static int AllThere(int[][] all) => all.All(static x => x is not null) ? 1 : 0;
        public static int Ask(int[] x) => IsNull(Same(x));
        public static int IsKind(object? x) => x is int[] ? 1 : 0;
        public static int NullOrKind(object? x) => x is null ? 1 : x is int[] ? 2 : 3;
        public static int NumberOfKind(object? x) => x is int[] y ? y.Length : -1;
        public static int NumberByCast(object? x) => ((int[])x!).Length;
        public static int Need(int[] x) { ArgumentNullException.ThrowIfNull(x); return 1; }

        // ---- whole methods ----
        public static int OldIsReplaced(bool flag, Old old) { if (flag) old.Field = new int[1]; return old.Field is null ? 1 : 0; }
        public static int OldIsReplacedUnless(bool flag, Old old) { if (!flag) old.Field = new int[1]; return old.Field is null ? 1 : 0; }
        public static int HeldIsReplaced(bool flag, Holds<int[]?> holds) { if (flag) holds.Value = new int[1]; return holds.Value is null ? 1 : 0; }
        public static int HeldIsReplacedUnless(bool flag, Holds<int[]?> holds) { if (!flag) holds.Value = new int[1]; return holds.Value is null ? 1 : 0; }
        public static int HeldLater(int count, Holds<int[]?> holds) { int found = 0; for (int i = 0; i < (count & 3); i++) { if (holds.Value is null) found++; holds.Value = new int[1]; } return found; }
        public static int DefaultPair() { KeyValuePair<int, int[]?> pair = default; return pair.Value is null ? 1 : 0; }
        public static int DefaultWrap() { Wrap<int[]?> wrap = default; return wrap.Get() is null ? 1 : 0; }
        public static int NewOld() { var old = new Old(); return old.Get() is null ? 1 : 0; }
        public static int NewOldValue() { var old = new Old(); return old.Value is null ? 1 : 0; }
        public static int KeptNull() { var kept = new Kept<int[]?>(null); return kept.Value is null ? 1 : 0; }
        public static int InterfaceValue(IHas<int[]?> has) => has.Value is null ? 1 : 0;
        public static int InterfaceNumber(IHas<int[]?> has) => has.Value is null ? -1 : has.Value.Length;
        public static int SetFromOld(Old old) { var made = new New([5]); made.Sure = old.Get(); return made.Sure is null ? 1 : 0; }
        public static int SetValueFromOld(Old old) { var made = new New([5]) { SureValue = old.Value }; return made.SureValue is null ? 1 : 0; }
        public static int PerhapsFromOld(Old old) { var made = new New([5]); made.PerhapsValue = old.Get(); return made.PerhapsValue is null ? 1 : 0; }
        public static int EitherOld(bool flag, Old a, Old b) { int[] x = flag ? a.Value : b.Value; return x is null ? 1 : 0; }
        public static int OldInALoop(Old old, byte count) { int found = 0; for (int i = 0; i < count; i++) if (old.Get() is null) found++; return found; }
        public static int LocalFunction(Old old) { return Asks(old.Value); static int Asks(int[] x) => x is null ? 1 : 0; }
        public static int Lambda(Old old) { return Apply(old.Value, static x => x is null ? 1 : 0); }
        private static int Apply(int[] x, Func<int[], int> of) => of(x);
        public static int Itself(Old old, int depth) => Down(old.Get(), depth);
        private static int Down(int[] x, int depth) => depth <= 0 ? (x is null ? 1 : 0) : Down(x, depth - 1);
        public static int UsedThenAsked(Old old) { int number = old.Get().Length; return old.Get() is null ? -1 : number; }
        public static int Captured(Old old, int count) { int[] x = old.Get(); Func<int, bool> asks = i => i >= 0 && x is null; return asks(count) ? 1 : 0; }
        public static int CapturedInAnArray(Old old, int[] numbers) { int[] x = old.Value; return numbers.Count(i => i > 0 && x is null); }
        public static int InADictionary(Old old) { var all = new Dictionary<int, int[]> { [1] = old.Value }; return all[1] is null ? 1 : 0; }
        public static int NotInADictionary(int key) { var all = new Dictionary<int, int[]>(); return all.TryGetValue(key, out int[]? x) && x is null ? 1 : x is null ? 2 : 3; }
        public static int TriedInADictionary(Old old, int key) { var all = new Dictionary<int, int[]> { [1] = old.Get() }; return !all.TryGetValue(key, out int[]? x) ? 2 : x is null ? 1 : 0; }
        public static int InAList(Old old) { var all = new List<int[]> { old.Get() }; return all[0] is null ? 1 : 0; }
        public static int FoundInAList(Old old, int number) { var all = new List<int[]> { old.Value }; return all.Find(x => x is null || x.Length == number) is null ? 1 : 0; }
        public static int FirstOrDefaultOfNone() { int[][] none = []; return none.FirstOrDefault() is null ? 1 : 0; }
        public static int SingleOfOld(Old old) { int[][] one = [old.Value]; return one.SingleOrDefault() is null ? 1 : 0; }
        public static int SelectedOfOld(Old[] all) => all.Select(static o => o.Value).Count(static x => x is null);
        public static int WhereThere(Old[] all) => all.Where(static o => o.Get() is not null).Count();
        public static int GivenOut(Old old) { Give(old, out int[] x); return x is null ? 1 : 0; }
        private static void Give(Old old, out int[] x) => x = old.Value;
        public static int ByReference(Old old) { int[] x = [5]; Put(old, ref x); return x is null ? 1 : 0; }
        private static void Put(Old old, ref int[] x) => x = old.Get();
        public static int ByIn(Old old) { int[] x = old.Get(); return AsksIn(in x); }
        private static int AsksIn(in int[] x) => x is null ? 1 : 0;
        public static int Pattern(Old old) => old.Value is { Length: > 3 } ? 1 : 0;
        public static int PatternOfNothing(Old old) => old.Get() is { } ? 1 : 0;
        public static int PatternOfAType(Old old) => old.Get() is int[] x ? x.Length : -1;
        public static int Switched(Old old) => old.Value switch { null => -1, { Length: 0 } => 0, _ => 1 };
        public static int IsOneWithNull(Old old) => ReferenceEquals(old.Value, null) ? 1 : 0;
        public static int EqualsStatic(Old old) => Equals(old.Get(), null) ? 1 : 0;
        public static int Compared(Old old) => EqualityComparer<int[]>.Default.Equals(old.Value, null) ? 1 : 0;
        public static int InGenericCode(Old old) => IsNothing(old.Value) ? 1 : 0;
        private static bool IsNothing<T>(T x) => x is null;
        public static int InGenericCodeOfAClass(Old old) => IsNoObject(old.Get()) ? 1 : 0;
        private static bool IsNoObject<T>(T? x) where T : class => x is null;
        public static int TakenApart(Old old) { (int[] x, int number) = (old.Value, 1); return x is null ? number : 0; }
        public static int FromTwo(Old old) { (int[] A, int B) two = Two(old); return two.A is null ? 1 : 0; }
        private static (int[] A, int B) Two(Old old) => (old.Get(), 2);
        public static int FromAStruct(Old old) => new Wrap<int[]>(old.Get()).Get() is null ? 1 : 0;
        public static int EqualKept(Old a, Old b) => new Kept<int[]>(a.Value) == new Kept<int[]>(b.Value) ? 1 : 0;
        public static int LastInALoop(Old[] all) { int[] x = [5]; foreach (Old old in all) x = old.Value; return x is null ? 1 : 0; }
        public static int SetInALoop(Old old, int count) { var made = new New([5]); for (int i = 0; i < count; i++) { if (made.Sure is null) return i; made.Sure = old.Value; } return -1; }
        public static int SetInALoopByFill(Old old, int count) { var made = new New([5]); for (int i = 0; i < count; i++) { if (made.Sure is null) return i; Fill(made, old.Get()); } return -1; }
        public static int LostInAnotherWay(bool flag, Old old) { var made = new New([5]); if (flag) made.SureValue = old.Value; return made.SureValue is null ? 1 : 0; }
        public static int AfterACatch(Old old) { int[] x = [5]; try { x = old.Value; } catch (InvalidOperationException) { } return x is null ? 1 : 0; }
        public static int NewOldByAMethod() => MakeOld().Value is null ? 1 : 0;
        private static Old MakeOld() => new();
        public static int KeptByAMethod() => MakeKept().Value is null ? 1 : 0;
        private static Kept<int[]?> MakeKept() => new(null);
        public static int OrNullOfOld(bool flag, Old old) => WhenOld(flag, old) is null ? 1 : 0;
        private static int[]? WhenOld(bool flag, Old old) => flag ? old.Value : null;
        public static int OldBeforeNew(Old old) { int[] before = old.Field; old.Field = [5]; return before is null ? 1 : 0; }
        public static int OldValueBeforeNew(Old old) { int[] before = old.Value; old.Value = [5]; return before is null ? -1 : before.Length; }
        public static int OldBeforeNull(Old old) { int[] before = old.Field; old.Field = null!; return before is null ? 1 : 0; }
        public static int KeptBeforeNew(Holds<int[]?> holds) { int[]? before = holds.Value; holds.Value = [5]; return before is null ? -1 : before.Length; }
        public static int SureBeforeNew(Old old) { var made = new New(old.Get()); int[] before = made.Sure; made.Sure = [5]; return before is null ? 1 : 0; }
        public static int ElementBeforeNew(int[][] all) { int[] before = all[0]; all[0] = [5]; return before is null ? 1 : 0; }
        public static int KeptAfterItIsGivenAway(Old old) { int[] x = old.Get(); var all = new List<int[]> { x }; return x is null ? -1 : all.Count; }
        public static int OldOrOther(bool flag, Old old, int[]? other) => OrNull(flag ? old.Value : other) is null ? 1 : 0;
        public static int OtherUnlessOld(bool flag, Old old, int[]? other) { int[]? x = other; if (flag) x = old.Get(); return x is null ? -1 : x.Length; }
        public static int OldForNew(bool flag, Old old) { var made = new New([5]); made.Perhaps = flag ? old.Value : null; return made.Perhaps is null ? 1 : 0; }
        // One call that is reached on two ways: one delegate gives a new object or null, and the other one what it takes out of another object.
        public static int ByTwoDelegates(bool flag, Holds<int[]?> holds)
        {
            int[]? beside;
            Func<bool, Holds<int[]?>, int[]?> gives;
            if (flag) { beside = null; gives = MadeBeside; }
            else { beside = [7]; gives = TakenOut; }
            int[]? x = gives(flag, holds);
            return (x is null ? 1 : 0) + (beside is null ? 0 : beside.Length);
        }

        public static int ByTwoDelegatesTheOtherWay(bool flag, Holds<int[]?> holds)
        {
            int[]? beside;
            Func<bool, Holds<int[]?>, int[]?> gives;
            if (flag) { beside = [7]; gives = TakenOut; }
            else { beside = null; gives = MadeBeside; }
            int[]? x = gives(!flag, holds);
            return (x is null ? 1 : 0) + (beside is null ? 0 : beside.Length);
        }

        public static int ByTwoDelegatesInALoop(Holds<int[]?> holds, int count)
        {
            for (int i = 0; i < count; i++)
            {
                int[]? beside;
                Func<bool, Holds<int[]?>, int[]?> gives;
                if (i == 0) { beside = null; gives = MadeBeside; }
                else { beside = [7]; gives = TakenOut; }
                int[]? x = gives(true, holds);
                if (x is null) return i + (beside is null ? 0 : beside.Length);
            }
            return -1;
        }

        public static int ByTwoDelegatesInALoopTheOtherWay(Holds<int[]?> holds, int count)
        {
            for (int i = 0; i < count; i++)
            {
                int[]? beside;
                Func<bool, Holds<int[]?>, int[]?> gives;
                if (i != 0) { beside = null; gives = MadeBeside; }
                else { beside = [7]; gives = TakenOut; }
                int[]? x = gives(true, holds);
                if (x is null) return i + (beside is null ? 0 : beside.Length);
            }
            return -1;
        }

        private static readonly int[] OfOld = new Old().Get();
        private static readonly int[]? Nothing = OrNull(null);
        private static readonly int[] Something = [5];
        public static int StaticOfOld() => OfOld is null ? 1 : 0;
        public static int StaticNothing() => Nothing is null ? 1 : 0;
        public static int StaticSomething() => Something is null ? 1 : 0;
        public static int ArrayOfOld(Old old) { int[][] all = [old.Get()]; return all.Any(static x => x is null) ? 1 : 0; }
    }
}
