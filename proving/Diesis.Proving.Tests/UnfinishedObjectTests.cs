// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Reflection.Emit;
using System.Runtime.Loader;
using Diesis.Cli;
using Xunit;

namespace Diesis.Proving.Tests;

internal static class UnfinishedExtensions
{
    extension(Unfinished.Below one) { public Unfinished.Shelf Extra { set => value.Item = Unfinished.Between.Of(one); } }
}

/// <summary>Objects that somebody has while their constructor or an <c>init</c> setter still writes <c>readonly</c> fields.</summary>
internal static class Unfinished
{
    internal sealed class Held
    {
        private readonly int[] _items = new int[2];
        private readonly Number _number = new(4);
        public int Seen;
        public int Size { get => _items.Length; init => _items = new int[value & 7]; }
        public Number Other { get => _number; init => _number = new Number(value.X); }
        public int[] Items { get => _items; init => _items = value; }
        public int Length { get => Seen; init { int[] old = _items; Size = 3; Seen = (old.Length * 10) + _items.Length; } }
        public int Written { get => Seen; init { int[] old = _items; Size = 3; old[0] = value; Seen = _items[0]; } }
        public int InAnObject { get => Seen; init { Number old = _number; Other = new Number(value); Seen = old.X; } }
        public int ByItself { get => Seen; init { int[] old = _items; _items = new int[3]; old[0] = value; Seen = (old[0] * 10) + _items.Length; } }
        public int ByAPlainProperty { get => Seen; init { int[] old = _items; Items = new int[3]; old[0] = value; Seen = (old[0] * 10) + _items.Length; } }
        public int AfterTheCall { get => Seen; init { Size = 3; int[] now = _items; now[0] = value; Seen = _items[0]; } }
        public int WithACount { get => Seen; init { int[] old = _items; Count(); old[0] = value; Seen += _items[0]; } }
        private void Count() => Seen++;
    }

    internal class Low { protected readonly int[] _items = new int[2]; public int Seen; public virtual int Size { get => _items.Length; init => _items = new int[value & 7]; } }
    internal sealed class High : Low { public override int Size { get => Seen; init { int[] old = _items; base.Size = value; Seen = (old.Length * 10) + _items.Length; } } }
    internal class Under { protected readonly int[] _items = new int[2]; public int Size { get => _items.Length; init => _items = new int[value & 7]; } }
    internal sealed class Over : Under { public int Seen; public int Length { get => Seen; init { int[] old = _items; Size = value; Seen = (old.Length * 10) + _items.Length; } } }
    internal sealed class Of<T> { private readonly T[] _items = new T[2]; public int Seen; public int Size { get => _items.Length; init => _items = new T[value & 7]; } public int Length { get => Seen; init { T[] old = _items; Size = 3; Seen = (old.Length * 10) + _items.Length; } } }
    internal sealed class Number(int x) { public int X = x; }

    internal sealed class Place { public Early Item = new(); public Base Lower = new(); public int Count; }

    internal sealed class Early
    {
        private readonly int _a;
        public readonly int Seen;
        public Early() { }
        public Early(Place p, int n) { Register(p); _a = n; }
        public Early(int n) { Early me = Self(); _a = n; Seen = me._a; }
        public Early(int n, bool isOwn) { Early me = isOwn ? Self() : new Early(); _a = n; Seen = me._a; }
        public Early(Place p, short n) { RegisterInACall(p); _a = n; }
        public Early(Place p, long n) { (Early me, int two) = Two(p); _a = (int)n; Seen = me._a + two; }
        public Early(byte n) { _a = n; Seen = Twice() + Another(n).X; }
        public Early(Place p, byte n) { _a = n; Count(p); }
        public Early(Number number, byte n) { _a = n; Add(number); }
        public int A { get => _a; init => _a = value; }
        public Place Told { get => new(); init { Register(value); _a = 7; } }
        public int Given { get => Seen; init { Early me = Self(); _a = value; Seen = me._a; } }
        private void Register(Place p) => p.Item = this;
        private void RegisterInACall(Place p) => Register(p);
        private Early Self() => this;
        private (Early Me, int Two) Two(Place p) => (this, p.Count);
        private int Twice() => 2 * _a;
        private Number Another(int n) => new(n + _a);
        private void Count(Place p) => p.Count += _a;
        private void Add(Number number) => number.X += _a;
    }

    internal class Base { public readonly int B; public Base() { } public Base(Place p, int n) { Tell(p); B = n; } private void Tell(Place p) => p.Lower = this; }
    internal sealed class Derived(Place p, int n) : Base(p, n) { public readonly int D = n; }

    /// <summary>No field of it can be written after it is made, so it is a value in a model. The class below has one that can, and hands itself to these methods.</summary>
    internal class Still
    {
        public readonly int X;
        public int Set { get => X; init => X = value; }
        protected void Put(Shelf shelf) => shelf.Item = this;
        protected void PutPerhaps(Shelf shelf, bool isThere) => shelf.Perhaps = isThere ? this : null;
        protected void AddTo(Shelf shelf) => shelf.Rows.Add(this);
        protected Still Self() => this;
        protected Still? SelfPerhaps(bool isThere) => isThere ? this : null;
        protected (Still Me, int One) SelfAndOne() => (this, 1);
        protected int Read() => X;
    }

    internal sealed class Shelf { public Still Item = new(); public Still? Perhaps; public List<Still> Rows = []; }

    internal sealed class Moving : Still
    {
        public int Y;
        public Moving() { }
        public Moving(Shelf shelf, int n) { Put(shelf); Set = n; Y = n; }
        public Moving(Shelf shelf, short n) { PutPerhaps(shelf, true); Set = n; Y = n; }
        public Moving(Shelf shelf, byte n) { AddTo(shelf); Set = n; Y = n; }
        public Moving(int n) { Still me = Self(); Set = n; Y = me.X; }
        public Moving(int n, bool isThere) { Still? me = SelfPerhaps(isThere); Set = n; Y = me is null ? 0 : me.X; }
        public Moving(short n) { (Still me, int one) = SelfAndOne(); Set = n; Y = me.X + one; }
        public Moving(ushort n) { int before = Read(); Set = n; Y = (before * 10) + Read(); }
        public Moving(ulong n) { Func<int> later = () => X; Set = (int)n; Y = later(); }
        public Shelf In { init { Put(value); Set = 7; } }
        public Shelf PutIn { set => Put(value); }
    }

    /// <summary>It has a field that can be written, so whoever calls its methods has a place. What they call has a value.</summary>
    internal class Between : Still
    {
        public int Y;
        public Between() { }
        protected Between(Shelf shelf) => Save(shelf);
        public static Still Of(Between one) => one.Self();
        protected Still Handed() => Self();
        protected Still HandedTwice() => Handed();
        protected void Save(Shelf shelf) => Put(shelf);
        protected void Add(int n) => Y += n;
        protected int ReadAndOne() => Read() + 1;
    }

    internal readonly record struct Pair(Still Me, int One);

    internal sealed class Below : Between
    {
        public Below() { }
        public Below(int n) { Still me = Handed(); Set = n; Y = me.X; }
        public Below(short n) { Still me = HandedTwice(); Set = n; Y = me.X; }
        public Below(byte n) { Still me = Of(this); Set = n; Y = me.X; }
        public Below(ushort n) { Pair pair = Both(); Set = n; Y = pair.Me.X; }
        public Below(uint n) { Still me = Run(() => Handed()); Set = (int)n; Y = me.X; }
        public Below(long n) { int[] numbers = [1]; List<Still> all = numbers.Select(_ => Handed()).ToList(); Set = (int)n; Y = all[0].X; }
        public Below(Shelf shelf, int n) { Save(shelf); Set = n; Y = n; }
        public Below(Shelf shelf, short n) : base(shelf) { Set = n; Y = n; }
        public Below(Shelf shelf, ulong n) { var other = new Other(this); Set = (int)n; shelf.Item = other.Item; }
        public Below(Shelf shelf, long n) { var other = new Other(this, shelf); Set = (int)n; Y = other.N; }
        public Below(int n, int k) { Add(n); Set = k; Y += ReadAndOne(); }
        private Pair Both() => new(Self(), 1);
        private static Still Run(Func<Still> which) => which();
        public Shelf In { init => Save(value); }
        public Shelf PutIn { set => Save(value); }
        public Shell Inner => new(Handed());
    }

    internal sealed class Other { public Still Item = new(); public int N; public Other(Between one) => Item = Between.Of(one); public Other(Between one, Shelf shelf) { shelf.Item = Between.Of(one); N = 1; } }
    internal sealed class Room { public Below One = new(); }
    internal sealed class Shell(Still item) { public Still Item = item; public Shelf Out { set => value.Item = Item; } }

    /// <summary>A property that makes something new with the object in it. In braces it can run before the last setter.</summary>
    internal sealed class Shown { public readonly int X; public int Set { get => X; init => X = value; } public Frame Frame => new(this); public Shown Itself => this; }
    internal sealed class Frame(Shown one) { public Shown One = one; public Wall On { set => value.One = One; } }
    internal sealed class Wall { public Shown One = new(); }

    /// <summary>A setter that only sets a field with an object that may be null has no call in a model.</summary>
    internal sealed class MayLack { public Still? Value { get; init; } = new(); public Mirror Mirror => new(this); public int X => Value is null ? 1 : 2; }
    internal sealed class Mirror(MayLack one) { public MayLack One = one; public Hall Into { set => value.One = One; } }
    internal sealed class Hall { public MayLack One = new(); }

    internal sealed class MayLackAField { public readonly Still? Item; public Still? Value { init => Item = value; } public MayLackAField() => Item = new Still(); public MirrorOfAField Mirror => new(this); }
    internal sealed class MirrorOfAField(MayLackAField one) { public MayLackAField One = one; public HallOfAField Into { set => value.One = One; } }
    internal sealed class HallOfAField { public MayLackAField One = new(); }

    public static int SetToNullAfterItIsShown() { var hall = new Hall(); _ = new MayLack { Mirror = { Into = hall }, Value = null }; return hall.One.X; }
    public static int FieldSetToNullAfterItIsShown() { var hall = new HallOfAField(); _ = new MayLackAField { Mirror = { Into = hall }, Value = null }; return hall.One.Item is null ? 1 : 2; }
    public static int SetToNullBeforeItIsShown(int n) { var hall = new Hall(); _ = new MayLack { Value = null, Mirror = { Into = hall } }; return hall.One.X + n; }

    public static int BelowGivenBack(int n) => new Below(n).Y;
    public static int BelowGivenBackTwice(short n) => new Below(n).Y;
    public static int BelowGivenBackByAStaticMethod(byte n) => new Below(n).Y;
    public static int BelowGivenBackInAStruct(ushort n) => new Below(n).Y;
    public static int BelowGivenBackByAFunction(uint n) => new Below(n).Y;
    public static int BelowGivenBackInAList(long n) => new Below(n).Y;
    public static int BelowPut(int n) { var shelf = new Shelf(); _ = new Below(shelf, n); return shelf.Item.X; }
    public static int BelowPutByABase(short n) { var shelf = new Shelf(); _ = new Below(shelf, n); return shelf.Item.X; }
    public static int BelowInAnother(ulong n) { var shelf = new Shelf(); _ = new Below(shelf, n); return shelf.Item.X; }
    public static int BelowPutByAnother(long n) { var shelf = new Shelf(); _ = new Below(shelf, n); return shelf.Item.X; }
    public static int BelowPutInASetter(int n) { var shelf = new Shelf(); _ = new Below { In = shelf, Set = n }; return shelf.Item.X; }
    public static int BelowPutBetweenSetters(int n) { var shelf = new Shelf(); _ = new Below { PutIn = shelf, Set = n }; return shelf.Item.X; }
    public static int BelowPutByAnExtension(int n) { var shelf = new Shelf(); _ = new Below { Extra = shelf, Set = n }; return shelf.Item.X; }
    public static int BelowShownInBraces(int n) { var shelf = new Shelf(); _ = new Below { Inner = { Out = shelf }, Set = n }; return shelf.Item.X; }
    public static int ShownInBraces(int n) { var wall = new Wall(); _ = new Shown { Frame = { On = wall }, Set = n }; return wall.One.X; }
    public static int ShownInALoop(int n) { var wall = new Wall(); int sum = 0; for (int i = 0; i < 3; i++) { _ = new Shown { Frame = { On = wall }, Set = n + i }; sum += wall.One.X; } return sum; }

    // Here everything is set before somebody gets the object, or nobody gets it.
    public static int BelowOnlyCounts(int n, int k) => new Below(n, k).Y;
    public static int BelowFinishedInALoop(int n) { int sum = 0; for (int i = 0; i < 2; i++) for (int j = 0; j < 2; j++) { var one = new Below { Set = n + i, Y = j }; Still still = Between.Of(one); sum += still.X + one.Y; } return sum; }
    public static int ShownAfterTheLastSetter(int n) { var wall = new Wall(); _ = new Shown { Set = n, Frame = { On = wall } }; return wall.One.X; }
    public static int ShownAndAnotherOne(int n) { var one = new Shown { Set = n }; Frame frame = one.Frame; one = new Shown { Set = 4 }; return (frame.One.X * 10) + one.X; }
    public static int ShownFinishedInALoop(int n) { var wall = new Wall(); int sum = 0; for (int i = 0; i < 3; i++) { var one = new Shown { Set = n + i }; wall.One = one.Itself; sum += wall.One.X; } return sum; }

    public static int ReplacedLength(int n) => new Held { Length = n }.Seen;
    public static int ReplacedAndWritten(int n) => new Held { Written = n }.Seen;
    public static int ReplacedObject(int n) => new Held { InAnObject = n }.Seen;
    public static int ReplacedByABase(int n) => new High { Size = n }.Seen;
    public static int ReplacedInABase(int n) => new Over { Length = n }.Seen;
    public static int ReplacedInAGenericClass(int n) => new Of<int> { Length = n }.Seen;

    public static int Registered(int n) { var p = new Place(); _ = new Early(p, n); return p.Item.A; }
    public static int RegisteredInACall(short n) { var p = new Place(); _ = new Early(p, n); return p.Item.A; }
    public static int RegisteredInASetter() { var p = new Place(); _ = new Early { Told = p }; return p.Item.A; }
    public static int RegisteredByABase(int n) { var p = new Place(); _ = new Derived(p, n); return p.Lower.B; }
    public static int GivenBack(int n) => new Early(n).Seen;
    public static int GivenBackPerhaps(int n, bool isOwn) => new Early(n, isOwn).Seen;
    public static int GivenBackBeside(long n) => new Early(new Place(), n).Seen;
    public static int GivenBackInASetter(int n) => new Early { Given = n }.Seen;

    public static int BasePut(int n) { var shelf = new Shelf(); _ = new Moving(shelf, n); return shelf.Item.X; }
    public static int BasePutPerhaps(short n) { var shelf = new Shelf(); _ = new Moving(shelf, n); return shelf.Perhaps is null ? 0 : shelf.Perhaps.X; }
    public static int BaseAdded(byte n) { var shelf = new Shelf(); _ = new Moving(shelf, n); return shelf.Rows[0].X; }
    public static int BaseGivenBack(int n) => new Moving(n).Y;
    public static int BaseGivenBackPerhaps(int n, bool isThere) => new Moving(n, isThere).Y;
    public static int BaseGivenBackBeside(short n) => new Moving(n).Y;
    public static int BasePutInASetter() { var shelf = new Shelf(); _ = new Moving { In = shelf }; return shelf.Item.X; }
    public static int BasePutBetweenSetters(int n) { var shelf = new Shelf(); _ = new Moving { PutIn = shelf, Set = n }; return shelf.Item.X; }

    // This one only counts, but it could have put the object there.
    public static int CountedInAPlace(byte n) { var p = new Place(); _ = new Early(p, n); return p.Count; }

    // The setter replaces the array itself, takes it after the call, or calls what replaces nothing. And nobody gets an object too early.
    public static int WrittenByItself(int n) => new Held { ByItself = n }.Seen;
    public static int WrittenByAPlainProperty(int n) => new Held { ByAPlainProperty = n }.Seen;
    public static int TakenAfterTheCall(int n) => new Held { AfterTheCall = n }.Seen;
    public static int HeldInAnotherCall(int n) => new Held { WithACount = n }.Seen;
    public static int AskedForANumber(byte n) => new Early(n).Seen;
    public static int AddedToANumber(byte n) { var number = new Number(5); _ = new Early(number, n); return number.X; }
    public static int InBraces(int n) => new Early { A = n }.A;
    public static int BaseRead(ushort n) => new Moving(n).Y;
    public static int BaseReadLater(ulong n) => new Moving(n).Y;

    /// <summary>Wrong for every number but 0.</summary>
    public static bool TheRegisteredOneStaysEmpty(int n) => Registered(n) == 0;

    /// <summary>Wrong for every number: the old array has two elements.</summary>
    public static bool TheOldArrayHasTheNewLength(int n) => ReplacedLength(n) == 33;

    public static bool WhatIsWrittenByItselfIsSeen(int n) => WrittenByItself(n) == unchecked((n * 10) + 3);
}

public class UnfinishedObjectTests
{
    private static readonly string Here = typeof(UnfinishedObjectTests).Assembly.Location;

    private static CilMethod Find(CodeLibrary library, string method) => Assert.Single(CodeModels.Find(library.Open(Here), $"{typeof(Unfinished).FullName}.{method}"));

    [Theory]
    [InlineData(nameof(Unfinished.ReplacedLength))]
    [InlineData(nameof(Unfinished.ReplacedAndWritten))]
    [InlineData(nameof(Unfinished.ReplacedObject))]
    [InlineData(nameof(Unfinished.ReplacedByABase))]
    [InlineData(nameof(Unfinished.ReplacedInABase))]
    [InlineData(nameof(Unfinished.ReplacedInAGenericClass))]
    public void A_setter_with_init_can_replace_what_a_readonly_field_has(string method) => IsRefused(method, "an array or object that a call may have replaced");

    [Theory]
    [InlineData(nameof(Unfinished.Registered))]
    [InlineData(nameof(Unfinished.RegisteredInACall))]
    [InlineData(nameof(Unfinished.RegisteredInASetter))]
    [InlineData(nameof(Unfinished.RegisteredByABase))]
    [InlineData(nameof(Unfinished.GivenBack))]
    [InlineData(nameof(Unfinished.GivenBackPerhaps))]
    [InlineData(nameof(Unfinished.GivenBackBeside))]
    [InlineData(nameof(Unfinished.GivenBackInASetter))]
    [InlineData(nameof(Unfinished.CountedInAPlace))]
    public void An_object_is_not_given_away_by_its_own_methods_before_it_is_ready(string method) => IsRefused(method, "an object that is given away before it is ready");

    /// <summary>The object has a field that can be written, and the base class whose method gives it away has none. So the caller has a place there, and the method a value.</summary>
    [Theory]
    [InlineData(nameof(Unfinished.BasePut))]
    [InlineData(nameof(Unfinished.BasePutPerhaps))]
    [InlineData(nameof(Unfinished.BaseAdded))]
    [InlineData(nameof(Unfinished.BaseGivenBack))]
    [InlineData(nameof(Unfinished.BaseGivenBackPerhaps))]
    [InlineData(nameof(Unfinished.BaseGivenBackBeside))]
    [InlineData(nameof(Unfinished.BasePutInASetter))]
    [InlineData(nameof(Unfinished.BasePutBetweenSetters))]
    public void An_object_that_can_change_is_not_given_away_by_a_base_class_before_it_is_ready(string method) => IsRefused(method, "an object that is given away before it is ready");

    /// <summary>Two calls lead to the method that gives it away. The first one gets a place, and the second one is in a method that is no constructor.</summary>
    [Theory]
    [InlineData(nameof(Unfinished.BelowGivenBack))]
    [InlineData(nameof(Unfinished.BelowGivenBackTwice))]
    [InlineData(nameof(Unfinished.BelowGivenBackByAStaticMethod))]
    [InlineData(nameof(Unfinished.BelowGivenBackInAStruct))]
    [InlineData(nameof(Unfinished.BelowGivenBackByAFunction))]
    [InlineData(nameof(Unfinished.BelowGivenBackInAList))]
    [InlineData(nameof(Unfinished.BelowPut))]
    [InlineData(nameof(Unfinished.BelowPutByABase))]
    [InlineData(nameof(Unfinished.BelowInAnother))]
    [InlineData(nameof(Unfinished.BelowPutByAnother))]
    [InlineData(nameof(Unfinished.BelowPutInASetter))]
    [InlineData(nameof(Unfinished.BelowPutBetweenSetters))]
    public void An_object_is_not_given_away_over_a_class_between_before_it_is_ready(string method) => IsRefused(method, "an object that is given away before it is ready");

    /// <summary>No constructor and no <c>init</c> setter gives the object away here. A property or the setter of an extension does, and a setter in the same braces comes after it.</summary>
    [Theory]
    [InlineData(nameof(Unfinished.BelowPutByAnExtension))]
    [InlineData(nameof(Unfinished.BelowShownInBraces))]
    [InlineData(nameof(Unfinished.ShownInBraces))]
    [InlineData(nameof(Unfinished.ShownInALoop))]
    [InlineData(nameof(Unfinished.SetToNullAfterItIsShown))]
    [InlineData(nameof(Unfinished.FieldSetToNullAfterItIsShown))]
    public void An_object_is_not_given_away_between_two_setters_in_braces(string method) => IsRefused(method, "an object that is given away before it is ready");

    /// <summary>The C# compiler writes the code of braces in the order in which it runs. Another tool need not, so jumps decide here what runs first: the setter, or the property that shows the object.</summary>
    [Theory]
    [InlineData(true, true)]
    [InlineData(true, false)]
    [InlineData(false, true)]
    [InlineData(false, false)]
    public void What_runs_first_counts_and_not_what_stands_first(bool setterStandsFirst, bool setterRunsFirst)
    {
        string? refused = RefusalOf([typeof(int)], code =>
        {
            LocalBuilder shelf = New<Unfinished.Shelf>(code), one = New<Unfinished.Below>(code);
            Label set = code.DefineLabel(), show = code.DefineLabel(), end = code.DefineLabel();
            code.Emit(OpCodes.Br, setterRunsFirst ? set : show);
            if (setterStandsFirst) Set();
            code.MarkLabel(show);
            Show(code, one, shelf);
            code.Emit(OpCodes.Br, setterRunsFirst ? end : set);
            if (!setterStandsFirst) Set();
            code.MarkLabel(end);
            Shown(code, shelf);

            void Set()
            {
                code.MarkLabel(set);
                code.Emit(OpCodes.Ldloc, one);
                code.Emit(OpCodes.Ldarg_0);
                code.Emit(OpCodes.Callvirt, s_set);
                code.Emit(OpCodes.Br, setterRunsFirst ? show : end);
            }
        });
        Assert.Equal(setterRunsFirst ? null : "an object that is given away before it is ready", refused);
    }

    /// <summary>In C# only braces call an <c>init</c> setter, and only a constructor or such a setter writes a <c>readonly</c> field. Another tool can do both with any object that it finds.</summary>
    [Theory]
    [InlineData("a setter of an argument", "a readonly field of an object that is finished")]
    [InlineData("a setter of what a field has", "a readonly field of an object that is finished")]
    [InlineData("a setter of what a field had", "a readonly field of an object that is finished")]
    // Another assembly writes to the field, so the object is one that can change.
    [InlineData("the field itself", "a result that the caller may have already")]
    public void A_finished_object_is_not_changed(string by, string construct)
    {
        string? refused = RefusalOf([typeof(int), typeof(Unfinished.Below)], code =>
        {
            LocalBuilder shelf = New<Unfinished.Shelf>(code), one = New<Unfinished.Below>(code), room = New<Unfinished.Room>(code);
            Show(code, one, shelf);
            if (by == "a setter of an argument") code.Emit(OpCodes.Ldarg_1);
            else if (by == "the field itself") code.Emit(OpCodes.Ldloc, one);
            else
            {
                Put(() => code.Emit(OpCodes.Ldloc, one));
                code.Emit(OpCodes.Ldloc, room);
                code.Emit(OpCodes.Ldfld, s_one);
                if (by == "a setter of what a field had")
                {
                    code.Emit(OpCodes.Stloc, one);
                    Put(() => code.Emit(OpCodes.Newobj, typeof(Unfinished.Below).GetConstructor([])!));
                    code.Emit(OpCodes.Ldloc, one);
                }
            }
            code.Emit(OpCodes.Ldarg_0);
            if (by == "the field itself") code.Emit(OpCodes.Stfld, s_x);
            else code.Emit(OpCodes.Callvirt, s_set);
            Shown(code, shelf);

            void Put(Action value)
            {
                code.Emit(OpCodes.Ldloc, room);
                value();
                code.Emit(OpCodes.Stfld, s_one);
            }
        });
        Assert.Equal(construct, refused);
    }

    /// <summary>
    /// In C# a constructor writes the <c>readonly</c> fields of its own object only. Another tool can write those of any object of the class there. Then the field is one that can change, for every method of the program,
    /// and the model says what .NET does.
    /// </summary>
    [Fact]
    public void A_constructor_does_not_change_another_object()
    {
        bool isRun = false;
        string? refused = RefusalOf([typeof(int)], (user, code) =>
        {
            FieldBuilder x = user.DefineField("X", typeof(int), FieldAttributes.Public | FieldAttributes.InitOnly);
            // Without a field that can change, the object would be a value.
            user.DefineField("Y", typeof(int), FieldAttributes.Public);
            ConstructorBuilder first = user.DefineDefaultConstructor(MethodAttributes.Public);
            ConstructorBuilder second = user.DefineConstructor(MethodAttributes.Public, CallingConventions.Standard, [typeof(int)]);
            ILGenerator writes = second.GetILGenerator();
            LocalBuilder other = writes.DeclareLocal(user);
            writes.Emit(OpCodes.Ldarg_0);
            writes.Emit(OpCodes.Call, typeof(object).GetConstructor([])!);
            writes.Emit(OpCodes.Newobj, first);
            writes.Emit(OpCodes.Stloc, other);
            writes.Emit(OpCodes.Ldloc, other);
            writes.Emit(OpCodes.Ldarg_1);
            writes.Emit(OpCodes.Stfld, x);
            writes.Emit(OpCodes.Ldarg_0);
            writes.Emit(OpCodes.Ldloc, other);
            writes.Emit(OpCodes.Ldfld, x);
            writes.Emit(OpCodes.Stfld, x);
            writes.Emit(OpCodes.Ret);

            code.Emit(OpCodes.Ldarg_0);
            code.Emit(OpCodes.Newobj, second);
            code.Emit(OpCodes.Ldfld, x);
            code.Emit(OpCodes.Ret);
        }, (models, model, compiled) =>
        {
            CodeAssembly own = model.Method.Assembly;
            Assert.True(own.Library.StaticFields.MayBeWritten(own, Assert.Single(own.Metadata.FieldDefinitions, f => (own.Metadata.GetFieldDefinition(f).Attributes & FieldAttributes.InitOnly) != 0)));
            var runner = new ModelRunner(models);
            foreach (int number in (int[])[0, 7, -3, int.MinValue])
            {
                (ModelValue[] given, ModelValue? result, string? exception) = CompiledCodeSupport.RunCompiled(model, compiled, [number], static place => Assert.Fail(place));
                Assert.True(runner.Agrees(model, given, result, exception, out string ends), $"({number}): the model {ends}, the method {exception ?? "returns"}");
                Assert.Equal(number, compiled.Invoke(null, [number]));
            }
            isRun = true;
        });
        Assert.Null(refused);
        Assert.True(isRun);
    }

    private static readonly MethodInfo s_set = typeof(Unfinished.Still).GetProperty(nameof(Unfinished.Still.Set))!.SetMethod!;
    private static readonly FieldInfo s_x = typeof(Unfinished.Still).GetField(nameof(Unfinished.Still.X))!, s_one = typeof(Unfinished.Room).GetField(nameof(Unfinished.Room.One))!;

    private static LocalBuilder New<T>(ILGenerator code)
    {
        LocalBuilder local = code.DeclareLocal(typeof(T));
        code.Emit(OpCodes.Newobj, typeof(T).GetConstructor([])!);
        code.Emit(OpCodes.Stloc, local);
        return local;
    }

    /// <summary>Puts an object on a shelf by a property of its own.</summary>
    private static void Show(ILGenerator code, LocalBuilder one, LocalBuilder shelf)
    {
        code.Emit(OpCodes.Ldloc, one);
        code.Emit(OpCodes.Callvirt, typeof(Unfinished.Below).GetProperty(nameof(Unfinished.Below.Inner))!.GetMethod!);
        code.Emit(OpCodes.Ldloc, shelf);
        code.Emit(OpCodes.Callvirt, typeof(Unfinished.Shell).GetProperty(nameof(Unfinished.Shell.Out))!.SetMethod!);
    }

    /// <summary>Gives back the number of the object on the shelf.</summary>
    private static void Shown(ILGenerator code, LocalBuilder shelf)
    {
        code.Emit(OpCodes.Ldloc, shelf);
        code.Emit(OpCodes.Ldfld, typeof(Unfinished.Shelf).GetField(nameof(Unfinished.Shelf.Item))!);
        code.Emit(OpCodes.Ldfld, s_x);
        code.Emit(OpCodes.Ret);
    }

    /// <summary>Why a method that is written here has no model, or null when it has one.</summary>
    private static string? RefusalOf(Type[] parameters, Action<ILGenerator> write) => RefusalOf(parameters, (_, code) => write(code));

    private static string? RefusalOf(Type[] parameters, Action<TypeBuilder, ILGenerator> write, Action<CodeModels, MethodModel, MethodBase>? then = null)
    {
        string folder = Directory.CreateTempSubdirectory("diesis-written-").FullName;
        try
        {
            string path = Path.Combine(folder, "Written.dll");
            var assembly = new PersistedAssemblyBuilder(new AssemblyName("Written"), typeof(object).Assembly);
            TypeBuilder user = assembly.DefineDynamicModule("Written").DefineType("Written.User", TypeAttributes.Public);
            write(user, user.DefineMethod("Use", MethodAttributes.Public | MethodAttributes.Static, typeof(int), parameters).GetILGenerator());
            user.CreateType();
            assembly.Save(path);
            using CodeLibrary library = CodeLibrary.Beside(Here);
            var models = new CodeModels();
            string name = models.Add(Assert.Single(CodeModels.Find(library.Open(path), "Written.User.Use")));
            if (then is not null)
            {
                var context = new AssemblyLoadContext("written", isCollectible: true);
                then(models, models.Methods.Single(m => m.Name == name).Model, CompiledCodeSupport.LoadCopy(context, path).GetType("Written.User")!.GetMethod("Use")!);
                context.Unload();
            }
            return null;
        }
        catch (NotModeledException problem)
        {
            return problem.Construct;
        }
        finally
        {
            Directory.Delete(folder, recursive: true);
        }
    }

    private static void IsRefused(string method, string construct)
    {
        using CodeLibrary library = CodeLibrary.Beside(Here);
        Assert.Equal(construct, Assert.Throws<NotModeledException>(() => new CodeModels().Add(Find(library, method))).Construct);
    }

    [Theory]
    [InlineData(nameof(Unfinished.WrittenByItself))]
    [InlineData(nameof(Unfinished.WrittenByAPlainProperty))]
    [InlineData(nameof(Unfinished.TakenAfterTheCall))]
    [InlineData(nameof(Unfinished.HeldInAnotherCall))]
    [InlineData(nameof(Unfinished.AskedForANumber))]
    [InlineData(nameof(Unfinished.AddedToANumber))]
    [InlineData(nameof(Unfinished.InBraces))]
    [InlineData(nameof(Unfinished.BaseRead))]
    [InlineData(nameof(Unfinished.BaseReadLater))]
    [InlineData(nameof(Unfinished.BelowOnlyCounts))]
    [InlineData(nameof(Unfinished.BelowFinishedInALoop))]
    [InlineData(nameof(Unfinished.ShownAfterTheLastSetter))]
    [InlineData(nameof(Unfinished.SetToNullBeforeItIsShown))]
    [InlineData(nameof(Unfinished.ShownAndAnotherOne))]
    [InlineData(nameof(Unfinished.ShownFinishedInALoop))]
    public void What_nobody_has_too_early_has_a_model(string method)
    {
        using CodeLibrary library = CodeLibrary.Beside(Here);
        var models = new CodeModels();
        models.Add(Find(library, method));
        MethodModel model = models.Methods.Single(m => m.Model.Method.Name == method).Model;
        var runner = new ModelRunner(models);
        MethodInfo compiled = typeof(Unfinished).GetMethod(method)!;
        foreach (object?[] input in CompiledCodeSupport.Inputs(CompiledCodeSupport.LeavesOf(model, compiled), new Random(5), 60))
        {
            (ModelValue[] given, ModelValue? result, string? exception) = CompiledCodeSupport.RunCompiled(model, compiled, input, Assert.Fail);
            Assert.Null(exception);
            Assert.True(runner.Agrees(model, given, result, exception, out string ends), $"{method}({string.Join(", ", input)}): model {ends}, .NET {result}");
        }
    }

    [Fact]
    public void Wrong_claims_about_unfinished_objects_are_not_proved()
    {
        Assert.False(Unfinished.TheRegisteredOneStaysEmpty(1));
        Assert.False(Unfinished.TheOldArrayHasTheNewLength(0));
        foreach (string name in (string[])[nameof(Unfinished.TheRegisteredOneStaysEmpty), nameof(Unfinished.TheOldArrayHasTheNewLength)])
        {
            (int exit, string text) = ProposeTests.Propose($"{typeof(Unfinished).FullName}.{name}");
            Assert.NotEqual(0, exit);
            Assert.Contains("No model", text, StringComparison.Ordinal);
        }
        (int right, string about) = ProposeTests.Propose($"{typeof(Unfinished).FullName}.{nameof(Unfinished.WhatIsWrittenByItselfIsSeen)}");
        Assert.NotEqual(CheckExport.ExitRejected, right);
        Assert.DoesNotContain("No model", about, StringComparison.Ordinal);
    }
}
