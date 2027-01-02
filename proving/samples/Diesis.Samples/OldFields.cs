// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Runtime.CompilerServices;

#nullable disable
namespace Diesis.Samples.OldFields;

/// <summary>
/// Fields of code without <c>#nullable</c>. The name of each one says whether it may be null, or whether the code of this assembly shows that it never is. One that is <c>Unseen</c> is never null, but that is not certain from what Diesis looks
/// at: only a write of the constructor itself counts, before any other code has the object. So it counts as one that may be null. Another assembly that <c>InternalsVisibleTo</c> names can write to each field here that
/// is not private.
/// </summary>
internal sealed class FilledOnOneWay { public int[] IsNull; private readonly int[] _isThere = new int[3]; public FilledOnOneWay(bool fill) { if (fill) IsNull = [1, 2]; } public int Length() => IsNull.Length + _isThere.Length; }

internal sealed class LeavesEarly { public int[] IsNull; public LeavesEarly(int value) { if (value < 0) return; IsNull = [value]; } public int Length() => IsNull.Length; }

internal sealed class ThrowsEarly { private readonly int[] _isThere; public ThrowsEarly(int value) { if (value < 0) throw new InvalidOperationException(); _isThere = [value]; } public int Length() => _isThere.Length; }

internal sealed class FilledOnBothWays { private readonly int[] _isThere; public FilledOnBothWays(int value) { if (value < 0) _isThere = new int[2]; else { for (int i = 0; i < 3; i++) value += i; _isThere = [value]; } } public int Length() => _isThere.Length; }

internal sealed class FilledInATry { private readonly int[] _isThere; public FilledInATry(int value) { _isThere = [1]; try { _isThere = [100 / value]; } catch (DivideByZeroException) { value = 1; } } public int Length() => _isThere.Length; }

internal sealed class AfterACatch { public int[] IsNull; public AfterACatch(int value) { int[] items = null; try { items = [100 / value]; } catch (DivideByZeroException) { } IsNull = items; } public int Length() => IsNull.Length; }

internal sealed class InACatch { public int[] IsNull = [1]; public void Set(int value) { int[] items = null; try { value = 100 / value; items = [value]; value = 100 / value; } catch (DivideByZeroException) { IsNull = items; } } public int Length() => IsNull.Length; }

internal sealed class KnownInACatch { private readonly int[] _isThere; public KnownInACatch(int value) { int[] items = [1], none = null; try { items = [100 / value]; } catch (DivideByZeroException) { } if (none == null) _isThere = items; else _isThere = [2]; } public int Length() => _isThere.Length; }

internal sealed class ClearedInAFinally { public int[] IsNull = [1]; public void Set(int value) { int[] items = [1]; try { items = [100 / value]; } finally { if (value > 3) items = null; } IsNull = items; } public int Length() => IsNull.Length; }

internal sealed class FilledInAFinally { private int[] _isThere = [1]; public void Set(int value) { int[] items = null; try { value = 100 / value; } finally { items = [value]; } _isThere = items; } public int Length() => _isThere.Length; }

internal sealed class FillsAnother { public int[] IsNull; public FillsAnother(FillsAnother other) { if (other != null) other.IsNull = [1]; } public int Length() => IsNull.Length; }

internal sealed class GivesNullToItself { public int[] IsNull; public GivesNullToItself(int[] items) { IsNull = items; } public GivesNullToItself() : this(null) { } public int Length() => IsNull.Length; }

internal sealed class GivesOneToItself { private readonly int[] _isThere; private GivesOneToItself(int[] items) { _isThere = items; } public GivesOneToItself() : this([1]) { } public int Length() => _isThere.Length; }

internal abstract class HasABase { private readonly int[] _isThere = [1]; public int Length() => _isThere.Length; }

internal sealed class BeginsByItself : HasABase { private readonly int _times; private BeginsByItself(int times) { _times = times; } public BeginsByItself() : this(2) { } public int Times() => _times * Length(); }

internal sealed class Shown { public int[] IsNull; public Shown() { Look(in IsNull); } private static void Look(in int[] items) => _ = items; public int Length() => IsNull.Length; }

internal sealed class FilledByOut { private readonly int[] _isThereUnseen; public FilledByOut(int value) { Fill(out _isThereUnseen, value); } private static void Fill(out int[] items, int value) => items = [value]; public int Length() => _isThereUnseen.Length; }

[CompilerGenerated]
internal sealed class WrittenByATool { public int[] IsNull; public int Length() => IsNull.Length; }

internal sealed class NullFirst { public int[] IsNull = [1]; public void Set(bool clear) { IsNull = clear ? null : [1]; } public int Length() => IsNull.Length; }

internal sealed class NullSecond { public int[] IsNull = [1]; public void Set(bool fill) { IsNull = fill ? [1] : null; } public int Length() => IsNull.Length; }

internal sealed class NullInAVariable { public int[] IsNull = [1]; public void Clear(int value) { int[] items = null; if (value > 5) items = [value]; IsNull = items; } public int Length() => IsNull.Length; }

internal sealed class NullByAMethod { public int[] IsNull = [1]; public void Set(int[] items) { IsNull = items; } public void Clear() => Hand(null); private void Hand(int[] items) => Set(items); public int Length() => IsNull.Length; }

internal sealed class GivenBack { public int[] IsNull; public GivenBack(int value) { IsNull = Find(value); } private static int[] Find(int value) { if (value > 2) return new int[2]; return null; } public int Length() => IsNull.Length; }

internal sealed class GivenBackByTwo { public int[] IsNull; public GivenBackByTwo(int value) { IsNull = Look(value); } private static int[] Look(int value) => value > 9 ? [value] : Find(value); private static int[] Find(int value) { int[] items = null; if (value > 2) items = [value]; return items; } public int Length() => IsNull.Length; }

internal sealed class NoneGivenBack { private readonly int[] _isThere; public NoneGivenBack(int value) { _isThere = Find(value); } private static int[] Find(int value) { if (value > 2) return new int[2]; return [value]; } public int Length() => _isThere.Length; }

/// <summary>A method that gives back what it was given: null goes through it, and something else, too.</summary>
internal static class Echo
{
    public static int[] Same(int[] items) => items;
    public static T Any<T>(T one) => one;
    public static int[] Twice(int[] items) { int[] same = Any(items); return Same(same); }
    public static int[] When(bool isFirst, int[] items, int[] others) => isFirst ? items : others;
}

internal sealed class ThroughAMethod { private readonly int[] _isNull, _isThere; public ThroughAMethod() { _isNull = Echo.Same(null); _isThere = Echo.Same([1]); } public int Length() => _isNull.Length + _isThere.Length; }

internal sealed class ThroughThreeMethods { private int[] _isNull = [1]; private readonly int[] _isThere; public ThroughThreeMethods() { _isThere = Echo.Twice([2]); } public void Clear() => _isNull = Echo.Twice(null); public int Length() => _isNull.Length + _isThere.Length; }

internal sealed class OnOneWay { private readonly int[] _isNull, _isThere; public OnOneWay(bool clear) { _isNull = Echo.When(clear, null, [1]); _isThere = Echo.When(clear, [1], [2]); } public int Length() => _isNull.Length + _isThere.Length; }

internal sealed class FoundAndHandedOn { public int[] IsNull; public FoundAndHandedOn(int value) { IsNull = Echo.Any(Find(value)); } private static int[] Find(int value) => value > 2 ? [value] : null; public int Length() => IsNull.Length; }

internal sealed class AskedBehindAMethod { private readonly int[] _isNull = [2], _isThere = [1]; public bool HasNone() => Echo.Same(_isNull) == null; public int Length() => Echo.Same(_isThere).Length; }

internal sealed record OldStamp(int[] IsNull, int Number) { public OldStamp Empty() => this with { IsNull = null }; public int Length() => IsNull.Length; }

internal sealed class AskedInASwitch { public int[] IsNull; public AskedInASwitch(int[] items) { IsNull = items; } public int Length() => IsNull switch { null => -1, _ => IsNull.Length }; public int Count() => IsNull.Length; }

internal sealed class AskedInAVariable { public int[] IsNull; public AskedInAVariable(int[] items) { IsNull = items; } public int Length() { int[] items = IsNull; return items == null ? -1 : items.Length; } public int Count() => IsNull.Length; }

internal sealed class AskedWithAnother { public int[] IsNull; public AskedWithAnother(int[] items) { IsNull = items; } public int Length(int more) => (IsNull ?? new int[more & 3]).Length; }

internal sealed class AskedByAMethod { public string IsNull; public AskedByAMethod(string text) { IsNull = text; } public bool HasNone() => string.IsNullOrEmpty(IsNull); }

internal sealed class AskedAtOnce { public int[] IsNull; public AskedAtOnce(int[] items) { IsNull = items; } public int Length() { ArgumentNullException.ThrowIfNull(IsNull); return IsNull.Length; } }

internal sealed class AskedInAType<T> { private readonly int[] _isNull; public AskedInAType(int[] items) { _isNull = items; } public int[] Items => _isNull; public T IsThere; public int Length() => Items == null ? -1 : Items.Length; }

internal sealed class ComparedWithAnother { private readonly int[] _isThere = [1], _isThereToo = [2]; public bool AreOne() => _isThere == _isThereToo; public bool IsOne(int[] items) => items == _isThere; public bool WithNull() => IsOne(null); }

internal sealed class NumbersOnly { public int IsThere; public bool IsThereToo; public int Value() => IsThereToo ? IsThere : -1; }

/// <summary>That one of these has null says nothing about one of another type.</summary>
internal sealed class OfAnyType<T> where T : class { public T IsThereForAll; public OfAnyType(T one) { IsThereForAll = one; } public static OfAnyType<string> None() => new(null); public bool HasOne() => IsThereForAll != null; }

// ---- a reason why a field is never null, and next to it the same without one ----

internal sealed class OpenToOthers { public int[] IsNull = [1]; internal int[] _isNull = [2]; private readonly int[] _isThere = [3]; public int Length() => IsNull.Length + _isNull.Length + _isThere.Length; }

internal sealed class FixedForOthers { public readonly int[] IsThere = [1]; public int Length() => IsThere.Length; }

internal sealed class GivenByAnyone { private readonly int[] _isNull; public GivenByAnyone(int[] items) { _isNull = items; } public int Length() => _isNull.Length; }

internal sealed class GivenToASetter { private int[] _isNull = [1]; public int[] Items { set => _isNull = value; } public int Length() => _isNull.Length; }

internal sealed class AskedBefore { private readonly int[] _isThere; public AskedBefore(int[] items) { if (items == null) throw new ArgumentException("nothing is there", nameof(items)); _isThere = items; } public int Length() => _isThere.Length; }

internal sealed class AskedTheOtherWay { private readonly int[] _isThere; public AskedTheOtherWay(int[] items) { bool hasItems = items != null; if (hasItems) _isThere = items; else _isThere = [1]; } public int Length() => _isThere.Length; }

internal sealed class AskedAboutAnother { private readonly int[] _isNull; public AskedAboutAnother(int[] items, int[] others) { if (others == null) throw new ArgumentException("nothing is there", nameof(others)); _isNull = items; } public int Length() => _isNull.Length; }

internal sealed class AskedInARound { private int[] _isNull = [1]; public void Set(int[][] all) { int[] last = [1]; foreach (int[] one in all) { _isNull = last; last = one; if (one == null) return; } } public void SetNext(int[][] all) { int[] last = [1]; foreach (int[] one in all) { if (last == null) return; last = one; } _isNull = last; } public int Length() => _isNull.Length; }

internal sealed class AskedOfDotnet { private readonly int[] _isThere; public AskedOfDotnet(int[] items) { ArgumentNullException.ThrowIfNull(items); _isThere = items; } public int Length() => _isThere.Length; }

internal sealed class ReplacedByAnother { private readonly int[] _isThere; public ReplacedByAnother(int[] items) { _isThere = items ?? [1]; } public int Length() => _isThere.Length; }

internal sealed class ThrownInPlaceOf { private readonly int[] _isThere; public ThrownInPlaceOf(int[] items) { _isThere = items ?? throw new ArgumentNullException(nameof(items)); } public int Length() => _isThere.Length; }

internal sealed class UsedBefore { private readonly int[] _isThere; public int Count { get; } public UsedBefore(int[] items) { Count = items.Length; _isThere = items; } public int Length() => _isThere.Length; }

internal sealed class UsedBehind { private readonly int[] _isNull; public int Count { get; } public UsedBehind(int[] items) { _isNull = items; Count = items.Length; } public int Length() => _isNull.Length; }

/// <summary>Methods that ask about what they get.</summary>
internal static class Guard
{
    public static void There(object one) { if (one == null) throw new ArgumentException("nothing is there", nameof(one)); }
    public static void ThereToo(object one) => There(one);
    public static T Checked<T>(T one) where T : class { ThereToo(one); return one; }
    public static void Perhaps(object one, bool isStrict) { if (isStrict) There(one); }
    public static void Fail() => throw new ArgumentNullException();
    public static bool IsMissing(object one) => one == null;
}

internal sealed class AskedByAGuard { private readonly int[] _isThere; public AskedByAGuard(int[] items) { Guard.ThereToo(items); _isThere = items; } public int Length() => _isThere.Length; }

internal sealed class GivenBackByAGuard { private readonly int[] _isThere; public GivenBackByAGuard(int[] items) { _isThere = Guard.Checked(items); } public int Length() => _isThere.Length; }

internal sealed class AskedOnOneWay { private readonly int[] _isNull; public AskedOnOneWay(int[] items, bool isStrict) { Guard.Perhaps(items, isStrict); _isNull = items; } public int Length() => _isNull.Length; }

internal sealed class EndedByAGuard { private readonly int[] _isThere; public EndedByAGuard(int[] items) { if (items == null) Guard.Fail(); _isThere = items; } public int Length() => _isThere.Length; }

internal sealed class AskedAndNotUsed { private readonly int[] _isNull; public AskedAndNotUsed(int[] items) { if (Guard.IsMissing(items)) return; _isNull = items; } public int Length() => _isNull.Length; }

internal sealed class OutOfAnArray { private readonly int[] _isNull, _isThere; public OutOfAnArray(int[][] rows) { _isNull = rows[0]; _isThere = rows[1] ?? [1]; } public int Length() => _isNull.Length + _isThere.Length; }

internal sealed class OutOfAnotherField { private readonly int[] _isNull, _isThere; public OutOfAnotherField(GivenByAnyone one, OutOfAnotherField other) { _isNull = one.Length() > 2 ? other._isNull : one.Length() > 1 ? [1] : null; _isThere = other._isThere; } public OutOfAnotherField() { _isNull = [1]; _isThere = [2]; } public int Length() => _isNull.Length + _isThere.Length; }

internal sealed class OutOfAFunction { private readonly int[] _isNull; public OutOfAFunction(Func<int[]> make) { _isNull = make(); } public int Length() => _isNull.Length; }

internal interface IMaker { int[] Make(); }

internal class Maker : IMaker { private readonly int _first = 2; public virtual int[] Make() => [1]; public int[] MakeThis() => [_first]; }

internal sealed class OutOfAnInterface { private readonly int[] _isNull; public OutOfAnInterface(IMaker maker) { _isNull = maker.Make(); } public int Length() => _isNull.Length; }

internal sealed class OutOfAnOverride { private readonly int[] _isNull, _isThere; public OutOfAnOverride(Maker maker) { _isNull = maker.Make(); _isThere = maker.MakeThis(); } public int Length() => _isNull.Length + _isThere.Length; }

internal sealed class FilledWithNullByOut
{
    private readonly int[] _isNull, _isThereUnseen;
    public FilledWithNullByOut(int value) { TryFind(value, out _isNull); FillBehind(out _isThereUnseen); }
    private static bool TryFind(int value, out int[] items) { items = value > 3 ? [value] : null; return items != null; }
    private static void FillBehind(out int[] items) => Fill(out items);
    private static void Fill(out int[] items) => items = [1];
    public int Length() => _isNull.Length + _isThereUnseen.Length;
}

internal sealed class FilledByDotnet { private readonly int[] _isNull; public FilledByDotnet(System.Collections.Generic.Dictionary<int, int[]> all) { all.TryGetValue(1, out _isNull); } public int Length() => _isNull.Length; }

internal sealed class WrittenThroughARef { private int[] _isNull = [1], _isThereUnseen = [2]; public void Clear() { Put(ref _isNull, null); Put(ref _isThereUnseen); } private static void Put(ref int[] to, int[] items) => to = items; private static void Put(ref int[] to) => to = [3]; public int Length() => _isNull.Length + _isThereUnseen.Length; }

internal sealed class WrittenThroughAVariable { private int[] _isNull = [1]; public void Clear() { ref int[] place = ref _isNull; place = null; } public int Length() => _isNull.Length; }

internal sealed class WrittenInAVariableFromElsewhere { private int[] _isNull = [1]; public void Set() { int[] items = null; ref int[] place = ref items; items = [1]; place = null; _isNull = items; } public int Length() => _isNull.Length; }

internal sealed class ShownByRef { private int[] _isNull = [1]; public ref int[] Place => ref _isNull; public int Length() => _isNull.Length; }

internal sealed class OfAnotherType { private readonly int[] _isNull, _isThere; public OfAnotherType(object value) { _isNull = value as int[]; _isThere = value is int[] items ? items : [1]; } public int Length() => _isNull.Length + _isThere.Length; }

internal sealed class OfADefault { private readonly int[] _isNull; public OfADefault() { _isNull = None<int[]>(); } private static T None<T>() => default; public int Length() => _isNull.Length; }

internal sealed class OfABox { private readonly object _isNull, _isThere; public OfABox(int? value, int number) { _isNull = value; _isThere = number; } public bool AreOne() => ReferenceEquals(_isNull, _isThere); }

internal sealed class OfDotnet { private readonly char[] _isThere; private readonly int[] _isNull; public OfDotnet(int[][] rows, int value) { _isThere = value.ToString(System.Globalization.CultureInfo.InvariantCulture).ToCharArray(); _isNull = Array.Find(rows, r => r.Length > value); } public int Length() => _isThere.Length + _isNull.Length; }

internal readonly struct Unfilled { private readonly int[] _isNull; public Unfilled(int size) { _isNull = new int[size]; } public int Length() => _isNull.Length; }

internal sealed class GivenToAFunction { private int[] _isNull = [1]; private void Set(int[] items) => _isNull = items; public Action<int[]> Setter() => Set; public int Length() => _isNull.Length; }

internal sealed class GivenToALambda { private int[] _isNull = [1]; public Action<int[]> Setter() => items => _isNull = items; public int Length() => _isNull.Length; }

internal sealed class WrittenByAnExpression { private int[] IsNull { get; set; } = [1]; public static System.Linq.Expressions.Expression<Func<WrittenByAnExpression>> Cleared() => () => new WrittenByAnExpression { IsNull = null }; public int Length() => IsNull.Length; }

internal sealed class ReadTooEarly { private readonly int[] _isNull, _isThere; public ReadTooEarly() { _isNull = _isThere; _isThere = [1]; } public int Length() => _isNull.Length + _isThere.Length; }

internal sealed class AskedTooEarly { private readonly int[] _isNull, _isNullToo, _isThere; public AskedTooEarly() { _isThere = [2]; _isNull = Get(); _isNullToo = [1]; } private int[] Get() => _isNullToo; public int Length() => _isNull.Length + _isNullToo.Length + _isThere.Length; }

internal abstract class BeginsAtOnce { protected BeginsAtOnce() { Begin(); } protected abstract void Begin(); }

internal sealed class BegunByItsBase : BeginsAtOnce { private int[] _isNull, _isNullToo; public BegunByItsBase() { _isNullToo = [1]; _isNull ??= [1]; } protected override void Begin() => _isNull = _isNullToo; public int Length() => _isNull.Length + _isNullToo.Length; }

internal abstract class OnlyBegins { protected int Number { get; } protected OnlyBegins(int number) { Number = number; } }

internal sealed class BehindItsBase : OnlyBegins { private readonly int[] _isThere; public BehindItsBase(int value) : base(value) { _isThere = [value]; } public int Length() => _isThere.Length + Number; }

internal sealed class OfAThread { [ThreadStatic] private static int[] s_isNull; private static readonly int[] s_isThere = [1]; private readonly int[] _isNull, _isThere; static OfAThread() { s_isNull = [2]; } public OfAThread() { _isNull = s_isNull; _isThere = s_isThere; } public int Length() => _isNull.Length + _isThere.Length; }

[System.Runtime.InteropServices.StructLayout(System.Runtime.InteropServices.LayoutKind.Explicit)]
internal sealed class InOnePlace { [System.Runtime.InteropServices.FieldOffset(0)] private int[] _isNull = [1]; [System.Runtime.InteropServices.FieldOffset(0)] private int[] _isNullToo = [2]; public void Clear() => _isNullToo = null; public int Length() => _isNull.Length; }

[AttributeUsage(AttributeTargets.Class)]
internal sealed class MarkedWithAttribute : Attribute { private readonly int[] _isNull; internal MarkedWithAttribute(int[] rows) { _isNull = rows; } public int Length() => _isNull.Length; }

internal sealed class HandedOverInside { private readonly int[] _isThere, _isNull; private HandedOverInside(int[] items, int[] others) { _isThere = items; _isNull = others; } public static HandedOverInside Make() => new([1], [2]); public static HandedOverInside MakeOther(int[] others) => new([1], others); public int Length() => _isThere.Length + _isNull.Length; }

internal sealed class FilledByAHelper
{
    private int[] _isThereUnseen, _isThereUnseenToo, _isNull;
    public FilledByAHelper(int size) { Begin(size); _isThereUnseenToo = [size]; }
    private void Begin(int size) { _isThereUnseen = new int[size]; if (_isThereUnseen.Length > 3) _isNull = _isThereUnseen; }
    public int Length() => _isThereUnseen.Length + _isThereUnseenToo.Length + _isNull.Length;
}

internal class Noted { private static readonly List<Noted> s_all = []; protected Noted() { Note(); } private void Note() => s_all.Add(this); public static int Count => s_all.Count; }

internal sealed class NotedByItsBase : Noted { private readonly int[] _isNull; public NotedByItsBase(int value) { _isNull = [value]; } public int Length() => _isNull.Length; }

internal sealed class NotedByAnotherName
{
    private static readonly List<NotedByAnotherName> s_all = [];
    private readonly int[] _isThere, _isNull;
    public NotedByAnotherName(int value) { _isThere = [value]; s_all.Add(Same()); _isNull = [value]; }
    private NotedByAnotherName Same() => this;
    public int Length() => _isThere.Length + _isNull.Length + s_all.Count;
}

internal sealed class GoneEarly
{
    private readonly string _isThere;
    private readonly int[] _isNull;
    public GoneEarly(int size) { _isThere = "none"; _isNull = new int[size]; }
    ~GoneEarly() => s_last = _isThere.Length + _isNull.Length;
    private static int s_last;
    public static int Last => s_last;
}

internal sealed class GoneEarlyBelow : GoneBase { private readonly int[] _isNull; public GoneEarlyBelow(int[] values) : base(values[0]) { _isNull = [1]; } protected override int Length() => _isNull.Length; }

internal abstract class GoneBase { private readonly int _number; protected GoneBase(int number) { _number = 1 / number; } ~GoneBase() => Console.WriteLine(Length() + _number); protected abstract int Length(); }

internal sealed class BeforeItsRates
{
    public static readonly BeforeItsRates First = new();
    private static readonly int[] s_isNull = [7, 19], s_isThereUnseen = [3];
    private readonly int[] _isNull, _isThere;
    private BeforeItsRates() { _isNull = s_isNull; _isThere = [1]; }
    public int Length() => _isNull.Length + _isThere.Length + s_isThereUnseen.Length;
}

internal sealed class AfterItsRates
{
    private static readonly int[] s_isThere = [7, 19];
    public static readonly AfterItsRates First = new();
    private readonly int[] _isThere;
    private AfterItsRates() { _isThere = s_isThere; }
    public int Length() => _isThere.Length;
}

internal sealed class ShownInAVariable
{
    private static int s_seen;
    private readonly int[] _isThere, _isNull;
    public ShownInAVariable(int value) { _isThere = [value]; ShownInAVariable me = this; Look(ref me); _isNull = [value]; }
    private static void Look(ref ShownInAVariable one) => s_seen = one.Length();
    public int Length() => _isThere.Length + _isNull.Length + s_seen;
}

/// <summary>Others can derive from it, and compute something for <c>base()</c> that fails.</summary>
internal class OpenWithAFinalizer { private readonly string _isNull = "none"; ~OpenWithAFinalizer() => Console.WriteLine(_isNull.Length); }

internal static class OnlyHere
{
    public static int Length(int size) => new GoneBelow(size).Length() + new GoneBefore(size).Length() + new NeverGone(size).Length();

    private abstract class GoneAbove { private readonly int[] _isNull; protected GoneAbove(int size) { _isNull = new int[size]; } public int Length() => _isNull.Length; }

    private sealed class GoneBelow : GoneAbove { public GoneBelow(int size) : base(size) { } ~GoneBelow() => Console.WriteLine(Length()); }

    private abstract class NeverBegun { private readonly string _isNull = "none"; private readonly int _number; protected NeverBegun(int number) { _number = number; } public int Length() => _isNull.Length + _number; }

    private sealed class GoneBefore : NeverBegun { public GoneBefore(int size) : base(100 / size) { } ~GoneBefore() => Console.WriteLine(Length()); }

    private abstract class WithoutAFinalizer { private readonly string _isThere = "none"; private readonly int _number; protected WithoutAFinalizer(int number) { _number = number; } public int Length() => _isThere.Length + _number; }

    private sealed class NeverGone : WithoutAFinalizer { public NeverGone(int size) : base(100 / size) { } }
}

// ---- a constructor that hands its object to a method before it has filled it ----

internal sealed class ShownToAStaticMethod { private readonly int[] _isThere, _isNull; public int Count { get; } public ShownToAStaticMethod(int value) { _isThere = [value]; Count = LengthOf(this); _isNull = [value]; } private static int LengthOf(ShownToAStaticMethod one) => one._isThere.Length + one._isNull.Length; }

internal sealed class ShownBehindANumber { private readonly int[] _isNull; public int Count { get; } public ShownBehindANumber(bool isAll) { Count = LengthOf(isAll, this); _isNull = [1]; } private static int LengthOf(bool isAll, ShownBehindANumber one) => isAll ? one._isNull.Length : 0; }

internal sealed class OnlyCountedByAStaticMethod { private readonly int[] _isThereUnseen; private int _count; public OnlyCountedByAStaticMethod(int value) { Count(this); _isThereUnseen = [value]; } private static void Count(OnlyCountedByAStaticMethod one) => one._count++; public int Length() => _isThereUnseen.Length + _count; }

internal sealed class ShownLater { private static int s_seen; private readonly int[] _isNull; public ShownLater(int value) { ShownLater me = null; ref ShownLater place = ref me; me = this; Look(ref place); _isNull = [value]; } private static void Look(ref ShownLater one) => s_seen = one.Length(); public int Length() => _isNull.Length + s_seen; }

internal sealed class ShownByItself { private static readonly List<ShownByItself> s_all = []; private readonly int[] _isThere; private ShownByItself(int[] items) { _isThere = items; s_all.Add(this); } public ShownByItself() : this([1]) { } public int Length() => _isThere.Length + s_all.Count; }

internal sealed class HeardByItsBase : System.Diagnostics.Tracing.EventListener { private readonly List<string> _isNull; public HeardByItsBase() { _isNull = []; } protected override void OnEventSourceCreated(System.Diagnostics.Tracing.EventSource eventSource) => _isNull.Add(eventSource.Name); }

internal sealed class GoneInAHelper { private static int s_last; private readonly string _isNull; private int _share; public GoneInAHelper(int size) { Begin(size); _isNull = "none"; } private void Begin(int size) => _share = 100 / size; ~GoneInAHelper() => s_last = _isNull.Length + _share; public static int Last => s_last; }

internal sealed class FillsOnlyAnother { private int[] _isNull; public FillsOnlyAnother(FillsOnlyAnother other) { other._isNull = [1]; } public int Length() => _isNull.Length; }

// ---- other ways for a value ----

internal sealed class AskedByANegation { private readonly int[] _isThere; public AskedByANegation(int[] items) { bool isMissing = items == null, hasItems = !isMissing; if (hasItems) _isThere = items; else _isThere = [1]; } public int Length() => _isThere.Length; }

internal sealed class AskedAsAnotherType { private readonly object _isThere; public AskedAsAnotherType(object value) { string text = value as string; if (text == null) throw new ArgumentException("No text."); _isThere = value; } public override string ToString() => _isThere.ToString(); }

internal sealed class CalledBefore { private readonly string _isThere; public int Count { get; } public CalledBefore(string text) { Count = text.IndexOf('.'); _isThere = text; } public int Length() => _isThere.Length; }

internal sealed class FilledInATryWithAFinally { private readonly int[] _isThereUnseen; public int Count { get; } public FilledInATryWithAFinally(int value) { try { _isThereUnseen = [value]; value = 100 / value; } finally { Count++; } } public int Length() => _isThereUnseen.Length; }

internal sealed class TakenByALocalFunction { private readonly int[] _isThere; public TakenByALocalFunction(int value) { int[] items = [value]; _isThere = Get(); int[] Get() => items; } public int Length() => _isThere.Length; }

internal sealed class ClearedByADefault { private int[] _isNull = [1]; public void Clear() => Clear(ref _isNull); private static void Clear<T>(ref T one) => one = default; public int Length() => _isNull.Length; }

internal sealed class OutOfARef { private readonly int[] _isNull; public OutOfARef(ref int[] items) { _isNull = items; } public int Length() => _isNull.Length; }

internal sealed class OutOfAPair { private readonly int[] _isNull; public OutOfAPair((int[] Items, int Number) pair) { _isNull = pair.Items; } public int Length() => _isNull.Length; }

internal ref struct Holder { public ref int[] Place; }

internal sealed class HeldByAStruct { private int[] _isNull = [1]; public void Clear() { Holder holder = default; holder.Place = ref _isNull; holder.Place = null; } public int Length() => _isNull.Length; }

internal interface ISetter { void Set(int[] items); }

internal sealed class SetByAnInterface : ISetter { private int[] _isNull = [1]; void ISetter.Set(int[] items) => _isNull = items; public int Length() => _isNull.Length; }

internal static class OnlyHereToo
{
    [Marked([1])] public static int Count => 1;

    [AttributeUsage(AttributeTargets.Property)]
    private sealed class MarkedAttribute : Attribute { private readonly int[] _isNull; public MarkedAttribute(int[] items) { _isNull = items; } public int Length() => _isNull.Length; }
}

#nullable enable annotations
internal sealed class GivenWithAMark { private readonly int[]? _any = [1];
#nullable disable
    private readonly int[] _isNull, _isNullToo, _isThere;
#nullable enable annotations
    public GivenWithAMark(int[] items, int[]? more, GivenWithAMark other)
#nullable disable
    { _isThere = items; _isNull = more; _isNullToo = other._any; }
    public int Length() => _isNull.Length + _isNullToo.Length + _isThere.Length;
}

// ---- static fields ----

internal static class NeverFilled { private static int[] s_isNull; public static void Set() => s_isNull = [1]; public static int Length() => s_isNull.Length; }

internal static class FilledOnOneStaticWay { private static readonly int[] s_isNull, s_isThere; static FilledOnOneStaticWay() { s_isThere = [2]; if (Environment.ProcessorCount > 3) s_isNull = [1]; } public static int Length() => s_isNull.Length + s_isThere.Length; }

internal static class AskedByAnotherClass { public static readonly int Count = AsksAnotherClass.Count; public static readonly int[] IsNull = [1]; }

internal static class AsksAnotherClass { public static readonly int Count = AskedByAnotherClass.IsNull.Length; }

internal static class AskedByAnObject
{
    private static readonly string s_text = string.Concat("rates: ", new Named());
    private static readonly int[] s_isNull = [1];
    public static int Length() => s_text.Length + s_isNull.Length;
    private sealed class Named { public override string ToString() => s_isNull.Length + " rates"; }
}

internal static class AskedByAnOverride
{
    private static readonly int s_count = Counter.Current.Count();
    private static readonly int[] s_isNull = [1];
    public static int Length() => s_count + s_isNull.Length;
    internal abstract class Counter { public static Counter Current { get; set; } public abstract int Count(); }
    internal sealed class OfRates : Counter { public override int Count() => s_isNull.Length; }
}

internal static class AskedOnOneStaticWay
{
    private static readonly int s_count;
    private static readonly int[] s_isNull, s_isThereUnseen;
    static AskedOnOneStaticWay()
    {
        if (Environment.ProcessorCount > 3) { s_isNull = [1]; s_count = Count(); }
        else { s_count = Count(); s_isNull = [2]; }
        s_isThereUnseen = [3];
    }
    private static int Count() => s_isNull.Length;
    public static int Length() => s_count + s_isThereUnseen.Length;
}

// ---- a write counts only when it is certain that it goes to this field of this object, and has been done when somebody can look ----

internal sealed class FillsAnotherByOut { private int[] _isNull; public FillsAnotherByOut() { _isNull = [1]; } public FillsAnotherByOut(FillsAnotherByOut other) { Fill(out other._isNull); } private static void Fill(out int[] items) => items = [2]; public int Length() => _isNull.Length; }

internal sealed class FillsItselfOrAnother { private int[] _isNull; public FillsItselfOrAnother() { _isNull = [1]; } public FillsItselfOrAnother(FillsItselfOrAnother other) { FillsItselfOrAnother to = other ?? this; to._isNull = [2]; } public int Length() => _isNull.Length; }

internal sealed class FillsOneOfTwo { private int[] _isNull, _isNullToo; public FillsOneOfTwo(bool isFirst) { Fill(out (isFirst ? ref _isNull : ref _isNullToo)); } private static void Fill(out int[] items) => items = [1]; public int Length() => _isNull.Length + _isNullToo.Length; }

internal sealed class TakesFromItself { private readonly int[] _isNull, _isThere; public TakesFromItself(TakesFromItself other) { TakesFromItself from = other ?? this; _isNull = from._isThere; _isThere = [1]; } public int Length() => _isNull.Length + _isThere.Length; }

internal sealed class ShownWhileItIsFilled { private readonly int[] _isNull; public static ShownWhileItIsFilled Last { get; private set; } public ShownWhileItIsFilled(int size) { Fill(out _isNull, this, size); } private static void Fill(out int[] items, ShownWhileItIsFilled one, int size) { Last = one; items = new int[size]; } public int Length() => _isNull.Length; }

internal static class Bell { public static Action Ring { get; set; } = static () => { }; }

internal sealed class FilledBehindABell
{
    private static readonly int[] s_isThere, s_isNull;
    private readonly int[] _isThere, _isNull;
    static FilledBehindABell() { s_isThere = [1]; Bell.Ring(); s_isNull = [2]; }
    public FilledBehindABell() { _isThere = s_isThere; _isNull = s_isNull; }
    public int Length() => _isThere.Length + _isNull.Length;
}

internal sealed class FilledByACall { private static readonly int[] s_isNull = Filled(); private static int[] Filled() => [1]; public static int Length() => s_isNull.Length; }

internal sealed class ClearedInACondition
{
    private readonly int[] _isNull;
    public ClearedInACondition(int value)
    {
        int[] items = [1];
        try { value = 100 / value; }
        catch (DivideByZeroException) when (HasAny(items = null)) { throw; }
        catch (DivideByZeroException) { value = 1; }
        _isNull = items;
    }
    private static bool HasAny(int[] items) => items != null;
    public int Length() => _isNull.Length;
}

internal sealed class FilledByItsSetter { private int[] IsThereUnseen { get; set; } public FilledByItsSetter() { IsThereUnseen = [1]; } public int Length() => IsThereUnseen.Length; }

internal interface IClears { static abstract void Clear(ref int[] items); }

internal readonly struct ClearsAll : IClears { public static void Clear(ref int[] items) => items = null; }

internal sealed class ClearedByATypeParameter { private int[] _isNull = [1]; public void Clear<T>() where T : struct, IClears => T.Clear(ref _isNull); public int Length() => _isNull.Length; }

internal static class OfEachType<T> { private static int[] s_isNull; private static readonly int[] s_isThere = [3]; static OfEachType() { if (typeof(T) == typeof(int)) OfEachType<string>.s_isNull = [1]; else s_isNull = [2]; } public static int[] Items => s_isNull; public static int Length() => s_isThere.Length; }

internal sealed class OutOfAnotherType { private readonly int[] _isNull = OfEachType<int>.Items; public int Length() => _isNull.Length; }

internal static class RowByRow { public static IEnumerable<int[]> Rows(int[] first) { yield return first ?? [1]; } }

/// <summary>Each of these finds null in a field that has the name for it, and .NET throws a <c>NullReferenceException</c>.</summary>
internal static class FoundNull
{
    public static int InAnotherObject() => new FillsAnotherByOut(new FillsAnotherByOut()).Length();

    public static int InItselfOrAnother() => new FillsItselfOrAnother(new FillsItselfOrAnother()).Length();

    public static int InTheOtherField() => new FillsOneOfTwo(true).Length();

    public static int InItself() => new TakesFromItself(null).Length();

    public static int WhileItWasFilled() { try { return new ShownWhileItIsFilled(-1).Length(); } catch (OverflowException) { return ShownWhileItIsFilled.Last.Length(); } }

    public static int BehindABell() { FilledBehindABell early = null; Bell.Ring = () => early = new(); _ = new FilledBehindABell(); return early.Length(); }

    public static int BehindACondition() => new ClearedInACondition(0).Length();

    public static int BehindATypeParameter() { var one = new ClearedByATypeParameter(); one.Clear<ClearsAll>(); return one.Length(); }

    public static int InAnotherType() => new OutOfAnotherType().Length();

    public static int BeforeTheFirstRow() { using IEnumerator<int[]> rows = RowByRow.Rows(null).GetEnumerator(); return rows.Current.Length; }
}
