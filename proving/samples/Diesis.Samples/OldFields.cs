// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Runtime.CompilerServices;

#nullable disable
namespace Diesis.Samples.OldFields;

/// <summary>Fields of code without <c>#nullable</c>. The name of each one says whether the code of this assembly shows that it is null at some time.</summary>
internal sealed class FilledOnOneWay { public int[] IsNull, IsThere = new int[3]; public FilledOnOneWay(bool fill) { if (fill) IsNull = [1, 2]; } public int Length() => IsNull.Length + IsThere.Length; }

internal sealed class LeavesEarly { public int[] IsNull; public LeavesEarly(int value) { if (value < 0) return; IsNull = [value]; } public int Length() => IsNull.Length; }

internal sealed class ThrowsEarly { public int[] IsThere; public ThrowsEarly(int value) { if (value < 0) throw new InvalidOperationException(); IsThere = [value]; } public int Length() => IsThere.Length; }

internal sealed class FilledOnBothWays { public int[] IsThere; public FilledOnBothWays(int value) { if (value < 0) IsThere = new int[2]; else { for (int i = 0; i < 3; i++) value += i; IsThere = [value]; } } public int Length() => IsThere.Length; }

internal sealed class FilledInATry { public int[] IsThere; public FilledInATry(int value) { IsThere = [1]; try { IsThere = [100 / value]; } catch (DivideByZeroException) { value = 1; } } public int Length() => IsThere.Length; }

internal sealed class AfterACatch { public int[] IsNull; public AfterACatch(int value) { int[] items = null; try { items = [100 / value]; } catch (DivideByZeroException) { } IsNull = items; } public int Length() => IsNull.Length; }

internal sealed class InACatch { public int[] IsNull = [1]; public void Set(int value) { int[] items = null; try { value = 100 / value; items = [value]; value = 100 / value; } catch (DivideByZeroException) { IsNull = items; } } public int Length() => IsNull.Length; }

internal sealed class KnownInACatch { public int[] IsThere; public KnownInACatch(int value) { int[] items = [1], none = null; try { items = [100 / value]; } catch (DivideByZeroException) { } if (none == null) IsThere = items; else IsThere = [2]; } public int Length() => IsThere.Length; }

internal sealed class ClearedInAFinally { public int[] IsNull = [1]; public void Set(int value) { int[] items = [1]; try { items = [100 / value]; } finally { if (value > 3) items = null; } IsNull = items; } public int Length() => IsNull.Length; }

internal sealed class FilledInAFinally { public int[] IsThere = [1]; public void Set(int value) { int[] items = null; try { value = 100 / value; } finally { items = [value]; } IsThere = items; } public int Length() => IsThere.Length; }

internal sealed class FillsAnother { public int[] IsNull; public FillsAnother(FillsAnother other) { if (other != null) other.IsNull = [1]; } public int Length() => IsNull.Length; }

internal sealed class GivesNullToItself { public int[] IsNull; public GivesNullToItself(int[] items) { IsNull = items; } public GivesNullToItself() : this(null) { } public int Length() => IsNull.Length; }

internal sealed class GivesOneToItself { public int[] IsThere; public GivesOneToItself(int[] items) { IsThere = items; } public GivesOneToItself() : this([1]) { } public int Length() => IsThere.Length; }

internal sealed class Shown { public int[] IsNull; public Shown() { Look(in IsNull); } private static void Look(in int[] items) => _ = items; public int Length() => IsNull.Length; }

internal sealed class FilledByOut { public int[] IsThere; public FilledByOut(int value) { Fill(out IsThere, value); } private static void Fill(out int[] items, int value) => items = [value]; public int Length() => IsThere.Length; }

[CompilerGenerated]
internal sealed class WrittenByATool { public int[] IsNull; public int Length() => IsNull.Length; }

internal sealed class NullFirst { public int[] IsNull = [1]; public void Set(bool clear) { IsNull = clear ? null : [1]; } public int Length() => IsNull.Length; }

internal sealed class NullSecond { public int[] IsNull = [1]; public void Set(bool fill) { IsNull = fill ? [1] : null; } public int Length() => IsNull.Length; }

internal sealed class NullInAVariable { public int[] IsNull = [1]; public void Clear(int value) { int[] items = null; if (value > 5) items = [value]; IsNull = items; } public int Length() => IsNull.Length; }

internal sealed class NullByAMethod { public int[] IsNull = [1]; public void Set(int[] items) { IsNull = items; } public void Clear() => Hand(null); private void Hand(int[] items) => Set(items); public int Length() => IsNull.Length; }

internal sealed class GivenBack { public int[] IsNull; public GivenBack(int value) { IsNull = Find(value); } private static int[] Find(int value) { if (value > 2) return new int[2]; return null; } public int Length() => IsNull.Length; }

internal sealed class GivenBackByTwo { public int[] IsNull; public GivenBackByTwo(int value) { IsNull = Look(value); } private static int[] Look(int value) => value > 9 ? [value] : Find(value); private static int[] Find(int value) { int[] items = null; if (value > 2) items = [value]; return items; } public int Length() => IsNull.Length; }

internal sealed class NoneGivenBack { public int[] IsThere; public NoneGivenBack(int value) { IsThere = Find(value); } private static int[] Find(int value) { if (value > 2) return new int[2]; return [value]; } public int Length() => IsThere.Length; }

/// <summary>A method that gives back what it was given: null goes through it, and something else, too.</summary>
internal static class Echo
{
    public static int[] Same(int[] items) => items;
    public static T Any<T>(T one) => one;
    public static int[] Twice(int[] items) { int[] same = Any(items); return Same(same); }
    public static int[] When(bool isFirst, int[] items, int[] others) => isFirst ? items : others;
}

internal sealed class ThroughAMethod { public int[] IsNull, IsThere; public ThroughAMethod() { IsNull = Echo.Same(null); IsThere = Echo.Same([1]); } public int Length() => IsNull.Length + IsThere.Length; }

internal sealed class ThroughThreeMethods { public int[] IsNull = [1], IsThere; public ThroughThreeMethods() { IsThere = Echo.Twice([2]); } public void Clear() => IsNull = Echo.Twice(null); public int Length() => IsNull.Length + IsThere.Length; }

internal sealed class OnOneWay { public int[] IsNull, IsThere; public OnOneWay(bool clear) { IsNull = Echo.When(clear, null, [1]); IsThere = Echo.When(clear, [1], [2]); } public int Length() => IsNull.Length + IsThere.Length; }

internal sealed class FoundAndHandedOn { public int[] IsNull; public FoundAndHandedOn(int value) { IsNull = Echo.Any(Find(value)); } private static int[] Find(int value) => value > 2 ? [value] : null; public int Length() => IsNull.Length; }

internal sealed class AskedBehindAMethod { public int[] IsNull, IsThere = [1]; public AskedBehindAMethod(int[] items) { IsNull = items; } public bool HasNone() => Echo.Same(IsNull) == null; public int Length() => Echo.Same(IsThere).Length; }

internal sealed record OldStamp(int[] IsNull, int Number) { public OldStamp Empty() => this with { IsNull = null }; public int Length() => IsNull.Length; }

internal sealed class AskedInASwitch { public int[] IsNull; public AskedInASwitch(int[] items) { IsNull = items; } public int Length() => IsNull switch { null => -1, _ => IsNull.Length }; public int Count() => IsNull.Length; }

internal sealed class AskedInAVariable { public int[] IsNull; public AskedInAVariable(int[] items) { IsNull = items; } public int Length() { int[] items = IsNull; return items == null ? -1 : items.Length; } public int Count() => IsNull.Length; }

internal sealed class AskedWithAnother { public int[] IsNull; public AskedWithAnother(int[] items) { IsNull = items; } public int Length(int more) => (IsNull ?? new int[more & 3]).Length; }

internal sealed class AskedByAMethod { public string IsNull; public AskedByAMethod(string text) { IsNull = text; } public bool HasNone() => string.IsNullOrEmpty(IsNull); }

internal sealed class AskedAtOnce { public int[] IsNull; public AskedAtOnce(int[] items) { IsNull = items; } public int Length() { ArgumentNullException.ThrowIfNull(IsNull); return IsNull.Length; } }

internal sealed class AskedInAType<T> { private readonly int[] _isNull; public AskedInAType(int[] items) { _isNull = items; } public int[] Items => _isNull; public T IsThere; public int Length() => Items == null ? -1 : Items.Length; }

internal sealed class ComparedWithAnother { public int[] IsThere = [1], IsThereToo = [2]; public bool AreOne() => IsThere == IsThereToo; public bool IsOne(int[] items) => items == IsThere; public bool WithNull() => IsOne(null); }

internal sealed class NumbersOnly { public int IsThere; public bool IsThereToo; public int Value() => IsThereToo ? IsThere : -1; }

/// <summary>That one of these has null says nothing about one of another type.</summary>
internal sealed class OfAnyType<T> where T : class { public T IsThereForAll; public OfAnyType(T one) { IsThereForAll = one; } public static OfAnyType<string> None() => new(null); public bool HasOne() => IsThereForAll != null; }
