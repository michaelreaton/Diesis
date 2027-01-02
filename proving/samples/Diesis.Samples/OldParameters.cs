// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;

#nullable disable
namespace Diesis.Samples.OldParameters;

/// <summary>Parameters of code without <c>#nullable</c>. The name of each one says whether the code asks if it is null, or whether it only takes what it gets.</summary>
internal static class Questions
{
    public static int Length(int[] asked) => asked == null ? -1 : asked.Length;

    public static int LengthIfAny(int[] asked) => asked?.Length ?? -1;

    public static int[] OrNone(int[] asked) => asked ?? [];

    public static int LengthOfCopy(int[] asked) { int[] copy = asked; copy ??= []; return copy.Length; }

    public static bool IsThere(int[] asked) => asked is not null;

    public static int Checked(int[] asked) { ArgumentNullException.ThrowIfNull(asked); return asked.Length; }

    public static int CheckedByHand(int[] asked) { if (asked == null) throw new ArgumentException("nothing is there", nameof(asked)); return asked.Length; }

    public static bool IsNothing(string asked) => string.IsNullOrEmpty(asked);

    public static bool IsSame(int[] asked) => ReferenceEquals(asked, null);

    public static int ByAnother(int[] asked) => 1 + Length(asked);

    public static int ByAnotherTwice(int[] taken, int[] asked) => taken.Length + ByAnother(asked);

    public static int Only(int[] taken) => taken.Length;

    public static int Sum(int[] taken) { int sum = 0; foreach (int item in taken) sum += item; return sum; }

    public static int AfterUse(int[] taken) { int length = taken.Length; return taken == null ? -1 : length; }

    public static int[] Same(int[] taken) => taken;

    public static int Put(int[] asked, int[] taken) { asked ??= taken; return asked.Length; }

    public static bool IsNothingInGenericCode(int[] asked) => MoreQuestions.IsNothing(asked);

    public static int ThroughAVariable(int[] asked, int[] taken) { int[] one = taken; if (taken.Length > 2) one = asked; return one == null ? -1 : one.Length; }
}

/// <summary>The same for methods that have no model for another reason, or not the same one in Debug and Release, or of which only the question is tested.</summary>
internal static class MoreQuestions
{
    public static int Number(string asked) => asked switch { "one" => 1, "two" => 2, "three" => 3, "four" => 4, "five" => 5, "six" => 6, "seven" => 7, _ => 0 };

    public static int InTurns(int[] asked, int left) => left == 0 ? 0 : InOtherTurns(left - 1, asked);

    private static int InOtherTurns(int left, int[] asked) => left > 5 && asked == null ? 7 : InTurns(asked, left);

    public static Func<int> Later(int[] asked) => () => asked == null ? 0 : asked.Length;

    public static Func<int> LaterButChecked(int[] asked) { if (asked == null) throw new ArgumentException("nothing is there", nameof(asked)); return () => asked.Length; }

    public static int Inside(int[] asked, int[] taken) { return Get() + taken.Length; int Get() => asked == null ? 0 : asked.Length; }

    public static IEnumerable<int> OneByOne(int[] asked) { if (asked == null) yield break; foreach (int item in asked) yield return item; }

    public static bool IsNothing<T>(T asked) => asked == null;

    public static void Close(IDisposable asked) { using (asked) Console.WriteLine(); }

    public static bool IsAnother(int[] taken) { int[] other = Questions.Same([1]); return other == null || other == taken; }

    public static bool IsPlace(ref int[] taken) => taken == null;

    public static bool IsPlaceToRead(in int[] taken) => taken == null;

    public static int BehindAnother(int[] asked) => Questions.Same(asked) == null ? -1 : 1;

    public static int ByALambda(int[] taken, int[] asked) { Func<int[], int[], int> length = static (one, other) => other == null ? -1 : one.Length; return length(taken, asked); }

    public static int ByAComparer(Name asked) => EqualityComparer<Name>.Default.Equals(asked, null) ? 1 : 2;

    public static int ComparedWithAnother(Name taken, Name takenToo) => EqualityComparer<Name>.Default.Equals(taken, takenToo) ? 1 : 2;

    public static int ByAnyComparer(IEqualityComparer<Name> taken, Name asked) => taken.Equals(asked, null) ? 1 : 2;

    internal sealed record Name(int Number);
}

internal sealed class Kept
{
    private int[] _items, _others;
    public Kept(int[] asked, int[] taken) { _items = asked; _others = taken; if (_items == null) throw new ArgumentNullException(nameof(asked)); }
    public int Length() => _items.Length + _others.Length;
    public bool HasOthers => _others != null;
    public void Set(int[] asked) { if (asked != null) _items = asked; }
    public static bool operator ==(Kept asked, Kept askedToo) => asked is null ? askedToo is null : asked.Equals(askedToo);
    public static bool operator !=(Kept asked, Kept askedToo) => !(asked == askedToo);
    public override bool Equals(object tested) => tested is Kept other && other._items == _items;
    public override int GetHashCode() => _items.Length;
}
