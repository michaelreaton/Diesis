// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;

namespace Diesis.Samples.Memory;

/// <summary>A counter that tells others when it changes.</summary>
public sealed class Counter
{
    private int _count;

    /// <summary>An event whose <c>add</c> and <c>remove</c> C# writes itself.</summary>
    public event Action<int>? Changed;

    /// <summary>One that keeps the last three in a field of its own.</summary>
    public event Action<int>? Added
    {
        add => _added += value;
        remove => _added -= value;
    }

    private Action<int>? _added;

    /// <summary>How many methods are told.</summary>
    public int Told => Changed?.GetInvocationList().Length ?? 0;

    /// <summary>Whether nobody is told.</summary>
    public bool IsAlone => Changed is null && _added is null;

    public int Add(int more)
    {
        _count += more;
        Changed?.Invoke(_count);
        return _count;
    }

    public void Keep(int count) => _count = count;
}

/// <summary>Delegates as values: put together, taken away, compared and listed.</summary>
public static class DelegatesAsValues
{
    private static int Twice(int x) => 2 * x;

    private static int Next(int x) => x + 1;

    /// <summary>An instance with methods for delegates.</summary>
    private sealed class Scale(int by)
    {
        public int Of(int x) => by * x;
    }

    private sealed class Kept<T>(Func<T, int> of)
    {
        private readonly Func<T, int> _of = of;

        public int Of(T one) => _of(one);
    }

    /// <summary>What stands in the field is a method for texts in one object, and one for pairs in the other.</summary>
    public static int OfTwoKinds(string text, int a, int b) => new Kept<string>(static t => t.Length).Of(text) + new Kept<(int, int)>(static p => p.Item1 - p.Item2).Of((a, b));

    public static Func<int, int>? Joined(Func<int, int>? a, Func<int, int>? b) => a + b;

    public static Func<int, int>? Without(Func<int, int>? a, Func<int, int>? b) => a - b;

    public static bool AreSame(Func<int, int>? a, Func<int, int>? b) => a == b;

    /// <summary>Two delegates of one method are equal, and two objects with the same method are not.</summary>
    public static (bool, bool, bool, bool) Compared(int by)
    {
        var scale = new Scale(by);
        var other = new Scale(by);
        Func<int, int> first = scale.Of, second = scale.Of, third = other.Of, fourth = Twice;
        return (first == second, first == third, first.Equals(fourth), (first + fourth).Equals(second + new Func<int, int>(Twice)));
    }

    /// <summary>The last place counts, and the order of the rest stays.</summary>
    public static (int, bool, bool) TakenAway(bool isFirst)
    {
        Func<int, int> twice = Twice, next = Next, all = twice + next + twice + next;
        Func<int, int>? left = all - (isFirst ? twice : next);
        Delegate[] calls = left!.GetInvocationList();
        return (calls.Length, calls[0].Equals(twice), calls[^1].Equals(twice));
    }

    /// <summary>Several at once are taken away only where they stand side by side.</summary>
    public static (int, int, bool) SeveralTakenAway()
    {
        Func<int, int> twice = Twice, next = Next;
        Func<int, int> all = twice + next + next;
        return ((all - (twice + next))!.GetInvocationList().Length, (all - (next + twice))!.GetInvocationList().Length, all - all is null);
    }

    public static int HowMany(Func<int, int>? calls)
    {
        int count = 0;
        if (calls is not null)
            foreach (Delegate _ in calls.GetInvocationList()) count++;
        return count;
    }

    public static object? LastTarget(Func<int, int> calls) => calls.Target;

    public static bool HasTarget(int by)
    {
        var scale = new Scale(by);
        Func<int, int> of = scale.Of, twice = Twice;
        return ReferenceEquals((twice + of).Target, scale) && (of + twice).Target is not Scale;
    }

    public static int Enumerated(Func<int, int>? calls)
    {
        int sum = 0;
        foreach (Func<int, int> one in Delegate.EnumerateInvocationList(calls)) sum = (31 * sum) + (one.Target is null ? 1 : 2);
        return sum;
    }

    public static bool IsOne(Func<int, int> calls) => calls.HasSingleTarget;

    /// <summary>Two types of delegates cannot be one.</summary>
    public static Delegate? OfTwoTypes(Func<int, int>? a, Action? b) => Delegate.Combine(a, b);

    public static Delegate? OfTwoTypesAway(Func<int, int>? a, Action? b) => Delegate.Remove(a, b);

    public static Delegate? AllAway(Func<int, int>? a, Func<int, int>? b) => Delegate.RemoveAll(a, b);

    public static Delegate? OfMany(Func<int, int>?[] many) => Delegate.Combine(many);

    public static bool SameHash(int by)
    {
        var scale = new Scale(by);
        Func<int, int> first = scale.Of, second = scale.Of;
        return first.GetHashCode() == second.GetHashCode();
    }
}

internal interface IStep
{
    static abstract int Next(int n);
}

internal readonly struct ByOne : IStep
{
    public static int Next(int n) => n + 1;
}

internal readonly struct ByTen : IStep
{
    public static int Next(int n) => n + 10;
}

internal static class KeptStep<T> where T : IStep
{
    public static readonly Func<int, int> Step = T.Next;
}

/// <summary>Delegates of static methods that an interface names and a type has.</summary>
internal static class TakenByType
{
    private static int Of<T>(int n) where T : IStep { Func<int, int> step = T.Next; return step(n); }
    private static int Given(Func<int, int> step, int n) { int sum = 0; for (int i = 0; i < (n & 7); i++) sum = step(sum); return sum; }
    private static int OfGiven<T>(int n) where T : IStep => Given(T.Next, n);

    public static int Both(int n) => Of<ByOne>(n) + (1000 * Of<ByTen>(n));
    public static int BothGiven(int n) => OfGiven<ByOne>(n) + (1000 * OfGiven<ByTen>(n));
    public static int BothKept(int n) => KeptStep<ByOne>.Step(n) + (1000 * KeptStep<ByTen>.Step(n));
}
