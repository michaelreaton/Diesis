// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Globalization;
using System.Linq;
using System.Reflection;
using System.Runtime.CompilerServices;

namespace Diesis.Samples.Calls;

/// <summary>Methods that read <c>readonly</c> static fields which a static constructor has written in one place.</summary>
internal static class OnceSetSamples
{
    public abstract class Voice
    {
        public abstract int Speak(int n);
    }

    public sealed class Loud(int by) : Voice
    {
        public override int Speak(int n) => n * by;
    }

    public class Pair
    {
        public object? First;
        public int Second;
        public Pair Copy() => (Pair)MemberwiseClone();
        public virtual int Sum() => Second;
    }

    public sealed class Triple : Pair
    {
        public int Third;
        public override int Sum() => Second + (100 * Third);

        /// <summary>No class can be below this one, so the copy is of it.</summary>
        public int SumOfItsCopy()
        {
            var copy = (Pair)MemberwiseClone();
            Third = 0;
            return copy.Sum();
        }

        /// <summary>Here the code tells of what class the copy is.</summary>
        public static int SumOfACopy(int n)
        {
            var one = new Triple { Second = n, Third = 2 };
            var copy = (Pair)one.MemberwiseClone();
            one.Third = 0;
            return copy.Sum();
        }
    }

    public static class Row<T>
    {
        public static readonly T[] All = new T[3];
    }

    private static readonly object s_lock = new();
    private static readonly int[] s_table = new int[4];
    private static readonly int s_most = 12, s_least = -7, s_none = -1;
    private static readonly long s_far = 5, s_below = -5, s_noneFar = -1;
    private static readonly byte s_small = 200;
    private static readonly double s_half = 0.5;
    private static readonly string s_name = "abc";
    private static readonly object s_asObject = "abcd";
    private static readonly Func<int, int> s_twice = static n => 2 * n;
    private static readonly Voice s_voice = new Loud(3);
    private static readonly int[] s_primes = [2, 3, 5, 7, 11];
    private static readonly string[] s_names = ["a", "b"];
    private static readonly ISet<int> s_set = new HashSet<int> { 3, 4 };
    private static readonly Pair s_filled = new Triple { First = "x", Second = 8, Third = 9 };
    private static readonly Pair s_changed = new();
    private static readonly object[] s_things = [new Loud(1), "x", new Triple { Second = 1 }];

    public static bool IsStillTheSame(Action f)
    {
        object before = s_lock;
        f();
        return ReferenceEquals(before, s_lock);
    }

    public static int LengthBesideACall(Action f)
    {
        f();
        return s_table.Length;
    }

    private static void AddToWhatChanges() => s_changed.Second++;

    /// <summary>A delegate that the model does not know, because no code makes one of this method. Each run begins with the same numbers.</summary>
    internal static object AddsToWhatChanges()
    {
        s_changed.Second = 5;
        return typeof(OnceSetSamples).GetMethod(nameof(AddToWhatChanges), BindingFlags.Static | BindingFlags.NonPublic)!.CreateDelegate<Action>();
    }

    public static int BeforeAndAfter(Action f)
    {
        Pair one = s_changed;
        int before = one.Second;
        f();
        return (3 * before) + one.Second;
    }

    public static bool StaysEmpty(Action f)
    {
        bool wasEmpty = NotOnceSetSamples.ByAChoice.Field is null;
        f();
        return wasEmpty == (NotOnceSetSamples.ByAChoice.Field is null);
    }

    public static int OfTables(int n) => s_primes.Length + s_primes[n & 3] + s_names.Length + (s_set is HashSet<int> ? 1 : 0) + s_filled.Second + s_things.Length;

    /// <summary>The code of C# has an instruction for a -1 alone.</summary>
    public static long IsNone(int n) => n == s_none ? s_noneFar : s_none;

    public static long Numbers(int n) => ((n * s_most) + s_least + s_small) * (s_far + (s_below * n)) * (s_half > 0 ? 1 : 2);

    public static int LengthOfAName(int n) => s_name.Length + ((string)s_asObject).Length + n;

    public static int CallsWhatItHas(int n) => s_twice(n) + 1;

    public static int AsksTheOneThereIs(int n) => s_voice.Speak(n);

    public static bool IsOfItsClass() => s_voice is Loud;

    public static int OfAGenericType(int n) => Row<string>.All.Length + Row<int>.All[n & 1];

    public static object? FormatOfNoCulture(int n) => CultureInfo.InvariantCulture.GetFormat(n > 2 ? typeof(string) : typeof(int));

    public static int CopiesAnObject(int n)
    {
        var one = new Triple { First = s_name, Second = n, Third = n + 1 };
        Pair copy = one.Copy();
        one.Second = -1;
        one.Third = -1;
        return copy is Triple { First: "abc" } other ? (other.Second * 10) + other.Third + (ReferenceEquals(copy, one) ? 1000 : 0) : -2;
    }

    public static int CallsWhatItHasCopied(int n) => Triple.SumOfACopy(n);

    public static int CallsACopyOfASealedClass(Pair? one) => one is Triple triple ? triple.SumOfItsCopy() : -1;

    public static int CopiesWhatItGets(Pair? one)
    {
        Pair copy = one!.Copy();
        copy.Second++;
        return ReferenceEquals(copy.First, one.First) && copy.GetType() == one.GetType() ? copy.Second - one.Second : -1;
    }
}

/// <summary>Fields that look the same, and of which the code does not say in one place what is in them, or not at all times.</summary>
internal static class NotOnceSetSamples
{
    private static readonly bool s_isHuge = Environment.ProcessorCount > 1_000_000;

    public static class ByAChoice
    {
        public static readonly object? Field = s_isHuge ? new object() : null;
    }

    public static class OnOneWay
    {
        public static readonly object? Field;

        static OnOneWay()
        {
            if (s_isHuge) Field = new object();
        }
    }

    public static class BesideACatch
    {
        public static readonly object? Field;

        static BesideACatch()
        {
            try
            {
                if (!s_isHuge) throw new InvalidOperationException();
                Field = new object();
            }
            catch (InvalidOperationException)
            {
            }
        }
    }

    public static class Twice
    {
        public static readonly object? Field = new();

        static Twice() => Field = s_isHuge ? Field : null;
    }

    public static class ByItsReferenceToo
    {
        public static readonly object? Field;

        static ByItsReferenceToo()
        {
            ref object? place = ref Field;
            Field = new();
            place = s_isHuge ? place : null;
        }
    }

    public static class ThroughAReference
    {
        public static readonly object? Field = new();

        public static void Empty() => Unsafe.AsRef(in Field) = null;
    }

    public static class OfEachThread
    {
        [ThreadStatic]
        public static readonly object? Field;

        static OfEachThread() => Field = new();
    }

    public static class NotReadOnly
    {
        public static object? Field = new();
    }

    public static class ByAMethod
    {
        public static readonly object? Field = Give();

        private static object? Give() => null;
    }
}

/// <summary>A method runs before the static constructor has written the field that it reads.</summary>
internal static class TooEarlySamples
{
    public static readonly bool WasThere = IsThere();
    private static readonly object s_one = new();

    public static bool IsThere() => s_one is not null;
}
