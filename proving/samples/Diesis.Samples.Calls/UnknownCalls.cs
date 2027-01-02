// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Buffers;
using System.Collections.Generic;
using System.Diagnostics;
using System.Diagnostics.CodeAnalysis;
using System.Globalization;
using System.Runtime.InteropServices;
using System.Text.RegularExpressions;
using System.Threading;

namespace Diesis.Samples.Calls;

/// <summary>What the model of a sample has to say of the calls in it.</summary>
/// <param name="calls">The calls of which nobody knows what they do, as the model names them, in any order.</param>
[AttributeUsage(AttributeTargets.Method)]
internal sealed class NobodyKnowsAttribute(params string[] calls) : Attribute
{
    public IReadOnlyList<string> Calls { get; } = calls;

    /// <summary>Whether all of them only calculate, so that everything stays.</summary>
    public bool OnlyCalculates { get; init; }

    /// <summary>How many objects, or parts of the variables, the model keeps at the call where it keeps the fewest.</summary>
    public int Keeps { get; init; }

    /// <summary>The first version of .NET whose code for these calls nobody can follow. With one before it, the model knows them all.</summary>
    public int From { get; init; }
}

/// <summary>Methods that call code of which nobody knows what it does, for the models with one memory. Each one runs beside its model.</summary>
internal static class UnknownCallSamples
{
    private const string Action = "virtual void System.Action.Invoke()", OfNumber = "virtual int System.Func<int, int>.Invoke(int)";

    /// <summary>What the code outside has in its hands. It is set before each run.</summary>
    public static class Kept
    {
        public static int[]? Array;
        public static object? One;
        public static int Count;
    }

    /// <summary>No model can read the type of this parameter, since .NET has no such array. The search for what a delegate may call comes by here, and every sample with a delegate needs that it goes on.</summary>
    public static class Unreadable
    {
        public static int LengthOf(int[,,,,,,,,,,,,,,,,,,,,,,,,,,,,,,,,]? all) => all is null ? 0 : 1;
    }

    public class Holder
    {
        public int Value;
        public int[]? Array;
        public Holder? Next;
    }

    /// <summary>An object that others know as soon as it is there.</summary>
    public sealed class Registered
    {
        public int Value;

        public Registered(int value)
        {
            Value = value;
            Kept.One = this;
        }
    }

    public sealed class Carrier(int[] load) : Exception
    {
        public int[] Load { get; } = load;
    }

    public delegate void Changer(ref int number);

    public delegate void Filler(Span<char> to);

    public delegate int Reader(ReadOnlySpan<char> from);

    // ---- answers --------------------------------------------------------------------------

    [NobodyKnows(OfNumber, OfNumber)]
    public static int TwiceByADelegate(Func<int, int> f, int n) => f(f(n));

    [NobodyKnows(OfNumber, OfNumber, Keeps = 0)]
    public static bool GivesTheSameTwice(Func<int, int> f, int n) => f(n) == f(n);

    [NobodyKnows(Action)]
    public static int CatchesWhatComes(Action act)
    {
        try
        {
            act();
            return 0;
        }
        catch (InvalidOperationException)
        {
            return 1;
        }
        catch (ArgumentException)
        {
            return 2;
        }
        catch (Exception)
        {
            return 3;
        }
        finally
        {
            Kept.Count += 10;
        }
    }

    [NobodyKnows("virtual System.Collections.Generic.IEnumerator<int> System.Collections.Generic.IEnumerable<int>.GetEnumerator()", "virtual int System.Collections.Generic.IEnumerator<int>.get_Current()",
        "virtual bool System.Collections.IEnumerator.MoveNext()", "virtual void System.IDisposable.Dispose()", "virtual void System.IDisposable.Dispose()")]
    public static int SumOfAll(IEnumerable<int> all)
    {
        int sum = 0;
        foreach (int one in all) sum += one;
        return sum;
    }

    [NobodyKnows("virtual object System.Func<object>.Invoke()")]
    public static int KindOfAnswer(Func<object?> f) => f() switch { null => 0, string text => text.Length, int n => n, int[] { Length: > 1 } all => all[1], _ => -1 };

    [NobodyKnows("virtual bool System.Collections.Generic.IDictionary<int, int>.TryGetValue(int, int&)")]
    public static int FromATable(IDictionary<int, int> table, int key) => table.TryGetValue(key, out int value) ? value : -value - 1;

    [NobodyKnows("virtual string System.IFormattable.ToString(string, System.IFormatProvider)")]
    public static string AsHexadecimal(IFormattable one) => one.ToString("X", null);

    /// <summary>Nobody has the library, so .NET throws. The model does not know that, and allows it.</summary>
    [NobodyKnows("int Diesis.Samples.Calls.UnknownCallSamples.OfNoLibrary(int)")]
    public static int CallsNativeCode(int n) => OfNoLibrary(n) + 1;

    [DllImport("diesis-has-no-such-library")]
    private static extern int OfNoLibrary(int n);

    /// <summary>With some advice the system takes the contents of the memory away. Here it is about no memory at all.</summary>
    [NobodyKnows("int Diesis.Samples.Calls.UnknownCallSamples.madvise(nint, nuint, int)")]
    public static int Advises(int advice) => madvise(0, 0, advice);

    [DllImport("libc")]
    private static extern int madvise(nint from, nuint length, int advice);

    /// <summary>.NET also keeps the error of the system, for whoever asks later.</summary>
    [NobodyKnows("int Diesis.Samples.Calls.UnknownCallSamples.getppid()")]
    public static bool KeepsAnError() => getppid() > 0;

    [DllImport("libc", SetLastError = true)]
    private static extern int getppid();

    // ---- what a call can change -----------------------------------------------------------

    [NobodyKnows(Action)]
    public static int ReadsAStaticField(Action act)
    {
        Kept.Count = 1;
        act();
        return Kept.Count;
    }

    [NobodyKnows(Action)]
    public static int ReadsAnArrayOfOthers(Action act)
    {
        int[] shared = Kept.Array!;
        shared[0] = 1;
        act();
        return shared[0];
    }

    /// <summary>Whatever ran, an object stays of its type and as long as it is.</summary>
    [NobodyKnows(Action)]
    public static int TypeAndLengthStay(Action act, object one)
    {
        int before = one is int[] first ? first.Length : -1;
        act();
        return before - (one is int[] second ? second.Length : -1);
    }

    [NobodyKnows("virtual void Diesis.Samples.Calls.UnknownCallSamples.Changer.Invoke(int&)")]
    public static int ShowsAVariable(Changer change, int n)
    {
        change(ref n);
        return n;
    }

    /// <summary>.NET puts the object of this struct first, also where the code has it last.</summary>
    public struct ObjectLast
    {
        public long Number;
        public object? It;
    }

    public sealed class HasObjectLast
    {
        public int Before;
        public ObjectLast Last;
    }

    public delegate void StructChanger(ref ObjectLast one);

    [NobodyKnows("virtual void Diesis.Samples.Calls.UnknownCallSamples.StructChanger.Invoke(Diesis.Samples.Calls.UnknownCallSamples.ObjectLast&)")]
    public static long ShowsAStructInAnObject(StructChanger change, HasObjectLast all)
    {
        change(ref all.Last);
        return all.Last.Number + all.Before + (all.Last.It is null ? 100 : 200);
    }

    // ---- what stays -----------------------------------------------------------------------

    [NobodyKnows(Action, Keeps = 1)]
    public static int KeepsAnArray(Action act, int n)
    {
        int[] own = [1, n, 3];
        act();
        return own[1] + own.Length;
    }

    [NobodyKnows(Action, Keeps = 2)]
    public static double KeepsRealNumbers(Action act, int n)
    {
        double[] own = [1.5, n];
        float[] small = [n, 0.25f];
        double sum = small[0] + small[1];
        act();
        return own[0] + own[1] + sum;
    }

    [NobodyKnows(Action, Keeps = 2)]
    public static int KeepsTwoObjects(Action act, int n)
    {
        var one = new Holder { Value = n };
        var other = new Holder { Value = 2 };
        act();
        return one.Value + other.Value;
    }

    /// <summary>The compiler puts the row on the stack.</summary>
    [NobodyKnows(Action, Keeps = 1)]
    public static int KeepsARow(Action act, object one)
    {
        ReadOnlySpan<object?> own = [null, one, "a"];
        act();
        return own[1] is null ? own.Length : own[0] is null && own[2] is not null ? 1 : 0;
    }

    [NobodyKnows(Action, Keeps = 1)]
    public static int KeepsWhatAMethodMade(Action act, int n)
    {
        int[] own = Made(n);
        act();
        return own[0];
    }

    [NobodyKnows(Action, Keeps = 1)]
    public static int KeepsWhatAMethodHasSeen(Action act, int n)
    {
        int[] own = [n, 2, 3];
        int sum = SumOf(own);
        act();
        return own[0] + sum;
    }

    [NobodyKnows(Action, Keeps = 1)]
    public static int KeepsAfterAJoin(Action act, int n)
    {
        int[] own = n > 1 ? [n] : [5, n];
        act();
        return own[0];
    }

    [NobodyKnows(OfNumber, Keeps = 1)]
    public static int KeepsInALoop(Func<int, int> f, int n)
    {
        int[] own = [1, 2, 3];
        for (int i = 0; i < own.Length; i++) own[i] += f(n);
        return own[0] + own[1] + own[2];
    }

    /// <summary>A call can use a reference to a variable only while it runs.</summary>
    [NobodyKnows("virtual void Diesis.Samples.Calls.UnknownCallSamples.Changer.Invoke(int&)", Action)]
    public static int KeepsAVariable(Changer change, Action act, int n)
    {
        change(ref n);
        act();
        return n;
    }

    // ---- what stood there before ------------------------------------------------------------

    [NobodyKnows("virtual Diesis.Samples.Calls.UnknownCallSamples.Holder System.Func<Diesis.Samples.Calls.UnknownCallSamples.Holder>.Invoke()", "virtual void System.Action.Invoke()")]
    public static int ReadsWhatWasGivenBeforeAndAfter(Func<Holder> give, Action f)
    {
        Holder one = give();
        int before = one.Value;
        f();
        return (3 * before) + one.Value;
    }

    [NobodyKnows("virtual void System.Action.Invoke()")]
    public static int ReadsAStaticFieldBeforeAndAfter(Action f)
    {
        int before = Kept.Count;
        f();
        return (3 * before) + Kept.Count;
    }

    // ---- calls that only calculate --------------------------------------------------------

    [NobodyKnows("System.ValueTuple<double, double> System.Math.SinCos(double)", OnlyCalculates = true)]
    public static int KeepsAllBesideASine(int number)
    {
        int[] shared = Kept.Array!;
        shared[0] = 7;
        (double sine, double cosine) = Math.SinCos(number);
        return shared[0] + (sine < 0 ? 100 : 0) + (cosine < 0 ? 1000 : 0);
    }

    [NobodyKnows("System.Half System.Half.op_Addition(System.Half, System.Half)", OnlyCalculates = true, From = 11)]
    public static int KeepsAllBesideASum(Half number)
    {
        int[] shared = Kept.Array!;
        shared[0] = 7;
        Half twice = number + number;
        return shared[0] + (BitConverter.HalfToInt16Bits(twice) < 0 ? 100 : 0);
    }

    /// <summary>What it throws is an object that was not there before.</summary>
    [NobodyKnows("byte System.Half.op_CheckedExplicit(System.Half)", OnlyCalculates = true, From = 11)]
    public static int KeepsAllWhenItThrows(Half number)
    {
        int[] shared = Kept.Array!;
        shared[0] = 5;
        try
        {
            return shared[0] + checked((byte)number);
        }
        catch (OverflowException)
        {
            return shared[0] + 1000;
        }
    }

    /// <summary>It is given texts and makes another one, so the memory behind it is another one.</summary>
    [NobodyKnows("string System.Text.RegularExpressions.Regex.Replace(string, string, string)")]
    public static int DoesMoreThanCalculate(int number)
    {
        int[] shared = Kept.Array!;
        shared[0] = 5;
        return Regex.Replace("a1b22", number > 3 ? "no pattern (" : "[0-9]+", "two").Length + shared[0];
    }

    // ---- what a method gives away ---------------------------------------------------------

    [NobodyKnows(Action)]
    public static int GivesIntoAStaticField(Action act)
    {
        int[] own = [1, 2];
        Kept.Array = own;
        act();
        return own[0];
    }

    [NobodyKnows(Action)]
    public static int GivesIntoAnObject(Action act, Holder to)
    {
        int[] own = [1, 2];
        to.Array = own;
        act();
        return own[0];
    }

    [NobodyKnows("virtual void System.Action<int[][]>.Invoke(int[][])")]
    public static int GivesInAnotherArray(Action<int[][]> act)
    {
        int[] own = [1, 2];
        act([own]);
        return own[0];
    }

    [NobodyKnows("virtual void System.Action<int[]>.Invoke(int[])", Action)]
    public static int GivesToACall(Action<int[]> take, Action act)
    {
        int[] own = [1, 2];
        take(own);
        int first = own[0];
        own[0] = 3;
        act();
        return own[0] + first;
    }

    [NobodyKnows("virtual void System.Action<System.ValueTuple<int, int[]>>.Invoke(System.ValueTuple<int, int[]>)", Action)]
    public static int GivesInAStruct(Action<(int, int[])> take, Action act)
    {
        int[] own = [1, 2];
        take((1, own));
        act();
        return own[0];
    }

    [NobodyKnows(Action)]
    public static int GivesToAMethodThatKeeps(Action act)
    {
        int[] own = [1, 2];
        Keep(own);
        act();
        return own[0];
    }

    [NobodyKnows(Action)]
    public static int GivesWhatAMethodHasKept(Action act)
    {
        int[] own = MadeAndKept();
        act();
        return own[0];
    }

    /// <summary>The method gives back what it was given, under another name.</summary>
    [NobodyKnows(Action)]
    public static int GivesWhatAMethodReturns(Action act)
    {
        int[] own = [1, 2];
        Kept.Array = Raised(own);
        act();
        return own[0];
    }

    [NobodyKnows(Action)]
    public static int GivesItselfAway(Action act, int n)
    {
        var own = new Registered(n);
        act();
        return own.Value;
    }

    [NobodyKnows(Action, Keeps = 1)]
    public static int GivesOneOfTwo(Action act, int n)
    {
        int[] one = [1, 2], other = [3, 4];
        if (n > 1) Kept.Array = one;
        act();
        return one[0] + other[0];
    }

    [NobodyKnows(Action)]
    public static int GivesTheOneOrTheOther(Action act, int n)
    {
        int[] one = [1, 2], other = [3, 4], given = n > 1 ? one : other;
        Kept.Array = given;
        act();
        return one[0] + (10 * other[0]);
    }

    [NobodyKnows(Action)]
    public static int GivesOneOfFour(Action act, int n)
    {
        int[] one = [1, 2], other = [3, 4], given;
        switch (n)
        {
            case 0:
                given = one;
                break;
            case 1:
                given = other;
                break;
            case 2:
                given = Kept.Array!;
                break;
            default:
                given = one;
                break;
        }
        Kept.Array = given;
        act();
        return one[0] + (10 * other[0]);
    }

    [NobodyKnows(Action)]
    public static int GivesUnderAnotherName(Action act, int n)
    {
        int[] one = [1, 2], given;
        if (n > 1)
        {
            for (int i = 0; i < one.Length; i++) one[i] += n;
            given = one;
        }
        else
        {
            given = [n, 5, 6];
        }
        Kept.Array = given;
        act();
        return one[0];
    }

    /// <summary>The ways only ask something, and so the memory is the same on both.</summary>
    [NobodyKnows(Action)]
    public static int GivesTheOneOfItsWay(Action act, int n)
    {
        int[] one = [1, 2], other = [3, 4], chosen;
        if (n > 1)
        {
            if (n > 5) throw new ArgumentException("too large");
            chosen = one;
        }
        else
        {
            if (n < 1) throw new ArgumentNullException(nameof(n));
            chosen = other;
        }
        Kept.Array = chosen;
        act();
        return (one[0] * 10) + other[0];
    }

    [NobodyKnows(Action)]
    public static int GivesOneOfItsTwoNames(Action act, int n)
    {
        int[] one = [1, 2], given, held;
        if (n > 1)
        {
            for (int i = 0; i < one.Length; i++) one[i] += n;
            given = held = one;
        }
        else
        {
            given = [n, 5, 6];
            held = [n, 7];
        }
        Kept.Array = given;
        act();
        return held[0];
    }

    [NobodyKnows(Action)]
    public static int GivesInARoundBefore(Action act)
    {
        int[] own = [1, 2];
        int sum = 0;
        for (int i = 0; i < 3; i++)
        {
            act();
            sum += own[0];
            own[0] = i;
            Kept.Array = own;
        }
        return sum;
    }

    [NobodyKnows(Action)]
    public static int GivesTheOtherInARoundBefore(Action act)
    {
        int[] one = [1, 2], other = [3, 4];
        int sum = 0;
        for (int i = 0; i < 4; i++)
        {
            act();
            sum += (one[0] * 100) + other[0];
            Kept.Array = one;
            (one, other) = (other, one);
        }
        return sum;
    }

    /// <summary>The delegate has the object with the variable.</summary>
    [NobodyKnows("virtual void System.Action<System.Action>.Invoke(System.Action)", Action)]
    public static int GivesInADelegate(Action<Action> take, Action act)
    {
        int number = 1;
        take(() => number += 5);
        act();
        return number;
    }

    /// <summary>The constructor could have told others of the object.</summary>
    [NobodyKnows("new System.Text.RegularExpressions.Regex(string)", Action)]
    public static bool AsksAnUnknownConstructor(Action act)
    {
        var made = new System.Text.RegularExpressions.Regex("a");
        act();
        return made.RightToLeft;
    }

    [NobodyKnows(Action)]
    public static int GivesInAnException(Action act)
    {
        int[] own = [1, 2];
        try
        {
            throw new Carrier(own);
        }
        catch (Carrier thrown)
        {
            Kept.One = thrown;
        }
        act();
        return own[0];
    }

    [NobodyKnows("virtual void System.Action<System.Memory<int>>.Invoke(System.Memory<int>)", Action)]
    public static int GivesAsMemory(Action<Memory<int>> take, Action act)
    {
        int[] own = [1, 2];
        take(own);
        act();
        return own[0];
    }

    /// <summary>The next one that rents an array can get the one that was given back.</summary>
    [NobodyKnows(Action)]
    public static int GivesBackToThePool(Action act)
    {
        int[] own = ArrayPool<int>.Shared.Rent(20);
        own[0] = 1;
        ArrayPool<int>.Shared.Return(own);
        int[] next = ArrayPool<int>.Shared.Rent(20);
        next[0] = 2;
        Kept.Array = next;
        act();
        int first = next[0];
        ArrayPool<int>.Shared.Return(next);
        return first;
    }

    // ---- texts ----------------------------------------------------------------------------

    /// <summary>Whoever is given the characters of a text as a span can write to them, and .NET itself does so.</summary>
    [NobodyKnows("virtual void Diesis.Samples.Calls.UnknownCallSamples.Filler.Invoke(System.Span<char>)")]
    public static string WritesToAText(Filler fill)
    {
        var text = new string('a', 3);
        fill(MemoryMarshal.CreateSpan(ref MemoryMarshal.GetReference(text.AsSpan()), text.Length));
        return text;
    }

    [NobodyKnows("virtual void System.Buffers.SpanAction<char, int>.Invoke(System.Span<char>, int)")]
    public static string MakesAText(SpanAction<char, int> fill, int n) => string.Create(3, n, fill);

    /// <summary>Nobody writes to a text behind a reference that is only for reading.</summary>
    [NobodyKnows("virtual int Diesis.Samples.Calls.UnknownCallSamples.Reader.Invoke(System.ReadOnlySpan<char>)")]
    public static int ReadsAText(Reader read)
    {
        const string Text = "abc";
        return read(Text) + Text.Length;
    }

    // ---- helpers --------------------------------------------------------------------------

    private static int[] Made(int n)
    {
        var made = new int[3];
        for (int i = 0; i < made.Length; i++) made[i] = n + i;
        return made;
    }

    private static int[] Raised(int[] all)
    {
        for (int i = 0; i < all.Length; i++) all[i] += 10;
        return all;
    }

    private static int SumOf(int[] all)
    {
        int sum = 0;
        for (int i = 0; i < all.Length; i++) sum += all[i];
        return sum;
    }

    private static void Keep(int[] one)
    {
        for (int i = 0; i < one.Length; i++) one[i]++;
        Kept.Array = one;
    }

    private static int[] MadeAndKept()
    {
        var made = new int[3];
        for (int i = 0; i < made.Length; i++) made[i] = i + 4;
        Kept.Array = made;
        return made;
    }
}

/// <summary>Calls that can keep a reference to a variable of the method in what they give back. A run cannot follow them, so only the models are read.</summary>
internal static class KeptPlaceSamples
{
    public delegate ref int Picker(ref int one);

    public delegate void Storer(ref Place to, [UnscopedRef] ref int one);

    public delegate void Changer(ref int number);

    public ref struct Place
    {
        public ref int At;
    }

    public static int GivesAReferenceBack(Picker pick, Changer change, int n)
    {
        ref int same = ref pick(ref n);
        change(ref same);
        return n;
    }

    public static int GivesAReferenceInAPlace(Storer store, Changer change, int n)
    {
        scoped Place place = default;
        store(ref place, ref n);
        change(ref place.At);
        return n;
    }

    /// <summary>The call gets none of these arrays, so all of them stay as they are.</summary>
    public static int LeavesMany(Action act, int n)
    {
        int[] first = [n], second = [n, 2], third = [3, n, 1], fourth = [n];
        act();
        return first[0] + second[1] + third[2] + fourth[0];
    }

    public static int GivesNoReference(Changer first, Changer change, int n)
    {
        int other = 1;
        first(ref n);
        change(ref other);
        return n;
    }
}

/// <summary>Calls of a method in which something runs that nobody knows.</summary>
internal static class UnknownInsideSamples
{
    /// <summary>It is given a number and gives a text, which depends on the culture. That can be a class of the program.</summary>
    public static int LengthAsText(Half number, CultureInfo culture) => number.ToString(culture).Length;

    /// <summary>With null, nobody is called.</summary>
    public static void Ends(IDisposable one) => one.Dispose();

    /// <summary>The same for a method that no class can replace.</summary>
    public static void Stops(CancellationTokenSource one) => one.Cancel();

    public struct Two
    {
        public long First;
        public long Second;
    }

    /// <summary>Nobody gets the array when a struct is copied into it, wherever that was before.</summary>
    public static long KeepsACopyOfAStruct(ref Two given, Action act)
    {
        var own = new Two[1];
        own[0] = given;
        act();
        return own[0].First + own[0].Second;
    }

    /// <summary>The same for the array from which one is copied.</summary>
    public static long KeepsWhatItCopiesFrom(ref Two given, Action act, long number)
    {
        var own = new Two[1];
        own[0].First = number;
        given = own[0];
        act();
        return own[0].First;
    }

    /// <summary>Nobody knows where the code outside has read the struct.</summary>
    public static void PutsWhatItGets(Func<Two> make, Two[] all) => all[0] = make();

    public static void PutsWhatItMakes(long number, Two[] all) => all[0] = new Two { First = number, Second = 1 };

    public static int KeepsItsOwnBesideAMethod(Action act, int n)
    {
        int[] own = [n, 2];
        RunsOften(act, own[1]);
        return own[0];
    }

    private static void RunsOften(Action act, int times)
    {
        for (int i = 0; i < times; i++) act();
    }
}

/// <summary>Methods that ask for the clock and for the thread. Nobody knows the answer, but nothing changes with the question.</summary>
internal static class SystemSamples
{
    public static int[] Array = [1, 2];

    public static int KeepsAllBesideTheClock(int n)
    {
        Array[0] = n;
        return DateTime.UtcNow.Kind == DateTimeKind.Utc ? Array[0] : -1;
    }

    public static int KeepsAllBesideAStopwatch(int n)
    {
        Array[0] = n;
        return Stopwatch.GetTimestamp() == long.MinValue ? -1 : Array[0];
    }

    private static readonly Lock s_own = new();

    /// <summary>When only one thread runs, nobody else has the lock, and nothing waits for it.</summary>
    public static int KeepsAllInALock(int n)
    {
        lock (s_own) Array[0] = n;
        return Array[0];
    }

    public static int IsOnOneThread(int n)
    {
        int thread = Environment.CurrentManagedThreadId;
        Array[0] = n;
        return thread == Environment.CurrentManagedThreadId ? Array[0] : -1;
    }
}
