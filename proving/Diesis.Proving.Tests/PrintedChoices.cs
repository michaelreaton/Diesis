// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Diagnostics;
using System.Diagnostics.CodeAnalysis;
using System.Linq;
using System.Runtime.CompilerServices;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>Methods that a reader of their name can take for others. Where there is a second one, it does something else.</summary>
public static class PrintedChoices
{
    public static bool OfWide(long x) => x != 0;
    public static bool OfWide(int x, bool other = false) => true;
    public static bool OfRest(long x) => x != 0;
    public static bool OfRest(int x, params int[] rest) => true;
    public static bool OfAnyRest(long x) => x != 0;
    public static bool OfAnyRest(int x, params ReadOnlySpan<int> rest) => true;
    public static bool OfFew(long x) => x != 0;
    public static bool OfFew(int x, int y) => true;
    public static bool OfFirst(int x) => x != 0;
    [OverloadResolutionPriority(1)] public static bool OfFirst(long x) => true;
    public static bool OfMore(long x, long y) => x != 0 || y != 0;
    public static bool OfMore(params int[] rest) => true;
    public static bool OfObject(object? x) => !(x is int a && a == 0);
    public static bool OfObject(int x) => true;
    public static bool OfItsClass(ref int PrintedChoices) => PrintedChoices != 0;
    public static bool OfSystem(ref int System, byte[] bytes) => System != 0 || bytes.Length != 8;

    public static bool OfEither(PrintedEither<int> one) => one.Content != 0;

    public static int Id(int x) => x;
    public static int Decode(int x) => x + 1;
    public static int Decode(in int x) => x;
    public static int[] ToArray(int x) => [x];
    public static int FirstOf(List<int> a) => a[0];
    public static int FirstOf(int[] a) => a[0] + 1;
    public static int Count(int[] a) => a.Length;
    public static int CountOf(ReadOnlySpan<int> a) => a.Length;
    public static int CountOf(object a) => -1;

    public static void OneAndTwo(out int x, out int y) { x = 1; y = 2; }
    public static void TwoAndOne(out int x, out int y) { y = 2; x = 1; }
    public static void Zero(out int x) => x = 0;
    [OverloadResolutionPriority(1)] public static void Zero(out long x) => x = 1;
    public static void NoNumber(out int x) => x = default;
    public static void SetTrue(out bool ok) => ok = true;
    public static void SetFalse(out bool ok) => ok = false;
    public static void Turn(ref bool flag) => flag = !flag;
    public static void CountInFirst(int[] a) { if (a.Length > 0) a[0] = a.Length; }
    public static int[] Same(int[] a) => a;
    public static Dictionary<int, int> Table(int[] a) => new() { [1] = a.Length };
    public static int[] OfTable(Dictionary<int, int> d, int[] a) => a;

    public static bool OfDigits(int _1) => _1 != 0;
    public static int From(int _1) => _1;
    public static int After(int _1) => _1 + 1;
    public static bool OfTwins(int x, int _x) => _x == 0;

    public static int Up(ref PrintedCounter counter) => ++counter.X;
    public static int UpByTwo(ref PrintedCounter counter) => counter.X += 2;
    public static int XOf(PrintedCounter counter) => counter.X;

    /// <summary>How a method of an interface runs on a struct itself. C# makes an object of the struct everywhere else.</summary>
    public static int UpOn<T>(ref T counter) where T : IPrintedCounter => counter.Up();

    [Conditional("A_NAME_THAT_NO_PROGRAM_HAS")]
    public static void SetOne(ref int x) => x = 1;

    public static int WithAnother(int x)
    {
        return Another(x);

        static int Another(int y) => y + 1;
    }

    public static bool OfList(List<int> a) => a.Count != 2;
    public static bool OfTruth(bool flag) => flag;
    public static bool OfTruth(int x) => true;
    public static bool OfTwoSystems(int System, int System_) => System_ != 0 || System == 0;
    public static bool OfUnreadSystem(int System, int x) => x == 0;
    public static T Given<T>(T x) => x;
    public static T GivenOrNot<T>(T x) => x;
    public static long GivenOrNot(long x) => x + 1;

    public static int LessThan(ref int PrintedForms) => PrintedForms - 1;
    public static int MoreThan(ref int result) => result + 1;
    public static PrintedSigns SignsOf(long value) => new() { Value = (int)value + 2 };
}

/// <summary>A constructor and a property can be one of several, too, and so can a member that a class has only as that of an interface.</summary>
public sealed class PrintedShelf : IPrintedShelf, IPrintedKind
{
    public int this[int at] => at;
    [OverloadResolutionPriority(1)] public int this[long at] => 9;

    bool IPrintedShelf.Has(int x) => x != 0;
    bool IPrintedShelf.Has(long x) => true;
    bool IPrintedShelf.Keeps(int x) => x != 0;
    static bool IPrintedKind.IsNotZero(int x) => x != 1;
}

public interface IPrintedShelf
{
    bool Has(int x);
    [OverloadResolutionPriority(1)] bool Has(long x);
    bool Keeps(int x);
}

/// <summary>A name that begins with a small letter. C# knows no other one with a capital.</summary>
public static class printedMini
{
    public static bool Ok() => true;
    public static void Flag(out bool value) => value = true;
}

/// <summary>Here the sentence has the name that the result of a call has in others.</summary>
public static class @result
{
    public static int Read(in int x) => x;
}

/// <summary>And this is what we call an object that a method is called on.</summary>
public enum @self { None, One }

/// <summary>Conditions that give a whole comparison to one of two methods.</summary>
public static class PrintedConditions
{
    public static Func<int, bool> IsZero() => static x => PrintedChoices.OfTruth(x == 0);
    public static Func<int, bool> IsLess() => static x => PrintedChoices.OfTruth(x < 0);
    public static Func<int, bool> IsOther() => static x => PrintedChoices.OfTruth(x != 0);
    public static Func<int, bool> IsAfterThree() => static x => PrintedChoices.OfTruth(PrintedForms.Less(x) == 3);
    public static Func<int, bool> IsEither() => static x => PrintedChoices.OfTruth(x < 0 | x == 3);
}

/// <summary>Old tests. A claim tells what they ask, and an example what they do.</summary>
public static class PrintedOld
{
    public static void AsksByTypes() { for (int x = 1; x < 9; x++) Assert.True(PrintedChoices.OfWide((long)x)); }
    public static void AsksOfAPlace() { for (int x = 1; x < 9; x++) Assert.Equal(PrintedForms.LessOfIn(in x), PrintedForms.Less(x)); }

    public static void AsksOfAnyType() { for (int x = 1; x < 9; x++) Assert.Equal(PrintedChoices.Given(x), PrintedForms.Less(x) + 1); }
    public static void AsksOfAnyTypeOrANumber() { for (int x = 1; x < 9; x++) Assert.Equal(PrintedChoices.GivenOrNot(x), PrintedForms.Less(x) + 1); }

    public static void AsksOfAVariable()
    {
        for (int x = 1; x < 9; x++)
        {
            int y = x;
            Assert.Equal(PrintedForms.LessOfRef(ref y), PrintedForms.Less(x));
        }
    }

    public static void Fills()
    {
        var random = new Random(1);
        var jar = new PrintedJar();
        for (int step = 0; step < 100; step++)
        {
            jar.Put(random.Next());
            Assert.True(jar.Times < 3);
        }
    }
}

public sealed class PrintedJar
{
    public int Times { get; private set; }

    public void Put(int x) => Times++;
    [OverloadResolutionPriority(1)] public void Put(long x) => Times += 2;
}

/// <summary>The types of which C# makes one into another.</summary>
public static class PrintedKinds
{
    public static void Take(int[] a, uint[] b, List<int> c, Span<int> d, ReadOnlySpan<int> e, Memory<int> f, ReadOnlyMemory<int> g, IEnumerable<int> h, IReadOnlyCollection<int> i, IReadOnlyList<int> j, ICollection<int> k, IList<int> l,
        Dictionary<int, int> m, IDictionary<int, int> n, IReadOnlyDictionary<int, int> o, Dictionary<int, uint> p, Queue<int> q, string r, object s, int t, long u)
    {
    }
}

public interface IPrintedCounter
{
    int Up();
    int Now { get; }
}

public struct PrintedCounter : IPrintedCounter
{
    public int X { get; set; }

    int IPrintedCounter.Up() => ++X;
    readonly int IPrintedCounter.Now => X;
}

public ref struct PrintedShortCounter : IPrintedCounter
{
    public int X { get; set; }

    readonly int IPrintedCounter.Up() => X;
    readonly int IPrintedCounter.Now => X;
}

/// <summary>A parameter can have the name that the object has here.</summary>
public sealed class PrintedSwap
{
    public string? Name { get; set; }

    public int Read(in int self, ref int y)
    {
        int before = y;
        y = 1;
        int read = self;
        y = before;
        return Name is null ? read : 0;
    }

    public int Copy(int self, ref int y) => Name is null ? self : 0;
    public int WriteFirst(ref int self, ref int y) { self = 1; return Name is null ? y : 0; }
    public int ReadFirst(ref int self, ref int y) { int before = y; self = 1; return Name is null ? before : 0; }
}

public struct PrintedSum
{
    public int X { get; set; }

    public int AfterAll(ref PrintedSum self, ref PrintedSum other) { self.X = 1; return other.X + X; }
    public int BeforeAll(ref PrintedSum self, ref PrintedSum other) { int all = other.X + X; self.X = 1; return all; }
}

/// <summary>With a number that is an <c>int</c>, C# takes the second constructor.</summary>
public sealed class PrintedKept
{
    private readonly long _x;

    public PrintedKept(long x) => _x = x;
    public PrintedKept(int x, bool isSeven = true) => _x = isSeven ? 7 : x;

    public bool IsNotZero() => _x != 0;
}

/// <summary>A record has a second constructor, with which it makes a copy. Nobody outside sees it.</summary>
public sealed record PrintedOne(int Number)
{
    public bool IsNotZero() => Number != 0;
}

/// <summary>With <c>T</c> for <c>int</c>, both can be given one, and C# takes the second one.</summary>
public sealed class PrintedEither<T>
{
    private readonly T _content;

    public PrintedEither(T content) => _content = content;
    public PrintedEither(int number) => _content = (T)(object)(number + 1);

    public T Content => _content;
}

/// <summary>No instruction says that the number in the field is another one.</summary>
public sealed class PrintedUnsigned(int number)
{
    private readonly uint _number = (uint)number;

    public bool IsNotTheLast() => _number != uint.MaxValue;
}

public class PrintedParent
{
    public int X { get; set; }
}

public sealed class PrintedChild : PrintedParent
{
    public new int X { get; set; }

    public bool IsNotZero() => base.X != 0;
}

public sealed class PrintedOtherChild : PrintedParent
{
    public new int X => base.X + 9;

    public bool IsNotZero() => base.X != 0;
}

/// <summary>What it is given goes somewhere else.</summary>
public sealed class PrintedMistake
{
    internal int Other;

    public int X { get; set => Other = value; } = 7;

    public bool IsNotZero() => X != 0;
}

public class PrintedScale
{
    public int Number { get; set; }

    public virtual bool Has(int x) => x != 1;
    public virtual bool Weighs(int x) => x != 1;
    public virtual bool Weighs(long x) => true;
    public virtual bool Fits(int x) => x != 1;
    public virtual bool Lasts(int x) => x != 1;
    public virtual bool Lasts(long x) => x != 1;
    public virtual bool Leans(int x) => x != 1;
    [OverloadResolutionPriority(1)] public virtual bool Leans(long x) => true;
}

/// <summary>C# looks for the first method that it can use and that is no <c>override</c>. For <c>Has</c> that is the one for a <c>long</c>.</summary>
public sealed class PrintedFineScale : PrintedScale
{
    public override bool Has(int x) => x != 0;
    public bool Has(long x) => Number >= 0;
    public override bool Weighs(long x) => x != 0;
    public override bool Fits(int x) => x != 0;
    public override bool Lasts(int x) => true;
    public override bool Lasts(long x) => x != 0;
    public override bool Leans(int x) => x != 0;
}

/// <summary>Where all that is known is that something is an object, no other method can take it.</summary>
public struct PrintedPoint : IEquatable<PrintedPoint>
{
    public int X { get; set; }

    public readonly bool Equals(PrintedPoint other) => other.X != 0 || X != 0;
    public override readonly bool Equals(object? obj) => obj is PrintedPoint other && Equals(other);
    public override readonly int GetHashCode() => X;
    public static bool operator ==(PrintedPoint a, PrintedPoint b) => a.Equals(b);
    public static bool operator !=(PrintedPoint a, PrintedPoint b) => !a.Equals(b);
}

/// <summary>Members that C# has no call for, or one with a sign only.</summary>
public class PrintedSigns
{
    public int Value { get; set; }
    public int Once { get; init; }

    public event Action? Changed { add => Value++; remove => Value--; }

    public static bool operator true(PrintedSigns signs) => signs.Value != 0;
    public static bool operator false(PrintedSigns signs) => signs.Value == 0;
    public static PrintedSigns operator ++(PrintedSigns signs) => new() { Value = signs.Value + 1 };
    public static implicit operator PrintedSigns(long value) => new() { Value = (int)value };
    public static explicit operator PrintedSigns(int value) => new() { Value = value + 1 };
    public static int operator +(PrintedSigns a, PrintedSlip b) => a.Value + b.Value;
}

/// <summary>Only .NET calls this.</summary>
public class PrintedLast
{
    public int Value { get; set; }

    ~PrintedLast() => Value = 0;
}

public class PrintedSlip
{
    public int Value { get; set; }

    public static int operator +(PrintedSigns a, PrintedSlip b) => a.Value - b.Value;
    public static int operator -(PrintedSigns a, PrintedSlip b) => a.Value - b.Value;
}

public abstract class PrintedIdea(int x)
{
    public int X { get; } = x;
}

public class PrintedDuty(int x)
{
    public required int Other { get; init; }
    public int X { get; } = x;

    public int Get() => X;
}

public sealed class PrintedFulfilledDuty : PrintedDuty
{
    [SetsRequiredMembers]
    public PrintedFulfilledDuty(int x) : base(x) => Other = 0;
}

public interface IPrintedKind
{
    static virtual bool IsNotZero(int x) => x != 0;
}

/// <summary>Values to try, so that each variable of a claim has another one.</summary>
public static class PrintedValues
{
    private static readonly int[] Numbers = [0, 1, -1, 7, int.MaxValue, 2, int.MinValue];

    public static T Of<T>(int round, int variable) => (T)Of(typeof(T), Numbers[(round + 2 * variable) % Numbers.Length]);

    private static object Of(Type type, int number)
        => type == typeof(int) ? number
            : type == typeof(long) ? (long)number
            : type == typeof(short) ? (short)number
            : type == typeof(bool) ? number % 2 != 0
            : type.IsEnum ? Enum.ToObject(type, number)
            : type == typeof(int[]) ? Row(number).ToArray()
            : type == typeof(List<int>) ? Row(number).ToList()
            : type == typeof(PrintedPair) ? new PrintedPair { X = number, Y = number ^ 5 }
            : type == typeof(PrintedGauge) ? new PrintedGauge { Value = number }
            : type == typeof(PrintedCounter) ? new PrintedCounter { X = number }
            : type == typeof(PrintedSum) ? new PrintedSum { X = number }
            : type == typeof(PrintedSigns) ? new PrintedSigns { Value = number }
            : type == typeof(PrintedSlip) ? new PrintedSlip { Value = number }
            : type == typeof(PrintedSwap) ? new PrintedSwap()
            : type == typeof(PrintedFineScale) ? new PrintedFineScale { Number = number }
            : throw new ArgumentException(type.FullName);

    private static IEnumerable<int> Row(int number) => Enumerable.Range(0, (number & 3) + 1).Select(i => unchecked(number + i));

    /// <summary>What can be seen of a value.</summary>
    public static string Show(object? value)
        => value switch
        {
            null => "null",
            string text => text,
            System.Collections.IEnumerable all => $"[{string.Join(", ", all.Cast<object?>().Select(Show))}]",
            PrintedPair pair => $"{pair.X} {pair.Y}",
            PrintedGauge gauge => Show(gauge.Value),
            PrintedCounter counter => Show(counter.X),
            PrintedSum sum => Show(sum.X),
            PrintedSigns signs => $"{signs.Value} {signs.Once}",
            PrintedSlip slip => Show(slip.Value),
            PrintedSwap or PrintedFineScale => "",
            _ => value.ToString()!,
        };

    public static string Ran<T>(Func<T> call) => "gives " + Show(call());

    public static string Ran(Action call)
    {
        call();
        return "returns";
    }
}
