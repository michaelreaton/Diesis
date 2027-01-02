// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Runtime.CompilerServices;

namespace Diesis.Samples.Memory;

internal sealed class RefusedException(int code) : Exception { public int Code { get; } = code; }

/// <summary>A static constructor that does not come to its end, when <see cref="Number"/> is what it is here.</summary>
internal static class Unready
{
    private const int Number = 0;
    public static readonly int Quotient = 7 / Of(Number);
    private static int Of(int n) => n;
}

/// <summary>How a method ends: with exceptions that are caught on the way, with <c>finally</c>, with conditions, and what is written until then.</summary>
internal static class Ends
{
    public static int Finally(int[] all, int at) { try { return all[at]; } finally { all[0]++; } }
    public static int Caught(int[] all, int at) { try { all[at] = 1; return 1; } catch (IndexOutOfRangeException) { return -1; } catch (NullReferenceException) { return -2; } }
    public static int When(int n, int m) { try { return n > 3 ? throw new RefusedException(n) : m / n; } catch (RefusedException it) when (it.Code > m) { return it.Code; } catch (DivideByZeroException) { return -1; } }
    public static int Again(int[] all) { try { try { return all[3]; } catch { all[0] = 5; throw; } } catch (Exception it) { return it is IndexOutOfRangeException ? all[0] : -1; } }
    public static int Nested(int n) { int log = 0; try { try { if (n == 1) throw new RefusedException(1); log += 1; } finally { log += 10; if (n == 2) Fail(); } } catch (RefusedException) { log += 100; } catch (ArgumentException) { log += 1000; } return log; }
    public static int Leaves(int[] all) { for (int i = 0; ; i++) { try { if (i >= all.Length) break; if (all[i] == 3) continue; if (all[i] == 4) return i; } finally { all[0]++; if (i > 20) Fail(); } } return -1; }
    private static void Fail() => throw new ArgumentException(null, nameof(Fail));
    public static bool OfMany(Exception[]? all) => new AggregateException(all!).InnerExceptions is not null;
    /// <summary>The constructor throws another exception than the one that the code names.</summary>
    public static int ThrowsOneWithoutAList(int a) => a > 5 ? a : throw new AggregateException((IEnumerable<Exception>)null!);
    public static string? OfOneThatKeepsAName(string? name) => new System.Globalization.CultureNotFoundException(nameof(name), name, "not there").InvalidCultureName;
    public static long OfOneThatKeepsATime(string? text, long ticks) => new System.Text.RegularExpressions.RegexMatchTimeoutException(text!, "a+", new TimeSpan(ticks)) is { Input: var input } it && input == text ? it.MatchTimeout.Ticks : -1;
    public static int ThrowsOneThatKeepsATime(string? text, int a) => a > 5 ? a : throw new System.Text.RegularExpressions.RegexMatchTimeoutException(text!, "a+", new TimeSpan(a));
    public static int NoRoom(bool isFull) => isFull ? throw new InsufficientMemoryException() : 1;
    public static int OfUnready(bool reads) => reads ? Unready.Quotient : 1;
    public static object Cast(object it) => (string)it;
    public static int Unbox(object it) => (int)it;
    public static long UnboxLong(object it) => it is long n ? n : -1;
    public static void Store(object[] all, object one) => all[0] = one;
    public static int[] New(int count) => new int[count];
    public static int Checked(int a, int b) => checked(a * b + a);
    public static byte Narrow(long a) => checked((byte)a);
    public static int Order(double a, double b) => a < b ? -1 : a > b ? 1 : a == b ? 0 : 2;
    public static bool IsWithin(double a, double low, double high) => a >= low && a <= high;
    public static bool IsNotWithin(float a, float low, float high) => !(a >= low) || !(a <= high);
    public static int Rounds(double a) { int n = 0; while (!(a <= 1) && n < 9) { a /= 2; n++; } return n; }
    public static int Depth(int n) => n <= 0 ? 0 : 1 + Depth(n - 1);
    public static bool IsEven(int n) => n == 0 || IsOdd(n - 1);
    private static bool IsOdd(int n) => n != 0 && IsEven(n - 1);
    public static int EvenOr(int n) => IsEven(n & 15) ? n : -n;
}

internal interface IShape { int Area(); int Twice() => 2 * Area(); }
internal sealed class Square(int side) : IShape { public int Side = side; public int Area() => Side * Side; }
internal struct Strip : IShape { public int Length, Width; public int Area() { Length++; return Length * Width; } }

public class Pause { public virtual int Take() => 0; }

/// <summary>Nobody knows how long this takes, and what other threads do meanwhile.</summary>
internal sealed class RealPause : Pause { public override int Take() { System.Threading.Thread.Sleep(0); return 1; } }

/// <summary>Calls of which the class of the object says where they go.</summary>
internal static class Calls
{
    public static int Area(IShape it) => it.Area() + it.Twice();
    public static int AreaOf(Square[] all) { int sum = 0; foreach (Square one in all) sum += one.Area(); return sum; }
    public static int OfBox(int a, int b) { IShape it = Boxed(new Strip { Length = a, Width = b }); return it.Area() * 100 + it.Area(); }
    private static IShape Boxed(Strip it) => it.Width < 0 ? new Square(1) : it;
    public static int OfStruct(ref Strip it) => it.Area() + it.Area();
    public static int Kind(Node it) => it.Kind();
    public static int Rest(Pause it) => it.Take();
    public static int KindOfRow(Node[] all) { int sum = 0; foreach (Node one in all) sum += one.Kind(); return sum; }
    public static int With(Func<int, int> f, int n) => f(f(n));
    public static int Closure(int[] all, int more) { int sum = 0; Action<int> add = n => sum += n + more; foreach (int one in all) add(one); return sum; }
    public static bool AreEqual(string? a, string? b) => EqualityComparer<string>.Default.Equals(a, b);
    public static int Compared(int a, int b) => Comparer<int>.Default.Compare(a, b);
    public static T Same<T>(T it) => it;
    public static int OfTypes(int n) => Same(n) + Same("abc").Length + (int)Same((long)n);
}
