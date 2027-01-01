// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections;
using System.Collections.Generic;
using System.Runtime.CompilerServices;

namespace Diesis.Samples.Memory;

internal class Node
{
    public int Number;
    public Node? Next;
    public int[] Row = [];

    public virtual int Kind() => 1;
}

internal sealed class Leaf : Node
{
    public long Weight;

    public override int Kind() => 2 + (int)Weight;
}

internal sealed class Twig : Node
{
    public override int Kind() => Next is null ? 30 : 31;
}

internal struct Kept(string? text, Node? it)
{
    public string? Text = text;
    public Node? It = it;
}

/// <summary>Two names that may be for one thing, or for two. The model has the answer for both.</summary>
internal static class Names
{
    public static int Write(Node a, Node b, int v) { a.Number = v; b.Number++; return a.Number; }
    public static int Write(int[] a, int[] b, int at, int v) { a[at] = v; b[0]++; return a[at]; }
    public static int Write(ref int a, ref int b, int v) { a = v; b++; return a; }
    public static int Write(int[] a, ref int b) { int before = a[0]; b = before + 1; return a[0] - before; }
    public static int Write(ReadOnlySpan<int> a, int[] b) { b[^1] = 7; return a[0]; }
    public static bool IsOne(Node? a, Node? b) => ReferenceEquals(a, b);
    public static bool AreOne(ref int a, ref int b) => Unsafe.AreSame(ref a, ref b);
    public static void Swap(ref int a, ref int b) => (a, b) = (b, a);
    public static void Swap(ref string? a, ref string? b) => (a, b) = (b, a);
    public static Node Link(Node a, Node b) { a.Next = b; b.Next = a; return b.Next.Next ?? b; }
    public static int Length(Node? it) { int n = 0; for (; it is not null && n < 50; it = it.Next) n++; return n; }
    public static void Mark(Node? it) { while (it is not null && it.Number != -1) { it.Number = -1; it = it.Next; } }
    public static ref int Longest(int[] a, int[] b) => ref (a.Length > b.Length ? ref a[0] : ref b[0]);
    public static void Raise(int[] a, int[] b) => Longest(a, b)++;
    public static ref int Of(Node it, int at) => ref (at < 0 ? ref it.Number : ref it.Row[at]);
    public static int RowOf(Node it, int at) { ref int place = ref Of(it, at); it.Row = [9, 9, 9]; place = 5; return it.Row.Length > 0 ? it.Row[0] : it.Number; }
    public static int AsAnother(ref Node a) => Unsafe.As<Node, Leaf>(ref a).Row.Length;
    public static void PutAnother(ref string a, object it) => Unsafe.As<string, object>(ref a) = it;
    public static int OfTheFirst(ref Kept a) => Unsafe.As<Kept, string>(ref a).Length;
    /// <summary>The library has a hidden class with the name of a hidden one of .NET, and here methods of both run that have one name.</summary>
    public static int RoomFor(int count) { var set = new HashSet<int>(count & 31); return HashHelpers.GetPrime(set.EnsureCapacity(0) + 1); }
    public static int[] Shared(int[] row, Node a, Node b) { a.Row = row; b.Row = row; a.Row[0] = 1; b.Row[0]++; return a.Row; }
}

/// <summary>What two ways make has one number on both, and it is known on each of them only what it is.</summary>
internal static class TwoWays
{
    public static int Kind(bool first, int weight) { Node it = first ? new Leaf { Weight = weight } : new Twig(); return it.Kind(); }
    public static int Row(bool first) { object it = first ? new int[3] : new long[4]; return it is int[] a ? a.Length : it is long[] b ? -b.Length : 0; }
    public static bool IsLeaf(bool first) { Node it = first ? new Leaf() : new Twig(); return it is Leaf; }
    public static object Boxed(bool first, int n) { object it = first ? n : (object)(long)n; return it is int whole ? whole + 1 : (long)it + 2; }
    public static int Call(bool first, int n) { Func<int, int> f = first ? static x => x + 1 : static x => x * 2; return f(n); }
    private static int LettersIn(this string? s, int more) => s is null ? -1 : s.Length + more;
    public static Func<int, int> WithItsText(string? s) => s.LettersIn;
    public static int CallWithItsText(string? s, int n) => WithItsText(s)(n);
    public static int CallWith(bool first, int n) { int m = n; Action f = first ? () => m++ : () => m *= 2; m += 5; f(); return m; }
    public static int InLoop(bool[] ways) { int sum = 0; foreach (bool way in ways) { Node it = way ? new Leaf() : new Twig(); sum += it.Kind(); } return sum; }
    public static string Name(bool first) { Exception it = first ? new InvalidOperationException() : new ArgumentException(null, nameof(first)); try { throw it; } catch (ArgumentException) { return "argument"; } catch (InvalidOperationException) { return "operation"; } }
    public static int Copies(bool first) { Array it = first ? new byte[] { 1, 2 } : new int[] { 3 }; object copy = it.Clone(); return copy is byte[] few ? few.Length : ((int[])copy)[0]; }
    public static Node Kept(Node given, bool own) { Node it = own ? new Leaf() : given; it.Number = it.Kind(); return it; }
}
