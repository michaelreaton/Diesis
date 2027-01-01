// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;

namespace Diesis.Samples;

public struct Holder<T> { public T Part { get; set; } public int Count { get; set; } }

public sealed record Sheet<T>(T Part, int Count);

/// <summary>Another record can be derived from this one, so a call of its <c>Equals</c> may run that of the other.</summary>
public record Page<T>(T Part);

public readonly record struct Line<T>(T Part, int Count);

public sealed class Box<T> { public T? Part { get; set; } }

public sealed class Shelf<T> { public List<T> Parts { get; } = []; }

/// <summary>
/// A part of an array gets into something, and that into another method. Each class is one thing that a part can be in, and each method of it one way in which the array is written to afterwards, or the
/// part. The classes named <c>Copied</c> have a new array there in place of the part, so nothing that is written to the old one matters.
/// </summary>
public static class PartsInside
{
    public static void Change(byte[] a, int x) => a[1] = (byte)x;
    public static List<T> One<T>(T part) { var h = new List<T>(); h.Add(part); return h; }
    public static T Same<T>(T part) => part;
    public static T First<T>(IEnumerable<T> parts) { foreach (T part in parts) return part; throw new ArgumentException("nothing"); }
}

public static class ChangingAsItIs
{
    public static Memory<byte> Put(byte[] a) { return a.AsMemory(1); }
    public static Memory<byte> Again(byte[] a) => Put(a);
    public static Memory<byte> PutAndChange(byte[] a, int x) { var made = Put(a); a[1] = (byte)x; return made; }
    public static Memory<byte> ByItself(byte[] a, int n) => n <= 0 ? Put(a) : ByItself(a, n - 1);
    public static int Read(Memory<byte> h) => h.Span[0];
    public static int TheCaller(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return h.Span[0]; }
    public static int TheCallerOfAParameter(byte[] a, int x) { if (a.Length < 2) return -1; var h = Put(a); a[1] = (byte)x; return h.Span[0]; }
    public static int AnotherMethod(int x) { byte[] a = new byte[3]; var h = Put(a); PartsInside.Change(a, x); return h.Span[0]; }
    public static int ReadElsewhere(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return Read(h); }
    public static int TheMethodItself(int x) { byte[] a = new byte[3]; var h = PutAndChange(a, x); return h.Span[0]; }
    public static int ThroughTwoMethods(int x) { byte[] a = new byte[3]; var h = Again(a); a[1] = (byte)x; return h.Span[0]; }
    public static int ThroughItself(int x) { byte[] a = new byte[3]; var h = ByItself(a, 2); a[1] = (byte)x; return h.Span[0]; }
    public static int InARound(int x) { byte[] a = new byte[3]; int sum = 0; for (int i = 0; i < 3; i++) { var h = Put(a); a[1] += (byte)x; sum += h.Span[0]; } return sum; }
    public static Memory<byte> PutPartOfAPart(byte[] a) { return a.AsMemory(1).Slice(1); }
    public static int BehindAPartOfAPart(int x) { byte[] a = new byte[3]; var h = PutPartOfAPart(a); a[2] = (byte)x; return h.Span[0]; }
    public static Memory<byte> PutOfAMemory(Memory<byte> a) { return a.Slice(1); }
    public static int OfAMemory(int x) { byte[] a = new byte[3]; var h = PutOfAMemory(a); a[1] = (byte)x; return h.Span[0]; }
    public static int ThroughThePart(int x) { byte[] a = new byte[3]; var h = Put(a); h.Span[0] = (byte)x; return a[1]; }
}

public static class ChangingInAList
{
    public static List<Memory<byte>> Put(byte[] a) { var h = new List<Memory<byte>>(); h.Add(a.AsMemory(1)); return h; }
    public static List<Memory<byte>> Again(byte[] a) => Put(a);
    public static List<Memory<byte>> PutAndChange(byte[] a, int x) { var made = Put(a); a[1] = (byte)x; return made; }
    public static List<Memory<byte>> ByItself(byte[] a, int n) => n <= 0 ? Put(a) : ByItself(a, n - 1);
    public static int Read(List<Memory<byte>> h) => h[0].Span[0];
    public static int TheCaller(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return h[0].Span[0]; }
    public static int TheCallerOfAParameter(byte[] a, int x) { if (a.Length < 2) return -1; var h = Put(a); a[1] = (byte)x; return h[0].Span[0]; }
    public static int AnotherMethod(int x) { byte[] a = new byte[3]; var h = Put(a); PartsInside.Change(a, x); return h[0].Span[0]; }
    public static int ReadElsewhere(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return Read(h); }
    public static int TheMethodItself(int x) { byte[] a = new byte[3]; var h = PutAndChange(a, x); return h[0].Span[0]; }
    public static int ThroughTwoMethods(int x) { byte[] a = new byte[3]; var h = Again(a); a[1] = (byte)x; return h[0].Span[0]; }
    public static int ThroughItself(int x) { byte[] a = new byte[3]; var h = ByItself(a, 2); a[1] = (byte)x; return h[0].Span[0]; }
    public static int InARound(int x) { byte[] a = new byte[3]; int sum = 0; for (int i = 0; i < 3; i++) { var h = Put(a); a[1] += (byte)x; sum += h[0].Span[0]; } return sum; }
    public static List<Memory<byte>> PutPartOfAPart(byte[] a) { var h = new List<Memory<byte>>(); h.Add(a.AsMemory(1).Slice(1)); return h; }
    public static int BehindAPartOfAPart(int x) { byte[] a = new byte[3]; var h = PutPartOfAPart(a); a[2] = (byte)x; return h[0].Span[0]; }
    public static List<Memory<byte>> PutOfAMemory(Memory<byte> a) { var h = new List<Memory<byte>>(); h.Add(a.Slice(1)); return h; }
    public static int OfAMemory(int x) { byte[] a = new byte[3]; var h = PutOfAMemory(a); a[1] = (byte)x; return h[0].Span[0]; }
    public static int ThroughThePart(int x) { byte[] a = new byte[3]; var h = Put(a); h[0].Span[0] = (byte)x; return a[1]; }
    public static void Into(List<Memory<byte>> h, byte[] a) { h.Add(a.AsMemory(1)); }
    public static void IntoAndChange(List<Memory<byte>> h, byte[] a, int x) { h.Add(a.AsMemory(1)); a[1] = (byte)x; }
    public static int AfterItIsGiven(int x) { byte[] a = new byte[3]; var h = new List<Memory<byte>>(); Into(h, a); a[1] = (byte)x; return h[0].Span[0]; }
    public static int WhereItIsGiven(int x) { byte[] a = new byte[3]; var h = new List<Memory<byte>>(); IntoAndChange(h, a, x); return h[0].Span[0]; }
}

public static class ChangingInBraces
{
    public static List<Memory<byte>> Put(byte[] a) { return new() { a.AsMemory(1) }; }
    public static List<Memory<byte>> Again(byte[] a) => Put(a);
    public static List<Memory<byte>> PutAndChange(byte[] a, int x) { var made = Put(a); a[1] = (byte)x; return made; }
    public static List<Memory<byte>> ByItself(byte[] a, int n) => n <= 0 ? Put(a) : ByItself(a, n - 1);
    public static int Read(List<Memory<byte>> h) => h[0].Span[0];
    public static int TheCaller(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return h[0].Span[0]; }
    public static int TheCallerOfAParameter(byte[] a, int x) { if (a.Length < 2) return -1; var h = Put(a); a[1] = (byte)x; return h[0].Span[0]; }
    public static int AnotherMethod(int x) { byte[] a = new byte[3]; var h = Put(a); PartsInside.Change(a, x); return h[0].Span[0]; }
    public static int ReadElsewhere(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return Read(h); }
    public static int TheMethodItself(int x) { byte[] a = new byte[3]; var h = PutAndChange(a, x); return h[0].Span[0]; }
    public static int ThroughTwoMethods(int x) { byte[] a = new byte[3]; var h = Again(a); a[1] = (byte)x; return h[0].Span[0]; }
    public static int ThroughItself(int x) { byte[] a = new byte[3]; var h = ByItself(a, 2); a[1] = (byte)x; return h[0].Span[0]; }
    public static int InARound(int x) { byte[] a = new byte[3]; int sum = 0; for (int i = 0; i < 3; i++) { var h = Put(a); a[1] += (byte)x; sum += h[0].Span[0]; } return sum; }
    public static List<Memory<byte>> PutPartOfAPart(byte[] a) { return new() { a.AsMemory(1).Slice(1) }; }
    public static int BehindAPartOfAPart(int x) { byte[] a = new byte[3]; var h = PutPartOfAPart(a); a[2] = (byte)x; return h[0].Span[0]; }
    public static List<Memory<byte>> PutOfAMemory(Memory<byte> a) { return new() { a.Slice(1) }; }
    public static int OfAMemory(int x) { byte[] a = new byte[3]; var h = PutOfAMemory(a); a[1] = (byte)x; return h[0].Span[0]; }
    public static int ThroughThePart(int x) { byte[] a = new byte[3]; var h = Put(a); h[0].Span[0] = (byte)x; return a[1]; }
}

public static class ChangingInBrackets
{
    public static List<Memory<byte>> Put(byte[] a) { return [a.AsMemory(1)]; }
    public static List<Memory<byte>> Again(byte[] a) => Put(a);
    public static List<Memory<byte>> PutAndChange(byte[] a, int x) { var made = Put(a); a[1] = (byte)x; return made; }
    public static List<Memory<byte>> ByItself(byte[] a, int n) => n <= 0 ? Put(a) : ByItself(a, n - 1);
    public static int Read(List<Memory<byte>> h) => h[0].Span[0];
    public static int TheCaller(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return h[0].Span[0]; }
    public static int TheCallerOfAParameter(byte[] a, int x) { if (a.Length < 2) return -1; var h = Put(a); a[1] = (byte)x; return h[0].Span[0]; }
    public static int AnotherMethod(int x) { byte[] a = new byte[3]; var h = Put(a); PartsInside.Change(a, x); return h[0].Span[0]; }
    public static int ReadElsewhere(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return Read(h); }
    public static int TheMethodItself(int x) { byte[] a = new byte[3]; var h = PutAndChange(a, x); return h[0].Span[0]; }
    public static int ThroughTwoMethods(int x) { byte[] a = new byte[3]; var h = Again(a); a[1] = (byte)x; return h[0].Span[0]; }
    public static int ThroughItself(int x) { byte[] a = new byte[3]; var h = ByItself(a, 2); a[1] = (byte)x; return h[0].Span[0]; }
    public static int InARound(int x) { byte[] a = new byte[3]; int sum = 0; for (int i = 0; i < 3; i++) { var h = Put(a); a[1] += (byte)x; sum += h[0].Span[0]; } return sum; }
    public static List<Memory<byte>> PutPartOfAPart(byte[] a) { return [a.AsMemory(1).Slice(1)]; }
    public static int BehindAPartOfAPart(int x) { byte[] a = new byte[3]; var h = PutPartOfAPart(a); a[2] = (byte)x; return h[0].Span[0]; }
    public static List<Memory<byte>> PutOfAMemory(Memory<byte> a) { return [a.Slice(1)]; }
    public static int OfAMemory(int x) { byte[] a = new byte[3]; var h = PutOfAMemory(a); a[1] = (byte)x; return h[0].Span[0]; }
    public static int ThroughThePart(int x) { byte[] a = new byte[3]; var h = Put(a); h[0].Span[0] = (byte)x; return a[1]; }
}

public static class ChangingInAnArray
{
    public static Memory<byte>[] Put(byte[] a) { var h = new Memory<byte>[1]; h[0] = a.AsMemory(1); return h; }
    public static Memory<byte>[] Again(byte[] a) => Put(a);
    public static Memory<byte>[] PutAndChange(byte[] a, int x) { var made = Put(a); a[1] = (byte)x; return made; }
    public static Memory<byte>[] ByItself(byte[] a, int n) => n <= 0 ? Put(a) : ByItself(a, n - 1);
    public static int Read(Memory<byte>[] h) => h[0].Span[0];
    public static int TheCaller(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return h[0].Span[0]; }
    public static int TheCallerOfAParameter(byte[] a, int x) { if (a.Length < 2) return -1; var h = Put(a); a[1] = (byte)x; return h[0].Span[0]; }
    public static int AnotherMethod(int x) { byte[] a = new byte[3]; var h = Put(a); PartsInside.Change(a, x); return h[0].Span[0]; }
    public static int ReadElsewhere(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return Read(h); }
    public static int TheMethodItself(int x) { byte[] a = new byte[3]; var h = PutAndChange(a, x); return h[0].Span[0]; }
    public static int ThroughTwoMethods(int x) { byte[] a = new byte[3]; var h = Again(a); a[1] = (byte)x; return h[0].Span[0]; }
    public static int ThroughItself(int x) { byte[] a = new byte[3]; var h = ByItself(a, 2); a[1] = (byte)x; return h[0].Span[0]; }
    public static int InARound(int x) { byte[] a = new byte[3]; int sum = 0; for (int i = 0; i < 3; i++) { var h = Put(a); a[1] += (byte)x; sum += h[0].Span[0]; } return sum; }
    public static Memory<byte>[] PutPartOfAPart(byte[] a) { var h = new Memory<byte>[1]; h[0] = a.AsMemory(1).Slice(1); return h; }
    public static int BehindAPartOfAPart(int x) { byte[] a = new byte[3]; var h = PutPartOfAPart(a); a[2] = (byte)x; return h[0].Span[0]; }
    public static Memory<byte>[] PutOfAMemory(Memory<byte> a) { var h = new Memory<byte>[1]; h[0] = a.Slice(1); return h; }
    public static int OfAMemory(int x) { byte[] a = new byte[3]; var h = PutOfAMemory(a); a[1] = (byte)x; return h[0].Span[0]; }
    public static int ThroughThePart(int x) { byte[] a = new byte[3]; var h = Put(a); h[0].Span[0] = (byte)x; return a[1]; }
    public static void Into(Memory<byte>[] h, byte[] a) { h[0] = a.AsMemory(1); }
    public static void IntoAndChange(Memory<byte>[] h, byte[] a, int x) { h[0] = a.AsMemory(1); a[1] = (byte)x; }
    public static int AfterItIsGiven(int x) { byte[] a = new byte[3]; var h = new Memory<byte>[1]; Into(h, a); a[1] = (byte)x; return h[0].Span[0]; }
    public static int WhereItIsGiven(int x) { byte[] a = new byte[3]; var h = new Memory<byte>[1]; IntoAndChange(h, a, x); return h[0].Span[0]; }
}

public static class ChangingInAListOfLists
{
    public static List<List<Memory<byte>>> Put(byte[] a) { var h = new List<List<Memory<byte>>>(); var one = new List<Memory<byte>>(); one.Add(a.AsMemory(1)); h.Add(one); return h; }
    public static List<List<Memory<byte>>> Again(byte[] a) => Put(a);
    public static List<List<Memory<byte>>> PutAndChange(byte[] a, int x) { var made = Put(a); a[1] = (byte)x; return made; }
    public static List<List<Memory<byte>>> ByItself(byte[] a, int n) => n <= 0 ? Put(a) : ByItself(a, n - 1);
    public static int Read(List<List<Memory<byte>>> h) => h[0][0].Span[0];
    public static int TheCaller(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return h[0][0].Span[0]; }
    public static int TheCallerOfAParameter(byte[] a, int x) { if (a.Length < 2) return -1; var h = Put(a); a[1] = (byte)x; return h[0][0].Span[0]; }
    public static int AnotherMethod(int x) { byte[] a = new byte[3]; var h = Put(a); PartsInside.Change(a, x); return h[0][0].Span[0]; }
    public static int ReadElsewhere(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return Read(h); }
    public static int TheMethodItself(int x) { byte[] a = new byte[3]; var h = PutAndChange(a, x); return h[0][0].Span[0]; }
    public static int ThroughTwoMethods(int x) { byte[] a = new byte[3]; var h = Again(a); a[1] = (byte)x; return h[0][0].Span[0]; }
    public static int ThroughItself(int x) { byte[] a = new byte[3]; var h = ByItself(a, 2); a[1] = (byte)x; return h[0][0].Span[0]; }
    public static int InARound(int x) { byte[] a = new byte[3]; int sum = 0; for (int i = 0; i < 3; i++) { var h = Put(a); a[1] += (byte)x; sum += h[0][0].Span[0]; } return sum; }
    public static List<List<Memory<byte>>> PutPartOfAPart(byte[] a) { var h = new List<List<Memory<byte>>>(); var one = new List<Memory<byte>>(); one.Add(a.AsMemory(1).Slice(1)); h.Add(one); return h; }
    public static int BehindAPartOfAPart(int x) { byte[] a = new byte[3]; var h = PutPartOfAPart(a); a[2] = (byte)x; return h[0][0].Span[0]; }
    public static List<List<Memory<byte>>> PutOfAMemory(Memory<byte> a) { var h = new List<List<Memory<byte>>>(); var one = new List<Memory<byte>>(); one.Add(a.Slice(1)); h.Add(one); return h; }
    public static int OfAMemory(int x) { byte[] a = new byte[3]; var h = PutOfAMemory(a); a[1] = (byte)x; return h[0][0].Span[0]; }
    public static int ThroughThePart(int x) { byte[] a = new byte[3]; var h = Put(a); h[0][0].Span[0] = (byte)x; return a[1]; }
}

public static class ChangingInAStruct
{
    public static Holder<Memory<byte>> Put(byte[] a) { return new() { Part = a.AsMemory(1), Count = 1 }; }
    public static Holder<Memory<byte>> Again(byte[] a) => Put(a);
    public static Holder<Memory<byte>> PutAndChange(byte[] a, int x) { var made = Put(a); a[1] = (byte)x; return made; }
    public static Holder<Memory<byte>> ByItself(byte[] a, int n) => n <= 0 ? Put(a) : ByItself(a, n - 1);
    public static int Read(Holder<Memory<byte>> h) => h.Part.Span[0];
    public static int TheCaller(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return h.Part.Span[0]; }
    public static int TheCallerOfAParameter(byte[] a, int x) { if (a.Length < 2) return -1; var h = Put(a); a[1] = (byte)x; return h.Part.Span[0]; }
    public static int AnotherMethod(int x) { byte[] a = new byte[3]; var h = Put(a); PartsInside.Change(a, x); return h.Part.Span[0]; }
    public static int ReadElsewhere(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return Read(h); }
    public static int TheMethodItself(int x) { byte[] a = new byte[3]; var h = PutAndChange(a, x); return h.Part.Span[0]; }
    public static int ThroughTwoMethods(int x) { byte[] a = new byte[3]; var h = Again(a); a[1] = (byte)x; return h.Part.Span[0]; }
    public static int ThroughItself(int x) { byte[] a = new byte[3]; var h = ByItself(a, 2); a[1] = (byte)x; return h.Part.Span[0]; }
    public static int InARound(int x) { byte[] a = new byte[3]; int sum = 0; for (int i = 0; i < 3; i++) { var h = Put(a); a[1] += (byte)x; sum += h.Part.Span[0]; } return sum; }
    public static Holder<Memory<byte>> PutPartOfAPart(byte[] a) { return new() { Part = a.AsMemory(1).Slice(1), Count = 1 }; }
    public static int BehindAPartOfAPart(int x) { byte[] a = new byte[3]; var h = PutPartOfAPart(a); a[2] = (byte)x; return h.Part.Span[0]; }
    public static Holder<Memory<byte>> PutOfAMemory(Memory<byte> a) { return new() { Part = a.Slice(1), Count = 1 }; }
    public static int OfAMemory(int x) { byte[] a = new byte[3]; var h = PutOfAMemory(a); a[1] = (byte)x; return h.Part.Span[0]; }
    public static int ThroughThePart(int x) { byte[] a = new byte[3]; var h = Put(a); h.Part.Span[0] = (byte)x; return a[1]; }
}

public static class ChangingInARecord
{
    public static Sheet<Memory<byte>> Put(byte[] a) { return new(a.AsMemory(1), 1); }
    public static Sheet<Memory<byte>> Again(byte[] a) => Put(a);
    public static Sheet<Memory<byte>> PutAndChange(byte[] a, int x) { var made = Put(a); a[1] = (byte)x; return made; }
    public static Sheet<Memory<byte>> ByItself(byte[] a, int n) => n <= 0 ? Put(a) : ByItself(a, n - 1);
    public static int Read(Sheet<Memory<byte>> h) => h.Part.Span[0];
    public static int TheCaller(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return h.Part.Span[0]; }
    public static int TheCallerOfAParameter(byte[] a, int x) { if (a.Length < 2) return -1; var h = Put(a); a[1] = (byte)x; return h.Part.Span[0]; }
    public static int AnotherMethod(int x) { byte[] a = new byte[3]; var h = Put(a); PartsInside.Change(a, x); return h.Part.Span[0]; }
    public static int ReadElsewhere(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return Read(h); }
    public static int TheMethodItself(int x) { byte[] a = new byte[3]; var h = PutAndChange(a, x); return h.Part.Span[0]; }
    public static int ThroughTwoMethods(int x) { byte[] a = new byte[3]; var h = Again(a); a[1] = (byte)x; return h.Part.Span[0]; }
    public static int ThroughItself(int x) { byte[] a = new byte[3]; var h = ByItself(a, 2); a[1] = (byte)x; return h.Part.Span[0]; }
    public static int InARound(int x) { byte[] a = new byte[3]; int sum = 0; for (int i = 0; i < 3; i++) { var h = Put(a); a[1] += (byte)x; sum += h.Part.Span[0]; } return sum; }
    public static Sheet<Memory<byte>> PutPartOfAPart(byte[] a) { return new(a.AsMemory(1).Slice(1), 1); }
    public static int BehindAPartOfAPart(int x) { byte[] a = new byte[3]; var h = PutPartOfAPart(a); a[2] = (byte)x; return h.Part.Span[0]; }
    public static Sheet<Memory<byte>> PutOfAMemory(Memory<byte> a) { return new(a.Slice(1), 1); }
    public static int OfAMemory(int x) { byte[] a = new byte[3]; var h = PutOfAMemory(a); a[1] = (byte)x; return h.Part.Span[0]; }
    public static int ThroughThePart(int x) { byte[] a = new byte[3]; var h = Put(a); h.Part.Span[0] = (byte)x; return a[1]; }
}

public static class ChangingInARecordStruct
{
    public static Line<Memory<byte>> Put(byte[] a) { return new(a.AsMemory(1), 1); }
    public static Line<Memory<byte>> Again(byte[] a) => Put(a);
    public static Line<Memory<byte>> PutAndChange(byte[] a, int x) { var made = Put(a); a[1] = (byte)x; return made; }
    public static Line<Memory<byte>> ByItself(byte[] a, int n) => n <= 0 ? Put(a) : ByItself(a, n - 1);
    public static int Read(Line<Memory<byte>> h) => h.Part.Span[0];
    public static int TheCaller(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return h.Part.Span[0]; }
    public static int TheCallerOfAParameter(byte[] a, int x) { if (a.Length < 2) return -1; var h = Put(a); a[1] = (byte)x; return h.Part.Span[0]; }
    public static int AnotherMethod(int x) { byte[] a = new byte[3]; var h = Put(a); PartsInside.Change(a, x); return h.Part.Span[0]; }
    public static int ReadElsewhere(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return Read(h); }
    public static int TheMethodItself(int x) { byte[] a = new byte[3]; var h = PutAndChange(a, x); return h.Part.Span[0]; }
    public static int ThroughTwoMethods(int x) { byte[] a = new byte[3]; var h = Again(a); a[1] = (byte)x; return h.Part.Span[0]; }
    public static int ThroughItself(int x) { byte[] a = new byte[3]; var h = ByItself(a, 2); a[1] = (byte)x; return h.Part.Span[0]; }
    public static int InARound(int x) { byte[] a = new byte[3]; int sum = 0; for (int i = 0; i < 3; i++) { var h = Put(a); a[1] += (byte)x; sum += h.Part.Span[0]; } return sum; }
    public static Line<Memory<byte>> PutPartOfAPart(byte[] a) { return new(a.AsMemory(1).Slice(1), 1); }
    public static int BehindAPartOfAPart(int x) { byte[] a = new byte[3]; var h = PutPartOfAPart(a); a[2] = (byte)x; return h.Part.Span[0]; }
    public static Line<Memory<byte>> PutOfAMemory(Memory<byte> a) { return new(a.Slice(1), 1); }
    public static int OfAMemory(int x) { byte[] a = new byte[3]; var h = PutOfAMemory(a); a[1] = (byte)x; return h.Part.Span[0]; }
    public static int ThroughThePart(int x) { byte[] a = new byte[3]; var h = Put(a); h.Part.Span[0] = (byte)x; return a[1]; }
}

public static class ChangingInAnObject
{
    public static Box<Memory<byte>> Put(byte[] a) { var h = new Box<Memory<byte>>(); h.Part = a.AsMemory(1); return h; }
    public static Box<Memory<byte>> Again(byte[] a) => Put(a);
    public static Box<Memory<byte>> PutAndChange(byte[] a, int x) { var made = Put(a); a[1] = (byte)x; return made; }
    public static Box<Memory<byte>> ByItself(byte[] a, int n) => n <= 0 ? Put(a) : ByItself(a, n - 1);
    public static int Read(Box<Memory<byte>> h) => h.Part!.Span[0];
    public static int TheCaller(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return h.Part!.Span[0]; }
    public static int TheCallerOfAParameter(byte[] a, int x) { if (a.Length < 2) return -1; var h = Put(a); a[1] = (byte)x; return h.Part!.Span[0]; }
    public static int AnotherMethod(int x) { byte[] a = new byte[3]; var h = Put(a); PartsInside.Change(a, x); return h.Part!.Span[0]; }
    public static int ReadElsewhere(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return Read(h); }
    public static int TheMethodItself(int x) { byte[] a = new byte[3]; var h = PutAndChange(a, x); return h.Part!.Span[0]; }
    public static int ThroughTwoMethods(int x) { byte[] a = new byte[3]; var h = Again(a); a[1] = (byte)x; return h.Part!.Span[0]; }
    public static int ThroughItself(int x) { byte[] a = new byte[3]; var h = ByItself(a, 2); a[1] = (byte)x; return h.Part!.Span[0]; }
    public static int InARound(int x) { byte[] a = new byte[3]; int sum = 0; for (int i = 0; i < 3; i++) { var h = Put(a); a[1] += (byte)x; sum += h.Part!.Span[0]; } return sum; }
    public static Box<Memory<byte>> PutPartOfAPart(byte[] a) { var h = new Box<Memory<byte>>(); h.Part = a.AsMemory(1).Slice(1); return h; }
    public static int BehindAPartOfAPart(int x) { byte[] a = new byte[3]; var h = PutPartOfAPart(a); a[2] = (byte)x; return h.Part!.Span[0]; }
    public static Box<Memory<byte>> PutOfAMemory(Memory<byte> a) { var h = new Box<Memory<byte>>(); h.Part = a.Slice(1); return h; }
    public static int OfAMemory(int x) { byte[] a = new byte[3]; var h = PutOfAMemory(a); a[1] = (byte)x; return h.Part!.Span[0]; }
    public static int ThroughThePart(int x) { byte[] a = new byte[3]; var h = Put(a); h.Part!.Span[0] = (byte)x; return a[1]; }
    public static void Into(Box<Memory<byte>> h, byte[] a) { h.Part = a.AsMemory(1); }
    public static void IntoAndChange(Box<Memory<byte>> h, byte[] a, int x) { h.Part = a.AsMemory(1); a[1] = (byte)x; }
    public static int AfterItIsGiven(int x) { byte[] a = new byte[3]; var h = new Box<Memory<byte>>(); Into(h, a); a[1] = (byte)x; return h.Part!.Span[0]; }
    public static int WhereItIsGiven(int x) { byte[] a = new byte[3]; var h = new Box<Memory<byte>>(); IntoAndChange(h, a, x); return h.Part!.Span[0]; }
}

public static class ChangingInAListOfAnObject
{
    public static Shelf<Memory<byte>> Put(byte[] a) { var h = new Shelf<Memory<byte>>(); h.Parts.Add(a.AsMemory(1)); return h; }
    public static Shelf<Memory<byte>> Again(byte[] a) => Put(a);
    public static Shelf<Memory<byte>> PutAndChange(byte[] a, int x) { var made = Put(a); a[1] = (byte)x; return made; }
    public static Shelf<Memory<byte>> ByItself(byte[] a, int n) => n <= 0 ? Put(a) : ByItself(a, n - 1);
    public static int Read(Shelf<Memory<byte>> h) => h.Parts[0].Span[0];
    public static int TheCaller(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return h.Parts[0].Span[0]; }
    public static int TheCallerOfAParameter(byte[] a, int x) { if (a.Length < 2) return -1; var h = Put(a); a[1] = (byte)x; return h.Parts[0].Span[0]; }
    public static int AnotherMethod(int x) { byte[] a = new byte[3]; var h = Put(a); PartsInside.Change(a, x); return h.Parts[0].Span[0]; }
    public static int ReadElsewhere(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return Read(h); }
    public static int TheMethodItself(int x) { byte[] a = new byte[3]; var h = PutAndChange(a, x); return h.Parts[0].Span[0]; }
    public static int ThroughTwoMethods(int x) { byte[] a = new byte[3]; var h = Again(a); a[1] = (byte)x; return h.Parts[0].Span[0]; }
    public static int ThroughItself(int x) { byte[] a = new byte[3]; var h = ByItself(a, 2); a[1] = (byte)x; return h.Parts[0].Span[0]; }
    public static int InARound(int x) { byte[] a = new byte[3]; int sum = 0; for (int i = 0; i < 3; i++) { var h = Put(a); a[1] += (byte)x; sum += h.Parts[0].Span[0]; } return sum; }
    public static Shelf<Memory<byte>> PutPartOfAPart(byte[] a) { var h = new Shelf<Memory<byte>>(); h.Parts.Add(a.AsMemory(1).Slice(1)); return h; }
    public static int BehindAPartOfAPart(int x) { byte[] a = new byte[3]; var h = PutPartOfAPart(a); a[2] = (byte)x; return h.Parts[0].Span[0]; }
    public static Shelf<Memory<byte>> PutOfAMemory(Memory<byte> a) { var h = new Shelf<Memory<byte>>(); h.Parts.Add(a.Slice(1)); return h; }
    public static int OfAMemory(int x) { byte[] a = new byte[3]; var h = PutOfAMemory(a); a[1] = (byte)x; return h.Parts[0].Span[0]; }
    public static int ThroughThePart(int x) { byte[] a = new byte[3]; var h = Put(a); h.Parts[0].Span[0] = (byte)x; return a[1]; }
    public static void Into(Shelf<Memory<byte>> h, byte[] a) { h.Parts.Add(a.AsMemory(1)); }
    public static void IntoAndChange(Shelf<Memory<byte>> h, byte[] a, int x) { h.Parts.Add(a.AsMemory(1)); a[1] = (byte)x; }
    public static int AfterItIsGiven(int x) { byte[] a = new byte[3]; var h = new Shelf<Memory<byte>>(); Into(h, a); a[1] = (byte)x; return h.Parts[0].Span[0]; }
    public static int WhereItIsGiven(int x) { byte[] a = new byte[3]; var h = new Shelf<Memory<byte>>(); IntoAndChange(h, a, x); return h.Parts[0].Span[0]; }
}

public static class ChangingInATuple
{
    public static (Memory<byte>, int) Put(byte[] a) { return (a.AsMemory(1), 1); }
    public static (Memory<byte>, int) Again(byte[] a) => Put(a);
    public static (Memory<byte>, int) PutAndChange(byte[] a, int x) { var made = Put(a); a[1] = (byte)x; return made; }
    public static (Memory<byte>, int) ByItself(byte[] a, int n) => n <= 0 ? Put(a) : ByItself(a, n - 1);
    public static int Read((Memory<byte>, int) h) => h.Item1.Span[0];
    public static int TheCaller(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return h.Item1.Span[0]; }
    public static int TheCallerOfAParameter(byte[] a, int x) { if (a.Length < 2) return -1; var h = Put(a); a[1] = (byte)x; return h.Item1.Span[0]; }
    public static int AnotherMethod(int x) { byte[] a = new byte[3]; var h = Put(a); PartsInside.Change(a, x); return h.Item1.Span[0]; }
    public static int ReadElsewhere(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return Read(h); }
    public static int TheMethodItself(int x) { byte[] a = new byte[3]; var h = PutAndChange(a, x); return h.Item1.Span[0]; }
    public static int ThroughTwoMethods(int x) { byte[] a = new byte[3]; var h = Again(a); a[1] = (byte)x; return h.Item1.Span[0]; }
    public static int ThroughItself(int x) { byte[] a = new byte[3]; var h = ByItself(a, 2); a[1] = (byte)x; return h.Item1.Span[0]; }
    public static int InARound(int x) { byte[] a = new byte[3]; int sum = 0; for (int i = 0; i < 3; i++) { var h = Put(a); a[1] += (byte)x; sum += h.Item1.Span[0]; } return sum; }
    public static (Memory<byte>, int) PutPartOfAPart(byte[] a) { return (a.AsMemory(1).Slice(1), 1); }
    public static int BehindAPartOfAPart(int x) { byte[] a = new byte[3]; var h = PutPartOfAPart(a); a[2] = (byte)x; return h.Item1.Span[0]; }
    public static (Memory<byte>, int) PutOfAMemory(Memory<byte> a) { return (a.Slice(1), 1); }
    public static int OfAMemory(int x) { byte[] a = new byte[3]; var h = PutOfAMemory(a); a[1] = (byte)x; return h.Item1.Span[0]; }
    public static int ThroughThePart(int x) { byte[] a = new byte[3]; var h = Put(a); h.Item1.Span[0] = (byte)x; return a[1]; }
}

public static class ChangingInAListOfTuples
{
    public static List<(Memory<byte>, int)> Put(byte[] a) { var h = new List<(Memory<byte>, int)>(); h.Add((a.AsMemory(1), 1)); return h; }
    public static List<(Memory<byte>, int)> Again(byte[] a) => Put(a);
    public static List<(Memory<byte>, int)> PutAndChange(byte[] a, int x) { var made = Put(a); a[1] = (byte)x; return made; }
    public static List<(Memory<byte>, int)> ByItself(byte[] a, int n) => n <= 0 ? Put(a) : ByItself(a, n - 1);
    public static int Read(List<(Memory<byte>, int)> h) => h[0].Item1.Span[0];
    public static int TheCaller(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return h[0].Item1.Span[0]; }
    public static int TheCallerOfAParameter(byte[] a, int x) { if (a.Length < 2) return -1; var h = Put(a); a[1] = (byte)x; return h[0].Item1.Span[0]; }
    public static int AnotherMethod(int x) { byte[] a = new byte[3]; var h = Put(a); PartsInside.Change(a, x); return h[0].Item1.Span[0]; }
    public static int ReadElsewhere(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return Read(h); }
    public static int TheMethodItself(int x) { byte[] a = new byte[3]; var h = PutAndChange(a, x); return h[0].Item1.Span[0]; }
    public static int ThroughTwoMethods(int x) { byte[] a = new byte[3]; var h = Again(a); a[1] = (byte)x; return h[0].Item1.Span[0]; }
    public static int ThroughItself(int x) { byte[] a = new byte[3]; var h = ByItself(a, 2); a[1] = (byte)x; return h[0].Item1.Span[0]; }
    public static int InARound(int x) { byte[] a = new byte[3]; int sum = 0; for (int i = 0; i < 3; i++) { var h = Put(a); a[1] += (byte)x; sum += h[0].Item1.Span[0]; } return sum; }
    public static List<(Memory<byte>, int)> PutPartOfAPart(byte[] a) { var h = new List<(Memory<byte>, int)>(); h.Add((a.AsMemory(1).Slice(1), 1)); return h; }
    public static int BehindAPartOfAPart(int x) { byte[] a = new byte[3]; var h = PutPartOfAPart(a); a[2] = (byte)x; return h[0].Item1.Span[0]; }
    public static List<(Memory<byte>, int)> PutOfAMemory(Memory<byte> a) { var h = new List<(Memory<byte>, int)>(); h.Add((a.Slice(1), 1)); return h; }
    public static int OfAMemory(int x) { byte[] a = new byte[3]; var h = PutOfAMemory(a); a[1] = (byte)x; return h[0].Item1.Span[0]; }
    public static int ThroughThePart(int x) { byte[] a = new byte[3]; var h = Put(a); h[0].Item1.Span[0] = (byte)x; return a[1]; }
    public static void Into(List<(Memory<byte>, int)> h, byte[] a) { h.Add((a.AsMemory(1), 1)); }
    public static void IntoAndChange(List<(Memory<byte>, int)> h, byte[] a, int x) { h.Add((a.AsMemory(1), 1)); a[1] = (byte)x; }
    public static int AfterItIsGiven(int x) { byte[] a = new byte[3]; var h = new List<(Memory<byte>, int)>(); Into(h, a); a[1] = (byte)x; return h[0].Item1.Span[0]; }
    public static int WhereItIsGiven(int x) { byte[] a = new byte[3]; var h = new List<(Memory<byte>, int)>(); IntoAndChange(h, a, x); return h[0].Item1.Span[0]; }
}

public static class ChangingInAListOfStructs
{
    public static List<Holder<Memory<byte>>> Put(byte[] a) { var h = new List<Holder<Memory<byte>>>(); h.Add(new() { Part = a.AsMemory(1) }); return h; }
    public static List<Holder<Memory<byte>>> Again(byte[] a) => Put(a);
    public static List<Holder<Memory<byte>>> PutAndChange(byte[] a, int x) { var made = Put(a); a[1] = (byte)x; return made; }
    public static List<Holder<Memory<byte>>> ByItself(byte[] a, int n) => n <= 0 ? Put(a) : ByItself(a, n - 1);
    public static int Read(List<Holder<Memory<byte>>> h) => h[0].Part.Span[0];
    public static int TheCaller(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return h[0].Part.Span[0]; }
    public static int TheCallerOfAParameter(byte[] a, int x) { if (a.Length < 2) return -1; var h = Put(a); a[1] = (byte)x; return h[0].Part.Span[0]; }
    public static int AnotherMethod(int x) { byte[] a = new byte[3]; var h = Put(a); PartsInside.Change(a, x); return h[0].Part.Span[0]; }
    public static int ReadElsewhere(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return Read(h); }
    public static int TheMethodItself(int x) { byte[] a = new byte[3]; var h = PutAndChange(a, x); return h[0].Part.Span[0]; }
    public static int ThroughTwoMethods(int x) { byte[] a = new byte[3]; var h = Again(a); a[1] = (byte)x; return h[0].Part.Span[0]; }
    public static int ThroughItself(int x) { byte[] a = new byte[3]; var h = ByItself(a, 2); a[1] = (byte)x; return h[0].Part.Span[0]; }
    public static int InARound(int x) { byte[] a = new byte[3]; int sum = 0; for (int i = 0; i < 3; i++) { var h = Put(a); a[1] += (byte)x; sum += h[0].Part.Span[0]; } return sum; }
    public static List<Holder<Memory<byte>>> PutPartOfAPart(byte[] a) { var h = new List<Holder<Memory<byte>>>(); h.Add(new() { Part = a.AsMemory(1).Slice(1) }); return h; }
    public static int BehindAPartOfAPart(int x) { byte[] a = new byte[3]; var h = PutPartOfAPart(a); a[2] = (byte)x; return h[0].Part.Span[0]; }
    public static List<Holder<Memory<byte>>> PutOfAMemory(Memory<byte> a) { var h = new List<Holder<Memory<byte>>>(); h.Add(new() { Part = a.Slice(1) }); return h; }
    public static int OfAMemory(int x) { byte[] a = new byte[3]; var h = PutOfAMemory(a); a[1] = (byte)x; return h[0].Part.Span[0]; }
    public static int ThroughThePart(int x) { byte[] a = new byte[3]; var h = Put(a); h[0].Part.Span[0] = (byte)x; return a[1]; }
}

public static class ChangingInAPair
{
    public static KeyValuePair<int, Memory<byte>> Put(byte[] a) { return new(1, a.AsMemory(1)); }
    public static KeyValuePair<int, Memory<byte>> Again(byte[] a) => Put(a);
    public static KeyValuePair<int, Memory<byte>> PutAndChange(byte[] a, int x) { var made = Put(a); a[1] = (byte)x; return made; }
    public static KeyValuePair<int, Memory<byte>> ByItself(byte[] a, int n) => n <= 0 ? Put(a) : ByItself(a, n - 1);
    public static int Read(KeyValuePair<int, Memory<byte>> h) => h.Value.Span[0];
    public static int TheCaller(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return h.Value.Span[0]; }
    public static int TheCallerOfAParameter(byte[] a, int x) { if (a.Length < 2) return -1; var h = Put(a); a[1] = (byte)x; return h.Value.Span[0]; }
    public static int AnotherMethod(int x) { byte[] a = new byte[3]; var h = Put(a); PartsInside.Change(a, x); return h.Value.Span[0]; }
    public static int ReadElsewhere(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return Read(h); }
    public static int TheMethodItself(int x) { byte[] a = new byte[3]; var h = PutAndChange(a, x); return h.Value.Span[0]; }
    public static int ThroughTwoMethods(int x) { byte[] a = new byte[3]; var h = Again(a); a[1] = (byte)x; return h.Value.Span[0]; }
    public static int ThroughItself(int x) { byte[] a = new byte[3]; var h = ByItself(a, 2); a[1] = (byte)x; return h.Value.Span[0]; }
    public static int InARound(int x) { byte[] a = new byte[3]; int sum = 0; for (int i = 0; i < 3; i++) { var h = Put(a); a[1] += (byte)x; sum += h.Value.Span[0]; } return sum; }
    public static KeyValuePair<int, Memory<byte>> PutPartOfAPart(byte[] a) { return new(1, a.AsMemory(1).Slice(1)); }
    public static int BehindAPartOfAPart(int x) { byte[] a = new byte[3]; var h = PutPartOfAPart(a); a[2] = (byte)x; return h.Value.Span[0]; }
    public static KeyValuePair<int, Memory<byte>> PutOfAMemory(Memory<byte> a) { return new(1, a.Slice(1)); }
    public static int OfAMemory(int x) { byte[] a = new byte[3]; var h = PutOfAMemory(a); a[1] = (byte)x; return h.Value.Span[0]; }
    public static int ThroughThePart(int x) { byte[] a = new byte[3]; var h = Put(a); h.Value.Span[0] = (byte)x; return a[1]; }
}

public static class ChangingInAMap
{
    public static Dictionary<int, Memory<byte>> Put(byte[] a) { var h = new Dictionary<int, Memory<byte>>(); h.Add(1, a.AsMemory(1)); return h; }
    public static Dictionary<int, Memory<byte>> Again(byte[] a) => Put(a);
    public static Dictionary<int, Memory<byte>> PutAndChange(byte[] a, int x) { var made = Put(a); a[1] = (byte)x; return made; }
    public static Dictionary<int, Memory<byte>> ByItself(byte[] a, int n) => n <= 0 ? Put(a) : ByItself(a, n - 1);
    public static int Read(Dictionary<int, Memory<byte>> h) => h[1].Span[0];
    public static int TheCaller(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return h[1].Span[0]; }
    public static int TheCallerOfAParameter(byte[] a, int x) { if (a.Length < 2) return -1; var h = Put(a); a[1] = (byte)x; return h[1].Span[0]; }
    public static int AnotherMethod(int x) { byte[] a = new byte[3]; var h = Put(a); PartsInside.Change(a, x); return h[1].Span[0]; }
    public static int ReadElsewhere(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return Read(h); }
    public static int TheMethodItself(int x) { byte[] a = new byte[3]; var h = PutAndChange(a, x); return h[1].Span[0]; }
    public static int ThroughTwoMethods(int x) { byte[] a = new byte[3]; var h = Again(a); a[1] = (byte)x; return h[1].Span[0]; }
    public static int ThroughItself(int x) { byte[] a = new byte[3]; var h = ByItself(a, 2); a[1] = (byte)x; return h[1].Span[0]; }
    public static int InARound(int x) { byte[] a = new byte[3]; int sum = 0; for (int i = 0; i < 3; i++) { var h = Put(a); a[1] += (byte)x; sum += h[1].Span[0]; } return sum; }
    public static Dictionary<int, Memory<byte>> PutPartOfAPart(byte[] a) { var h = new Dictionary<int, Memory<byte>>(); h.Add(1, a.AsMemory(1).Slice(1)); return h; }
    public static int BehindAPartOfAPart(int x) { byte[] a = new byte[3]; var h = PutPartOfAPart(a); a[2] = (byte)x; return h[1].Span[0]; }
    public static Dictionary<int, Memory<byte>> PutOfAMemory(Memory<byte> a) { var h = new Dictionary<int, Memory<byte>>(); h.Add(1, a.Slice(1)); return h; }
    public static int OfAMemory(int x) { byte[] a = new byte[3]; var h = PutOfAMemory(a); a[1] = (byte)x; return h[1].Span[0]; }
    public static int ThroughThePart(int x) { byte[] a = new byte[3]; var h = Put(a); h[1].Span[0] = (byte)x; return a[1]; }
    public static void Into(Dictionary<int, Memory<byte>> h, byte[] a) { h.Add(1, a.AsMemory(1)); }
    public static void IntoAndChange(Dictionary<int, Memory<byte>> h, byte[] a, int x) { h.Add(1, a.AsMemory(1)); a[1] = (byte)x; }
    public static int AfterItIsGiven(int x) { byte[] a = new byte[3]; var h = new Dictionary<int, Memory<byte>>(); Into(h, a); a[1] = (byte)x; return h[1].Span[0]; }
    public static int WhereItIsGiven(int x) { byte[] a = new byte[3]; var h = new Dictionary<int, Memory<byte>>(); IntoAndChange(h, a, x); return h[1].Span[0]; }
}

public static class ChangingBehindAReadOnlyList
{
    public static IReadOnlyList<Memory<byte>> Put(byte[] a) { var h = new List<Memory<byte>>(); h.Add(a.AsMemory(1)); return h; }
    public static IReadOnlyList<Memory<byte>> Again(byte[] a) => Put(a);
    public static IReadOnlyList<Memory<byte>> PutAndChange(byte[] a, int x) { var made = Put(a); a[1] = (byte)x; return made; }
    public static IReadOnlyList<Memory<byte>> ByItself(byte[] a, int n) => n <= 0 ? Put(a) : ByItself(a, n - 1);
    public static int Read(IReadOnlyList<Memory<byte>> h) => h[0].Span[0];
    public static int TheCaller(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return h[0].Span[0]; }
    public static int TheCallerOfAParameter(byte[] a, int x) { if (a.Length < 2) return -1; var h = Put(a); a[1] = (byte)x; return h[0].Span[0]; }
    public static int AnotherMethod(int x) { byte[] a = new byte[3]; var h = Put(a); PartsInside.Change(a, x); return h[0].Span[0]; }
    public static int ReadElsewhere(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return Read(h); }
    public static int TheMethodItself(int x) { byte[] a = new byte[3]; var h = PutAndChange(a, x); return h[0].Span[0]; }
    public static int ThroughTwoMethods(int x) { byte[] a = new byte[3]; var h = Again(a); a[1] = (byte)x; return h[0].Span[0]; }
    public static int ThroughItself(int x) { byte[] a = new byte[3]; var h = ByItself(a, 2); a[1] = (byte)x; return h[0].Span[0]; }
    public static int InARound(int x) { byte[] a = new byte[3]; int sum = 0; for (int i = 0; i < 3; i++) { var h = Put(a); a[1] += (byte)x; sum += h[0].Span[0]; } return sum; }
    public static IReadOnlyList<Memory<byte>> PutPartOfAPart(byte[] a) { var h = new List<Memory<byte>>(); h.Add(a.AsMemory(1).Slice(1)); return h; }
    public static int BehindAPartOfAPart(int x) { byte[] a = new byte[3]; var h = PutPartOfAPart(a); a[2] = (byte)x; return h[0].Span[0]; }
    public static IReadOnlyList<Memory<byte>> PutOfAMemory(Memory<byte> a) { var h = new List<Memory<byte>>(); h.Add(a.Slice(1)); return h; }
    public static int OfAMemory(int x) { byte[] a = new byte[3]; var h = PutOfAMemory(a); a[1] = (byte)x; return h[0].Span[0]; }
    public static int ThroughThePart(int x) { byte[] a = new byte[3]; var h = Put(a); h[0].Span[0] = (byte)x; return a[1]; }
}

public static class ChangingBehindAnEnumerable
{
    public static IEnumerable<Memory<byte>> Put(byte[] a) { var h = new List<Memory<byte>>(); h.Add(a.AsMemory(1)); return h; }
    public static IEnumerable<Memory<byte>> Again(byte[] a) => Put(a);
    public static IEnumerable<Memory<byte>> PutAndChange(byte[] a, int x) { var made = Put(a); a[1] = (byte)x; return made; }
    public static IEnumerable<Memory<byte>> ByItself(byte[] a, int n) => n <= 0 ? Put(a) : ByItself(a, n - 1);
    public static int Read(IEnumerable<Memory<byte>> h) => PartsInside.First(h).Span[0];
    public static int TheCaller(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return PartsInside.First(h).Span[0]; }
    public static int TheCallerOfAParameter(byte[] a, int x) { if (a.Length < 2) return -1; var h = Put(a); a[1] = (byte)x; return PartsInside.First(h).Span[0]; }
    public static int AnotherMethod(int x) { byte[] a = new byte[3]; var h = Put(a); PartsInside.Change(a, x); return PartsInside.First(h).Span[0]; }
    public static int ReadElsewhere(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return Read(h); }
    public static int TheMethodItself(int x) { byte[] a = new byte[3]; var h = PutAndChange(a, x); return PartsInside.First(h).Span[0]; }
    public static int ThroughTwoMethods(int x) { byte[] a = new byte[3]; var h = Again(a); a[1] = (byte)x; return PartsInside.First(h).Span[0]; }
    public static int ThroughItself(int x) { byte[] a = new byte[3]; var h = ByItself(a, 2); a[1] = (byte)x; return PartsInside.First(h).Span[0]; }
    public static int InARound(int x) { byte[] a = new byte[3]; int sum = 0; for (int i = 0; i < 3; i++) { var h = Put(a); a[1] += (byte)x; sum += PartsInside.First(h).Span[0]; } return sum; }
    public static IEnumerable<Memory<byte>> PutPartOfAPart(byte[] a) { var h = new List<Memory<byte>>(); h.Add(a.AsMemory(1).Slice(1)); return h; }
    public static int BehindAPartOfAPart(int x) { byte[] a = new byte[3]; var h = PutPartOfAPart(a); a[2] = (byte)x; return PartsInside.First(h).Span[0]; }
    public static IEnumerable<Memory<byte>> PutOfAMemory(Memory<byte> a) { var h = new List<Memory<byte>>(); h.Add(a.Slice(1)); return h; }
    public static int OfAMemory(int x) { byte[] a = new byte[3]; var h = PutOfAMemory(a); a[1] = (byte)x; return PartsInside.First(h).Span[0]; }
    public static int ThroughThePart(int x) { byte[] a = new byte[3]; var h = Put(a); PartsInside.First(h).Span[0] = (byte)x; return a[1]; }
}

public static class ChangingOfAnyType
{
    public static List<Memory<byte>> Put(byte[] a) { return PartsInside.One<Memory<byte>>(a.AsMemory(1)); }
    public static List<Memory<byte>> Again(byte[] a) => Put(a);
    public static List<Memory<byte>> PutAndChange(byte[] a, int x) { var made = Put(a); a[1] = (byte)x; return made; }
    public static List<Memory<byte>> ByItself(byte[] a, int n) => n <= 0 ? Put(a) : ByItself(a, n - 1);
    public static int Read(List<Memory<byte>> h) => h[0].Span[0];
    public static int TheCaller(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return h[0].Span[0]; }
    public static int TheCallerOfAParameter(byte[] a, int x) { if (a.Length < 2) return -1; var h = Put(a); a[1] = (byte)x; return h[0].Span[0]; }
    public static int AnotherMethod(int x) { byte[] a = new byte[3]; var h = Put(a); PartsInside.Change(a, x); return h[0].Span[0]; }
    public static int ReadElsewhere(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return Read(h); }
    public static int TheMethodItself(int x) { byte[] a = new byte[3]; var h = PutAndChange(a, x); return h[0].Span[0]; }
    public static int ThroughTwoMethods(int x) { byte[] a = new byte[3]; var h = Again(a); a[1] = (byte)x; return h[0].Span[0]; }
    public static int ThroughItself(int x) { byte[] a = new byte[3]; var h = ByItself(a, 2); a[1] = (byte)x; return h[0].Span[0]; }
    public static int InARound(int x) { byte[] a = new byte[3]; int sum = 0; for (int i = 0; i < 3; i++) { var h = Put(a); a[1] += (byte)x; sum += h[0].Span[0]; } return sum; }
    public static List<Memory<byte>> PutPartOfAPart(byte[] a) { return PartsInside.One<Memory<byte>>(a.AsMemory(1).Slice(1)); }
    public static int BehindAPartOfAPart(int x) { byte[] a = new byte[3]; var h = PutPartOfAPart(a); a[2] = (byte)x; return h[0].Span[0]; }
    public static List<Memory<byte>> PutOfAMemory(Memory<byte> a) { return PartsInside.One<Memory<byte>>(a.Slice(1)); }
    public static int OfAMemory(int x) { byte[] a = new byte[3]; var h = PutOfAMemory(a); a[1] = (byte)x; return h[0].Span[0]; }
    public static int ThroughThePart(int x) { byte[] a = new byte[3]; var h = Put(a); h[0].Span[0] = (byte)x; return a[1]; }
}

public static class ChangingOfAnyTypeAsItIs
{
    public static Memory<byte> Put(byte[] a) { return PartsInside.Same<Memory<byte>>(a.AsMemory(1)); }
    public static Memory<byte> Again(byte[] a) => Put(a);
    public static Memory<byte> PutAndChange(byte[] a, int x) { var made = Put(a); a[1] = (byte)x; return made; }
    public static Memory<byte> ByItself(byte[] a, int n) => n <= 0 ? Put(a) : ByItself(a, n - 1);
    public static int Read(Memory<byte> h) => h.Span[0];
    public static int TheCaller(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return h.Span[0]; }
    public static int TheCallerOfAParameter(byte[] a, int x) { if (a.Length < 2) return -1; var h = Put(a); a[1] = (byte)x; return h.Span[0]; }
    public static int AnotherMethod(int x) { byte[] a = new byte[3]; var h = Put(a); PartsInside.Change(a, x); return h.Span[0]; }
    public static int ReadElsewhere(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return Read(h); }
    public static int TheMethodItself(int x) { byte[] a = new byte[3]; var h = PutAndChange(a, x); return h.Span[0]; }
    public static int ThroughTwoMethods(int x) { byte[] a = new byte[3]; var h = Again(a); a[1] = (byte)x; return h.Span[0]; }
    public static int ThroughItself(int x) { byte[] a = new byte[3]; var h = ByItself(a, 2); a[1] = (byte)x; return h.Span[0]; }
    public static int InARound(int x) { byte[] a = new byte[3]; int sum = 0; for (int i = 0; i < 3; i++) { var h = Put(a); a[1] += (byte)x; sum += h.Span[0]; } return sum; }
    public static Memory<byte> PutPartOfAPart(byte[] a) { return PartsInside.Same<Memory<byte>>(a.AsMemory(1).Slice(1)); }
    public static int BehindAPartOfAPart(int x) { byte[] a = new byte[3]; var h = PutPartOfAPart(a); a[2] = (byte)x; return h.Span[0]; }
    public static Memory<byte> PutOfAMemory(Memory<byte> a) { return PartsInside.Same<Memory<byte>>(a.Slice(1)); }
    public static int OfAMemory(int x) { byte[] a = new byte[3]; var h = PutOfAMemory(a); a[1] = (byte)x; return h.Span[0]; }
    public static int ThroughThePart(int x) { byte[] a = new byte[3]; var h = Put(a); h.Span[0] = (byte)x; return a[1]; }
}

public static class ChangingPerhapsNull
{
    public static Memory<byte>? Put(byte[] a) { return a.Length > 0 ? a.AsMemory(1) : null; }
    public static Memory<byte>? Again(byte[] a) => Put(a);
    public static Memory<byte>? PutAndChange(byte[] a, int x) { var made = Put(a); a[1] = (byte)x; return made; }
    public static Memory<byte>? ByItself(byte[] a, int n) => n <= 0 ? Put(a) : ByItself(a, n - 1);
    public static int Read(Memory<byte>? h) => h!.Value.Span[0];
    public static int TheCaller(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return h!.Value.Span[0]; }
    public static int TheCallerOfAParameter(byte[] a, int x) { if (a.Length < 2) return -1; var h = Put(a); a[1] = (byte)x; return h!.Value.Span[0]; }
    public static int AnotherMethod(int x) { byte[] a = new byte[3]; var h = Put(a); PartsInside.Change(a, x); return h!.Value.Span[0]; }
    public static int ReadElsewhere(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return Read(h); }
    public static int TheMethodItself(int x) { byte[] a = new byte[3]; var h = PutAndChange(a, x); return h!.Value.Span[0]; }
    public static int ThroughTwoMethods(int x) { byte[] a = new byte[3]; var h = Again(a); a[1] = (byte)x; return h!.Value.Span[0]; }
    public static int ThroughItself(int x) { byte[] a = new byte[3]; var h = ByItself(a, 2); a[1] = (byte)x; return h!.Value.Span[0]; }
    public static int InARound(int x) { byte[] a = new byte[3]; int sum = 0; for (int i = 0; i < 3; i++) { var h = Put(a); a[1] += (byte)x; sum += h!.Value.Span[0]; } return sum; }
    public static Memory<byte>? PutPartOfAPart(byte[] a) { return a.Length > 0 ? a.AsMemory(1).Slice(1) : null; }
    public static int BehindAPartOfAPart(int x) { byte[] a = new byte[3]; var h = PutPartOfAPart(a); a[2] = (byte)x; return h!.Value.Span[0]; }
    public static Memory<byte>? PutOfAMemory(Memory<byte> a) { return a.Length > 0 ? a.Slice(1) : null; }
    public static int OfAMemory(int x) { byte[] a = new byte[3]; var h = PutOfAMemory(a); a[1] = (byte)x; return h!.Value.Span[0]; }
    public static int ThroughThePart(int x) { byte[] a = new byte[3]; var h = Put(a); h!.Value.Span[0] = (byte)x; return a[1]; }
}

public static class ReadingAsItIs
{
    public static ReadOnlyMemory<byte> Put(byte[] a) { return a.AsMemory(1); }
    public static ReadOnlyMemory<byte> Again(byte[] a) => Put(a);
    public static ReadOnlyMemory<byte> PutAndChange(byte[] a, int x) { var made = Put(a); a[1] = (byte)x; return made; }
    public static ReadOnlyMemory<byte> ByItself(byte[] a, int n) => n <= 0 ? Put(a) : ByItself(a, n - 1);
    public static int Read(ReadOnlyMemory<byte> h) => h.Span[0];
    public static int TheCaller(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return h.Span[0]; }
    public static int TheCallerOfAParameter(byte[] a, int x) { if (a.Length < 2) return -1; var h = Put(a); a[1] = (byte)x; return h.Span[0]; }
    public static int AnotherMethod(int x) { byte[] a = new byte[3]; var h = Put(a); PartsInside.Change(a, x); return h.Span[0]; }
    public static int ReadElsewhere(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return Read(h); }
    public static int TheMethodItself(int x) { byte[] a = new byte[3]; var h = PutAndChange(a, x); return h.Span[0]; }
    public static int ThroughTwoMethods(int x) { byte[] a = new byte[3]; var h = Again(a); a[1] = (byte)x; return h.Span[0]; }
    public static int ThroughItself(int x) { byte[] a = new byte[3]; var h = ByItself(a, 2); a[1] = (byte)x; return h.Span[0]; }
    public static int InARound(int x) { byte[] a = new byte[3]; int sum = 0; for (int i = 0; i < 3; i++) { var h = Put(a); a[1] += (byte)x; sum += h.Span[0]; } return sum; }
    public static ReadOnlyMemory<byte> PutPartOfAPart(byte[] a) { return a.AsMemory(1).Slice(1); }
    public static int BehindAPartOfAPart(int x) { byte[] a = new byte[3]; var h = PutPartOfAPart(a); a[2] = (byte)x; return h.Span[0]; }
    public static ReadOnlyMemory<byte> PutOfAMemory(ReadOnlyMemory<byte> a) { return a.Slice(1); }
    public static int OfAMemory(int x) { byte[] a = new byte[3]; var h = PutOfAMemory(a); a[1] = (byte)x; return h.Span[0]; }
}

public static class ReadingInAList
{
    public static List<ReadOnlyMemory<byte>> Put(byte[] a) { var h = new List<ReadOnlyMemory<byte>>(); h.Add(a.AsMemory(1)); return h; }
    public static List<ReadOnlyMemory<byte>> Again(byte[] a) => Put(a);
    public static List<ReadOnlyMemory<byte>> PutAndChange(byte[] a, int x) { var made = Put(a); a[1] = (byte)x; return made; }
    public static List<ReadOnlyMemory<byte>> ByItself(byte[] a, int n) => n <= 0 ? Put(a) : ByItself(a, n - 1);
    public static int Read(List<ReadOnlyMemory<byte>> h) => h[0].Span[0];
    public static int TheCaller(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return h[0].Span[0]; }
    public static int TheCallerOfAParameter(byte[] a, int x) { if (a.Length < 2) return -1; var h = Put(a); a[1] = (byte)x; return h[0].Span[0]; }
    public static int AnotherMethod(int x) { byte[] a = new byte[3]; var h = Put(a); PartsInside.Change(a, x); return h[0].Span[0]; }
    public static int ReadElsewhere(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return Read(h); }
    public static int TheMethodItself(int x) { byte[] a = new byte[3]; var h = PutAndChange(a, x); return h[0].Span[0]; }
    public static int ThroughTwoMethods(int x) { byte[] a = new byte[3]; var h = Again(a); a[1] = (byte)x; return h[0].Span[0]; }
    public static int ThroughItself(int x) { byte[] a = new byte[3]; var h = ByItself(a, 2); a[1] = (byte)x; return h[0].Span[0]; }
    public static int InARound(int x) { byte[] a = new byte[3]; int sum = 0; for (int i = 0; i < 3; i++) { var h = Put(a); a[1] += (byte)x; sum += h[0].Span[0]; } return sum; }
    public static List<ReadOnlyMemory<byte>> PutPartOfAPart(byte[] a) { var h = new List<ReadOnlyMemory<byte>>(); h.Add(a.AsMemory(1).Slice(1)); return h; }
    public static int BehindAPartOfAPart(int x) { byte[] a = new byte[3]; var h = PutPartOfAPart(a); a[2] = (byte)x; return h[0].Span[0]; }
    public static List<ReadOnlyMemory<byte>> PutOfAMemory(ReadOnlyMemory<byte> a) { var h = new List<ReadOnlyMemory<byte>>(); h.Add(a.Slice(1)); return h; }
    public static int OfAMemory(int x) { byte[] a = new byte[3]; var h = PutOfAMemory(a); a[1] = (byte)x; return h[0].Span[0]; }
    public static void Into(List<ReadOnlyMemory<byte>> h, byte[] a) { h.Add(a.AsMemory(1)); }
    public static void IntoAndChange(List<ReadOnlyMemory<byte>> h, byte[] a, int x) { h.Add(a.AsMemory(1)); a[1] = (byte)x; }
    public static int AfterItIsGiven(int x) { byte[] a = new byte[3]; var h = new List<ReadOnlyMemory<byte>>(); Into(h, a); a[1] = (byte)x; return h[0].Span[0]; }
    public static int WhereItIsGiven(int x) { byte[] a = new byte[3]; var h = new List<ReadOnlyMemory<byte>>(); IntoAndChange(h, a, x); return h[0].Span[0]; }
}

public static class ReadingInBraces
{
    public static List<ReadOnlyMemory<byte>> Put(byte[] a) { return new() { a.AsMemory(1) }; }
    public static List<ReadOnlyMemory<byte>> Again(byte[] a) => Put(a);
    public static List<ReadOnlyMemory<byte>> PutAndChange(byte[] a, int x) { var made = Put(a); a[1] = (byte)x; return made; }
    public static List<ReadOnlyMemory<byte>> ByItself(byte[] a, int n) => n <= 0 ? Put(a) : ByItself(a, n - 1);
    public static int Read(List<ReadOnlyMemory<byte>> h) => h[0].Span[0];
    public static int TheCaller(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return h[0].Span[0]; }
    public static int TheCallerOfAParameter(byte[] a, int x) { if (a.Length < 2) return -1; var h = Put(a); a[1] = (byte)x; return h[0].Span[0]; }
    public static int AnotherMethod(int x) { byte[] a = new byte[3]; var h = Put(a); PartsInside.Change(a, x); return h[0].Span[0]; }
    public static int ReadElsewhere(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return Read(h); }
    public static int TheMethodItself(int x) { byte[] a = new byte[3]; var h = PutAndChange(a, x); return h[0].Span[0]; }
    public static int ThroughTwoMethods(int x) { byte[] a = new byte[3]; var h = Again(a); a[1] = (byte)x; return h[0].Span[0]; }
    public static int ThroughItself(int x) { byte[] a = new byte[3]; var h = ByItself(a, 2); a[1] = (byte)x; return h[0].Span[0]; }
    public static int InARound(int x) { byte[] a = new byte[3]; int sum = 0; for (int i = 0; i < 3; i++) { var h = Put(a); a[1] += (byte)x; sum += h[0].Span[0]; } return sum; }
    public static List<ReadOnlyMemory<byte>> PutPartOfAPart(byte[] a) { return new() { a.AsMemory(1).Slice(1) }; }
    public static int BehindAPartOfAPart(int x) { byte[] a = new byte[3]; var h = PutPartOfAPart(a); a[2] = (byte)x; return h[0].Span[0]; }
    public static List<ReadOnlyMemory<byte>> PutOfAMemory(ReadOnlyMemory<byte> a) { return new() { a.Slice(1) }; }
    public static int OfAMemory(int x) { byte[] a = new byte[3]; var h = PutOfAMemory(a); a[1] = (byte)x; return h[0].Span[0]; }
}

public static class ReadingInBrackets
{
    public static List<ReadOnlyMemory<byte>> Put(byte[] a) { return [a.AsMemory(1)]; }
    public static List<ReadOnlyMemory<byte>> Again(byte[] a) => Put(a);
    public static List<ReadOnlyMemory<byte>> PutAndChange(byte[] a, int x) { var made = Put(a); a[1] = (byte)x; return made; }
    public static List<ReadOnlyMemory<byte>> ByItself(byte[] a, int n) => n <= 0 ? Put(a) : ByItself(a, n - 1);
    public static int Read(List<ReadOnlyMemory<byte>> h) => h[0].Span[0];
    public static int TheCaller(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return h[0].Span[0]; }
    public static int TheCallerOfAParameter(byte[] a, int x) { if (a.Length < 2) return -1; var h = Put(a); a[1] = (byte)x; return h[0].Span[0]; }
    public static int AnotherMethod(int x) { byte[] a = new byte[3]; var h = Put(a); PartsInside.Change(a, x); return h[0].Span[0]; }
    public static int ReadElsewhere(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return Read(h); }
    public static int TheMethodItself(int x) { byte[] a = new byte[3]; var h = PutAndChange(a, x); return h[0].Span[0]; }
    public static int ThroughTwoMethods(int x) { byte[] a = new byte[3]; var h = Again(a); a[1] = (byte)x; return h[0].Span[0]; }
    public static int ThroughItself(int x) { byte[] a = new byte[3]; var h = ByItself(a, 2); a[1] = (byte)x; return h[0].Span[0]; }
    public static int InARound(int x) { byte[] a = new byte[3]; int sum = 0; for (int i = 0; i < 3; i++) { var h = Put(a); a[1] += (byte)x; sum += h[0].Span[0]; } return sum; }
    public static List<ReadOnlyMemory<byte>> PutPartOfAPart(byte[] a) { return [a.AsMemory(1).Slice(1)]; }
    public static int BehindAPartOfAPart(int x) { byte[] a = new byte[3]; var h = PutPartOfAPart(a); a[2] = (byte)x; return h[0].Span[0]; }
    public static List<ReadOnlyMemory<byte>> PutOfAMemory(ReadOnlyMemory<byte> a) { return [a.Slice(1)]; }
    public static int OfAMemory(int x) { byte[] a = new byte[3]; var h = PutOfAMemory(a); a[1] = (byte)x; return h[0].Span[0]; }
}

public static class ReadingInAnArray
{
    public static ReadOnlyMemory<byte>[] Put(byte[] a) { var h = new ReadOnlyMemory<byte>[1]; h[0] = a.AsMemory(1); return h; }
    public static ReadOnlyMemory<byte>[] Again(byte[] a) => Put(a);
    public static ReadOnlyMemory<byte>[] PutAndChange(byte[] a, int x) { var made = Put(a); a[1] = (byte)x; return made; }
    public static ReadOnlyMemory<byte>[] ByItself(byte[] a, int n) => n <= 0 ? Put(a) : ByItself(a, n - 1);
    public static int Read(ReadOnlyMemory<byte>[] h) => h[0].Span[0];
    public static int TheCaller(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return h[0].Span[0]; }
    public static int TheCallerOfAParameter(byte[] a, int x) { if (a.Length < 2) return -1; var h = Put(a); a[1] = (byte)x; return h[0].Span[0]; }
    public static int AnotherMethod(int x) { byte[] a = new byte[3]; var h = Put(a); PartsInside.Change(a, x); return h[0].Span[0]; }
    public static int ReadElsewhere(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return Read(h); }
    public static int TheMethodItself(int x) { byte[] a = new byte[3]; var h = PutAndChange(a, x); return h[0].Span[0]; }
    public static int ThroughTwoMethods(int x) { byte[] a = new byte[3]; var h = Again(a); a[1] = (byte)x; return h[0].Span[0]; }
    public static int ThroughItself(int x) { byte[] a = new byte[3]; var h = ByItself(a, 2); a[1] = (byte)x; return h[0].Span[0]; }
    public static int InARound(int x) { byte[] a = new byte[3]; int sum = 0; for (int i = 0; i < 3; i++) { var h = Put(a); a[1] += (byte)x; sum += h[0].Span[0]; } return sum; }
    public static ReadOnlyMemory<byte>[] PutPartOfAPart(byte[] a) { var h = new ReadOnlyMemory<byte>[1]; h[0] = a.AsMemory(1).Slice(1); return h; }
    public static int BehindAPartOfAPart(int x) { byte[] a = new byte[3]; var h = PutPartOfAPart(a); a[2] = (byte)x; return h[0].Span[0]; }
    public static ReadOnlyMemory<byte>[] PutOfAMemory(ReadOnlyMemory<byte> a) { var h = new ReadOnlyMemory<byte>[1]; h[0] = a.Slice(1); return h; }
    public static int OfAMemory(int x) { byte[] a = new byte[3]; var h = PutOfAMemory(a); a[1] = (byte)x; return h[0].Span[0]; }
    public static void Into(ReadOnlyMemory<byte>[] h, byte[] a) { h[0] = a.AsMemory(1); }
    public static void IntoAndChange(ReadOnlyMemory<byte>[] h, byte[] a, int x) { h[0] = a.AsMemory(1); a[1] = (byte)x; }
    public static int AfterItIsGiven(int x) { byte[] a = new byte[3]; var h = new ReadOnlyMemory<byte>[1]; Into(h, a); a[1] = (byte)x; return h[0].Span[0]; }
    public static int WhereItIsGiven(int x) { byte[] a = new byte[3]; var h = new ReadOnlyMemory<byte>[1]; IntoAndChange(h, a, x); return h[0].Span[0]; }
}

public static class ReadingInAListOfLists
{
    public static List<List<ReadOnlyMemory<byte>>> Put(byte[] a) { var h = new List<List<ReadOnlyMemory<byte>>>(); var one = new List<ReadOnlyMemory<byte>>(); one.Add(a.AsMemory(1)); h.Add(one); return h; }
    public static List<List<ReadOnlyMemory<byte>>> Again(byte[] a) => Put(a);
    public static List<List<ReadOnlyMemory<byte>>> PutAndChange(byte[] a, int x) { var made = Put(a); a[1] = (byte)x; return made; }
    public static List<List<ReadOnlyMemory<byte>>> ByItself(byte[] a, int n) => n <= 0 ? Put(a) : ByItself(a, n - 1);
    public static int Read(List<List<ReadOnlyMemory<byte>>> h) => h[0][0].Span[0];
    public static int TheCaller(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return h[0][0].Span[0]; }
    public static int TheCallerOfAParameter(byte[] a, int x) { if (a.Length < 2) return -1; var h = Put(a); a[1] = (byte)x; return h[0][0].Span[0]; }
    public static int AnotherMethod(int x) { byte[] a = new byte[3]; var h = Put(a); PartsInside.Change(a, x); return h[0][0].Span[0]; }
    public static int ReadElsewhere(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return Read(h); }
    public static int TheMethodItself(int x) { byte[] a = new byte[3]; var h = PutAndChange(a, x); return h[0][0].Span[0]; }
    public static int ThroughTwoMethods(int x) { byte[] a = new byte[3]; var h = Again(a); a[1] = (byte)x; return h[0][0].Span[0]; }
    public static int ThroughItself(int x) { byte[] a = new byte[3]; var h = ByItself(a, 2); a[1] = (byte)x; return h[0][0].Span[0]; }
    public static int InARound(int x) { byte[] a = new byte[3]; int sum = 0; for (int i = 0; i < 3; i++) { var h = Put(a); a[1] += (byte)x; sum += h[0][0].Span[0]; } return sum; }
    public static List<List<ReadOnlyMemory<byte>>> PutPartOfAPart(byte[] a) { var h = new List<List<ReadOnlyMemory<byte>>>(); var one = new List<ReadOnlyMemory<byte>>(); one.Add(a.AsMemory(1).Slice(1)); h.Add(one); return h; }
    public static int BehindAPartOfAPart(int x) { byte[] a = new byte[3]; var h = PutPartOfAPart(a); a[2] = (byte)x; return h[0][0].Span[0]; }
    public static List<List<ReadOnlyMemory<byte>>> PutOfAMemory(ReadOnlyMemory<byte> a) { var h = new List<List<ReadOnlyMemory<byte>>>(); var one = new List<ReadOnlyMemory<byte>>(); one.Add(a.Slice(1)); h.Add(one); return h; }
    public static int OfAMemory(int x) { byte[] a = new byte[3]; var h = PutOfAMemory(a); a[1] = (byte)x; return h[0][0].Span[0]; }
}

public static class ReadingInAStruct
{
    public static Holder<ReadOnlyMemory<byte>> Put(byte[] a) { return new() { Part = a.AsMemory(1), Count = 1 }; }
    public static Holder<ReadOnlyMemory<byte>> Again(byte[] a) => Put(a);
    public static Holder<ReadOnlyMemory<byte>> PutAndChange(byte[] a, int x) { var made = Put(a); a[1] = (byte)x; return made; }
    public static Holder<ReadOnlyMemory<byte>> ByItself(byte[] a, int n) => n <= 0 ? Put(a) : ByItself(a, n - 1);
    public static int Read(Holder<ReadOnlyMemory<byte>> h) => h.Part.Span[0];
    public static int TheCaller(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return h.Part.Span[0]; }
    public static int TheCallerOfAParameter(byte[] a, int x) { if (a.Length < 2) return -1; var h = Put(a); a[1] = (byte)x; return h.Part.Span[0]; }
    public static int AnotherMethod(int x) { byte[] a = new byte[3]; var h = Put(a); PartsInside.Change(a, x); return h.Part.Span[0]; }
    public static int ReadElsewhere(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return Read(h); }
    public static int TheMethodItself(int x) { byte[] a = new byte[3]; var h = PutAndChange(a, x); return h.Part.Span[0]; }
    public static int ThroughTwoMethods(int x) { byte[] a = new byte[3]; var h = Again(a); a[1] = (byte)x; return h.Part.Span[0]; }
    public static int ThroughItself(int x) { byte[] a = new byte[3]; var h = ByItself(a, 2); a[1] = (byte)x; return h.Part.Span[0]; }
    public static int InARound(int x) { byte[] a = new byte[3]; int sum = 0; for (int i = 0; i < 3; i++) { var h = Put(a); a[1] += (byte)x; sum += h.Part.Span[0]; } return sum; }
    public static Holder<ReadOnlyMemory<byte>> PutPartOfAPart(byte[] a) { return new() { Part = a.AsMemory(1).Slice(1), Count = 1 }; }
    public static int BehindAPartOfAPart(int x) { byte[] a = new byte[3]; var h = PutPartOfAPart(a); a[2] = (byte)x; return h.Part.Span[0]; }
    public static Holder<ReadOnlyMemory<byte>> PutOfAMemory(ReadOnlyMemory<byte> a) { return new() { Part = a.Slice(1), Count = 1 }; }
    public static int OfAMemory(int x) { byte[] a = new byte[3]; var h = PutOfAMemory(a); a[1] = (byte)x; return h.Part.Span[0]; }
}

public static class ReadingInARecord
{
    public static Sheet<ReadOnlyMemory<byte>> Put(byte[] a) { return new(a.AsMemory(1), 1); }
    public static Sheet<ReadOnlyMemory<byte>> Again(byte[] a) => Put(a);
    public static Sheet<ReadOnlyMemory<byte>> PutAndChange(byte[] a, int x) { var made = Put(a); a[1] = (byte)x; return made; }
    public static Sheet<ReadOnlyMemory<byte>> ByItself(byte[] a, int n) => n <= 0 ? Put(a) : ByItself(a, n - 1);
    public static int Read(Sheet<ReadOnlyMemory<byte>> h) => h.Part.Span[0];
    public static int TheCaller(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return h.Part.Span[0]; }
    public static int TheCallerOfAParameter(byte[] a, int x) { if (a.Length < 2) return -1; var h = Put(a); a[1] = (byte)x; return h.Part.Span[0]; }
    public static int AnotherMethod(int x) { byte[] a = new byte[3]; var h = Put(a); PartsInside.Change(a, x); return h.Part.Span[0]; }
    public static int ReadElsewhere(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return Read(h); }
    public static int TheMethodItself(int x) { byte[] a = new byte[3]; var h = PutAndChange(a, x); return h.Part.Span[0]; }
    public static int ThroughTwoMethods(int x) { byte[] a = new byte[3]; var h = Again(a); a[1] = (byte)x; return h.Part.Span[0]; }
    public static int ThroughItself(int x) { byte[] a = new byte[3]; var h = ByItself(a, 2); a[1] = (byte)x; return h.Part.Span[0]; }
    public static int InARound(int x) { byte[] a = new byte[3]; int sum = 0; for (int i = 0; i < 3; i++) { var h = Put(a); a[1] += (byte)x; sum += h.Part.Span[0]; } return sum; }
    public static Sheet<ReadOnlyMemory<byte>> PutPartOfAPart(byte[] a) { return new(a.AsMemory(1).Slice(1), 1); }
    public static int BehindAPartOfAPart(int x) { byte[] a = new byte[3]; var h = PutPartOfAPart(a); a[2] = (byte)x; return h.Part.Span[0]; }
    public static Sheet<ReadOnlyMemory<byte>> PutOfAMemory(ReadOnlyMemory<byte> a) { return new(a.Slice(1), 1); }
    public static int OfAMemory(int x) { byte[] a = new byte[3]; var h = PutOfAMemory(a); a[1] = (byte)x; return h.Part.Span[0]; }
}

public static class ReadingInARecordStruct
{
    public static Line<ReadOnlyMemory<byte>> Put(byte[] a) { return new(a.AsMemory(1), 1); }
    public static Line<ReadOnlyMemory<byte>> Again(byte[] a) => Put(a);
    public static Line<ReadOnlyMemory<byte>> PutAndChange(byte[] a, int x) { var made = Put(a); a[1] = (byte)x; return made; }
    public static Line<ReadOnlyMemory<byte>> ByItself(byte[] a, int n) => n <= 0 ? Put(a) : ByItself(a, n - 1);
    public static int Read(Line<ReadOnlyMemory<byte>> h) => h.Part.Span[0];
    public static int TheCaller(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return h.Part.Span[0]; }
    public static int TheCallerOfAParameter(byte[] a, int x) { if (a.Length < 2) return -1; var h = Put(a); a[1] = (byte)x; return h.Part.Span[0]; }
    public static int AnotherMethod(int x) { byte[] a = new byte[3]; var h = Put(a); PartsInside.Change(a, x); return h.Part.Span[0]; }
    public static int ReadElsewhere(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return Read(h); }
    public static int TheMethodItself(int x) { byte[] a = new byte[3]; var h = PutAndChange(a, x); return h.Part.Span[0]; }
    public static int ThroughTwoMethods(int x) { byte[] a = new byte[3]; var h = Again(a); a[1] = (byte)x; return h.Part.Span[0]; }
    public static int ThroughItself(int x) { byte[] a = new byte[3]; var h = ByItself(a, 2); a[1] = (byte)x; return h.Part.Span[0]; }
    public static int InARound(int x) { byte[] a = new byte[3]; int sum = 0; for (int i = 0; i < 3; i++) { var h = Put(a); a[1] += (byte)x; sum += h.Part.Span[0]; } return sum; }
    public static Line<ReadOnlyMemory<byte>> PutPartOfAPart(byte[] a) { return new(a.AsMemory(1).Slice(1), 1); }
    public static int BehindAPartOfAPart(int x) { byte[] a = new byte[3]; var h = PutPartOfAPart(a); a[2] = (byte)x; return h.Part.Span[0]; }
    public static Line<ReadOnlyMemory<byte>> PutOfAMemory(ReadOnlyMemory<byte> a) { return new(a.Slice(1), 1); }
    public static int OfAMemory(int x) { byte[] a = new byte[3]; var h = PutOfAMemory(a); a[1] = (byte)x; return h.Part.Span[0]; }
}

public static class ReadingInAnObject
{
    public static Box<ReadOnlyMemory<byte>> Put(byte[] a) { var h = new Box<ReadOnlyMemory<byte>>(); h.Part = a.AsMemory(1); return h; }
    public static Box<ReadOnlyMemory<byte>> Again(byte[] a) => Put(a);
    public static Box<ReadOnlyMemory<byte>> PutAndChange(byte[] a, int x) { var made = Put(a); a[1] = (byte)x; return made; }
    public static Box<ReadOnlyMemory<byte>> ByItself(byte[] a, int n) => n <= 0 ? Put(a) : ByItself(a, n - 1);
    public static int Read(Box<ReadOnlyMemory<byte>> h) => h.Part!.Span[0];
    public static int TheCaller(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return h.Part!.Span[0]; }
    public static int TheCallerOfAParameter(byte[] a, int x) { if (a.Length < 2) return -1; var h = Put(a); a[1] = (byte)x; return h.Part!.Span[0]; }
    public static int AnotherMethod(int x) { byte[] a = new byte[3]; var h = Put(a); PartsInside.Change(a, x); return h.Part!.Span[0]; }
    public static int ReadElsewhere(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return Read(h); }
    public static int TheMethodItself(int x) { byte[] a = new byte[3]; var h = PutAndChange(a, x); return h.Part!.Span[0]; }
    public static int ThroughTwoMethods(int x) { byte[] a = new byte[3]; var h = Again(a); a[1] = (byte)x; return h.Part!.Span[0]; }
    public static int ThroughItself(int x) { byte[] a = new byte[3]; var h = ByItself(a, 2); a[1] = (byte)x; return h.Part!.Span[0]; }
    public static int InARound(int x) { byte[] a = new byte[3]; int sum = 0; for (int i = 0; i < 3; i++) { var h = Put(a); a[1] += (byte)x; sum += h.Part!.Span[0]; } return sum; }
    public static Box<ReadOnlyMemory<byte>> PutPartOfAPart(byte[] a) { var h = new Box<ReadOnlyMemory<byte>>(); h.Part = a.AsMemory(1).Slice(1); return h; }
    public static int BehindAPartOfAPart(int x) { byte[] a = new byte[3]; var h = PutPartOfAPart(a); a[2] = (byte)x; return h.Part!.Span[0]; }
    public static Box<ReadOnlyMemory<byte>> PutOfAMemory(ReadOnlyMemory<byte> a) { var h = new Box<ReadOnlyMemory<byte>>(); h.Part = a.Slice(1); return h; }
    public static int OfAMemory(int x) { byte[] a = new byte[3]; var h = PutOfAMemory(a); a[1] = (byte)x; return h.Part!.Span[0]; }
    public static void Into(Box<ReadOnlyMemory<byte>> h, byte[] a) { h.Part = a.AsMemory(1); }
    public static void IntoAndChange(Box<ReadOnlyMemory<byte>> h, byte[] a, int x) { h.Part = a.AsMemory(1); a[1] = (byte)x; }
    public static int AfterItIsGiven(int x) { byte[] a = new byte[3]; var h = new Box<ReadOnlyMemory<byte>>(); Into(h, a); a[1] = (byte)x; return h.Part!.Span[0]; }
    public static int WhereItIsGiven(int x) { byte[] a = new byte[3]; var h = new Box<ReadOnlyMemory<byte>>(); IntoAndChange(h, a, x); return h.Part!.Span[0]; }
}

public static class ReadingInAListOfAnObject
{
    public static Shelf<ReadOnlyMemory<byte>> Put(byte[] a) { var h = new Shelf<ReadOnlyMemory<byte>>(); h.Parts.Add(a.AsMemory(1)); return h; }
    public static Shelf<ReadOnlyMemory<byte>> Again(byte[] a) => Put(a);
    public static Shelf<ReadOnlyMemory<byte>> PutAndChange(byte[] a, int x) { var made = Put(a); a[1] = (byte)x; return made; }
    public static Shelf<ReadOnlyMemory<byte>> ByItself(byte[] a, int n) => n <= 0 ? Put(a) : ByItself(a, n - 1);
    public static int Read(Shelf<ReadOnlyMemory<byte>> h) => h.Parts[0].Span[0];
    public static int TheCaller(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return h.Parts[0].Span[0]; }
    public static int TheCallerOfAParameter(byte[] a, int x) { if (a.Length < 2) return -1; var h = Put(a); a[1] = (byte)x; return h.Parts[0].Span[0]; }
    public static int AnotherMethod(int x) { byte[] a = new byte[3]; var h = Put(a); PartsInside.Change(a, x); return h.Parts[0].Span[0]; }
    public static int ReadElsewhere(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return Read(h); }
    public static int TheMethodItself(int x) { byte[] a = new byte[3]; var h = PutAndChange(a, x); return h.Parts[0].Span[0]; }
    public static int ThroughTwoMethods(int x) { byte[] a = new byte[3]; var h = Again(a); a[1] = (byte)x; return h.Parts[0].Span[0]; }
    public static int ThroughItself(int x) { byte[] a = new byte[3]; var h = ByItself(a, 2); a[1] = (byte)x; return h.Parts[0].Span[0]; }
    public static int InARound(int x) { byte[] a = new byte[3]; int sum = 0; for (int i = 0; i < 3; i++) { var h = Put(a); a[1] += (byte)x; sum += h.Parts[0].Span[0]; } return sum; }
    public static Shelf<ReadOnlyMemory<byte>> PutPartOfAPart(byte[] a) { var h = new Shelf<ReadOnlyMemory<byte>>(); h.Parts.Add(a.AsMemory(1).Slice(1)); return h; }
    public static int BehindAPartOfAPart(int x) { byte[] a = new byte[3]; var h = PutPartOfAPart(a); a[2] = (byte)x; return h.Parts[0].Span[0]; }
    public static Shelf<ReadOnlyMemory<byte>> PutOfAMemory(ReadOnlyMemory<byte> a) { var h = new Shelf<ReadOnlyMemory<byte>>(); h.Parts.Add(a.Slice(1)); return h; }
    public static int OfAMemory(int x) { byte[] a = new byte[3]; var h = PutOfAMemory(a); a[1] = (byte)x; return h.Parts[0].Span[0]; }
    public static void Into(Shelf<ReadOnlyMemory<byte>> h, byte[] a) { h.Parts.Add(a.AsMemory(1)); }
    public static void IntoAndChange(Shelf<ReadOnlyMemory<byte>> h, byte[] a, int x) { h.Parts.Add(a.AsMemory(1)); a[1] = (byte)x; }
    public static int AfterItIsGiven(int x) { byte[] a = new byte[3]; var h = new Shelf<ReadOnlyMemory<byte>>(); Into(h, a); a[1] = (byte)x; return h.Parts[0].Span[0]; }
    public static int WhereItIsGiven(int x) { byte[] a = new byte[3]; var h = new Shelf<ReadOnlyMemory<byte>>(); IntoAndChange(h, a, x); return h.Parts[0].Span[0]; }
}

public static class ReadingInATuple
{
    public static (ReadOnlyMemory<byte>, int) Put(byte[] a) { return (a.AsMemory(1), 1); }
    public static (ReadOnlyMemory<byte>, int) Again(byte[] a) => Put(a);
    public static (ReadOnlyMemory<byte>, int) PutAndChange(byte[] a, int x) { var made = Put(a); a[1] = (byte)x; return made; }
    public static (ReadOnlyMemory<byte>, int) ByItself(byte[] a, int n) => n <= 0 ? Put(a) : ByItself(a, n - 1);
    public static int Read((ReadOnlyMemory<byte>, int) h) => h.Item1.Span[0];
    public static int TheCaller(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return h.Item1.Span[0]; }
    public static int TheCallerOfAParameter(byte[] a, int x) { if (a.Length < 2) return -1; var h = Put(a); a[1] = (byte)x; return h.Item1.Span[0]; }
    public static int AnotherMethod(int x) { byte[] a = new byte[3]; var h = Put(a); PartsInside.Change(a, x); return h.Item1.Span[0]; }
    public static int ReadElsewhere(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return Read(h); }
    public static int TheMethodItself(int x) { byte[] a = new byte[3]; var h = PutAndChange(a, x); return h.Item1.Span[0]; }
    public static int ThroughTwoMethods(int x) { byte[] a = new byte[3]; var h = Again(a); a[1] = (byte)x; return h.Item1.Span[0]; }
    public static int ThroughItself(int x) { byte[] a = new byte[3]; var h = ByItself(a, 2); a[1] = (byte)x; return h.Item1.Span[0]; }
    public static int InARound(int x) { byte[] a = new byte[3]; int sum = 0; for (int i = 0; i < 3; i++) { var h = Put(a); a[1] += (byte)x; sum += h.Item1.Span[0]; } return sum; }
    public static (ReadOnlyMemory<byte>, int) PutPartOfAPart(byte[] a) { return (a.AsMemory(1).Slice(1), 1); }
    public static int BehindAPartOfAPart(int x) { byte[] a = new byte[3]; var h = PutPartOfAPart(a); a[2] = (byte)x; return h.Item1.Span[0]; }
    public static (ReadOnlyMemory<byte>, int) PutOfAMemory(ReadOnlyMemory<byte> a) { return (a.Slice(1), 1); }
    public static int OfAMemory(int x) { byte[] a = new byte[3]; var h = PutOfAMemory(a); a[1] = (byte)x; return h.Item1.Span[0]; }
}

public static class ReadingInAListOfTuples
{
    public static List<(ReadOnlyMemory<byte>, int)> Put(byte[] a) { var h = new List<(ReadOnlyMemory<byte>, int)>(); h.Add((a.AsMemory(1), 1)); return h; }
    public static List<(ReadOnlyMemory<byte>, int)> Again(byte[] a) => Put(a);
    public static List<(ReadOnlyMemory<byte>, int)> PutAndChange(byte[] a, int x) { var made = Put(a); a[1] = (byte)x; return made; }
    public static List<(ReadOnlyMemory<byte>, int)> ByItself(byte[] a, int n) => n <= 0 ? Put(a) : ByItself(a, n - 1);
    public static int Read(List<(ReadOnlyMemory<byte>, int)> h) => h[0].Item1.Span[0];
    public static int TheCaller(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return h[0].Item1.Span[0]; }
    public static int TheCallerOfAParameter(byte[] a, int x) { if (a.Length < 2) return -1; var h = Put(a); a[1] = (byte)x; return h[0].Item1.Span[0]; }
    public static int AnotherMethod(int x) { byte[] a = new byte[3]; var h = Put(a); PartsInside.Change(a, x); return h[0].Item1.Span[0]; }
    public static int ReadElsewhere(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return Read(h); }
    public static int TheMethodItself(int x) { byte[] a = new byte[3]; var h = PutAndChange(a, x); return h[0].Item1.Span[0]; }
    public static int ThroughTwoMethods(int x) { byte[] a = new byte[3]; var h = Again(a); a[1] = (byte)x; return h[0].Item1.Span[0]; }
    public static int ThroughItself(int x) { byte[] a = new byte[3]; var h = ByItself(a, 2); a[1] = (byte)x; return h[0].Item1.Span[0]; }
    public static int InARound(int x) { byte[] a = new byte[3]; int sum = 0; for (int i = 0; i < 3; i++) { var h = Put(a); a[1] += (byte)x; sum += h[0].Item1.Span[0]; } return sum; }
    public static List<(ReadOnlyMemory<byte>, int)> PutPartOfAPart(byte[] a) { var h = new List<(ReadOnlyMemory<byte>, int)>(); h.Add((a.AsMemory(1).Slice(1), 1)); return h; }
    public static int BehindAPartOfAPart(int x) { byte[] a = new byte[3]; var h = PutPartOfAPart(a); a[2] = (byte)x; return h[0].Item1.Span[0]; }
    public static List<(ReadOnlyMemory<byte>, int)> PutOfAMemory(ReadOnlyMemory<byte> a) { var h = new List<(ReadOnlyMemory<byte>, int)>(); h.Add((a.Slice(1), 1)); return h; }
    public static int OfAMemory(int x) { byte[] a = new byte[3]; var h = PutOfAMemory(a); a[1] = (byte)x; return h[0].Item1.Span[0]; }
    public static void Into(List<(ReadOnlyMemory<byte>, int)> h, byte[] a) { h.Add((a.AsMemory(1), 1)); }
    public static void IntoAndChange(List<(ReadOnlyMemory<byte>, int)> h, byte[] a, int x) { h.Add((a.AsMemory(1), 1)); a[1] = (byte)x; }
    public static int AfterItIsGiven(int x) { byte[] a = new byte[3]; var h = new List<(ReadOnlyMemory<byte>, int)>(); Into(h, a); a[1] = (byte)x; return h[0].Item1.Span[0]; }
    public static int WhereItIsGiven(int x) { byte[] a = new byte[3]; var h = new List<(ReadOnlyMemory<byte>, int)>(); IntoAndChange(h, a, x); return h[0].Item1.Span[0]; }
}

public static class ReadingInAListOfStructs
{
    public static List<Holder<ReadOnlyMemory<byte>>> Put(byte[] a) { var h = new List<Holder<ReadOnlyMemory<byte>>>(); h.Add(new() { Part = a.AsMemory(1) }); return h; }
    public static List<Holder<ReadOnlyMemory<byte>>> Again(byte[] a) => Put(a);
    public static List<Holder<ReadOnlyMemory<byte>>> PutAndChange(byte[] a, int x) { var made = Put(a); a[1] = (byte)x; return made; }
    public static List<Holder<ReadOnlyMemory<byte>>> ByItself(byte[] a, int n) => n <= 0 ? Put(a) : ByItself(a, n - 1);
    public static int Read(List<Holder<ReadOnlyMemory<byte>>> h) => h[0].Part.Span[0];
    public static int TheCaller(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return h[0].Part.Span[0]; }
    public static int TheCallerOfAParameter(byte[] a, int x) { if (a.Length < 2) return -1; var h = Put(a); a[1] = (byte)x; return h[0].Part.Span[0]; }
    public static int AnotherMethod(int x) { byte[] a = new byte[3]; var h = Put(a); PartsInside.Change(a, x); return h[0].Part.Span[0]; }
    public static int ReadElsewhere(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return Read(h); }
    public static int TheMethodItself(int x) { byte[] a = new byte[3]; var h = PutAndChange(a, x); return h[0].Part.Span[0]; }
    public static int ThroughTwoMethods(int x) { byte[] a = new byte[3]; var h = Again(a); a[1] = (byte)x; return h[0].Part.Span[0]; }
    public static int ThroughItself(int x) { byte[] a = new byte[3]; var h = ByItself(a, 2); a[1] = (byte)x; return h[0].Part.Span[0]; }
    public static int InARound(int x) { byte[] a = new byte[3]; int sum = 0; for (int i = 0; i < 3; i++) { var h = Put(a); a[1] += (byte)x; sum += h[0].Part.Span[0]; } return sum; }
    public static List<Holder<ReadOnlyMemory<byte>>> PutPartOfAPart(byte[] a) { var h = new List<Holder<ReadOnlyMemory<byte>>>(); h.Add(new() { Part = a.AsMemory(1).Slice(1) }); return h; }
    public static int BehindAPartOfAPart(int x) { byte[] a = new byte[3]; var h = PutPartOfAPart(a); a[2] = (byte)x; return h[0].Part.Span[0]; }
    public static List<Holder<ReadOnlyMemory<byte>>> PutOfAMemory(ReadOnlyMemory<byte> a) { var h = new List<Holder<ReadOnlyMemory<byte>>>(); h.Add(new() { Part = a.Slice(1) }); return h; }
    public static int OfAMemory(int x) { byte[] a = new byte[3]; var h = PutOfAMemory(a); a[1] = (byte)x; return h[0].Part.Span[0]; }
}

public static class ReadingInAPair
{
    public static KeyValuePair<int, ReadOnlyMemory<byte>> Put(byte[] a) { return new(1, a.AsMemory(1)); }
    public static KeyValuePair<int, ReadOnlyMemory<byte>> Again(byte[] a) => Put(a);
    public static KeyValuePair<int, ReadOnlyMemory<byte>> PutAndChange(byte[] a, int x) { var made = Put(a); a[1] = (byte)x; return made; }
    public static KeyValuePair<int, ReadOnlyMemory<byte>> ByItself(byte[] a, int n) => n <= 0 ? Put(a) : ByItself(a, n - 1);
    public static int Read(KeyValuePair<int, ReadOnlyMemory<byte>> h) => h.Value.Span[0];
    public static int TheCaller(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return h.Value.Span[0]; }
    public static int TheCallerOfAParameter(byte[] a, int x) { if (a.Length < 2) return -1; var h = Put(a); a[1] = (byte)x; return h.Value.Span[0]; }
    public static int AnotherMethod(int x) { byte[] a = new byte[3]; var h = Put(a); PartsInside.Change(a, x); return h.Value.Span[0]; }
    public static int ReadElsewhere(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return Read(h); }
    public static int TheMethodItself(int x) { byte[] a = new byte[3]; var h = PutAndChange(a, x); return h.Value.Span[0]; }
    public static int ThroughTwoMethods(int x) { byte[] a = new byte[3]; var h = Again(a); a[1] = (byte)x; return h.Value.Span[0]; }
    public static int ThroughItself(int x) { byte[] a = new byte[3]; var h = ByItself(a, 2); a[1] = (byte)x; return h.Value.Span[0]; }
    public static int InARound(int x) { byte[] a = new byte[3]; int sum = 0; for (int i = 0; i < 3; i++) { var h = Put(a); a[1] += (byte)x; sum += h.Value.Span[0]; } return sum; }
    public static KeyValuePair<int, ReadOnlyMemory<byte>> PutPartOfAPart(byte[] a) { return new(1, a.AsMemory(1).Slice(1)); }
    public static int BehindAPartOfAPart(int x) { byte[] a = new byte[3]; var h = PutPartOfAPart(a); a[2] = (byte)x; return h.Value.Span[0]; }
    public static KeyValuePair<int, ReadOnlyMemory<byte>> PutOfAMemory(ReadOnlyMemory<byte> a) { return new(1, a.Slice(1)); }
    public static int OfAMemory(int x) { byte[] a = new byte[3]; var h = PutOfAMemory(a); a[1] = (byte)x; return h.Value.Span[0]; }
}

public static class ReadingInAMap
{
    public static Dictionary<int, ReadOnlyMemory<byte>> Put(byte[] a) { var h = new Dictionary<int, ReadOnlyMemory<byte>>(); h.Add(1, a.AsMemory(1)); return h; }
    public static Dictionary<int, ReadOnlyMemory<byte>> Again(byte[] a) => Put(a);
    public static Dictionary<int, ReadOnlyMemory<byte>> PutAndChange(byte[] a, int x) { var made = Put(a); a[1] = (byte)x; return made; }
    public static Dictionary<int, ReadOnlyMemory<byte>> ByItself(byte[] a, int n) => n <= 0 ? Put(a) : ByItself(a, n - 1);
    public static int Read(Dictionary<int, ReadOnlyMemory<byte>> h) => h[1].Span[0];
    public static int TheCaller(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return h[1].Span[0]; }
    public static int TheCallerOfAParameter(byte[] a, int x) { if (a.Length < 2) return -1; var h = Put(a); a[1] = (byte)x; return h[1].Span[0]; }
    public static int AnotherMethod(int x) { byte[] a = new byte[3]; var h = Put(a); PartsInside.Change(a, x); return h[1].Span[0]; }
    public static int ReadElsewhere(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return Read(h); }
    public static int TheMethodItself(int x) { byte[] a = new byte[3]; var h = PutAndChange(a, x); return h[1].Span[0]; }
    public static int ThroughTwoMethods(int x) { byte[] a = new byte[3]; var h = Again(a); a[1] = (byte)x; return h[1].Span[0]; }
    public static int ThroughItself(int x) { byte[] a = new byte[3]; var h = ByItself(a, 2); a[1] = (byte)x; return h[1].Span[0]; }
    public static int InARound(int x) { byte[] a = new byte[3]; int sum = 0; for (int i = 0; i < 3; i++) { var h = Put(a); a[1] += (byte)x; sum += h[1].Span[0]; } return sum; }
    public static Dictionary<int, ReadOnlyMemory<byte>> PutPartOfAPart(byte[] a) { var h = new Dictionary<int, ReadOnlyMemory<byte>>(); h.Add(1, a.AsMemory(1).Slice(1)); return h; }
    public static int BehindAPartOfAPart(int x) { byte[] a = new byte[3]; var h = PutPartOfAPart(a); a[2] = (byte)x; return h[1].Span[0]; }
    public static Dictionary<int, ReadOnlyMemory<byte>> PutOfAMemory(ReadOnlyMemory<byte> a) { var h = new Dictionary<int, ReadOnlyMemory<byte>>(); h.Add(1, a.Slice(1)); return h; }
    public static int OfAMemory(int x) { byte[] a = new byte[3]; var h = PutOfAMemory(a); a[1] = (byte)x; return h[1].Span[0]; }
    public static void Into(Dictionary<int, ReadOnlyMemory<byte>> h, byte[] a) { h.Add(1, a.AsMemory(1)); }
    public static void IntoAndChange(Dictionary<int, ReadOnlyMemory<byte>> h, byte[] a, int x) { h.Add(1, a.AsMemory(1)); a[1] = (byte)x; }
    public static int AfterItIsGiven(int x) { byte[] a = new byte[3]; var h = new Dictionary<int, ReadOnlyMemory<byte>>(); Into(h, a); a[1] = (byte)x; return h[1].Span[0]; }
    public static int WhereItIsGiven(int x) { byte[] a = new byte[3]; var h = new Dictionary<int, ReadOnlyMemory<byte>>(); IntoAndChange(h, a, x); return h[1].Span[0]; }
}

public static class ReadingBehindAReadOnlyList
{
    public static IReadOnlyList<ReadOnlyMemory<byte>> Put(byte[] a) { var h = new List<ReadOnlyMemory<byte>>(); h.Add(a.AsMemory(1)); return h; }
    public static IReadOnlyList<ReadOnlyMemory<byte>> Again(byte[] a) => Put(a);
    public static IReadOnlyList<ReadOnlyMemory<byte>> PutAndChange(byte[] a, int x) { var made = Put(a); a[1] = (byte)x; return made; }
    public static IReadOnlyList<ReadOnlyMemory<byte>> ByItself(byte[] a, int n) => n <= 0 ? Put(a) : ByItself(a, n - 1);
    public static int Read(IReadOnlyList<ReadOnlyMemory<byte>> h) => h[0].Span[0];
    public static int TheCaller(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return h[0].Span[0]; }
    public static int TheCallerOfAParameter(byte[] a, int x) { if (a.Length < 2) return -1; var h = Put(a); a[1] = (byte)x; return h[0].Span[0]; }
    public static int AnotherMethod(int x) { byte[] a = new byte[3]; var h = Put(a); PartsInside.Change(a, x); return h[0].Span[0]; }
    public static int ReadElsewhere(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return Read(h); }
    public static int TheMethodItself(int x) { byte[] a = new byte[3]; var h = PutAndChange(a, x); return h[0].Span[0]; }
    public static int ThroughTwoMethods(int x) { byte[] a = new byte[3]; var h = Again(a); a[1] = (byte)x; return h[0].Span[0]; }
    public static int ThroughItself(int x) { byte[] a = new byte[3]; var h = ByItself(a, 2); a[1] = (byte)x; return h[0].Span[0]; }
    public static int InARound(int x) { byte[] a = new byte[3]; int sum = 0; for (int i = 0; i < 3; i++) { var h = Put(a); a[1] += (byte)x; sum += h[0].Span[0]; } return sum; }
    public static IReadOnlyList<ReadOnlyMemory<byte>> PutPartOfAPart(byte[] a) { var h = new List<ReadOnlyMemory<byte>>(); h.Add(a.AsMemory(1).Slice(1)); return h; }
    public static int BehindAPartOfAPart(int x) { byte[] a = new byte[3]; var h = PutPartOfAPart(a); a[2] = (byte)x; return h[0].Span[0]; }
    public static IReadOnlyList<ReadOnlyMemory<byte>> PutOfAMemory(ReadOnlyMemory<byte> a) { var h = new List<ReadOnlyMemory<byte>>(); h.Add(a.Slice(1)); return h; }
    public static int OfAMemory(int x) { byte[] a = new byte[3]; var h = PutOfAMemory(a); a[1] = (byte)x; return h[0].Span[0]; }
}

public static class ReadingBehindAnEnumerable
{
    public static IEnumerable<ReadOnlyMemory<byte>> Put(byte[] a) { var h = new List<ReadOnlyMemory<byte>>(); h.Add(a.AsMemory(1)); return h; }
    public static IEnumerable<ReadOnlyMemory<byte>> Again(byte[] a) => Put(a);
    public static IEnumerable<ReadOnlyMemory<byte>> PutAndChange(byte[] a, int x) { var made = Put(a); a[1] = (byte)x; return made; }
    public static IEnumerable<ReadOnlyMemory<byte>> ByItself(byte[] a, int n) => n <= 0 ? Put(a) : ByItself(a, n - 1);
    public static int Read(IEnumerable<ReadOnlyMemory<byte>> h) => PartsInside.First(h).Span[0];
    public static int TheCaller(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return PartsInside.First(h).Span[0]; }
    public static int TheCallerOfAParameter(byte[] a, int x) { if (a.Length < 2) return -1; var h = Put(a); a[1] = (byte)x; return PartsInside.First(h).Span[0]; }
    public static int AnotherMethod(int x) { byte[] a = new byte[3]; var h = Put(a); PartsInside.Change(a, x); return PartsInside.First(h).Span[0]; }
    public static int ReadElsewhere(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return Read(h); }
    public static int TheMethodItself(int x) { byte[] a = new byte[3]; var h = PutAndChange(a, x); return PartsInside.First(h).Span[0]; }
    public static int ThroughTwoMethods(int x) { byte[] a = new byte[3]; var h = Again(a); a[1] = (byte)x; return PartsInside.First(h).Span[0]; }
    public static int ThroughItself(int x) { byte[] a = new byte[3]; var h = ByItself(a, 2); a[1] = (byte)x; return PartsInside.First(h).Span[0]; }
    public static int InARound(int x) { byte[] a = new byte[3]; int sum = 0; for (int i = 0; i < 3; i++) { var h = Put(a); a[1] += (byte)x; sum += PartsInside.First(h).Span[0]; } return sum; }
    public static IEnumerable<ReadOnlyMemory<byte>> PutPartOfAPart(byte[] a) { var h = new List<ReadOnlyMemory<byte>>(); h.Add(a.AsMemory(1).Slice(1)); return h; }
    public static int BehindAPartOfAPart(int x) { byte[] a = new byte[3]; var h = PutPartOfAPart(a); a[2] = (byte)x; return PartsInside.First(h).Span[0]; }
    public static IEnumerable<ReadOnlyMemory<byte>> PutOfAMemory(ReadOnlyMemory<byte> a) { var h = new List<ReadOnlyMemory<byte>>(); h.Add(a.Slice(1)); return h; }
    public static int OfAMemory(int x) { byte[] a = new byte[3]; var h = PutOfAMemory(a); a[1] = (byte)x; return PartsInside.First(h).Span[0]; }
}

public static class ReadingOfAnyType
{
    public static List<ReadOnlyMemory<byte>> Put(byte[] a) { return PartsInside.One<ReadOnlyMemory<byte>>(a.AsMemory(1)); }
    public static List<ReadOnlyMemory<byte>> Again(byte[] a) => Put(a);
    public static List<ReadOnlyMemory<byte>> PutAndChange(byte[] a, int x) { var made = Put(a); a[1] = (byte)x; return made; }
    public static List<ReadOnlyMemory<byte>> ByItself(byte[] a, int n) => n <= 0 ? Put(a) : ByItself(a, n - 1);
    public static int Read(List<ReadOnlyMemory<byte>> h) => h[0].Span[0];
    public static int TheCaller(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return h[0].Span[0]; }
    public static int TheCallerOfAParameter(byte[] a, int x) { if (a.Length < 2) return -1; var h = Put(a); a[1] = (byte)x; return h[0].Span[0]; }
    public static int AnotherMethod(int x) { byte[] a = new byte[3]; var h = Put(a); PartsInside.Change(a, x); return h[0].Span[0]; }
    public static int ReadElsewhere(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return Read(h); }
    public static int TheMethodItself(int x) { byte[] a = new byte[3]; var h = PutAndChange(a, x); return h[0].Span[0]; }
    public static int ThroughTwoMethods(int x) { byte[] a = new byte[3]; var h = Again(a); a[1] = (byte)x; return h[0].Span[0]; }
    public static int ThroughItself(int x) { byte[] a = new byte[3]; var h = ByItself(a, 2); a[1] = (byte)x; return h[0].Span[0]; }
    public static int InARound(int x) { byte[] a = new byte[3]; int sum = 0; for (int i = 0; i < 3; i++) { var h = Put(a); a[1] += (byte)x; sum += h[0].Span[0]; } return sum; }
    public static List<ReadOnlyMemory<byte>> PutPartOfAPart(byte[] a) { return PartsInside.One<ReadOnlyMemory<byte>>(a.AsMemory(1).Slice(1)); }
    public static int BehindAPartOfAPart(int x) { byte[] a = new byte[3]; var h = PutPartOfAPart(a); a[2] = (byte)x; return h[0].Span[0]; }
    public static List<ReadOnlyMemory<byte>> PutOfAMemory(ReadOnlyMemory<byte> a) { return PartsInside.One<ReadOnlyMemory<byte>>(a.Slice(1)); }
    public static int OfAMemory(int x) { byte[] a = new byte[3]; var h = PutOfAMemory(a); a[1] = (byte)x; return h[0].Span[0]; }
}

public static class ReadingOfAnyTypeAsItIs
{
    public static ReadOnlyMemory<byte> Put(byte[] a) { return PartsInside.Same<ReadOnlyMemory<byte>>(a.AsMemory(1)); }
    public static ReadOnlyMemory<byte> Again(byte[] a) => Put(a);
    public static ReadOnlyMemory<byte> PutAndChange(byte[] a, int x) { var made = Put(a); a[1] = (byte)x; return made; }
    public static ReadOnlyMemory<byte> ByItself(byte[] a, int n) => n <= 0 ? Put(a) : ByItself(a, n - 1);
    public static int Read(ReadOnlyMemory<byte> h) => h.Span[0];
    public static int TheCaller(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return h.Span[0]; }
    public static int TheCallerOfAParameter(byte[] a, int x) { if (a.Length < 2) return -1; var h = Put(a); a[1] = (byte)x; return h.Span[0]; }
    public static int AnotherMethod(int x) { byte[] a = new byte[3]; var h = Put(a); PartsInside.Change(a, x); return h.Span[0]; }
    public static int ReadElsewhere(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return Read(h); }
    public static int TheMethodItself(int x) { byte[] a = new byte[3]; var h = PutAndChange(a, x); return h.Span[0]; }
    public static int ThroughTwoMethods(int x) { byte[] a = new byte[3]; var h = Again(a); a[1] = (byte)x; return h.Span[0]; }
    public static int ThroughItself(int x) { byte[] a = new byte[3]; var h = ByItself(a, 2); a[1] = (byte)x; return h.Span[0]; }
    public static int InARound(int x) { byte[] a = new byte[3]; int sum = 0; for (int i = 0; i < 3; i++) { var h = Put(a); a[1] += (byte)x; sum += h.Span[0]; } return sum; }
    public static ReadOnlyMemory<byte> PutPartOfAPart(byte[] a) { return PartsInside.Same<ReadOnlyMemory<byte>>(a.AsMemory(1).Slice(1)); }
    public static int BehindAPartOfAPart(int x) { byte[] a = new byte[3]; var h = PutPartOfAPart(a); a[2] = (byte)x; return h.Span[0]; }
    public static ReadOnlyMemory<byte> PutOfAMemory(ReadOnlyMemory<byte> a) { return PartsInside.Same<ReadOnlyMemory<byte>>(a.Slice(1)); }
    public static int OfAMemory(int x) { byte[] a = new byte[3]; var h = PutOfAMemory(a); a[1] = (byte)x; return h.Span[0]; }
}

public static class ReadingPerhapsNull
{
    public static ReadOnlyMemory<byte>? Put(byte[] a) { return a.Length > 0 ? a.AsMemory(1) : null; }
    public static ReadOnlyMemory<byte>? Again(byte[] a) => Put(a);
    public static ReadOnlyMemory<byte>? PutAndChange(byte[] a, int x) { var made = Put(a); a[1] = (byte)x; return made; }
    public static ReadOnlyMemory<byte>? ByItself(byte[] a, int n) => n <= 0 ? Put(a) : ByItself(a, n - 1);
    public static int Read(ReadOnlyMemory<byte>? h) => h!.Value.Span[0];
    public static int TheCaller(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return h!.Value.Span[0]; }
    public static int TheCallerOfAParameter(byte[] a, int x) { if (a.Length < 2) return -1; var h = Put(a); a[1] = (byte)x; return h!.Value.Span[0]; }
    public static int AnotherMethod(int x) { byte[] a = new byte[3]; var h = Put(a); PartsInside.Change(a, x); return h!.Value.Span[0]; }
    public static int ReadElsewhere(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return Read(h); }
    public static int TheMethodItself(int x) { byte[] a = new byte[3]; var h = PutAndChange(a, x); return h!.Value.Span[0]; }
    public static int ThroughTwoMethods(int x) { byte[] a = new byte[3]; var h = Again(a); a[1] = (byte)x; return h!.Value.Span[0]; }
    public static int ThroughItself(int x) { byte[] a = new byte[3]; var h = ByItself(a, 2); a[1] = (byte)x; return h!.Value.Span[0]; }
    public static int InARound(int x) { byte[] a = new byte[3]; int sum = 0; for (int i = 0; i < 3; i++) { var h = Put(a); a[1] += (byte)x; sum += h!.Value.Span[0]; } return sum; }
    public static ReadOnlyMemory<byte>? PutPartOfAPart(byte[] a) { return a.Length > 0 ? a.AsMemory(1).Slice(1) : null; }
    public static int BehindAPartOfAPart(int x) { byte[] a = new byte[3]; var h = PutPartOfAPart(a); a[2] = (byte)x; return h!.Value.Span[0]; }
    public static ReadOnlyMemory<byte>? PutOfAMemory(ReadOnlyMemory<byte> a) { return a.Length > 0 ? a.Slice(1) : null; }
    public static int OfAMemory(int x) { byte[] a = new byte[3]; var h = PutOfAMemory(a); a[1] = (byte)x; return h!.Value.Span[0]; }
}

public static class CopiedAsItIs
{
    public static byte[] Put(byte[] a) { return a.AsSpan(1).ToArray(); }
    public static byte[] Again(byte[] a) => Put(a);
    public static byte[] PutAndChange(byte[] a, int x) { var made = Put(a); a[1] = (byte)x; return made; }
    public static byte[] ByItself(byte[] a, int n) => n <= 0 ? Put(a) : ByItself(a, n - 1);
    public static int Read(byte[] h) => h[0];
    public static int TheCaller(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return h[0]; }
    public static int TheCallerOfAParameter(byte[] a, int x) { if (a.Length < 2) return -1; var h = Put(a); a[1] = (byte)x; return h[0]; }
    public static int AnotherMethod(int x) { byte[] a = new byte[3]; var h = Put(a); PartsInside.Change(a, x); return h[0]; }
    public static int ReadElsewhere(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return Read(h); }
    public static int TheMethodItself(int x) { byte[] a = new byte[3]; var h = PutAndChange(a, x); return h[0]; }
    public static int ThroughTwoMethods(int x) { byte[] a = new byte[3]; var h = Again(a); a[1] = (byte)x; return h[0]; }
    public static int ThroughItself(int x) { byte[] a = new byte[3]; var h = ByItself(a, 2); a[1] = (byte)x; return h[0]; }
    public static int InARound(int x) { byte[] a = new byte[3]; int sum = 0; for (int i = 0; i < 3; i++) { var h = Put(a); a[1] += (byte)x; sum += h[0]; } return sum; }
}

public static class CopiedInAList
{
    public static List<byte[]> Put(byte[] a) { var h = new List<byte[]>(); h.Add(a.AsSpan(1).ToArray()); return h; }
    public static List<byte[]> Again(byte[] a) => Put(a);
    public static List<byte[]> PutAndChange(byte[] a, int x) { var made = Put(a); a[1] = (byte)x; return made; }
    public static List<byte[]> ByItself(byte[] a, int n) => n <= 0 ? Put(a) : ByItself(a, n - 1);
    public static int Read(List<byte[]> h) => h[0][0];
    public static int TheCaller(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return h[0][0]; }
    public static int TheCallerOfAParameter(byte[] a, int x) { if (a.Length < 2) return -1; var h = Put(a); a[1] = (byte)x; return h[0][0]; }
    public static int AnotherMethod(int x) { byte[] a = new byte[3]; var h = Put(a); PartsInside.Change(a, x); return h[0][0]; }
    public static int ReadElsewhere(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return Read(h); }
    public static int TheMethodItself(int x) { byte[] a = new byte[3]; var h = PutAndChange(a, x); return h[0][0]; }
    public static int ThroughTwoMethods(int x) { byte[] a = new byte[3]; var h = Again(a); a[1] = (byte)x; return h[0][0]; }
    public static int ThroughItself(int x) { byte[] a = new byte[3]; var h = ByItself(a, 2); a[1] = (byte)x; return h[0][0]; }
    public static int InARound(int x) { byte[] a = new byte[3]; int sum = 0; for (int i = 0; i < 3; i++) { var h = Put(a); a[1] += (byte)x; sum += h[0][0]; } return sum; }
    public static void Into(List<byte[]> h, byte[] a) { h.Add(a.AsSpan(1).ToArray()); }
    public static void IntoAndChange(List<byte[]> h, byte[] a, int x) { h.Add(a.AsSpan(1).ToArray()); a[1] = (byte)x; }
    public static int AfterItIsGiven(int x) { byte[] a = new byte[3]; var h = new List<byte[]>(); Into(h, a); a[1] = (byte)x; return h[0][0]; }
    public static int WhereItIsGiven(int x) { byte[] a = new byte[3]; var h = new List<byte[]>(); IntoAndChange(h, a, x); return h[0][0]; }
}

public static class CopiedInBraces
{
    public static List<byte[]> Put(byte[] a) { return new() { a.AsSpan(1).ToArray() }; }
    public static List<byte[]> Again(byte[] a) => Put(a);
    public static List<byte[]> PutAndChange(byte[] a, int x) { var made = Put(a); a[1] = (byte)x; return made; }
    public static List<byte[]> ByItself(byte[] a, int n) => n <= 0 ? Put(a) : ByItself(a, n - 1);
    public static int Read(List<byte[]> h) => h[0][0];
    public static int TheCaller(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return h[0][0]; }
    public static int TheCallerOfAParameter(byte[] a, int x) { if (a.Length < 2) return -1; var h = Put(a); a[1] = (byte)x; return h[0][0]; }
    public static int AnotherMethod(int x) { byte[] a = new byte[3]; var h = Put(a); PartsInside.Change(a, x); return h[0][0]; }
    public static int ReadElsewhere(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return Read(h); }
    public static int TheMethodItself(int x) { byte[] a = new byte[3]; var h = PutAndChange(a, x); return h[0][0]; }
    public static int ThroughTwoMethods(int x) { byte[] a = new byte[3]; var h = Again(a); a[1] = (byte)x; return h[0][0]; }
    public static int ThroughItself(int x) { byte[] a = new byte[3]; var h = ByItself(a, 2); a[1] = (byte)x; return h[0][0]; }
    public static int InARound(int x) { byte[] a = new byte[3]; int sum = 0; for (int i = 0; i < 3; i++) { var h = Put(a); a[1] += (byte)x; sum += h[0][0]; } return sum; }
}

public static class CopiedInBrackets
{
    public static List<byte[]> Put(byte[] a) { return [a.AsSpan(1).ToArray()]; }
    public static List<byte[]> Again(byte[] a) => Put(a);
    public static List<byte[]> PutAndChange(byte[] a, int x) { var made = Put(a); a[1] = (byte)x; return made; }
    public static List<byte[]> ByItself(byte[] a, int n) => n <= 0 ? Put(a) : ByItself(a, n - 1);
    public static int Read(List<byte[]> h) => h[0][0];
    public static int TheCaller(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return h[0][0]; }
    public static int TheCallerOfAParameter(byte[] a, int x) { if (a.Length < 2) return -1; var h = Put(a); a[1] = (byte)x; return h[0][0]; }
    public static int AnotherMethod(int x) { byte[] a = new byte[3]; var h = Put(a); PartsInside.Change(a, x); return h[0][0]; }
    public static int ReadElsewhere(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return Read(h); }
    public static int TheMethodItself(int x) { byte[] a = new byte[3]; var h = PutAndChange(a, x); return h[0][0]; }
    public static int ThroughTwoMethods(int x) { byte[] a = new byte[3]; var h = Again(a); a[1] = (byte)x; return h[0][0]; }
    public static int ThroughItself(int x) { byte[] a = new byte[3]; var h = ByItself(a, 2); a[1] = (byte)x; return h[0][0]; }
    public static int InARound(int x) { byte[] a = new byte[3]; int sum = 0; for (int i = 0; i < 3; i++) { var h = Put(a); a[1] += (byte)x; sum += h[0][0]; } return sum; }
}

public static class CopiedInAnArray
{
    public static byte[][] Put(byte[] a) { var h = new byte[1][]; h[0] = a.AsSpan(1).ToArray(); return h; }
    public static byte[][] Again(byte[] a) => Put(a);
    public static byte[][] PutAndChange(byte[] a, int x) { var made = Put(a); a[1] = (byte)x; return made; }
    public static byte[][] ByItself(byte[] a, int n) => n <= 0 ? Put(a) : ByItself(a, n - 1);
    public static int Read(byte[][] h) => h[0][0];
    public static int TheCaller(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return h[0][0]; }
    public static int TheCallerOfAParameter(byte[] a, int x) { if (a.Length < 2) return -1; var h = Put(a); a[1] = (byte)x; return h[0][0]; }
    public static int AnotherMethod(int x) { byte[] a = new byte[3]; var h = Put(a); PartsInside.Change(a, x); return h[0][0]; }
    public static int ReadElsewhere(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return Read(h); }
    public static int TheMethodItself(int x) { byte[] a = new byte[3]; var h = PutAndChange(a, x); return h[0][0]; }
    public static int ThroughTwoMethods(int x) { byte[] a = new byte[3]; var h = Again(a); a[1] = (byte)x; return h[0][0]; }
    public static int ThroughItself(int x) { byte[] a = new byte[3]; var h = ByItself(a, 2); a[1] = (byte)x; return h[0][0]; }
    public static int InARound(int x) { byte[] a = new byte[3]; int sum = 0; for (int i = 0; i < 3; i++) { var h = Put(a); a[1] += (byte)x; sum += h[0][0]; } return sum; }
    public static void Into(byte[][] h, byte[] a) { h[0] = a.AsSpan(1).ToArray(); }
    public static void IntoAndChange(byte[][] h, byte[] a, int x) { h[0] = a.AsSpan(1).ToArray(); a[1] = (byte)x; }
    public static int AfterItIsGiven(int x) { byte[] a = new byte[3]; var h = new byte[1][]; Into(h, a); a[1] = (byte)x; return h[0][0]; }
    public static int WhereItIsGiven(int x) { byte[] a = new byte[3]; var h = new byte[1][]; IntoAndChange(h, a, x); return h[0][0]; }
}

public static class CopiedInAListOfLists
{
    public static List<List<byte[]>> Put(byte[] a) { var h = new List<List<byte[]>>(); var one = new List<byte[]>(); one.Add(a.AsSpan(1).ToArray()); h.Add(one); return h; }
    public static List<List<byte[]>> Again(byte[] a) => Put(a);
    public static List<List<byte[]>> PutAndChange(byte[] a, int x) { var made = Put(a); a[1] = (byte)x; return made; }
    public static List<List<byte[]>> ByItself(byte[] a, int n) => n <= 0 ? Put(a) : ByItself(a, n - 1);
    public static int Read(List<List<byte[]>> h) => h[0][0][0];
    public static int TheCaller(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return h[0][0][0]; }
    public static int TheCallerOfAParameter(byte[] a, int x) { if (a.Length < 2) return -1; var h = Put(a); a[1] = (byte)x; return h[0][0][0]; }
    public static int AnotherMethod(int x) { byte[] a = new byte[3]; var h = Put(a); PartsInside.Change(a, x); return h[0][0][0]; }
    public static int ReadElsewhere(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return Read(h); }
    public static int TheMethodItself(int x) { byte[] a = new byte[3]; var h = PutAndChange(a, x); return h[0][0][0]; }
    public static int ThroughTwoMethods(int x) { byte[] a = new byte[3]; var h = Again(a); a[1] = (byte)x; return h[0][0][0]; }
    public static int ThroughItself(int x) { byte[] a = new byte[3]; var h = ByItself(a, 2); a[1] = (byte)x; return h[0][0][0]; }
    public static int InARound(int x) { byte[] a = new byte[3]; int sum = 0; for (int i = 0; i < 3; i++) { var h = Put(a); a[1] += (byte)x; sum += h[0][0][0]; } return sum; }
}

public static class CopiedInAStruct
{
    public static Holder<byte[]> Put(byte[] a) { return new() { Part = a.AsSpan(1).ToArray(), Count = 1 }; }
    public static Holder<byte[]> Again(byte[] a) => Put(a);
    public static Holder<byte[]> PutAndChange(byte[] a, int x) { var made = Put(a); a[1] = (byte)x; return made; }
    public static Holder<byte[]> ByItself(byte[] a, int n) => n <= 0 ? Put(a) : ByItself(a, n - 1);
    public static int Read(Holder<byte[]> h) => h.Part[0];
    public static int TheCaller(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return h.Part[0]; }
    public static int TheCallerOfAParameter(byte[] a, int x) { if (a.Length < 2) return -1; var h = Put(a); a[1] = (byte)x; return h.Part[0]; }
    public static int AnotherMethod(int x) { byte[] a = new byte[3]; var h = Put(a); PartsInside.Change(a, x); return h.Part[0]; }
    public static int ReadElsewhere(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return Read(h); }
    public static int TheMethodItself(int x) { byte[] a = new byte[3]; var h = PutAndChange(a, x); return h.Part[0]; }
    public static int ThroughTwoMethods(int x) { byte[] a = new byte[3]; var h = Again(a); a[1] = (byte)x; return h.Part[0]; }
    public static int ThroughItself(int x) { byte[] a = new byte[3]; var h = ByItself(a, 2); a[1] = (byte)x; return h.Part[0]; }
    public static int InARound(int x) { byte[] a = new byte[3]; int sum = 0; for (int i = 0; i < 3; i++) { var h = Put(a); a[1] += (byte)x; sum += h.Part[0]; } return sum; }
}

public static class CopiedInARecord
{
    public static Sheet<byte[]> Put(byte[] a) { return new(a.AsSpan(1).ToArray(), 1); }
    public static Sheet<byte[]> Again(byte[] a) => Put(a);
    public static Sheet<byte[]> PutAndChange(byte[] a, int x) { var made = Put(a); a[1] = (byte)x; return made; }
    public static Sheet<byte[]> ByItself(byte[] a, int n) => n <= 0 ? Put(a) : ByItself(a, n - 1);
    public static int Read(Sheet<byte[]> h) => h.Part[0];
    public static int TheCaller(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return h.Part[0]; }
    public static int TheCallerOfAParameter(byte[] a, int x) { if (a.Length < 2) return -1; var h = Put(a); a[1] = (byte)x; return h.Part[0]; }
    public static int AnotherMethod(int x) { byte[] a = new byte[3]; var h = Put(a); PartsInside.Change(a, x); return h.Part[0]; }
    public static int ReadElsewhere(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return Read(h); }
    public static int TheMethodItself(int x) { byte[] a = new byte[3]; var h = PutAndChange(a, x); return h.Part[0]; }
    public static int ThroughTwoMethods(int x) { byte[] a = new byte[3]; var h = Again(a); a[1] = (byte)x; return h.Part[0]; }
    public static int ThroughItself(int x) { byte[] a = new byte[3]; var h = ByItself(a, 2); a[1] = (byte)x; return h.Part[0]; }
    public static int InARound(int x) { byte[] a = new byte[3]; int sum = 0; for (int i = 0; i < 3; i++) { var h = Put(a); a[1] += (byte)x; sum += h.Part[0]; } return sum; }
}

public static class CopiedInARecordStruct
{
    public static Line<byte[]> Put(byte[] a) { return new(a.AsSpan(1).ToArray(), 1); }
    public static Line<byte[]> Again(byte[] a) => Put(a);
    public static Line<byte[]> PutAndChange(byte[] a, int x) { var made = Put(a); a[1] = (byte)x; return made; }
    public static Line<byte[]> ByItself(byte[] a, int n) => n <= 0 ? Put(a) : ByItself(a, n - 1);
    public static int Read(Line<byte[]> h) => h.Part[0];
    public static int TheCaller(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return h.Part[0]; }
    public static int TheCallerOfAParameter(byte[] a, int x) { if (a.Length < 2) return -1; var h = Put(a); a[1] = (byte)x; return h.Part[0]; }
    public static int AnotherMethod(int x) { byte[] a = new byte[3]; var h = Put(a); PartsInside.Change(a, x); return h.Part[0]; }
    public static int ReadElsewhere(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return Read(h); }
    public static int TheMethodItself(int x) { byte[] a = new byte[3]; var h = PutAndChange(a, x); return h.Part[0]; }
    public static int ThroughTwoMethods(int x) { byte[] a = new byte[3]; var h = Again(a); a[1] = (byte)x; return h.Part[0]; }
    public static int ThroughItself(int x) { byte[] a = new byte[3]; var h = ByItself(a, 2); a[1] = (byte)x; return h.Part[0]; }
    public static int InARound(int x) { byte[] a = new byte[3]; int sum = 0; for (int i = 0; i < 3; i++) { var h = Put(a); a[1] += (byte)x; sum += h.Part[0]; } return sum; }
}

public static class CopiedInAnObject
{
    public static Box<byte[]> Put(byte[] a) { var h = new Box<byte[]>(); h.Part = a.AsSpan(1).ToArray(); return h; }
    public static Box<byte[]> Again(byte[] a) => Put(a);
    public static Box<byte[]> PutAndChange(byte[] a, int x) { var made = Put(a); a[1] = (byte)x; return made; }
    public static Box<byte[]> ByItself(byte[] a, int n) => n <= 0 ? Put(a) : ByItself(a, n - 1);
    public static int Read(Box<byte[]> h) => h.Part![0];
    public static int TheCaller(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return h.Part![0]; }
    public static int TheCallerOfAParameter(byte[] a, int x) { if (a.Length < 2) return -1; var h = Put(a); a[1] = (byte)x; return h.Part![0]; }
    public static int AnotherMethod(int x) { byte[] a = new byte[3]; var h = Put(a); PartsInside.Change(a, x); return h.Part![0]; }
    public static int ReadElsewhere(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return Read(h); }
    public static int TheMethodItself(int x) { byte[] a = new byte[3]; var h = PutAndChange(a, x); return h.Part![0]; }
    public static int ThroughTwoMethods(int x) { byte[] a = new byte[3]; var h = Again(a); a[1] = (byte)x; return h.Part![0]; }
    public static int ThroughItself(int x) { byte[] a = new byte[3]; var h = ByItself(a, 2); a[1] = (byte)x; return h.Part![0]; }
    public static int InARound(int x) { byte[] a = new byte[3]; int sum = 0; for (int i = 0; i < 3; i++) { var h = Put(a); a[1] += (byte)x; sum += h.Part![0]; } return sum; }
    public static void Into(Box<byte[]> h, byte[] a) { h.Part = a.AsSpan(1).ToArray(); }
    public static void IntoAndChange(Box<byte[]> h, byte[] a, int x) { h.Part = a.AsSpan(1).ToArray(); a[1] = (byte)x; }
    public static int AfterItIsGiven(int x) { byte[] a = new byte[3]; var h = new Box<byte[]>(); Into(h, a); a[1] = (byte)x; return h.Part![0]; }
    public static int WhereItIsGiven(int x) { byte[] a = new byte[3]; var h = new Box<byte[]>(); IntoAndChange(h, a, x); return h.Part![0]; }
}

public static class CopiedInAListOfAnObject
{
    public static Shelf<byte[]> Put(byte[] a) { var h = new Shelf<byte[]>(); h.Parts.Add(a.AsSpan(1).ToArray()); return h; }
    public static Shelf<byte[]> Again(byte[] a) => Put(a);
    public static Shelf<byte[]> PutAndChange(byte[] a, int x) { var made = Put(a); a[1] = (byte)x; return made; }
    public static Shelf<byte[]> ByItself(byte[] a, int n) => n <= 0 ? Put(a) : ByItself(a, n - 1);
    public static int Read(Shelf<byte[]> h) => h.Parts[0][0];
    public static int TheCaller(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return h.Parts[0][0]; }
    public static int TheCallerOfAParameter(byte[] a, int x) { if (a.Length < 2) return -1; var h = Put(a); a[1] = (byte)x; return h.Parts[0][0]; }
    public static int AnotherMethod(int x) { byte[] a = new byte[3]; var h = Put(a); PartsInside.Change(a, x); return h.Parts[0][0]; }
    public static int ReadElsewhere(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return Read(h); }
    public static int TheMethodItself(int x) { byte[] a = new byte[3]; var h = PutAndChange(a, x); return h.Parts[0][0]; }
    public static int ThroughTwoMethods(int x) { byte[] a = new byte[3]; var h = Again(a); a[1] = (byte)x; return h.Parts[0][0]; }
    public static int ThroughItself(int x) { byte[] a = new byte[3]; var h = ByItself(a, 2); a[1] = (byte)x; return h.Parts[0][0]; }
    public static int InARound(int x) { byte[] a = new byte[3]; int sum = 0; for (int i = 0; i < 3; i++) { var h = Put(a); a[1] += (byte)x; sum += h.Parts[0][0]; } return sum; }
    public static void Into(Shelf<byte[]> h, byte[] a) { h.Parts.Add(a.AsSpan(1).ToArray()); }
    public static void IntoAndChange(Shelf<byte[]> h, byte[] a, int x) { h.Parts.Add(a.AsSpan(1).ToArray()); a[1] = (byte)x; }
    public static int AfterItIsGiven(int x) { byte[] a = new byte[3]; var h = new Shelf<byte[]>(); Into(h, a); a[1] = (byte)x; return h.Parts[0][0]; }
    public static int WhereItIsGiven(int x) { byte[] a = new byte[3]; var h = new Shelf<byte[]>(); IntoAndChange(h, a, x); return h.Parts[0][0]; }
}

public static class CopiedInATuple
{
    public static (byte[], int) Put(byte[] a) { return (a.AsSpan(1).ToArray(), 1); }
    public static (byte[], int) Again(byte[] a) => Put(a);
    public static (byte[], int) PutAndChange(byte[] a, int x) { var made = Put(a); a[1] = (byte)x; return made; }
    public static (byte[], int) ByItself(byte[] a, int n) => n <= 0 ? Put(a) : ByItself(a, n - 1);
    public static int Read((byte[], int) h) => h.Item1[0];
    public static int TheCaller(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return h.Item1[0]; }
    public static int TheCallerOfAParameter(byte[] a, int x) { if (a.Length < 2) return -1; var h = Put(a); a[1] = (byte)x; return h.Item1[0]; }
    public static int AnotherMethod(int x) { byte[] a = new byte[3]; var h = Put(a); PartsInside.Change(a, x); return h.Item1[0]; }
    public static int ReadElsewhere(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return Read(h); }
    public static int TheMethodItself(int x) { byte[] a = new byte[3]; var h = PutAndChange(a, x); return h.Item1[0]; }
    public static int ThroughTwoMethods(int x) { byte[] a = new byte[3]; var h = Again(a); a[1] = (byte)x; return h.Item1[0]; }
    public static int ThroughItself(int x) { byte[] a = new byte[3]; var h = ByItself(a, 2); a[1] = (byte)x; return h.Item1[0]; }
    public static int InARound(int x) { byte[] a = new byte[3]; int sum = 0; for (int i = 0; i < 3; i++) { var h = Put(a); a[1] += (byte)x; sum += h.Item1[0]; } return sum; }
}

public static class CopiedInAListOfTuples
{
    public static List<(byte[], int)> Put(byte[] a) { var h = new List<(byte[], int)>(); h.Add((a.AsSpan(1).ToArray(), 1)); return h; }
    public static List<(byte[], int)> Again(byte[] a) => Put(a);
    public static List<(byte[], int)> PutAndChange(byte[] a, int x) { var made = Put(a); a[1] = (byte)x; return made; }
    public static List<(byte[], int)> ByItself(byte[] a, int n) => n <= 0 ? Put(a) : ByItself(a, n - 1);
    public static int Read(List<(byte[], int)> h) => h[0].Item1[0];
    public static int TheCaller(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return h[0].Item1[0]; }
    public static int TheCallerOfAParameter(byte[] a, int x) { if (a.Length < 2) return -1; var h = Put(a); a[1] = (byte)x; return h[0].Item1[0]; }
    public static int AnotherMethod(int x) { byte[] a = new byte[3]; var h = Put(a); PartsInside.Change(a, x); return h[0].Item1[0]; }
    public static int ReadElsewhere(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return Read(h); }
    public static int TheMethodItself(int x) { byte[] a = new byte[3]; var h = PutAndChange(a, x); return h[0].Item1[0]; }
    public static int ThroughTwoMethods(int x) { byte[] a = new byte[3]; var h = Again(a); a[1] = (byte)x; return h[0].Item1[0]; }
    public static int ThroughItself(int x) { byte[] a = new byte[3]; var h = ByItself(a, 2); a[1] = (byte)x; return h[0].Item1[0]; }
    public static int InARound(int x) { byte[] a = new byte[3]; int sum = 0; for (int i = 0; i < 3; i++) { var h = Put(a); a[1] += (byte)x; sum += h[0].Item1[0]; } return sum; }
    public static void Into(List<(byte[], int)> h, byte[] a) { h.Add((a.AsSpan(1).ToArray(), 1)); }
    public static void IntoAndChange(List<(byte[], int)> h, byte[] a, int x) { h.Add((a.AsSpan(1).ToArray(), 1)); a[1] = (byte)x; }
    public static int AfterItIsGiven(int x) { byte[] a = new byte[3]; var h = new List<(byte[], int)>(); Into(h, a); a[1] = (byte)x; return h[0].Item1[0]; }
    public static int WhereItIsGiven(int x) { byte[] a = new byte[3]; var h = new List<(byte[], int)>(); IntoAndChange(h, a, x); return h[0].Item1[0]; }
}

public static class CopiedInAListOfStructs
{
    public static List<Holder<byte[]>> Put(byte[] a) { var h = new List<Holder<byte[]>>(); h.Add(new() { Part = a.AsSpan(1).ToArray() }); return h; }
    public static List<Holder<byte[]>> Again(byte[] a) => Put(a);
    public static List<Holder<byte[]>> PutAndChange(byte[] a, int x) { var made = Put(a); a[1] = (byte)x; return made; }
    public static List<Holder<byte[]>> ByItself(byte[] a, int n) => n <= 0 ? Put(a) : ByItself(a, n - 1);
    public static int Read(List<Holder<byte[]>> h) => h[0].Part[0];
    public static int TheCaller(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return h[0].Part[0]; }
    public static int TheCallerOfAParameter(byte[] a, int x) { if (a.Length < 2) return -1; var h = Put(a); a[1] = (byte)x; return h[0].Part[0]; }
    public static int AnotherMethod(int x) { byte[] a = new byte[3]; var h = Put(a); PartsInside.Change(a, x); return h[0].Part[0]; }
    public static int ReadElsewhere(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return Read(h); }
    public static int TheMethodItself(int x) { byte[] a = new byte[3]; var h = PutAndChange(a, x); return h[0].Part[0]; }
    public static int ThroughTwoMethods(int x) { byte[] a = new byte[3]; var h = Again(a); a[1] = (byte)x; return h[0].Part[0]; }
    public static int ThroughItself(int x) { byte[] a = new byte[3]; var h = ByItself(a, 2); a[1] = (byte)x; return h[0].Part[0]; }
    public static int InARound(int x) { byte[] a = new byte[3]; int sum = 0; for (int i = 0; i < 3; i++) { var h = Put(a); a[1] += (byte)x; sum += h[0].Part[0]; } return sum; }
}

public static class CopiedInAPair
{
    public static KeyValuePair<int, byte[]> Put(byte[] a) { return new(1, a.AsSpan(1).ToArray()); }
    public static KeyValuePair<int, byte[]> Again(byte[] a) => Put(a);
    public static KeyValuePair<int, byte[]> PutAndChange(byte[] a, int x) { var made = Put(a); a[1] = (byte)x; return made; }
    public static KeyValuePair<int, byte[]> ByItself(byte[] a, int n) => n <= 0 ? Put(a) : ByItself(a, n - 1);
    public static int Read(KeyValuePair<int, byte[]> h) => h.Value[0];
    public static int TheCaller(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return h.Value[0]; }
    public static int TheCallerOfAParameter(byte[] a, int x) { if (a.Length < 2) return -1; var h = Put(a); a[1] = (byte)x; return h.Value[0]; }
    public static int AnotherMethod(int x) { byte[] a = new byte[3]; var h = Put(a); PartsInside.Change(a, x); return h.Value[0]; }
    public static int ReadElsewhere(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return Read(h); }
    public static int TheMethodItself(int x) { byte[] a = new byte[3]; var h = PutAndChange(a, x); return h.Value[0]; }
    public static int ThroughTwoMethods(int x) { byte[] a = new byte[3]; var h = Again(a); a[1] = (byte)x; return h.Value[0]; }
    public static int ThroughItself(int x) { byte[] a = new byte[3]; var h = ByItself(a, 2); a[1] = (byte)x; return h.Value[0]; }
    public static int InARound(int x) { byte[] a = new byte[3]; int sum = 0; for (int i = 0; i < 3; i++) { var h = Put(a); a[1] += (byte)x; sum += h.Value[0]; } return sum; }
}

public static class CopiedInAMap
{
    public static Dictionary<int, byte[]> Put(byte[] a) { var h = new Dictionary<int, byte[]>(); h.Add(1, a.AsSpan(1).ToArray()); return h; }
    public static Dictionary<int, byte[]> Again(byte[] a) => Put(a);
    public static Dictionary<int, byte[]> PutAndChange(byte[] a, int x) { var made = Put(a); a[1] = (byte)x; return made; }
    public static Dictionary<int, byte[]> ByItself(byte[] a, int n) => n <= 0 ? Put(a) : ByItself(a, n - 1);
    public static int Read(Dictionary<int, byte[]> h) => h[1][0];
    public static int TheCaller(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return h[1][0]; }
    public static int TheCallerOfAParameter(byte[] a, int x) { if (a.Length < 2) return -1; var h = Put(a); a[1] = (byte)x; return h[1][0]; }
    public static int AnotherMethod(int x) { byte[] a = new byte[3]; var h = Put(a); PartsInside.Change(a, x); return h[1][0]; }
    public static int ReadElsewhere(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return Read(h); }
    public static int TheMethodItself(int x) { byte[] a = new byte[3]; var h = PutAndChange(a, x); return h[1][0]; }
    public static int ThroughTwoMethods(int x) { byte[] a = new byte[3]; var h = Again(a); a[1] = (byte)x; return h[1][0]; }
    public static int ThroughItself(int x) { byte[] a = new byte[3]; var h = ByItself(a, 2); a[1] = (byte)x; return h[1][0]; }
    public static int InARound(int x) { byte[] a = new byte[3]; int sum = 0; for (int i = 0; i < 3; i++) { var h = Put(a); a[1] += (byte)x; sum += h[1][0]; } return sum; }
    public static void Into(Dictionary<int, byte[]> h, byte[] a) { h.Add(1, a.AsSpan(1).ToArray()); }
    public static void IntoAndChange(Dictionary<int, byte[]> h, byte[] a, int x) { h.Add(1, a.AsSpan(1).ToArray()); a[1] = (byte)x; }
    public static int AfterItIsGiven(int x) { byte[] a = new byte[3]; var h = new Dictionary<int, byte[]>(); Into(h, a); a[1] = (byte)x; return h[1][0]; }
    public static int WhereItIsGiven(int x) { byte[] a = new byte[3]; var h = new Dictionary<int, byte[]>(); IntoAndChange(h, a, x); return h[1][0]; }
}

public static class CopiedBehindAReadOnlyList
{
    public static IReadOnlyList<byte[]> Put(byte[] a) { var h = new List<byte[]>(); h.Add(a.AsSpan(1).ToArray()); return h; }
    public static IReadOnlyList<byte[]> Again(byte[] a) => Put(a);
    public static IReadOnlyList<byte[]> PutAndChange(byte[] a, int x) { var made = Put(a); a[1] = (byte)x; return made; }
    public static IReadOnlyList<byte[]> ByItself(byte[] a, int n) => n <= 0 ? Put(a) : ByItself(a, n - 1);
    public static int Read(IReadOnlyList<byte[]> h) => h[0][0];
    public static int TheCaller(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return h[0][0]; }
    public static int TheCallerOfAParameter(byte[] a, int x) { if (a.Length < 2) return -1; var h = Put(a); a[1] = (byte)x; return h[0][0]; }
    public static int AnotherMethod(int x) { byte[] a = new byte[3]; var h = Put(a); PartsInside.Change(a, x); return h[0][0]; }
    public static int ReadElsewhere(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return Read(h); }
    public static int TheMethodItself(int x) { byte[] a = new byte[3]; var h = PutAndChange(a, x); return h[0][0]; }
    public static int ThroughTwoMethods(int x) { byte[] a = new byte[3]; var h = Again(a); a[1] = (byte)x; return h[0][0]; }
    public static int ThroughItself(int x) { byte[] a = new byte[3]; var h = ByItself(a, 2); a[1] = (byte)x; return h[0][0]; }
    public static int InARound(int x) { byte[] a = new byte[3]; int sum = 0; for (int i = 0; i < 3; i++) { var h = Put(a); a[1] += (byte)x; sum += h[0][0]; } return sum; }
}

public static class CopiedBehindAnEnumerable
{
    public static IEnumerable<byte[]> Put(byte[] a) { var h = new List<byte[]>(); h.Add(a.AsSpan(1).ToArray()); return h; }
    public static IEnumerable<byte[]> Again(byte[] a) => Put(a);
    public static IEnumerable<byte[]> PutAndChange(byte[] a, int x) { var made = Put(a); a[1] = (byte)x; return made; }
    public static IEnumerable<byte[]> ByItself(byte[] a, int n) => n <= 0 ? Put(a) : ByItself(a, n - 1);
    public static int Read(IEnumerable<byte[]> h) => PartsInside.First(h)[0];
    public static int TheCaller(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return PartsInside.First(h)[0]; }
    public static int TheCallerOfAParameter(byte[] a, int x) { if (a.Length < 2) return -1; var h = Put(a); a[1] = (byte)x; return PartsInside.First(h)[0]; }
    public static int AnotherMethod(int x) { byte[] a = new byte[3]; var h = Put(a); PartsInside.Change(a, x); return PartsInside.First(h)[0]; }
    public static int ReadElsewhere(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return Read(h); }
    public static int TheMethodItself(int x) { byte[] a = new byte[3]; var h = PutAndChange(a, x); return PartsInside.First(h)[0]; }
    public static int ThroughTwoMethods(int x) { byte[] a = new byte[3]; var h = Again(a); a[1] = (byte)x; return PartsInside.First(h)[0]; }
    public static int ThroughItself(int x) { byte[] a = new byte[3]; var h = ByItself(a, 2); a[1] = (byte)x; return PartsInside.First(h)[0]; }
    public static int InARound(int x) { byte[] a = new byte[3]; int sum = 0; for (int i = 0; i < 3; i++) { var h = Put(a); a[1] += (byte)x; sum += PartsInside.First(h)[0]; } return sum; }
}

public static class CopiedOfAnyType
{
    public static List<byte[]> Put(byte[] a) { return PartsInside.One<byte[]>(a.AsSpan(1).ToArray()); }
    public static List<byte[]> Again(byte[] a) => Put(a);
    public static List<byte[]> PutAndChange(byte[] a, int x) { var made = Put(a); a[1] = (byte)x; return made; }
    public static List<byte[]> ByItself(byte[] a, int n) => n <= 0 ? Put(a) : ByItself(a, n - 1);
    public static int Read(List<byte[]> h) => h[0][0];
    public static int TheCaller(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return h[0][0]; }
    public static int TheCallerOfAParameter(byte[] a, int x) { if (a.Length < 2) return -1; var h = Put(a); a[1] = (byte)x; return h[0][0]; }
    public static int AnotherMethod(int x) { byte[] a = new byte[3]; var h = Put(a); PartsInside.Change(a, x); return h[0][0]; }
    public static int ReadElsewhere(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return Read(h); }
    public static int TheMethodItself(int x) { byte[] a = new byte[3]; var h = PutAndChange(a, x); return h[0][0]; }
    public static int ThroughTwoMethods(int x) { byte[] a = new byte[3]; var h = Again(a); a[1] = (byte)x; return h[0][0]; }
    public static int ThroughItself(int x) { byte[] a = new byte[3]; var h = ByItself(a, 2); a[1] = (byte)x; return h[0][0]; }
    public static int InARound(int x) { byte[] a = new byte[3]; int sum = 0; for (int i = 0; i < 3; i++) { var h = Put(a); a[1] += (byte)x; sum += h[0][0]; } return sum; }
}

public static class CopiedOfAnyTypeAsItIs
{
    public static byte[] Put(byte[] a) { return PartsInside.Same<byte[]>(a.AsSpan(1).ToArray()); }
    public static byte[] Again(byte[] a) => Put(a);
    public static byte[] PutAndChange(byte[] a, int x) { var made = Put(a); a[1] = (byte)x; return made; }
    public static byte[] ByItself(byte[] a, int n) => n <= 0 ? Put(a) : ByItself(a, n - 1);
    public static int Read(byte[] h) => h[0];
    public static int TheCaller(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return h[0]; }
    public static int TheCallerOfAParameter(byte[] a, int x) { if (a.Length < 2) return -1; var h = Put(a); a[1] = (byte)x; return h[0]; }
    public static int AnotherMethod(int x) { byte[] a = new byte[3]; var h = Put(a); PartsInside.Change(a, x); return h[0]; }
    public static int ReadElsewhere(int x) { byte[] a = new byte[3]; var h = Put(a); a[1] = (byte)x; return Read(h); }
    public static int TheMethodItself(int x) { byte[] a = new byte[3]; var h = PutAndChange(a, x); return h[0]; }
    public static int ThroughTwoMethods(int x) { byte[] a = new byte[3]; var h = Again(a); a[1] = (byte)x; return h[0]; }
    public static int ThroughItself(int x) { byte[] a = new byte[3]; var h = ByItself(a, 2); a[1] = (byte)x; return h[0]; }
    public static int InARound(int x) { byte[] a = new byte[3]; int sum = 0; for (int i = 0; i < 3; i++) { var h = Put(a); a[1] += (byte)x; sum += h[0]; } return sum; }
}

public ref struct Sight { public ReadOnlySpan<byte> Part { get; set; } public int Count { get; set; } }

/// <summary>The same where the language has a rule of its own: spans, and places that a method is given or gives back.</summary>
public static class PartsInPlaces
{
    public static Sight InASight(byte[] a) => new() { Part = a.AsSpan(1), Count = 1 };
    public static ReadOnlySpan<byte> InASpan(byte[] a) => a.AsSpan(1);
    public static void InAnOut(byte[] a, out ReadOnlyMemory<byte> part) => part = a.AsMemory(1);
    public static void InARef(byte[] a, ref Memory<byte> part) => part = a.AsMemory(1);
    public static void InAnOutSpan(byte[] a, out ReadOnlySpan<byte> part) => part = a.AsSpan(1);
    public static void InAnOutStruct(byte[] a, out Holder<Memory<byte>> part) => part = new() { Part = a.AsMemory(1) };
    public static void InAnOutList(byte[] a, out List<Memory<byte>> parts) { parts = []; parts.Add(a.AsMemory(1)); }
    public static ref Memory<byte> InAPlace(Memory<byte>[] all, byte[] a) { all[0] = a.AsMemory(1); return ref all[0]; }
    public static int GivenBoth(List<ReadOnlyMemory<byte>> h, byte[] a, int x) { a[1] = (byte)x; return h[0].Span[0]; }
    public static ReadOnlyMemory<byte> OneOfTwo(byte[] a, byte[] b, bool first) => (first ? a : b).AsMemory(1);
    public static List<ReadOnlyMemory<char>> OfAText(string text) { var h = new List<ReadOnlyMemory<char>>(); h.Add(text.AsMemory(1)); return h; }

    public static int Sight(int x) { byte[] a = new byte[3]; Sight h = InASight(a); a[1] = (byte)x; return h.Part[0]; }
    public static int Span(int x) { byte[] a = new byte[3]; ReadOnlySpan<byte> h = InASpan(a); a[1] = (byte)x; return h[0]; }
    public static int Out(int x) { byte[] a = new byte[3]; InAnOut(a, out ReadOnlyMemory<byte> h); a[1] = (byte)x; return h.Span[0]; }
    public static int Ref(int x) { byte[] a = new byte[3]; Memory<byte> h = default; InARef(a, ref h); h.Span[0] = (byte)x; return a[1]; }
    public static int OutSpan(int x) { byte[] a = new byte[3]; InAnOutSpan(a, out ReadOnlySpan<byte> h); a[1] = (byte)x; return h[0]; }
    public static int OutStruct(int x) { byte[] a = new byte[3]; InAnOutStruct(a, out Holder<Memory<byte>> h); a[1] = (byte)x; return h.Part.Span[0]; }
    public static int OutList(int x) { byte[] a = new byte[3]; InAnOutList(a, out List<Memory<byte>> h); a[1] = (byte)x; return h[0].Span[0]; }
    public static int Place(int x) { byte[] a = new byte[3]; ref Memory<byte> h = ref InAPlace(new Memory<byte>[1], a); a[1] = (byte)x; return h.Span[0]; }
    public static int Both(int x) { byte[] a = new byte[3]; var h = new List<ReadOnlyMemory<byte>>(); h.Add(a.AsMemory(1)); return GivenBoth(h, a, x); }
    public static int Two(int x, bool first) { byte[] a = new byte[3], b = new byte[3]; ReadOnlyMemory<byte> h = OneOfTwo(a, b, first); b[1] = (byte)x; return h.Span[0]; }
    public static int Text(string text) => text.Length < 2 ? -1 : OfAText(text)[0].Span[0];
}
