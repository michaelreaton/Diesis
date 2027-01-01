// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Diagnostics;
using System.Globalization;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Runtime.InteropServices;
using System.Text;
using System.Text.RegularExpressions;
using Diesis.Cli;
using Xunit;

namespace Diesis.Proving.Tests;

public enum PrintedLevel { Least = int.MinValue, Low = -1, None = 0 }

public class PrintedGauge
{
    public int Value { get; set; }

    public int this[int at] => Value + at;

    public bool IsNotZero() => Value != 0;
    public void Rise() => Value++;
    public void RiseByTwo() => Value += 2;
    public static bool operator !(PrintedGauge gauge) => gauge.Value != 0;

    public class Inner
    {
        public static bool IsNotZero(int x) => x != 0;
    }
}

public struct PrintedPair
{
    public int X { get; set; }
    public int Y { get; set; }

    public readonly bool IsNotZero() => X != 0;
    public readonly int Sum() => X + Y;
    public int Next() { X++; return X; }
    public static PrintedPair operator +(PrintedPair a, PrintedPair b) => new() { X = a.X + b.X, Y = a.Y + b.Y };
    public static PrintedPair operator checked +(PrintedPair a, PrintedPair b) => checked(new() { X = a.X + b.X, Y = a.Y + b.Y });
    public static explicit operator int(PrintedPair pair) => pair.X;
}

public interface IPrintedRank<in T>
{
    int Above(T other);
}

public sealed class PrintedOrder(int number) : IPrintedRank<PrintedLevel>
{
    private readonly int _number = number;

    public bool IsNotZero() => _number != 0;
    int IPrintedRank<PrintedLevel>.Above(PrintedLevel other) => _number;
}

/// <summary>Its constructor does more than to keep what it is given.</summary>
public sealed class PrintedRoom(int doors)
{
    private readonly int _doors = doors + 1;

    public bool HasDoors() => _doors != 0;
}

/// <summary>C# asks for a member that no model speaks of.</summary>
public sealed class PrintedNeed
{
    public int X { get; set; }
    public required nint Place { get; set; }

    public bool IsNotZero() => X != 0;
}

public sealed class PrintedNeedOfOne(int number)
{
    private readonly int _number = number;

    public required nint Place { get; set; }

    public bool IsNotZero() => _number != 0;
}

/// <summary>Its property keeps something else than it is given.</summary>
public sealed class PrintedKnob
{
    public int Turned { get; set => field = value + 1; }

    public bool IsNotZero() => Turned != 0;
}

public sealed record PrintedPrice(long Cents, string Currency);

public readonly record struct PrintedSpot(int Row, int Column);

public sealed class PrintedBox<T>(object? note, T content)
{
    public object? Note { get; } = note;
    public T Content { get; } = content;

    public struct Lid<TSign>
    {
        public T Inside { get; set; }
        public TSign Outside { get; set; }
    }
}

/// <summary>A method for each form that <c>--propose</c> can print. The names say what is given. Each that returns a <c>bool</c> gives false for the first value that anybody would try.</summary>
public static class PrintedForms
{
    public static bool OfRef(ref int x) => x != 0;
    public static bool OfIn(in int x) => x != 0;
    public static bool OfRefReadOnly(ref readonly int x) => x != 0;
    public static bool OfRefLevel(ref PrintedLevel level) => level != PrintedLevel.Low;
    public static bool OfSpan(ReadOnlySpan<int> s) => !(s.Length == 2 && s[0] == -1 && s[1] == 2);
    public static bool OfSpanToWrite(Span<int> s) => !(s.Length == 1 && s[0] == -1);
    public static bool OfMemory(ReadOnlyMemory<int> m) => !(m.Length == 1 && m.Span[0] == -1);
    public static bool OfMemoryToWrite(Memory<int> m) => m.Length != 2;
    public static bool OfSix(int[] a) => a.Length != 6;
    public static bool OfSixInASpan(ReadOnlySpan<int> a) => a.Length != 6;
    public static bool OfSixInAList(List<int> a) => a.Count != 6;
    public static bool OfDictionary(Dictionary<int, int> d) => !d.ContainsKey(7);
    public static bool OfKeyword(int @for, int[] @params) => @for != 0 || @params.Length != 0;
    public static bool OfPerhaps(int? x) => x != -1;
    public static bool OfNothing(int? x) => x.HasValue;
    public static bool OfNoneOrAny(int? x) => x.HasValue || x.GetValueOrDefault() == 0;
    public static bool OfPerhapsLevel(PrintedLevel? level) => level != PrintedLevel.Low;
    public static bool OfPair(PrintedPair pair) => pair.X != 0;
    public static bool OfTwo((int, string) two) => two.Item1 != 0;
    public static bool OfObject(object? x) => !(x is long a && a == -1);
    public static bool OfObjectWithAPair(object? x) => !(x is PrintedPair pair && pair.X == 2);
    public static bool OfUnread(int x, string text, object thing, int[] numbers) => x != 0;
    public static bool OfGauge(PrintedGauge gauge) => gauge.Value != 0;
    public static bool OfPrice(PrintedPrice price) => price.Cents != 0;
    public static bool OfSpot(PrintedSpot spot) => spot.Row != 0;
    public static bool OfBox(PrintedBox<int> box) => box.Content != 0;
    public static bool OfLid(PrintedBox<int>.Lid<long> lid) => lid.Inside != 0;
    public static bool OfBytes(ReadOnlySpan<byte> bytes) => bytes.Length != 8;
    public static bool OfNames(Dictionary<string, int> d) => !d.ContainsKey("apples");
    public static bool OfMany(int x) => x != 1;
    public static bool OfMany(long x) => x != 0;
    public static bool OfMany(int[] x) => x.Length != 1;
    public static bool OfText(string text, char letter, double real, decimal exact) => text != "\"\n" || letter != 'a' || real == 0.5 || exact == 2m;

    public static void WriteLow(ref int x) => x = -1;
    public static void WriteLower(ref int x) => x = -2;
    public static void WriteLowLevel(out PrintedLevel level) => level = PrintedLevel.Low;
    public static void WriteNoLevel(out PrintedLevel level) => level = PrintedLevel.None;
    public static int WriteBoth(int a, ref long b, out short c) { b = -1; c = -2; return -3; }
    public static int WriteOthers(int a, ref long b, out short c) { b = -1; c = -3; return -3; }
    public static void Note(IDictionary<int, int> d) => d[7] = -1;
    public static void NoteOther(IDictionary<int, int> d) => d[7] = -2;
    public static void Turn(int[] a) { for (int i = 0; i < a.Length; i++) a[i] = ~a[i]; }
    public static void TurnNot(int[] a) { for (int i = 0; i < a.Length; i++) a[i] = a[i] ^ 1; }

    public static int Less(int x) => x - 1;
    public static int LessOfIn(in int x) => x - 1;
    public static int LessOfRef(ref int x) => x - 1;
    public static int More(int x) => x + 1;
    public static int MoreOfIn(in int x) => x + 1;
    public static int MoreOfRef(ref int x) => x + 1;
    public static void MoreToOut(int x, out int y) => y = x + 1;
    public static int SumOf(PrintedPair pair) => pair.X + pair.Y;
    public static int NextOf(PrintedPair pair) => pair.X + 1;
    public static int NextOfRef(ref PrintedPair pair) { pair.X = pair.X + 1; return pair.X; }
    public static int WriteThenRead(int x, ref int y) { y = 10; return x + y; }
    public static int WriteThenReadIn(in int x, ref int y) { y = 10; return x + y; }

    public static List<int> ToList(int x) { var made = new List<int>(); made.Add(x); return made; }
    public static int FirstOf(int[] a) => a[0];
    public static int[] ToArray(int x) => [x];
    public static int[] Copied(int[] a) { var copy = new int[a.Length]; for (int i = 0; i < a.Length; i++) copy[i] = a[i]; return copy; }
    public static List<int> CopiedToAList(int[] a) { var copy = new List<int>(); for (int i = 0; i < a.Length; i++) copy.Add(a[i]); return copy; }

    public static int FirstOrThrow(List<int> a) => a.Count == 0 ? throw new InvalidOperationException() : a[0];
    public static int FirstOrAddAndThrow(List<int> a)
    {
        if (a.Count != 0) return a[0];
        a.Add(999);
        throw new InvalidOperationException();
    }

    public static int FirstByAnother(List<int> a) => FirstOrAddAndThrow(a);

    public static int Negatives(int[] a) { int found = 0; for (int i = 0; i < a.Length; i++) { if (a[i] == 7) throw new InvalidOperationException(); if (a[i] < 0) found++; } return found; }
    public static int NegativesAndZero(int[] a) { int found = 0; for (int i = 0; i < a.Length; i++) { if (a[i] == 7) { a[i] = 0; throw new InvalidOperationException(); } if (a[i] < 0) found++; } return found; }

    public static int NotNegative(ref int x) => x < 0 ? throw new InvalidOperationException() : x;
    public static int NotNegativeOrNine(ref int x)
    {
        if (x >= 0) return x;
        x = 9;
        throw new InvalidOperationException();
    }

    public static int NotNegativeOrEight(ref int x)
    {
        if (x >= 0) return x;
        x = 8;
        throw new InvalidOperationException();
    }

    public static void CountDown(ref int x) { if (x < 0) throw new InvalidOperationException(); x--; }
    public static void CountDownByAdding(ref int x) { if (x < 0) throw new InvalidOperationException(); x += -1; }
}

/// <summary>What <c>--propose</c> prints about two methods is true, and its examples and sentences are C#. The compiler of the SDK reads them here, and .NET runs the examples.</summary>
public sealed partial class PrintedCodeTests
{
    private static (int Exit, string Text) Propose(string first, string? second, string? kind = null)
        => ProposeTests.Propose([Full(first), .. second is null ? Array.Empty<string>() : [Full(second)], .. kind is null ? Array.Empty<string>() : ["--claim", kind]]);

    private static string Full(string method) => method.Contains('.', StringComparison.Ordinal) ? $"Diesis.Proving.Tests.{method}" : $"{typeof(PrintedForms).FullName}.{method}";

    /// <summary>A method, or two, and the example that is printed. Behind it stands the type of what it gives or leaves, where there is such a thing.</summary>
    public static readonly (string First, string? Second, string Example, string Gives)[] Examples =
    [
        ("OfRef", null, "int x = 0; PrintedForms.OfRef(ref x) returns false", ""),
        ("OfIn", null, "int x = 0; PrintedForms.OfIn(in x) returns false", ""),
        ("OfRefReadOnly", null, "int x = 0; PrintedForms.OfRefReadOnly(in x) returns false", ""),
        ("OfRefLevel", null, "Diesis.Proving.Tests.PrintedLevel level = (Diesis.Proving.Tests.PrintedLevel)(-1); PrintedForms.OfRefLevel(ref level) returns false", ""),
        ("OfSpan", null, "PrintedForms.OfSpan([-1, 2]) returns false", ""),
        ("OfSpanToWrite", null, "PrintedForms.OfSpanToWrite([-1]) returns false", ""),
        ("OfMemory", null, "PrintedForms.OfMemory((int[])[-1]) returns false", ""),
        ("OfMemoryToWrite", null, "PrintedForms.OfMemoryToWrite((int[])[", ""),
        ("OfSix", null, "PrintedForms.OfSix([", ""),
        ("OfSixInASpan", null, "PrintedForms.OfSixInASpan([", ""),
        ("OfSixInAList", null, "PrintedForms.OfSixInAList([", ""),
        ("OfDictionary", null, "PrintedForms.OfDictionary(new System.Collections.Generic.Dictionary<int, int> { [7] = 0 }) returns false", ""),
        ("OfKeyword", null, "PrintedForms.OfKeyword(0, []) returns false", ""),
        ("OfPerhaps", null, "PrintedForms.OfPerhaps(-1) returns false", ""),
        ("OfNothing", null, "PrintedForms.OfNothing(null) returns false", ""),
        ("OfPerhapsLevel", null, "PrintedForms.OfPerhapsLevel((Diesis.Proving.Tests.PrintedLevel)(-1)) returns false", ""),
        ("OfPair", null, "PrintedForms.OfPair(new Diesis.Proving.Tests.PrintedPair { X = 0, Y = ", ""),
        ("OfTwo", null, "PrintedForms.OfTwo(new System.ValueTuple<int, string> { Item1 = 0, Item2 = ", ""),
        ("OfObject", null, "PrintedForms.OfObject((long)(-1)) returns false", ""),
        ("OfObjectWithAPair", null, "PrintedForms.OfObjectWithAPair(new Diesis.Proving.Tests.PrintedPair { X = 2, Y = 0 }) returns false", ""),
        ("OfUnread", null, "PrintedForms.OfUnread(0, default, default, []) returns false", ""),
        ("OfGauge", null, "PrintedForms.OfGauge(new Diesis.Proving.Tests.PrintedGauge { Value = 0 }) returns false", ""),
        ("OfPrice", null, "PrintedForms.OfPrice(new Diesis.Proving.Tests.PrintedPrice(0, ", ""),
        ("OfSpot", null, "PrintedForms.OfSpot(new Diesis.Proving.Tests.PrintedSpot { Row = 0, Column = 0 }) returns false", ""),
        ("OfBox", null, "PrintedForms.OfBox(new Diesis.Proving.Tests.PrintedBox<int>(default, 0)) returns false", ""),
        ("OfLid", null, "PrintedForms.OfLid(new Diesis.Proving.Tests.PrintedBox<int>.Lid<long> { Inside = 0, Outside = 0 }) returns false", ""),
        ("OfBytes", null, "PrintedForms.OfBytes([.. System.Linq.Enumerable.Repeat<byte>(0, 8)]) returns false", ""),
        ("OfNames", null, "PrintedForms.OfNames(new System.Collections.Generic.Dictionary<string, int> { [\"apples\"] = 0 }) returns false", ""),
        ("OfMany(long)", null, "PrintedForms.OfMany((long)0) returns false", ""),
        ("OfMany(int[])", null, "PrintedForms.OfMany((int[])[0]) returns false", ""),
        ("PrintedOrder.IsNotZero", null, "new Diesis.Proving.Tests.PrintedOrder(0).IsNotZero() returns false", ""),
        ("OfText", null, "PrintedForms.OfText(\"\\\"\\u000a\", (char)97, 0.0, 0m) returns false", ""),
        ("PrintedGauge.IsNotZero", null, "new Diesis.Proving.Tests.PrintedGauge { Value = 0 }.IsNotZero() returns false", ""),
        ("PrintedGauge.Inner.IsNotZero", null, "PrintedGauge.Inner.IsNotZero(0) returns false", ""),
        ("PrintedGauge.op_LogicalNot", null, "!new Diesis.Proving.Tests.PrintedGauge { Value = 0 } returns false", ""),
        ("PrintedPair.IsNotZero", null, "new Diesis.Proving.Tests.PrintedPair { X = 0, Y = ", ""),
        ("PrintedGauge.Rise", "PrintedGauge.RiseByTwo", "Diesis.Proving.Tests.PrintedGauge self = new Diesis.Proving.Tests.PrintedGauge { Value = ", "Diesis.Proving.Tests.PrintedGauge"),
        ("WriteLow", "WriteLower", "int x = 0; PrintedForms.WriteLow(ref x) leaves -1 in x, but WriteLower leaves -2 in x", "int"),
        ("WriteLowLevel", "WriteNoLevel", "PrintedForms.WriteLowLevel(out Diesis.Proving.Tests.PrintedLevel level) leaves (Diesis.Proving.Tests.PrintedLevel)(-1) in level, but WriteNoLevel leaves (Diesis.Proving.Tests.PrintedLevel)0 in level", "Diesis.Proving.Tests.PrintedLevel"),
        ("WriteBoth", "WriteOthers", "long b = 0; PrintedForms.WriteBoth(0, ref b, out short c) gives -3 and leaves -1 in b and leaves -2 in c, but WriteOthers gives -3 and leaves -1 in b and leaves -3 in c", "int long short"),
        ("Note", "NoteOther", "System.Collections.Generic.IDictionary<int, int> d = new System.Collections.Generic.Dictionary<int, int>(); PrintedForms.Note(d) leaves new System.Collections.Generic.Dictionary<int, int> { [7] = -1 } in d, but ",
            "System.Collections.Generic.IDictionary<int,int>"),
        ("Turn", "TurnNot", "int[] a = [", "int[]"),
        ("Less", "More", "PrintedForms.Less(0) gives -1, but More gives 1", "int"),
    ];

    [Fact]
    public void Every_example_that_is_printed_is_CSharp_and_does_what_it_says()
    {
        var code = new StringBuilder("using System;\nusing Diesis.Proving.Tests;\npublic static class Printed\n{\n");
        List<string> wrong = [];
        for (int i = 0; i < Examples.Length; i++)
        {
            (string first, string? second, string example, string gives) = Examples[i];
            (int exit, string text) = Propose(first, second, second is null ? null : "same");
            string said = text.Split('\n').FirstOrDefault(static l => l.StartsWith("  NO: ", StringComparison.Ordinal))?[6..].TrimEnd('\r') ?? text;
            if (exit != CheckExport.ExitRejected || !said.StartsWith(example, StringComparison.Ordinal))
            {
                wrong.Add($"{first}: {said}\n  and not {example}");
                continue;
            }
            code.Append(CultureInfo.InvariantCulture, $"    public static bool Example{i}() {{ {Checked(said, gives.Split(' '))} }}\n");
        }
        code.Append("    static bool Same(object a, object b) => a is System.Collections.IEnumerable x && b is System.Collections.IEnumerable y ? System.Linq.Enumerable.SequenceEqual(System.Linq.Enumerable.Cast<object>(x), System.Linq.Enumerable.Cast<object>(y))\n"
            + "        : a is PrintedGauge one && b is PrintedGauge other ? one.Value == other.Value : Equals(a, b);\n}\n");
        Assert.True(wrong.Count == 0, string.Join("\n", wrong));
        Assembly printed = Compiled(code.ToString());
        foreach (MethodInfo one in printed.GetType("Printed")!.GetMethods(BindingFlags.Public | BindingFlags.Static | BindingFlags.DeclaredOnly))
            if (one.Invoke(null, []) is not true) wrong.Add($"{one.Name} does something else in .NET: {Examples[int.Parse(one.Name["Example".Length..], CultureInfo.InvariantCulture)].Example}");
        Assert.True(wrong.Count == 0, string.Join("\n", wrong));
    }

    /// <summary>The example as the body of a method that says whether .NET does what the text says.</summary>
    private static string Checked(string said, string[] types)
    {
        Match parts = Said().Match(said);
        Assert.True(parts.Success, said);
        string before = parts.Groups["before"].Value, call = parts.Groups["call"].Value;
        if (parts.Groups["ends"].Value == "returns false") return $"{before}return !({call});";
        // What the other method gives is only read.
        string[] ends = parts.Groups["ends"].Value.Split(", but ");
        string other = ends[1][(ends[1].IndexOf(' ') + 1)..];
        var code = new StringBuilder(before);
        (string Value, string Name)[] first = [.. Ends().Matches(ends[0]).Select(static m => (m.Groups["value"].Value, m.Groups["name"].Value))], second = [.. Ends().Matches(other).Select(static m => (m.Groups["value"].Value, m.Groups["name"].Value))];
        Assert.Equal(types.Length, first.Length);
        code.Append(first[0].Name.Length == 0 ? $"{types[0]} given = {call}; " : $"{call}; ");
        for (int i = 0; i < types.Length; i++) code.Append(CultureInfo.InvariantCulture, $"{types[i]} want{i} = {first[i].Value}, other{i} = {second[i].Value}; ");
        return code + "return " + string.Join(" && ", types.Select((_, i) => $"Same({(first[i].Name.Length == 0 ? "given" : first[i].Name)}, want{i}) && !Same({(i == types.Length - 1 ? $"want{i}, other{i}" : "0, 1")})")) + ";";
    }

    [GeneratedRegex(@"^(?<before>[^(].*?; )?(?<call>.+?) (?<ends>returns false|(gives|leaves) .+)$")]
    private static partial Regex Said();

    [GeneratedRegex(@"(gives (?<value>.+?)|leaves (?<value>.+?) in (?<name>@?\w+))(?= and |$)")]
    private static partial Regex Ends();

    /// <summary>Two methods, the kind of the claim, and the sentence.</summary>
    public static readonly (string First, string? Second, string? Kind, string Says)[] Sentences =
    [
        ("OfRef", null, "holds", "For every int x: PrintedForms.OfRef(ref x) returns true."),
        ("OfKeyword", null, "holds", "For every int @for, int[] @params: PrintedForms.OfKeyword(@for, @params) returns true."),
        ("PrintedGauge.IsNotZero", null, "holds", "For every Diesis.Proving.Tests.PrintedGauge self: self.IsNotZero() returns true."),
        ("PrintedGauge.op_LogicalNot", null, "holds", "For every Diesis.Proving.Tests.PrintedGauge gauge: !gauge returns true."),
        ("LessOfRef", "LessOfRef", "same", "For every int x: PrintedForms.LessOfRef(ref x) gives the same as PrintedForms.LessOfRef(ref x), or throws the same exception."),
        ("Less", "LessOfIn", null, "For every int x: PrintedForms.Less(x) gives the same as PrintedForms.LessOfIn(in x), or throws the same exception."),
        ("PrintedPair.Sum", "SumOf", null, "For every Diesis.Proving.Tests.PrintedPair self: self.Sum() gives the same as PrintedForms.SumOf(self), or throws the same exception."),
        ("SumOf", "PrintedPair.Sum", null, "For every Diesis.Proving.Tests.PrintedPair pair: PrintedForms.SumOf(pair) gives the same as pair.Sum(), or throws the same exception."),
        ("PrintedPair.Next", "NextOfRef", null, "For every Diesis.Proving.Tests.PrintedPair self: self.Next() gives the same as PrintedForms.NextOfRef(ref self), or throws the same exception. What they leave in self is the same, too."),
        ("MoreToOut", "MoreToOut", "same", "For every int x: PrintedForms.MoreToOut(x, out y) gives the same as PrintedForms.MoreToOut(x, out y), or throws the same exception. What they leave in y is the same, too."),
        ("WriteThenRead", "WriteThenRead", "same", "For every int x, int y: PrintedForms.WriteThenRead(x, ref y) gives the same as PrintedForms.WriteThenRead(x, ref y), or throws the same exception. What they leave in y is the same, too."),
        ("WriteThenReadIn", "WriteThenReadIn", "same", "For every int x, int y, where x and y are different places: PrintedForms.WriteThenReadIn(in x, ref y) gives the same as PrintedForms.WriteThenReadIn(in x, ref y), or throws the same exception. What they leave in y is the same, too."),
        ("PrintedPair.op_Addition", "PrintedPair.op_Addition", "same", "For every Diesis.Proving.Tests.PrintedPair a, Diesis.Proving.Tests.PrintedPair b: a + b gives the same as a + b, or throws the same exception."),
        ("PrintedPair.op_CheckedAddition", "PrintedPair.op_CheckedAddition", "same", "For every Diesis.Proving.Tests.PrintedPair a, Diesis.Proving.Tests.PrintedPair b: checked(a + b) gives the same as checked(a + b), or throws the same exception."),
        ("PrintedPair.op_Explicit", "PrintedPair.op_Explicit", "same", "For every Diesis.Proving.Tests.PrintedPair pair: (int)pair gives the same as (int)pair, or throws the same exception."),
        ("PrintedGauge.get_Item", "PrintedGauge.get_Item", "same", "For every Diesis.Proving.Tests.PrintedGauge self, int at: self[at] gives the same as self[at], or throws the same exception."),
        ("PrintedGauge.get_Value", "PrintedGauge.get_Value", "same", "For every Diesis.Proving.Tests.PrintedGauge self: self.Value gives the same as self.Value, or throws the same exception."),
        ("More", "Less", "back", "For every int x: PrintedForms.Less(PrintedForms.More(x)) gives x back."),
        ("MoreOfRef", "LessOfIn", "back", "For every int x: PrintedForms.LessOfIn(PrintedForms.MoreOfRef(ref x)) gives x back."),
        ("ToArray", "FirstOf", "back", "For every int x: PrintedForms.FirstOf(PrintedForms.ToArray(x)) gives x back."),
    ];

    [Fact]
    public void Every_sentence_that_is_printed_has_calls_that_are_CSharp()
    {
        var code = new StringBuilder("using System;\nusing Diesis.Proving.Tests;\npublic static class Printed\n{\n");
        List<string> wrong = [];
        for (int i = 0; i < Sentences.Length; i++)
        {
            (string first, string? second, string? kind, string says) = Sentences[i];
            string said = Propose(first, second, kind).Text.Split('\n')[0].TrimEnd('\r');
            if (said != says)
            {
                wrong.Add($"{first}: {said}\n  and not {says}");
                continue;
            }
            Match parts = Sentence().Match(said);
            Assert.True(parts.Success, said);
            foreach (string side in (string[])["one", "two"])
                if (parts.Groups[side].Value is { Length: > 0 } call) code.Append(CultureInfo.InvariantCulture, $"    public static void Sentence{i}{side}({parts.Groups["given"].Value}) {{ {(first.EndsWith("ToOut", StringComparison.Ordinal) ? "" : "_ = ")}{call.Replace("out ", "out var ", StringComparison.Ordinal)}; }}\n");
        }
        Assert.True(wrong.Count == 0, string.Join("\n", wrong));
        Compiled(code.Append("}\n").ToString());
    }

    [GeneratedRegex(@"^For every (?<given>.+?)(, where .+?)?: (?<one>.+?) (returns true|gives the same as (?<two>.+?), or throws the same exception|gives x back)\.")]
    private static partial Regex Sentence();

    /// <summary>The compiler of the newest SDK that is there, and what it makes of this code.</summary>
    private static Assembly Compiled(string code)
    {
        string framework = RuntimeEnvironment.GetRuntimeDirectory(), root = Path.GetFullPath(Path.Combine(framework, "..", "..", ".."));
        string compiler = Directory.GetDirectories(Path.Combine(root, "sdk")).Select(static d => Path.Combine(d, "Roslyn", "bincore", "csc.dll")).Where(File.Exists)
            .MaxBy(static f => Version.TryParse(Path.GetFileName(f.Split(Path.DirectorySeparatorChar)[^4]).Split('-')[0], out Version? version) ? version : new Version())!;
        string folder = Directory.CreateTempSubdirectory("printed").FullName;
        try
        {
            string source = Path.Combine(folder, "Printed.cs"), made = Path.Combine(folder, $"Printed{Guid.NewGuid():N}.dll");
            File.WriteAllText(source, code);
            File.WriteAllLines(Path.Combine(folder, "all.rsp"), ["-nologo", "-target:library", "-nostdlib", $"-out:\"{made}\"", $"-r:\"{typeof(PrintedForms).Assembly.Location}\"",
                .. ((string)AppContext.GetData("TRUSTED_PLATFORM_ASSEMBLIES")!).Split(Path.PathSeparator).Where(f => f.StartsWith(framework, StringComparison.Ordinal)).Select(static f => $"-r:\"{f}\""), $"\"{source}\""]);
            using Process run = Process.Start(new ProcessStartInfo(Path.Combine(root, OperatingSystem.IsWindows() ? "dotnet.exe" : "dotnet"), [compiler, $"@{Path.Combine(folder, "all.rsp")}"]) { RedirectStandardOutput = true })!;
            string said = run.StandardOutput.ReadToEnd();
            run.WaitForExit();
            Assert.True(run.ExitCode == 0, $"{said}\n{code}");
            return Assembly.Load(File.ReadAllBytes(made));
        }
        finally
        {
            Directory.Delete(folder, recursive: true);
        }
    }

    /// <summary>The caller finds in the list, or behind <c>ref</c>, what a method has written before it throws. So the two do not do the same.</summary>
    [Theory]
    [InlineData("FirstOrThrow", "FirstOrAddAndThrow")]
    [InlineData("FirstOrAddAndThrow", "FirstOrThrow")]
    [InlineData("NotNegative", "NotNegativeOrNine")]
    [InlineData("FirstOrThrow", "FirstByAnother")]
    [InlineData("Negatives", "NegativesAndZero")]
    public void Two_methods_are_not_compared_when_only_one_of_them_changes_something_before_it_throws(string first, string second)
    {
        (int exit, string text) = Propose(first, second);
        Assert.Equal(CheckExport.ExitRefused, exit);
        Assert.Contains("a comparison with a method that may have changed something else than", text, StringComparison.Ordinal);
    }

    /// <summary>The models do not say what is there then.</summary>
    [Theory]
    [InlineData("NotNegativeOrNine", "NotNegativeOrEight", " or throws the same exception. Nothing is said of what is in x after an exception.")]
    [InlineData("CountDown", "CountDownByAdding", " or throws the same exception. What they leave in x is the same, too. Nothing is said of what is in x after an exception.")]
    public void A_sentence_says_that_it_does_not_speak_of_what_is_left_behind_an_exception(string first, string second, string says)
    {
        (int exit, string text) = Propose(first, second);
        Assert.Equal(CheckExport.ExitAccepted, exit);
        Assert.Contains(says, text, StringComparison.Ordinal);
    }

    /// <summary>A number and the place of one have the same type in a model. With <c>in</c>, and for the struct that a method is called on, they are compared as long as nothing is changed: another name for the place could show it.</summary>
    [Theory]
    [InlineData("Less", "LessOfRef", "same")]
    [InlineData("LessOfIn", "LessOfRef", "same")]
    [InlineData("LessOfRef", "Less", null)]
    [InlineData("WriteThenRead", "WriteThenReadIn", "same")]
    [InlineData("PrintedPair.Next", "NextOf", "same")]
    [InlineData("More", "LessOfRef", "back")]
    public void A_value_and_a_place_are_not_compared(string first, string second, string? kind)
    {
        (int exit, string text) = Propose(first, second, kind);
        Assert.Equal(CheckExport.ExitRefused, exit);
        Assert.Contains(kind == "back" ? "the way back from" : "a comparison with a method that has other parameters or another result than", text, StringComparison.Ordinal);
    }

    [Theory]
    [InlineData("ToList", "FirstOf", "PrintedForms.FirstOf(PrintedForms.ToList(x)) gives x back. PrintedForms.FirstOf takes that as int[] with the same content.")]
    [InlineData("Copied", "CopiedToAList", "PrintedForms.CopiedToAList(PrintedForms.Copied(a)) gives a back. What comes back is System.Collections.Generic.List<int> with the same content.")]
    public void A_way_back_names_the_other_type(string first, string second, string says)
    {
        (int exit, string text) = Propose(first, second, "back");
        Assert.Equal(CheckExport.ExitAccepted, exit);
        Assert.Contains(says, text, StringComparison.Ordinal);
    }

    /// <summary>An operand with an operator of its own has brackets, so that C# reads the same as the model.</summary>
    [Theory]
    [InlineData("a", "a + c")]
    [InlineData("A.B(x) + A.B(y)", "(A.B(x) + A.B(y)) + c")]
    [InlineData("A.B(x + y)", "A.B(x + y) + c")]
    [InlineData("\"a\" + \"b\"", "(\"a\" + \"b\") + c")]
    [InlineData("\"a + \\\"b\"", "\"a + \\\"b\" + c")]
    [InlineData("new A(x) - new A(y)", "(new A(x) - new A(y)) + c")]
    [InlineData("new A<int, int> { X = 1, Y = 2 }", "new A<int, int> { X = 1, Y = 2 } + c")]
    [InlineData("-x", "(-x) + c")]
    [InlineData("(int)x", "((int)x) + c")]
    [InlineData("A.B(x) < A.B(y)", "(A.B(x) < A.B(y)) + c")]
    public void An_operand_with_an_operator_has_brackets(string operand, string text)
    {
        string here = typeof(PrintedForms).Assembly.Location;
        using CodeLibrary library = CodeLibrary.Beside(here);
        CilMethod plus = Assert.Single(CodeModels.Find(library.Open(here), $"{typeof(PrintedPair).FullName}.op_Addition"));
        Assert.Equal(text, CallText.Of(plus, [operand, "c"]));
    }

    /// <summary>A type can have a member only as that of an interface. C# calls it on nothing else.</summary>
    [Fact]
    public void A_member_of_an_interface_is_called_on_that()
    {
        string here = typeof(PrintedForms).Assembly.Location;
        using CodeLibrary library = CodeLibrary.Beside(here);
        CilMethod above = Assert.Single(CodeModels.Find(library.Open(here), typeof(PrintedOrder).FullName!), static m => m.Name.EndsWith(".Above", StringComparison.Ordinal));
        Assert.Equal("((Diesis.Proving.Tests.IPrintedRank<Diesis.Proving.Tests.PrintedLevel>)order).Above(level)", CallText.Of(above, ["order", "level"]));
    }

    /// <summary>The model has a number there in any case. In .NET it is the default when there is no value, so a method that only another number breaks is right.</summary>
    [Fact]
    public void No_example_has_a_number_in_a_nullable_without_a_value()
    {
        (int exit, string text) = Propose("OfNoneOrAny", null);
        Assert.Equal(CheckExport.ExitAccepted, exit);
        Assert.Contains("No example against it among", text, StringComparison.Ordinal);
    }

    /// <summary>Nobody outside can write its field, and its constructor calculates what it keeps. So there is no C# for it, and the text does not look like some.</summary>
    [Theory]
    [InlineData("PrintedRoom.HasDoors", "NO: (a Diesis.Proving.Tests.PrintedRoom with _doors = 0).HasDoors() returns false")]
    [InlineData("PrintedKnob.IsNotZero", "NO: (a Diesis.Proving.Tests.PrintedKnob with Turned = 0).IsNotZero() returns false")]
    [InlineData("PrintedNeed.IsNotZero", "NO: (a Diesis.Proving.Tests.PrintedNeed with X = 0).IsNotZero() returns false")]
    [InlineData("PrintedNeedOfOne.IsNotZero", "NO: (a Diesis.Proving.Tests.PrintedNeedOfOne with _number = 0).IsNotZero() returns false")]
    public void An_object_that_nobody_can_make_with_these_fields_is_told_by_them(string method, string says)
        => Assert.Contains(says, Propose(method, null).Text, StringComparison.Ordinal);

    [Theory]
    [InlineData("0 < for && for < 100", "For every int @for, int[] @params with 0 < for and for < 100: ")]
    [InlineData("@for == 1 && params.Length == 1", "For every int @for, int[] @params with @for == 1 and params.Length == 1: ")]
    public void A_limit_can_have_the_name_of_CSharp(string given, string says)
        => Assert.StartsWith(says, ProposeTests.Propose(Full("OfKeyword"), "--given", given).Text, StringComparison.Ordinal);
}
