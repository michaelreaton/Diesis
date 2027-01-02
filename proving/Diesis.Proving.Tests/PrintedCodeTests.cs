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
    public int After(@self other) => Value + (int)other;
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
    private static (int Exit, string Text) Propose(string first, string? second, string? kind = null, string? given = null)
    {
        if (!first.Contains(OfInterface, StringComparison.Ordinal))
            return ProposeTests.Propose([Full(first), .. second is null ? Array.Empty<string>() : [Full(second)], .. kind is null ? Array.Empty<string>() : ["--claim", kind], .. given is null ? Array.Empty<string>() : ["--given", given]]);
        // Nobody can ask the command for a member that a type has only as that of an interface. In a test of the program, a call of it can be a part of a claim.
        string here = typeof(PrintedForms).Assembly.Location;
        using CodeLibrary library = CodeLibrary.Beside(here);
        CodeAssembly assembly = library.Open(here);
        MethodClaim claim = MethodClaim.Of(ClaimKind.Same, MethodAt(assembly, first), MethodAt(assembly, second!), given);
        return new ClaimSearch(claim).Run(10_000) is var (values, wrong) ? (CheckExport.ExitRejected, $"{claim.InWords()}\n  NO: {claim.Example(values, wrong)}") : (CheckExport.ExitAccepted, claim.InWords());
    }

    /// <summary>How the name of such a member goes on behind the type.</summary>
    private const string OfInterface = ".Diesis.Proving.Tests.IPrinted";

    /// <summary>The only method with this name, which can have the types of its parameters. One that a compiler has named is found by a part of that name.</summary>
    private static CilMethod MethodAt(CodeAssembly assembly, string name)
    {
        return Assert.Single(assembly.Metadata.TypeDefinitions.Where(t => assembly.NameOf(t).Contains("Printed", StringComparison.Ordinal)).SelectMany(t => CilMethod.OfType(assembly, t)), IsMeant);

        bool IsMeant(CilMethod method)
        {
            string own = $"{method.TypeName}.{(method.IsConstructor ? "new" : method.Name)}";
            return own == Full(name) || method.Display == Full(name) || (own.Contains('<', StringComparison.Ordinal) && own.Contains(name, StringComparison.Ordinal));
        }
    }

    private static string Full(string method) => method.Contains('.', StringComparison.Ordinal) ? $"Diesis.Proving.Tests.{method}" : $"{typeof(PrintedForms).FullName}.{method}";

    /// <summary>A method, or two, and the example that is printed.</summary>
    /// <param name="First">The method.</param>
    /// <param name="Second">The one that it is compared with.</param>
    /// <param name="Text">How the example begins.</param>
    /// <param name="Gives">The type of what it gives or leaves, where there is such a thing.</param>
    /// <param name="Other">The same call of the second method in C#, with the variables of the example.</param>
    public sealed record Example(string First, string? Second, string Text, string Gives = "", string Other = "")
    {
        /// <summary>The call in C# where the example has it in words.</summary>
        public string? Call { get; init; }
    }

    public static readonly Example[] Examples =
    [
        new("OfRef", null, "int x = 0; PrintedForms.OfRef(ref x) returns false"),
        new("OfIn", null, "int x = 0; PrintedForms.OfIn(in x) returns false"),
        new("OfRefReadOnly", null, "int x = 0; PrintedForms.OfRefReadOnly(in x) returns false"),
        new("OfRefLevel", null, "Diesis.Proving.Tests.PrintedLevel level = (Diesis.Proving.Tests.PrintedLevel)(-1); PrintedForms.OfRefLevel(ref level) returns false"),
        new("OfSpan", null, "PrintedForms.OfSpan([-1, 2]) returns false"),
        new("OfSpanToWrite", null, "PrintedForms.OfSpanToWrite([-1]) returns false"),
        new("OfMemory", null, "PrintedForms.OfMemory((int[])[-1]) returns false"),
        new("OfMemoryToWrite", null, "PrintedForms.OfMemoryToWrite((int[])["),
        new("OfSix", null, "PrintedForms.OfSix(["),
        new("OfSixInASpan", null, "PrintedForms.OfSixInASpan(["),
        new("OfSixInAList", null, "PrintedForms.OfSixInAList(["),
        new("OfDictionary", null, "PrintedForms.OfDictionary(new System.Collections.Generic.Dictionary<int, int> { [7] = 0 }) returns false"),
        new("OfKeyword", null, "PrintedForms.OfKeyword(0, []) returns false"),
        new("OfPerhaps", null, "PrintedForms.OfPerhaps(-1) returns false"),
        new("OfNothing", null, "PrintedForms.OfNothing(null) returns false"),
        new("OfPerhapsLevel", null, "PrintedForms.OfPerhapsLevel((Diesis.Proving.Tests.PrintedLevel)(-1)) returns false"),
        new("OfPair", null, "PrintedForms.OfPair(new Diesis.Proving.Tests.PrintedPair { X = 0, Y = "),
        new("OfTwo", null, "PrintedForms.OfTwo(new System.ValueTuple<int, string> { Item1 = 0, Item2 = "),
        new("OfObject", null, "PrintedForms.OfObject((long)(-1)) returns false"),
        new("OfObjectWithAPair", null, "PrintedForms.OfObjectWithAPair(new Diesis.Proving.Tests.PrintedPair { X = 2, Y = 0 }) returns false"),
        new("OfUnread", null, "PrintedForms.OfUnread(0, default, default, []) returns false"),
        new("OfGauge", null, "PrintedForms.OfGauge(new Diesis.Proving.Tests.PrintedGauge { Value = 0 }) returns false"),
        new("OfPrice", null, "PrintedForms.OfPrice(new Diesis.Proving.Tests.PrintedPrice(0, "),
        new("OfSpot", null, "PrintedForms.OfSpot(new Diesis.Proving.Tests.PrintedSpot { Row = 0, Column = 0 }) returns false"),
        new("OfBox", null, "PrintedForms.OfBox(new Diesis.Proving.Tests.PrintedBox<int>(default, 0)) returns false"),
        new("OfLid", null, "PrintedForms.OfLid(new Diesis.Proving.Tests.PrintedBox<int>.Lid<long> { Inside = 0, Outside = 0 }) returns false"),
        new("OfBytes", null, "PrintedForms.OfBytes([.. System.Linq.Enumerable.Repeat<byte>(0, 8)]) returns false"),
        new("OfNames", null, "PrintedForms.OfNames(new System.Collections.Generic.Dictionary<string, int> { [\"apples\"] = 0 }) returns false"),
        new("OfMany(long)", null, "PrintedForms.OfMany((long)0) returns false"),
        new("OfMany(int[])", null, "PrintedForms.OfMany((int[])[0]) returns false"),
        new("PrintedOrder.IsNotZero", null, "new Diesis.Proving.Tests.PrintedOrder(0).IsNotZero() returns false"),
        new("OfText", null, "PrintedForms.OfText(\"\\\"\\u000a\", (char)97, 0.0, 0m) returns false"),
        new("PrintedGauge.IsNotZero", null, "new Diesis.Proving.Tests.PrintedGauge { Value = 0 }.IsNotZero() returns false"),
        new("PrintedGauge.Inner.IsNotZero", null, "PrintedGauge.Inner.IsNotZero(0) returns false"),
        new("PrintedGauge.op_LogicalNot", null, "!new Diesis.Proving.Tests.PrintedGauge { Value = 0 } returns false"),
        new("PrintedPair.IsNotZero", null, "new Diesis.Proving.Tests.PrintedPair { X = 0, Y = "),
        new("PrintedGauge.Rise", "PrintedGauge.RiseByTwo", "Diesis.Proving.Tests.PrintedGauge self = new Diesis.Proving.Tests.PrintedGauge { Value = ", "Diesis.Proving.Tests.PrintedGauge", "self.RiseByTwo()"),
        new("WriteLow", "WriteLower", "int x = 0; PrintedForms.WriteLow(ref x) leaves -1 in x, but WriteLower leaves -2 in x", "int", "PrintedForms.WriteLower(ref x)"),
        new("WriteLowLevel", "WriteNoLevel", "PrintedForms.WriteLowLevel(out Diesis.Proving.Tests.PrintedLevel level) leaves (Diesis.Proving.Tests.PrintedLevel)(-1) in level, but WriteNoLevel leaves (Diesis.Proving.Tests.PrintedLevel)0 in level", "Diesis.Proving.Tests.PrintedLevel",
            "PrintedForms.WriteNoLevel(out Diesis.Proving.Tests.PrintedLevel level)"),
        new("WriteBoth", "WriteOthers", "long b = 0; PrintedForms.WriteBoth(0, ref b, out short c) gives -3 and leaves -1 in b and leaves -2 in c, but WriteOthers gives -3 and leaves -1 in b and leaves -3 in c", "int long short", "PrintedForms.WriteOthers(0, ref b, out short c)"),
        new("Note", "NoteOther", "System.Collections.Generic.IDictionary<int, int> d = new System.Collections.Generic.Dictionary<int, int>(); PrintedForms.Note(d) leaves new System.Collections.Generic.Dictionary<int, int> { [7] = -1 } in d, but ",
            "System.Collections.Generic.IDictionary<int,int>", "PrintedForms.NoteOther(d)"),
        new("Turn", "TurnNot", "int[] a = [", "int[]", "PrintedForms.TurnNot(a)"),
        new("Less", "More", "PrintedForms.Less(0) gives -1, but More gives 1", "int", "PrintedForms.More(0)"),
        // C# takes another method for the same name and a number without its type, whether the one leaves something out or takes any number of things.
        new("PrintedChoices.OfWide(long)", null, "PrintedChoices.OfWide((long)0) returns false"),
        new("PrintedChoices.OfRest(long)", null, "PrintedChoices.OfRest((long)0) returns false"),
        new("PrintedChoices.OfAnyRest(long)", null, "PrintedChoices.OfAnyRest((long)0) returns false"),
        new("PrintedChoices.OfMore(long, long)", null, "PrintedChoices.OfMore((long)0, (long)0) returns false"),
        new("PrintedChoices.OfFew(long)", null, "PrintedChoices.OfFew(0) returns false"),
        new("PrintedChoices.OfObject(object)", null, "PrintedChoices.OfObject((object)0) returns false"),
        new("PrintedKept.IsNotZero", null, "new Diesis.Proving.Tests.PrintedKept((long)0).IsNotZero() returns false"),
        new("PrintedOne.IsNotZero", null, "new Diesis.Proving.Tests.PrintedOne(0).IsNotZero() returns false"),
        // Here the types do not help.
        new("PrintedChoices.OfFirst(int)", null, "the method PrintedChoices.OfFirst(int) with 0 returns false") { Call = "(bool)typeof(PrintedChoices).GetMethod(\"OfFirst\", [typeof(int)])!.Invoke(null, [0])!" },
        new("PrintedFineScale.Has(int)", null, "the method PrintedFineScale.Has(int) on new Diesis.Proving.Tests.PrintedFineScale { Number = 0 } with 0 returns false") { Call = "((PrintedScale)new PrintedFineScale()).Has(0)" },
        new("PrintedFineScale.Weighs(long)", null, "new Diesis.Proving.Tests.PrintedFineScale { Number = 0 }.Weighs((long)0) returns false"),
        new("PrintedFineScale.Lasts(long)", null, "new Diesis.Proving.Tests.PrintedFineScale { Number = 0 }.Lasts((long)0) returns false"),
        new("PrintedFineScale.Leans", null, "the method PrintedFineScale.Leans(int) on new Diesis.Proving.Tests.PrintedFineScale { Number = 0 } with 0 returns false") { Call = "(bool)typeof(PrintedFineScale).GetMethod(\"Leans\", [typeof(int)])!.Invoke(new PrintedFineScale(), [0])!" },
        new("PrintedFineScale.Fits", null, "new Diesis.Proving.Tests.PrintedFineScale { Number = 0 }.Fits(0) returns false"),
        new("PrintedPoint.Equals(object)", null, "new Diesis.Proving.Tests.PrintedPoint { X = 0 }.Equals((object)"),
        new("PrintedSigns.op_True", null, "the method PrintedSigns.op_True(Diesis.Proving.Tests.PrintedSigns) with new Diesis.Proving.Tests.PrintedSigns { Value = 0, Once = 0 } returns false") { Call = "new PrintedSigns() ? true : false" },
        // C# would take the conversion of an `int`, which has another name.
        new("PrintedSigns.op_Implicit", "PrintedChoices.SignsOf", "(Diesis.Proving.Tests.PrintedSigns)((long)0) gives ", "PrintedSigns", "PrintedChoices.SignsOf(0)"),
        // The variable would hide the class, or a class of .NET in the example.
        new("PrintedChoices.OfItsClass", null, "int PrintedChoices_ = 0; PrintedChoices.OfItsClass(ref PrintedChoices_) returns false"),
        new("PrintedChoices.OfSystem", null, "int System_ = 0; PrintedChoices.OfSystem(ref System_, [.. System.Linq.Enumerable.Repeat<byte>(0, 8)]) returns false"),
        // A cast to the interface would change a copy.
        new("PrintedCounter.Diesis.Proving.Tests.IPrintedCounter.Up", "PrintedChoices.UpByTwo",
            "Diesis.Proving.Tests.PrintedCounter self = new Diesis.Proving.Tests.PrintedCounter { X = 0 }; the method PrintedCounter.Diesis.Proving.Tests.IPrintedCounter.Up() on self itself, and not on a copy of it, gives 1 and leaves ",
            "int PrintedCounter", "PrintedChoices.UpByTwo(ref self)") { Call = "PrintedChoices.UpOn(ref self)" },
        // A method without a result leaves something, and returns nothing.
        new("PrintedChoices.SetFalse", null, "PrintedChoices.SetFalse(out bool ok) leaves false in ok"),
        new("PrintedChoices.Turn", null, "bool flag = true; PrintedChoices.Turn(ref flag) leaves false in flag"),
    ];

    [Fact]
    public void Every_example_that_is_printed_is_CSharp_and_does_what_it_says()
    {
        var code = new StringBuilder("using System;\nusing Diesis.Proving.Tests;\npublic static class Printed\n{\n");
        List<string> wrong = [];
        for (int i = 0; i < Examples.Length; i++)
        {
            (string first, string? second, string example, _, _) = Examples[i];
            (int exit, string text) = Propose(first, second, second is null ? "holds" : "same");
            string said = text.Split('\n').FirstOrDefault(static l => l.StartsWith("  NO: ", StringComparison.Ordinal))?[6..].TrimEnd('\r') ?? text;
            if (exit != CheckExport.ExitRejected || !said.StartsWith(example, StringComparison.Ordinal))
            {
                wrong.Add($"{first}: {said}\n  and not {example}");
                continue;
            }
            code.Append(CultureInfo.InvariantCulture, $"    public static bool Example{i}() {{ {Checked(said, Examples[i])} }}\n");
        }
        code.Append("    static bool Same(object a, object b) => a is System.Collections.IEnumerable x && b is System.Collections.IEnumerable y ? System.Linq.Enumerable.SequenceEqual(System.Linq.Enumerable.Cast<object>(x), System.Linq.Enumerable.Cast<object>(y))\n"
            + "        : PrintedValues.Show(a) == PrintedValues.Show(b);\n}\n");
        Assert.True(wrong.Count == 0, string.Join("\n", wrong));
        Assembly printed = Compiled(code.ToString());
        foreach (MethodInfo one in printed.GetType("Printed")!.GetMethods(BindingFlags.Public | BindingFlags.Static | BindingFlags.DeclaredOnly))
            if (one.Invoke(null, []) is not true) wrong.Add($"{one.Name} does something else in .NET: {Examples[int.Parse(one.Name["Example".Length..], CultureInfo.InvariantCulture)].Text}");
        Assert.True(wrong.Count == 0, string.Join("\n", wrong));
    }

    /// <summary>The example as the body of a method that says whether .NET does what the text says. Both methods run, each on variables of its own.</summary>
    private static string Checked(string said, Example example)
    {
        Match parts = Said().Match(said);
        Assert.True(parts.Success, said);
        string before = parts.Groups["before"].Value, call = parts.Groups["call"].Value, all = parts.Groups["ends"].Value;
        Assert.Equal(example.Call is not null, call.StartsWith("the ", StringComparison.Ordinal));
        call = example.Call ?? call;
        if (all == "returns false") return $"{before}return !({call});";
        string[] ends = all.Split(", but ");
        Assert.Equal(example.Other.Length == 0 ? 1 : 2, ends.Length);
        if (ends.Length == 1) return $"{before}{call}; return {(Ends().Match(all).Groups["value"].Value == "false" ? "!" : "")}{Ends().Match(all).Groups["name"].Value};";
        string[] types = example.Gives.Split(' ');
        return $"return {Run(call, ends[0])} && {Run(example.Other, ends[1][(ends[1].IndexOf(' ') + 1)..])};";

        string Run(string call, string ends)
        {
            (string Value, string Name)[] what = [.. Ends().Matches(ends).Select(static m => (m.Groups["value"].Value, m.Groups["name"].Value))];
            Assert.Equal(types.Length, what.Length);
            return $"((Func<bool>)(() => {{ {before}{(what[0].Name.Length == 0 ? $"{types[0]} given = {call}; " : $"{call}; ")}return {string.Join(" && ", what.Select((w, i) => $"Same({(w.Name.Length == 0 ? "given" : w.Name)}, ({types[i]})({w.Value}))"))}; }}))()";
        }
    }

    [GeneratedRegex(@"^(?<before>[^(].*?; )?(?<call>.+?) (?<ends>returns false|(gives|leaves) .+)$")]
    private static partial Regex Said();

    [GeneratedRegex(@"(gives (?<value>.+?)|leaves (?<value>.+?) in (?<name>@?\w+))(?= and |$)")]
    private static partial Regex Ends();

    /// <summary>One method or two, the kind of the claim, and the sentence.</summary>
    /// <param name="First">The method.</param>
    /// <param name="Second">The other one.</param>
    /// <param name="Kind">What follows <c>--claim</c>, if anything does.</param>
    /// <param name="Says">The sentence.</param>
    /// <param name="Left">The variables that are only written. The sentence does not say their types.</param>
    public sealed record Sentence(string First, string? Second, string? Kind, string Says, string Left = "")
    {
        /// <summary>The call of the first method in C# where the sentence has it in words.</summary>
        public string? One { get; init; }

        /// <summary>The same for the second method.</summary>
        public string? Two { get; init; }

        /// <summary>What follows <c>--given</c>.</summary>
        public string? Given { get; init; }
    }

    public static readonly Sentence[] Sentences =
    [
        new("OfRef", null, "holds", "For every int x: PrintedForms.OfRef(ref x) returns true."),
        new("OfKeyword", null, "holds", "For every int @for, int[] @params: PrintedForms.OfKeyword(@for, @params) returns true."),
        new("PrintedGauge.IsNotZero", null, "holds", "For every Diesis.Proving.Tests.PrintedGauge self: self.IsNotZero() returns true."),
        new("PrintedGauge.op_LogicalNot", null, "holds", "For every Diesis.Proving.Tests.PrintedGauge gauge: !gauge returns true."),
        new("LessOfRef", "LessOfRef", "same", "For every int x: PrintedForms.LessOfRef(ref x) gives the same as PrintedForms.LessOfRef(ref x), or throws the same exception."),
        new("Less", "LessOfIn", null, "For every int x: PrintedForms.Less(x) gives the same as PrintedForms.LessOfIn(in x), or throws the same exception."),
        new("PrintedPair.Sum", "SumOf", null, "For every Diesis.Proving.Tests.PrintedPair self: self.Sum() gives the same as PrintedForms.SumOf(self), or throws the same exception."),
        new("SumOf", "PrintedPair.Sum", null, "For every Diesis.Proving.Tests.PrintedPair pair: PrintedForms.SumOf(pair) gives the same as pair.Sum(), or throws the same exception."),
        new("PrintedPair.Next", "NextOfRef", null, "For every Diesis.Proving.Tests.PrintedPair self: self.Next() gives the same as PrintedForms.NextOfRef(ref self), or throws the same exception. What they leave in self is the same, too."),
        new("MoreToOut", "MoreToOut", "same", "For every int x: PrintedForms.MoreToOut(x, out y) gives the same as PrintedForms.MoreToOut(x, out y), or throws the same exception. What they leave in y is the same, too.", "int y"),
        new("WriteThenRead", "WriteThenRead", "same", "For every int x, int y: PrintedForms.WriteThenRead(x, ref y) gives the same as PrintedForms.WriteThenRead(x, ref y), or throws the same exception. What they leave in y is the same, too."),
        new("WriteThenReadIn", "WriteThenReadIn", "same", "For every int x, int y, where x and y are different places: PrintedForms.WriteThenReadIn(in x, ref y) gives the same as PrintedForms.WriteThenReadIn(in x, ref y), or throws the same exception. What they leave in y is the same, too."),
        new("PrintedPair.op_Addition", "PrintedPair.op_Addition", "same", "For every Diesis.Proving.Tests.PrintedPair a, Diesis.Proving.Tests.PrintedPair b: unchecked(a + b) gives the same as unchecked(a + b), or throws the same exception."),
        new("PrintedPair.op_CheckedAddition", "PrintedPair.op_CheckedAddition", "same", "For every Diesis.Proving.Tests.PrintedPair a, Diesis.Proving.Tests.PrintedPair b: checked(a + b) gives the same as checked(a + b), or throws the same exception."),
        new("PrintedPair.op_Explicit", "PrintedPair.op_Explicit", "same", "For every Diesis.Proving.Tests.PrintedPair pair: (int)pair gives the same as (int)pair, or throws the same exception."),
        new("PrintedGauge.get_Item", "PrintedGauge.get_Item", "same", "For every Diesis.Proving.Tests.PrintedGauge self, int at: self[at] gives the same as self[at], or throws the same exception."),
        new("PrintedGauge.get_Value", "PrintedGauge.get_Value", "same", "For every Diesis.Proving.Tests.PrintedGauge self: self.Value gives the same as self.Value, or throws the same exception."),
        new("More", "Less", "back", "For every int x: PrintedForms.Less(PrintedForms.More(x)) gives x back."),
        new("MoreOfRef", "LessOfIn", "back", "For every int x: PrintedForms.LessOfIn(in result) gives x back, where result is what PrintedForms.MoreOfRef(ref x) gives."),
        new("ToArray", "FirstOf", "back", "For every int x: PrintedForms.FirstOf(PrintedForms.ToArray(x)) gives x back."),
        // A variable of the one class has the name of the other, and the input has the name of the result.
        new("PrintedChoices.LessThan", "LessOfRef", null, "For every int PrintedForms_: PrintedChoices.LessThan(ref PrintedForms_) gives the same as PrintedForms.LessOfRef(ref PrintedForms_), or throws the same exception."),
        new("PrintedChoices.MoreThan", "LessOfIn", "back", "For every int result: PrintedForms.LessOfIn(in result_) gives result back, where result_ is what PrintedChoices.MoreThan(ref result) gives."),
        // Nothing is listed here, and the condition stands there all the same.
        new("PrintedChoices.OneAndTwo", "PrintedChoices.TwoAndOne", null, "Where x and y are different places: PrintedChoices.OneAndTwo(out x, out y) gives the same as PrintedChoices.TwoAndOne(out x, out y), or throws the same exception. What they leave in x and y is the same, too.", "int x, int y"),
        new("PrintedChoices.Zero(int&)", "PrintedChoices.NoNumber", null, "The method PrintedChoices.Zero(out int) with out x gives the same as PrintedChoices.NoNumber(out x), or throws the same exception. What they leave in x is the same, too.", "int x") { One = "PrintedChoices.Zero(out x)" },
        // The object has the name of a parameter, and a condition is about that one which has to be another place.
        new("PrintedSwap.Read", "PrintedSwap.Copy", null, "For every Diesis.Proving.Tests.PrintedSwap self_, int self, int y, where self and y are different places: self_.Read(in self, ref y) gives the same as self_.Copy(self, ref y), or throws the same exception."),
        new("PrintedSwap.WriteFirst", "PrintedSwap.ReadFirst", null, "For every Diesis.Proving.Tests.PrintedSwap self_, int self, int y, where self and y are different places: self_.WriteFirst(ref self, ref y) gives the same as self_.ReadFirst(ref self, ref y), or throws the same exception. What they leave in self is the same, too."),
        new("PrintedSum.AfterAll", "PrintedSum.BeforeAll", null, "For every Diesis.Proving.Tests.PrintedSum self_, Diesis.Proving.Tests.PrintedSum self, Diesis.Proving.Tests.PrintedSum other, where self_ and self are different places, and self and other are different places: self_.AfterAll(ref self, ref other) gives the same as self_.BeforeAll(ref self, ref other), or throws the same exception. What they leave in self is the same, too."),
        // C# would call the method on a copy of the struct.
        new("PrintedCounter.Diesis.Proving.Tests.IPrintedCounter.Up", "PrintedChoices.Up", null, "For every Diesis.Proving.Tests.PrintedCounter self: the method PrintedCounter.Diesis.Proving.Tests.IPrintedCounter.Up() on self itself, and not on a copy of it, gives the same as PrintedChoices.Up(ref self), or throws the same exception. What they leave in self is the same, too.")
            { One = "PrintedChoices.UpOn(ref self)" },
        new("PrintedCounter.Diesis.Proving.Tests.IPrintedCounter.get_Now", "PrintedChoices.XOf", null, "For every Diesis.Proving.Tests.PrintedCounter self: ((Diesis.Proving.Tests.IPrintedCounter)self).Now gives the same as PrintedChoices.XOf(self), or throws the same exception."),
        // C# takes the other method when it is given the result of a call.
        new("PrintedChoices.Id", "PrintedChoices.Decode(int&)", "back", "For every int x: PrintedChoices.Decode(in result) gives x back, where result is what PrintedChoices.Id(x) gives."),
        new("PrintedChoices.ToArray", "PrintedChoices.FirstOf(System.Collections.Generic.List<int>)", "back", "For every int x: the method PrintedChoices.FirstOf(System.Collections.Generic.List<int>) with result gives x back, where result is what PrintedChoices.ToArray(x) gives. PrintedChoices.FirstOf(System.Collections.Generic.List<int>) takes that as System.Collections.Generic.List<int> with the same content.")
            { Two = "PrintedChoices.FirstOf(new System.Collections.Generic.List<int>(result))" },
        new("PrintedChoices.Count", "PrintedChoices.CountOf(System.ReadOnlySpan<int>)", null, "For every int[] a: PrintedChoices.Count(a) gives the same as the method PrintedChoices.CountOf(System.ReadOnlySpan<int>) with a, or throws the same exception. PrintedChoices.CountOf(System.ReadOnlySpan<int>) takes a as System.ReadOnlySpan<int> with the same content.")
            { Two = "PrintedChoices.CountOf((ReadOnlySpan<int>)a)" },
        // A conversion to a type competes with the others to it, and an operator with that of the other operand.
        new("PrintedSigns.op_Implicit", "PrintedSigns.op_Implicit", "same", "For every long value: (Diesis.Proving.Tests.PrintedSigns)value gives the same as (Diesis.Proving.Tests.PrintedSigns)value, or throws the same exception."),
        new("PrintedSlip.op_Subtraction", "PrintedSlip.op_Subtraction", "same", "For every Diesis.Proving.Tests.PrintedSigns a, Diesis.Proving.Tests.PrintedSlip b: a - b gives the same as a - b, or throws the same exception."),
        new("PrintedSlip.op_Addition", "PrintedSlip.op_Subtraction", "same", "For every Diesis.Proving.Tests.PrintedSigns a, Diesis.Proving.Tests.PrintedSlip b: the method PrintedSlip.op_Addition(Diesis.Proving.Tests.PrintedSigns, Diesis.Proving.Tests.PrintedSlip) with a and b gives the same as a - b, or throws the same exception.")
            { One = "(int)typeof(PrintedSlip).GetMethod(\"op_Addition\")!.Invoke(null, [a, b])!" },
        // A member that is written with `init` is written for a new object only, and one that is required has to be written again.
        new("PrintedSigns.set_Once", "PrintedSigns.set_Once", "same", "For every Diesis.Proving.Tests.PrintedSigns self, int value: the method PrintedSigns.set_Once(int) on self with value gives the same as the method PrintedSigns.set_Once(int) on self with value, or throws the same exception. What they leave in self is the same, too.")
            { One = "typeof(PrintedSigns).GetMethod(\"set_Once\")!.Invoke(self, [value])", Two = "typeof(PrintedSigns).GetMethod(\"set_Once\")!.Invoke(self, [value])" },
        // A name of C# that looks like a number.
        new("PrintedChoices.From", "PrintedChoices.After", null, "For every int _1 with _1 == 0: PrintedChoices.From(_1) gives the same as PrintedChoices.After(_1), or throws the same exception.") { Given = "_1 == 0" },
        new("PrintedChoices.OfTwins", null, "holds", "For every int x, int _x with _x == 0: PrintedChoices.OfTwins(x, _x) returns true.") { Given = "@_x == 0" },
        // C# has the letter as it is, also where the sentence begins with it. What we call something has the name of no type.
        new("printedMini.Ok", null, "holds", "printedMini.Ok() returns true."),
        new("printedMini.Flag", null, "holds", "printedMini.Flag(out value) leaves true in value.", "bool value"),
        new("printedMini.Flag", "printedMini.Flag", "same", "printedMini.Flag(out value) gives the same as printedMini.Flag(out value), or throws the same exception. What they leave in value is the same, too.", "bool value"),
        new("PrintedChoices.Id", "result.Read", "back", "For every int x: result.Read(in result_) gives x back, where result_ is what PrintedChoices.Id(x) gives."),
        new("PrintedGauge.After", "PrintedGauge.After", "same", "For every Diesis.Proving.Tests.PrintedGauge self_, Diesis.Proving.Tests.self other: self_.After(other) gives the same as self_.After(other), or throws the same exception."),
        // What a method leaves is no result.
        new("PrintedChoices.SetTrue", null, "holds", "PrintedChoices.SetTrue(out ok) leaves true in ok.", "bool ok"),
    ];

    /// <summary>
    /// Each sentence is run. Both methods get variables with the same values, and end in the same way. And then two variables of one type are given as one, wherever a method takes places: when the two methods do not end in the same way then, the
    /// sentence has to say that it is about different places.
    /// </summary>
    [Fact]
    public void Every_sentence_that_is_printed_is_true_of_what_its_calls_do()
    {
        var code = new StringBuilder("using System;\nusing Diesis.Proving.Tests;\npublic static class Printed\n{\n");
        List<string> wrong = [];
        List<(string Name, bool IsTrue, string? OnePlace, string Says)> runs = [];
        for (int i = 0; i < Sentences.Length; i++)
        {
            Sentence sentence = Sentences[i];
            (int exit, string text) = Propose(sentence.First, sentence.Second, sentence.Kind, sentence.Given);
            string said = text.Split('\n')[0].TrimEnd('\r');
            if (said != sentence.Says)
            {
                wrong.Add($"{sentence.First}: {said}\n  and not {sentence.Says}");
                continue;
            }
            Match parts = ReadSentence().Match(said);
            Assert.True(parts.Success, said);
            // A way back begins with the second method.
            bool isBack = said.Contains(" back", StringComparison.Ordinal);
            string one = Call("one", isBack ? sentence.Two : sentence.One), two = Call("two", sentence.Two), result = Call("result", sentence.One), limits = parts.Groups["limits"].Value.Replace(" and ", " && ", StringComparison.Ordinal);
            string[] inputs = parts.Groups["given"].Value.Split(", ", StringSplitOptions.RemoveEmptyEntries), variables = [.. inputs, .. sentence.Left.Split(", ", StringSplitOptions.RemoveEmptyEntries)];
            // A claim with an example against it is a sentence, too, and nothing that is true.
            bool isTrue = exit == CheckExport.ExitAccepted;
            Add("", null);
            foreach ((string First, string Second) pair in variables.SelectMany((v, n) => variables[(n + 1)..].Where(w => TypeIn(w) == TypeIn(v)).Select(w => (NameIn(v), NameIn(w)))).Where(p => IsPlace(p.Item1) && IsPlace(p.Item2)))
                Add($"_{pair.First}_{pair.Second}", pair);

            string Call(string group, string? instead)
            {
                string call = parts.Groups[group].Value;
                Assert.True(instead is null || call.Length == 0 || call.StartsWith("the ", StringComparison.OrdinalIgnoreCase), said);
                return call.StartsWith("the ", StringComparison.OrdinalIgnoreCase) ? instead ?? throw new InvalidOperationException($"no C# for: {call}") : call;
            }

            // A struct is a place when a method is called on it.
            bool IsPlace(string name) => Regex.IsMatch($"{one} {two}", $@"\b(ref|out|in) {name}\b") || (Regex.IsMatch($"{one} {two}", $@"\b{name}\.") && variables.Any(v => v == $"{typeof(PrintedSum).FullName} {name}"));

            void Add(string end, (string First, string Second)? onePlace)
            {
                string name = $"Sentence{i}{end}";
                runs.Add((name, isTrue, onePlace is var (a, b) ? $"{a} and {b} are different places" : null, said));
                code.Append(CultureInfo.InvariantCulture, $"    public static string {name}(int round, bool isSecond)\n    {{\n");
                for (int n = 0; n < variables.Length; n++) code.Append(CultureInfo.InvariantCulture, $"        {TypeIn(variables[n])} {NameIn(variables[n])} = {(n < inputs.Length ? $"PrintedValues.Of<{TypeIn(variables[n])}>(round, {n})" : "default")};\n");
                if (limits.Length > 0) code.Append(CultureInfo.InvariantCulture, $"        if (!({limits})) return \"nothing is said\";\n");
                if (isBack) code.Append(CultureInfo.InvariantCulture, $"        string before = PrintedValues.Show({NameIn(inputs[0])});\n        if (isSecond) return \"gives \" + before;\n{(result.Length > 0 ? $"        var {parts.Groups["named"].Value} = {result};\n" : "")}        return PrintedValues.Ran(() => {one});\n    }}\n");
                else if (two.Length == 0) code.Append(CultureInfo.InvariantCulture, $"        if (isSecond) return \"{(sentence.Left.Length > 0 ? "returns True" : "gives True")}\";\n        return PrintedValues.Ran(() => {one}){(sentence.Left.Length > 0 ? $" + \" \" + {NameIn(sentence.Left)}" : "")};\n    }}\n");
                else
                    code.Append(CultureInfo.InvariantCulture, $"        try\n        {{\n            string ends = isSecond ? PrintedValues.Ran(() => {InOnePlace(two)}) : PrintedValues.Ran(() => {InOnePlace(one)});\n")
                        .Append(CultureInfo.InvariantCulture, $"            return ends{string.Concat(variables.Select(v => $" + \", {NameIn(v)}: \" + PrintedValues.Show({NameIn(v)})"))};\n        }}\n        catch (Exception problem)\n        {{\n            return problem.GetType().FullName!;\n        }}\n    }}\n");

                string InOnePlace(string call) => onePlace is var (first, second) ? Regex.Replace(call, $@"\b{second}\b", first) : call;
            }
        }
        Assert.True(wrong.Count == 0, string.Join("\n", wrong));
        Type printed = Compiled(code.Append("}\n").ToString()).GetType("Printed")!;
        int onePlaces = 0;
        foreach ((string name, bool isTrue, string? condition, string says) in runs)
        {
            string[] different = [.. Enumerable.Range(0, 7).Select(round => (One: End(round, false), Two: End(round, true))).Where(static e => e.One != e.Two).Select(static e => $"{e.One} and {e.Two}")];
            if (condition is null && isTrue && different.Length > 0) wrong.Add($"{says}\n  In .NET: {different[0]}");
            if (condition is not null && different.Length > 0 && !says.Contains(condition, StringComparison.Ordinal)) wrong.Add($"{says}\n  In .NET with one place for both: {different[0]}");
            if (condition is not null && different.Length > 0) onePlaces++;

            string End(int round, bool isSecond) => (string)printed.GetMethod(name)!.Invoke(null, [round, isSecond])!;
        }
        Assert.True(wrong.Count == 0, string.Join("\n", wrong));
        // The places that are one do show here.
        Assert.Equal(5, onePlaces);
    }

    private static string TypeIn(string variable) => variable[..variable.LastIndexOf(' ')];

    private static string NameIn(string variable) => variable[(variable.LastIndexOf(' ') + 1)..];

    [GeneratedRegex(@"^((For every (?<given>.+?)( with (?<limits>.+?))?(, where (?<where>.+?))?|Where (?<where>.+?)): )?(?<one>.+?) (returns true|leaves true in \w+|gives the same as (?<two>.+?), or throws the same exception|gives \w+ back(, where (?<named>\w+) is what (?<result>.+?) gives)?)\.( |$)")]
    private static partial Regex ReadSentence();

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
    [InlineData("ToList", "FirstOf", "the method PrintedForms.FirstOf(int[]) with result gives x back, where result is what PrintedForms.ToList(x) gives. PrintedForms.FirstOf takes that as int[] with the same content.")]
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
        // There is a second one for `checked`, and a program can have that one as its usual one.
        Assert.Equal($"unchecked({text})", CallText.Of(plus, [operand, "c"]));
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

    /// <summary>In the theorem the object is called <c>self</c>, and a parameter can have that name.</summary>
    [Fact]
    public void A_theorem_has_one_name_for_each_place()
    {
        (int exit, string text) = Propose("PrintedSum.AfterAll", "PrintedSum.BeforeAll");
        Assert.Equal(CheckExport.ExitAccepted, exit);
        Assert.Contains("DifferentPlaces \"self_\" \"self\"", text, StringComparison.Ordinal);
        Assert.Contains("DifferentPlaces \"self\" \"other\"", text, StringComparison.Ordinal);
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
    [InlineData("PrintedUnsigned.IsNotTheLast", "NO: (a Diesis.Proving.Tests.PrintedUnsigned with _number = 4294967295).IsNotTheLast() returns false")]
    [InlineData("PrintedChoices.OfEither", "NO: PrintedChoices.OfEither(a Diesis.Proving.Tests.PrintedEither<int> with _content = 0) returns false")]
    [InlineData("PrintedChild.IsNotZero", "NO: (a Diesis.Proving.Tests.PrintedChild with X of Diesis.Proving.Tests.PrintedParent = 0 and X of Diesis.Proving.Tests.PrintedChild = 0).IsNotZero() returns false")]
    [InlineData("PrintedOtherChild.IsNotZero", "NO: (a Diesis.Proving.Tests.PrintedOtherChild with X = 0).IsNotZero() returns false")]
    [InlineData("PrintedMistake.IsNotZero", "NO: (a Diesis.Proving.Tests.PrintedMistake with Other = 0 and X = 0).IsNotZero() returns false")]
    public void An_object_that_nobody_can_make_with_these_fields_is_told_by_them(string method, string says)
        => Assert.Contains(says, Propose(method, null).Text, StringComparison.Ordinal);

    [Theory]
    [InlineData("0 < for && for < 1_00", "For every int @for, int[] @params with 0 < @for and @for < 100: ")]
    [InlineData("@for == 1 && params.Length == 1", "For every int @for, int[] @params with @for == 1 and @params.Length == 1: ")]
    public void A_limit_can_have_the_name_of_CSharp(string given, string says)
        => Assert.StartsWith(says, ProposeTests.Propose(Full("OfKeyword"), "--given", given).Text, StringComparison.Ordinal);

    [Fact]
    public void A_limit_has_the_length_as_the_type_has_it()
        => Assert.StartsWith("For every System.Collections.Generic.List<int> a with a.Count == 1: PrintedChoices.OfList(a) returns true.", ProposeTests.Propose(Full("PrintedChoices.OfList"), "--given", "a.Count == 1").Text, StringComparison.Ordinal);

    /// <summary>What an old test asks is told as C# only where the call in it can be told. And so is what it did in an example.</summary>
    [Theory]
    [InlineData("AsksByTypes", "For every int x with 1 <= x and x < 9: PrintedChoices.OfWide((long)x)  (the condition in AsksByTypes).")]
    [InlineData("AsksOfAPlace", "For every int x with 1 <= x and x < 9: PrintedForms.LessOfIn(x) == PrintedForms.Less(x)  (the condition in AsksOfAPlace).")]
    [InlineData("AsksOfAnyType", "For every int x with 1 <= x and x < 9: PrintedChoices.Given<int>(x) == (PrintedForms.Less(x) + 1)  (the condition in AsksOfAnyType).")]
    [InlineData("AsksOfAnyTypeOrANumber", "For every int x with 1 <= x and x < 9: the condition in AsksOfAnyTypeOrANumber is true.")]
    [InlineData("AsksOfAVariable", "For every int x with 1 <= x and x < 9: the condition in AsksOfAVariable is true.")]
    [InlineData("Fills", "  NO: Fills fails in round 2, after these calls: new PrintedJar(); the method PrintedJar.Put(long) on jar with 0; the method PrintedJar.Put(long) on jar with 0")]
    public void An_old_test_is_told_with_the_methods_that_it_calls(string test, string says)
        => Assert.Contains(says, ProposeTests.Propose(Full("PrintedOld." + test)).Text, StringComparison.Ordinal);

    /// <summary>A cast takes the next operand only, and <c>(bool)x == 0</c> is no C#. The text is compiled here, and says the same as the condition.</summary>
    [Theory]
    [InlineData("IsZero", "PrintedChoices.OfTruth((bool)(x == 0))")]
    [InlineData("IsLess", "PrintedChoices.OfTruth((bool)(x < 0))")]
    [InlineData("IsOther", "PrintedChoices.OfTruth((bool)(x != 0))")]
    [InlineData("IsAfterThree", "PrintedChoices.OfTruth((bool)(PrintedForms.Less(x) == 3))")]
    [InlineData("IsEither", "PrintedChoices.OfTruth((bool)(x < 0 || x == 3))")]
    public void A_cast_is_about_all_that_is_given(string name, string condition)
    {
        Assert.Equal($"For every int x: {condition}  (the condition in {name}).", ProposeTests.Propose(Full("PrintedConditions." + name)).Text.Split('\n')[0].TrimEnd('\r'));
        var printed = Compiled($"using Diesis.Proving.Tests;\npublic static class Printed\n{{\n    public static bool Is(int x) => {condition};\n}}\n").GetType("Printed")!.GetMethod("Is")!.CreateDelegate<Func<int, bool>>();
        var compiled = (Func<int, bool>)typeof(PrintedConditions).GetMethod(name)!.Invoke(null, null)!;
        Assert.All([int.MinValue, -1, 0, 1, 3, 4, int.MaxValue], x => Assert.Equal(compiled(x), printed(x)));
    }

    /// <summary>Each variable that the text gives for a parameter of another type is read by the compiler here. What it refuses may not be given.</summary>
    [Fact]
    public void A_variable_is_given_for_another_type_only_where_CSharp_makes_the_one_into_the_other()
    {
        string here = typeof(PrintedForms).Assembly.Location;
        using CodeLibrary library = CodeLibrary.Beside(here);
        CilType[] types = [.. MethodAt(library.Open(here), "PrintedKinds.Take").Parameters.Select(static p => p.Type)];
        (CilType From, CilType To)[] given = [.. types.SelectMany(a => types.Where(b => MethodClaim.Becomes(a, b, Choice.ByName)).Select(b => (a, b)))];
        Compiled($"public static class Given\n{{\n{string.Concat(given.Select(static (p, i) => $"    static void Take{i}({CodeText.TypeOf(p.To)} x) {{ }}\n    static void Give{i}({CodeText.TypeOf(p.From)} x) => Take{i}(x);\n"))}}}\n");
        // Where C# goes by the types, nothing is given for another one.
        Assert.Equal((types.Length, types.Length + 17), (types.Sum(a => types.Count(b => MethodClaim.Becomes(a, b, Choice.ByTypes))), given.Length));
    }

    /// <summary>A theorem has names of its own. Where one of them is that of another parameter in C#, nobody knows which of the two is meant.</summary>
    [Theory]
    [InlineData("_x == 0", CheckExport.ExitRefused, "\"_x\" is the input _x, and also the name that the theorem has for the input x. Write @_x for the one and @x for the other.")]
    [InlineData("@_x == 0", CheckExport.ExitAccepted, "For every int x, int _x with _x == 0: PrintedChoices.OfTwins(x, _x) returns true.")]
    [InlineData("_x1 == 0", CheckExport.ExitAccepted, "For every int x, int _x with _x == 0: PrintedChoices.OfTwins(x, _x) returns true.")]
    [InlineData("x == 0", CheckExport.ExitRejected, "For every int x, int _x with x == 0: PrintedChoices.OfTwins(x, _x) returns true.")]
    public void A_limit_is_about_the_input_that_its_name_says(string given, int exit, string says)
    {
        (int ended, string text) = Propose("PrintedChoices.OfTwins", null, null, given);
        Assert.Equal((exit, says), (ended, text.Split('\n')[0].TrimEnd('\r')));
    }

    /// <summary>The name of a parameter can be another one in the sentence, as it would hide a type there. The one in C# is good as before, and an <c>@</c> does not change it.</summary>
    [Theory]
    [InlineData("OfSystem", "System == 1", "For every int System_, byte[] bytes with System_ == 1: PrintedChoices.OfSystem(ref System_, bytes) returns true.")]
    [InlineData("OfSystem", "@System == 1", "For every int System_, byte[] bytes with System_ == 1: PrintedChoices.OfSystem(ref System_, bytes) returns true.")]
    [InlineData("OfSystem", "@System_ == 1", "For every int System_, byte[] bytes with System_ == 1: PrintedChoices.OfSystem(ref System_, bytes) returns true.")]
    [InlineData("OfTwoSystems", "@System == 0", "For every int System__, int System_ with System__ == 0: PrintedChoices.OfTwoSystems(System__, System_) returns true.")]
    [InlineData("OfTwoSystems", "@System_ == 1", "For every int System__, int System_ with System_ == 1: PrintedChoices.OfTwoSystems(System__, System_) returns true.")]
    [InlineData("OfUnreadSystem", "System == 1 && x == 0", "For every int System_, int x with System_ == 1 and x == 0: PrintedChoices.OfUnreadSystem(System_, x) returns true.")]
    [InlineData("OfUnreadSystem", "@System == 1 && x == 0", "For every int System_, int x with System_ == 1 and x == 0: PrintedChoices.OfUnreadSystem(System_, x) returns true.")]
    public void A_limit_can_have_the_name_that_a_sentence_has_not(string method, string given, string says)
    {
        (int ended, string text) = Propose("PrintedChoices." + method, null, null, given);
        Assert.Equal((CheckExport.ExitAccepted, says), (ended, text.Split('\n')[0].TrimEnd('\r')));
    }

    [Fact]
    public void A_name_that_looks_like_a_number_is_none()
    {
        (int exit, string text) = Propose("PrintedChoices.OfDigits", null, null, "_1 == 0");
        Assert.Equal(CheckExport.ExitRejected, exit);
        Assert.Contains("NO: PrintedChoices.OfDigits(0) returns false", text, StringComparison.Ordinal);
    }

    /// <summary>A dictionary has no first elements, neither as an input nor as a result.</summary>
    [Theory]
    [InlineData("PrintedChoices.Table")]
    [InlineData("PrintedChoices.OfTable")]
    public void Nothing_is_said_of_the_first_part_of_a_dictionary(string method)
    {
        (int exit, string text) = Propose(method, null, "first-part");
        Assert.Equal(CheckExport.ExitRefused, exit);
        Assert.Contains("the first part of an input or output that is no array and no list", text, StringComparison.Ordinal);
    }

    [Theory]
    [InlineData("PrintedChoices.Same", CheckExport.ExitAccepted, "For every int[] a: what PrintedChoices.Same(a) gives for the first n elements is how its result for the whole input begins, unless one of the two calls throws.", "")]
    [InlineData("PrintedChoices.CountInFirst", CheckExport.ExitRejected, "For every int[] a: what PrintedChoices.CountInFirst(a) leaves in a for the first n elements is how what it leaves there for the whole input begins, unless one of the two calls throws.",
        "NO: int[] a = [0, 0]; PrintedChoices.CountInFirst(a) leaves 1 at [0] of a when only the first 1 of the input are there, and 2 with the whole input")]
    public void A_method_without_a_result_leaves_its_first_part(string method, int exit, string says, string example)
    {
        (int ended, string text) = Propose(method, null, "first-part");
        Assert.Equal((exit, says), (ended, text.Split('\n')[0].TrimEnd('\r')));
        Assert.Contains(example, text, StringComparison.Ordinal);
    }

    /// <summary>What C# has no call for, or could take for another one. Each stands here with what is written for it.</summary>
    [Theory]
    [InlineData("PrintedChoices.SetOne", null)]
    [InlineData("PrintedChoices.WithAnother", "PrintedChoices.WithAnother(a)")]
    [InlineData("PrintedChoices.<WithAnother>g__Another|", null)]
    [InlineData("PrintedChoices.OfFirst(int)", null)]
    [InlineData("PrintedChoices.OfFirst(long)", null)]
    [InlineData("PrintedChoices.Given", null)]
    [InlineData("PrintedEither`1.get_Content", null)]
    [InlineData("PrintedShelf.get_Item(int)", null)]
    [InlineData("PrintedShelf.Diesis.Proving.Tests.IPrintedShelf.Has(int)", null)]
    [InlineData("PrintedShelf.Diesis.Proving.Tests.IPrintedShelf.Keeps(int)", "((Diesis.Proving.Tests.IPrintedShelf)a).Keeps(b)")]
    [InlineData("PrintedShelf.Diesis.Proving.Tests.IPrintedKind.IsNotZero(int)", null)]
    [InlineData("PrintedIdea.new", null)]
    [InlineData("PrintedDuty.new", null)]
    [InlineData("PrintedFulfilledDuty.new", "new PrintedFulfilledDuty(b)")]
    [InlineData("PrintedLast.Finalize", null)]
    [InlineData("PrintedSigns.add_Changed", null)]
    [InlineData("PrintedSigns.set_Once", null)]
    [InlineData("PrintedSigns.set_Value", "a.Value = b")]
    [InlineData("PrintedSigns.op_Increment", null)]
    [InlineData("PrintedSigns.op_Addition", null)]
    [InlineData("PrintedSlip.op_Addition", null)]
    [InlineData("PrintedSlip.op_Subtraction", "a - b")]
    [InlineData("IPrintedKind.IsNotZero", null)]
    [InlineData("PrintedShortCounter.Diesis.Proving.Tests.IPrintedCounter.Up", null)]
    [InlineData("PrintedCounter.Diesis.Proving.Tests.IPrintedCounter.Up", "((Diesis.Proving.Tests.IPrintedCounter)a).Up()")]
    [InlineData("PrintedOfThisFile.", null)]
    public void A_call_is_CSharp_only_when_CSharp_has_one_for_this_method(string method, string? call)
    {
        string here = typeof(PrintedForms).Assembly.Location;
        using CodeLibrary library = CodeLibrary.Beside(here);
        CilMethod only = MethodAt(library.Open(here), method);
        string[] given = [.. "abc"[..only.Parameters.Count].Select(char.ToString)];
        Assert.Equal(call, CallText.Of(only, given, changesObject: false));
        Assert.StartsWith("the ", CallText.InWords(only, given), StringComparison.Ordinal);
    }
}

/// <summary>Another file has no name for this one.</summary>
file static class PrintedOfThisFile
{
    public static int Of(int x) => x;
}
