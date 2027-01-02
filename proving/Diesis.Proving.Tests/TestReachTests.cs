// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Reflection.Metadata;
using System.Text;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>Which classes of tests can reach a place in compiled code. Each change is made in the bytes of the file, and the classes with another hash afterwards are those that would run again.</summary>
public sealed class TestReachTests
{
    internal const string Space = "Diesis.Samples.OldTests.Reached.";

    internal static readonly string Tests = CompiledCodeSupport.OldTests(true);

    private static readonly Lazy<Dictionary<string, ReachedClass>> s_before = new(static () => Classes(File.ReadAllBytes(Tests)));

    private static Dictionary<string, ReachedClass> Classes(byte[] tests, params string[] others)
    {
        string file = Path.GetTempFileName();
        try
        {
            File.WriteAllBytes(file, tests);
            using var reach = new TestReach(file, others);
            return reach.Classes().Where(static c => c.Name.StartsWith(Space, StringComparison.Ordinal)).ToDictionary(static c => c.Name[Space.Length..]);
        }
        finally
        {
            File.Delete(file);
        }
    }

    internal static byte[] Changed(byte[] file, byte[] from, byte[] to)
    {
        int at = file.AsSpan().IndexOf(from);
        Assert.True(at >= 0, "It is not in the file.");
        Assert.True(file.AsSpan(at + 1).IndexOf(from) < 0, "It is in the file more than once.");
        byte[] changed = [.. file];
        to.CopyTo(changed, at);
        return changed;
    }

    private static string[] RunAgain(Dictionary<string, ReachedClass> after) => [.. after.Where(static c => c.Value.Hash != s_before.Value[c.Key].Hash).Select(static c => c.Key).Order(StringComparer.Ordinal)];

    private static string[] RunAgain(byte[] from, byte[] to) => RunAgain(Classes(Changed(File.ReadAllBytes(Tests), from, to)));

    /// <summary>They look for code by a name, so every change reaches them.</summary>
    private static readonly string[] s_reflecting = ["DelegateByNameTests", "ReflectionTests"];

    [Theory]
    [InlineData(0x51A70001, "Sums", "DirectTests", "InheritedTests", "StaticConstructorTests", "Counted")]
    [InlineData(0x51A70002, "Sums", "Outer", "Outer+InsideTests")]
    [InlineData(0x51A70003, "Sums")]
    [InlineData(0x51A70004, "Square", "InterfaceTests", "AnyObjectTests")]
    [InlineData(0x51A70005, "Square", "AnyObjectTests")]
    [InlineData(0x51A70006, "Circle", "AttributeTests")]
    [InlineData(0x51A70007, "Metre", "UnitTests")]
    [InlineData(0x51A7000A, "Counted", "StaticConstructorTests")]
    [InlineData(0x51A7000D, "NothingTests")]
    [InlineData(0x51A7000E, "FunctionTests")]
    [InlineData(0x51A70010, "FunctionTests")]
    [InlineData(0x51A70012, "IteratorTests")]
    [InlineData(0x51A70013, "AsyncTests")]
    [InlineData(0x51A70014, "AttributeTests")]
    [InlineData(0x51A70015, "MadeByLazy", "LazyTests")]
    [InlineData(0x51A70016, "Animal", "AnimalToUnknownCodeTests", "EitherToUnknownCodeTests")]
    public void A_change_reaches_exactly_the_classes_that_can_run_it(int number, params string[] classes)
        => Assert.Equal(classes.Concat(s_reflecting).Order(StringComparer.Ordinal), RunAgain(BitConverter.GetBytes(number), BitConverter.GetBytes(number ^ 0x01000000)));

    /// <summary>What a framework or .NET runs before any test.</summary>
    [Theory]
    [InlineData(0x51A7000B)]
    [InlineData(0x51A7000C)]
    public void What_runs_for_all_tests_reaches_all_classes(int number)
        => Assert.Equal(s_before.Value.Keys.Order(StringComparer.Ordinal), RunAgain(BitConverter.GetBytes(number), BitConverter.GetBytes(number ^ 0x01000000)));

    /// <summary>The compiler names a table after a hash of its content, but the content counts, and not the name.</summary>
    [Theory]
    [InlineData(0x51A70008, "Tables", "TableTests", "ConstantTableTests")]
    [InlineData(0x51A70009, "Tables", "ConstantTableTests")]
    public void The_numbers_of_a_table_count(int number, params string[] classes)
        => Assert.Equal(classes.Concat(s_reflecting).Order(StringComparer.Ordinal), RunAgain(BitConverter.GetBytes(number), BitConverter.GetBytes(number ^ 0x01000000)));

    [Fact]
    public void A_text_and_the_names_of_an_enum_count()
    {
        Assert.Equal(["DelegateByNameTests", "ReflectionTests", "WordTests"], RunAgain(Encoding.Unicode.GetBytes("marker of a word"), Encoding.Unicode.GetBytes("marker of a work")));
        Assert.Equal(["DelegateByNameTests", "EnumTests", "ReflectionTests", "Weight"], RunAgain(Encoding.UTF8.GetBytes("MarkerOfPounds"), Encoding.UTF8.GetBytes("MarkerOfPound5")));
    }

    /// <summary>No instruction names the parameter of a method or the attribute of a property. What looks at the members of a type sees them, and what is given an object looks at all of them.</summary>
    [Theory]
    [InlineData("markerOfParameter")]
    [InlineData("marker of legs")]
    public void What_only_describes_the_code_counts_for_what_reads_descriptions(string words)
        => Assert.Equal(["Animal", "AnimalToUnknownCodeTests", "DelegateByNameTests", "EitherToUnknownCodeTests", "ReflectionTests"], RunAgain(Encoding.UTF8.GetBytes(words), Encoding.UTF8.GetBytes(words[..^1] + "x")));

    /// <summary>Two equal methods, and two equal types. When their names change places, only the order in the file is another one.</summary>
    [Theory]
    [InlineData("MarkerOfEating", "MarkerOfMoving", "Animal", "AnimalToUnknownCodeTests", "EitherToUnknownCodeTests")]
    [InlineData("MarkerOfOnePlain", "MarkerOfTwoPlain")]
    public void The_order_counts_for_what_goes_through_all(string one, string other, params string[] classes)
    {
        byte[] file = File.ReadAllBytes(Tests), a = Encoding.UTF8.GetBytes(one), b = Encoding.UTF8.GetBytes(other), none = new byte[a.Length];
        Assert.Equal(a.Length, b.Length);
        none.AsSpan().Fill((byte)'~');
        file = Changed(Changed(Changed(file, a, none), b, a), none, b);
        Assert.Equal(classes.Concat(s_reflecting).Order(StringComparer.Ordinal), RunAgain(Classes(file)));
    }

    /// <summary>Each build has a number, which changes with every comment.</summary>
    [Fact]
    public void The_number_of_the_build_does_not_count()
    {
        byte[] number = System.Reflection.Assembly.LoadFrom(Tests).ManifestModule.ModuleVersionId.ToByteArray();
        Assert.Empty(RunAgain(number, Guid.Empty.ToByteArray()));
    }

    /// <summary>The numbers in the names that the compiler makes are not looked at, so nothing may get lost when two functions change places.</summary>
    [Theory]
    [InlineData(0x51A7000E, 0x51A7000F)]
    [InlineData(0x51A70010, 0x51A70011)]
    public void Two_functions_that_change_places_are_a_change(int one, int other)
    {
        byte[] file = File.ReadAllBytes(Tests), a = BitConverter.GetBytes(one), b = BitConverter.GetBytes(other), none = BitConverter.GetBytes(0x51A700FF);
        file = Changed(Changed(Changed(file, a, none), b, a), none, b);
        Assert.Equal(["DelegateByNameTests", "FunctionTests", "ReflectionTests"], RunAgain(Classes(file)));
    }

    [Theory]
    [InlineData("ClockTests", "clock")]
    [InlineData("ChanceTests", "chance")]
    [InlineData("ThreadTests", "threads")]
    [InlineData("FileTests", "files")]
    [InlineData("MachineTests", "machine")]
    [InlineData("AnyObjectTests", "System.Diagnostics.Trace")]
    [InlineData("TimeWithoutClockTests")]
    [InlineData("RepeatedNumbersTests")]
    [InlineData("AsyncTests")]
    [InlineData("IteratorTests")]
    [InlineData("DirectTests")]
    [InlineData("LazyTests")]
    // It may call any code of the project, and so the other samples: one with `await foreach`, which throws an exception again, and those that start a program, load a library or take an object out of its handle.
    [InlineData("ReflectionTests", "Diesis.Samples", "System.Diagnostics.Trace", "System.Runtime.ExceptionServices.ExceptionDispatchInfo", "System.Runtime.Remoting.ObjectHandle", "chance", "clock", "files", "machine", "memory", "native code", "processes", "threads")]
    public void What_a_class_asks_of_the_world_outside(string name, params string[] asks) => Assert.Equal(asks, s_before.Value[name].Asks.Keys);

    /// <summary>What the project calls in another of its files counts as its own code.</summary>
    [Fact]
    public void Code_in_the_other_files_of_the_project_is_followed()
    {
        string samples = CompiledCodeSupport.Samples(true);
        using var with = new TestReach(Tests, [samples]);
        using var without = new TestReach(Tests, []);
        Assert.Empty(Assert.Single(with.Classes(), static c => c.Name == "Diesis.Samples.OldTests.SlowTests").Asks);
        Assert.Contains("Diesis.Samples", Assert.Single(without.Classes(), static c => c.Name == "Diesis.Samples.OldTests.SlowTests").Asks.Keys);
    }

    /// <summary>A hash is only as good as the names in it: two places with the same name could change places unseen.</summary>
    [Theory]
    [InlineData("Diesis.Samples.OldTests")]
    [InlineData("Diesis.Samples")]
    [InlineData("Diesis.Proving")]
    [InlineData("xunit.core")]
    public void No_two_places_have_the_same_name(string assembly)
    {
        string beside = Path.Combine(AppContext.BaseDirectory, assembly + ".dll");
        using var file = new ReachAssembly(assembly.StartsWith("Diesis.Samples", StringComparison.Ordinal) ? Path.Combine(Path.GetDirectoryName(Tests)!, assembly + ".dll") : beside);
        foreach (IEnumerable<EntityHandle> places in (IEnumerable<EntityHandle>[])[file.Metadata.TypeDefinitions.Select(static h => (EntityHandle)h), file.Metadata.MethodDefinitions.Select(static h => (EntityHandle)h), file.Metadata.FieldDefinitions.Select(static h => (EntityHandle)h)])
            Assert.DoesNotContain(places.Select(file.TextOf).CountBy(static n => n), static n => n.Value > 1);
    }

    /// <summary>The compiler counts the methods before one in the names that it makes. If that stayed, a new method would be a change for all below it.</summary>
    [Fact]
    public void Names_do_not_say_how_many_methods_come_before()
    {
        using var file = new ReachAssembly(Tests);
        string[] names = [.. file.Metadata.MethodDefinitions.Select(static h => (EntityHandle)h).Concat(file.Metadata.FieldDefinitions.Select(static h => (EntityHandle)h)).Select(file.TextOf).Where(static n => n.StartsWith(Space + "FunctionTests", StringComparison.Ordinal))];
        Assert.Contains($"{Space}FunctionTests+<>c::<InOrder>b__#_0`0(System.Int32):System.Int32", names);
        Assert.Contains($"{Space}FunctionTests+<>c::<InOrder>b__#_1`0(System.Int32):System.Int32", names);
        Assert.Contains($"{Space}FunctionTests+<>c::<>9__#_0<InOrder>", names);
        Assert.Contains(names, static n => n.StartsWith($"{Space}FunctionTests+<>c__DisplayClass#_0 <Captured>b__#", StringComparison.Ordinal));
    }
}
