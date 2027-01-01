// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>Models with one memory beside the methods that .NET has compiled: how each call ends, what it returns or throws, and every object that is another one afterwards.</summary>
public class MemoryRunTests
{
    /// <summary>The methods that are not compared, each with the reason: those without a model, and those that nobody can run here.</summary>
    private static readonly Dictionary<string, string> s_notCompared = new()
    {
        // The model asks that the static constructor has ended, and this one never does.
        ["Ends.OfUnready(bool)"] = "Diesis.Samples.Memory.Unready, whose static constructor does not come to its end",
        // .NET throws in the constructor when there is no list or an empty place in it.
        ["Ends.OfMany(System.Exception[])"] = "what new System.AggregateException(System.Exception[]) does",
        // Nobody knows what .NET does with an object that is not of the class that its place says.
        ["Names.PutAnother(string&, object)"] = "a reference to an object as one to an object of another class",
        // The runtime gives a number for a handle, and what it leads to is an answer that nobody knows.
        ["Pointers.Pinned(int[])"] = "System.Runtime.InteropServices.GCHandle.Alloc(object, System.Runtime.InteropServices.GCHandleType) does",
        // Inputs for a struct with pointers in it are not made.
        ["Pointers.LastOf(Diesis.Samples.Memory.Table*, int)"] = "a value of the type System.Int32*",
        ["Machine.Handled(Diesis.Samples.Memory.Node)"] = "Nobody knows what new System.Runtime.InteropServices.GCHandle(object, System.Runtime.InteropServices.GCHandleType) does.",
        // What a part does that writes itself, and what a provider of the program does, is a call that nobody knows.
        ["Written.Room()"] = ByAFormat,
        ["Written.RoomBehindALiteral()"] = ByAFormat,
        ["Written.RoomBehindANumber(int)"] = ByAFormat,
        ["Written.RoomBehindAText(string)"] = ByAFormat,
        ["Written.IsSameRoom(int)"] = ByAFormat,
        // .NET looks for the letters of the format at an address.
        ["Written.InNoFormat(int)"] = "where an address leads",
        ["Written.InAnyFormat(int, string)"] = "a part of a text in a format that the code does not say",
        ["Written.NumberByAFormatter(int)"] = "string string.Format(System.IFormatProvider, string, object) as string.Create does it does.",
        ["Written.TextByAFormatter(string)"] = "string string.Format(System.IFormatProvider, string, object) as string.Create does it does.",
        ["Written.NumberByAProvider(int)"] = "string string.Format(System.IFormatProvider, string, object) as string.Create does it does.",
        ["Written.NumberBySomebody(System.IFormatProvider, int)"] = "string string.Format(System.IFormatProvider, string, object) as string.Create does it does.",
    };

    private const string IsLost = "the model is lost", ByAFormat = "string string.Format(System.IFormatProvider, string, object) does.";

    /// <summary>The same for the build with optimization, where one copy is made of either array. The code does not say its type then, and the model ends there.</summary>
    private static readonly Dictionary<string, string> s_notComparedOptimized = new() { ["TwoWays.Copies(bool)"] = "an array of which the code does not say the type" };

    public static TheoryData<bool, string> Types()
    {
        var data = new TheoryData<bool, string>();
        foreach (bool optimized in new[] { true, false })
            foreach (string type in new[] { "Layouts", "LampOfText", "Names", "Node", "Leaf", "Twig", "TwoWays", "Pointers", "Copies", "OfDotnet", "Shared", "Pools", "Lanes", "Machine", "Ends", "Square", "Strip", "Calls", "Conditions", "Locked", "Written" }) data.Add(optimized, "Diesis.Samples.Memory." + type);
        return data;
    }

    [Theory]
    [MemberData(nameof(Types))]
    public void A_model_with_one_memory_ends_as_the_compiled_method_does(bool optimized, string type)
    {
        var wrong = new List<string>();
        int compared = 0;
        WithSamples("Diesis.Samples.Memory", optimized, (library, assembly, loaded) =>
        {
            foreach (CilMethod method in MethodsOf(assembly, type))
            {
                string name = method.Display[(type.LastIndexOf('.') + 1)..];
                string? reason = s_notCompared.GetValueOrDefault(name) ?? (optimized ? s_notComparedOptimized.GetValueOrDefault(name) : null);
                try
                {
                    CodeModels.InMemoryWithCallees(method);
                    var make = new RealInputs(new Random(1), loaded);
                    MemoryCheck check = new MemoryRuns(library, loaded).Check(method, 60, make);
                    compared += check.Same;
                    if (check.Difference is { } difference) wrong.Add($"{name}: {difference}");
                    else if (check.Same == 0 ? reason is null || !(check.Why ?? (check.Lost > 0 ? IsLost : "")).Contains(reason, StringComparison.Ordinal) : reason is not null) wrong.Add($"{name}: {check.Same} inputs the same, {check.Lost} lost, {check.NotRun} not run because of {check.Why}");
                }
                catch (Exception problem) when (problem is NotModeledException or NotSupportedException)
                {
                    string why = problem is NotModeledException { Construct: var construct } ? construct : problem.Message;
                    if (why != reason) wrong.Add($"{name}: {why}");
                }
            }
        });
        Assert.True(wrong.Count == 0, string.Join(Environment.NewLine, wrong));
        // Most inputs lead to something that can be compared.
        Assert.InRange(compared, 60, int.MaxValue);
    }

    /// <summary>A model knows where a copy goes that the method makes itself. Where the struct comes from somebody else, or goes to somebody else, it asks for what it cannot see.</summary>
    [Fact]
    public void A_struct_that_goes_through_a_call_asks_that_no_copy_lies_partly_over_another()
        => WithSamples("Diesis.Samples.Memory", true, static (library, assembly, _) =>
        {
            string[] asking = [.. MethodsOf(assembly, "Diesis.Samples.Memory.Copies").Where(static m => CodeModels.InMemoryOf(m).PassesStructs).Select(static m => m.Name).Order(StringComparer.Ordinal)];
            Assert.Equal(["At", "ByLongMethod", "ByLongParameter", "ReadChecked", "WriteChecked"], asking);
            CilMethod direct = MethodsOf(assembly, "Diesis.Samples.Memory.Copies").Single(static m => m.Name == "Direct"), passing = MethodsOf(assembly, "Diesis.Samples.Memory.Copies").Single(static m => m.Name == "ByLongMethod");
            var models = new CodeModels();
            Assert.EndsWith(".inMemory", models.AddInMemory(direct), StringComparison.Ordinal);
            Assert.EndsWith(".inMemory.when", models.AddInMemory(passing), StringComparison.Ordinal);
            Assert.Contains("overlaid", models.Write(), StringComparison.Ordinal);
            Assert.Contains("(_whole : Dotnet.StructsApart)", models.Write(), StringComparison.Ordinal);
        });

    /// <summary>Two references into two objects have two addresses. Nobody knows these, but the method goes on.</summary>
    [Theory]
    [InlineData("IsOneBegin")]
    [InlineData("AreEqual")]
    [InlineData("HaveSame")]
    [InlineData("Meet")]
    [InlineData("IsBefore")]
    public void References_into_two_objects_are_compared_by_addresses(string name)
        => WithSamples("Diesis.Samples.Memory", true, (library, assembly, loaded) =>
        {
            MemoryCheck check = new MemoryRuns(library, loaded).Check(MethodsOf(assembly, "Diesis.Samples.Memory.Pointers").Single(m => m.Name == name), 200, new RealInputs(new Random(1), loaded));
            Assert.Null(check.Difference);
            Assert.Equal(0, check.Lost);
            Assert.InRange(check.Same, 20, 200);
        });

    /// <summary>The model that knows no memory has such an enum as a number, too, and declares no type for it.</summary>
    [Fact]
    public void An_enum_in_a_generic_type_is_a_number()
        => WithSamples("Diesis.Samples.Memory", true, static (library, assembly, _) =>
        {
            CilMethod next = Assert.Single(CodeModels.Find(assembly, "Diesis.Samples.Memory.LampOfText.Next"));
            var models = new CodeModels();
            models.Add(next);
            string text = models.Write();
            Assert.Contains("BitVec 16", text, StringComparison.Ordinal);
            Assert.DoesNotContain("structure", text, StringComparison.Ordinal);
        });

    /// <summary>The constructor of this one asks the runtime for its text, and does no more than that.</summary>
    [Fact]
    public void An_exception_with_a_text_of_the_runtime_has_a_model()
        => WithSamples("Diesis.Samples.Memory", true, static (library, _, _) =>
        {
            CilMethod full = Assert.Single(CodeModels.Find(library.Open(typeof(object).Assembly.Location), "System.ThrowHelper.ThrowOutOfMemoryException"));
            Assert.Contains("System.OutOfMemoryException", TextOf(full), StringComparison.Ordinal);
        });

    /// <summary>Which method a virtual call runs is known for the classes that the code has. For any other class, and for what nobody knows, the model names the call and goes on behind it.</summary>
    [Fact]
    public void A_virtual_call_goes_on_where_nobody_knows_the_class()
        => WithSamples("Diesis.Samples.Memory", true, static (library, assembly, _) =>
        {
            string rest = TextOf(Assert.Single(CodeModels.Find(assembly, "Diesis.Samples.Memory.Calls.Rest")));
            Assert.Contains("isOf it \"Diesis.Samples.Memory.RealPause\"", rest, StringComparison.Ordinal);
            Assert.Contains("\"void System.Threading.Thread.Sleep(int)\"", rest, StringComparison.Ordinal);
            Assert.Contains("m.unknown (BitVec 32) \"virtual int Diesis.Samples.Memory.Pause.Take()\" it", rest, StringComparison.Ordinal);
            Assert.DoesNotContain("lost", rest, StringComparison.Ordinal);
        });

    /// <summary>System.Private.CoreLib and System.Runtime.Numerics both have a type System.Number, and some of its methods have the same names.</summary>
    [Fact]
    public void Two_types_of_dotnet_with_one_name_have_two_names_in_Lean()
        => WithSamples("Diesis.Samples.Memory", true, static (library, assembly, _) =>
        {
            string digits = TextOf(Assert.Single(CodeModels.Find(assembly, "Diesis.Samples.Memory.Machine.Digits")));
            string[] names = [.. digits.Split('\n').Where(static l => l.StartsWith("def Compiled.System.Number.", StringComparison.Ordinal)).Select(static l => l.Split(' ')[1])];
            Assert.Contains(names, static n => n.EndsWith("_in_System_Runtime_Numerics.inMemory", StringComparison.Ordinal));
            Assert.Contains(names, static n => !n.Contains("_in_", StringComparison.Ordinal));
            Assert.Equal(names.Length, names.Distinct().Count());
        });

    /// <summary>What a method calculates with two numbers that only the system knows is compared in no byte on which the worlds agree by chance.</summary>
    [Fact]
    public void Two_worlds_have_all_numbers_and_addresses_in_opposite_orders()
        => WithSamples("Diesis.Samples.Memory", true, static (library, _, loaded) =>
        {
            RealMemory one = new(library, loaded, 1), other = new(library, loaded, 2);
            for (ulong i = 0; i < 1000; i++) Assert.NotEqual(one.Answer("bytes", i) < one.Answer("bytes", i + 1), other.Answer("bytes", i) < other.Answer("bytes", i + 1));
            // The same for addresses, of which the lowest byte differs, too.
            for (ulong i = 1; i < 1000; i++)
            {
                Assert.NotEqual(one.AddressOf(i, 1) < one.AddressOf(i + 1, 1), other.AddressOf(i, 1) < other.AddressOf(i + 1, 1));
                Assert.NotEqual((byte)one.AddressOf(i, 1), (byte)other.AddressOf(i, 1));
            }
        });

    private static string TextOf(CilMethod method)
    {
        var models = new CodeModels();
        models.AddInMemory(method);
        return models.Write();
    }

    /// <summary>Of a text with characters in it that nobody knows, a run is compared with what stands before them and behind them.</summary>
    [Fact]
    public void A_text_with_unknown_characters_is_compared_at_both_ends()
        => WithSamples("Diesis.Samples.Memory", true, static (library, assembly, loaded) =>
        {
            CilMethod[] all = MethodsOf(assembly, "Diesis.Samples.Memory.Written");
            MethodModel model = CodeModels.InMemoryOf(all.Single(static m => m.Name == "Between"));
            Type written = loaded.GetType("Diesis.Samples.Memory.Written")!;
            foreach (int n in new[] { 0, 7, -1_234_567 })
            {
                Assert.Equal((MemoryRunOutcome.Same, "returns"), With("Between", n));
                IsAnother("BetweenOthers", n);
                IsAnother("BeforeAnother", n);
            }

            void IsAnother(string method, int n)
            {
                (MemoryRunOutcome outcome, string about) = With(method, n);
                Assert.Equal(MemoryRunOutcome.Different, outcome);
                Assert.Contains("the model has a text that begins with 'from ' and ends with ' on', the method '", about, StringComparison.Ordinal);
            }

            (MemoryRunOutcome, string) With(string name, int n) => new MemoryRuns(library, loaded).Compare(model, new RealCall(written.GetMethod(name)!), [n]);
        });

    /// <summary>A test can load an assembly with a type of its own that has the name <c>int</c>, and it stays there for the tests behind it. What a model calls so is the number.</summary>
    [Fact]
    public void A_word_of_CSharp_is_the_type_of_CSharp()
        => TwinTypesTests.InAFolder(static folder =>
        {
            TwinTypesTests.Save(folder, "Written", static module => module.DefineEnum("int", TypeAttributes.Public, typeof(byte)).CreateType());
            TwinTypesTests.InDotnet(folder, "Written", static loaded =>
            {
                Assert.Same(typeof(int), RealMemory.TypeNamed(loaded, "int"));
                Assert.Same(typeof(List<int[]>), RealMemory.TypeNamed(loaded, "System.Collections.Generic.List<int[]>"));
            });
        });

    private static CilMethod[] MethodsOf(CodeAssembly assembly, string type)
        => [.. assembly.Metadata.TypeDefinitions.Where(t => assembly.NameOf(t) == type).SelectMany(t => CilMethod.OfType(assembly, t)).Where(static m => m.Address != 0 && !m.IsMadeByCompiler)
            .SelectMany(m => m.IsOpen ? assembly.Uses.Generic[m.Handle] : [m])];

    private static void WithSamples(string name, bool optimized, Action<CodeLibrary, CodeAssembly, Assembly> run)
    {
        string path = System.IO.Path.Combine(AppContext.BaseDirectory, "samples", optimized ? "optimized" : "plain", name + ".dll");
        using CodeLibrary library = CodeLibrary.Beside(path);
        run(library, library.Open(path), CompiledCodeSupport.LoadCopy(LoadedCopies.New(name), path));
    }
}
