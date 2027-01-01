// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using System.Runtime.Loader;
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
        ["Ends.OfMany(System.Exception[])"] = "new System.AggregateException, whose constructor does more than to keep what it gets",
        // Nobody knows what .NET does with an object that is not of the class that its place says.
        ["Names.AsAnother(Diesis.Samples.Memory.Node&)"] = "a reference to an object as one to an object of another class",
        ["Names.PutAnother(string&, object)"] = "a reference to an object as one to an object of another class",
        ["Pointers.Raise(int*, int)"] = "a value of the type System.Int32*",
        // A class of another project can have the interface, too.
        ["Calls.Area(Diesis.Samples.Memory.IShape)"] = "a call through an interface",
        ["Layouts.Sizes(int)"] = "the number of bytes of System.DateTime",
        ["Layouts.HighOf(Diesis.Samples.Memory.Overlaid)"] = "a field of a struct with fields over each other",
        ["Layouts.WithTop(Diesis.Samples.Memory.Overlaid, byte)"] = "a field of a struct with fields over each other",
        ["Layouts.Bits(double)"] = "a double that is written to memory",
        ["TwoWays.Copies(bool)"] = "an array of which the code does not say the type",
        ["Pointers.Overlap(byte[], int, int, int)"] = "a type with a layout of its own that has a reference",
        ["Pointers.Pinned(int[])"] = "a type with a layout of its own that has a reference",
    };

    /// <summary>The same for the build without optimization, where the compiler writes them in a way that the model does not know.</summary>
    private static readonly Dictionary<string, string> s_notComparedPlain = new() { ["Ends.When(int, int)"] = "a catch with a condition" };

    public static TheoryData<bool, string> Types()
    {
        var data = new TheoryData<bool, string>();
        foreach (bool optimized in new[] { true, false })
            foreach (string type in new[] { "Layouts", "Names", "Node", "Leaf", "Twig", "TwoWays", "Pointers", "Copies", "OfDotnet", "Shared", "Pools", "Lanes", "Ends", "Square", "Strip", "Calls" }) data.Add(optimized, "Diesis.Samples.Memory." + type);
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
                string? reason = s_notCompared.GetValueOrDefault(name) ?? (optimized ? null : s_notComparedPlain.GetValueOrDefault(name));
                try
                {
                    CodeModels.InMemoryWithCallees(method);
                    var make = new RealInputs(new Random(1), loaded);
                    MemoryCheck check = new MemoryRuns(library, loaded).Check(method, 60, make);
                    compared += check.Same;
                    if (check.Difference is { } difference) wrong.Add($"{name}: {difference}");
                    else if (check.Same == 0 ? check.Why != reason || reason is null : reason is not null) wrong.Add($"{name}: {check.Same} inputs the same, {check.Lost} lost, {check.NotRun} not run because of {check.Why}");
                }
                catch (Exception problem) when (problem is NotModeledException or NotSupportedException)
                {
                    string why = problem is NotModeledException { Construct: var construct } ? construct : problem.Message;
                    if (why != reason) wrong.Add($"{name}: {why}");
                }
            }
        });
        Assert.Empty(wrong);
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

    /// <summary>The constructor of this one asks the runtime for its text, and does no more than that.</summary>
    [Fact]
    public void An_exception_with_a_text_of_the_runtime_has_a_model()
        => WithSamples("Diesis.Samples.Memory", true, static (library, _, _) =>
        {
            CilMethod full = Assert.Single(CodeModels.Find(library.Open(typeof(object).Assembly.Location), "System.ThrowHelper.ThrowOutOfMemoryException"));
            Assert.Contains("System.OutOfMemoryException", new CodeModelsOfOne(full).Text, StringComparison.Ordinal);
        });

    /// <summary>Where a virtual call meets a class whose method has no model, the model is silent, and its comment says about what.</summary>
    [Fact]
    public void A_model_says_what_it_is_silent_about()
        => WithSamples("Diesis.Samples.Memory", true, static (library, assembly, _) =>
        {
            CilMethod[] silent = [.. MethodsOf(assembly, "Diesis.Samples.Memory.Calls").Where(static m => CodeModels.WhyNotInMemory(m) is null && new CodeModelsOfOne(m).IsSilent)];
            Assert.NotEmpty(silent);
            foreach (CilMethod method in silent) Assert.Contains($"It says nothing where it comes to {CodeModels.InMemoryOf(method).SilentAbout.First()}", new CodeModelsOfOne(method).Text, StringComparison.Ordinal);
        });

    private sealed class CodeModelsOfOne
    {
        public CodeModelsOfOne(CilMethod method)
        {
            var models = new CodeModels();
            models.AddInMemory(method);
            Text = models.Write();
            IsSilent = CodeModels.InMemoryOf(method).SilentAbout.Count > 0;
        }

        public string Text { get; }

        public bool IsSilent { get; }
    }

    private static CilMethod[] MethodsOf(CodeAssembly assembly, string type)
        => [.. assembly.Metadata.TypeDefinitions.Where(t => assembly.NameOf(t) == type).SelectMany(t => CilMethod.OfType(assembly, t)).Where(static m => m.Address != 0 && !m.IsMadeByCompiler)
            .SelectMany(m => m.IsOpen ? assembly.Uses.Generic.Where(g => g.Handle == m.Handle) : [m])];

    private static void WithSamples(string name, bool optimized, Action<CodeLibrary, CodeAssembly, Assembly> run)
    {
        string path = System.IO.Path.Combine(AppContext.BaseDirectory, "samples", optimized ? "optimized" : "plain", name + ".dll");
        var context = new AssemblyLoadContext(name, isCollectible: true);
        try
        {
            using CodeLibrary library = CodeLibrary.Beside(path);
            run(library, library.Open(path), CompiledCodeSupport.LoadCopy(context, path));
        }
        finally
        {
            context.Unload();
        }
    }
}
