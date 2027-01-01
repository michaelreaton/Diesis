// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Runtime.Loader;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>Models of methods that use a library whose file is not there. What the code says of it is known, and everything else is an answer that nobody knows. .NET has the library, and both have to agree.</summary>
public class MissingLibraryTests
{
    private const string Missing = "Diesis.Samples.Elsewhere", Here = "Diesis.Samples.Borrowed";

    private static readonly string[] s_types = ["EnumsFromElsewhere", "Lesson", "Taker", "LargeBasket", "TroubleHere", "FromElsewhere"];

    public static TheoryData<bool, bool, string> Types()
    {
        var data = new TheoryData<bool, bool, string>();
        foreach (bool optimized in new[] { true, false })
            foreach (bool isThere in new[] { true, false })
                foreach (string type in s_types) data.Add(optimized, isThere, type);
        return data;
    }

    [Theory]
    [MemberData(nameof(Types))]
    public void A_model_made_without_a_library_ends_as_the_compiled_method_does(bool optimized, bool isThere, string type)
        => WithSamples(optimized, isThere, (library, assembly, loaded) =>
        {
            var wrong = new List<string>();
            var runs = new MemoryRuns(library, loaded) { MayRun = static _ => true };
            CilMethod[] methods = MethodsOf(assembly, type);
            Assert.NotEmpty(methods);
            foreach (CilMethod method in methods)
            {
                CodeModels.InMemoryWithCallees(method);
                MemoryCheck check = runs.CheckInPieces(method, 40, seed => new RealInputs(new Random((7919 * seed) + 1), loaded));
                // A field of a struct that nobody knows is the one thing here without an answer.
                bool isEnd = !isThere && method.Name == "OtherOf";
                if (check.Difference is { } difference) wrong.Add($"{method.Display}: {difference}");
                else if (isEnd ? check.Same > 0 || check.Why?.Contains("the field Other of another type", StringComparison.Ordinal) != true : check.Same == 0) wrong.Add($"{method.Display}: {check.Same} inputs the same, {check.Lost} lost, {check.NotRun} not run because of {check.Why}");
            }
            Assert.True(wrong.Count == 0, string.Join(Environment.NewLine, wrong));
        });

    /// <summary>A call is named, and what it is given is there. The name of the library stands in it.</summary>
    [Fact]
    public void A_call_into_such_a_library_is_an_answer_of_its_own()
        => WithSamples(optimized: true, isThere: false, static (_, assembly, _) =>
        {
            Assert.Contains("m.unknown (BitVec 32) \"int Diesis.Samples.Elsewhere.Tools.Twice(int)\" «given»", TextOf(assembly, "FromElsewhere.TwiceOf"), StringComparison.Ordinal);
            // The object decides which method runs, and a base call says which one it is. These are two.
            string both = TextOf(assembly, "LargeBasket.TakesTheSame");
            Assert.Contains("\"int Diesis.Samples.Elsewhere.Basket.Take(int)\"", both, StringComparison.Ordinal);
            Assert.Contains("\"virtual int Diesis.Samples.Elsewhere.Basket.Take(int)\"", both, StringComparison.Ordinal);
            Assert.DoesNotContain("\"virtual int Diesis.Samples.Elsewhere.Basket.Take(int)\"", TextOf(assembly, "LargeBasket.TakeBelow"), StringComparison.Ordinal);
        });

    private static readonly string[] s_ofEnums = ["IsHigh", "IsBelow", "NumberOf", "Both", "WeightOf", "Raise", "CountOf"];

    /// <summary>The code says that an enum is a number, and no more: not how large it is, and not which names it has.</summary>
    [Fact]
    public void An_enum_of_such_a_library_is_a_number()
        => WithSamples(optimized: true, isThere: false, static (_, assembly, _) =>
        {
            foreach (string name in s_ofEnums)
            {
                string text = TextOf(assembly, "EnumsFromElsewhere." + name);
                Assert.Contains("BitVec 64", text, StringComparison.Ordinal);
                Assert.DoesNotContain("m.unknown", text, StringComparison.Ordinal);
            }
        });

    private static string TextOf(CodeAssembly assembly, string name)
    {
        var models = new CodeModels();
        models.AddInMemory(Assert.Single(CodeModels.Find(assembly, Here + "." + name)));
        return models.Write();
    }

    private static CilMethod[] MethodsOf(CodeAssembly assembly, string type)
        => [.. assembly.Metadata.TypeDefinitions.Where(t => assembly.NameOf(t) == Here + "." + type).SelectMany(t => CilMethod.OfType(assembly, t)).Where(static m => m.Address != 0 && !m.IsMadeByCompiler)];

    private static void WithSamples(bool optimized, bool isThere, Action<CodeLibrary, CodeAssembly, Assembly> run)
    {
        string folder = Path.Combine(AppContext.BaseDirectory, "samples", optimized ? "optimized" : "plain"), path = Path.Combine(folder, Here + ".dll");
        var context = new AssemblyLoadContext(Here, isCollectible: true);
        try
        {
            CompiledCodeSupport.LoadCopy(context, Path.Combine(folder, Missing + ".dll"));
            string runtime = Path.GetDirectoryName(typeof(object).Assembly.Location)!;
            using var library = new CodeLibrary(name => new[] { folder, runtime }.Select(f => Path.Combine(f, name + ".dll")).FirstOrDefault(p => File.Exists(p) && (isThere || name != Missing)));
            run(library, library.Open(path), CompiledCodeSupport.LoadCopy(context, path));
        }
        finally
        {
            context.Unload();
        }
    }
}
