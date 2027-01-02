// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Reflection;
using System.Reflection.Emit;
using Xunit;
using Xunit.Runner.Common;

namespace Diesis.Proving.Tests;

/// <summary>Old tests in classes for which a test framework does something before or after a test. In a process of its own nobody does that for them, unless <c>Otherwise</c> does.</summary>
public class AroundATestTests
{
    public static TheoryData<string, string> Left => new()
    {
        { "WithDispose", "WithDispose.Dispose" },
        { "WithDisposeAsync", "WithDisposeAsync.DisposeAsync" },
        { "WithLifetime", "WithLifetime.InitializeAsync" },
        { "WithFixture", "the constructor of Fixture" },
        { "InCollection", "the constructor of Fixture" },
        { "WithCountedFixture", "the constructor of CountedFixture" },
        { "WithMark", "WithMark.Prepare" },
        { "BelowMark", "WithMark.Prepare" },
        { "OverridesMark", "OverridesMark.Prepare" },
        { "Around", "[AroundItAttribute]" },
        { "Generic", "Generic`1.Dispose" },
        { "AroundMethod", "[AroundItAttribute]" },
        { "WithConstructor", "the constructor of WithConstructor" },
        { "BelowConstructor", "the constructor of WithConstructor" },
        { "BelowSetUp", "ForAll.Begin" },
        { "InInheritedCollection", "the constructor of Fixture" },
        { "InMarkedCollection", "[AroundItAttribute]" },
        { "WithLaterFixture", "LaterFixture.InitializeAsync" },
        { "BelowAround", "[AroundItAttribute]" },
        { "OverridesAround", "[AroundItAttribute]" },
        { "AsOwnFact", "[OwnFactAttribute]" },
        { "WithOwnValues", "[OwnValuesAttribute]" },
        { "WithData", "WithData.Cases" },
        { "WithData half", "WithData.Cases" },
        { "WithKeptData", "WithKeptData.Cases" },
        { "MakesALock", "the constructor of MakesALock" },
        { "AsksACalendar", "the constructor of AsksACalendar" },
    };

    [Theory]
    [MemberData(nameof(Left))]
    public void What_the_framework_does_around_a_test_is_named_when_nobody_does_it(string tests, string left)
    {
        string message = Assert.Throws<CodeProofException>(() => WatchedTestTests.Run(tests)).Message;
        Assert.Contains($"Otherwise does not run {left}. A test framework does that around a test", message, StringComparison.Ordinal);
        // A class that only helps the test can have such a method, too. For one the message says what to write.
        Assert.Equal(left.Contains('.'), message.Contains("When its class only helps the test, Otherwise has to call it, too", StringComparison.Ordinal));
    }

    [Theory]
    [InlineData("WithDispose used")]
    [InlineData("WithLifetime used")]
    [InlineData("WithFixture used")]
    [InlineData("WithMark used")]
    [InlineData("OverridesMark used")]
    [InlineData("WithConstructor used")]
    [InlineData("BelowSetUp used")]
    [InlineData("OnlyKeeps")]
    [InlineData("Generic used")]
    [InlineData("WithData used")]
    [InlineData("WithKeptData used")]
    public void A_test_that_does_it_itself_is_replaced(string tests)
    {
        ClaimResult result = WatchedTestTests.Run(tests);
        Assert.True(result.Status == ClaimStatus.Proved, result.Message);
        Assert.DoesNotContain(AroundATest.Around, Read(tests).Message, StringComparison.Ordinal);
    }

    /// <summary>Nothing has to run to see that. Where the test names a class, the methods that this has for an interface are followed in any case, and whatever they call is in the list by itself.</summary>
    [Theory]
    [MemberData(nameof(Left))]
    public void What_the_framework_does_around_a_test_is_named_when_the_code_is_only_read(string tests, string left)
    {
        ClaimResult result = Read(tests);
        bool isFollowed = tests is "WithDispose" or "Generic" or "WithLaterFixture" or "WithData half";
        Assert.Equal(!isFollowed, result.Message.Contains($"\n  {left}{AroundATest.Around}\n", StringComparison.Ordinal));
        Assert.Equal(!isFollowed, result.Message.Contains(AroundATest.Advice, StringComparison.Ordinal));
        if (!isFollowed) Assert.Equal(ClaimStatus.DoesNotReplace, result.Status);
    }

    [Fact]
    public void What_runs_after_a_test_is_in_its_list() => Assert.Equal(["Diesis.Samples.Integers.Midpoint(int, int)"], CodeProofsTests.LeftOut(Read("WorksInDispose")));

    private static ClaimResult Read(string tests)
    {
        (string states, string print) = CodeProofsTests.Agreed("Claims.sign_is_one_of_three");
        return CodeProofsTests.Proofs.Check(new CodeClaim { Theorem = "Claims.sign_is_one_of_three", States = states, Fingerprint = print, About = [CodeProofsTests.Method("Sign")], Otherwise = CodeProofsTests.Old(tests) });
    }

    /// <summary>A mark can stand for a whole project. So each of these stands in an assembly of its own, and the marks in another one. A framework is known by its names.</summary>
    [Theory]
    [InlineData("assembly", "NUnit.Framework.LevelOfParallelism", null)]
    [InlineData("assembly", "NUnit.Framework.SetCulture", "[SetCultureAttribute]")]
    [InlineData("Shop.Prices", "NUnit.Framework.SetCulture", "[SetCultureAttribute]")]
    [InlineData("Shop.Prices", "NUnit.Framework.Culture", null)]
    [InlineData("Shop.Prices", "Microsoft.VisualStudio.TestTools.UnitTesting.Ignore", null)]
    [InlineData("Shop.Prices.Old", "Microsoft.VisualStudio.TestTools.UnitTesting.OSCondition", null)]
    [InlineData("Shop.Prices.Old", "Microsoft.VisualStudio.TestTools.UnitTesting.DeploymentItem", "[DeploymentItemAttribute]")]
    [InlineData("Shop.Prices.Old", "TUnit.Core.Arguments", null)]
    [InlineData("Shop.Prices.Old", "TUnit.Core.Explicit", null)]
    [InlineData("Shop.Prices.Old", "Somebody.Ignore", "[IgnoreAttribute]")]
    [InlineData("Shop.Prices.Begin", "NUnit.Framework.SetUp", "Prices.Begin")]
    [InlineData("Other.Begin", "NUnit.Framework.SetUp", null)]
    [InlineData("Other.Begin", "Microsoft.VisualStudio.TestTools.UnitTesting.AssemblyInitialize", "Other.Begin")]
    [InlineData("Other.Begin", "Somebody.BeforeAll", "Other.Begin")]
    [InlineData("All.Begin", "NUnit.Framework.OneTimeSetUp", "All.Begin")]
    [InlineData("AboveAll.Begin", "NUnit.Framework.OneTimeSetUp", "AboveAll.Begin")]
    [InlineData("Other.All.Begin", "NUnit.Framework.OneTimeSetUp", null)]
    // xUnit writes the first one into each test project.
    [InlineData("assembly", "Xunit.Runner.Common.RegisterRunnerReporter", null)]
    [InlineData("assembly", "Xunit.Runner.Common.RegisterSomething", "[RegisterSomethingAttribute]")]
    [InlineData("Shop.Prices.Old", "TUnit.Core.Retry", "[RetryAttribute]")]
    public void A_mark_counts_where_the_framework_looks_for_it(string at, string mark, string? left)
    {
        ModuleBuilder package = NewAssembly("Package").DefineDynamicModule("Package");
        AssemblyBuilder project = NewAssembly("Project");
        ModuleBuilder module = project.DefineDynamicModule("Project");
        if (at == "assembly") project.SetCustomAttribute(Mark(mark));
        Type old = Class("Shop.Prices", null, null, "Old", "Begin");
        Class("Other", null, null, "Begin");
        // NUnit looks for these in the namespace of a test and in those around it, and the first one is around all.
        CustomAttributeBuilder forAll = Mark("NUnit.Framework.SetUpFixture");
        Class("All", forAll, Class("AboveAll", null, null, at == "AboveAll.Begin" ? "Begin" : "Other"), at == "AboveAll.Begin" ? "Other" : "Begin");
        Class("Other.All", forAll, null, "Begin");

        using var code = new LoadedCode();
        var around = new AroundATest(old.GetMethod("Old")!.CreateDelegate<Action<string>>(), static m => m is ConstructorInfo || m.Name == "Old", code);
        if (left is null) around.RequireNothing();
        else Assert.Contains($"does not run {left}.", Assert.Throws<CodeNotReadException>(around.RequireNothing).Message, StringComparison.Ordinal);

        CustomAttributeBuilder Mark(string name) => new((package.GetType(name + "Attribute") ?? package.DefineType(name + "Attribute", TypeAttributes.Public, typeof(Attribute)).CreateType()).GetConstructor([])!, []);

        Type Class(string name, CustomAttributeBuilder? with, Type? above, params string[] methods)
        {
            TypeBuilder made = module.DefineType(name, TypeAttributes.Public, above);
            if (with is not null) made.SetCustomAttribute(with);
            if (at == name) made.SetCustomAttribute(Mark(mark));
            foreach (string method in methods)
            {
                MethodBuilder written = made.DefineMethod(method, MethodAttributes.Public | MethodAttributes.Static, typeof(void), [typeof(string)]);
                written.GetILGenerator().Emit(OpCodes.Ret);
                if (at == $"{name}.{method}") written.SetCustomAttribute(Mark(mark));
            }
            return made.CreateType();
        }
    }

    /// <summary>No framework knows an interface of the project. So what the class of a test has for it runs only when somebody calls it.</summary>
    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void A_framework_asks_for_no_interface_of_the_project(bool isProject)
    {
        TypeBuilder asked = NewAssembly("Shop").DefineDynamicModule("Shop").DefineType("IItem", TypeAttributes.Public | TypeAttributes.Interface | TypeAttributes.Abstract);
        asked.DefineMethod("Cost", MethodAttributes.Public | MethodAttributes.Virtual | MethodAttributes.Abstract | MethodAttributes.NewSlot, typeof(void), []);
        TypeBuilder tests = NewAssembly("Tests").DefineDynamicModule("Tests").DefineType("Tests", TypeAttributes.Public, null, [asked.CreateType()]);
        tests.DefineMethod("Cost", MethodAttributes.Public | MethodAttributes.Virtual | MethodAttributes.NewSlot, typeof(void), []).GetILGenerator().Emit(OpCodes.Ret);
        tests.DefineMethod("Old", MethodAttributes.Public | MethodAttributes.Static, typeof(void), [typeof(string)]).GetILGenerator().Emit(OpCodes.Ret);
        MethodInfo old = tests.CreateType().GetMethod("Old")!;
        using var code = new LoadedCode();
        Assert.Equal(isProject ? [] : ["Tests.Cost"], new AroundATest(old, null, static m => m.Name != "Cost", code, a => isProject && a.GetName().Name == "Shop").Missing());
    }

    private static AssemblyBuilder NewAssembly(string name) => AssemblyBuilder.DefineDynamicAssembly(new AssemblyName(name), AssemblyBuilderAccess.RunAndCollect);

    /// <summary>The build of xUnit v3 writes such marks into each test project, for the ways to report that belong to it. Nobody knows what another one does.</summary>
    [Theory]
    [InlineData(typeof(RegisterRunnerReporterAttribute))]
    [InlineData(typeof(RegisterResultWriterAttribute))]
    [InlineData(typeof(RegisterConsoleResultWriterAttribute))]
    public void A_way_to_report_is_known_when_it_belongs_to_the_framework(Type mark)
    {
        Report(mark);
        Assert.Contains($"does not run [{mark.Name}].", Assert.Throws<CodeNotReadException>(() => Report(typeof(AroundATest))).Message, StringComparison.Ordinal);

        void Report(Type way)
        {
            AssemblyBuilder project = AssemblyBuilder.DefineDynamicAssembly(new AssemblyName("Project"), AssemblyBuilderAccess.RunAndCollect);
            project.SetCustomAttribute(new CustomAttributeBuilder(mark.GetConstructors()[0], [way]));
            TypeBuilder tests = project.DefineDynamicModule("Project").DefineType("Tests", TypeAttributes.Public);
            tests.DefineMethod("Old", MethodAttributes.Public | MethodAttributes.Static, typeof(void), [typeof(string)]).GetILGenerator().Emit(OpCodes.Ret);
            using var code = new LoadedCode();
            new AroundATest(tests.CreateType().GetMethod("Old")!.CreateDelegate<Action<string>>(), static _ => true, code).RequireNothing();
        }
    }

    // The next two are about a class that has its test from a class in another project. Here .NET stands for that project, and List<string>.Add for the test.

    [Fact]
    public void What_the_framework_does_in_the_project_of_the_object_is_named_too()
    {
        // The mark stands for all tests of its assembly. So it is in one of its own, and not in this one.
        TypeBuilder names = NewAssembly("Project").DefineDynamicModule("Project").DefineType("Names", TypeAttributes.Public, typeof(List<string>));
        names.DefineDefaultConstructor(MethodAttributes.Public);
        MethodBuilder begin = names.DefineMethod("Begin", MethodAttributes.Public | MethodAttributes.Static, typeof(void), []);
        begin.GetILGenerator().Emit(OpCodes.Ret);
        begin.SetCustomAttribute(new CustomAttributeBuilder(NewAssembly("Package").DefineDynamicModule("Package").DefineType("CalledForAllAttribute", TypeAttributes.Public, typeof(Attribute)).CreateType().GetConstructor([])!, []));
        using var code = new LoadedCode();
        Action<string> test = ((List<string>)Activator.CreateInstance(names.CreateType())!).Add;
        Assert.Contains("does not run Names.Begin.", Assert.Throws<CodeNotReadException>(() => new AroundATest(test, static _ => false, code).RequireNothing()).Message, StringComparison.Ordinal);
    }

    [Theory]
    [InlineData(typeof(Names), true)]
    [InlineData(typeof(Counted), false)]
    public void A_constructor_that_only_makes_the_object_of_the_test_is_no_part_of_what_is_tested(Type tests, bool isNone)
    {
        using var code = new LoadedCode();
        var around = new AroundATest(((List<string>)Activator.CreateInstance(tests)!).Add, static _ => true, code);
        Assert.Equal(isNone, around.OnlyMakesTheObject(code.MethodOf(tests.GetConstructor([])!)));
        // An object that the test makes by itself is another matter.
        Assert.False(around.OnlyMakesTheObject(code.MethodOf(typeof(Other).GetConstructor([])!)));
        Assert.False(around.OnlyMakesTheObject(code.MethodOf(typeof(Names).GetMethod(nameof(Names.Begin))!)));
    }

    private sealed class Names : List<string>
    {
        public static void Begin()
        {
        }
    }

    private sealed class Counted : List<string>
    {
        private static int s_made;

        public Counted() => s_made++;
    }

    private sealed class Other;
}
