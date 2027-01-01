// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using System.Reflection.Metadata;
using System.Runtime.Loader;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>
/// Which method a call runs depends on the class of the object. An old test says it only where its code shows how the object was made. Each sample is also run here, and what it runs has to be in its list.
/// </summary>
public class BirthsOfObjectsTests
{
    private const string Project = "Diesis.Samples.Births", Samples = "Diesis.Samples.OldTests.BirthsOfObjects";

    private const string Cost = "IItem.Cost()", OfAGift = "Gift.Cost()", OfAPrice = "Price.Cost()", OfASale = "Sale.Cost()", NewGift = "Gift.new()", NewPrice = "Price.new()", NewSale = "Sale.new()";

    /// <summary>
    /// The list for an old test, and what the test runs, also after another one. A method without a body stands for all that can run in its place: no theorem is about it, and the test stays.
    /// </summary>
    [Theory]
    // Another test, or the project, has put the object there. The code of this one does not say so, but that of the whole assembly does, or nobody knows.
    [InlineData("OfASharedSetter", OfAGift, NewGift, OfAPrice)]
    [InlineData("OfAFieldSetElsewhere", OfAGift, NewGift, OfAPrice)]
    [InlineData("OfAClassOfTheTest", "Found.Count()", "Found.new()", "IRare.Count()", "Kept()", "Special()")]
    [InlineData("OfAnAdapter", "Found.Count()", "Found.new()", "IRare.Count()", "Kept()", "Special()")]
    [InlineData("OfAMethodOfNet", Cost, OfAGift, NewGift)]
    // The project gets the list, and can put another object into it. What its parameter is called does not matter.
    [InlineData("OfAListOfItsOwnClass", Cost, OfAGift, NewGift, "Load<Diesis.Samples.OldTests.BirthsOfObjects.Shelf>(Diesis.Samples.OldTests.BirthsOfObjects.Shelf)")]
    [InlineData("OfAnArrayForATypeParameter", Cost, OfAGift, NewGift, "Fill<!!0>(!!0)")]
    [InlineData("OfAListGivenAsSomethingToRead", Cost, OfAGift, NewGift, "Reset(System.Collections.Generic.IEnumerable<Diesis.Samples.Births.IItem>)")]
    // The type says something about the object, and it can be of a class below.
    [InlineData("OfAListOfItself", "Leaf.Size()", "Node.Size()", "Node.new()")]
    [InlineData("OfAListOfItselfForAnotherType", "Branch.Size()", "Root()", "Tree<Diesis.Samples.Births.IItem>.Size()")]
    [InlineData("OfAReaderOfEverything", "ReadsAll.Read(object)", "ReadsWords.Read(string)", "ReadsWords.new()")]
    [InlineData("OfATypeParameter", "Price.ToString()", NewPrice)]
    // A method of .NET asks what it is given with its own name, or the object that has it.
    [InlineData("OfWhatAPairAsks", "Amount.CompareTo(Diesis.Samples.Births.Amount)", "Amount.Equals(Diesis.Samples.Births.Amount)", "Amount.Equals(object)", "Amount.new(int)")]
    [InlineData("OfWhatASequenceAsks", "Amount.Equals(Diesis.Samples.Births.Amount)", "Amount.Equals(object)", "Amount.new(int)")]
    [InlineData("OfAMethodWithMoreParameters", "Reader()", "Words.ConvertFrom(System.ComponentModel.ITypeDescriptorContext, System.Globalization.CultureInfo, object)")]
    // The code of an iterator stands for the method with `yield`.
    [InlineData("OfAnIterator", "Stock.Count()", "Stock.Read()", "Stock.new()")]
    [InlineData("OfAnyNumbers", "Stock.Count()", "Stock.Inside()", "Stock.get_Numbers()", "Stock.new()")]
    [InlineData("OfALocalIterator", "Stock.Inside()")]
    [InlineData("OfAnAsyncIterator", "Stock.Wait()", "Stock.get_Later()")]
    // The test shows the class, so only the method of that one is in the list.
    [InlineData("OfWhatTheProjectMakes", "Best()", OfASale)]
    [InlineData("OfAReadonlyField", "Best()", OfASale)]
    [InlineData("OfALambda", "Best()", OfASale)]
    [InlineData("AcrossAnAwait", "Best()", OfASale)]
    [InlineData("OfAnArrayOfItsOwn", OfAGift, NewGift, OfASale, NewSale)]
    [InlineData("OfABuilder", OfAGift, NewGift)]
    [InlineData("OfAnInterfaceTwice", OfAGift, NewGift, "Repeated.Diesis.Samples.Births.IPair<System.Int32,System.String>.Pair()", "Repeated.new()")]
    // LINQ and an iterator hand an object on. They do not say so.
    [InlineData("OfACastOfAll", Cost, OfAGift, NewGift)]
    [InlineData("OfAnOwnIterator", Cost, OfAGift, NewGift, OfAPrice, NewPrice)]
    // A delegate runs what it was made of, wherever that was.
    [InlineData("OfAKeptDelegate", OfAGift, NewGift, OfAPrice, NewPrice)]
    [InlineData("OfADelegateOfTheProject", "Rule()", "Special()")]
    [InlineData("OfAMethodAsADelegate", "Best()", OfASale)]
    [InlineData("OfACapturedParameter", OfAGift, NewGift, OfAPrice, NewPrice)]
    [InlineData("OfAnExpression", OfAPrice, OfASale, NewSale, "typeof(Diesis.Samples.Births.Price)", "a delegate that the test does not make, of the type System.Func<Diesis.Samples.Births.Price, int>")]
    // No instruction names the method itself.
    [InlineData("OfAnObjectForATypeParameter", OfAPrice, NewPrice)]
    [InlineData("OfAnAccessor", "Safe.Open(int)", "Safe.new(int)")]
    [InlineData("ByReflection", NewPrice, "typeof(Diesis.Samples.Births.Price)", "System.Reflection.MethodBase.Invoke(object, object[]), which can run any method of the project")]
    // Somebody calls a method of the test whom the code does not show. So nobody knows what the field has.
    [InlineData("OfAMethodFoundByName", Cost, OfAGift, NewGift)]
    [InlineData("OfAMethodFoundByAnAttribute", Cost, OfAGift, NewGift)]
    [InlineData("OfAMethodNamedByADelegate", Cost, OfAGift, NewGift)]
    [InlineData("OfATypeHandedOut", Cost, OfAGift, NewGift)]
    [InlineData("OfACircle", Cost, OfAGift, NewGift)]
    [InlineData("OfAPropertyThatNobodyNames", OfAGift, NewGift, OfAPrice)]
    public void What_an_old_test_runs_is_in_its_list(string name, params string[] used)
    {
        foreach (bool optimized in new[] { true, false })
        {
            string[] uses = ListOf(optimized, [name], null);
            Assert.Equal(used.Select(InFull).Order(StringComparer.Ordinal), uses.Order(StringComparer.Ordinal));
            string[] ran = Run(optimized, name);
            Assert.NotEmpty(ran);
            Assert.All(ran, method => Assert.True(uses.Any(use => use == method || (IsOfAnInterface(use) && NameOf(use) == NameOf(method)) || IsOfAnything(use)), method));
        }
    }

    private const string Row2 = "Row<" + Row + "<int>>", Row3 = "Row<" + Row + "<" + Row + "<int>>>", Row4 = "Row<" + Row + "<" + Row + "<" + Row + "<int>>>>", Row = Project + ".Row";

    /// <summary>Most of them are methods of the samples, and stand here without the type around them.</summary>
    private static string InFull(string use) => use.Contains("method of the project", StringComparison.Ordinal) || use.Contains("the test does not make", StringComparison.Ordinal) || use.StartsWith("typeof", StringComparison.Ordinal) ? use : $"{Project}.{use}";

    private static bool IsOfAnInterface(string use) => use.StartsWith(Project + ".I", StringComparison.Ordinal) && char.IsUpper(use[Project.Length + 2]);

    /// <summary>Whether an entry says that nobody can tell what runs.</summary>
    private static bool IsOfAnything(string use) => use.Contains("which can run any method", StringComparison.Ordinal);

    private static string NameOf(string method) => method[..method.LastIndexOf('(')].Split('.')[^1];

    /// <summary>C# makes a call site for <c>dynamic</c>, and finds the method when the test runs.</summary>
    [Fact]
    public void A_dynamic_call_can_run_any_method()
    {
        foreach (bool optimized in new[] { true, false })
            Assert.Contains(ListOf(optimized, ["ByADynamicCall"], null), static u => u.StartsWith("Microsoft.CSharp.RuntimeBinder.Binder.InvokeMember(", StringComparison.Ordinal) && IsOfAnything(u));
    }

    /// <summary>The same for lists of which not each entry runs.</summary>
    [Theory]
    // Who runs the test gives it the pair.
    [InlineData("OfAnyPair", "IPair<int, string>.Pair()")]
    // The list ends, and where it does, nobody can tell the type any more.
    [InlineData("OfRowsWithoutAnEnd", "Row<int>.Count()", "Row<int>.Rows()", "Row<int>.new()", Row2 + ".Count()", Row2 + ".Rows()", Row3 + ".Count()", Row3 + ".Rows()", Row4 + ".Count()", Row4 + ".Rows()", "Row`1.Count()", "Row`1.Rows()")]
    // LINQ finds the amounts through another class of .NET, and that is not seen.
    [InlineData("OfWhatAListAsks", "Amount.new(int)")]
    public void A_list_has_what_the_code_of_an_old_test_says(string name, params string[] used)
    {
        foreach (bool optimized in new[] { true, false }) Assert.Equal(used.Select(InFull).Order(StringComparer.Ordinal), ListOf(optimized, [name], null).Order(StringComparer.Ordinal));
    }

    /// <summary>When very many methods can run, the list has one line for them. It names none that could be mistaken for the one that runs.</summary>
    [Theory]
    [InlineData("Cases`1.Text")]
    [InlineData("OfAConstraint")]
    public void A_list_has_one_line_for_every_text_of_a_project(string name)
    {
        foreach (bool optimized in new[] { true, false })
        {
            string[] uses = ListOf(optimized, [name], null);
            Assert.StartsWith("System.Object.ToString() of an object that the test does not make, and ", Assert.Single(uses), StringComparison.Ordinal);
        }
    }

    /// <summary>Code that says of an object that it is of a class, where nobody checks it. Then nothing that stands in the test can be believed, and it stays.</summary>
    [Theory]
    [InlineData("OfAnUncheckedCast")]
    [InlineData("OfTwoFieldsInOnePlace")]
    public void An_old_test_with_an_object_under_a_false_name_cannot_be_read(string name)
    {
        foreach (bool optimized in new[] { true, false }) Assert.Throws<NotModeledException>(() => ListOf(optimized, [name], null));
    }

    /// <summary>A test can stand in a class above the one whose object runs it. What another class below has in place of a method does not run then.</summary>
    [Theory]
    [InlineData("Suite.Test", "OfPrices", OfAGift, NewGift, OfAPrice, NewPrice)]
    [InlineData("Suite.Test", "OfSpecials", OfAGift, NewGift, "Special()")]
    [InlineData("Suite.Test", "OfPrices OfSpecials", OfAGift, NewGift, OfAPrice, NewPrice, "Special()")]
    // The framework makes the fixture as well, and hands it over.
    [InlineData("WithAFixture.Cost", "WithAFixture", "Best()", OfASale)]
    public void The_object_of_a_test_is_of_the_class_that_the_framework_names(string name, string classes, params string[] used)
    {
        foreach (bool optimized in new[] { true, false })
        {
            string[] of = classes.Split(' ');
            Assert.Equal(used.Select(InFull).Order(StringComparer.Ordinal), ListOf(optimized, [.. of.Select(_ => name)], of).Order(StringComparer.Ordinal));
        }
    }

    /// <summary>What the samples of other tests have in place of the same methods is left out.</summary>
    private static string[] ListOf(bool optimized, string[] names, string[]? classes)
    {
        string tests = CompiledCodeSupport.OldTests(optimized);
        using CodeLibrary library = CodeLibrary.Beside(tests);
        CodeAssembly own = library.Open(tests);
        MethodDefinitionHandle[] found = [.. names.Select(n => Assert.Single(CodeModels.Find(own, $"{Samples}.{n}")).Handle)];
        TypeDefinitionHandle[] objects = [.. (classes ?? []).Select(c => own.Metadata.TypeDefinitions.Single(t => own.NameOf(t) == $"{Samples}.{c}"))];
        return [.. ReplacedTest.Read(own, found, objects, static n => n == "Diesis.Samples", []).Select(static u => u.Text).Where(static u => !u.StartsWith("Diesis.Samples.", StringComparison.Ordinal) || u.StartsWith(Project + ".", StringComparison.Ordinal))];
    }

    /// <summary>Each run has both assemblies for itself. What one leaves in a static field does not meet the next one.</summary>
    private static string[] Run(bool optimized, string name)
    {
        var context = new AssemblyLoadContext("births", isCollectible: true);
        Assembly samples = CompiledCodeSupport.LoadCopy(context, CompiledCodeSupport.Samples(optimized));
        Type tests = CompiledCodeSupport.LoadCopy(context, CompiledCodeSupport.OldTests(optimized)).GetType(Samples, throwOnError: true)!;
        tests.GetMethod("Before" + name)?.Invoke(null, []);
        var ran = (List<string>)samples.GetType(Project, throwOnError: true)!.GetField("Ran")!.GetValue(null)!;
        ran.Clear();
        tests.GetMethod(name)!.Invoke(null, []);
        string[] methods = [.. ran.Distinct().Select(static m => $"{Project}.{m}")];
        context.Unload();
        return methods;
    }
}
