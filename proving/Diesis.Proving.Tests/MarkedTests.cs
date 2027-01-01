// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Linq;
using System.Reflection;
using System.Runtime.Loader;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>Anybody can write <c>[CompilerGenerated]</c> at a method or a class, and generators of code do. Nothing that is only true of the compiler's own code may follow from it.</summary>
public sealed class MarkedTests
{
    private const string Samples = "Diesis.Samples.Marked.";

    [Theory]
    // An object may not be equal to itself.
    [InlineData("AreEqual", "a comparison of objects")]
    [InlineData("IsItself", "a comparison of objects")]
    [InlineData("IsAboveZero", "a comparison of objects")]
    [InlineData("IsOne", "a comparison of objects")]
    // The type of a record may be any, and may be none.
    [InlineData("HasManyTypes", "a type that is not that of the record")]
    [InlineData("HasNoType", "a type that is not that of the record")]
    // A class that looks like that of a lambda can be a base class.
    [InlineData("KindOf", "a call that may be of another method")]
    // One field keeps the delegate of whoever came first, and the others get that one.
    [InlineData("SizeOfFirst", "a static field that can change")]
    [InlineData("SizeOfClass", "a static field that can change")]
    [InlineData("SizeOfOther", "a static field that can change")]
    public void The_mark_of_the_compiler_does_not_make_code_true(string method, string construct)
    {
        foreach (bool optimized in new[] { true, false })
        {
            string path = CompiledCodeSupport.Samples(optimized);
            using CodeLibrary library = CodeLibrary.Beside(path);
            CilMethod found = Assert.Single(CodeModels.Find(library.Open(path), Samples + method));
            Assert.Equal(construct, Assert.Throws<NotModeledException>(() => new CodeModels().Add(found)).Construct);
        }
    }

    [Theory]
    [InlineData("IsEqualToNone")]
    [InlineData("IsEqualToNull")]
    [InlineData("IsNull")]
    [InlineData("IsNoNull")]
    [InlineData("TurnedIsNull")]
    [InlineData("NullIsTurned")]
    [InlineData("NullIsNull")]
    [InlineData("IsBelowNull")]
    [InlineData("IsPlainNull")]
    [InlineData("KindOfAnother")]
    [InlineData("SizeOfOwn")]
    [InlineData("SizeOfInt")]
    [InlineData("NextHere")]
    [InlineData("IsLongAsNone")]
    [InlineData("IsLongAsNoneInAStruct")]
    [InlineData("IsLongAsNoneInARecord")]
    [InlineData("IsLongAsNoneInAClass")]
    [InlineData("AreAlike")]
    [InlineData("AreAlikeUnasked")]
    [InlineData("IsLikeOneOf")]
    [InlineData("IsNoneOrAsLong")]
    [InlineData("IsLongAsNoneWithOneMark")]
    [InlineData("IsLongAsNoneWithAnotherMark")]
    public void What_the_code_says_counts_whoever_wrote_it(string method)
    {
        foreach (bool optimized in new[] { true, false })
        {
            string path = CompiledCodeSupport.Samples(optimized);
            var context = new AssemblyLoadContext("marked", isCollectible: true);
            MethodBase compiled = context.LoadFromAssemblyPath(path).GetType(Samples.TrimEnd('.'), true)!.GetMethod(method)!;
            CodeModels models = CompiledCodeTests.ModelsOf(path, Samples + method);
            MethodModel model = models.Methods.Select(static m => m.Model).Single(m => m.Method.Name == method);
            var runner = new ModelRunner(models);
            foreach (object?[] input in CompiledCodeSupport.Inputs(CompiledCodeSupport.LeavesOf(model, compiled), new Random(2), 20))
            {
                (ModelValue[] given, ModelValue? result, string? exception) = CompiledCodeSupport.RunCompiled(model, compiled, input, static place => Assert.Fail(place));
                Assert.True(runner.Agrees(model, given, result, exception, out string ends), $"{method}({string.Join(", ", input)}): the model {ends}, .NET {exception ?? result?.ToString()}");
            }
            context.Unload();
        }
    }

    /// <summary>What the compiler writes for a property without a body, an event, a lambda or a record is not in a list of methods. A method that only has its mark is there, or nobody would learn that it has no proof.</summary>
    [Fact]
    public void A_list_of_methods_leaves_out_only_what_follows_from_other_code()
    {
        foreach (bool optimized in new[] { true, false })
        {
            string path = CompiledCodeSupport.Samples(optimized);
            using CodeLibrary library = CodeLibrary.Beside(path);
            string[] expected = [".ctor", "Gross", "More", "Tell", "get_Twice"];
            Assert.Equal(expected, CodeModels.Find(library.Open(path), "Diesis.Samples.MarkedPrice").Select(static m => m.Name).Order(StringComparer.Ordinal));
            Assert.Equal(["Equals", "PrintMembers", "System.IComparable<Diesis.Samples.MarkedWeight>.CompareTo", "add_Grams"], CodeModels.Find(library.Open(path), "Diesis.Samples.MarkedWeight").Select(static m => m.Name).Order(StringComparer.Ordinal));
            Assert.Equal([".ctor", "PrintMembers"], CodeModels.Find(library.Open(path), "Diesis.Samples.MarkedStep").Select(static m => m.Name).Order(StringComparer.Ordinal));
            // With the mark at one of the two operators, it is no record.
            foreach (string type in new[] { "Diesis.Samples.MarkedAtOne", "Diesis.Samples.MarkedAtAnother" })
                Assert.Equal(["Equals", "Equals", "GetHashCode", "ToString", "op_Equality", "op_Inequality"], CodeModels.Find(library.Open(path), type).Select(static m => m.Name).Order(StringComparer.Ordinal));
            CodeAssembly samples = library.Open(path);
            Assert.False(Assert.Single(samples.Metadata.TypeDefinitions.SelectMany(t => CilMethod.OfType(samples, t)), static m => m.TypeName.EndsWith("__MarkedHere", StringComparison.Ordinal)).FollowsFromOtherCode);
            // The same for the methods that an old test runs, which a proof has to speak of before the test may go. For the properties without a body a proof about the fields of the object is enough. `Equals` and `add_Changed`
            // follow from the declaration, too, but they work with the field of the event, which no structure has. So no theorem about the others says what they did.
            CodeAssembly tests = library.Open(CompiledCodeSupport.OldTests(optimized));
            CilMethod test = Assert.Single(CodeModels.Find(tests, "Diesis.Samples.OldTests.MarkedTests.Prices"));
            string[] used = [.. ReplacedTest.Read(tests, [test.Handle], [], static _ => true, []).Where(static use => use.Fields is null || use.HasNoStructure).Select(static use => use.Text).Where(static text => text.Contains("MarkedPrice", StringComparison.Ordinal))];
            Assert.Equal(["Equals", "Gross", "More", "Tell", "Twice", "add_Changed", "new"], used.Select(NameIn).Distinct().Order(StringComparer.Ordinal));
        }

        static string NameIn(string text) => ((string[])["Equals", "Gross", "More", "Tell", "Twice", "add_Changed", "new"]).FirstOrDefault(name => text.Contains(name, StringComparison.Ordinal)) ?? text;
    }
}
