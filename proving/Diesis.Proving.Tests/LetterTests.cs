// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Globalization;
using System.Linq;
using System.Reflection;
using Diesis.Cli;
using Diesis.Load;
using Xunit;

namespace Diesis.Proving.Tests;

internal static class ProposedNames
{
    public static bool ASpaceIsNoLetter(char c) => c != ' ' || !char.IsLetterOrDigit(c);
    public static bool ADigitIsNoLetter(char c) => c >= 128 || !char.IsDigit(c) || !char.IsLetter(c);
    public static bool ALetterIsUpperOrLower(char c) => c >= 128 || char.IsLetter(c) == (char.IsUpper(c) || char.IsLower(c));
    public static bool ALineEndIsWhiteSpace(char c) => (c != '\r' && c != '\n') || char.IsWhiteSpace(c);
    public static bool WhiteSpaceIsNoLetter(char c) => !char.IsWhiteSpace(c) || c >= 128 || !char.IsLetterOrDigit(c);
    public static bool NothingAboveAsciiIsADigit(char c) => c < 128 || !char.IsDigit(c);
    public static bool WhiteSpaceIsBelow256(char c) => !char.IsWhiteSpace(c) || c < 256;
    public static bool EveryLetterIsUpperOrLower(char c) => char.IsLetter(c) == (char.IsUpper(c) || char.IsLower(c));
}

/// <summary>What <c>char.IsLetter</c> and its relatives say in a model.</summary>
public class LetterTests
{
    /// <summary>The kernel calculates the definition of the Lean library, and .NET reads its table.</summary>
    [Fact]
    public void White_space_is_what_it_is_in_dotnet_for_every_character()
    {
        MethodInfo table = typeof(CharUnicodeInfo).GetMethod("GetIsWhiteSpace", BindingFlags.Static | BindingFlags.NonPublic, [typeof(char)])!;
        var wrong = new List<int>();
        int spaces = 0;
        CompiledCodeSupport.WithExport(CompiledCodeSupport.LibraryExport, export =>
        {
            (ExportFile file, TypeChecker checker) = (export.File, export.Checker);
            var terms = new KernelTerms(file.Exprs, file.Names);
            for (int c = 0; c <= char.MaxValue; c++)
            {
                bool isSpace = char.IsWhiteSpace((char)c);
                if (isSpace) spaces++;
                LeanTerm asked = LeanTerm.Apply(LeanTerm.Const("Dotnet.Unicode.isWhiteSpace"), LeanTerm.Apply(LeanTerm.Const("BitVec.ofNat"), LeanTerm.Number(16), LeanTerm.Number((ulong)c)));
                if (isSpace != (bool)table.Invoke(null, [(char)c])! || !checker.IsDefEq(terms.Of(asked), terms.Of(LeanTerm.Const(isSpace ? "Bool.true" : "Bool.false")))) wrong.Add(c);
            }
        });
        Assert.Empty(wrong);
        Assert.Equal(25, spaces);
    }

    /// <summary>For every character the model takes the steps that .NET takes: the small table below 128 or 256, and the unknown function above.</summary>
    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void Each_question_has_the_answer_of_dotnet_for_every_character(bool optimized)
    {
        string path = CompiledCodeSupport.Samples(optimized);
        CodeModels models = CompiledCodeTests.ModelsOf(path, "Diesis.Samples.Letters");
        var context = LoadedCopies.New("letters");
        Assembly loaded = context.LoadFromAssemblyPath(path);
        var runner = new ModelRunner(models);
        int asked = 0;
        foreach ((MethodModel model, _) in models.Methods.Where(m => m.Item1.Method.Assembly.Path == path))
        {
            MethodBase compiled = CompiledCodeSupport.Loaded(loaded, model.Method);
            if (compiled.GetParameters() is not [{ ParameterType: var only }] || only != typeof(char)) continue;
            asked++;
            for (int c = 0; c <= char.MaxValue; c++)
            {
                (ModelValue[] given, ModelValue? result, string? exception) = CompiledCodeSupport.RunCompiled(model, compiled, [(char)c], static place => Assert.Fail(place));
                Assert.True(runner.Agrees(model, given, result, exception, out string ends), $"{model.Method.Name}({c:x4}): the model gives {ends}, .NET {exception ?? result?.ToString()}");
            }
        }
        Assert.Equal(14, asked);
    }

    [Theory]
    [InlineData(nameof(ProposedNames.ASpaceIsNoLetter), false)]
    [InlineData(nameof(ProposedNames.ADigitIsNoLetter), false)]
    [InlineData(nameof(ProposedNames.ALetterIsUpperOrLower), false)]
    [InlineData(nameof(ProposedNames.ALineEndIsWhiteSpace), false)]
    [InlineData(nameof(ProposedNames.WhiteSpaceIsNoLetter), false)]
    [InlineData(nameof(ProposedNames.NothingAboveAsciiIsADigit), true)]
    [InlineData(nameof(ProposedNames.WhiteSpaceIsBelow256), true)]
    [InlineData(nameof(ProposedNames.EveryLetterIsUpperOrLower), true)]
    public void A_false_claim_about_a_character_gets_an_example(string name, bool hasExample)
    {
        (int exit, string text) = ProposeTests.Propose($"{typeof(ProposedNames).FullName}.{name}");
        Assert.True(exit == (hasExample ? CheckExport.ExitRejected : CheckExport.ExitAccepted), text);
        Assert.Equal(hasExample, text.Contains("NO:", StringComparison.Ordinal));
    }
}
