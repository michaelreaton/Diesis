// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection.Metadata;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>An object is null, and something behind it can fail in another way. That the models of <c>OneFailure</c> say what .NET does, <see cref="CompiledCodeTests"/> tests.</summary>
public class NullFirstTests
{
    private const string NotCertain = "an object that is null where something else can fail, too";

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void Where_either_exception_may_come_there_is_no_model(bool optimized)
    {
        string[] methods = MethodsOf("Diesis.Samples.TwoFailures", optimized);
        Assert.Equal(46, methods.Length);
        Assert.All(methods, method => Assert.Equal(NotCertain, Assert.Throws<NotModeledException>(() => CompiledCodeTests.ModelsWithConditionsOf(CompiledCodeSupport.Samples(optimized), method)).Construct));
    }

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void Where_it_is_certain_which_exception_comes_there_is_a_model(bool optimized)
    {
        string[] methods = MethodsOf("Diesis.Samples.OneFailure", optimized);
        Assert.Equal(33, methods.Length);
        Assert.All(methods, method => Assert.NotEmpty(CompiledCodeTests.ModelsWithConditionsOf(CompiledCodeSupport.Samples(optimized), method).Methods));
    }

    /// <summary>The rule by itself: it has to understand what a question whether something is null says on each way, and what it does not say.</summary>
    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void Behind_a_question_it_is_known_what_the_answer_was(bool optimized)
    {
        string path = CompiledCodeSupport.Samples(optimized);
        using CodeLibrary library = CodeLibrary.Beside(path);
        CodeAssembly samples = library.Open(path);
        CilMethod[] methods = [.. samples.Metadata.TypeDefinitions.Where(t => samples.NameOf(t) == "Diesis.Samples.Questions").SelectMany(t => CilMethod.OfType(samples, t)).Where(static m => !m.IsPrivate)];
        Assert.Equal(23, methods.Length);
        Assert.Equal(methods.Where(static m => m.Name.StartsWith("Certain", StringComparison.Ordinal)).Select(static m => m.Name), methods.Where(IsCertain).Select(static m => m.Name));

        static bool IsCertain(CilMethod method)
        {
            List<CilInstruction> code = CilCode.Read(method.BodyToFollow().GetILReader(), method.Display);
            int call = code.FindIndex(static i => i.Operation == ILOpCode.Call);
            // The names of the parameters say which one is null.
            bool?[] given = [.. method.Parameters.Select(static p => p.Name switch { "none" => true, "any" => false, _ => (bool?)null })];
            IEnumerable<bool?> stack = code.Take(call).Select(i => CilStack.ArgumentOf(i)).OfType<int>().Select(i => given[i]);
            return NullBesideOthers.IsCertain(method, code, code[call].Offset, stack, given, isFromWithin: false, callee: null);
        }
    }

    private static string[] MethodsOf(string type, bool optimized)
    {
        using CodeLibrary library = CodeLibrary.Beside(CompiledCodeSupport.Samples(optimized));
        CodeAssembly samples = library.Open(CompiledCodeSupport.Samples(optimized));
        return [.. samples.Metadata.TypeDefinitions.Where(t => samples.NameOf(t) == type).SelectMany(t => CilMethod.OfType(samples, t)).Where(static m => !m.IsPrivate).Select(m => $"{type}.{m.Name}")];
    }
}
