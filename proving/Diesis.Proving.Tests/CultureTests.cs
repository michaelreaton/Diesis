// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Reflection.Metadata.Ecma335;
using Diesis.Samples.Calls;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>
/// Models of methods that ask how a language treats a text. Our tests run without cultures, so that they say the same on every machine, and then .NET asks nobody. In a program with cultures the functions of ICU run in the middle of the model, in
/// its order and with its bytes, and a function that writes more than the list says of it is a fault.
/// </summary>
public sealed class CultureTests : IDisposable
{
    private static readonly string[] s_texts =
        ["", "a", "Ab", "aB", "Stra\u00dfe", "STRASSE", "\u00e9tude", "e\u0301tude", "\u00e9", "e", "\u0130I\u0131i", "mu\u0308nchen", "mnchen-3ya", "b\u00fccher.example", "\ud83d\ude00", "\ud800", "\ufb01n", "fin", "a\0b", "\u0301", "co-op", "\u00c6on"];

    private readonly Assembly _loaded = typeof(CultureSamples).Assembly;
    private readonly CodeLibrary _library = CodeLibrary.Beside(typeof(CultureSamples).Assembly.Location, Path.GetDirectoryName(typeof(object).Assembly.Location));

    public void Dispose() => _library.Dispose();

    public static TheoryData<string> Names => [.. typeof(CultureSamples).GetMethods(BindingFlags.Static | BindingFlags.Public | BindingFlags.DeclaredOnly).Select(static m => m.Name)];

    [Theory, MemberData(nameof(Names))]
    public void A_model_does_with_the_texts_of_a_language_what_the_compiled_method_does(string name)
    {
        MethodInfo method = typeof(CultureSamples).GetMethod(name)!;
        CilMethod declared = CilMethod.OfType(_library.Open(_loaded.Location), MetadataTokens.TypeDefinitionHandle(typeof(CultureSamples).MetadataToken)).Single(m => MetadataTokens.GetToken(m.Handle) == method.MetadataToken);
        CodeModels.InMemoryWithCallees(declared);
        MethodModel model = CodeModels.InMemoryOf(CodeModels.Closest(declared));
        var call = new RealCall(method);
        // On Linux the functions are asked that the code names. .NET for another system asks other ones.
        var runs = new MemoryRuns(_library, _loaded) { MayRun = static _ => true, AsksSystem = OperatingSystem.IsLinux() };
        int same = 0;
        var wrong = new List<string>();
        foreach (object[] given in Inputs([.. method.GetParameters().Select(static p => p.ParameterType)]))
        {
            (MemoryRunOutcome outcome, string about) = runs.CompareInPieces(model, call, () => [.. given]);
            if (outcome == MemoryRunOutcome.Same) same++;
            else wrong.Add($"{string.Join(", ", given)}: {outcome}, {about}");
        }
        Assert.True(wrong.Count == 0, $"{same} the same\n{string.Join('\n', wrong.Take(5))}");
        Assert.InRange(same, s_texts.Length, int.MaxValue);
    }

    private static IEnumerable<object[]> Inputs(Type[] parameters)
        => parameters is [_] ? s_texts.Select(static t => (object[])[t])
            : parameters[1] == typeof(bool) ? s_texts.SelectMany(static t => (object[][])[[t, true], [t, false]])
            : s_texts.SelectMany(static a => s_texts.Select(b => (object[])[a, b]));
}
