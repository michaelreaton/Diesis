// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using System.Runtime.CompilerServices;
using System.Threading;
using Diesis.Samples.Calls;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>The same code has the same model, whatever the program has done before.</summary>
public sealed class UnknownCallOrderTests
{
    /// <summary>An object gets its hash code when somebody asks for it, one after the other in each thread. What goes by them has another order when others have asked before.</summary>
    [Fact]
    public void The_text_of_a_model_is_the_same_whatever_was_made_before()
    {
        string first = TextAfter(0);
        Assert.Contains(first.Split(Environment.NewLine), static line => line.Split(".keep ").Length == 5);
        for (int objects = 1; objects < 8; objects++) Assert.Equal(first, TextAfter(objects));
    }

    private static string TextAfter(int objects)
    {
        string text = "";
        var thread = new Thread(() =>
        {
            for (int i = 0; i < objects; i++) RuntimeHelpers.GetHashCode(new object());
            MethodInfo method = typeof(KeptPlaceSamples).GetMethod(nameof(KeptPlaceSamples.LeavesMany))!;
            using CodeLibrary library = CodeLibrary.Beside(method.Module.Assembly.Location, Path.GetDirectoryName(typeof(object).Assembly.Location));
            var models = new CodeModels();
            models.AddInMemory(new CilMethod(library.Open(method.Module.Assembly.Location), (MethodDefinitionHandle)MetadataTokens.EntityHandle(method.MetadataToken)));
            text = string.Join(Environment.NewLine, models.Definitions.Select(static d => d.Write()));
        }, maxStackSize: 1 << 26);
        thread.Start();
        thread.Join();
        return text;
    }
}
