// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Diagnostics;
using System.IO;
using System.Linq;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>
/// The runs of models with one memory have a memory of their own, in C#. What it does has to be what the library says, or a comparison with .NET says nothing about the model.
/// </summary>
public class MemoryLibraryTests
{
    /// <summary>The other tests ask an export, which can be older than the library. So Lean itself reads the definitions as they are now, where the Lean of this build is installed by elan. Without it this test says nothing.</summary>
    [Fact]
    public void Lean_reads_the_definitions()
    {
        string home = Environment.GetEnvironmentVariable("ELAN_HOME") ?? Path.Combine(Environment.GetFolderPath(Environment.SpecialFolder.UserProfile), ".elan");
        string lean = Path.Combine(home, "toolchains", $"leanprover--lean4---v{LeanProfile.Version}", "bin", OperatingSystem.IsWindows() ? "lean.exe" : "lean");
        if (!File.Exists(lean)) return;
        string file = Path.Combine(Path.GetTempPath(), Path.GetRandomFileName() + ".lean");
        try
        {
            File.WriteAllText(file, CodeModels.LibraryFile("Dotnet.lean"));
            using Process run = Process.Start(new ProcessStartInfo(lean, [file]) { RedirectStandardOutput = true })!;
            string said = run.StandardOutput.ReadToEnd();
            run.WaitForExit();
            Assert.Equal("", said);
            Assert.Equal(0, run.ExitCode);
        }
        finally
        {
            File.Delete(file);
        }
    }

    [Fact]
    public void A_run_calculates_with_blocks_and_bits_what_the_library_says()
    {
        MemoryAnswer[] all = [.. MemoryHistories.Calculations(new Random(1), 8)];
        Assert.Empty(Asked(all).Wrong());
        Assert.InRange(all.Length, 8 * 45, int.MaxValue);
    }

    [Fact]
    public void A_run_does_with_a_memory_what_the_library_says()
    {
        MemoryAnswer[] all = [.. Enumerable.Range(0, 40).SelectMany(static seed => new MemoryHistories(new Random(seed)).Of(LeanTerm.Const(Start.Name), 8))];
        Assert.Empty(Asked(all).Wrong());
        Assert.InRange(all.Length, 9000, int.MaxValue);
        // Each question that has one answer was asked.
        Assert.Equal(["bitsOfDouble", "bitsOfSingle", "callAt", "callsOne", "canHold", "dependentOf", "dimension", "firstIndex", "fitting", "holds", "holdsCells", "holdsObject", "holdsObjects", "holdsPlace", "isCode", "isEntered", "isHandle", "isKind", "isOf", "isSameDelegate", "length", "next", "overlaid", "overlaidCells", "read128", "read16", "read32", "read64", "read8", "readObject", "readPlace", "sameBytes", "sameText", "sizeOfBlock", "targetOf", "top", "withoutCalls"],
            all.Select(static a => a.About.Split(' ')[0]).Distinct().Order(StringComparer.Ordinal));
    }

    /// <summary>The two tests above say something only when a wrong answer is found among all the others, whatever it is about.</summary>
    [Fact]
    public void A_wrong_answer_of_a_run_is_found()
    {
        MemoryAnswer[] all = [.. MemoryHistories.Calculations(new Random(1), 1), .. new MemoryHistories(new Random(0)).Of(LeanTerm.Const(Start.Name), 8)];
        var changed = new List<string>();
        for (int i = all.Length / 8; i < all.Length && changed.Count < 5; i += all.Length / 8)
        {
            // The answer to another question with one of the same type.
            if (Array.Find(all, a => a.Type.Write() == all[i].Type.Write() && a.Given.Write() != all[i].Given.Write()) is not { } other) continue;
            all[i] = all[i] with { Given = other.Given };
            changed.Add(Said(all[i]));
        }
        Assert.Equal(5, changed.Count);
        Assert.Equal(changed.Order(StringComparer.Ordinal), Asked(all).Wrong().Order(StringComparer.Ordinal));
    }

    /// <summary>The memory with which each history begins.</summary>
    private static LeanDefinition Start { get; } = new("start", "A memory with nothing in it", [], LeanSyntax.TypeOf(ModelType.Memory), MemoryHistories.Empty);

    private static KernelCalculation Asked(IEnumerable<MemoryAnswer> answers)
    {
        var kernel = new KernelCalculation(models: [Start]);
        foreach (MemoryAnswer one in answers) kernel.Compare(one.Type, one.Asked, one.Given, Said(one));
        return kernel;
    }

    private static string Said(MemoryAnswer one) => $"{one.About}: the run gives {one.Given.Write()} for {one.Asked.Write()}";
}
