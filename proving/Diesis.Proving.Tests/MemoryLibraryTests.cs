// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Diagnostics;
using System.IO;
using System.Linq;
using Diesis.Load;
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
        => CompiledCodeSupport.WithExport(CompiledCodeSupport.LibraryExport, static export =>
        {
            (ExportFile file, TypeChecker checker) = (export.File, export.Checker);
            var terms = new KernelTerms(file.Exprs, file.Names);
            MemoryAnswer[] all = [.. MemoryHistories.Calculations(new Random(1), 8)];
            Assert.Empty(all.Where(a => !checker.IsDefEq(terms.Of(a.Asked), terms.Of(a.Given))).Select(static a => $"{a.About}: the run gives {a.Given.Write()}"));
            Assert.InRange(all.Length, 8 * 45, int.MaxValue);
        });

    [Fact]
    public void A_run_does_with_a_memory_what_the_library_says()
        => CompiledCodeSupport.WithExport(CompiledCodeSupport.LibraryExport, static export =>
        {
            (ExportFile file, TypeChecker checker) = (export.File, export.Checker);
            var terms = new KernelTerms(file.Exprs, file.Names);
            LeanTerm start = LeanTerm.Const("start");
            checker.AddDeclaration(ConstantKind.Definition, terms.Name("start"), [], terms.Of(LeanTerm.Const("Dotnet.Memory")), terms.Of(MemoryHistories.Empty));
            var wrong = new List<string>();
            var asked = new HashSet<string>();
            for (int seed = 0; seed < 40; seed++)
            {
                foreach (MemoryAnswer one in new MemoryHistories(new Random(seed)).Of(start, 8))
                {
                    asked.Add(one.About.Split(' ')[0]);
                    if (!checker.IsDefEq(terms.Of(one.Asked), terms.Of(one.Given))) wrong.Add($"{one.About}: the run gives {one.Given.Write()} for {one.Asked.Write()}");
                }
            }
            Assert.Empty(wrong);
            // Each question that has one answer was asked.
            Assert.Equal(["bitsOfDouble", "bitsOfSingle", "callAt", "callsOne", "canHold", "dependentOf", "dimension", "firstIndex", "fitting", "holds", "holdsCells", "holdsObject", "holdsObjects", "holdsPlace", "isCode", "isEntered", "isHandle", "isKind", "isOf", "isSameDelegate", "length", "next", "overlaid", "read128", "read16", "read32", "read64", "read8", "readObject", "readPlace", "sameBytes", "sameText", "sizeOfBlock", "targetOf", "top", "withoutCalls"],
                asked.Order(StringComparer.Ordinal));
        });
}
