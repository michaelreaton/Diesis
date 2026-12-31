// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Runtime.CompilerServices;
using System.Runtime.InteropServices;
using System.Security.Cryptography;
using Xunit;

namespace Diesis.Largo.Tests;

/// <summary>The program in the assembly. Lean proves that its numbers are the right ones (Proofs/Assembled.lean). These tests need no Lean: they show how much one number matters, and notice a change of the file.</summary>
public class ProgramTests
{
    /// <summary>A place in the function that compares two terms. With the number before this one it compares the first one with itself, and then everything is equal to everything.</summary>
    internal const int ComparisonWithItself = 34254;

    private static readonly string[] s_tables = ["Code", "Starts", "Counts", "Remembered", "Constants"];

    /// <summary>A theorem that says <c>∀ (p : Prop), p</c>, and its proof is <c>Prop</c>.</summary>
    internal static readonly string[] WrongTheorem =
    [
        """{"meta":{}}""",
        """{"in":1,"str":{"pre":0,"str":"u"}}""",
        """{"ie":0,"sort":0}""",
        """{"bvar":0,"ie":1}""",
        """{"forallE":{"binderInfo":"default","body":1,"name":0,"type":0},"ie":2}""",
        """{"thm":{"levelParams":[],"name":1,"type":2,"value":0}}""",
    ];

    [Fact]
    public void TheNumbersAreTheOnesThatLeanHasSeen()
    {
        int[] numbers = [.. s_tables.SelectMany(Machines.Numbers)];
        Assert.Equal(160_067, numbers.Length);
        // After a wanted change: bash proving/largo/check.sh remake, and then the new fingerprint.
        Assert.Equal("87006964fa6996448255aea6f157065a9039385af90c366565558edfe910ada0", Convert.ToHexStringLower(SHA256.HashData(MemoryMarshal.AsBytes<int>(numbers))));
    }

    [Fact]
    public void CheckedIsTheOnlyWayToAMachine()
    {
        const BindingFlags all = BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.Instance | BindingFlags.Static | BindingFlags.DeclaredOnly;
        Assert.All(typeof(Machine).GetConstructors(all), c => Assert.True(c.IsPrivate));
        Assert.Empty(typeof(Machine).GetNestedTypes(all));
        Assert.Empty(typeof(Machine).Assembly.GetCustomAttributes<InternalsVisibleToAttribute>());
        Assert.Equal([nameof(Machine.Checked)], typeof(Machine).Assembly.GetTypes().SelectMany(t => t.GetMethods(all)).Where(m => m.ReturnType == typeof(Machine)).Select(m => m.Name));
    }

    [Fact]
    public void OneOtherNumberIsEnoughForAWrongTheorem()
    {
        int[] numbers = Machines.Numbers("Code");
        Assert.False(Accepts(Machines.With(numbers)));
        Assert.NotEqual(numbers[ComparisonWithItself - 1], numbers[ComparisonWithItself]);
        numbers[ComparisonWithItself] = numbers[ComparisonWithItself - 1];
        Assert.True(Accepts(Machines.With(numbers)));
    }

    /// <summary>Whether a machine declares the wrong theorem.</summary>
    private static bool Accepts(Diesis.Rules.Rules machine)
    {
        var trees = new Trees(machine);
        (int? pins, List<int> declarations) = TreeFile.Read(trees, Path.Combine(AppContext.BaseDirectory, "prelude.trees"));
        string path = Path.GetTempFileName();
        File.WriteAllLines(path, WrongTheorem);
        declarations.AddRange(ExportFile.Read(trees, path));
        File.Delete(path);
        machine.UsePins(pins!.Value);
        return declarations.TrueForAll(declaration => machine.Declare(declaration) == 0);
    }
}
