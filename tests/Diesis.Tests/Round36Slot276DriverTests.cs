// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Text.RegularExpressions;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// In the Arena's mode a family is admitted before what it reads was checked, once the threads
/// are needed. A file is accepted only if all of that passes too.
/// </summary>
public abstract class Round36Slot276DriverTestsBase(ValueKernelClassGuard guard) : DualKernelTestBase(guard)
{
    private const string Again = "Checking again on one thread.";
    private readonly string _dir = Directory.CreateTempSubdirectory("diesis-order-").FullName;

    private const string Steps = "DIESIS_FIRST_THREAD_STEPS";

    protected override void DisposeCore()
    {
        Environment.SetEnvironmentVariable(Steps, null);
        Directory.Delete(_dir, recursive: true);
    }

    private static readonly string[] Names =
        [.. new[] { "A", "a", "x", "y", "B", "rec", "u", "motive", "t", "C", "rec", "unread" }
            .Select((s, i) => $$$"""{"in":{{{i + 1}}},"str":{"pre":{{{(i == 5 ? 5 : i == 10 ? 10 : 0)}}},"str":"{{{s}}}"}}""")];

    private static string Def(int name, int value)
        => $$$"""{"def":{"all":[{{{name}}}],"hints":"abbrev","levelParams":[],"name":{{{name}}},"safety":"safe","type":1,"value":{{{value}}}}}""";

    // inductive T : <type>, without constructors, and its recursor, with terms from the id given on.
    private static IEnumerable<string> Empty(int name, int rec, int type, int id) =>
    [
        $$$"""{"ie":{{{id}}},"const":{"name":{{{name}}},"us":[]}}""",
        $$$"""{"ie":{{{id + 1}}},"forallE":{"binderInfo":"default","body":7,"name":9,"type":{{{id}}}}}""",
        $$$"""{"ie":{{{id + 2}}},"forallE":{"binderInfo":"default","body":10,"name":9,"type":{{{id}}}}}""",
        $$$"""{"ie":{{{id + 3}}},"forallE":{"binderInfo":"implicit","body":{{{id + 2}}},"name":8,"type":{{{id + 1}}}}}""",
        $$$"""{"inductive":{"ctors":[],"recs":[{"all":[{{{name}}}],"isUnsafe":false,"k":false,"levelParams":[7],"name":{{{rec}}},"numIndices":0,"numMinors":0,"numMotives":1,"numParams":0,"rules":[],"type":{{{id + 3}}}}],"types":[{"all":[{{{name}}}],"ctors":[],"isRec":false,"isReflexive":false,"isUnsafe":false,"levelParams":[],"name":{{{name}}},"numIndices":0,"numNested":0,"numParams":0,"type":{{{type}}}}]}}""",
    ];

    // A : Type, a : A, y := a, C : Type without constructors, x : A := <valueOfX>, and
    // B : (fun _ : A => Type) x. With `endless`, x : Type := x and B : x. C and B read what is before them.
    private string Write(int valueOfX = 3, bool endless = false)
    {
        string[] lines =
        [
            ProfileFixtures.Header, .. Names,
            """{"il":1,"succ":0}""", """{"il":2,"param":7}""",
            """{"ie":0,"sort":1}""", """{"ie":1,"const":{"name":1,"us":[]}}""", """{"ie":2,"const":{"name":2,"us":[]}}""",
            """{"ie":3,"const":{"name":4,"us":[]}}""", """{"ie":4,"const":{"name":3,"us":[]}}""",
            """{"axiom":{"isUnsafe":false,"levelParams":[],"name":1,"type":0}}""",
            """{"axiom":{"isUnsafe":false,"levelParams":[],"name":2,"type":1}}""",
            Def(4, 2),
            """{"ie":5,"lam":{"binderInfo":"default","body":0,"name":3,"type":1}}""",
            """{"ie":6,"app":{"arg":4,"fn":5}}""",
            """{"ie":7,"sort":2}""", """{"ie":8,"bvar":0}""", """{"ie":9,"bvar":1}""", """{"ie":10,"app":{"arg":8,"fn":9}}""",
            .. Empty(10, 11, 0, 11),
            Def(3, endless ? 4 : valueOfX).Replace("\"type\":1", endless ? "\"type\":0" : "\"type\":1", StringComparison.Ordinal),
            .. Empty(5, 6, endless ? 4 : 6, 15),
        ];
        string text = string.Join('\n', lines) + "\n";
        if (LeanProfile.Renovated)
            text = text.Replace("\"isReflexive\":false", "\"isImpredicative\":false,\"isK\":false,\"hasProjections\":false,\"hasEta\":false,\"hasLargeElim\":true", StringComparison.Ordinal);
        string path = Path.Combine(_dir, "file.ndjson");
        File.WriteAllText(path, text);
        return path;
    }

    private (int Exit, string Out, string Err) Run(string? steps, params string[] args)
    {
        Environment.SetEnvironmentVariable(Steps, steps);
        try { return Cli.RunWithKernel(UseValueChecker, args); }
        finally { Environment.SetEnvironmentVariable(Steps, null); }
    }

    private static List<string> Counts(string output)
        => [.. Regex.Matches(output, @"^(?:(?:Checked|Assumed|Failed|Budget) +[\d,]+|VERDICT .*)", RegexOptions.Multiline).Select(m => m.Value)];

    [Fact]
    public void A_valid_file_is_accepted_with_its_last_family_admitted_ahead()
    {
        string path = Write();
        (int single, string reference, _) = Run(null, "--check-export", path);
        (int exit, string output, _) = Run("1", "--arena-export", path, "--jobs", "8");
        Assert.Equal((0, 0), (single, exit));
        Assert.DoesNotContain(Again, output, StringComparison.Ordinal);
        Assert.Equal(Counts(reference), Counts(output));

        // The first step uses up the share of the first thread. So B goes before the check of x.
        Assert.Contains("4 declarations registered and 2 inductive types", output, StringComparison.Ordinal);
        if (UseValueChecker) Assert.Contains("3 of the declarations were checked first", output, StringComparison.Ordinal);
    }

    [Theory]
    [InlineData(1, false)] // x := A is no A, and nothing in the admission of B shows it
    [InlineData(4, false)] // x : A := x
    [InlineData(0, true)]  // x : Type := x, which the admission of B unfolds without end
    public void A_family_admitted_ahead_does_not_make_what_it_read_valid(int valueOfX, bool endless)
    {
        string path = Write(valueOfX, endless);
        (int single, string reference, _) = Run(null, "--check-export", path);
        (int exit, string output, _) = Run("1", "--arena-export", path, "--jobs", "8");
        Assert.Equal((1, 1), (single, exit));
        int at = output.IndexOf(Again, StringComparison.Ordinal);
        Assert.True(at >= 0);
        Assert.DoesNotContain("VERDICT", output[..at], StringComparison.Ordinal);
        Assert.Equal(Counts(reference), Counts(output[at..]));
    }
}

public sealed class Round36Slot276DriverTests(ValueKernelClassGuard guard) : Round36Slot276DriverTestsBase(guard)
{
    protected override bool UseValueChecker => true;
}

public sealed class Round36Slot276DriverTests_TermKernel(ValueKernelClassGuard guard) : Round36Slot276DriverTestsBase(guard)
{
    protected override bool UseValueChecker => false;
}
