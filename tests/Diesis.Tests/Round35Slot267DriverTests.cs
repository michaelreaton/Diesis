// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Text.RegularExpressions;
using Diesis.Cli;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// In the Arena's mode every declaration that some admission of the file can reach is checked
/// before the next admission. That changes the rounds and neither a verdict nor a count.
/// </summary>
public abstract class Round35Slot267DriverTestsBase(ValueKernelClassGuard guard) : DualKernelTestBase(guard)
{
    private const string Again = "Checking again on one thread.";
    private readonly string _dir = Directory.CreateTempSubdirectory("diesis-order-").FullName;

    protected override void DisposeCore() => Directory.Delete(_dir, recursive: true);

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

    // A : Type, a : A, y := a, unread := a, C : Type without constructors, x := y, and
    // B : (fun _ : A => Type) x. Only the admission of B reads any of the definitions.
    private string Write(int valueOfY = 2, int valueOfUnread = 2, bool constantsFirst = false)
    {
        string constY = """{"ie":3,"const":{"name":4,"us":[]}}""", constX = """{"ie":4,"const":{"name":3,"us":[]}}""";
        string[] lines =
        [
            ProfileFixtures.Header, .. Names,
            """{"il":1,"succ":0}""", """{"il":2,"param":7}""",
            """{"ie":0,"sort":1}""", """{"ie":1,"const":{"name":1,"us":[]}}""", """{"ie":2,"const":{"name":2,"us":[]}}""",
            .. constantsFirst ? new[] { """{"ie":3,"const":{"name":3,"us":[]}}""", """{"ie":4,"const":{"name":4,"us":[]}}""" } : [constY, constX],
            """{"axiom":{"isUnsafe":false,"levelParams":[],"name":1,"type":0}}""",
            """{"axiom":{"isUnsafe":false,"levelParams":[],"name":2,"type":1}}""",
            Def(4, valueOfY), Def(12, valueOfUnread),
            """{"ie":5,"lam":{"binderInfo":"default","body":0,"name":3,"type":1}}""",
            $$$"""{"ie":6,"app":{"arg":{{{(constantsFirst ? 3 : 4)}}},"fn":5}}""",
            """{"ie":7,"sort":2}""", """{"ie":8,"bvar":0}""", """{"ie":9,"bvar":1}""", """{"ie":10,"app":{"arg":8,"fn":9}}""",
            .. Empty(10, 11, 0, 11),
            Def(3, constantsFirst ? 4 : 3),
            .. Empty(5, 6, 6, 15),
        ];
        string text = string.Join('\n', lines) + "\n";
        if (LeanProfile.Renovated)
            text = text.Replace("\"isReflexive\":false", "\"isImpredicative\":false,\"isK\":false,\"hasProjections\":false,\"hasEta\":false,\"hasLargeElim\":true", StringComparison.Ordinal);
        string path = Path.Combine(_dir, "file.ndjson");
        File.WriteAllText(path, text);
        return path;
    }

    private (int Exit, string Out, string Err) Run(params string[] args) => Cli.RunWithKernel(UseValueChecker, args);

    private static List<string> Counts(string output)
        => [.. Regex.Matches(output, @"^(?:(?:Checked|Assumed|Failed|Budget) +[\d,]+|VERDICT .*)", RegexOptions.Multiline).Select(m => m.Value)];

    [Theory]
    [InlineData(false)]
    [InlineData(true)] // the terms name x and y before their values: no sweep, the order of before
    public void What_a_later_admission_reads_is_checked_before_the_next_one(bool constantsFirst)
    {
        string path = Write(constantsFirst: constantsFirst);
        (int single, string reference, _) = Run("--check-export", path);
        // The usual number of steps, said here so that the clock has no part in it: on a busy machine
        // the first thread's second can be over before its steps are, and the rounds are others.
        const string Steps = "DIESIS_FIRST_THREAD_STEPS";
        string? before = Environment.GetEnvironmentVariable(Steps);
        Environment.SetEnvironmentVariable(Steps, CheckExport.DefaultFirstThreadSteps.ToString(System.Globalization.CultureInfo.InvariantCulture));
        (int Exit, string Out, string Err) run;
        try { run = Run("--arena-export", path, "--jobs", "8"); }
        finally { Environment.SetEnvironmentVariable(Steps, before); }
        (int exit, string output, _) = run;
        Assert.Equal((0, 0), (single, exit));
        Assert.DoesNotContain(Again, output, StringComparison.Ordinal);
        Assert.Equal(Counts(reference), Counts(output));

        // A, a and y go before C, which reads none of them, and x before B. The definition no
        // admission reads waits for the last round.
        int rounds = UseValueChecker && !constantsFirst ? 2 : 1;
        Assert.Contains($"5 declarations registered and 2 inductive types", output, StringComparison.Ordinal);
        Assert.Contains($"4 of the declarations were checked first", output, StringComparison.Ordinal);
        Assert.Contains($"4 in {rounds} rounds on this one", output, StringComparison.Ordinal);
    }

    [Theory]
    [InlineData(1, 2)] // y := A, which an admission waits for
    [InlineData(2, 1)] // unread := A, which none does
    public void A_wrong_declaration_is_rejected_as_on_one_thread(int valueOfY, int valueOfUnread)
    {
        string path = Write(valueOfY, valueOfUnread);
        (int single, string reference, _) = Run("--check-export", path);
        (int exit, string output, _) = Run("--arena-export", path, "--jobs", "8");
        Assert.Equal((1, 1), (single, exit));
        int at = output.IndexOf(Again, StringComparison.Ordinal);
        Assert.True(at >= 0);
        Assert.DoesNotContain("VERDICT", output[..at], StringComparison.Ordinal);
        Assert.Equal(Counts(reference), Counts(output[at..]));
    }
}

public sealed class Round35Slot267DriverTests(ValueKernelClassGuard guard) : Round35Slot267DriverTestsBase(guard)
{
    protected override bool UseValueChecker => true;
}

public sealed class Round35Slot267DriverTests_TermKernel(ValueKernelClassGuard guard) : Round35Slot267DriverTestsBase(guard)
{
    protected override bool UseValueChecker => false;
}
