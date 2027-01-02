// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Globalization;
using System.IO;
using System.Linq;
using System.Text.RegularExpressions;
using Diesis.Cli;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// A check on several threads starts on the thread that admits and goes on to the others only when the
/// file has taken enough steps. Where a declaration is checked must change no verdict, no
/// count and no exit status, wherever the change from one thread to several falls. And the command of
/// the Arena has to check a file as every other command does.
/// </summary>
public abstract class ArenaFirstThreadTestsBase(ValueKernelClassGuard guard) : DualKernelTestBase(guard)
{
    private const string Steps = "DIESIS_FIRST_THREAD_STEPS";
    private const string Again = "Checking again on one thread.";
    private const int Definitions = 200;

    // A : Type, a : A, and the terms `A` and `a`.
    private static readonly string[] Prefix =
    [
        ProfileFixtures.Header,
        """{"in":1,"str":{"pre":0,"str":"A"}}""",
        """{"in":2,"str":{"pre":0,"str":"a"}}""",
        """{"il":1,"succ":0}""",
        """{"ie":0,"sort":1}""",
        """{"ie":1,"const":{"name":1,"us":[]}}""",
        """{"ie":2,"const":{"name":2,"us":[]}}""",
        """{"axiom":{"isUnsafe":false,"levelParams":[],"name":1,"type":0}}""",
        """{"axiom":{"isUnsafe":false,"levelParams":[],"name":2,"type":1}}""",
    ];

    private readonly string _dir = Directory.CreateTempSubdirectory("diesis-first-").FullName;

    protected override void DisposeCore()
    {
        CheckExport.BeforeRoundForTesting = null;
        CheckExport.ValueRoomForTesting = null;
        CheckExport.FirstThreadMsForTesting = null;
        CheckExport.FirstThreadStepsForTesting = null;
        Environment.SetEnvironmentVariable(Steps, null);
        Directory.Delete(_dir, recursive: true);
    }

    private (int Exit, string Out, string Err) Run(string? steps, params string[] args)
    {
        Environment.SetEnvironmentVariable(Steps, steps);
        try { return Cli.RunWithKernel(UseValueChecker, args); }
        finally { Environment.SetEnvironmentVariable(Steps, null); }
    }

    private string WriteLines(string name, IEnumerable<string> lines)
    {
        string path = Path.Combine(_dir, name);
        File.WriteAllText(path, string.Join('\n', lines) + "\n");
        return path;
    }

    // d0 : A := a, and so on. The one named by `bad` states the type A as its value.
    private string WriteDefinitions(int bad)
    {
        var lines = new List<string>(Prefix);
        for (int i = 0; i < Definitions; i++)
        {
            int name = i + 3;
            int value = i == bad ? 1 : 2;
            lines.Add($$$"""{"in":{{{name}}},"str":{"pre":0,"str":"d{{{i}}}"}}""");
            lines.Add($$$"""{"def":{"all":[{{{name}}}],"hints":"abbrev","levelParams":[],"name":{{{name}}},"safety":"safe","type":1,"value":{{{value}}} }}""");
        }
        return WriteLines("definitions.ndjson", lines);
    }

    private static List<string> Counts(string output)
    {
        var found = new List<string>();
        foreach (Match m in Regex.Matches(
            output, @"^(?:(?:Checked|Assumed|Failed|Budget) +[\d,]+|VERDICT .*)", RegexOptions.Multiline | RegexOptions.CultureInvariant))
            found.Add(m.Value);
        Assert.Equal(5, found.Count);
        return found;
    }

    [Theory]
    [InlineData("0")]          // threads from the first round on, as before
    [InlineData("1")]          // one declaration on the first thread
    [InlineData("150")]        // the change falls inside the file
    [InlineData(null)]         // the limit of the program
    [InlineData("9223372036854775807")] // never
    public void Where_the_threads_start_changes_no_count(string? steps)
    {
        string path = Path.Combine(_dir, "prelude.ndjson");
        File.WriteAllText(path, LeanCorePrelude.Text());

        (int single, string reference, _) = Run(null, "--check-export", path);
        (int exit, string output, _) = Run(steps, "--arena-export", path, "--jobs", "4");

        Assert.Equal(0, single);
        Assert.Equal(0, exit);
        Assert.Contains("checking on 4 threads", output, StringComparison.Ordinal);
        Assert.DoesNotContain(Again, output, StringComparison.Ordinal);
        Assert.Equal(Counts(reference), Counts(output));
    }

    [Theory]
    [InlineData(0)]
    [InlineData(1)]
    [InlineData(100)]
    [InlineData(Definitions - 1)]
    public void A_declaration_that_is_not_valid_is_rejected_on_either_side_of_the_change(int bad)
    {
        string path = WriteDefinitions(bad);
        (int single, string reference, _) = Run(null, "--check-export", path);
        Assert.Equal(1, single);

        foreach (string? steps in (string?[])["0", "1", "50", "150", null])
        {
            (int exit, string output, _) = Run(steps, "--arena-export", path, "--jobs", "4");
            Assert.Equal(1, exit);
            int at = output.IndexOf(Again, StringComparison.Ordinal);
            Assert.True(at >= 0, "the check on several threads can only accept");
            Assert.DoesNotContain("VERDICT", output[..at], StringComparison.Ordinal);
            Assert.Equal(Counts(reference), Counts(output[at..]));
            // A run that does not accept keeps the whole report.
            Assert.Contains("Failures by cause:", output, StringComparison.Ordinal);
            Assert.Contains("deepest IsDefEq nesting", output, StringComparison.Ordinal);
        }
    }

    [Fact]
    public void The_limit_decides_which_threads_check()
    {
        string path = WriteDefinitions(bad: -1);

        // Every definition takes at least one step, so a limit of one leaves the rest of the
        // round to the threads.
        foreach ((string steps, bool several) in ((string, bool)[])[("0", true), ("1", true), ("9223372036854775807", false)])
        {
            int before = CheckExport.RoundThreadsStarted;
            (int exit, string output, _) = Run(steps, "--arena-export", path, "--jobs", "4");
            Assert.Equal(0, exit);
            Assert.DoesNotContain(Again, output, StringComparison.Ordinal);
            Assert.Equal(several, CheckExport.RoundThreadsStarted > before);
        }
    }

    // The run as the program makes it, with what the threads did: for each round whether it was the last, what the tables of its
    // workers were made for, and the line that says what was checked before an admission.
    private (int Exit, List<string> Way) Way(string? steps, params string[] args)
    {
        var way = new List<string>();
        int before = CheckExport.RoundThreadsStarted;
        CheckExport.BeforeRoundForTesting = (last, checker) => way.Add($"last {last}, short {checker.ShortRounds}, room {checker.ValueRoom}, terms {checker.ForkRunTerms}");
        Environment.SetEnvironmentVariable(Steps, steps);
        try
        {
            (int exit, string output, _) = Cli.WithKernel(UseValueChecker, () => Cli.RunAsUsual(args));
            way.Add($"threads started {CheckExport.RoundThreadsStarted - before} times");
            way.AddRange(Regex.Matches(output, @"^.*declarations registered and.*$", RegexOptions.Multiline).Select(static m => Regex.Replace(m.Value, @"[\d.]+s", "")));
            way.AddRange(Counts(output[Math.Max(0, output.IndexOf(Again, StringComparison.Ordinal))..]));
            way.Add(output.Contains(Again, StringComparison.Ordinal) ? "again on one thread" : "once");
            return (exit, way);
        }
        finally
        {
            Environment.SetEnvironmentVariable(Steps, null);
            CheckExport.BeforeRoundForTesting = null;
        }
    }

    /// <summary>What is measured in the Arena has to be the check that everybody gets.</summary>
    [Theory]
    [InlineData(null, null)]
    [InlineData("0", null)]
    [InlineData("1", null)]
    [InlineData("150", null)]
    [InlineData(null, 1 << 21)] // the sessions of a large file
    [InlineData("0", 1 << 21)]
    [InlineData("1", 1 << 21)]
    public void The_command_of_the_Arena_checks_a_file_as_the_plain_one_does(string? steps, int? room)
    {
        CheckExport.FirstThreadMsForTesting = long.MaxValue;
        CheckExport.ValueRoomForTesting = room;
        string prelude = Path.Combine(_dir, "prelude.ndjson");
        File.WriteAllText(prelude, LeanCorePrelude.Text());
        foreach ((Func<string> write, int expected) in ((Func<string>, int)[])[(() => prelude, 0), (() => WriteDefinitions(bad: -1), 0), (() => WriteDefinitions(bad: 100), 1)])
        {
            string path = write();
            (int plain, List<string> way) = Way(steps, "--check-export", path, "--jobs", "4");
            (int arena, List<string> wayInArena) = Way(steps, "--arena-export", path, "--jobs", "4");
            Assert.Equal((expected, expected), (plain, arena));
            Assert.Equal(way, wayInArena);
        }
    }

    [Theory]
    [InlineData("--check-export")]
    [InlineData("--arena-export")]
    public void A_small_file_is_finished_by_the_first_thread(string command)
    {
        string path = WriteDefinitions(bad: -1);
        CheckExport.FirstThreadMsForTesting = long.MaxValue;

        int before = CheckExport.RoundThreadsStarted;
        Assert.Equal(0, Cli.WithKernel(UseValueChecker, () => Cli.RunAsUsual(command, path, "--jobs", "4")).Exit);
        Assert.Equal(before, CheckExport.RoundThreadsStarted);
        Assert.Equal(0, Run("0", command, path, "--jobs", "4").Exit);
        Assert.True(CheckExport.RoundThreadsStarted > before);
    }

    /// <summary>
    /// A worker clears its whole table of values after each round. With the tables of a long session,
    /// the short rounds before the last cost Mathlib a quarter more processor time.
    /// </summary>
    [Fact]
    public void Only_the_last_round_has_the_tables_of_a_long_session()
    {
        // Every round is handed out from its start, so there are short ones.
        CheckExport.FirstThreadStepsForTesting = 0;
        string path = Path.Combine(_dir, "rounds.ndjson");
        File.WriteAllText(path, LeanCorePrelude.Text());
        var rounds = new List<(bool Last, bool Short)>();
        CheckExport.BeforeRoundForTesting = (last, checker) => rounds.Add((last, checker.ShortRounds));

        // A file with sessions of the usual length keeps its tables from round to round.
        Assert.Equal(0, Run(null, "--check-export", path, "--jobs", "2").Exit);
        Assert.True(rounds.Count > 2);
        Assert.All(rounds, r => Assert.False(r.Short));

        rounds.Clear();
        CheckExport.ValueRoomForTesting = 1 << 21;
        (int exit, string output, _) = Run(null, "--check-export", path, "--jobs", "2");
        Assert.Equal(0, exit);
        Assert.DoesNotContain(Again, output, StringComparison.Ordinal);
        // The last round of this file is so short that the first thread checks it.
        Assert.True(rounds.Count > 2);
        // Only the value kernel has such sessions.
        Assert.All(rounds, r => Assert.Equal((false, UseValueChecker), r));

        rounds.Clear();
        Assert.Equal(0, Run(null, "--check-export", WriteDefinitions(bad: -1), "--jobs", "2").Exit);
        Assert.Equal([(true, false)], rounds);

        // As a file is checked otherwise, no short round comes before the last one once the threads are needed.
        CheckExport.FirstThreadStepsForTesting = null;
        foreach (string command in (string[])["--check-export", "--arena-export"])
        {
            rounds.Clear();
            Environment.SetEnvironmentVariable(Steps, "1");
            Assert.Equal(0, Cli.WithKernel(UseValueChecker, () => Cli.RunAsUsual(command, path, "--jobs", "2")).Exit);
            Assert.NotEmpty(rounds);
            if (UseValueChecker) Assert.Equal([(true, false)], rounds);
        }
    }

    [Theory]
    [InlineData("-1")]
    [InlineData("many")]
    [InlineData("")]
    public void A_limit_that_is_not_a_number_is_a_usage_error(string steps)
    {
        string path = WriteDefinitions(bad: -1);
        (int exit, string output, string error) = Run(steps, "--arena-export", path, "--jobs", "4");
        Assert.Equal(CheckExport.ExitUsage, exit);
        Assert.Contains(Steps, error, StringComparison.Ordinal);
        Assert.DoesNotContain("VERDICT", output, StringComparison.Ordinal);
    }
}

public sealed class ArenaFirstThreadTests(ValueKernelClassGuard guard) : ArenaFirstThreadTestsBase(guard)
{
    protected override bool UseValueChecker => true;
}

public sealed class ArenaFirstThreadTests_TermKernel(ValueKernelClassGuard guard) : ArenaFirstThreadTestsBase(guard)
{
    protected override bool UseValueChecker => false;
}
