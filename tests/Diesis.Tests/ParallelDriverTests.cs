// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Diagnostics;
using System.IO;
using System.Linq;
using System.Text.RegularExpressions;
using System.Threading;
using System.Threading.Tasks;
using Diesis.Cli;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// The driver with several threads, through the real entry point: it accepts what the
/// single-threaded check accepts, with the same counts, and for every other file its answer
/// is the single-threaded check's own, because that check is run again.
/// </summary>
/// <remarks>
/// The entry point writes to the process console, which is redirected for each run. The test
/// assembly runs serially (see AssemblyInfo.cs), so no other test writes there meanwhile.
/// </remarks>
public abstract class ParallelDriverTestsBase(ValueKernelClassGuard guard) : DualKernelTestBase(guard)
{
    private static string Header => ProfileFixtures.Header;

    private const string Again = "Checking again on one thread.";

    // A : Type, a : A, and the terms `A`, `a`, `x`, `y`.
    private static readonly string[] Prefix =
    [
        Header,
        """{"in":1,"str":{"pre":0,"str":"A"}}""",
        """{"in":2,"str":{"pre":0,"str":"a"}}""",
        """{"in":3,"str":{"pre":0,"str":"x"}}""",
        """{"in":4,"str":{"pre":0,"str":"y"}}""",
        """{"il":1,"succ":0}""",
        """{"ie":0,"sort":1}""",
        """{"ie":1,"const":{"name":1,"us":[]}}""",
        """{"ie":2,"const":{"name":2,"us":[]}}""",
        """{"ie":3,"const":{"name":3,"us":[]}}""",
        """{"ie":4,"const":{"name":4,"us":[]}}""",
        """{"axiom":{"isUnsafe":false,"levelParams":[],"name":1,"type":0}}""",
        """{"axiom":{"isUnsafe":false,"levelParams":[],"name":2,"type":1}}""",
    ];

    private const string XIsY =
        """{"def":{"all":[3],"hints":"abbrev","levelParams":[],"name":3,"safety":"safe","type":1,"value":4}}""";

    private const string XIsX =
        """{"def":{"all":[3],"hints":"abbrev","levelParams":[],"name":3,"safety":"safe","type":1,"value":3}}""";

    private const string YIsA =
        """{"def":{"all":[4],"hints":"abbrev","levelParams":[],"name":4,"safety":"safe","type":1,"value":2}}""";

    private const string YIsTheType =
        """{"def":{"all":[4],"hints":"abbrev","levelParams":[],"name":4,"safety":"safe","type":1,"value":1}}""";

    private readonly string _dir = Directory.CreateTempSubdirectory("diesis-jobs-").FullName;

    protected override void DisposeCore()
    {
        CheckExport.BeforeDeclarationForTesting = null;
        Environment.SetEnvironmentVariable("DIESIS_JOBS", null);
        Environment.SetEnvironmentVariable("DIESIS_FUEL", null);
        Directory.Delete(_dir, recursive: true);
    }

    /// <summary>Fails once, at the line that says how many declarations are checked, if a thread of the round writes it.</summary>
    private sealed class ReportThatFailsOnce : StringWriter
    {
        public bool HasFailed { get; private set; }

        public override void WriteLine(string? value)
        {
            if (!HasFailed && Thread.CurrentThread.IsBackground && value?.Contains("declarations checked on up to", StringComparison.Ordinal) == true)
            {
                HasFailed = true;
                throw new IOException("the report cannot be written");
            }
            base.WriteLine(value);
        }
    }

    /// <summary>
    /// The threads count 64 checked declarations at a time, and each counts what it has left when it is finished. The last of them says
    /// that 25,000 are checked. An exception there must end the check on several threads, and not the process. Where that is the thread
    /// that began, it is caught in any case, so the file is checked until it is another one.
    /// </summary>
    [Fact]
    public void A_report_that_fails_when_a_thread_is_finished_ends_only_the_check_on_several_threads()
    {
        const int Checked = 25_000;
        var lines = new List<string> { Header, """{"il":1,"succ":0}""", """{"ie":0,"sort":1}""" };
        for (int i = 1; i <= Checked; i++)
        {
            lines.Add($$$"""{"in":{{{i}}},"str":{"pre":0,"str":"d{{{i}}}"}}""");
            lines.Add($$$"""{"axiom":{"isUnsafe":false,"levelParams":[],"name":{{{i}}},"type":0}}""");
        }
        string path = WriteExport("counted.ndjson", [.. lines]);
        TextWriter before = Console.Out;
        for (int turn = 0; turn < 100; turn++)
        {
            using var report = new ReportThatFailsOnce { NewLine = "\n" };
            Console.SetOut(report);
            try { Assert.Equal(0, WithKernel(() => CheckExport.Run(path, 10, jobs: 3))); }
            finally { Console.SetOut(before); }
            Assert.Equal(report.HasFailed, report.ToString().Contains(Again, StringComparison.Ordinal));
            if (report.HasFailed) return;
        }
        Assert.Fail("No other thread was the last one in 100 turns.");
    }

    private string WriteExport(string name, params string[] lines)
    {
        string path = Path.Combine(_dir, name);
        string text = string.Join('\n', lines) + "\n";
        if (LeanProfile.Renovated)
            text = text.Replace("\"isReflexive\":false", "\"isImpredicative\":false,\"isK\":false,\"hasProjections\":false,\"hasEta\":false,\"hasLargeElim\":true", StringComparison.Ordinal);
        File.WriteAllText(path, text);
        return path;
    }

    private (int Exit, string Out, string Err) Run(params string[] args)
        => Cli.RunWithKernel(UseValueChecker, args);

    private int WithKernel(Func<int> run) => Cli.WithKernel(UseValueChecker, run);

    /// <summary>
    /// What a run reports about the file: every line that is a count or a verdict. The lines
    /// left out say how much work, time and memory the run took.
    /// </summary>
    private static List<string> Results(string output)
    {
        string[] kept =
        [
            "Checked ", "Assumed ", "Failed ", "Budget ", "Inductives checked", "Recursors matched",
            "Recursors differing", "Recursor rules", "K flag", "Eta flag", "Structures ", "Built-ins ",
            "Sample verified theorem", "  rests on", "    ", "VERDICT", "Failures by cause", "Examples",
            "REJECTED", "DECLINED",
        ];
        var lines = new List<string>();
        foreach (string line in output.Split('\n'))
            foreach (string start in kept)
                if (line.StartsWith(start, StringComparison.Ordinal))
                {
                    lines.Add(line);
                    break;
                }

        return lines;
    }

    /// <summary>The part of the output a run on several threads gives after it gave up on them.</summary>
    private static string AfterTheSecondStart(string output)
    {
        int at = output.IndexOf(Again, StringComparison.Ordinal);
        Assert.True(at >= 0, "the check on several threads was expected to be abandoned");
        return output[(at + Again.Length)..];
    }

    // ---- accepted -------------------------------------------------------

    [Fact]
    public void A_valid_file_is_accepted_on_several_threads()
    {
        string path = WriteExport("valid.ndjson", [.. Prefix, YIsA, XIsY]);

        (int exit, string output, _) = Run("--check-export", path, "--jobs", "4");

        Assert.Equal(0, exit);
        Assert.Contains("checking on 4 threads", output, StringComparison.Ordinal);
        Assert.DoesNotContain(Again, output, StringComparison.Ordinal);
        Assert.EndsWith("VERDICT   accepted: every declaration was checked\n", output, StringComparison.Ordinal);

        (int single, string reference, _) = Run("--check-export", path);
        Assert.Equal(0, single);
        Assert.DoesNotContain("threads", reference, StringComparison.Ordinal);
        Assert.Equal(Results(reference), Results(output));
    }

    [Theory]
    [InlineData(17)]
    [InlineData(1024)]
    public void A_bad_declaration_in_a_large_round_forces_sequential_replay(int bad)
    {
        var lines = new List<string>(Prefix);
        for (int i = 0; i <= 1024; i++)
        {
            int name = i + 5;
            lines.Add($$$"""{"in":{{{name}}},"str":{"pre":0,"str":"d{{{i}}}"}}""");
            int value = i == bad ? 1 : 2; // A : Type is not an inhabitant of A.
            lines.Add($$$"""{"def":{"all":[{{{name}}}],"hints":"abbrev","levelParams":[],"name":{{{name}}},"safety":"safe","type":1,"value":{{{value}}} }}""");
        }
        string path = WriteExport("large-round.ndjson", [.. lines]);
        (int single, string reference, _) = Run("--check-export", path);
        (int exit, string output, _) = Run("--check-export", path, "--jobs", "4");

        Assert.Equal(1, single);
        Assert.Contains("VERDICT   rejected: 1 declaration(s) are not valid", reference, StringComparison.Ordinal);
        Assert.Equal(single, exit);
        Assert.Equal(Results(reference), Results(AfterTheSecondStart(output)));
    }

    // On threads, declarations that are only registered are taken in a loop of their own, up to the
    // last one of the file, and one at a time where a test looks at each. Both ways end with the same counts.
    [Theory]
    [InlineData(1)]
    [InlineData(2)]
    [InlineData(3)]
    [InlineData(4)]
    public void Declarations_registered_in_a_run_or_one_at_a_time_give_the_same_counts(int count)
    {
        string[] lines = [.. Prefix, YIsA, XIsY];
        string path = WriteExport("counted.ndjson", lines[..^(4 - count)]);

        (int single, string reference, _) = Run("--check-export", path);
        (int run, string together, _) = Run("--check-export", path, "--jobs", "4");
        int seen = 0;
        CheckExport.BeforeDeclarationForTesting = _ => seen++;
        (int each, string oneByOne, _) = Run("--check-export", path, "--jobs", "4");

        Assert.Equal((0, 0, 0), (single, run, each));
        Assert.Equal(count, seen);
        foreach (string output in (string[])[together, oneByOne])
        {
            Assert.Contains("checking on 4 threads", output, StringComparison.Ordinal);
            Assert.DoesNotContain(Again, output, StringComparison.Ordinal);
            Assert.Equal(Results(reference), Results(output));
        }
    }

    // Threads count what they checked many at a time. Every 25,000 are still said once, with that number.
    [Fact]
    public void Every_25000_declarations_checked_are_reported_once()
    {
        var lines = new List<string>(Prefix);
        for (int i = 0; i < 50_100; i++)
        {
            int name = i + 5;
            lines.Add($$$"""{"in":{{{name}}},"str":{"pre":0,"str":"d{{{i}}}"}}""");
            lines.Add($$$"""{"axiom":{"isUnsafe":false,"levelParams":[],"name":{{{name}}},"type":1}}""");
        }
        string path = WriteExport("many.ndjson", [.. lines]);

        (int exit, string output, _) = Run("--check-export", path, "--jobs", "3");

        Assert.Equal(0, exit);
        string[] said = [.. Regex.Matches(output, @"\.\. *([\d,.]+) declarations checked on up to 3 threads").Select(m => m.Groups[1].Value)];
        Assert.Equal([$"{25_000:N0}", $"{50_000:N0}"], said.Order(StringComparer.Ordinal));
    }

    [Theory]
    [InlineData(2)]
    [InlineData(3)]
    [InlineData(8)]
    public void Leans_own_built_ins_are_accepted_with_the_same_counts_on_any_number_of_threads(int jobs)
    {
        // Inductive types with their recursors, structures, quotients, every built-in and a
        // few thousand definitions and theorems from Lean's core library.
        string path = Path.Combine(_dir, "prelude.ndjson");
        File.WriteAllText(path, LeanCorePrelude.Text());

        (int single, string reference, _) = Run("--check-export", path);
        (int exit, string output, _) = Run("--check-export", path, "--jobs", jobs.ToString());

        Assert.Equal(0, single);
        Assert.Equal(0, exit);
        Assert.Contains($"checking on {jobs} threads", output, StringComparison.Ordinal);
        Assert.DoesNotContain(Again, output, StringComparison.Ordinal);
        List<string> expected = Results(reference);
        Assert.Contains(expected, line => line.StartsWith("Built-ins ", StringComparison.Ordinal));
        Assert.Equal(expected, Results(output));
    }

    // ---- not accepted: the single-threaded check answers ----------------

    [Theory]
    [InlineData(XIsY, YIsA)]        // x names y, which comes after it
    [InlineData(XIsX, YIsA)]        // x names itself
    [InlineData(YIsTheType, XIsY)]  // y is not valid; x names it
    [InlineData(YIsA, YIsA)]        // y is declared twice
    public void A_file_that_is_not_valid_is_rejected_exactly_as_on_one_thread(string first, string second)
    {
        string path = WriteExport("invalid.ndjson", [.. Prefix, first, second]);

        (int single, string reference, _) = Run("--check-export", path);
        (int exit, string output, _) = Run("--check-export", path, "--jobs", "4");

        Assert.Equal(1, single);
        Assert.Equal(1, exit);
        Assert.Contains("checking on 4 threads", output, StringComparison.Ordinal);

        // The whole report is the single-threaded check's, made again from the start.
        string again = AfterTheSecondStart(output);
        Assert.DoesNotContain("threads", again, StringComparison.Ordinal);
        Assert.Equal(Results(reference), Results(again));
        Assert.Contains(Results(again), line => line.StartsWith("VERDICT   rejected", StringComparison.Ordinal));
    }

    [Fact]
    public void A_declaration_that_names_a_later_one_is_not_accepted_on_several_threads()
    {
        // Every declaration is in the environment when the threads start. Without the rule
        // that a declaration sees only the ones before it, this file would pass.
        string path = WriteExport("forward.ndjson", [.. Prefix, XIsY, YIsA]);

        (int exit, string output, _) = Run("--check-export", path, "--jobs", "2");

        Assert.Equal(1, exit);
        Assert.Contains("Unknown constant", AfterTheSecondStart(output), StringComparison.Ordinal);
    }

    [Fact]
    public void A_fault_is_reported_by_the_single_threaded_check()
    {
        int calls = 0;
        CheckExport.BeforeDeclarationForTesting = name =>
        {
            if (name == "a" && ++calls > 0)
                throw new InvalidOperationException("invariant broken for the test");
        };
        string path = WriteExport("valid.ndjson", [.. Prefix, YIsA, XIsY]);

        (int exit, string output, string error) = Run("--check-export", path, "--jobs", "4");

        Assert.Equal(CheckExport.ExitInternalError, exit);
        Assert.Equal(2, calls);
        Assert.DoesNotContain("VERDICT", output, StringComparison.Ordinal);
        Assert.Contains("while checking a (declaration 2 of 4)", AfterTheSecondStart(output), StringComparison.Ordinal);
        Assert.Contains("invariant broken for the test", error, StringComparison.Ordinal);
    }

    [Fact]
    public void Memory_that_runs_out_on_several_threads_leaves_the_answer_to_one()
    {
        // Several threads hold more than one does. Running out with them is no answer about
        // the file: the single-threaded check, with the memory to itself, gives it. The
        // runtime refuses an array longer than it can hold with the exception it gives when
        // memory runs out, and allocates nothing.
        int calls = 0;
        CheckExport.BeforeDeclarationForTesting = name =>
        {
            if (name == "a" && ++calls == 1)
                GC.KeepAlive(new byte[int.MaxValue]);
        };
        string path = WriteExport("valid.ndjson", [.. Prefix, YIsA, XIsY]);

        (int exit, string output, _) = Run("--check-export", path, "--jobs", "4");

        Assert.Equal(0, exit);
        Assert.Equal(2, calls);
        Assert.EndsWith(
            "VERDICT   accepted: every declaration was checked\n", AfterTheSecondStart(output), StringComparison.Ordinal);
    }

    // ---- what is admitted in full reads only what was checked -----------

    // loop : Type := (fun x : Type => x x) (fun x : Type => x x), and the term `loop`. The
    // definition is not well typed, and unfolding it never ends.
    private static readonly string[] Loop =
    [
        Header,
        """{"in":1,"str":{"pre":0,"str":"loop"}}""",
        """{"in":2,"str":{"pre":0,"str":"x"}}""",
        """{"il":1,"succ":0}""",
        """{"ie":0,"sort":1}""",
        """{"ie":1,"bvar":0}""",
        """{"ie":2,"app":{"arg":1,"fn":1}}""",
        """{"ie":3,"lam":{"binderInfo":"default","body":2,"name":2,"type":0}}""",
        """{"ie":4,"app":{"arg":3,"fn":3}}""",
        """{"ie":5,"const":{"name":1,"us":[]}}""",
        """{"def":{"all":[1],"hints":"abbrev","levelParams":[],"name":1,"safety":"safe","type":0,"value":4}}""",
    ];

    // inductive I : loop, with no constructors: is `loop` a sort?
    private static readonly string[] AnInductiveTypeInLoop =
    [
        """{"in":3,"str":{"pre":0,"str":"I"}}""",
        """{"inductive":{"ctors":[],"recs":[],"types":[{"all":[3],"ctors":[],"isRec":false,"isReflexive":false,"isUnsafe":false,"levelParams":[],"name":3,"numIndices":0,"numNested":0,"numParams":0,"type":5}]}}""",
    ];

    // Quot.{u} : loop: is `loop` the type `Quot` has?
    private static readonly string[] AQuotientConstantInLoop =
    [
        """{"in":3,"str":{"pre":0,"str":"Quot"}}""",
        """{"in":4,"str":{"pre":0,"str":"u"}}""",
        """{"quot":{"kind":"type","levelParams":[4],"name":3,"type":5}}""",
    ];

    // Nat.add : loop := Type: is the type of `Type` the same as `loop`?
    private static readonly string[] ABuiltInInLoop =
    [
        """{"in":3,"str":{"pre":0,"str":"Nat"}}""",
        """{"in":4,"str":{"pre":3,"str":"add"}}""",
        """{"def":{"all":[4],"hints":"abbrev","levelParams":[],"name":4,"safety":"safe","type":5,"value":0}}""",
    ];

    /// <summary>
    /// How long a run in a process of its own is given before the test calls it a run
    /// without end. The runs here take well under a second; the wait only has to outlast a
    /// loaded machine.
    /// </summary>
    private static readonly TimeSpan Patience = TimeSpan.FromMinutes(5);

    /// <summary>
    /// Runs the checker in a process of its own. A check that does not end cannot be stopped
    /// from inside the test process, so the files that once did not end are checked here.
    /// Null when the process had to be stopped.
    /// </summary>
    private static (int Exit, string Out)? RunInItsOwnProcess(params string[] args)
    {
        string? host = Environment.ProcessPath;
        if (host is null || Path.GetFileNameWithoutExtension(host) != "dotnet")
            host = Environment.GetEnvironmentVariable("DOTNET_HOST_PATH") ?? "dotnet";

        var start = new ProcessStartInfo(host)
        {
            RedirectStandardOutput = true,
            RedirectStandardError = true,
            UseShellExecute = false,
        };
        start.ArgumentList.Add(Path.Combine(AppContext.BaseDirectory, "diesis.dll"));
        foreach (string arg in args) start.ArgumentList.Add(arg);

        using Process process = Process.Start(start)!;
        Task<string> output = process.StandardOutput.ReadToEndAsync();
        Task<string> error = process.StandardError.ReadToEndAsync();
        if (!process.WaitForExit(Patience))
        {
            process.Kill(entireProcessTree: true);
            process.WaitForExit();
            return null;
        }

        process.WaitForExit();
        _ = error.Result;
        return (process.ExitCode, output.Result.Replace("\r\n", "\n", StringComparison.Ordinal));
    }

    [Theory]
    [InlineData("inductive")]
    [InlineData("quotient")]
    [InlineData("built-in")]
    public void An_admission_after_a_definition_that_does_not_end_is_rejected_as_on_one_thread(string shape)
    {
        // On one thread the definition is rejected before the admission is reached, and the
        // admission then fails for a name that is not known. On several threads the
        // definition was once only registered when the admission ran, and the admission
        // unfolded it without end.
        string[] admission = shape switch
        {
            "inductive" => AnInductiveTypeInLoop,
            "quotient" => AQuotientConstantInLoop,
            _ => ABuiltInInLoop,
        };
        string path = WriteExport("loop.ndjson", [.. Loop, .. admission]);

        (int single, string reference, _) = Run("--check-export", path);
        Assert.Equal(1, single);
        Assert.Contains("VERDICT   rejected: 2 declaration(s) are not valid", reference, StringComparison.Ordinal);

        (int Exit, string Out)? run = RunInItsOwnProcess("--check-export", path, "--jobs", "2");

        Assert.True(run is not null, $"The check on 2 threads did not end within {Patience.TotalMinutes:F0} minutes.");
        (int exit, string output) = run.Value;
        Assert.Equal(1, exit);
        Assert.Contains("checking on 2 threads", output, StringComparison.Ordinal);
        Assert.Equal(Results(reference), Results(AfterTheSecondStart(output)));
    }

    /// <summary>
    /// The program is built to run without the collector's dynamic adaptation, under which
    /// the workers of a run on several threads were stopped many times as often, and with the
    /// young generation's budget set, without which that costs a gigabyte and more of memory.
    /// Both settings are written in the project file and reach the runtime through
    /// configuration the build generates, so what is asked here is what the runtime of the
    /// program's own process says it started with. (On a machine with one processor the
    /// runtime does not use the server collector and reports the adaptation off whatever the
    /// build says.)
    /// </summary>
    [Fact]
    public void The_program_runs_with_the_collector_settings_of_its_project_file()
    {
        string path = WriteExport("valid.ndjson", [.. Prefix, YIsA, XIsY]);

        (int Exit, string Out)? run = RunInItsOwnProcess("--check-export", path);

        Assert.True(run is not null, $"The check did not end within {Patience.TotalMinutes:F0} minutes.");
        (int exit, string output) = run.Value;
        Assert.Equal(0, exit);
        Assert.Contains("adapting: False, young budget: 64 MB a heap, ", output, StringComparison.Ordinal);

        // One heap for each processor, up to eight. With one for each of 32 processors the check of
        // a tiny file did not end within half a minute on a machine that had no processor to spare.
        Assert.Contains($", heaps: {Math.Min(8, Environment.ProcessorCount)})", output, StringComparison.Ordinal);
    }

    /// <summary>
    /// The numbers of the line that says how many registered declarations were checked
    /// before an admission that could read them, and where.
    /// </summary>
    private static (int Registered, int First, int OnThreads, int RoundsOnThreads, int OnThisOne, int RoundsOnThisOne)
        CheckedFirst(string output)
    {
        Match m = Regex.Match(
            output,
            @"^  ([\d,]+) declarations registered and [\d,]+ inductive types admitted in [\d.]+s; " +
            @"([\d,]+) of the declarations were checked first, because an admission could read them: " +
            @"([\d,]+) in ([\d,]+) rounds on several threads \([\d.]+s\), " +
            @"([\d,]+) in ([\d,]+) rounds on this one \([\d.]+s\); finding them took [\d.]+s$",
            RegexOptions.Multiline | RegexOptions.CultureInvariant);
        Assert.True(m.Success, "the line about the declarations checked first was expected:\n" + output);
        int N(int group) => int.Parse(
            m.Groups[group].Value.Replace(",", "", StringComparison.Ordinal),
            System.Globalization.CultureInfo.InvariantCulture);
        return (N(1), N(2), N(3), N(4), N(5), N(6));
    }

    [Theory]
    [InlineData(2, 4, 1, 0, 0)]   // four declarations for two threads: a round on the threads
    [InlineData(8, 0, 0, 4, 1)]   // four for eight: checked by the thread that admits
    public void What_an_inductive_type_can_read_is_checked_before_it_is_admitted(
        int jobs, int onThreads, int roundsOnThreads, int onThisOne, int roundsOnThisOne)
    {
        // inductive B : (fun _ : A => Type) x, with no constructors, and its recursor
        // B.rec.{u} : {motive : B → Sort u} → (t : B) → motive t. The type reads `x`, whose
        // value is `y`, whose value is `a`, whose type is `A`: every declaration before it.
        string path = WriteExport("reads.ndjson",
        [
            .. Prefix, YIsA, XIsY,
            """{"in":5,"str":{"pre":0,"str":"B"}}""",
            """{"in":6,"str":{"pre":5,"str":"rec"}}""",
            """{"in":7,"str":{"pre":0,"str":"u"}}""",
            """{"in":8,"str":{"pre":0,"str":"motive"}}""",
            """{"in":9,"str":{"pre":0,"str":"t"}}""",
            """{"il":2,"param":7}""",
            """{"ie":5,"lam":{"binderInfo":"default","body":0,"name":3,"type":1}}""",
            """{"ie":6,"app":{"arg":3,"fn":5}}""",
            """{"ie":7,"const":{"name":5,"us":[]}}""",
            """{"ie":8,"sort":2}""",
            """{"ie":9,"forallE":{"binderInfo":"default","body":8,"name":9,"type":7}}""",
            """{"ie":10,"bvar":0}""",
            """{"ie":11,"bvar":1}""",
            """{"ie":12,"app":{"arg":10,"fn":11}}""",
            """{"ie":13,"forallE":{"binderInfo":"default","body":12,"name":9,"type":7}}""",
            """{"ie":14,"forallE":{"binderInfo":"implicit","body":13,"name":8,"type":9}}""",
            """{"inductive":{"ctors":[],"recs":[{"all":[5],"isUnsafe":false,"k":false,"levelParams":[7],"name":6,"numIndices":0,"numMinors":0,"numMotives":1,"numParams":0,"rules":[],"type":14}],"types":[{"all":[5],"ctors":[],"isRec":false,"isReflexive":false,"isUnsafe":false,"levelParams":[],"name":5,"numIndices":0,"numNested":0,"numParams":0,"type":6}]}}""",
        ]);

        (int single, string reference, _) = Run("--check-export", path);
        (int exit, string output, _) = Run("--check-export", path, "--jobs", jobs.ToString());

        Assert.Equal(0, single);
        Assert.Equal(0, exit);
        Assert.DoesNotContain(Again, output, StringComparison.Ordinal);
        Assert.Equal(Results(reference), Results(output));
        Assert.Equal((4, 4, onThreads, roundsOnThreads, onThisOne, roundsOnThisOne), CheckedFirst(output));
    }

    [Fact]
    public void A_quotient_constant_stated_through_a_definition_is_refused_on_several_threads_too()
    {
        // P : Type := Prop, and Quot.{u} : {α : Sort u} → (α → α → P) → Sort u, which is the
        // type `Quot` has once `P` is unfolded. Lean refuses the file: it compares what is written, and
        // there is no `Eq`. So no quotient constant that is accepted reads a definition.
        string path = WriteExport("quot.ndjson", ExportModel.InOrder(string.Join('\n',
        [
            Header,
            """{"in":1,"str":{"pre":0,"str":"P"}}""",
            """{"in":2,"str":{"pre":0,"str":"Quot"}}""",
            """{"in":3,"str":{"pre":0,"str":"u"}}""",
            """{"il":1,"succ":0}""",
            """{"il":2,"param":3}""",
            """{"ie":0,"sort":0}""",
            """{"ie":1,"sort":1}""",
            """{"ie":2,"const":{"name":1,"us":[]}}""",
            """{"ie":3,"sort":2}""",
            """{"ie":4,"bvar":0}""",
            """{"ie":5,"bvar":1}""",
            """{"ie":6,"forallE":{"binderInfo":"default","body":2,"name":3,"type":5}}""",
            """{"ie":7,"forallE":{"binderInfo":"default","body":6,"name":3,"type":4}}""",
            """{"il":3,"max":[1,2]}""",
            """{"ie":10,"sort":3}""",
            LeanProfile.Renovated
                ? """{"ie":8,"forallE":{"binderInfo":"default","body":10,"name":3,"type":7}}"""
                : """{"ie":8,"forallE":{"binderInfo":"default","body":3,"name":3,"type":7}}""",
            """{"ie":9,"forallE":{"binderInfo":"implicit","body":8,"name":3,"type":3}}""",
            """{"def":{"all":[1],"hints":"abbrev","levelParams":[],"name":1,"safety":"safe","type":1,"value":0}}""",
            """{"quot":{"kind":"type","levelParams":[3],"name":2,"type":9}}""",
        ])).TrimEnd('\n'));

        (int single, string reference, _) = Run("--check-export", path);
        (int exit, string output, _) = Run("--check-export", path, "--jobs", "2");

        Assert.Equal(CheckExport.ExitRejected, single);
        Assert.Equal(CheckExport.ExitRejected, exit);
        Assert.Contains("a quotient constant is declared at a type other than its own", output, StringComparison.Ordinal);
        Assert.Contains(Again, output, StringComparison.Ordinal);
        Assert.Equal(Results(reference), Results(output));
    }

    [Fact]
    public void Leans_own_built_ins_read_declarations_that_were_checked_before_them()
    {
        // In Lean's core library the built-ins and the inductive types come after
        // definitions they are stated with. Each of those is checked in a round before the
        // admission, and the rest in the last round; nothing is left for a second check.
        string path = Path.Combine(_dir, "prelude.ndjson");
        File.WriteAllText(path, LeanCorePrelude.Text());

        (int exit, string output, _) = Run("--check-export", path, "--jobs", "2");

        Assert.Equal(0, exit);
        Assert.DoesNotContain(Again, output, StringComparison.Ordinal);
        var (registered, first, onThreads, roundsOnThreads, onThisOne, roundsOnThisOne) = CheckedFirst(output);
        Assert.Equal(first, onThreads + onThisOne);
        Assert.InRange(first, 1, registered - 1);
        Assert.True(roundsOnThreads > 0 && onThreads >= 2 * roundsOnThreads);
        Assert.True(roundsOnThisOne > 0 && onThisOne == roundsOnThisOne);
    }

    // ---- asking for threads ---------------------------------------------

    [Theory]
    [InlineData("0")]
    [InlineData("-2")]
    [InlineData("two")]
    [InlineData("1.5")]
    [InlineData("")]
    public void A_thread_count_that_is_not_a_count_is_a_usage_error(string jobs)
    {
        string path = WriteExport("valid.ndjson", [.. Prefix, YIsA, XIsY]);

        (int exit, string output, string error) = Run("--check-export", path, "--jobs", jobs);

        Assert.Equal(CheckExport.ExitUsage, exit);
        Assert.Contains("--jobs must be a whole number of threads", error, StringComparison.Ordinal);
        Assert.DoesNotContain("VERDICT", output, StringComparison.Ordinal);

        Environment.SetEnvironmentVariable("DIESIS_JOBS", jobs.Length == 0 ? "none" : jobs);
        (exit, output, error) = Run("--check-export", path);

        Assert.Equal(CheckExport.ExitUsage, exit);
        Assert.Contains("DIESIS_JOBS must be a whole number of threads", error, StringComparison.Ordinal);
        Assert.DoesNotContain("VERDICT", output, StringComparison.Ordinal);
    }

    [Fact]
    public void A_thread_count_without_a_number_is_a_usage_error()
    {
        string path = WriteExport("valid.ndjson", [.. Prefix, YIsA, XIsY]);

        (int exit, _, string error) = Run("--check-export", path, "--jobs");

        Assert.Equal(CheckExport.ExitUsage, exit);
        Assert.Contains("--jobs takes a number of threads", error, StringComparison.Ordinal);
    }

    [Fact]
    public void The_thread_count_comes_from_the_option_before_the_environment()
    {
        string path = WriteExport("valid.ndjson", [.. Prefix, YIsA, XIsY]);
        Environment.SetEnvironmentVariable("DIESIS_JOBS", "3");

        (int exit, string output, _) = Run("--check-export", path);
        Assert.Equal(0, exit);
        Assert.Contains("checking on 3 threads", output, StringComparison.Ordinal);

        (exit, output, _) = Run("--check-export", path, "--jobs", "2");
        Assert.Equal(0, exit);
        Assert.Contains("checking on 2 threads", output, StringComparison.Ordinal);

        (exit, output, _) = Run("--check-export", path, "--jobs", "1");
        Assert.Equal(0, exit);
        Assert.DoesNotContain("threads", output, StringComparison.Ordinal);
    }

    [Fact]
    public void Auto_takes_the_processors_this_process_may_use()
    {
        Assert.Equal(Environment.ProcessorCount, CheckExport.ParseJobs("auto"));
        Assert.Equal(7, CheckExport.ParseJobs("7"));
        Assert.Null(CheckExport.ParseJobs("0"));
        Assert.Null(CheckExport.ParseJobs("+3"));
    }

    [Fact]
    public void A_run_with_a_ceiling_is_checked_on_one_thread()
    {
        string path = WriteExport("valid.ndjson", [.. Prefix, YIsA, XIsY]);
        Environment.SetEnvironmentVariable("DIESIS_FUEL", "1000000");

        (int exit, string output, _) = Run("--check-export", path, "--jobs", "4");

        Assert.Equal(0, exit);
        Assert.Contains("Checking on one thread: a ceiling is set for the run.", output, StringComparison.Ordinal);
        Assert.DoesNotContain("checking on 4 threads", output, StringComparison.Ordinal);
    }

    [Fact]
    public void A_run_with_a_manifest_is_checked_on_one_thread()
    {
        string path = WriteExport("valid.ndjson", [.. Prefix, YIsA, XIsY]);
        string manifest = Path.Combine(_dir, "manifest.json");
        string sha = "";

        void Same(params string[] options)
        {
            (int single, string reference, _) = Run(["--check-export", path, .. options]);
            (int exit, string output, _) = Run(["--check-export", path, "--jobs", "4", .. options]);

            Assert.Equal(CheckExport.ExitAccepted, exit);
            Assert.Equal(single, exit);
            Assert.Equal(Results(reference), Results(output));
            Assert.Contains("Checking on one thread: a manifest is read and written in file order.",
                output, StringComparison.Ordinal);
            Assert.DoesNotContain("checking on 4 threads", output, StringComparison.Ordinal);
        }

        Same("--write-manifest", manifest);
        sha = Fingerprint.Of(File.ReadAllBytes(manifest)).ToHex();
        Same("--manifest", manifest, "--manifest-sha256", sha);
    }

    [Fact]
    public void A_run_with_a_memory_limit_and_a_target_is_checked_on_one_thread()
    {
        string path = WriteExport("valid.ndjson", [.. Prefix, YIsA, XIsY]);

        (int exit, string output, _) = Run(
            "--check-export", path, "--jobs", "4", "--memory-limit", "64000000000", "--expect-kind", "x=definition");

        Assert.Equal(CheckExport.ExitAccepted, exit);
        Assert.Contains("Checking on one thread: a memory limit is accounted on one thread.", output, StringComparison.Ordinal);
    }
}

public sealed class ParallelDriverTests(ValueKernelClassGuard guard) : ParallelDriverTestsBase(guard)
{
    protected override bool UseValueChecker => true;
}

public sealed class ParallelDriverTests_TermKernel(ValueKernelClassGuard guard) : ParallelDriverTestsBase(guard)
{
    protected override bool UseValueChecker => false;
}
