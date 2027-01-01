// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.ComponentModel;
using System.Diagnostics;
using System.IO;
using System.Linq;
using System.Text.RegularExpressions;
using System.Threading.Tasks;

namespace Diesis.LeanAgreement;

internal enum Verdict { Accepts, Refuses, GivesNoAnswer, Fails }

internal sealed record Answer(Verdict Verdict, string Reason);

/// <summary>What the two programs say about one file, and the name of the difference if there is one.</summary>
internal sealed partial record Outcome(Answer Checker, Answer Lean, string Rule)
{
    /// <summary>
    /// The same for files that differ for the same reason, empty when they agree. Where Lean gives no answer the
    /// checker may say what it likes, as long as it does not fail.
    /// </summary>
    public string Difference => (Checker.Verdict, Lean.Verdict) switch
    {
        (Verdict.Fails, _) => $"fails: {General(Checker.Reason)}",
        (_, Verdict.GivesNoAnswer or Verdict.Fails) => "",
        (Verdict.GivesNoAnswer, _) => $"gives no answer: {General(Checker.Reason)}",
        (Verdict.Refuses, Verdict.Accepts) => $"refuses what Lean accepts: {General(Checker.Reason)}",
        // Lean's message about a stated field does not say which one it is, but the rule does.
        (Verdict.Accepts, Verdict.Refuses) => $"ACCEPTS WHAT LEAN REFUSES: {General(Lean.Reason)}"
            + (Lean.Reason.StartsWith("Invalid ", StringComparison.Ordinal) ? $" ({Rule.Split(':')[0]})" : ""),
        _ => "",
    };

    /// <summary>
    /// For the unchanged samples, which both must accept. Otherwise a Lean that does not start, or a checker for another
    /// version of Lean, would look like two programs that never disagree.
    /// </summary>
    public string? WhyNothingIsCompared => (Checker.Verdict, Lean.Verdict) == (Verdict.Accepts, Verdict.Accepts) ? null
        : $"Nothing was compared: both must accept the unchanged samples.\n  checker: {Checker}\n  Lean:    {Lean}";

    /// <summary>A message without the names and numbers of one file.</summary>
    public static string General(string reason)
    {
        reason = Particular().Replace(reason, "");
        reason = Quoted().Replace(reason, "'_'");
        reason = Digits().Replace(reason, "N");
        reason = Stated().Replace(reason, "$1");
        return (reason.Length > 110 ? reason[..110] : reason).Trim();
    }

    [GeneratedRegex(@"while (replaying|checking) declaration '\S*':\s*|<- at .*$|while checking \S+ \(declaration \d+ of \d+\): |^Reading .*? \.\.\. |^.*?FIRST \w+: .*? index=\d+/\d+ ")]
    private static partial Regex Particular();

    [GeneratedRegex("'[^']*'")]
    private static partial Regex Quoted();

    [GeneratedRegex(@"#?\d+")]
    private static partial Regex Digits();

    [GeneratedRegex(@"^(Invalid (?:constructor|recursor|inductive type|quotient constant)|No such \w+|line N: Duplicate declaration|.*recursor named).*$")]
    private static partial Regex Stated();
}

/// <summary>Runs the checker once for each file, as its user does, and keeps one process of Lean for all of them.</summary>
internal sealed partial class Comparison(string checker, LeanInstallation lean, int seconds) : IDisposable
{
    private Process? _judge;

    public Outcome Ask(TestFile file, string path, int jobs = 1)
    {
        File.WriteAllText(path, file.Text);
        return Ask(path, file.Rule, jobs);
    }

    public Outcome Ask(string path, string rule, int jobs = 1) => new(AskChecker(path, jobs), AskLean(path), rule);

    private Answer AskChecker(string path, int jobs)
    {
        string[] command = checker.EndsWith(".dll", StringComparison.Ordinal) ? ["dotnet", checker] : [checker];
        using Process process = Start(command[0], [.. command[1..], "--check-export", path, "--jobs", $"{jobs}"],
            // 4 GB: a small file that needs more is a fault, and the machine is not to suffer from it.
            static info => info.Environment["DOTNET_GCHeapHardLimit"] = "0x100000000");
        process.StandardInput.Close();
        Task<string> output = process.StandardOutput.ReadToEndAsync(), errors = process.StandardError.ReadToEndAsync();
        if (!Ends(process, output)) return new(Verdict.GivesNoAnswer, $"no end after {seconds} seconds");
        process.WaitForExit();
        string reason = Reason(output.Result + "\n" + errors.Result);
        return process.ExitCode switch
        {
            0 => new(Verdict.Accepts, ""),
            1 => new(Verdict.Refuses, reason),
            2 => new(Verdict.GivesNoAnswer, reason),
            int other => new(Verdict.Fails, $"exit status {other}, {reason}"),
        };
    }

    private Answer AskLean(string path)
    {
        if (_judge is null)
        {
            _judge = lean.Start("lean", ["--run", LeanInstallation.JudgePath]);
            _judge.ErrorDataReceived += static (_, _) => { };
            _judge.BeginErrorReadLine();
        }
        _judge.StandardInput.WriteLine(path);
        _judge.StandardInput.Flush();
        Task<string?> line = _judge.StandardOutput.ReadLineAsync();
        if (Ends(_judge, line) && line.Result is { Length: > 0 } answer)
            return answer.Contains("deep recursion", StringComparison.Ordinal) ? new(Verdict.GivesNoAnswer, "deep recursion")
                : answer[0] == 'A' ? new(Verdict.Accepts, "") : new(Verdict.Refuses, answer[2..].Trim());
        Dispose();
        return new(Verdict.GivesNoAnswer, "no answer");
    }

    /// <summary>
    /// Waits for the task, and ends the process when it has used its seconds. They are seconds of the processor,
    /// because on a busy machine the clock says nothing.
    /// </summary>
    private bool Ends(Process process, Task task)
    {
        TimeSpan start = Used(process);
        var clock = Stopwatch.StartNew();
        while (!task.Wait(500))
        {
            if (Used(process) - start < TimeSpan.FromSeconds(seconds) && clock.Elapsed < TimeSpan.FromSeconds(30 * seconds)) continue;
            process.Kill(entireProcessTree: true);
            process.WaitForExit();
            return false;
        }
        return true;
    }

    private static TimeSpan Used(Process process)
    {
        try
        {
            process.Refresh();
            return process.TotalProcessorTime;
        }
        catch (Exception e) when (e is InvalidOperationException or Win32Exception)
        {
            return TimeSpan.Zero; // it has ended
        }
    }

    internal static Process Start(string program, IEnumerable<string> arguments, Action<ProcessStartInfo>? change = null)
    {
        var info = new ProcessStartInfo(program, arguments)
        {
            RedirectStandardInput = true,
            RedirectStandardOutput = true,
            RedirectStandardError = true,
        };
        change?.Invoke(info);
        return Process.Start(info)!;
    }

    /// <summary>The first line that says why: a failure, an error, or the first of the examples.</summary>
    internal static string Reason(string text)
    {
        // The checker says what it found before the second kernel begins, and all of it again after that.
        string[] lines = [.. text.Split('\n').Select(static line => line.Trim())
            .Where(static line => line.Length > 0 && !line.Contains("(a second kernel looks at it now", StringComparison.Ordinal))];
        // Where only the second kernel refuses, what it says is the reason. Else every such file would look like the first one.
        if (lines.FirstOrDefault(static line => line.StartsWith("second ", StringComparison.Ordinal)) is { } second && SecondRefuses().Match(second) is { Success: true } said)
            return "the two kernels of Diesis do not agree, second: " + said.Groups[1].Value;
        return lines.FirstOrDefault(static line => line.Contains("FIRST ", StringComparison.Ordinal)
                || line.Contains("ERROR", StringComparison.Ordinal) || line.Contains("not well formed", StringComparison.Ordinal)
                || line.Contains("DECLINED", StringComparison.Ordinal) || line.Contains("RESOURCE-LIMIT", StringComparison.Ordinal))
            ?? lines.SkipWhile(static line => line != "Examples:").Skip(1).FirstOrDefault()
            ?? lines.LastOrDefault("");
    }

    /// <summary>With the name of the declaration, if there is one, left out.</summary>
    [GeneratedRegex(@"^second +rejected: (?:\S+: )?(.*)$")]
    private static partial Regex SecondRefuses();

    public void Dispose()
    {
        if (_judge is null) return;
        if (!_judge.HasExited) _judge.Kill(entireProcessTree: true);
        _judge.Dispose();
        _judge = null;
    }
}

/// <summary>
/// The differences that are on purpose or already written down, and the files on which Lean's word does not count.
/// A line of the list has three parts: the beginning of the difference, what must stand in the line that says how the
/// file was made (or nothing), and the reason.
/// </summary>
internal sealed partial class KnownDifferences(IEnumerable<string> lines, Samples samples)
{
    /// <summary>What Lean's kernel computes by itself or builds literals from, whatever the file says about it.</summary>
    private static readonly HashSet<Name> s_trusted =
    [
        .. ("Nat Bool String Char List ByteArray UInt8 String.ofList Char.ofNat UInt8.ofNat Nat.add Nat.sub Nat.mul Nat.div Nat.mod "
            + "Nat.gcd Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight Nat.pow Nat.log2").Split(' ').Select(Name.Of),
    ];

    private readonly (string Start, string Made, string Why)[] _known = [.. lines.Where(static line => line.Length > 0 && line[0] != '#')
        .Select(static line => line.Split('\t')).Select(static parts => (parts[0], parts[1], parts[2]))];

    private readonly bool _isUpTo437 = UpTo437().IsMatch(samples.FileOf().Header);

    /// <summary>Why the difference is no news, or null.</summary>
    public string? Why(string difference, TestFile file)
        => _known.Where(known => difference.StartsWith(known.Start, StringComparison.Ordinal)
                && $"{file.Rule}, {file.On}".Contains(known.Made, StringComparison.Ordinal)).Select(static known => known.Why).FirstOrDefault()
            ?? (difference.StartsWith("refuses", StringComparison.Ordinal) && Read(file) is { } read ? WhyLeanDoesNotCount(read) : null);

    /// <summary>
    /// Up to 4.37 Lean does not find all levels equal that are, such as imax 1 u and u. The refusal comes from that if
    /// Lean takes the same file with the levels written shorter. Only equations between types are excused this way.
    /// The first kernel finds them equal and the second does as Lean, so together they may also give no verdict.
    /// </summary>
    public string? WhyOfLevels(Outcome outcome, TestFile file, Func<TestFile, Outcome> ask)
        => _isUpTo437 && (outcome.Checker.Verdict == Verdict.Accepts || outcome.Checker.Reason.Contains("two kernels of Diesis do not agree", StringComparison.Ordinal))
            && outcome.Lean.Reason.Contains("type mismatch", StringComparison.Ordinal)
            && Read(file) is { } written
            && ask(new(file.Rule, file.On, () => written.With(written.Declarations.Select(static declaration
                => declaration.MapTerms(static term => term.MapLevels(static level => level.Shorter()))))))
                is { Checker.Verdict: Verdict.Accepts, Lean.Verdict: Verdict.Accepts }
            ? "Lean up to 4.37 does not find all equal levels equal" : null;

    [GeneratedRegex(@"""version"":""4\.3[3-7]\.")]
    private static partial Regex UpTo437();

    private static ExportFile? Read(TestFile file)
    {
        try
        {
            return file.File ?? ExportFile.Read(file.Text);
        }
        catch (Exception e) when (e is System.Text.Json.JsonException or InvalidOperationException or FormatException or ArgumentException
            or KeyNotFoundException or IndexOutOfRangeException or OverflowException)
        {
            return null; // a text that is no file of declarations
        }
    }

    public string? WhyLeanDoesNotCount(ExportFile file)
    {
        HashSet<Name> stated = [], all = [.. file.Declarations.SelectMany(static declaration => declaration.Names)];
        const string OwnQuotients = "Lean adds its own four quotient constants if the file has one of them, and up to 4.37 whatever the file says about them";
        if (file.Declarations.Any(static declaration => declaration.Kind == "quot") && !Samples.Quotients.All(all.Contains)) return OwnQuotients;
        foreach (Declaration declaration in file.Declarations)
        {
            if (declaration.Names.FirstOrDefault(s_trusted.Contains) is { } name && !IsLeansOwn(name, declaration))
                return "Lean computes with a built-in without looking at what the file declares under its name";
            if (_isUpTo437 && declaration.Kind == "quot" && samples.Find(declaration.Name) is { } own
                && $"{own.MapTerms(Bare)}" != $"{declaration.MapTerms(Bare)}") return OwnQuotients;
            stated.UnionWith(declaration.Names);
            if (Samples.NamedIn(declaration).Any(used => all.Contains(used) && !stated.Contains(used)))
                return "Lean looks for a constant in the whole file, here it must be declared before it is used";
        }
        return null;
    }

    private bool IsLeansOwn(Name name, Declaration declaration)
        => samples.Find(name) is not { } own || (own.Kind == declaration.Kind && own.Terms.Select(Bare).SequenceEqual(declaration.Terms.Select(Bare)));

    private static Term Bare(Term term) => term.Map(static t => t.Kind switch
    {
        TermKind.Annotated => t.Parts[0],
        TermKind.Lambda or TermKind.Pi => new(t.Kind, t.Parts, Name.Anonymous),
        _ => t,
    });
}
