// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Diagnostics;
using System.Globalization;
using System.IO;
using System.Linq;
using System.Threading;
using System.Threading.Tasks;

namespace Diesis.LargeFiles;

/// <summary>What a checker answered.</summary>
internal sealed record Answer(int Exit, string Said, double Seconds, string Output)
{
    public const int Accepted = 0, Rejected = 1, Declined = 2;

    /// <summary>False if something stopped the run: a limit, a signal, an error.</summary>
    public bool IsOne => Exit is Accepted or Rejected or Declined;
}

/// <summary>The command that is asked, in the folder with the copy of its programs.</summary>
internal sealed class Checker(string command, TimeSpan limit, Programs programs, string scratch)
{
    // What a program needs to be found and to write its temporary files. Everything else that changes the checker has to stand in the command.
    private static readonly string[] Variables = ["PATH", "HOME", "TMPDIR", "TEMP", "TMP", "SYSTEMROOT"];

    private int _number;

    /// <summary>A name for a new file.</summary>
    public string NewPath() => Path.Combine(scratch, string.Create(CultureInfo.InvariantCulture, $"{Interlocked.Increment(ref _number)}.ndjson"));

    public Answer Check(byte[] text)
    {
        string path = NewPath();
        File.WriteAllBytes(path, text);
        try { return Check(path); }
        finally { File.Delete(path); }
    }

    public Answer Check(string path)
    {
        var start = new ProcessStartInfo("bash", ["-c", command]) { WorkingDirectory = programs.Folder, RedirectStandardOutput = true, RedirectStandardError = true };
        foreach (string name in start.Environment.Keys.Except(Variables, StringComparer.OrdinalIgnoreCase).ToArray()) start.Environment.Remove(name);
        start.Environment["IN"] = path;
        var watch = Stopwatch.StartNew();
        using Process process = Process.Start(start)!;
        Task<string> error = process.StandardError.ReadToEndAsync(), output = process.StandardOutput.ReadToEndAsync();
        if (!process.WaitForExit(limit)) process.Kill(entireProcessTree: true);
        process.WaitForExit();
        string text = output.Result + error.Result;
        return new(process.ExitCode, Said(text), Math.Round(watch.Elapsed.TotalSeconds, 2), text);
    }

    // The lines that say where it was checked and why it was not accepted.
    private static string Said(string output) => string.Join(" | ", output.Split('\n').Select(static line => line.Trim()).Where(static line =>
        line.Contains("Checking again on one thread", StringComparison.Ordinal) || line.Contains("FIRST ", StringComparison.Ordinal)
        || line.Contains("declarations registered and", StringComparison.Ordinal) || line.StartsWith("VERDICT", StringComparison.Ordinal)
        || line.StartsWith("REJECTED", StringComparison.Ordinal) || line.StartsWith("DECLINED", StringComparison.Ordinal)
        || line.Contains("ERROR", StringComparison.Ordinal)).Select(static line => line.Length > 300 ? line[..300] : line));
}
