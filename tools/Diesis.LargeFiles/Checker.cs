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

/// <summary>The command that is asked, and the programs that it runs.</summary>
internal sealed class Checker(string command, string folder, TimeSpan limit, Programs programs, string scratch)
{
    private int _number;

    public Programs Programs => programs;

    public string Command => command;

    public string Folder => folder;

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
        var start = new ProcessStartInfo("bash", ["-c", command]) { WorkingDirectory = folder, RedirectStandardOutput = true, RedirectStandardError = true };
        // What changes the checker or .NET has to stand in the command, where the report has it.
        foreach (string name in start.Environment.Keys.Where(Changes).ToArray()) start.Environment.Remove(name);
        start.Environment["IN"] = path;
        var watch = Stopwatch.StartNew();
        using Process process = Process.Start(start)!;
        Task<string> error = process.StandardError.ReadToEndAsync(), output = process.StandardOutput.ReadToEndAsync();
        if (!process.WaitForExit(limit)) process.Kill(entireProcessTree: true);
        process.WaitForExit();
        string text = output.Result + error.Result;
        if (!programs.SeemTheSame()) throw new IOException("A program of the checker has changed while it was asked. Nothing that it said from then on counts.");
        return new(process.ExitCode, Said(text), Math.Round(watch.Elapsed.TotalSeconds, 2), text);
    }

    private static bool Changes(string variable)
    {
        string name = variable.ToUpperInvariant();
        return name.StartsWith("DIESIS_", StringComparison.Ordinal) || name.StartsWith("COMPLUS_", StringComparison.Ordinal) || name.StartsWith("CORECLR_", StringComparison.Ordinal)
            || (name.StartsWith("DOTNET_", StringComparison.Ordinal) && !name.StartsWith("DOTNET_ROOT", StringComparison.Ordinal) && !name.StartsWith("DOTNET_CLI_", StringComparison.Ordinal) && name != "DOTNET_NOLOGO");
    }

    // The lines that say where it was checked and why it was not accepted.
    private static string Said(string output) => string.Join(" | ", output.Split('\n').Select(static line => line.Trim()).Where(static line =>
        line.Contains("Checking again on one thread", StringComparison.Ordinal) || line.Contains("FIRST ", StringComparison.Ordinal)
        || line.Contains("declarations registered and", StringComparison.Ordinal) || line.StartsWith("VERDICT", StringComparison.Ordinal)
        || line.StartsWith("REJECTED", StringComparison.Ordinal) || line.StartsWith("DECLINED", StringComparison.Ordinal)
        || line.Contains("ERROR", StringComparison.Ordinal)).Select(static line => line.Length > 300 ? line[..300] : line));
}
