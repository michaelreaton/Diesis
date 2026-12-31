// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Diagnostics;
using System.IO;
using System.Text.Json.Nodes;
using System.Threading.Tasks;

namespace Diesis.Tests;

/// <summary>
/// Runs the checker in a process of its own, for a check that may not end, which cannot be stopped from inside the test process,
/// and for what holds for a whole process.
/// </summary>
internal static class OwnProcess
{
    /// <summary>
    /// How long a run is given before the test calls it a run without end. The runs take well under a second; the wait only has
    /// to outlast a loaded machine.
    /// </summary>
    public static readonly TimeSpan Patience = TimeSpan.FromMinutes(5);

    /// <summary>What the program wrote, or null when it had to be stopped.</summary>
    public static (int Exit, string Out)? Run(params string[] args) => Run([], null, null, args);

    /// <summary>The same as the tool for all versions of Lean does it with <c>--lean VERSION</c> (src/Diesis.Tool).</summary>
    /// <param name="folder">Where the program runs, and where a file for its start may be written.</param>
    /// <param name="sysroot">The folder of the project's Lean, or null.</param>
    public static (int Exit, string Out)? RunAskingFor(string version, string folder, string? sysroot, params string[] args)
    {
        JsonNode config = JsonNode.Parse(File.ReadAllText(Path.Combine(AppContext.BaseDirectory, "diesis.runtimeconfig.json")))!;
        config["runtimeOptions"]!["configProperties"]!["Diesis.Lean"] = version;
        string path = Path.Combine(folder, "asking-for-" + version + ".runtimeconfig.json");
        File.WriteAllText(path, config.ToJsonString());
        return Run(["exec", "--runtimeconfig", path], folder, sysroot, args);
    }

    private static (int Exit, string Out)? Run(IReadOnlyList<string> before, string? folder, string? sysroot, string[] args)
    {
        string? host = Environment.ProcessPath;
        if (host is null || Path.GetFileNameWithoutExtension(host) != "dotnet")
            host = Environment.GetEnvironmentVariable("DOTNET_HOST_PATH") ?? "dotnet";

        var start = new ProcessStartInfo(host)
        {
            RedirectStandardOutput = true,
            RedirectStandardError = true,
            UseShellExecute = false,
            WorkingDirectory = folder ?? "",
        };
        if (sysroot is not null) start.Environment["LEAN_SYSROOT"] = sysroot;
        foreach (string argument in before) start.ArgumentList.Add(argument);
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
}
