// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Diagnostics;
using System.IO;
using System.Linq;
using System.Runtime.InteropServices;
using Xunit;

namespace Diesis.Proving.Tests;

/// <summary>Gives C# that a test has written to the compiler of the .NET that runs the test.</summary>
internal static class WrittenCSharp
{
    /// <summary>Makes a library of the code. The test fails with what the compiler says when it takes it for no C#.</summary>
    /// <param name="code">A whole file.</param>
    /// <param name="folder">Where the library goes.</param>
    /// <param name="name">The name of the library.</param>
    /// <param name="references">Other libraries than those of .NET.</param>
    /// <returns>The path of the library.</returns>
    public static string Compile(string code, string folder, string name, params string[] references)
    {
        string framework = RuntimeEnvironment.GetRuntimeDirectory(), root = Path.GetFullPath(Path.Combine(framework, "..", "..", ".."));
        string compiler = Directory.GetDirectories(Path.Combine(root, "sdk")).Select(static d => Path.Combine(d, "Roslyn", "bincore", "csc.dll")).Where(File.Exists)
            .MaxBy(static f => Version.TryParse(Path.GetFileName(f.Split(Path.DirectorySeparatorChar)[^4]).Split('-')[0], out Version? version) ? version : new Version())!;
        string source = Path.Combine(folder, $"{name}.cs"), made = Path.Combine(folder, $"{name}.dll"), all = Path.Combine(folder, $"{name}.rsp");
        File.WriteAllText(source, code);
        File.WriteAllLines(all, ["-nologo", "-target:library", "-nostdlib", "-optimize", $"-out:\"{made}\"", .. references.Select(static f => $"-r:\"{f}\""),
            .. ((string)AppContext.GetData("TRUSTED_PLATFORM_ASSEMBLIES")!).Split(Path.PathSeparator).Where(f => f.StartsWith(framework, StringComparison.Ordinal)).Select(static f => $"-r:\"{f}\""), $"\"{source}\""]);
        using Process run = Process.Start(new ProcessStartInfo(Path.Combine(root, OperatingSystem.IsWindows() ? "dotnet.exe" : "dotnet"), [compiler, $"@{all}"]) { RedirectStandardOutput = true })!;
        string said = run.StandardOutput.ReadToEnd();
        run.WaitForExit();
        Assert.True(run.ExitCode == 0, $"{said}\n{code}");
        return made;
    }
}
