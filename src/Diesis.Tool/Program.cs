// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Reflection;

namespace Diesis.Tool;

/// <summary>
/// <c>diesis</c> for every supported version of Lean: picks the kernel for the file or the project and runs it.
/// </summary>
/// <remarks>
/// <c>--lean VERSION</c> says which kernel to take, whatever the file says, and the kernel then declines a file of another
/// version. Someone who checks exports from others can so make sure that the file does not choose the rules it is checked by.
/// </remarks>
public static class Program
{
    /// <summary>The kernel for a command that is about no Lean at all, and for a version nobody here knows: it says so.</summary>
    private const string Usual = "4.36.0";

    /// <summary>
    /// The versions that the kernel of 4.36.0 covers. It has their rules, and declines by itself what they could judge
    /// otherwise (docs/lean-versions.md).
    /// </summary>
    private static readonly string[] Covered = ["4.33.1", "4.34.0", "4.34.1", "4.35.0"];

    private const int ExitUsage = 64, ExitInternalError = 70;

    public static int Main(string[] args)
    {
        ArgumentNullException.ThrowIfNull(args);
        string kernels = Path.Combine(AppContext.BaseDirectory, "kernels");
        List<string> versions = Directory.Exists(kernels)
            ? [.. Directory.EnumerateDirectories(kernels).Select(folder => Path.GetFileName(folder)).Order(StringComparer.Ordinal)]
            : [];
        if (versions.Count == 0)
        {
            Console.Error.WriteLine($"diesis: this installation has no kernels in {kernels}");
            return ExitInternalError;
        }
        // Another package can be made with fewer kernels (KernelProgram in Diesis.Tool.csproj).
        string usual = versions.Contains(Usual) ? Usual : versions[^1];

        if (args is ["--version"])
        {
            Console.WriteLine(About(versions));
            return 0;
        }

        string? version;
        int at = Array.IndexOf(args, "--lean");
        if (at >= 0)
        {
            version = at + 1 < args.Length ? KernelFor(args[at + 1]) : null;
            if (version is null || !versions.Contains(version))
            {
                Console.Error.WriteLine($"diesis: --lean needs one of {string.Join(", ", ReadBy(versions))}");
                return ExitUsage;
            }
            // One kernel serves several versions, and has a rule more for some of them. So it has to know which one is meant.
            AppContext.SetData("Diesis.Lean", args[at + 1]);
            args = [.. args[..at], .. args[(at + 2)..]];
        }
        else
        {
            version = LeanInUse.Of(args, Environment.CurrentDirectory, Environment.GetEnvironmentVariable) is { } used ? KernelFor(used) : usual;
            if (!versions.Contains(version)) version = usual;
        }
        return KernelContext.Run(Path.Combine(kernels, version), args);
    }

    /// <summary>The version of the program, and the versions of Lean whose kernel it has.</summary>
    internal static string About(IReadOnlyList<string> kernels)
    {
        string version = typeof(Program).Assembly.GetCustomAttribute<AssemblyInformationalVersionAttribute>()?.InformationalVersion ?? "of an unknown version";
        // The commit follows a plus sign.
        int commit = version.IndexOf('+', StringComparison.Ordinal);
        return $"diesis {(commit < 0 ? version : version[..commit])}, for Lean {string.Join(", ", ReadBy(kernels))}";
    }

    private static string KernelFor(string lean) => Covered.Contains(lean) ? Usual : lean;

    /// <summary>The versions of Lean whose files these kernels read.</summary>
    private static IEnumerable<string> ReadBy(IReadOnlyList<string> kernels) => kernels.Contains(Usual) ? Covered.Concat(kernels) : kernels;
}
