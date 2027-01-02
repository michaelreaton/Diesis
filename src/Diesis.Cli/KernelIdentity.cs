// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections;
using System.Collections.Generic;
using System.Globalization;
using System.IO;
using System.Reflection;
using System.Security.Cryptography;
using System.Text;

namespace Diesis.Cli;

/// <summary>
/// Identifies the exact kernel build: its version and the SHA-256 of the assemblies that make
/// up the checker, or of the native executable when there are none.
/// </summary>
/// <remarks>
/// A manifest says "this build checked these declarations". A different build may decide
/// differently (a fix may reject what an older build accepted), so a manifest is used only by
/// the build that wrote it. Managed Release builds normalize checkout paths so clean clones
/// of the same revision with the same SDK and build settings can exchange manifests.
/// </remarks>
internal static class KernelIdentity
{
    private static readonly Lazy<string> Computed = new(Compute);

    public static string Value => Computed.Value;

    /// <summary>
    /// The build and the settings that change how it checks. What a run accepted is taken over only by a run in which
    /// both are the same.
    /// </summary>
    internal static string WithSettings()
    {
        var kernel = new StringBuilder(Value);
        var settings = new SortedDictionary<string, string>(StringComparer.Ordinal);
        foreach (DictionaryEntry entry in Environment.GetEnvironmentVariables())
        {
            // Where names of settings ignore case, one in small letters is read as well.
            if (entry.Key is not string key || !key.StartsWith("DIESIS_", StringComparison.OrdinalIgnoreCase)) continue;
            // Another number of threads gives the same verdict, and a limit of memory can only end a run without one.
            if (key.Equals("DIESIS_JOBS", StringComparison.OrdinalIgnoreCase)
                || key.Equals(ResourceGuard.MemoryLimitEnvironmentVariable, StringComparison.OrdinalIgnoreCase)) continue;
            settings.Add(key, (string?)entry.Value ?? "");
        }

        // With the length of each value, so that no value can read like another setting.
        foreach ((string key, string value) in settings)
            kernel.Append(CultureInfo.InvariantCulture, $" {key}={value.Length}:{value}");
        return kernel.ToString();
    }

    private static string Compute()
    {
        Assembly[] parts = [typeof(TypeChecker).Assembly, typeof(Diesis.Load.ExportReader).Assembly, typeof(KernelIdentity).Assembly];
        using var hash = IncrementalHash.CreateHash(HashAlgorithmName.SHA256);
        bool usedProcess = false;
        foreach (Assembly assembly in parts)
        {
            string name = assembly.GetName().Name ?? "";
            string file = Path.Combine(AppContext.BaseDirectory, name + ".dll");
            if (!File.Exists(file))
            {
                // A native or single-file build has no separate assemblies: the executable is the build.
                if (usedProcess) continue;
                file = Environment.ProcessPath ?? throw new InvalidOperationException("the checker cannot locate its own code to identify its build");
                usedProcess = true;
            }
            hash.AppendData(Encoding.UTF8.GetBytes(name + "\0"));
            hash.AppendData(File.ReadAllBytes(file));
        }

        string version = typeof(KernelIdentity).Assembly
            .GetCustomAttribute<AssemblyInformationalVersionAttribute>()?.InformationalVersion ?? "unknown";
        return $"diesis {version} lean {LeanProfile.Version} build sha256:{Convert.ToHexStringLower(hash.GetHashAndReset())}";
    }
}

/// <summary>The SHA-256 of a file, read in chunks so a large export is never held whole.</summary>
internal static class FileDigest
{
    public static Fingerprint Of(string path)
    {
        using FileStream stream = File.OpenRead(path);
        Span<byte> digest = stackalloc byte[Fingerprint.Size];
        SHA256.HashData(stream, digest);
        return Fingerprint.FromBytes(digest);
    }
}
