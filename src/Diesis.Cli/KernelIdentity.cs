// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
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
public static class KernelIdentity
{
    private static readonly Lazy<string> Computed = new(Compute);

    public static string Value => Computed.Value;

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
public static class FileDigest
{
    public static Fingerprint Of(string path)
    {
        using FileStream stream = File.OpenRead(path);
        Span<byte> digest = stackalloc byte[Fingerprint.Size];
        SHA256.HashData(stream, digest);
        return Fingerprint.FromBytes(digest);
    }
}
