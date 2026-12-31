// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.IO;
using System.IO.Compression;

namespace Diesis.Tests;

internal static class ProfileFixtures
{
    public static string DirectoryPath => Path.Combine(AppContext.BaseDirectory, "fixtures", "profiles");

    public static string Header { get; } = HeaderOf(LeanProfile.Version);

    /// <summary>The first line of an export from a version of Lean.</summary>
    public static string HeaderOf(string version) => File.ReadAllText(Path.Combine(DirectoryPath, version + ".json")).TrimEnd();

    internal static string Read438(string name)
    {
        using var file = File.OpenRead(Path.Combine(DirectoryPath, "438-" + name + ".ndjson.gz"));
        using var reader = new StreamReader(new GZipStream(file, CompressionMode.Decompress));
        return reader.ReadToEnd();
    }

    // The gate bodies are byte-identical across the 3.1 exports. Keep one copy.
    // Historical built-in bodies are also replayed as synthetic inputs on the new lines.
    public static string ForBuild(string text) => LeanProfile.Version == "4.36.0"
        ? text : Header + text[text.IndexOf('\n')..];

    public static string GateDirectory { get; } = PrepareGate();

    private static string PrepareGate()
    {
        string source = Path.Combine(AppContext.BaseDirectory, "fixtures", "gate");
        if (LeanProfile.Version == "4.36.0") return source;
        string target = OwnFolder.Create("gate");
        foreach (string path in Directory.EnumerateFiles(source, "*.ndjson"))
        {
            File.WriteAllText(Path.Combine(target, Path.GetFileName(path)), LeanProfile.Renovated
                ? Read438(Path.GetFileNameWithoutExtension(path)) : ForBuild(File.ReadAllText(path)));
        }
        return target;
    }
}
