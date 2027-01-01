// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Globalization;
using System.IO;
using System.Text.Json;
using Diesis.Load.Compiled;

namespace Diesis.Cli.Project;

/// <summary>
/// What Lake wrote down beside a compiled module: from which text, against which other modules
/// and to which files it was compiled.
/// </summary>
/// <remarks>It tells a build that is out of date. It is a file that anybody can write, so it proves nothing.</remarks>
internal sealed class BuildRecord
{
    /// <summary>The form of the record that Lake writes from Lean 4.33 to 4.38, the only one read here.</summary>
    private const string KnownSchema = "2025-09-10";

    private BuildRecord()
    {
    }

    /// <summary>The path the source file had when it was compiled. Empty for a module that was fetched and not built here.</summary>
    public string SourcePath { get; private set; } = "";

    public ulong SourceHash { get; private set; }

    /// <summary>The files that make up the module, by what follows the module's name in theirs, for example <c>.olean</c>.</summary>
    public Dictionary<string, ulong> Outputs { get; } = new(StringComparer.Ordinal);

    /// <summary>What was read of each imported module that Lake builds itself: the module, which of its files, and their hash.</summary>
    public List<(string Module, string Files, ulong Hash)> Imports { get; } = [];

    /// <summary>Whether the files of a module are those that Lake wrote down, each by the hash of its content.</summary>
    public bool IsAbout(CompiledModule module)
    {
        if (Outputs.Count != module.Files.Count) return false;
        foreach (CompiledFile file in module.Files)
        {
            string ending = file.Path[(module.Path.Length - ".olean".Length)..];
            if (!Outputs.TryGetValue(ending, out ulong hash) || hash != file.ContentHash()) return false;
        }
        return true;
    }

    /// <exception cref="InvalidDataException">It is not a record this reader knows.</exception>
    public static BuildRecord Read(string path)
    {
        var record = new BuildRecord();
        try
        {
            using JsonDocument document = JsonDocument.Parse(File.ReadAllBytes(path));
            JsonElement root = document.RootElement;
            if (root.GetProperty("schemaVersion").GetString() is var schema && schema != KnownSchema)
                throw new InvalidDataException($"it has the form '{schema}' and this Diesis knows '{KnownSchema}'");
            if (root.GetProperty("outputs") is not { ValueKind: JsonValueKind.Object } outputs)
                throw new InvalidDataException("it says that nothing was compiled");
            foreach (JsonElement output in outputs.GetProperty("o").EnumerateArray())
            {
                string file = output.GetString() ?? "";
                int dot = file.IndexOf('.', StringComparison.Ordinal);
                if (dot < 0 || !record.Outputs.TryAdd(file[dot..], HashIn(file[..dot]))) throw new InvalidDataException($"it names '{file}' as a compiled file");
            }
            if (root.TryGetProperty("inputs", out JsonElement inputs))
                foreach (JsonElement input in inputs.EnumerateArray()) record.AddInput(input, atTop: true);
        }
        catch (Exception ex) when (ex is JsonException or InvalidOperationException or KeyNotFoundException or FormatException)
        {
            throw new InvalidDataException($"it is not a build record of Lake: {ex.Message}");
        }
        return record;
    }

    // An input is a caption with a hash, or with a list of further inputs.
    private void AddInput(JsonElement input, bool atTop)
    {
        string caption = input[0].GetString() ?? "";
        if (input[1].ValueKind == JsonValueKind.Array)
        {
            foreach (JsonElement inner in input[1].EnumerateArray()) AddInput(inner, atTop: false);
            return;
        }
        ulong hash = HashIn(input[1].GetString() ?? "");
        if (atTop && caption.EndsWith(".lean", StringComparison.Ordinal))
        {
            if (SourcePath.Length > 0) throw new InvalidDataException("it names two source files");
            SourcePath = caption;
            SourceHash = hash;
        }
        int colon = caption.IndexOf(':', StringComparison.Ordinal);
        if (!atTop && colon > 0 && caption.AsSpan(colon + 1).StartsWith("import")) Imports.Add((caption[..colon], caption[(colon + 1)..], hash));
    }

    private static ulong HashIn(string text)
        => text.Length == 16 ? ulong.Parse(text, NumberStyles.AllowHexSpecifier, CultureInfo.InvariantCulture) : throw new FormatException($"'{text}' is no hash");
}
