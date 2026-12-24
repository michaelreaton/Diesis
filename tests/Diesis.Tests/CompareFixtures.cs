// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using System.IO.Compression;
using System.Linq;
using System.Text.Json.Nodes;

namespace Diesis.Tests;

/// <summary>The exports under <c>tests/fixtures/compare</c> and <c>tests/fixtures/why</c>, as the build under test reads them.</summary>
internal static class CompareFixtures
{
    private static readonly Lazy<string> Prepared = new(() => Prepare("compare", "before", "after"));
    private static readonly Lazy<string> PreparedWhy = new(() => Prepare("why", "compiler"));

    private static string Prepare(string directory, params ReadOnlySpan<string> names)
    {
        string source = Path.Combine(AppContext.BaseDirectory, "fixtures", directory);
        string target = Directory.CreateDirectory(Path.Combine(source, LeanProfile.Version)).FullName;
        foreach (string name in names)
        {
            using var reader = new StreamReader(
                new GZipStream(File.OpenRead(Path.Combine(source, name + ".ndjson.gz")), CompressionMode.Decompress));
            string text = ProfileFixtures.ForBuild(reader.ReadToEnd());
            File.WriteAllText(Path.Combine(target, name + ".ndjson"), LeanProfile.Renovated ? WithRules(text) : text);
        }
        return target;
    }

    public static string Before => Path.Combine(Prepared.Value, "before.ndjson");
    public static string After => Path.Combine(Prepared.Value, "after.ndjson");
    public static string Compiler => Path.Combine(PreparedWhy.Value, "compiler.ndjson");

    /// <summary>
    /// States the rules of every inductive type, which format 3.2 has in the record, as Lean
    /// 4.38's own export of <c>Init</c> states them for types of the same shape.
    /// </summary>
    private static string WithRules(string text)
    {
        var sorts = new Dictionary<int, int>();
        var bodies = new Dictionary<int, int>();
        string[] lines = text.TrimEnd('\n').Split('\n');
        for (int i = 0; i < lines.Length; i++)
        {
            JsonObject o = JsonNode.Parse(lines[i])!.AsObject();
            if (o["sort"] is { } sort) sorts[o["ie"]!.GetValue<int>()] = sort.GetValue<int>();
            if (o["forallE"] is JsonObject pi) bodies[o["ie"]!.GetValue<int>()] = pi["body"]!.GetValue<int>();
            if (o["inductive"] is not JsonObject family) continue;
            foreach (JsonObject type in family["types"]!.AsArray().Select(t => t!.AsObject()))
            {
                JsonObject recursor = family["recs"]!.AsArray()[0]!.AsObject();
                int end = type["type"]!.GetValue<int>();
                while (bodies.TryGetValue(end, out int body)) end = body;
                bool large = recursor["levelParams"]!.AsArray().Count > type["levelParams"]!.AsArray().Count;
                bool impredicative = !large && sorts.TryGetValue(end, out int level) && level == 0;
                bool structure = type["ctors"]!.AsArray().Count == 1 && type["numIndices"]!.GetValue<int>() == 0 && !impredicative;
                type.Remove("isReflexive");
                type["isK"] = recursor["k"]!.GetValue<bool>();
                type["hasLargeElim"] = large;
                type["isImpredicative"] = impredicative;
                if (impredicative) recursor["rules"] = new JsonArray();
                type["hasProjections"] = structure;
                type["hasEta"] = structure && !type["isRec"]!.GetValue<bool>();
            }
            lines[i] = o.ToJsonString();
        }
        return string.Join('\n', lines) + "\n";
    }
}
