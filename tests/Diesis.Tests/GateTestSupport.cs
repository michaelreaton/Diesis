// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Text.Json;
using System.Text.Json.Nodes;
using Diesis.Cli;

namespace Diesis.Tests;

/// <summary>
/// An export held as its lines, for tests that run the gate on a real export and on edited
/// copies of it.
/// </summary>
/// <remarks>
/// The fixtures under <c>tests/fixtures/gate</c> are Lean 4.36 exports of
/// <c>GateFixture.lean</c> made by <c>lean4export</c> (the commands are in that file's
/// directory's README). Edits here change a record by name, as an attacker editing the file would.
/// </remarks>
internal sealed class ExportText
{
    private readonly Dictionary<int, string> _names = new() { [0] = "" };

    private ExportText(List<string> lines)
    {
        Lines = lines;
        foreach (string line in lines)
        {
            JsonNode? n = JsonNode.Parse(line);
            if (n?["in"] is { } index && n["str"] is JsonObject str)
            {
                string pre = _names[str["pre"]!.GetValue<int>()];
                _names[index.GetValue<int>()] = (pre.Length == 0 ? "" : pre + ".") + str["str"]!.GetValue<string>();
            }
            else if (n?["in"] is { } index2 && n["num"] is JsonObject num)
            {
                string pre = _names[num["pre"]!.GetValue<int>()];
                _names[index2.GetValue<int>()] = (pre.Length == 0 ? "" : pre + ".") + num["i"]!.GetValue<long>();
            }
        }
    }

    public List<string> Lines { get; }

    public static string FixturePath(string file) => Path.Combine(ProfileFixtures.GateDirectory, file);

    public static ExportText Load(string file) => new([.. File.ReadAllLines(FixturePath(file))]);

    public ExportText Copy() => new([.. Lines]);

    public string NameText(int index) => _names[index];

    public int Name(string dotted)
        => _names.First(kv => kv.Value == dotted).Key;

    private static readonly string[] DeclarationKeys = ["thm", "def", "axiom", "opaque", "quot", "inductive"];

    /// <summary>The line of the declaration record that introduces a name.</summary>
    public int DeclarationLine(string dotted)
    {
        int name = Name(dotted);
        for (int i = 0; i < Lines.Count; i++)
        {
            JsonObject o = JsonNode.Parse(Lines[i])!.AsObject();
            foreach (string key in DeclarationKeys)
            {
                if (o[key] is not JsonObject d) continue;
                if (key == "inductive")
                {
                    if (d["types"]!.AsArray().Any(t => t!["name"]!.GetValue<int>() == name)) return i;
                }
                else if (d["name"]!.GetValue<int>() == name)
                {
                    return i;
                }
            }
        }
        throw new InvalidOperationException($"no declaration of {dotted}");
    }

    /// <summary>The record body of a declaration (the object under its kind key) and its kind.</summary>
    public (string Kind, JsonObject Body) Declaration(string dotted)
    {
        JsonObject o = JsonNode.Parse(Lines[DeclarationLine(dotted)])!.AsObject();
        foreach (string key in DeclarationKeys)
            if (o[key] is JsonObject d) return (key, d);
        throw new InvalidOperationException("not a declaration");
    }

    /// <summary>Replaces a declaration's record.</summary>
    public void SetDeclaration(string dotted, string kind, JsonObject body)
        => Lines[DeclarationLine(dotted)] = new JsonObject { [kind] = body.DeepClone() }.ToJsonString();

    public void RemoveDeclaration(string dotted) => Lines.RemoveAt(DeclarationLine(dotted));

    public int NextIndex(string key)
        => Lines.Select(l => JsonNode.Parse(l)![key]).Where(v => v is not null).Select(v => v!.GetValue<int>()).DefaultIfEmpty(-1).Max() + 1;

    /// <summary>Adds a string name component under the root and returns its index.</summary>
    public int AddName(string component)
    {
        int index = NextIndex("in");
        Lines.Add(new JsonObject { ["in"] = index, ["str"] = new JsonObject { ["pre"] = 0, ["str"] = component } }.ToJsonString());
        _names[index] = component;
        return index;
    }

    /// <summary>Adds a term record (<paramref name="body"/> holds its kind key) and returns its index.</summary>
    public int AddExpr(JsonObject body)
    {
        int index = NextIndex("ie");
        body["ie"] = index;
        Lines.Add(body.ToJsonString());
        return index;
    }

    public void Add(string kind, JsonObject body) => Lines.Add(new JsonObject { [kind] = body.DeepClone() }.ToJsonString());

    /// <summary>Replaces every occurrence of a text in every line.</summary>
    public void ReplaceEverywhere(string from, string to)
    {
        for (int i = 0; i < Lines.Count; i++) Lines[i] = Lines[i].Replace(from, to, StringComparison.Ordinal);
    }

    public string Write(string directory, string file)
    {
        string path = Path.Combine(directory, file);
        File.WriteAllText(path, string.Join('\n', Lines) + "\n");
        return path;
    }
}

/// <summary>Runs the real entry point with the console captured.</summary>
internal static class Cli
{
    /// <remarks>
    /// A small file is finished by the first thread before the others are needed. A test that asks for several threads is about them,
    /// so here they check every file from its start. Only the command of the Arena, and <see cref="RunAsUsual"/>, run as the program does.
    /// </remarks>
    public static (int Exit, string Out, string Err) Run(params string[] args)
    {
        if (args is ["--arena-export", ..] || CheckExport.FirstThreadStepsForTesting is not null) return RunAsUsual(args);
        CheckExport.FirstThreadStepsForTesting = 0;
        try { return RunAsUsual(args); }
        finally { CheckExport.FirstThreadStepsForTesting = null; }
    }

    public static (int Exit, string Out, string Err) RunAsUsual(params string[] args)
    {
        TextWriter stdout = Console.Out, stderr = Console.Error;
        var output = new StringWriter { NewLine = "\n" };
        var error = new StringWriter { NewLine = "\n" };
        Console.SetOut(output);
        Console.SetError(error);
        try
        {
            int exit = Program.Main(args);
            return (exit, output.ToString(), error.ToString());
        }
        finally
        {
            Console.SetOut(stdout);
            Console.SetError(stderr);
        }
    }

    public static (int Exit, string Out, string Err) RunWithKernel(bool useValueChecker, params string[] args)
        => WithKernel(useValueChecker, () => Run(args));

    public static T WithKernel<T>(bool useValueChecker, Func<T> run)
    {
        string? previous = Environment.GetEnvironmentVariable("DIESIS_VALUE_CHECKER");
        Environment.SetEnvironmentVariable("DIESIS_VALUE_CHECKER", useValueChecker ? "1" : "0");
        try { return run(); }
        finally { Environment.SetEnvironmentVariable("DIESIS_VALUE_CHECKER", previous); }
    }

    public static string LastLine(string text) => text.TrimEnd('\n').Split('\n')[^1];

    public static JsonElement Json(string path)
    {
        using JsonDocument doc = JsonDocument.Parse(File.ReadAllBytes(path));
        return doc.RootElement.Clone();
    }

    public static JsonElement Target(JsonElement report, string name)
        => report.GetProperty("targets").EnumerateArray().Single(t => t.GetProperty("name").GetString() == name);

    public static string[] Strings(JsonElement array)
        => [.. array.EnumerateArray().Select(e => e.GetString()!)];
}
