// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Text;
using System.Text.Json.Nodes;
using System.Text.RegularExpressions;
using Diesis.Cli;
using Diesis.Kernel;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// What the tests share that ask a session and check the whole file, and compare the two answers. They are several classes because
/// a suite is divided into processes by classes, and because opening a base takes a tenth of a second and they open thousands.
/// </summary>
public abstract class SessionComparison : IDisposable
{
    private readonly string _dir = Directory.CreateTempSubdirectory("diesis-session-").FullName;

    // Small files, and several threads from the start of each where a test asks for them.
    protected SessionComparison() => CheckExport.FirstThreadStepsForTesting = 0;

    public void Dispose()
    {
        CheckExport.FirstThreadStepsForTesting = null;
        Directory.Delete(_dir, recursive: true);
        GC.SuppressFinalize(this);
    }

    protected string Write(string text, string name = "whole.ndjson")
    {
        string path = Path.Combine(_dir, name);
        File.WriteAllText(path, text);
        return path;
    }

    protected static CheckResult Ask(ProofSession session, string question, QuestionOptions? options = null)
        => session.Check(new MemoryStream(Encoding.UTF8.GetBytes(question)), options);

    // The declarations from one to another, with the lines they need.
    internal static string Part(ExportModel model, int from, int count)
    {
        ExportModel.Node[] all = [.. model.Declarations];
        model.Declarations.Clear();
        model.Declarations.AddRange(all.Skip(from).Take(count));
        string part = model.Write();
        model.Declarations.Clear();
        model.Declarations.AddRange(all);
        return part;
    }

    // Every name an export declares, with those of constructors and recursors.
    protected static string[] DeclaredNames(string export)
    {
        var names = new Dictionary<int, string> { [0] = "" };
        var declared = new List<string>();
        foreach (string line in export.TrimEnd('\n').Split('\n'))
        {
            JsonObject o = JsonNode.Parse(line)!.AsObject();
            if (o["in"] is { } index)
            {
                bool isNumber = o["num"] is not null;
                JsonObject at = (o["str"] ?? o["num"])!.AsObject();
                string prefix = names[at["pre"]!.GetValue<int>()], last = isNumber ? at["i"]!.ToString() : at["str"]!.GetValue<string>();
                names[index.GetValue<int>()] = (prefix.Length == 0 ? "" : prefix + ".") + last;
            }
            else if (o["inductive"] is JsonObject family)
            {
                foreach (string part in (string[])["types", "ctors", "recs"])
                    declared.AddRange(family[part]!.AsArray().Select(m => names[m!["name"]!.GetValue<int>()]));
            }
            else if (o["ie"] is null && o["il"] is null && o["meta"] is null)
            {
                declared.Add(names[o.First().Value!["name"]!.GetValue<int>()]);
            }
        }
        return [.. declared];
    }

    protected static void AssertSame(IReadOnlyDictionary<string, DeclarationInfo> expected, IReadOnlyDictionary<string, DeclarationInfo> actual, string what)
    {
        Assert.True(expected.Count == actual.Count, $"{what}: {expected.Count} constants, {actual.Count} in the session");
        foreach ((string name, DeclarationInfo whole) in expected)
        {
            DeclarationInfo mine = actual[name];
            string Say(DeclarationInfo d) => $"{d.Name} {d.Kind} {d.Statement} {string.Join(' ', d.Axioms.Select(a => (a.Name, a.Statement, a.IsStandard)))}";
            Assert.True(Say(whole) == Say(mine), $"{what}: {Say(whole)}\n{Say(mine)}");
        }
    }

    // The number of a line is that of the file asked about, and where the check of a file has the number of a name, a session has the name.
    protected static bool SaysTheSame(string whole, string session)
        => Regex.IsMatch(WithoutLines(session), "^" + Regex.Replace(Regex.Escape(WithoutLines(whole)), @"\\#[0-9]+", ".+") + "$", RegexOptions.Singleline);

    private static string WithoutLines(string reason) => Regex.Replace(reason, " at line [0-9]+", "");

    protected static bool IsDeclaration(string line)
        => ((string[])["{\"axiom\"", "{\"def\"", "{\"thm\"", "{\"opaque\"", "{\"quot\"", "{\"inductive\""]).Any(line.StartsWith);
}
