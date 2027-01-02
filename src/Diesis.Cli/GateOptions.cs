// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;

namespace Diesis.Cli;

/// <summary>What a declaration must be for the gate. <see cref="Any"/> accepts every kind.</summary>
internal enum ExpectedKind
{
    Theorem,
    Definition,
    Opaque,
    Axiom,
    Quot,
    Inductive,
    Constructor,
    Recursor,
    Any,
}

/// <summary>
/// The options of <c>--check-export</c> after the file name: the targets, the policy, the
/// report, and the manifest. With none of them a run is a plain check, unchanged.
/// </summary>
internal sealed class GateOptions
{
    /// <summary>Target names in the order given, as written.</summary>
    public List<string> Targets { get; } = [];

    public bool AllTheorems { get; private set; }

    /// <summary>Expected kind per target text. A target not listed must be a theorem.</summary>
    public Dictionary<string, ExpectedKind> ExpectedKinds { get; } = new(StringComparer.Ordinal);

    /// <summary>Expected statement fingerprint per target text.</summary>
    public Dictionary<string, Fingerprint> ExpectedStatements { get; } = new(StringComparer.Ordinal);

    /// <summary>
    /// The allow-list, null when none was given (then axioms are reported and not judged). An
    /// entry's fingerprint is the statement the axiom must have; null for a standard axiom
    /// means the built-in one.
    /// </summary>
    public List<(string Name, Fingerprint? Statement)>? AllowedAxioms { get; private set; }

    public string StatementScheme { get; private set; } = "v1";
    public long? MemoryLimitBytes { get; private set; }

    public string? JsonPath { get; private set; }

    /// <summary>Set once the JSON report for this run has been written.</summary>
    internal bool ReportWritten { get; set; }
    public string? WriteManifestPath { get; private set; }
    public string? ManifestPath { get; private set; }
    public Fingerprint? ManifestSha256 { get; private set; }

    /// <summary>Whether any option asks for more than a plain check.</summary>
    public bool HasPolicy => Targets.Count > 0 || AllTheorems || AllowedAxioms is not null;

    internal bool RequiresGate => HasPolicy || JsonPath is not null || NamesManifest;

    /// <summary>Whether a manifest is read or written, which takes the fingerprint of every declaration in file order.</summary>
    internal bool NamesManifest => ManifestPath is not null || WriteManifestPath is not null;

    public const string Usage =
        "       diesis --check-export <export.ndjson> [--target NAME]... [--all-theorems]\n" +
        "              [--expect-kind NAME=KIND]... [--expect-statement NAME=SHA256]...\n" +
        "              [--allow-axioms NAME[=SHA256][,NAME[=SHA256]]...] [--json PATH]\n" +
        "              [--statement-scheme v1|v2] [--memory-limit BYTES]\n" +
        "              [--write-manifest PATH | --manifest PATH --manifest-sha256 SHA256]\n" +
        "       With --memory-limit, --write-manifest or --manifest the check runs on one thread.";

    /// <summary>Parses the options; on a usage error writes it and returns null.</summary>
    public static GateOptions? Parse(ReadOnlySpan<string> args, TextWriter error)
    {
        ArgumentNullException.ThrowIfNull(error);
        var o = new GateOptions();
        for (int i = 0; i < args.Length; i++)
        {
            string option = args[i];
            if (option == "--all-theorems")
            {
                o.AllTheorems = true;
                continue;
            }

            if (i + 1 >= args.Length)
                return Fail(error, $"{option} needs a value");
            string value = args[++i];
            switch (option)
            {
                case "--target":
                    o.AddTarget(value);
                    break;
                case "--expect-kind":
                {
                    if (!SplitLast(value, out string name, out string kindText) || !TryParseKind(kindText, out ExpectedKind kind))
                        return Fail(error, $"--expect-kind needs NAME=KIND with KIND one of {KindList}, not '{value}'");
                    o.AddTarget(name);
                    o.ExpectedKinds[name] = kind;
                    break;
                }
                case "--expect-statement":
                {
                    if (!SplitLast(value, out string name, out string hex) || !Fingerprint.TryParseHex(hex, out Fingerprint fp))
                        return Fail(error, $"--expect-statement needs NAME=SHA256 with 64 hexadecimal digits, not '{value}'");
                    o.AddTarget(name);
                    o.ExpectedStatements[name] = fp;
                    break;
                }
                case "--allow-axioms":
                {
                    o.AllowedAxioms ??= [];
                    foreach (string entry in value.Split(',', StringSplitOptions.RemoveEmptyEntries | StringSplitOptions.TrimEntries))
                    {
                        Fingerprint? pin = null;
                        string name = entry;
                        if (SplitLast(entry, out string n, out string hex))
                        {
                            if (!Fingerprint.TryParseHex(hex, out Fingerprint fp))
                                return Fail(error, $"--allow-axioms: '{entry}' must be NAME or NAME=SHA256");
                            name = n;
                            pin = fp;
                        }
                        else if (!StandardAxioms.IsStandard(name))
                        {
                            return Fail(error,
                                $"--allow-axioms: '{name}' is not one of {string.Join(", ", StandardAxioms.Names)}, " +
                                "so its statement must be pinned as NAME=SHA256; an axiom allowed by name alone could state anything");
                        }
                        o.AllowedAxioms.Add((name, pin));
                    }
                    break;
                }
                case "--statement-scheme":
                    if (value is not ("v1" or "v2"))
                        return Fail(error, "--statement-scheme needs v1 or v2");
                    o.StatementScheme = value;
                    break;
                case "--memory-limit":
                    if (o.MemoryLimitBytes is not null || !ResourceGuard.TryParseBytes(value, out long bytes))
                        return Fail(error, "--memory-limit needs one positive byte count");
                    o.MemoryLimitBytes = bytes;
                    break;
                case "--json":
                    o.JsonPath = value;
                    break;
                case "--write-manifest":
                    o.WriteManifestPath = value;
                    break;
                case "--manifest":
                    o.ManifestPath = value;
                    break;
                case "--manifest-sha256":
                    if (!Fingerprint.TryParseHex(value, out Fingerprint sha))
                        return Fail(error, $"--manifest-sha256 needs 64 hexadecimal digits, not '{value}'");
                    o.ManifestSha256 = sha;
                    break;
                default:
                    return Fail(error, $"unknown option '{option}'");
            }
        }

        if (o.AllowedAxioms is not null && !o.AllTheorems && o.Targets.Count == 0)
            return Fail(error, "--allow-axioms needs --target, --expect-kind, --expect-statement or --all-theorems");
        if (o.ManifestPath is not null && o.WriteManifestPath is not null)
            return Fail(error, "--manifest and --write-manifest cannot be combined: a manifest lists only what its own run checked");
        if (o.ManifestSha256 is not null && o.ManifestPath is null)
            return Fail(error, "--manifest-sha256 needs --manifest");
        if (o.ManifestPath is not null && o.ManifestSha256 is null)
            return Fail(error, "--manifest needs --manifest-sha256: the manifest is trusted, so the gate must pin it" +
                               ManifestFile.DescribeHash(o.ManifestPath));
        return o;
    }

    private void AddTarget(string name)
    {
        if (!Targets.Contains(name)) Targets.Add(name);
    }

    private static bool SplitLast(string text, out string name, out string value)
    {
        int eq = text.LastIndexOf('=');
        if (eq <= 0 || eq == text.Length - 1)
        {
            name = value = "";
            return false;
        }
        name = text[..eq];
        value = text[(eq + 1)..];
        return true;
    }

    private const string KindList = "theorem, definition, opaque, axiom, quot, inductive, constructor, recursor, any";

    public static bool TryParseKind(string text, out ExpectedKind kind)
    {
        (bool ok, kind) = text switch
        {
            "theorem" => (true, ExpectedKind.Theorem),
            "definition" => (true, ExpectedKind.Definition),
            "opaque" => (true, ExpectedKind.Opaque),
            "axiom" => (true, ExpectedKind.Axiom),
            "quot" => (true, ExpectedKind.Quot),
            "inductive" => (true, ExpectedKind.Inductive),
            "constructor" => (true, ExpectedKind.Constructor),
            "recursor" => (true, ExpectedKind.Recursor),
            "any" => (true, ExpectedKind.Any),
            _ => (false, ExpectedKind.Any),
        };
        return ok;
    }

    private static GateOptions? Fail(TextWriter error, string message)
    {
        error.WriteLine($"usage: {message}");
        return null;
    }
}
