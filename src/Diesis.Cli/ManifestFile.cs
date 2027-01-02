// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using System.Text.Json;

namespace Diesis.Cli;

/// <summary>
/// The list of declaration fingerprints a full check accepted, which a later run may admit
/// without checking them again.
/// </summary>
/// <remarks>
/// <para>
/// A JSON object: <c>schema</c> (<see cref="Schema"/>), <c>fingerprintScheme</c>
/// (<see cref="Fingerprinter.Scheme"/>), <c>kernel</c> (<see cref="KernelIdentity"/> of the
/// build that wrote it, with its settings), <c>export</c> (the checked file's name, SHA-256 and Lean version, for
/// the reader's information), <c>count</c>, and <c>fingerprints</c>, sorted and distinct, one
/// per declaration (an inductive declaration with its constructors and recursors is one).
/// </para>
/// <para>
/// The file is trusted: whoever can change it can make the kernel skip anything. A run that
/// reads one therefore requires its SHA-256 on the command line and refuses a file with any
/// other, refuses one written by another kernel build or under another fingerprint scheme,
/// and a manifest is written only by a run that checked every declaration itself and
/// accepted the file.
/// </para>
/// </remarks>
internal sealed class ManifestFile
{
    public const string Schema = "diesis-manifest-1";

    private ManifestFile(string kernel, string scheme, HashSet<Fingerprint> entries, Fingerprint sha256, string exportName, string exportSha256)
    {
        Kernel = kernel;
        FingerprintScheme = scheme;
        Entries = entries;
        FileSha256 = sha256;
        ExportName = exportName;
        ExportSha256 = exportSha256;
    }

    public string Kernel { get; }
    public string FingerprintScheme { get; }
    public HashSet<Fingerprint> Entries { get; }
    public Fingerprint FileSha256 { get; }
    public string ExportName { get; }
    public string ExportSha256 { get; }

    /// <summary>Why a manifest cannot be used. Never a verdict on the export.</summary>
    public sealed class RefusedException(string message) : Exception(message);

    /// <summary>
    /// Reads a manifest, refusing it unless its bytes have <paramref name="pinned"/> as their
    /// SHA-256 and it was written by this kernel build under this fingerprint scheme.
    /// </summary>
    public static ManifestFile Load(string path, Fingerprint pinned)
    {
        byte[] bytes = File.ReadAllBytes(path);
        Fingerprint actual = Fingerprint.Of(bytes);
        if (actual != pinned)
            throw new RefusedException($"the manifest's SHA-256 is {actual.ToHex()}, not the pinned {pinned.ToHex()}");

        try
        {
            using JsonDocument doc = JsonDocument.Parse(bytes);
            JsonElement root = doc.RootElement;
            string schema = root.GetProperty("schema").GetString() ?? "";
            if (schema != Schema)
                throw new RefusedException($"the manifest's schema is '{schema}', not '{Schema}'");
            string scheme = root.GetProperty("fingerprintScheme").GetString() ?? "";
            if (scheme != Fingerprinter.Scheme)
                throw new RefusedException($"the manifest uses fingerprint scheme '{scheme}', and this build uses '{Fingerprinter.Scheme}'");
            string kernel = root.GetProperty("kernel").GetString() ?? "";
            string mine = KernelIdentity.WithSettings();
            if (kernel != mine)
                throw new RefusedException(
                    $"the manifest was written by kernel build '{kernel}', and this is '{mine}'; " +
                    "a manifest vouches only for what the build that wrote it checked");

            JsonElement export = root.GetProperty("export");
            string exportName = export.GetProperty("name").GetString() ?? "";
            string exportSha = export.GetProperty("sha256").GetString() ?? "";

            var entries = new HashSet<Fingerprint>();
            foreach (JsonElement e in root.GetProperty("fingerprints").EnumerateArray())
            {
                if (!Fingerprint.TryParseHex(e.GetString() ?? "", out Fingerprint fp))
                    throw new RefusedException("the manifest holds an entry that is not a SHA-256 digest");
                entries.Add(fp);
            }
            if (root.GetProperty("count").GetInt32() != entries.Count)
                throw new RefusedException("the manifest's count does not match its entries");

            return new ManifestFile(kernel, scheme, entries, actual, exportName, exportSha);
        }
        catch (Exception ex) when (ex is JsonException or KeyNotFoundException or InvalidOperationException or FormatException)
        {
            throw new RefusedException($"the manifest is not well formed: {ex.Message}");
        }
    }

    /// <summary>Writes a manifest and returns its SHA-256.</summary>
    public static Fingerprint Write(string path, IEnumerable<Fingerprint> fingerprints, string exportName, string exportSha256, string leanVersion)
    {
        var sorted = new SortedSet<Fingerprint>(fingerprints);
        using var buffer = new MemoryStream();
        using (var w = new Utf8JsonWriter(buffer, new JsonWriterOptions { Indented = false }))
        {
            w.WriteStartObject();
            w.WriteString("schema", Schema);
            w.WriteString("fingerprintScheme", Fingerprinter.Scheme);
            w.WriteString("kernel", KernelIdentity.WithSettings());
            w.WriteStartObject("export");
            w.WriteString("name", exportName);
            w.WriteString("sha256", exportSha256);
            w.WriteString("lean", leanVersion);
            w.WriteEndObject();
            w.WriteNumber("count", sorted.Count);
            w.WriteStartArray("fingerprints");
            foreach (Fingerprint fp in sorted) w.WriteStringValue(fp.ToHex());
            w.WriteEndArray();
            w.WriteEndObject();
        }
        buffer.WriteByte((byte)'\n');
        byte[] bytes = buffer.ToArray();
        File.WriteAllBytes(path, bytes);
        return Fingerprint.Of(bytes);
    }

    /// <summary>"; the file's SHA-256 is …", so a usage message can say what to pin.</summary>
    internal static string DescribeHash(string path)
    {
        try { return $"; the SHA-256 of {path} is {Fingerprint.Of(File.ReadAllBytes(path)).ToHex()}"; }
        catch (Exception ex) when (ex is IOException or UnauthorizedAccessException) { return ""; }
    }
}
