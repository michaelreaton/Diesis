// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.IO;
using System.IO.Compression;
using System.Text;
using System.Text.Json;
using Diesis.Cli.Project;

namespace Diesis.Tool;

/// <summary>Finds out which Lean a command is about: the one that wrote the export, or the one the project is built with.</summary>
/// <remarks>
/// What is found here only picks the kernel. That kernel reads the same place again, and declines a file or a
/// project of another Lean than its own. So a wrong answer costs a verdict and never makes one.
/// </remarks>
internal static class LeanInUse
{
    /// <summary>How much of an export is looked at for its first line. The line leanexport writes has about 200 bytes.</summary>
    private const int FirstLine = 4096;

    /// <summary>The version, or null when nothing says one.</summary>
    /// <param name="folder">Where the command is run.</param>
    /// <param name="setting">The value of an environment variable, or null.</param>
    public static string? Of(string[] args, string folder, Func<string, string?> setting)
    {
        try
        {
            return Export(args) is { } export ? OfExport(Path.Combine(folder, export)) : OfProject(Path.Combine(folder, ServedFolder(args) ?? NamedFolder(args, folder) ?? ""), setting);
        }
        catch (Exception ex) when (ex is IOException or UnauthorizedAccessException or InvalidDataException)
        {
            return null; // the kernel meets the same trouble and says so
        }
    }

    // The options that take an export have it right after them. Of two exports the second is the one that is checked.
    private static string? Export(string[] args) => args switch
    {
        ["--compare", _, var second, ..] => second,
        // Behind these the name of an axiom or a definition stands first.
        ["--why" or "--seal", _, var file, ..] => file,
        ["--compare" or "--check-export" or "--arena-export" or "--show" or "--changed", var file, ..] => file,
        // A command that only the program behind this one knows: what looks like an export is one.
        [var command, var file, ..] when command.StartsWith("--", StringComparison.Ordinal)
            && (file.EndsWith(".ndjson", StringComparison.Ordinal) || file.EndsWith(".ndjson.gz", StringComparison.Ordinal)) => file,
        _ => null,
    };

    // The server for agents is told its folder, in front of its option or behind it.
    private static string? ServedFolder(string[] args) => args switch
    {
        ["mcp", "--jobs", _, var folder, ..] => folder,
        ["mcp", var folder, ..] when !folder.StartsWith('-') => folder,
        _ => null,
    };

    // A command that only the program behind this one knows, and what it is about is a folder with a Lean project: that one counts, and not where the command is run.
    private static string? NamedFolder(string[] args, string from) => args switch
    {
        [var command, var folder, ..] when command.StartsWith("--", StringComparison.Ordinal) && folder.Length > 0 && LeanProject.IsPackage(Path.Combine(from, folder)) => folder,
        _ => null,
    };

    private static string? OfExport(string path)
    {
        // A pipe has no length. What is read from it here is gone for the kernel, and who only opens and closes it ends the program that writes to it.
        if ((File.ResolveLinkTarget(path, returnFinalTarget: true) ?? new FileInfo(path)) is FileInfo { Exists: true, Length: 0 }) return null;
        byte[] start = new byte[FirstLine];
        using FileStream plain = File.OpenRead(path);
        if (!plain.CanSeek) return null;
        using Stream file = IsCompressed(plain) ? new GZipStream(plain, CompressionMode.Decompress) : plain;
        int length = Array.IndexOf(start, (byte)'\n', 0, file.ReadAtLeast(start, start.Length, throwOnEndOfStream: false));
        if (length < 0) return null;
        try
        {
            using JsonDocument line = JsonDocument.Parse(start.AsMemory(0, length));
            return line.RootElement.GetProperty("meta").GetProperty("lean").GetProperty("version").GetString();
        }
        catch (Exception ex) when (ex is JsonException or System.Collections.Generic.KeyNotFoundException or InvalidOperationException)
        {
            return null;
        }
    }

    private static bool IsCompressed(FileStream file)
    {
        bool isCompressed = file.ReadByte() == 0x1f && file.ReadByte() == 0x8b;
        file.Position = 0;
        return isCompressed;
    }

    // Lean writes its version after the first seven bytes of each compiled module, filled up with zeros.
    private static string? OfProject(string folder, Func<string, string?> setting)
    {
        if (LeanProject.Find(folder, setting)?.LeanFolder is not { } lean) return null;
        Span<byte> start = stackalloc byte[40];
        using FileStream file = File.OpenRead(Path.Combine(lean, "lib", "lean", "Init.olean"));
        if (file.ReadAtLeast(start, start.Length, throwOnEndOfStream: false) < start.Length || !start.StartsWith("olean"u8)) return null;
        return Encoding.ASCII.GetString(start[7..].TrimEnd((byte)0));
    }
}
