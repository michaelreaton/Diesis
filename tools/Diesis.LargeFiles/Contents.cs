// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Globalization;
using System.IO;
using System.Linq;
using System.Security.Cryptography;
using System.Text;
using System.Threading.Tasks;

namespace Diesis.LargeFiles;

/// <summary>Says by a hash what something is. A name can stay when what is behind it has changed.</summary>
internal static class Contents
{
    public static string Of(ReadOnlySpan<byte> bytes) => Convert.ToHexStringLower(SHA256.HashData(bytes));

    public static string Of(params string[] texts) => Of(Encoding.UTF8.GetBytes(string.Concat(texts.Select(static text => string.Create(CultureInfo.InvariantCulture, $"{text.Length}:{text}")))));
}

/// <summary>The files that a checker consists of: programs, libraries, and what they read. An answer belongs to these and to no others.</summary>
internal sealed class Programs
{
    private readonly string[] _roots;
    private readonly string _marks;

    /// <param name="folder">Where paths that are not whole begin.</param>
    /// <param name="paths">Files and folders.</param>
    public Programs(string folder, IEnumerable<string> paths)
    {
        _roots = [.. paths.Select(path => Path.GetFullPath(Path.Combine(folder, path)))];
        _marks = Marks();
        Hash = ToHash();
    }

    /// <summary>All of it: the names, who may run them, and what is in them.</summary>
    public string Hash { get; }

    /// <summary>Whether no file was written, added or taken away since. This looks at sizes and times, and takes no time itself.</summary>
    public bool SeemTheSame() => Marks() == _marks;

    /// <summary>Whether everything is what it was. This reads all of it again.</summary>
    public bool AreTheSame() => SeemTheSame() && ToHash() == Hash;

    private string Marks() => string.Join('\n', Files().Select(static file => string.Create(CultureInfo.InvariantCulture, $"{file.Full.FullName}\0{file.Full.Length}\0{file.Full.LastWriteTimeUtc.Ticks}")));

    private string ToHash()
    {
        (string Name, FileInfo Full)[] files = [.. Files()];
        string[] said = new string[files.Length];
        Parallel.For(0, files.Length, new ParallelOptions { MaxDegreeOfParallelism = 8 }, i =>
        {
            using FileStream file = files[i].Full.OpenRead();
            string mode = OperatingSystem.IsWindows() ? "" : files[i].Full.UnixFileMode.ToString();
            said[i] = Contents.Of(files[i].Name, mode, Convert.ToHexStringLower(SHA256.HashData(file)));
        });
        return Contents.Of(said);
    }

    private IEnumerable<(string Name, FileInfo Full)> Files()
    {
        for (int i = 0; i < _roots.Length; i++)
        {
            string root = _roots[i];
            if (!Directory.Exists(root))
            {
                var file = new FileInfo(root);
                if (!file.Exists) throw new FileNotFoundException($"{root} is not there.");
                yield return ($"{i}", file);
                continue;
            }
            foreach (FileInfo file in Below(new DirectoryInfo(root)).OrderBy(static file => file.FullName, StringComparer.Ordinal))
                yield return ($"{i}/{Path.GetRelativePath(root, file.FullName)}", file);
        }
    }

    private static IEnumerable<FileInfo> Below(DirectoryInfo folder)
    {
        foreach (FileSystemInfo one in folder.EnumerateFileSystemInfos())
        {
            if (one is FileInfo file) yield return file;
            else if (one.LinkTarget is not null) throw new InvalidDataException($"{one.FullName} is a link to another folder, and a change there would not be seen.");
            else foreach (FileInfo below in Below((DirectoryInfo)one)) yield return below;
        }
    }
}

/// <summary>Files that have their name only when all of them is written. A part of one can look like a whole one.</summary>
internal static class Whole
{
    public static void Write(string path, Action<FileStream> write, bool overwrite = false)
    {
        if (!overwrite && File.Exists(path)) throw new IOException($"{path} is there already.");
        string unfinished = $"{path}.{Guid.NewGuid():N}.unfinished";
        try
        {
            using (var file = new FileStream(unfinished, FileMode.CreateNew, FileAccess.Write, FileShare.None, 1 << 20)) write(file);
            File.Move(unfinished, path, overwrite);
        }
        finally
        {
            File.Delete(unfinished);
        }
    }
}
