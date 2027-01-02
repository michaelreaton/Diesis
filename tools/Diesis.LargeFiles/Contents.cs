// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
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

    public static string OfFile(string path)
    {
        using FileStream file = File.OpenRead(path);
        return Convert.ToHexStringLower(SHA256.HashData(file));
    }
}

/// <summary>
/// The programs, libraries and other files of a checker, copied into a folder of their own. The checker runs there. So what is built again or
/// replaced while the tests run does not reach it, and it cannot write over itself, because nothing in this folder may be written.
/// </summary>
internal sealed class Programs : IDisposable
{
    private readonly DirectoryInfo _copy;

    /// <param name="from">Where the paths begin.</param>
    /// <param name="paths">Files and folders in it.</param>
    /// <param name="to">The folder to make.</param>
    public Programs(string from, IEnumerable<string> paths, string to)
    {
        _copy = Directory.CreateDirectory(to);
        try
        {
            foreach (string path in paths)
            {
                string name = Path.GetRelativePath(from, Path.Combine(from, path));
                if (Path.IsPathRooted(name) || name.Split(Path.DirectorySeparatorChar)[0] == "..") throw new InvalidDataException($"{path} is not in {from}.");
                Copy(Path.Combine(from, name), Path.Combine(to, name));
            }
            MayBeWritten(false);
            Hash = ToHash();
        }
        catch
        {
            Dispose();
            throw;
        }
    }

    /// <summary>All of it: the names, who may run them, and what is in them.</summary>
    public string Hash { get; }

    public string Folder => _copy.FullName;

    /// <summary>Whether everything is still what was copied. This reads all of it again.</summary>
    public bool AreTheSame() => ToHash() == Hash;

    private static void Copy(string from, string to)
    {
        Directory.CreateDirectory(Path.GetDirectoryName(to)!);
        if (!Directory.Exists(from))
        {
            File.Copy(from, to);
            return;
        }
        var folder = new DirectoryInfo(from);
        if (folder.LinkTarget is not null) throw new InvalidDataException($"{from} is a link to another folder. It could lead back to this one.");
        Directory.CreateDirectory(to);
        foreach (FileSystemInfo one in folder.EnumerateFileSystemInfos()) Copy(one.FullName, Path.Combine(to, one.Name));
    }

    private void MayBeWritten(bool may)
    {
        foreach (FileSystemInfo one in (FileSystemInfo[])[_copy, .. _copy.EnumerateFileSystemInfos("*", SearchOption.AllDirectories)])
            one.Attributes = may ? one.Attributes & ~FileAttributes.ReadOnly : one.Attributes | FileAttributes.ReadOnly;
    }

    private string ToHash()
    {
        FileInfo[] files = [.. _copy.EnumerateFiles("*", SearchOption.AllDirectories).OrderBy(static file => file.FullName, StringComparer.Ordinal)];
        string[] said = new string[files.Length];
        Parallel.For(0, files.Length, new ParallelOptions { MaxDegreeOfParallelism = 8 }, i =>
        {
            string mode = OperatingSystem.IsWindows() ? "" : files[i].UnixFileMode.ToString();
            said[i] = $"{Contents.OfFile(files[i].FullName)} {mode} {Path.GetRelativePath(Folder, files[i].FullName)}";
        });
        return Contents.Of(Encoding.UTF8.GetBytes(string.Join('\0', said)));
    }

    /// <summary>The folder can be deleted after this.</summary>
    public void Dispose() => MayBeWritten(true);
}

/// <summary>Files that have their name only when all of them is written. A part of one can look like a whole one.</summary>
internal static class Whole
{
    public static void Write(string path, Action<FileStream> write)
    {
        if (File.Exists(path)) throw new IOException($"{path} is there already.");
        string unfinished = $"{path}.{Guid.NewGuid():N}.unfinished";
        try
        {
            using (var file = new FileStream(unfinished, FileMode.CreateNew, FileAccess.Write, FileShare.None, 1 << 20)) write(file);
            File.Move(unfinished, path);
        }
        finally
        {
            File.Delete(unfinished);
        }
    }
}
