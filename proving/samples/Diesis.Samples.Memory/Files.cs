// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.IO;
using System.Linq;

namespace Diesis.Samples.Memory;

/// <summary>Files and directories. Each method leaves them as they were.</summary>
internal static class Files
{
    /// <summary>A name that no other program has at the same time.</summary>
    private static string Own(string name)
    {
        string own = "/tmp/diesis-samples-" + name;
        for (int id = Environment.ProcessId; id != 0; id >>= 4) own += (char)('a' + (id & 15));
        return own;
    }

    public static bool IsThere(string name) => File.Exists(name);
    public static bool IsDirectory(bool isRoot) => Directory.Exists(isRoot ? "/" : "/no such directory");
    public static string Whole(string name) => Path.GetFullPath(name);
    public static string Here() => Environment.CurrentDirectory;
    public static int OpensNothing(int n) { try { using FileStream it = File.OpenRead("/no such file"); return n; } catch (FileNotFoundException it) { return it.FileName!.Length + n; } }
    public static byte[] WritesAndReads(byte[] all)
    {
        string name = Own("bytes");
        File.WriteAllBytes(name, all);
        try { return File.ReadAllBytes(name); }
        finally { File.Delete(name); }
    }

    public static string WritesAndReadsText(string text)
    {
        string name = Own("text");
        File.WriteAllText(name, text);
        try { return File.ReadAllText(name); }
        finally { File.Delete(name); }
    }

    public static long Length(byte[] all)
    {
        string name = Own("length");
        File.WriteAllBytes(name, all);
        try { return new FileInfo(name).Length; }
        finally { File.Delete(name); }
    }

    public static int Streams(byte[] all)
    {
        string name = Own("stream");
        using var it = new FileStream(name, FileMode.Create, FileAccess.ReadWrite, FileShare.None, 16, FileOptions.DeleteOnClose);
        foreach (byte one in all) it.WriteByte(one);
        it.Position = 0;
        int sum = 0, next;
        while ((next = it.ReadByte()) >= 0) sum += next;
        return sum;
    }

    public static string[] Names(int n)
    {
        string name = Own("names");
        Directory.CreateDirectory(name);
        try
        {
            for (int i = 0; i < (n & 3); i++) File.WriteAllBytes(Path.Combine(name, "file" + i), []);
            return [.. Directory.GetFiles(name).Order(StringComparer.Ordinal)];
        }
        finally { Directory.Delete(name, recursive: true); }
    }

    public static bool Moves(byte[] all)
    {
        string from = Own("from"), to = Own("to");
        File.WriteAllBytes(from, all);
        File.Move(from, to, overwrite: true);
        bool isMoved = !File.Exists(from) && File.Exists(to);
        File.Delete(to);
        return isMoved;
    }
}
