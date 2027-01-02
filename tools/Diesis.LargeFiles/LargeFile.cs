// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Security.Cryptography;
using System.Threading.Tasks;
using Microsoft.Win32.SafeHandles;

namespace Diesis.LargeFiles;

/// <summary>The large export, and the places between its declarations where something can be put in.</summary>
internal sealed class LargeFile : IDisposable
{
    /// <summary>A place: the bytes before it, and how many names, levels and terms these define.</summary>
    public readonly record struct Place(long Offset, Counts Counts);

    private const int Chunk = 1 << 23;

    private readonly string _path;
    private readonly SafeFileHandle _file;
    private readonly long _length;

    /// <summary>The first line, with its end.</summary>
    public byte[] Header { get; private set; } = [];

    /// <summary>The place after the header, and the one after each declaration.</summary>
    public List<Place> Places { get; } = [];

    /// <summary>For each constant the first place that comes after it, and the content of its declaration.</summary>
    public Dictionary<ulong, (int Place, ulong Content)> Declared { get; } = [];

    public LargeFile(string path)
    {
        _path = path;
        _file = File.OpenHandle(path, options: FileOptions.SequentialScan);
        try
        {
            _length = RandomAccess.GetLength(_file);
            (Hash, Total) = Read();
        }
        catch
        {
            _file.Dispose(); // nobody has this object, so nobody else can
            throw;
        }
    }

    private (string Hash, Counts Total) Read()
    {
        var tables = new Tables();
        List<long> declared = [];
        long end = 0;
        using var hash = IncrementalHash.CreateHash(HashAlgorithmName.SHA256);
        foreach (ReadOnlyMemory<byte> lines in Chunks(0))
        {
            hash.AppendData(lines.Span);
            ReadOnlySpan<byte> rest = lines.Span;
            while (!rest.IsEmpty)
            {
                int length = rest.IndexOf((byte)'\n') + 1;
                // What is put in behind it would become a part of it.
                if (length == 0) throw new InvalidDataException($"{_path}: the last line has no end, so nothing can be put in behind it.");
                end += length;
                if (Places.Count == 0)
                {
                    Header = rest[..length].ToArray();
                    Places.Add(new(end, Counts.Start));
                }
                else
                {
                    Counts before = tables.Counts;
                    (LineKind kind, ulong content) = tables.Add(rest[..(length - 1)], declared);
                    if (kind == LineKind.Other && length > 1) throw new InvalidDataException($"{_path}: a line that defines nothing ends at byte {end}.");
                    if (kind == LineKind.Declaration)
                    {
                        Places.Add(new(end, before));
                        foreach (long name in declared) Declared.TryAdd(tables.Name(name), (Places.Count - 1, content));
                    }
                }
                rest = rest[length..];
            }
        }
        return (Convert.ToHexStringLower(hash.GetHashAndReset()), tables.Counts);
    }

    /// <summary>The SHA-256 of the file as it was read.</summary>
    public string Hash { get; }

    public Counts Total { get; }

    /// <summary>The place nearest to the middle by terms, and not before the one given.</summary>
    public int Middle(int from)
    {
        long half = (Places[from].Counts.Terms + Total.Terms) / 2;
        int after = Places.FindIndex(place => place.Counts.Terms >= half);
        return Math.Max(from, after < 0 ? Places.Count - 1 : after);
    }

    /// <summary>Writes the large file with something put in at the place.</summary>
    /// <param name="path">The file to write.</param>
    /// <param name="at">The number of the place.</param>
    /// <param name="insert">Writes what is put in, moved to this place.</param>
    /// <param name="size">How many names, levels and terms that has.</param>
    public void Write(string path, int at, Func<Counts, ReadOnlyMemory<byte>> insert, Counts size)
    {
        Place place = Places[at];
        using var to = new FileStream(path, FileMode.Create, FileAccess.Write, FileShare.None, 0);
        // Nothing that was written into it in the meantime may be taken for it, so it is read again with its hash each time.
        using var hash = IncrementalHash.CreateHash(HashAlgorithmName.SHA256);
        byte[] buffer = new byte[Chunk];
        for (long done = 0; done < place.Offset;)
        {
            int read = RandomAccess.Read(_file, buffer.AsSpan(0, (int)Math.Min(Chunk, place.Offset - done)), done);
            if (read == 0) throw new EndOfStreamException();
            hash.AppendData(buffer, 0, read);
            to.Write(buffer, 0, read);
            done += read;
        }
        to.Write(insert(place.Counts).Span);
        // A few pieces at a time, each on a thread of its own, written in their order.
        foreach (ReadOnlyMemory<byte>[] pieces in Chunks(place.Offset).Chunk(4))
        {
            foreach (ReadOnlyMemory<byte> piece in pieces) hash.AppendData(piece.Span);
            var moved = new Bytes[pieces.Length];
            try { Parallel.For(0, pieces.Length, i => moved[i] = Move(pieces[i].Span, place.Counts, size)); }
            catch (AggregateException) when (!IsTheSame()) { throw Changed(); } // it could be read before
            foreach (Bytes piece in moved) to.Write(piece.Written);
        }
        if (Convert.ToHexStringLower(hash.GetHashAndReset()) != Hash) throw Changed();
    }

    public static IOException Changed() => new("The large file has changed since it was read first.");

    /// <summary>Whether the file that has the name now is the one that was read. It can have been replaced, and this one still be open.</summary>
    public bool IsTheSame() => Contents.OfFile(_path) == Hash;

    private static Bytes Move(ReadOnlySpan<byte> lines, Counts from, Counts by)
    {
        var moved = new Bytes();
        var mover = new Mover(moved, from, by);
        while (!lines.IsEmpty)
        {
            int length = lines.IndexOf((byte)'\n') + 1;
            if (length == 0) length = lines.Length;
            Record.Visit(lines[..length], ref mover);
            lines = lines[length..];
        }
        return moved;
    }

    // Whole lines, about so many bytes at a time. Each piece has its own memory.
    private IEnumerable<ReadOnlyMemory<byte>> Chunks(long from)
    {
        while (from < _length)
        {
            int size = Chunk;
            while (true)
            {
                byte[] piece = new byte[(int)Math.Min(size, _length - from)];
                int read = 0;
                while (read < piece.Length)
                {
                    int more = RandomAccess.Read(_file, piece.AsSpan(read), from + read);
                    if (more == 0) throw new EndOfStreamException();
                    read += more;
                }
                int whole = from + read == _length ? read : piece.AsSpan().LastIndexOf((byte)'\n') + 1;
                if (whole == 0)
                {
                    size = checked(size * 2);
                    continue;
                }
                from += whole;
                yield return piece.AsMemory(0, whole);
                break;
            }
        }
    }

    public void Dispose() => _file.Dispose();
}
