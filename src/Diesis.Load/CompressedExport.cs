// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Buffers.Binary;
using System.IO;
using System.IO.Compression;
using Microsoft.Win32.SafeHandles;

namespace Diesis.Load;

/// <summary>An export that <c>gzip</c> compressed, read as the text that is in it.</summary>
/// <remarks>
/// .NET compares the checksum and the length at the end of such a file with what came out, but only
/// where there is an end. A file that was cut off gives the text up to there and no error (.NET 10
/// and 11), and the first half of an export can be an export. So the length is compared here once more,
/// and a file without one that fits is not read. That goes for several compressed files in a row too.
/// </remarks>
internal sealed class CompressedExport : Stream
{
    /// <summary>The beginning and the end of the format, without anything between them.</summary>
    private const int SmallestFile = 18;

    private readonly Stream _file;
    private readonly GZipStream _text;
    private readonly string _name;
    private readonly uint _length;
    private long _read;

    private CompressedExport(Stream file, string name, uint length)
    {
        _file = file;
        _name = name;
        _length = length;
        _text = new GZipStream(file, CompressionMode.Decompress);
    }

    /// <summary>Opens an export, compressed or not.</summary>
    public static Stream Open(string path)
    {
        FileStream file = File.OpenRead(path);
        try
        {
            return IsCompressed(file) ? Of(file, path) : file;
        }
        catch
        {
            file.Dispose();
            throw;
        }
    }

    /// <summary>Whether the file begins as <c>gzip</c> begins one. A pipe cannot be asked: what was read from it is gone.</summary>
    public static bool IsCompressed(FileStream file) => file.CanSeek && IsCompressed(file.SafeFileHandle);

    /// <summary>The same for the handle of a file that is no pipe.</summary>
    public static bool IsCompressed(SafeFileHandle file)
    {
        Span<byte> start = stackalloc byte[2];
        return RandomAccess.Read(file, start, 0) == 2 && IsCompressed(start);
    }

    /// <summary>The same for the first bytes of a text.</summary>
    public static bool IsCompressed(ReadOnlySpan<byte> start) => start is [0x1f, 0x8b, ..];

    /// <summary>The text of a compressed export. The stream is at its beginning and can go to another place.</summary>
    /// <param name="file">The compressed file.</param>
    /// <param name="name">Its name, for the message when it cannot be read.</param>
    public static CompressedExport Of(Stream file, string name)
    {
        if (file.Length < SmallestFile) throw Damaged(name);
        Span<byte> length = stackalloc byte[sizeof(uint)];
        file.Position = file.Length - length.Length;
        file.ReadExactly(length);
        file.Position = 0;
        return new CompressedExport(file, name, BinaryPrimitives.ReadUInt32LittleEndian(length));
    }

    /// <summary>How long the text of the file is, or less: four bytes of the file say it, which have no room for more than 4 GB.</summary>
    public static long LengthOf(string path)
    {
        using Stream file = Open(path);
        return file is CompressedExport compressed ? Math.Max(compressed._length, compressed._file.Length) : file.Length;
    }

    /// <summary>
    /// Fills the buffer unless the text ends, as a file does. .NET unpacks a small piece at a time, and a reader that looks
    /// for the end of a long line would begin at its start again for each of them.
    /// </summary>
    public override int Read(Span<byte> buffer)
    {
        int read = 0;
        while (read < buffer.Length)
        {
            int piece;
            try
            {
                piece = _text.Read(buffer[read..]);
            }
            catch (InvalidDataException)
            {
                throw Damaged(_name);
            }
            _read += piece;
            read += piece;
            if (piece != 0) continue;
            if (unchecked((uint)_read) != _length) throw Damaged(_name);
            break;
        }
        return read;
    }

    private static IOException Damaged(string name)
        => new($"{name} is compressed, and it is damaged, cut off or made of several compressed files in a row. If gzip -d can unpack it, check what comes out.");

    public override int Read(byte[] buffer, int offset, int count) => Read(buffer.AsSpan(offset, count));
    public override bool CanRead => true;
    public override bool CanSeek => false;
    public override bool CanWrite => false;
    public override long Length => throw new NotSupportedException();
    public override long Position { get => _read; set => throw new NotSupportedException(); }
    public override long Seek(long offset, SeekOrigin origin) => throw new NotSupportedException();
    public override void Flush() { }
    public override void SetLength(long value) => throw new NotSupportedException();
    public override void Write(byte[] buffer, int offset, int count) => throw new NotSupportedException();

    protected override void Dispose(bool disposing)
    {
        if (disposing) _text.Dispose();
        base.Dispose(disposing);
    }
}
