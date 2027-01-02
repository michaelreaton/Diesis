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
/// <para>
/// The text is given only if the file is one compressed text from its first byte to its last one. <c>GZipStream</c> does not
/// say so: a file that was cut off gives the text up to there and no error (.NET 10 and 11), and the first half of an export
/// can be an export. It also passes over what stands behind the text, and <c>gzip -d</c> can find more text there.
/// </para>
/// <para>
/// So the frame of the format (RFC 1952) is read here: its beginning, the compressed part, which has to end with the last
/// byte before the checksum, and the checksum and the length, which have to be those of what came out.
/// </para>
/// </remarks>
internal sealed class CompressedExport : Stream
{
    /// <summary>The fixed part of the beginning.</summary>
    private const int Beginning = 10;

    /// <summary>The checksum and the length, four bytes each.</summary>
    private const int End = 8;

    private readonly Stream _file;
    private readonly Packed _packed;
    private readonly DeflateStream _text;
    private readonly string _name;
    private uint _checksum = Checksum.OfNothing;
    private long _read;
    private bool _isWhole;

    private CompressedExport(Stream file, string name)
    {
        _file = file;
        _name = name;
        _packed = new Packed(file, file.Length - End);
        _text = new DeflateStream(_packed, CompressionMode.Decompress);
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

    /// <summary>The text of a compressed export.</summary>
    /// <param name="file">The compressed file, at its beginning. It is read once and in order.</param>
    /// <param name="name">Its name, for the message when it cannot be read.</param>
    public static CompressedExport Of(Stream file, string name)
    {
        if (!PassBeginning(file)) throw Damaged(name);
        return new CompressedExport(file, name);
    }

    /// <summary>How long the text of the file is, or less: four bytes of the file say it, which have no room for more than 4 GB, and a pipe does not say it.</summary>
    public static long LengthOf(string path)
    {
        using FileStream file = File.OpenRead(path);
        if (!file.CanSeek) return 0;
        // Asked once: another program may change the file now.
        long size = file.Length;
        if (size < Beginning + End || !IsCompressed(file)) return size;
        Span<byte> length = stackalloc byte[sizeof(uint)];
        file.Position = size - length.Length;
        file.ReadExactly(length);
        return Math.Max(BinaryPrimitives.ReadUInt32LittleEndian(length), size);
    }

    /// <summary>Reads what stands before the compressed part. False when this is no such beginning, or the file has no room for an end.</summary>
    private static bool PassBeginning(Stream file)
    {
        long end = file.Length - End;
        Span<byte> fixedPart = stackalloc byte[Beginning];
        if (end <= Beginning || file.ReadAtLeast(fixedPart, Beginning, throwOnEndOfStream: false) < Beginning) return false;
        // The one method that there is, and no mark that this reader does not know.
        if (!IsCompressed(fixedPart) || fixedPart[2] != 8 || (fixedPart[3] & 0xe0) != 0) return false;
        bool hasOwnChecksum = (fixedPart[3] & 2) != 0, hasMore = (fixedPart[3] & 4) != 0, hasName = (fixedPart[3] & 8) != 0, hasComment = (fixedPart[3] & 16) != 0;
        uint checksum = Checksum.Of(Checksum.OfNothing, fixedPart);

        if (hasMore)
        {
            Span<byte> size = [Next(ref checksum), Next(ref checksum)];
            for (int i = BinaryPrimitives.ReadUInt16LittleEndian(size); i > 0; i--) Next(ref checksum);
        }
        if (hasName) PassText(ref checksum);
        if (hasComment) PassText(ref checksum);
        if (hasOwnChecksum)
        {
            uint expected = ~checksum & 0xffff;
            Span<byte> own = [Next(ref checksum), Next(ref checksum)];
            if (BinaryPrimitives.ReadUInt16LittleEndian(own) != expected) return false;
        }
        return file.Position < end;

        // Past the end of the file it gives zeros, and then the position says so.
        byte Next(ref uint checksum)
        {
            Span<byte> one = [0];
            if (file.Position < end) file.ReadExactly(one);
            else file.Position = end;
            checksum = Checksum.Of(checksum, one);
            return one[0];
        }

        void PassText(ref uint checksum)
        {
            while (Next(ref checksum) != 0) { }
        }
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
            if (piece == 0)
            {
                CheckEnd();
                break;
            }
            _checksum = Checksum.Of(_checksum, buffer.Slice(read, piece));
            _read += piece;
            read += piece;
        }
        return read;
    }

    /// <summary>Called when no more text comes: whether the compressed part ended where it has to, and what came out is what went in.</summary>
    private void CheckEnd()
    {
        if (_isWhole) return;
        Span<byte> end = stackalloc byte[End];
        if (!_packed.EndsWithItsLastByte
            || _file.ReadAtLeast(end, End, throwOnEndOfStream: false) < End
            || BinaryPrimitives.ReadUInt32LittleEndian(end) != ~_checksum
            || BinaryPrimitives.ReadUInt32LittleEndian(end[sizeof(uint)..]) != unchecked((uint)_read))
        {
            throw Damaged(_name);
        }
        _isWhole = true;
    }

    /// <summary>
    /// Reads what is left. A reader that refuses a text has not seen the rest of it, and a damaged file says nothing about the
    /// export that it was made from.
    /// </summary>
    /// <exception cref="IOException">The file is damaged.</exception>
    public void ReadToEnd()
    {
        byte[] rest = new byte[1 << 16];
        while (Read(rest) != 0) { }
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
        if (disposing)
        {
            _text.Dispose();
            _file.Dispose();
        }
        base.Dispose(disposing);
    }

    /// <summary>
    /// The compressed part of the file. <see cref="DeflateStream"/> reads ahead and does not say where the compressed text ended
    /// in what it was given. So it gets the last byte alone. If it asked for that byte and for none behind it, the text ends there.
    /// </summary>
    private sealed class Packed(Stream file, long end) : Stream
    {
        private bool _wantedMore;

        public bool EndsWithItsLastByte => file.Position == end && !_wantedMore;

        public override int Read(Span<byte> buffer)
        {
            if (buffer.IsEmpty) return 0;
            long left = end - file.Position;
            int read = left <= 0 ? 0 : file.Read(buffer[..(int)Math.Clamp(left - 1, 1, buffer.Length)]);
            _wantedMore |= read == 0;
            return read;
        }

        public override int Read(byte[] buffer, int offset, int count) => Read(buffer.AsSpan(offset, count));
        public override bool CanRead => true;
        public override bool CanSeek => false;
        public override bool CanWrite => false;
        public override long Length => throw new NotSupportedException();
        public override long Position { get => throw new NotSupportedException(); set => throw new NotSupportedException(); }
        public override long Seek(long offset, SeekOrigin origin) => throw new NotSupportedException();
        public override void Flush() { }
        public override void SetLength(long value) => throw new NotSupportedException();
        public override void Write(byte[] buffer, int offset, int count) => throw new NotSupportedException();
    }

    /// <summary>The checksum of the format, CRC-32 as in RFC 1952, eight bytes at a time.</summary>
    private static class Checksum
    {
        /// <summary>To begin with. At the end the bits are turned around.</summary>
        public const uint OfNothing = uint.MaxValue;

        private static readonly uint[] Table = MakeTable();

        private static uint[] MakeTable()
        {
            var table = new uint[8 * 256];
            for (uint i = 0; i < 256; i++)
            {
                uint value = i;
                for (int bit = 0; bit < 8; bit++) value = (value >> 1) ^ ((value & 1) * 0xedb88320);
                table[i] = value;
            }
            for (int i = 256; i < table.Length; i++) table[i] = (table[i - 256] >> 8) ^ table[(byte)table[i - 256]];
            return table;
        }

        public static uint Of(uint before, ReadOnlySpan<byte> text)
        {
            ReadOnlySpan<uint> table = Table;
            uint sum = before;
            for (; text.Length >= sizeof(ulong); text = text[sizeof(ulong)..])
            {
                ulong eight = BinaryPrimitives.ReadUInt64LittleEndian(text) ^ sum;
                sum = table[0x700 + (byte)eight] ^ table[0x600 + (byte)(eight >> 8)] ^ table[0x500 + (byte)(eight >> 16)] ^ table[0x400 + (byte)(eight >> 24)]
                    ^ table[0x300 + (byte)(eight >> 32)] ^ table[0x200 + (byte)(eight >> 40)] ^ table[0x100 + (byte)(eight >> 48)] ^ table[(byte)(eight >> 56)];
            }
            foreach (byte b in text) sum = (sum >> 8) ^ table[(byte)(sum ^ b)];
            return sum;
        }
    }
}
