// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.IO;
using System.Security.Cryptography;
using Diesis.Load;

namespace Diesis.Cli;

/// <summary>An export as the reader reads it, with the SHA-256 of the bytes that the reader was given.</summary>
internal sealed class HashedExport : ReadOnceStream
{
    private readonly FileStream _file;
    private readonly IncrementalHash _hash = IncrementalHash.CreateHash(HashAlgorithmName.SHA256);

    private HashedExport(FileStream file)
        : base(file.SafeFileHandle, file.CanSeek ? file.Length : -1, pieceBytes: 1 << 20, waiting: 8, threads: 1)
    {
        _file = file;
        Start();
    }

    /// <summary>Opens the file. If it is compressed, the digest is that of the compressed file, as <c>sha256sum</c> gives it.</summary>
    /// <param name="lines">What the reader is to read: the file itself, or the text that is compressed in it.</param>
    public static HashedExport Open(string path, out Stream lines)
    {
        var file = new FileStream(path, FileMode.Open, FileAccess.Read, FileShare.Read, bufferSize: 0);
        HashedExport? export = null;
        try
        {
            bool isCompressed = CompressedExport.IsCompressed(file);
            export = new HashedExport(file);
            lines = isCompressed ? CompressedExport.Of(export, path) : export;
            return export;
        }
        catch
        {
            export?.Dispose();
            file.Dispose();
            throw;
        }
    }

    protected override void Take(ReadOnlySpan<byte> piece, long at) => _hash.AppendData(piece);

    /// <summary>The digest. The reader has read the file to its end when it gives an export.</summary>
    public Fingerprint Finish()
    {
        if (!AllTaken()) throw new InvalidOperationException("The export was not read to its end.");
        Span<byte> digest = stackalloc byte[Fingerprint.Size];
        _hash.GetHashAndReset(digest);
        _hash.Dispose();
        return Fingerprint.FromBytes(digest);
    }

    protected override void Dispose(bool disposing)
    {
        base.Dispose(disposing);
        if (disposing) _file.Dispose();
    }
}
