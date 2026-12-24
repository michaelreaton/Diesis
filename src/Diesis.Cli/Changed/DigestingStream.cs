// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Concurrent;
using System.IO;
using System.Runtime.ExceptionServices;
using System.Threading;
using Microsoft.Win32.SafeHandles;

namespace Diesis.Cli.Changed;

/// <summary>
/// The export as the reader reads it, once and from its beginning, with the digest of every leaf
/// computed from the bytes that the reader was given.
/// </summary>
/// <remarks>
/// A record says that this build accepted certain bytes. They have to be the ones the kernel
/// checked, and not those that a second look at the file finds.
/// </remarks>
internal sealed class DigestingStream : Stream
{
    private readonly SafeFileHandle _file;
    private readonly long _length;
    private readonly BlockingCollection<(byte[] Bytes, int Count, long At)> _full;
    private readonly ConcurrentBag<byte[]> _empty = [];
    private readonly Thread[] _threads;
    private readonly Fingerprint[] _digests;
    private ExceptionDispatchInfo? _failure;
    private byte[] _buffer = new byte[LeafDigests.GroupBytes];
    private int _filled;
    private long _position, _given;

    public DigestingStream(SafeFileHandle file, long length, int jobs)
    {
        _file = file;
        _length = length;
        _digests = new Fingerprint[LeafDigests.CountFor(length)];
        _full = new BlockingCollection<(byte[], int, long)>(4 * jobs);
        _threads = new Thread[Math.Max(1, jobs / 2)];
        for (int i = 0; i < _threads.Length; i++)
        {
            _threads[i] = new Thread(Digest) { IsBackground = true };
            _threads[i].Start();
        }
    }

    private void Digest()
    {
        foreach ((byte[] bytes, int count, long at) in _full.GetConsumingEnumerable())
        {
            try
            {
                LeafDigests.Hash(bytes.AsSpan(0, count), _digests.AsSpan((int)(at / LeafDigests.LeafBytes)));
            }
            catch (Exception ex)
            {
                Interlocked.CompareExchange(ref _failure, ExceptionDispatchInfo.Capture(ex), null);
            }
            _empty.Add(bytes);
        }
    }

    /// <summary>The digests, or null when the reader did not read the file from its beginning to its end.</summary>
    public Fingerprint[]? Finish()
    {
        Dispose();
        foreach (Thread thread in _threads) thread.Join();
        _failure?.Throw();
        return _given == _length ? _digests : null;
    }

    private void HandOver()
    {
        _full.Add((_buffer, _filled, _given - _filled));
        _buffer = _empty.TryTake(out byte[]? used) ? used : new byte[LeafDigests.GroupBytes];
        _filled = 0;
    }

    public override int Read(Span<byte> buffer)
    {
        // The reader looks at the end of the file first, to see how many terms there are.
        int read = RandomAccess.Read(_file, buffer[..(int)Math.Min(buffer.Length, _length - _position)], _position);
        ReadOnlySpan<byte> given = buffer[..read];
        if (_position == _given)
        {
            _given += read;
            while (given.Length > 0)
            {
                int take = Math.Min(given.Length, _buffer.Length - _filled);
                given[..take].CopyTo(_buffer.AsSpan(_filled));
                given = given[take..];
                _filled += take;
                if (_filled == _buffer.Length)
                {
                    _given -= given.Length;
                    HandOver();
                    _given += given.Length;
                }
            }
        }
        _position += read;
        return read;
    }

    public override int Read(byte[] buffer, int offset, int count) => Read(buffer.AsSpan(offset, count));
    public override bool CanRead => true;
    public override bool CanSeek => true;
    public override bool CanWrite => false;
    public override long Length => _length;

    public override long Position
    {
        get => _position;
        set
        {
            ArgumentOutOfRangeException.ThrowIfNegative(value);
            _position = value;
        }
    }

    public override long Seek(long offset, SeekOrigin origin) => Position = offset + origin switch
    {
        SeekOrigin.Current => _position,
        SeekOrigin.End => _length,
        _ => 0,
    };

    public override void Flush() { }
    public override void SetLength(long value) => throw new NotSupportedException();
    public override void Write(byte[] buffer, int offset, int count) => throw new NotSupportedException();

    protected override void Dispose(bool disposing)
    {
        if (disposing && !_full.IsAddingCompleted)
        {
            if (_filled > 0) HandOver();
            _full.CompleteAdding();
        }
        base.Dispose(disposing);
    }
}
