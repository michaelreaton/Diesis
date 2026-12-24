// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using System.Numerics;
using System.Threading;
using Microsoft.Win32.SafeHandles;

namespace Diesis.Cli.Changed;

/// <summary>
/// The lines of the new export that the check of the changed and affected declarations needs: those
/// declarations, every one they rest on, and the terms, levels and names of all of these. They are
/// copied from the file as they stand, so that the reader of exports reads them.
/// </summary>
internal sealed class Selection
{
    private readonly Changes _changes;
    private readonly ulong[] _terms, _names, _levels, _declarations;
    private readonly Stack<uint> _walk = new();
    private readonly Stack<int> _open = new();

    /// <summary>For each declaration that was selected, in the order of the file, whether it is unchanged.</summary>
    public List<bool> Unchanged { get; } = [];

    /// <summary>The lines, in pieces.</summary>
    public List<ReadOnlyMemory<byte>> Text { get; } = [];

    public long SelectedTerms { get; private set; }

    /// <summary>Whether the new export has nothing that the record does not have.</summary>
    public bool IsEmpty { get; private set; } = true;

    public Selection(Changes changes)
    {
        _changes = changes;
        _terms = new ulong[(changes.TermCount >> 6) + 1];
        _names = new ulong[(changes.NameCount >> 6) + 1];
        _levels = new ulong[(changes.LevelCount >> 6) + 1];
        _declarations = new ulong[(changes.DeclarationCount >> 6) + 1];
        for (int i = 0; i < changes.States.Length; i++)
            if (changes.States[i] != Status.Unchanged) Open(i + changes.DeclarationsBefore);

        // A line that the record does not have is read by the kernel's reader, whether or not a
        // declaration needs it.
        foreach (uint name in changes.NamesAdded) Add(_names, name);
        bool added = changes.NamesAdded.Count > 0;
        for (uint level = changes.LevelsBefore + 1; level <= changes.LevelCount; level++)
            if (!changes.IsLevelKnown(level)) added |= Add(_levels, level);
        for (uint term = changes.TermsBefore; term < changes.TermCount; term++)
            if (!changes.IsTermKnown(term)) Walk(term);
        if (_open.Count == 0 && SelectedTerms == 0 && !added) return;

        IsEmpty = false;
        // The kernel may ask for these without a term that names them.
        foreach (int declaration in changes.KnownByName) Open(declaration);
        while (_open.TryPop(out int declaration))
        {
            ReadOnlySpan<uint> numbers = changes.NumbersOf(declaration, out ReadOnlySpan<NumberClass> classes);
            for (int i = 0; i < numbers.Length; i++)
            {
                if (classes[i] == NumberClass.Term) Walk(numbers[i]);
                else if (classes[i] != NumberClass.Plain) Add(_names, numbers[i]);
            }
        }
    }

    private static bool Add(ulong[] set, uint item)
    {
        ref ulong word = ref set[item >> 6];
        ulong bit = 1UL << (int)(item & 63);
        if ((word & bit) != 0) return false;
        word |= bit;
        return true;
    }

    private static bool Has(ulong[] set, uint item) => (set[item >> 6] >> (int)(item & 63) & 1) != 0;

    private static bool HasAny(ulong[] set, uint from, uint to)
    {
        while (from < to)
        {
            ulong word = set[from >> 6] >> (int)(from & 63);
            uint inWord = Math.Min(64 - (from & 63), to - from);
            if (word != 0 && BitOperations.TrailingZeroCount(word) < (int)inWord) return true;
            from += inWord;
        }
        return false;
    }

    private void Open(int declaration)
    {
        if (Add(_declarations, (uint)declaration)) _open.Push(declaration);
    }

    private void Walk(uint root)
    {
        _walk.Push(root);
        while (_walk.TryPop(out uint term))
        {
            if (!Add(_terms, term)) continue;
            SelectedTerms++;
            uint a = _changes.TermAOf(term), b = _changes.TermBOf(term);
            switch ((TermKind)(_changes.TermKindOf(term) & TermKinds.Mask))
            {
                case TermKind.App or TermKind.Lam or TermKind.Forall:
                    _walk.Push(a);
                    _walk.Push(b);
                    break;
                case TermKind.Sort:
                    Add(_levels, a);
                    break;
                case TermKind.Const:
                    Constant(a);
                    for (uint i = _changes.FurtherAt(b); i > 0; i--) Add(_levels, _changes.FurtherAt(b + i));
                    break;
                case TermKind.Let:
                    _walk.Push(a);
                    _walk.Push(_changes.FurtherAt(b));
                    _walk.Push(_changes.FurtherAt(b + 1));
                    break;
                case TermKind.Proj:
                    Constant(a);
                    _walk.Push(_changes.FurtherAt(b + 1));
                    break;
            }
        }
    }

    // A constant that the export does not declare is left for the kernel to miss.
    private void Constant(uint name)
    {
        Add(_names, name);
        if (_changes.Owner[name] is >= 0 and var owner) Open(owner);
    }

    // ---- the text --------------------------------------------------------------------------

    /// <summary>
    /// Copies the lines. Every byte is compared with the digests that the file had when it was
    /// compared with the record, so a file that is changed in the meantime is noticed.
    /// </summary>
    public void Copy(SafeFileHandle file, long length, byte[] header, Fingerprint[] digests, int jobs)
    {
        // The names of binders are only in the text, so the names come second.
        var lines = new List<ReadOnlyMemory<byte>>();
        CopyLines(file, length, digests, jobs, lines, selectNames: false);
        for (uint level = _changes.LevelCount; level > 0; level--)
        {
            if (!Has(_levels, level)) continue;
            (LevelKind kind, uint a, uint b) = _changes.LevelOf(level);
            if (kind == LevelKind.Param)
            {
                Add(_names, a);
                continue;
            }
            Add(_levels, a);
            if (kind is LevelKind.Max or LevelKind.IMax) Add(_levels, b);
        }
        for (uint name = _changes.NameCount; name > 0; name--)
            if (Has(_names, name)) Add(_names, _changes.PrefixOf(name));

        Text.Add(header);
        CopyLines(file, length, digests, jobs, Text, selectNames: true);
        Text.AddRange(lines);
        for (int i = 0; i < _changes.DeclarationCount; i++)
            if (Has(_declarations, (uint)i))
                Unchanged.Add(i < _changes.DeclarationsBefore || _changes.States[i - _changes.DeclarationsBefore] == Status.Unchanged);
    }

    private const int BatchBytes = 1 << 20;

    [ThreadStatic]
    private static Grown<byte> _kept;

    private void CopyLines(
        SafeFileHandle file, long length, Fingerprint[] digests, int jobs, List<ReadOnlyMemory<byte>> into, bool selectNames)
    {
        // Runs of neighbouring declarations, each about as long as a batch.
        var batches = new List<(int From, int To)>();
        long batchStart = 0;
        for (int i = 0; i < _changes.DeclarationCount; i++)
        {
            Place before = _changes.PlaceAfter(i - 1), after = _changes.PlaceAfter(i);
            bool needed = selectNames
                ? HasAny(_names, before.Names + 1, after.Names + 1) || HasAny(_levels, before.Levels + 1, after.Levels + 1)
                : Has(_declarations, (uint)i) || HasAny(_terms, before.Terms, after.Terms);
            if (!needed) continue;
            if (batches.Count > 0 && batches[^1].To == i && after.Bytes - batchStart <= BatchBytes)
            {
                batches[^1] = (batches[^1].From, i + 1);
                continue;
            }
            batches.Add((i, i + 1));
            batchStart = before.Bytes;
        }

        var pieces = new ReadOnlyMemory<byte>[batches.Count];
        Workers.Each(jobs, batches.Count, k => pieces[k] = CopyBatch(file, length, digests, batches[k].From, batches[k].To, selectNames));
        into.AddRange(pieces);
    }

    private ReadOnlyMemory<byte> CopyBatch(SafeFileHandle file, long length, Fingerprint[] digests, int from, int to, bool selectNames)
    {
        long start = _changes.PlaceAfter(from - 1).Bytes, end = _changes.PlaceAfter(to - 1).Bytes;
        long origin = start / LeafDigests.LeafBytes * LeafDigests.LeafBytes;
        long last = Math.Min(length, (end + LeafDigests.LeafBytes - 1) / LeafDigests.LeafBytes * LeafDigests.LeafBytes);
        var bytes = GC.AllocateUninitializedArray<byte>(checked((int)(last - origin)));
        LeafDigests.ReadExactly(file, bytes, origin);
        var found = new Fingerprint[LeafDigests.CountFor(bytes.Length)];
        LeafDigests.Hash(bytes, found);
        if (!found.AsSpan().SequenceEqual(digests.AsSpan((int)(origin / LeafDigests.LeafBytes), found.Length)))
            throw new NotCoveredException("the export changed while it was read");

        ReadOnlySpan<byte> text = bytes.AsSpan((int)(start - origin), (int)(end - start));
        // The lines that are kept may be few, so they do not keep the room for all.
        Grown<byte> kept = _kept.Items is null ? new Grown<byte>(BatchBytes) : _kept;
        kept.Count = 0;
        int p = 0;
        for (int i = from; i < to; i++)
        {
            Place before = _changes.PlaceAfter(i - 1);
            uint name = before.Names, level = before.Levels, term = before.Terms;
            int stop = (int)(_changes.PlaceAfter(i).Bytes - start);
            while (p < stop)
            {
                int next = p + text[p..].IndexOf((byte)'\n') + 1;
                ReadOnlySpan<byte> line = text[p..next];
                bool keep;
                if (line.StartsWith("{\"in\":"u8)) keep = Has(_names, ++name) && selectNames;
                else if (line.StartsWith("{\"il\":"u8)) keep = Has(_levels, ++level) && selectNames;
                else if (next == stop) keep = Has(_declarations, (uint)i) && !selectNames;
                else if ((keep = Has(_terms, term++) && !selectNames)) KeepBinderName(line);
                if (keep) kept.Add(line);
                p = next;
            }
        }
        _kept = kept;
        return kept.Span.ToArray();
    }

    private void KeepBinderName(ReadOnlySpan<byte> line)
    {
        if (!line.StartsWith("{\"forallE\""u8) && !line.StartsWith("{\"ie\":"u8)) return;
        int at = line.IndexOf(",\"name\":"u8);
        if (at < 0) return;
        uint name = 0;
        for (at += 8; line[at] - (uint)'0' <= 9; at++) name = name * 10 + (line[at] - (uint)'0');
        Interlocked.Or(ref _names[name >> 6], 1UL << (int)(name & 63));
    }

    /// <summary>The selected lines as one stream.</summary>
    public Stream OpenText() => new PiecesStream(Text);

    private sealed class PiecesStream : Stream
    {
        private readonly List<ReadOnlyMemory<byte>> _pieces;
        private readonly long[] _starts;
        private long _position;
        private int _piece;

        public PiecesStream(List<ReadOnlyMemory<byte>> pieces)
        {
            _pieces = pieces;
            _starts = new long[pieces.Count + 1];
            for (int i = 0; i < pieces.Count; i++) _starts[i + 1] = _starts[i] + pieces[i].Length;
        }

        public override bool CanRead => true;
        public override bool CanSeek => true;
        public override bool CanWrite => false;
        public override long Length => _starts[^1];

        public override long Position
        {
            get => _position;
            set
            {
                ArgumentOutOfRangeException.ThrowIfNegative(value);
                _position = value;
                int found = Array.BinarySearch(_starts, value);
                _piece = found >= 0 ? found : ~found - 1;
            }
        }

        public override int Read(byte[] buffer, int offset, int count) => Read(buffer.AsSpan(offset, count));

        public override int Read(Span<byte> buffer)
        {
            int read = 0;
            while (read < buffer.Length && _piece < _pieces.Count)
            {
                ReadOnlySpan<byte> rest = _pieces[_piece].Span[(int)(_position - _starts[_piece])..];
                int take = Math.Min(rest.Length, buffer.Length - read);
                rest[..take].CopyTo(buffer[read..]);
                read += take;
                _position += take;
                if (_position == _starts[_piece + 1]) _piece++;
            }
            return read;
        }

        public override long Seek(long offset, SeekOrigin origin) => Position = offset + origin switch
        {
            SeekOrigin.Current => _position,
            SeekOrigin.End => Length,
            _ => 0,
        };

        public override void Flush() { }
        public override void SetLength(long value) => throw new NotSupportedException();
        public override void Write(byte[] buffer, int offset, int count) => throw new NotSupportedException();
    }
}
