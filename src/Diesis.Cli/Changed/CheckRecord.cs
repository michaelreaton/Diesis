// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using System.Runtime.CompilerServices;
using System.Runtime.InteropServices;
using System.Text;
using System.Threading;
using Microsoft.Win32.SafeHandles;

namespace Diesis.Cli.Changed;

/// <summary>
/// A file about one export every declaration of which this build accepted: the digests of its
/// bytes, and its lines in tables, so that a later export can be compared with it.
/// </summary>
/// <remarks>
/// <para>
/// The file is trusted. Whoever can write it can make the kernel skip anything, as with a manifest.
/// What it is protected against is accident: another build wrote it, a disk or a program damaged it,
/// the run that wrote it was interrupted. The head names the build and has a digest of itself. It
/// holds the digest of every 8 KiB of the tables, and no part of a table is used before it was
/// compared with its digest.
/// </para>
/// <para>
/// It is written under another name and renamed when it is complete, and only by
/// <see cref="ChangedCommand"/> at the end of an accepted run.
/// </para>
/// </remarks>
internal sealed class CheckRecord : IDisposable
{
    private static ReadOnlySpan<byte> Magic => "DIESIS\u0000R"u8;
    /// <summary>
    /// The bytes of a table that have one digest. A page is eight times that. A walk through the
    /// terms of a few declarations touches pages all over the tables, so they are small.
    /// </summary>
    private const int LeafBytes = 1 << 13;
    private const int PageBytes = LeafBytes * LeafDigests.GroupLeaves;

    private readonly SafeFileHandle _file;

    public required string Path { get; init; }
    public required long ExportLength { get; init; }

    /// <summary>The first line of the export.</summary>
    public required byte[] Header { get; init; }

    /// <summary>The digest of every leaf of the export.</summary>
    public required Fingerprint[] ExportDigests { get; init; }
    public required Skeletons Skeletons { get; init; }

    /// <summary>The ids of the names the kernel finds by name (<see cref="Changed.KnownNames"/>), 0 for one the export does not have.</summary>
    public required uint[] KnownNames { get; init; }

    public Column<uint> NamePrefix { get; private init; } = null!;
    public Column<ulong> NameEnd { get; private init; } = null!;
    public Column<byte> Text { get; private init; } = null!;
    public Column<byte> LevelKind { get; private init; } = null!;
    public Column<uint> LevelA { get; private init; } = null!;
    public Column<uint> LevelB { get; private init; } = null!;
    public Column<byte> TermKind { get; private init; } = null!;
    public Column<uint> TermA { get; private init; } = null!;
    public Column<uint> TermB { get; private init; } = null!;
    public Column<uint> Further { get; private init; } = null!;
    public Column<Place> Declarations { get; private init; } = null!;
    public Column<uint> Skeleton { get; private init; } = null!;
    public Column<uint> Numbers { get; private init; } = null!;

    private CheckRecord(SafeFileHandle file) => _file = file;

    public void Dispose() => _file.Dispose();

    /// <summary>One table of the record, read as it is asked for.</summary>
    internal interface IColumn
    {
        long Bytes { get; }
        Fingerprint[] Digests { get; }
        void ReadBytes(long at, Span<byte> into);

        /// <summary>The bytes as they are in the file. If they are damaged, so is a copy that keeps their digests.</summary>
        void ReadUnchecked(long at, Span<byte> into);
    }

    internal sealed class Column<T>(SafeFileHandle file, long origin, long count, Fingerprint[] digests) : IColumn where T : unmanaged
    {
        // A power of two of entries.
        private static readonly int PageShift = int.Log2(CheckRecord.PageBytes / Unsafe.SizeOf<T>());
        private static int PageEntries => 1 << PageShift;

        private readonly T[]?[] _pages = new T[]?[(count + PageEntries - 1) >> PageShift];

        public long Count => count;
        public long Bytes => count * Unsafe.SizeOf<T>();
        public Fingerprint[] Digests => digests;

        public T this[long index]
        {
            [MethodImpl(MethodImplOptions.AggressiveInlining)]
            get => (_pages[index >> PageShift] ?? Load(index >> PageShift))[(int)(index & (PageEntries - 1))];
        }

        [MethodImpl(MethodImplOptions.NoInlining)]
        private T[] Load(long page)
        {
            long from = page << PageShift;
            var entries = GC.AllocateUninitializedArray<T>((int)Math.Min(PageEntries, count - from));
            CopyTo(from, entries);
            // Two threads may read one page. They read the same.
            return Interlocked.CompareExchange(ref _pages[page], entries, null) ?? entries;
        }

        /// <summary>The entries from <paramref name="from"/> on, compared with their digests.</summary>
        public void CopyTo(long from, Span<T> into)
        {
            ArgumentOutOfRangeException.ThrowIfGreaterThan(from + into.Length, count);
            ReadBytes(from * Unsafe.SizeOf<T>(), MemoryMarshal.AsBytes(into));
        }

        public T[] Part(long from, long to, int jobs)
        {
            var part = GC.AllocateUninitializedArray<T>(checked((int)(to - from)));
            Workers.Each(jobs, (part.Length + PageEntries - 1) >> PageShift, i =>
            {
                int at = i << PageShift;
                CopyTo(from + at, part.AsSpan(at, Math.Min(PageEntries, part.Length - at)));
            });
            return part;
        }

        public void ReadUnchecked(long at, Span<byte> into) => LeafDigests.ReadExactly(file, into, origin + at);

        public void ReadBytes(long at, Span<byte> into)
        {
            if (into.IsEmpty) return;
            long first = at / LeafBytes * LeafBytes;
            long end = Math.Min(Bytes, (at + into.Length + LeafBytes - 1) / LeafBytes * LeafBytes);
            // Whole leaves are read into place, others by way of a buffer.
            byte[]? buffer = null;
            Span<byte> whole = into;
            if (first != at || end != at + into.Length) whole = buffer = GC.AllocateUninitializedArray<byte>((int)(end - first));
            LeafDigests.ReadExactly(file, whole, origin + first);
            var found = new Fingerprint[LeafDigests.CountFor(whole.Length, LeafBytes)];
            LeafDigests.Hash(whole, found, LeafBytes);
            if (!found.AsSpan().SequenceEqual(digests.AsSpan((int)(first / LeafBytes), found.Length)))
                throw new NotCoveredException("the record is damaged");
            if (buffer is not null) buffer.AsSpan((int)(at - first), into.Length).CopyTo(into);
        }
    }

    // ---- reading ---------------------------------------------------------------------------

    /// <summary>Opens a record that this build wrote. Anything else is <see cref="NotCoveredException"/>.</summary>
    public static CheckRecord Open(string path, string kernel)
    {
        SafeFileHandle file = File.OpenHandle(path, FileMode.Open, FileAccess.Read, FileShare.Read | FileShare.Delete);
        try
        {
            return Open(file, path, kernel);
        }
        catch (Exception ex)
        {
            file.Dispose();
            // A length or a count that is out of range is damage as well.
            if (ex is EndOfStreamException or FormatException or ArgumentException or OverflowException or DecoderFallbackException)
                throw new NotCoveredException("the record is damaged");
            throw;
        }
    }

    private static CheckRecord Open(SafeFileHandle file, string path, string kernel)
    {
        long length = RandomAccess.GetLength(file);
        Span<byte> start = stackalloc byte[16];
        if (length < start.Length) throw new NotCoveredException("the record is damaged");
        LeafDigests.ReadExactly(file, start, 0);
        if (!start[..8].SequenceEqual(Magic)) throw new NotCoveredException("the file is not a record of this command");
        long headBytes = MemoryMarshal.Read<long>(start[8..]);
        if (headBytes < start.Length + Fingerprint.Size || headBytes > length || headBytes > Array.MaxLength)
            throw new NotCoveredException("the record is damaged");
        var head = new byte[headBytes];
        LeafDigests.ReadExactly(file, head, 0);
        ReadOnlySpan<byte> covered = head.AsSpan(0, head.Length - Fingerprint.Size);
        if (Fingerprint.Of(covered) != Fingerprint.FromBytes(head.AsSpan(covered.Length)))
            throw new NotCoveredException("the record is damaged");

        using var r = new BinaryReader(new MemoryStream(head, start.Length, covered.Length - start.Length), Utf8);
        string by = r.ReadString();
        if (by != kernel)
            throw new NotCoveredException($"the record was written by another build ({by}), and it says only what that build accepted");
        long exportLength = r.ReadInt64();
        byte[] header = r.ReadBytes(r.ReadInt32());
        var skeletons = new Skeletons();
        int texts = r.ReadInt32();
        for (int i = 0; i < texts; i++)
        {
            string text = r.ReadString();
            var classes = new NumberClass[r.ReadInt32()];
            for (int k = 0; k < classes.Length; k++) classes[k] = (NumberClass)r.ReadByte();
            if (skeletons.Of(text, classes) != i) throw new FormatException();
        }
        var known = new uint[r.ReadInt32()];
        for (int i = 0; i < known.Length; i++) known[i] = r.ReadUInt32();
        Fingerprint[] exportDigests = ReadDigests(r, exportLength, LeafDigests.LeafBytes);
        long origin = headBytes;
        Column<T> Next<T>() where T : unmanaged
        {
            long count = r.ReadInt64();
            long bytes = checked(count * Unsafe.SizeOf<T>());
            var column = new Column<T>(file, origin, count, ReadDigests(r, bytes, LeafBytes));
            origin = checked(origin + bytes);
            return column;
        }
        var record = new CheckRecord(file)
        {
            Path = path,
            ExportLength = exportLength,
            Header = header,
            ExportDigests = exportDigests,
            Skeletons = skeletons,
            KnownNames = known,
            NamePrefix = Next<uint>(),
            NameEnd = Next<ulong>(),
            Text = Next<byte>(),
            LevelKind = Next<byte>(),
            LevelA = Next<uint>(),
            LevelB = Next<uint>(),
            TermKind = Next<byte>(),
            TermA = Next<uint>(),
            TermB = Next<uint>(),
            Further = Next<uint>(),
            Declarations = Next<Place>(),
            Skeleton = Next<uint>(),
            Numbers = Next<uint>(),
        };
        if (origin != length) throw new FormatException();
        return record;
    }

    private static Fingerprint[] ReadDigests(BinaryReader r, long bytes, int leafBytes)
    {
        ArgumentOutOfRangeException.ThrowIfNegative(bytes);
        var digests = new Fingerprint[LeafDigests.CountFor(bytes, leafBytes)];
        Span<byte> into = MemoryMarshal.AsBytes(digests.AsSpan());
        if (r.BaseStream.Length - r.BaseStream.Position < into.Length) throw new EndOfStreamException();
        r.BaseStream.ReadExactly(into);
        return digests;
    }

    // ---- writing ---------------------------------------------------------------------------

    private static readonly UTF8Encoding Utf8 = new(encoderShouldEmitUTF8Identifier: false, throwOnInvalidBytes: true);

    /// <summary>What a record of the export that was just accepted holds.</summary>
    internal sealed class Contents
    {
        public required string Kernel { get; init; }
        public required long ExportLength { get; init; }
        public required byte[] Header { get; init; }
        public required Fingerprint[] ExportDigests { get; init; }
        public required Skeletons Skeletons { get; init; }
        public required uint[] KnownNames { get; init; }

        /// <summary>The lines after the start of <see cref="Tables"/> only; what is before is the same in <see cref="Earlier"/>.</summary>
        public required ExportTables Tables { get; init; }
        public CheckRecord? Earlier { get; init; }
    }

    /// <summary>
    /// What a record of a whole export holds, or <see cref="NotCoveredException"/> when it has
    /// something that the comparison with a record relies on not to be there: a name that is stated
    /// twice, a constant that is declared twice or named before it is declared.
    /// </summary>
    public static Contents OfWhole(
        string kernel, long length, byte[] header, Fingerprint[] digests, Skeletons skeletons, ExportTables tables, int jobs)
    {
        var names = new NameParts(0, tables.NamePrefix, tables.NameEnd, tables.Text, 0);
        _ = new NameMatch(new NameParts(0, [], [], [], 0), names, null, _ => throw new InvalidOperationException(), jobs);

        var declared = new bool[names.Count + 1];
        uint term = 0;
        for (int i = 0; i < tables.Declarations.Length; i++)
        {
            NumberClass[] classes = skeletons.Classes((int)tables.Skeleton[i]);
            int first = i == 0 ? 0 : (int)tables.Declarations[i - 1].Numbers;
            for (int k = 0; k < classes.Length; k++)
            {
                if (classes[k] != NumberClass.Introduced) continue;
                ref bool taken = ref declared[tables.Numbers[first + k]];
                if (taken) throw new NotCoveredException("the export declares a constant twice");
                taken = true;
            }
            for (; term < tables.Declarations[i].Terms; term++)
                if ((TermKind)(tables.TermKind[term] & TermKinds.Mask) is Changed.TermKind.Const or Changed.TermKind.Proj
                    && !declared[tables.TermA[term]])
                    throw NamedTooEarly();
        }
        return new Contents
        {
            Kernel = kernel,
            ExportLength = length,
            Header = header,
            ExportDigests = digests,
            Skeletons = skeletons,
            KnownNames = Changed.KnownNames.In(names),
            Tables = tables,
        };
    }

    public static NotCoveredException NamedTooEarly() => new("the export names a constant that is not declared before");

    // One table to write: the first bytes of an earlier one, and new ones after them.
    private sealed record Source(IColumn? Earlier, long Before, NewBytes New, long Count, long Bytes);

    private delegate ReadOnlySpan<byte> NewBytes();

    /// <summary>Writes a record next to its place and moves it there when it is complete.</summary>
    public static void Write(string path, Contents contents, int jobs)
    {
        ExportTables t = contents.Tables;
        CheckRecord? earlier = contents.Earlier;
        Place start = t.Start;
        static Source Of<T>(Column<T>? earlier, long before, T[] items) where T : unmanaged
            => new(earlier, before * Unsafe.SizeOf<T>(), () => MemoryMarshal.AsBytes<T>(items),
                before + items.Length, (before + items.Length) * Unsafe.SizeOf<T>());
        Source[] sources =
        [
            Of(earlier?.NamePrefix, start.Names, t.NamePrefix),
            Of(earlier?.NameEnd, start.Names, t.NameEnd),
            Of(earlier?.Text, (long)start.Text, t.Text),
            Of(earlier?.LevelKind, start.Levels, t.LevelKind),
            Of(earlier?.LevelA, start.Levels, t.LevelA),
            Of(earlier?.LevelB, start.Levels, t.LevelB),
            Of(earlier?.TermKind, start.Terms, t.TermKind),
            Of(earlier?.TermA, start.Terms, t.TermA),
            Of(earlier?.TermB, start.Terms, t.TermB),
            Of(earlier?.Further, start.Further, t.Further),
            Of(earlier?.Declarations, t.DeclarationsBefore, t.Declarations),
            Of(earlier?.Skeleton, t.DeclarationsBefore, t.Skeleton),
            Of(earlier?.Numbers, (long)start.Numbers, t.Numbers),
        ];
        var digests = new Fingerprint[sources.Length][];
        var work = new List<(int Column, long At)>();
        for (int i = 0; i < sources.Length; i++)
        {
            digests[i] = new Fingerprint[LeafDigests.CountFor(sources[i].Bytes, LeafBytes)];
            for (long at = 0; at < sources[i].Bytes; at += LeafDigests.GroupBytes) work.Add((i, at));
        }

        // The size of the head does not depend on the digests in it.
        long headBytes = Head(contents, sources, digests).Length;
        var origins = new long[sources.Length + 1];
        origins[0] = headBytes;
        for (int i = 0; i < sources.Length; i++) origins[i + 1] = origins[i] + sources[i].Bytes;

        string partial = path + ".partial";
        // Nobody else may write it at the same time.
        using (SafeFileHandle file = File.OpenHandle(partial, FileMode.Create, FileAccess.ReadWrite, FileShare.None,
                   FileOptions.None, preallocationSize: origins[^1]))
        {
            Workers.Each(jobs, work.Count, i =>
            {
                (int column, long at) = work[i];
                Source source = sources[column];
                byte[] buffer = _writeBuffer ??= GC.AllocateUninitializedArray<byte>(LeafDigests.GroupBytes);
                Span<byte> bytes = buffer.AsSpan(0, (int)Math.Min(LeafDigests.GroupBytes, source.Bytes - at));
                Span<Fingerprint> into = digests[column].AsSpan((int)(at / LeafBytes), LeafDigests.CountFor(bytes.Length, LeafBytes));
                int before = (int)Math.Clamp(source.Before - at, 0, bytes.Length);
                if (before == LeafDigests.GroupBytes)
                {
                    source.Earlier!.ReadUnchecked(at, bytes);
                    source.Earlier.Digests.AsSpan((int)(at / LeafBytes), into.Length).CopyTo(into);
                }
                else
                {
                    if (before > 0) source.Earlier!.ReadBytes(at, bytes[..before]);
                    source.New().Slice((int)Math.Max(0, at - source.Before), bytes.Length - before).CopyTo(bytes[before..]);
                    LeafDigests.Hash(bytes, into, LeafBytes);
                }
                RandomAccess.Write(file, bytes, origins[column] + at);
            });
            RandomAccess.Write(file, Head(contents, sources, digests), 0);
        }
        // Some systems do not replace a file that is open.
        earlier?.Dispose();
        File.Move(partial, path, overwrite: true);
    }

    [ThreadStatic]
    private static byte[]? _writeBuffer;

    private static byte[] Head(Contents contents, Source[] sources, Fingerprint[][] digests)
    {
        using var buffer = new MemoryStream();
        using var w = new BinaryWriter(buffer, Utf8);
        w.Write(Magic);
        w.Write(0L);
        w.Write(contents.Kernel);
        w.Write(contents.ExportLength);
        w.Write(contents.Header.Length);
        w.Write(contents.Header);
        w.Write(contents.Skeletons.Count);
        for (int i = 0; i < contents.Skeletons.Count; i++)
        {
            w.Write(contents.Skeletons.Text(i));
            NumberClass[] classes = contents.Skeletons.Classes(i);
            w.Write(classes.Length);
            foreach (NumberClass c in classes) w.Write((byte)c);
        }
        w.Write(contents.KnownNames.Length);
        foreach (uint name in contents.KnownNames) w.Write(name);
        w.Write(MemoryMarshal.AsBytes(contents.ExportDigests.AsSpan()));
        for (int i = 0; i < sources.Length; i++)
        {
            w.Write(sources[i].Count);
            w.Write(MemoryMarshal.AsBytes(digests[i].AsSpan()));
        }
        w.Flush();
        long length = buffer.Length + Fingerprint.Size;
        buffer.Position = 8;
        w.Write(length);
        w.Flush();
        var digest = new byte[Fingerprint.Size];
        Fingerprint.Of(buffer.GetBuffer().AsSpan(0, (int)buffer.Length)).WriteTo(digest);
        buffer.Position = buffer.Length;
        buffer.Write(digest);
        return buffer.ToArray();
    }
}
