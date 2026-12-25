// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Buffers;
using System.Buffers.Binary;
using System.Buffers.Text;
using System.Collections.Generic;
using System.Globalization;
using System.IO;
using System.Numerics;
using System.Runtime.CompilerServices;
using System.Runtime.ExceptionServices;
using System.Runtime.InteropServices;
using System.Runtime.Intrinsics;
using System.Runtime.Intrinsics.X86;
using System.Text;
using System.Text.Json;
using System.Threading;
using Diesis;

namespace Diesis.Load;

public sealed class ExportReaderOptions
{
    /// <summary>
    /// Maximum UTF-8 bytes in one record, excluding its newline. The default is the largest
    /// record a single .NET byte array can hold (<see cref="Array.MaxLength"/> less the byte the
    /// splitter needs to see past the end), which is the real bound rather than a chosen one.
    /// </summary>
    public const int DefaultMaxLineBytes = 0x7FFFFFC7 - 1;

    /// <summary>Default number of UTF-8 bytes read between loader budget checks.</summary>
    public const int DefaultProgressIntervalBytes = 64 * 1024 * 1024;

    /// <summary>
    /// Requires each declared table index to be exactly the next one, rather than merely
    /// unused.
    /// </summary>
    public bool RequireSequentialIndices { get; init; } = true;

    /// <summary>Rejects a format version this reader was not written against.</summary>
    public bool RequireKnownFormatVersion { get; init; } = true;

    /// <summary>
    /// Require the checker build's inputs, and take a text as Lean's own reader of that version
    /// takes it: no blank line, no member left out, in format 3.2 no gap in the numbers, and before
    /// it also numbers with an exponent.
    /// Format-only readers can inspect other toolchains.
    /// </summary>
    public bool RequireMatchingToolchain { get; init; }

    /// <summary>
    /// The text is some lines of an export whose numbers are known to be consecutive, so that gaps
    /// between them are not a fault of the export.
    /// </summary>
    internal bool IsExcerpt { get; init; }

    // Only the isolated Arena command may opt in. Manifests and gates
    // still require the release header of their own profile.
    internal bool ArenaHeaders { get; init; }

    /// <summary>Rejects declarations the exporter marked unsafe.</summary>
    public bool RejectUnsafe { get; init; } = true;

    /// <summary>Optional resource budget checked while records are read.</summary>
    public IResourceBudget? ResourceBudget { get; init; }

    /// <summary>Rejects a single record larger than this many UTF-8 bytes.</summary>
    public int MaxLineBytes { get; init; } = DefaultMaxLineBytes;

    /// <summary>How many UTF-8 bytes may be read between loader budget checks.</summary>
    public int ProgressIntervalBytes { get; init; } = DefaultProgressIntervalBytes;

    /// <summary>
    /// The largest the term table may grow, when set. Unset means the runtime's bound; tests set
    /// a small power of two to reach what a full table does.
    /// </summary>
    internal int? TermTableSlots { get; init; }

    /// <summary>
    /// Whether common records are read directly from their bytes when a line has
    /// exactly the writer's layout. Tests turn it off to
    /// read the same file through the general reader alone and compare.
    /// </summary>
    internal bool ReadPlainRecords { get; init; } = true;

    /// <summary>
    /// Whether the lines are split and decoded on background threads ahead of the thread that
    /// enters them into the tables. The file that is read, and the error for a file that cannot
    /// be, are the same either way. The CLI can use spare checking threads for decoding
    /// when the vectorized bulk reader is unavailable. A single worker reads on its own.
    /// </summary>
    public bool DecodeAhead { get; init; }

    /// <summary>
    /// Number of worker threads decoding raw byte chunks when <see cref="DecodeAhead"/> is true.
    /// Values &lt;= 1 use the single-decoder pipeline; values &gt; 1 decode chunks in parallel and
    /// re-order them before entering records into the tables.
    /// </summary>
    public int DecodeWorkers { get; init; } = 1;

    /// <summary>
    /// Whether copies among the terms are looked for on a second thread while the file is read.
    /// What is found is the same either way.
    /// </summary>
    internal bool NumberAhead { get; init; }

    /// <summary>
    /// Whether expressions read from the export are entered into the arena's main hash-consing
    /// table. Defaults to true. When false (and <see cref="TermTableSlots"/> is unset), terms
    /// are bulk-appended without probing or allocating the main intern table.
    /// </summary>
    public bool InternLoadedNodes { get; init; } = true;

    /// <summary>
    /// Default streaming read buffer size in bytes for the sequential fast scanner and parallel
    /// chunk decoder. Pure I/O chunk size: lines longer than this grow their buffer up to
    /// <see cref="MaxLineBytes"/>, and changing it never changes the parsed file.
    /// </summary>
    internal const int DefaultReadChunkBytes = 2 << 20;

    /// <summary>
    /// Streaming read buffer size in bytes (internal override for tests exercising small buffers
    /// and cross-chunk line boundaries).
    /// </summary>
    internal int ReadChunkBytes { get; init; } = DefaultReadChunkBytes;

    /// <summary>Format versions this reader has been validated against real output for.</summary>
    public static readonly string[] SupportedFormatVersions = LeanProfile.Renovated ? ["3.1.0", "3.2.0"] : ["3.1.0"];
}

/// <summary>
/// Strict reader for the Lean 4 NDJSON export format.
/// </summary>
/// <remarks>
/// <para>
/// Strictness is deliberate and is itself a conformance surface, not plumbing. The
/// historical leanchecker/trepplein divergence included a case where one checker skipped
/// validating lines it did not need and accepted malformed input the other rejected. So this
/// reader validates indices rather than trusting them, rejects unknown properties rather
/// than ignoring them, refuses forward references, and names the specific check that fired
/// via <see cref="ExportErrorCode"/>.
/// </para>
/// <para>
/// Parsed with <see cref="Utf8JsonReader"/> over raw UTF-8 lines rather than deserialized
/// into objects: a Mathlib export runs to ~10^8 records, where per-record allocation is the
/// entire budget.
/// </para>
/// <para>
/// Property order is not assumed. The exporter happens to emit alphabetically, which puts
/// the index property before the payload for some record kinds and after it for others.
/// </para>
/// </remarks>
public sealed class ExportReader
{
    private readonly ExportReaderOptions _options;
    private readonly NameTable _names = new();
    private readonly LevelArena _levels = new();
    private readonly ExprArena _exprs;

    // Export table index -> our arena id. Index 0 of names and levels is implicit
    // (anonymous, and zero, respectively) and is never declared by a record.
    private IndexTable<NameId> _nameTable = new(NameId.Anonymous);
    private IndexTable<LevelId> _levelTable = new(LevelArena.Zero);
    private IndexTable<ExprId> _exprTable = new();
    private int _exprIdentityCount;
    private bool _exprIdentityLocked;

    // The expression indices whose term, as the file writes it, contains an annotation (mdata), from
    // the first annotation on. The terms here do not have it. The first annotation also ends the
    // identity of indices and terms, so every later index passes ResolveExpr and DefineExprSlow.
    private HashSet<int>? _annotated;
    // Whether an index resolved since the last record is one of them.
    private bool _metAnnotation;

    private readonly List<ExportedDeclaration> _decls = [];
    private ExportMetadata? _metadata;

    // Format 3.2 comes with another reader in Lean: it wants consecutive numbers and does not look
    // into the data of an annotation.
    private bool _format32;
    private bool _sequential;
    private readonly bool _asLean;

    // Lean 4.37 reads objects and arrays to this depth. The other versions have no limit.
    private static JsonReaderState FreshState => new(new JsonReaderOptions
    {
        MaxDepth = LeanProfile.Version is "4.37.0" or "4.37.1" ? 10000 : int.MaxValue,
    });

    // The keys met so far in each object that is open, by depth.
    private readonly List<HashSet<string>> _openKeys = [];
    private long _line;

    public ExportReader(ExportReaderOptions? options = null)
    {
        _options = options ?? new ExportReaderOptions();
        if (_options.MaxLineBytes <= 0 || _options.MaxLineBytes >= int.MaxValue)
            throw new ArgumentOutOfRangeException(nameof(options), "MaxLineBytes must be between 1 and Int32.MaxValue - 1.");
        if (_options.ProgressIntervalBytes <= 0)
            throw new ArgumentOutOfRangeException(nameof(options), "ProgressIntervalBytes must be positive.");
        _sequential = _options.RequireSequentialIndices;
        _asLean = _options.RequireMatchingToolchain;
        _exprs = _options.TermTableSlots is int slots
            ? new ExprArena(_levels, 18, 0, _options.ResourceBudget, slots)
            : new ExprArena(_levels, blockShift: 18, resourceBudget: _options.ResourceBudget);
    }

    public static ExportFile ReadFile(string path, ExportReaderOptions? options = null)
    {
        using FileStream fs = File.OpenRead(path);
        return new ExportReader(options).Read(fs);
    }

    public ExportFile Read(Stream stream)
    {
        ArgumentNullException.ThrowIfNull(stream);

        bool bulkLoad = !_options.InternLoadedNodes && _options.TermTableSlots is null;
        // Where the length of the input is known, the term table is sized from it: see
        // ProjectTerms. In bulk-load mode the main intern table is not populated.
        long bytesToRead = stream.CanSeek ? stream.Length - stream.Position : 0;
#if DIESIS_V5
        if (bulkLoad)
        {
            _exprs.BeginBulkLoad(ExpectedTerms(stream, bytesToRead));
            if (_options.NumberAhead) _exprs.NumberWhileLoading();
        }
        if (_options.ResourceBudget is null && bytesToRead >= (1 << 19))
        {
            // Mathlib has a name for every 1,400 bytes. A table that grows leaves copies of itself
            // behind, while room that no name fills is never touched.
            int expectedNames = (int)Math.Min(bytesToRead >> 10, 1 << 24);
            _names.ExpectNames(expectedNames);
            _nameTable.EnsureDenseCapacity(expectedNames);
        }
#else
        if (bulkLoad) _exprs.BeginBulkLoad();
#endif

        var progress = new ReadProgress
        {
            BytesToRead = bytesToRead,
            NextEstimate = (!bulkLoad && bytesToRead > 0) ? _exprs.InternGrowthPoint - 1 : int.MaxValue,
            FirstEstimate = true,
        };
        try
        {
            if (_options.DecodeAhead)
            {
                if (_options.DecodeWorkers > 1)
                    ReadDecodedParallel(stream, _options.DecodeWorkers, ref progress);
                else
                    ReadDecodedAhead(stream, ref progress);
            }
            else if (_options.ReadPlainRecords && bulkLoad && _options.ResourceBudget is null)
            {
                ReadSequentialFast(stream);
            }
            else
            {
                using var splitter = new LineSplitter(stream, _options.MaxLineBytes, () => _line);
                while (splitter.TryReadLine(out ReadOnlySpan<byte> line))
                {
                    _line++;
                    if (line.Length == 0) { BlankLine(); continue; }
                    BeforeLine(line.Length, ref progress);
                    ParseLine(line);
                }
            }
        }
        catch (ArenaCapacityException ex)
        {
            // A file whose terms do not fit the arena is one this checker cannot check, which
            // says nothing about whether it is valid, and more memory would not change that.
            throw Error(ExportErrorCode.TermTableFull, ex.Message);
        }
        finally
        {
            if (bulkLoad && _exprs.IsBulkLoading) _exprs.EndBulkLoad();
        }

        if (_metadata is null)
            throw Error(ExportErrorCode.BadHeader, "The file did not begin with a meta record.");

        // Replace the forward-reference maps instead of TrimExcess: TrimExcess allocates a
        // second array before the first becomes collectible, briefly increasing the very peak
        // this boundary is meant to reduce. The old lists are not part of ExportFile ownership.
        _nameTable = new(NameId.Anonymous);
        _levelTable = new(LevelArena.Zero);
        _exprTable = new();
        _exprIdentityCount = 0;
        _exprIdentityLocked = false;
        _annotated = null;
#if DIESIS_V5
        _runCount = -1;
        _nameRunCount = -1;
#endif

        if (bulkLoad) _exprs.CompactLoadedBlocks();
#if DIESIS_V5
        if (bulkLoad) _exprs.NumberLoadedTerms();
#endif
        return new ExportFile(_metadata, _names, _levels, _exprs, _decls);
    }

#if DIESIS_V5
    /// <summary>
    /// How many terms to make room for. A file numbers its terms in order, so its last lines
    /// say how many it has.
    /// </summary>
    /// <remarks>
    /// Nothing but the size of the storage depends on this: with too little the arena goes on
    /// in blocks, and what is too much is given back. An index that so many bytes cannot hold,
    /// or none, leaves the usual number of bytes in a line to decide.
    /// </remarks>
    internal static long ExpectedTerms(Stream stream, long bytes)
    {
        if (bytes <= 0) return 0;
        long usual = bytes / (bytes >= 500_000_000L ? 63L : 59L);
        // A file of less than one block of terms is not given storage of its own.
        if (usual < 1 << 18) return usual;
        var end = new byte[1 << 16];
        long start = stream.Position;
        try
        {
            stream.Position = start + bytes - end.Length;
            int read = stream.ReadAtLeast(end, end.Length, throwOnEndOfStream: false);
            ReadOnlySpan<byte> text = end.AsSpan(0, read);
            int at = text.LastIndexOf("\"ie\":"u8);
            // No term has a line of less than twenty bytes at such an index.
            if (at >= 0 && Utf8Parser.TryParse(text[(at + 5)..], out uint last, out _) && last < bytes / 20)
                return last + 1L;
        }
        catch (IOException)
        {
            // The reading itself will meet it, at the line where it belongs.
        }
        finally
        {
            stream.Position = start;
        }
        return usual;
    }
#endif

    /// <summary>What the loop over the lines keeps between one line and the next.</summary>
    private struct ReadProgress
    {
        public long BytesToRead;
        public long BytesRead;
        public long BytesSinceProgress;
        public int NextEstimate;
        public bool FirstEstimate;
    }

    /// <summary>
    /// What is done for every line that is not empty before it is read: the term table is
    /// sized from the part of the file read so far, and the budget is asked.
    /// </summary>
    private void BeforeLine(int length, ref ReadProgress progress)
    {
        progress.BytesSinceProgress += length;
        progress.BytesRead += length;
        if (_exprs.InternedTerms >= progress.NextEstimate)
        {
            int used = _exprs.InternedTerms;
            long projected = ProjectTerms(used, progress.BytesRead + _line, progress.BytesToRead);
            if (progress.FirstEstimate)
            {
                // Halfway in table doublings. The next sample is much larger, but
                // still early enough to rebuild cheaply if the density has changed.
                projected = (long)Math.Sqrt((double)used * projected);
                progress.FirstEstimate = false;
            }

            _exprs.ExpectTerms(projected);
            progress.NextEstimate = _exprs.InternGrowthPoint - 1;
        }

        _options.ResourceBudget?.Check("load", _line);
        if (progress.BytesSinceProgress >= _options.ProgressIntervalBytes)
        {
            progress.BytesSinceProgress = 0;
            _options.ResourceBudget?.Check("load-bytes", progress.BytesRead);
        }
    }

    // ---- lines decoded on a second thread --------------------------------

    /// <summary>
    /// A run of consecutive lines as the decoding thread leaves them: for each its length,
    /// and either the record <see cref="TryReadPlain"/> read from it or its bytes.
    /// </summary>
    private sealed class LineBatch
    {
        public const int Capacity = 4096;

        public int Count;
        public readonly int[] Lengths = new int[Capacity];

        /// <summary>Kind <see cref="PlainKind.None"/> for a line that was not read directly.</summary>
        public readonly PlainRecord[] Records = new PlainRecord[Capacity];

        /// <summary>The text of a name's string component, or the bytes of a line that was
        /// not read directly, or null.</summary>
        public readonly object?[] Payloads = new object?[Capacity];

        /// <summary>The universe arguments of the batch's constants, one after another.</summary>
        public readonly List<int> Levels = [];

        /// <summary>What stopped the decoding thread at the line after the last of this
        /// batch, when something did.</summary>
        public ExceptionDispatchInfo? Failure;

        public void Empty()
        {
            Array.Clear(Payloads, 0, Count);
            Count = 0;
            Levels.Clear();
            Failure = null;
        }
    }

    /// <summary>How many batches exist: the decoding thread waits when all are filled.</summary>
    private const int LineBatches = 8;

    /// <summary>
    /// Reads the stream with the lines split and decoded on a second thread.
    /// </summary>
    /// <remarks>
    /// <para>
    /// Finding the lines and reading the numbers out of them is about two fifths of the time
    /// it takes to read a library, and needs none of the tables: <see cref="TryReadPlain"/>
    /// reads a line and nothing else. So a second thread does that, a batch of lines at a
    /// time, and this thread does what it did before with what comes out: every line in file
    /// order, each counted, sized and entered into the tables by the same code as on one
    /// thread. The file read is therefore the same id for id.
    /// </para>
    /// <para>
    /// Nothing is shared between the two threads but the batches, and a batch belongs to one
    /// thread at a time. The decoding thread takes an empty one, fills it and hands it over;
    /// this thread reads it, empties it and hands it back; both handovers go through a
    /// blocking queue, which is the only synchronisation and orders every write to a batch
    /// before every read of it. The stream and the splitter are the decoding thread's alone,
    /// and the tables, the arena and the line count are this thread's alone. The queue is
    /// first in, first out, and there is one decoding thread, so the batches arrive in file
    /// order.
    /// </para>
    /// <para>
    /// A fault on the decoding thread (the stream fails, a line is longer than a line may
    /// be) is carried in the batch it interrupted and raised here after that batch's lines,
    /// so it is reported exactly when reading on one thread would have met it: after an
    /// earlier line that is itself refused, never before. However this method ends, the
    /// decoding thread has ended first, and reads nothing more from the stream.
    /// </para>
    /// </remarks>
    private void ReadDecodedAhead(Stream stream, ref ReadProgress progress)
    {
        using var stop = new CancellationTokenSource();
        using var filled = new System.Collections.Concurrent.BlockingCollection<LineBatch>(LineBatches);
        using var empty = new System.Collections.Concurrent.BlockingCollection<LineBatch>(LineBatches);
        for (int i = 0; i < LineBatches; i++) empty.Add(new LineBatch());

        bool plain = _options.ReadPlainRecords;
        int maxLineBytes = _options.MaxLineBytes;
        CancellationToken stopping = stop.Token;
        var fault = new DecodeFault();
        var decoder = new Thread(() => DecodeLines(stream, maxLineBytes, plain, empty, filled, fault, stopping))
        {
            IsBackground = true,
            Name = "diesis-decode",
        };
        decoder.Start();
        try
        {
            foreach (LineBatch batch in filled.GetConsumingEnumerable())
            {
                for (int i = 0; i < batch.Count; i++)
                {
                    _line++;
                    int length = batch.Lengths[i];
                    if (length == 0) { BlankLine(); continue; }
                    BeforeLine(length, ref progress);

                    if (batch.Records[i].Kind == PlainKind.None)
                        ParseLine((byte[])batch.Payloads[i]!);
                    else
                        ApplyDecoded(in batch.Records[i], batch.Levels, batch.Payloads[i] as string);
                }

                batch.Failure?.Throw();
                batch.Empty();
                empty.Add(batch);
            }
        }
        finally
        {
            stop.Cancel();
            decoder.Join();
        }

        fault.Failure?.Throw();
    }

    /// <summary>A line the decoding thread read directly, entered as <see cref="ParseLine"/>
    /// enters one.</summary>
    private void ApplyDecoded(in PlainRecord record, List<int> levels, string? text)
    {
        try
        {
            PlainRecords++;
            ApplyPlain(in record, levels, text);
        }
        catch (JsonException ex)
        {
            throw Error(ExportErrorCode.MalformedJson, ex.Message);
        }
    }

    /// <summary>
    /// The decoding thread: splits the stream into lines and reads each as
    /// <see cref="ParseLineCore"/> first does, into batches. It touches no state of the
    /// reader: everything it uses is passed to it.
    /// </summary>
    private static void DecodeLines(
        Stream stream,
        int maxLineBytes,
        bool plain,
        System.Collections.Concurrent.BlockingCollection<LineBatch> empty,
        System.Collections.Concurrent.BlockingCollection<LineBatch> filled,
        DecodeFault fault,
        CancellationToken stopping)
    {
        LineBatch? batch = null;
        try
        {
            long lines = 0;
            batch = empty.Take(stopping);
            using var splitter = new LineSplitter(stream, maxLineBytes, () => lines);
            while (splitter.TryReadLine(out ReadOnlySpan<byte> line))
            {
                lines++;
                if (batch.Count == LineBatch.Capacity)
                {
                    // Handed over, and from here the other thread's: not this one's to touch.
                    LineBatch full = batch;
                    batch = null;
                    filled.Add(full, stopping);
                    batch = empty.Take(stopping);
                }

                int i = batch.Count;
                batch.Lengths[i] = line.Length;
                batch.Records[i] = default;
                if (line.Length != 0)
                {
                    if (plain && TryReadPlain(line, batch.Levels, out batch.Records[i]))
                    {
                        if (batch.Records[i].Kind == PlainKind.NameStr)
                            batch.Payloads[i] = Encoding.ASCII.GetString(
                                line.Slice(batch.Records[i].B, batch.Records[i].C));
                    }
                    else
                    {
                        batch.Records[i] = default;
                        batch.Payloads[i] = line.ToArray();
                    }
                }

                batch.Count = i + 1;
            }

            LineBatch last = batch;
            batch = null;
            filled.Add(last, stopping);
        }
        catch (OperationCanceledException)
        {
            // The reading thread has stopped reading: it met a line it refuses, or a fault.
        }
        catch (Exception ex)
        {
            // Raised by the reading thread once it has entered the lines before this one: in
            // the batch that was being filled, or, between two batches, after the last.
            ExceptionDispatchInfo failure = ExceptionDispatchInfo.Capture(ex);
            if (batch is null)
            {
                fault.Failure = failure;
            }
            else
            {
                batch.Failure = failure;
                try
                {
                    filled.Add(batch, stopping);
                }
                catch (OperationCanceledException)
                {
                    // Nobody is reading any more.
                }
            }
        }
        finally
        {
            filled.CompleteAdding();
        }
    }

    /// <summary>A fault of the decoding thread that no batch carries. Written by that thread
    /// and read by the reading thread only after it has joined it.</summary>
    private sealed class DecodeFault
    {
        public ExceptionDispatchInfo? Failure;
    }

    // ---- parallel chunk decoding -----------------------------------------

    private int EffectiveReadChunkBytes() => Math.Max(64, _options.ReadChunkBytes);

    /// <summary>
    /// Fused single-threaded sequential scanner for bulk-load mode with no resource budget:
    /// scans read buffers in place, decodes plain <c>app</c> lines directly into
    /// <see cref="ExprArena.AppendAppBulk"/> with zero per-line slicing or try/catch, and falls
    /// back to <see cref="ParseLine"/> for every other line or error case so all error codes and
    /// line numbers match the general reader identically.
    /// </summary>
    private void ReadSequentialFast(Stream stream)
    {
        int maxLineBytes = _options.MaxLineBytes;
        int initSize = Math.Min(EffectiveReadChunkBytes(), checked(maxLineBytes + 1));
        byte[] buf = ArrayPool<byte>.Shared.Rent(initSize);
        int start = 0;
        int end = 0;
        bool eof = false;

        try
        {
            while (true)
            {
                ReadOnlySpan<byte> span = buf.AsSpan(start, end - start);
                int nl = span.IndexOf((byte)'\n');
                if (nl < 0)
                {
                    if (eof)
                    {
                        if (start >= end) break;
                        nl = end - start;
                    }
                    else
                    {
                        if (start > 0)
                        {
                            Buffer.BlockCopy(buf, start, buf, 0, end - start);
                            end -= start;
                            start = 0;
                        }

                        if (end == buf.Length)
                        {
                            if (buf.Length > maxLineBytes)
                                throw new ResourceLimitException(
                                    "line-bytes",
                                    _line + 1,
                                    end,
                                    maxLineBytes,
                                    "a single NDJSON record is larger than the configured line limit");

                            int next = (int)Math.Min((long)buf.Length * 2, (long)maxLineBytes + 1);
                            byte[] bigger = ArrayPool<byte>.Shared.Rent(next);
                            Buffer.BlockCopy(buf, 0, bigger, 0, end);
                            ArrayPool<byte>.Shared.Return(buf);
                            buf = bigger;
                        }

                        int read = stream.Read(buf, end, buf.Length - end);
                        if (read == 0) eof = true;
                        else end += read;
                        continue;
                    }
                }

                // Process all complete lines currently in buf[start..end].
                int pos = start;
                while (true)
                {
#if DIESIS_V5
                    if (end - pos >= 128)
                    {
                        byte c2 = buf[pos + 2];
                        if (c2 is (byte)'a' or (byte)'f' or (byte)'c' || (c2 == (byte)'i' && buf[pos + 3] == (byte)'e'))
                        {
                            int entered = ConsumeRun(buf, pos, end, maxLineBytes);
                            if (entered != pos)
                            {
                                pos = entered;
                                if (pos >= end)
                                {
                                    start = end;
                                    break;
                                }
                                continue;
                            }
                        }
                        else if (c2 == (byte)'i' && buf[pos + 3] == (byte)'n')
                        {
                            int entered = ConsumeNameRun(buf, pos, end, maxLineBytes);
                            if (entered != pos)
                            {
                                pos = entered;
                                if (pos >= end)
                                {
                                    start = end;
                                    break;
                                }
                                continue;
                            }
                        }
                    }
#endif

                    if (end - pos >= 128 && buf[pos] == (byte)'{' && buf[pos + 1] == (byte)'"'
                        && TryConsumePlainLineInPlace(buf, ref pos, end, maxLineBytes))
                    {
                        if (pos >= end)
                        {
                            start = end;
                            break;
                        }
                        continue;
                    }

                    ReadOnlySpan<byte> rem = buf.AsSpan(pos, end - pos);
                    int nextNl = rem.IndexOf((byte)'\n');
                    int lineLen;
                    int nextPos;
                    if (nextNl >= 0)
                    {
                        lineLen = nextNl;
                        nextPos = pos + nextNl + 1;
                    }
                    else if (eof)
                    {
                        if (pos >= end) { start = end; break; }
                        lineLen = end - pos;
                        nextPos = end;
                    }
                    else
                    {
                        start = pos;
                        break;
                    }

                    if (lineLen > 0 && buf[pos + lineLen - 1] == (byte)'\r')
                        lineLen--;

                    if (lineLen > maxLineBytes)
                        throw new ResourceLimitException(
                            "line-bytes",
                            _line + 1,
                            lineLen,
                            maxLineBytes,
                            "a single NDJSON record is larger than the configured line limit");

                    _line++;
                    if (lineLen != 0)
                    {
                        ReadOnlySpan<byte> line = buf.AsSpan(pos, lineLen);
                        if (!TryConsumePlainAppFast(line))
                        {
                            _plainLevels.Clear();
                            if (TryReadPlain(line, _plainLevels, out PlainRecord plain))
                            {
                                PlainRecords++;
                                ApplyPlain(in plain, _plainLevels,
                                    plain.Kind == PlainKind.NameStr
                                        ? Encoding.ASCII.GetString(line.Slice(plain.B, plain.C))
                                        : null);
                            }
                            else
                            {
                                ParseLine(line);
                            }
                        }
                    }
                    else BlankLine();

                    pos = nextPos;
                    if (pos >= end)
                    {
                        start = end;
                        break;
                    }
                }

                if (eof && start >= end) break;
            }
        }
        finally
        {
            ArrayPool<byte>.Shared.Return(buf);
        }
    }

    // Three signed Int32 indices occupy at most 30 decimal digits. Starting at
    // the first digit, their two separators and the closing "}\n" fit in 48 bytes.
    // Bit i marks a non-digit at offset i. The subtraction wraps for bytes below '0'.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static ulong NonDigits(ReadOnlySpan<byte> fields)
    {
        if (!Vector256.IsHardwareAccelerated) return 0;
#if DIESIS_V5
        // Shifting by +0x50 maps '0'..'9' (0x30..0x39) to 0x80..0x89 (-128..-119 as sbyte),
        // and every other byte to -118..+127 (> -119 as sbyte), avoiding unsigned vector compare.
        Vector256<sbyte> first = (Vector256.Create(fields[..32]) + Vector256.Create((byte)0x50)).AsSByte();
        Vector128<sbyte> last = (Vector128.Create(fields.Slice(32, 16)) + Vector128.Create((byte)0x50)).AsSByte();
        uint low = Vector256.GreaterThan(first, Vector256.Create((sbyte)-119)).ExtractMostSignificantBits();
        uint high = Vector128.GreaterThan(last, Vector128.Create((sbyte)-119)).ExtractMostSignificantBits();
        return low | ((ulong)high << 32);
#else
        var first = Vector256.Create(fields[..32]) - Vector256.Create((byte)'0');
        var last = Vector128.Create(fields.Slice(32, 16)) - Vector128.Create((byte)'0');
        uint low = Vector256.GreaterThan(first, Vector256.Create((byte)9)).ExtractMostSignificantBits();
        uint high = Vector128.GreaterThan(last, Vector128.Create((byte)9)).ExtractMostSignificantBits();
        return low | ((ulong)high << 32);
#endif
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static bool TryReadAppIndex(ReadOnlySpan<byte> line, ulong nonDigits, ref int pos, out int value)
    {
        int count = BitOperations.TrailingZeroCount(nonDigits >> (pos - 14));
        // Ten digits need an overflow check. Let the scalar parser handle that,
        // empty fields, invalid leading zeroes and machines without vector support.
        if (!Vector256.IsHardwareAccelerated || (uint)(count - 1) >= 9 || (line[pos] == '0' && count != 1))
            return TryParsePlainIntAt(line, ref pos, out value);

        // The prefix supplies the bytes before short numbers. Keep only the
        // validated digits, right-aligned in decimal order. Each pair gives
        // at most 99 and each group at most 9999, so lanes cannot carry.
        int end = pos + count;
        ulong word = BinaryPrimitives.ReadUInt64LittleEndian(line[(end - 8)..]);
        int padding = 8 - Math.Min(count, 8);
        ulong digits = word & (0x0F0F0F0F0F0F0F0FUL << (padding * 8));
        ulong pairs = (digits * 10 + (digits >> 8)) & 0x00FF00FF00FF00FFUL;
        ulong groups = (pairs * 100 + (pairs >> 16)) & 0x0000FFFF0000FFFFUL;
        value = (int)(groups & 0xFFFF) * 10_000 + (int)(groups >> 32);
        if (count == 9) value += (line[pos] - '0') * 100_000_000;
        pos = end;
        return true;
    }

    // Consume just the canonical record. The caller still checks the line limit,
    // index order and references, or falls back to the full parser without advancing.
    internal static bool TryScanApp(ReadOnlySpan<byte> line, out int arg, out int fn, out int ie, out int length)
    {
        arg = fn = ie = length = 0;
        if (line.Length < 64 || !line.StartsWith("{\"app\":{\"arg\":"u8)) return false;
        int pos = 14;
        ulong nonDigits = NonDigits(line[pos..]);
        if (!TryReadAppIndex(line, nonDigits, ref pos, out arg) || !line[pos..].StartsWith(",\"fn\":"u8)) return false;
        pos += 6;
        if (!TryReadAppIndex(line, nonDigits, ref pos, out fn) || !line[pos..].StartsWith("},\"ie\":"u8)) return false;
        pos += 7;
        if (!TryReadAppIndex(line, nonDigits, ref pos, out ie) || !line[pos..].StartsWith("}\n"u8)) return false;
        length = pos + 1;
        return true;
    }

#if DIESIS_V5
    // Little-endian words for `,"fn":` (six bytes).
    private const ulong AppSepFn = 0x00003A226E66222CUL;
    private const ulong AppSepFnMask = 0x0000FFFFFFFFFFFFUL;

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static uint NonDigits32(ReadOnlySpan<byte> fields32)
    {
        Vector256<sbyte> v = (Vector256.Create(fields32) + Vector256.Create((byte)0x50)).AsSByte();
        return Vector256.GreaterThan(v, Vector256.Create((sbyte)-119)).ExtractMostSignificantBits();
    }

    /// <summary>
    /// Converts two right-aligned 8-byte BCD digit words (each lane holding 0..9) to a packed
    /// pair of 32-bit indices: <c>(uint)ret</c> is <paramref name="w0"/>, <c>(uint)(ret >> 32)</c>
    /// is <paramref name="w1"/>.
    /// </summary>
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static ulong LeanIndex2(ulong w0, ulong w1)
    {
        Vector128<byte> v = Vector128.Create(w0, w1).AsByte();
        Vector128<short> pairs = Ssse3.MultiplyAddAdjacent(
            v, Vector128.Create((sbyte)10, 1, 10, 1, 10, 1, 10, 1, 10, 1, 10, 1, 10, 1, 10, 1));
        Vector128<int> quads = Sse2.MultiplyAddAdjacent(
            pairs, Vector128.Create((short)100, 1, 100, 1, 100, 1, 100, 1));
        Vector128<int> scaled = Sse41.MultiplyLow(
            quads, Vector128.Create(10_000, 1, 10_000, 1));
        return Ssse3.HorizontalAdd(scaled, scaled).AsUInt64().ToScalar();
    }

    internal readonly struct IndexTriple(uint a, uint b, uint c)
    {
        internal readonly uint A = a;
        internal readonly uint B = b;
        internal readonly uint C = c;
    }

    /// <summary>
    /// Converts three right-aligned 8-byte BCD digit words (each lane holding 0..9) to three
    /// 32-bit indices in a single AVX2 pipeline.
    /// </summary>
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static IndexTriple LeanIndex3(ulong w0, ulong w1, ulong w2)
    {
        Vector256<byte> v = Vector256.Create(w0, w1, w2, 0UL).AsByte();
        Vector256<short> pairs = Avx2.MultiplyAddAdjacent(
            v, Vector256.Create(
                (sbyte)10, 1, 10, 1, 10, 1, 10, 1, 10, 1, 10, 1, 10, 1, 10, 1,
                10, 1, 10, 1, 10, 1, 10, 1, 10, 1, 10, 1, 10, 1, 10, 1));
        Vector256<int> quads = Avx2.MultiplyAddAdjacent(
            pairs, Vector256.Create(
                (short)100, 1, 100, 1, 100, 1, 100, 1,
                100, 1, 100, 1, 100, 1, 100, 1));
        Vector256<int> scaled = Avx2.MultiplyLow(
            quads, Vector256.Create(10_000, 1, 10_000, 1, 10_000, 1, 10_000, 1));
        Vector256<int> summed = Avx2.HorizontalAdd(scaled, scaled);
        ulong lo = summed.GetLower().AsUInt64().ToScalar();
        return new IndexTriple((uint)lo, (uint)(lo >> 32), (uint)summed.GetUpper().ToScalar());
    }

    // What every canonical application begins with. With a tail of 18 bytes it fits in 32.
    private static ReadOnlySpan<byte> AppHead => "{\"app\":{\"arg\":"u8;

    private readonly struct TailState(
        int length, Vector256<byte> expected, Vector256<byte> mask, Vector256<byte> wide, Vector256<byte> step,
        Vector256<byte> carry10, Vector256<byte> carry100, Vector256<byte> carry1000)
    {
        internal readonly int Length = length;
        internal readonly Vector256<byte> Expected = expected;
        internal readonly Vector256<byte> Mask = mask;
        internal readonly Vector256<byte> Wide = wide;
        internal readonly Vector256<byte> Step = step;
        internal readonly Vector256<byte> Carry10 = carry10;
        internal readonly Vector256<byte> Carry100 = carry100;
        internal readonly Vector256<byte> Carry1000 = carry1000;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private static TailState MakeAppTail(int value)
    {
        Unsafe.SkipInit(out Inline32<byte> expBufFrame);
        Span<byte> expBuf = expBufFrame;
        Unsafe.SkipInit(out Inline32<byte> maskBufFrame);
        Span<byte> maskBuf = maskBufFrame;
        Unsafe.SkipInit(out Inline32<byte> stepBufFrame);
        Span<byte> stepBuf = stepBufFrame;
        Unsafe.SkipInit(out Inline32<byte> carryBufFrame);
        Span<byte> carryBuf = carryBufFrame;
        Unsafe.SkipInit(out Inline32<byte> carry100BufFrame);
        Span<byte> carry100Buf = carry100BufFrame;
        Unsafe.SkipInit(out Inline32<byte> carry1000BufFrame);
        Span<byte> carry1000Buf = carry1000BufFrame;
        expBuf.Clear();
        maskBuf.Clear();
        stepBuf.Clear();
        carryBuf.Clear();
        carry100Buf.Clear();
        carry1000Buf.Clear();

        expBuf[0] = (byte)'}';
        expBuf[1] = (byte)',';
        expBuf[2] = (byte)'"';
        expBuf[3] = (byte)'i';
        expBuf[4] = (byte)'e';
        expBuf[5] = (byte)'"';
        expBuf[6] = (byte)':';
        int len = DecimalLength(value);
        uint rest = (uint)value;
        for (int i = len - 1; i >= 0; i--)
        {
            expBuf[7 + i] = (byte)('0' + rest % 10);
            rest /= 10;
        }
        int tailLen = 9 + len;
        expBuf[7 + len] = (byte)'}';
        expBuf[8 + len] = (byte)'\n';
        maskBuf[..tailLen].Fill(0xFF);
        Vector256<byte> mask = Vector256.Create((ReadOnlySpan<byte>)maskBuf);
        // An application is most often followed by another. The bytes after the tail that would
        // begin one are expected too, and only the wide mask asks for them.
        AppHead.CopyTo(expBuf[tailLen..]);
        maskBuf.Slice(tailLen, AppHead.Length).Fill(0xFF);
        stepBuf[6 + len] = 1;
        if (len >= 2)
        {
            carryBuf[5 + len] = 1;
            carryBuf[6 + len] = unchecked((byte)-9);
        }
        if (len >= 3)
        {
            carry100Buf[4 + len] = 1;
            carry100Buf[5 + len] = unchecked((byte)-9);
            carry100Buf[6 + len] = unchecked((byte)-9);
        }
        if (len >= 4)
        {
            carry1000Buf[3 + len] = 1;
            carry1000Buf.Slice(4 + len, 3).Fill(unchecked((byte)-9));
        }

        return new TailState(
            len,
            Vector256.Create((ReadOnlySpan<byte>)expBuf),
            mask,
            Vector256.Create((ReadOnlySpan<byte>)maskBuf),
            Vector256.Create((ReadOnlySpan<byte>)stepBuf),
            Vector256.Create((ReadOnlySpan<byte>)carryBuf),
            Vector256.Create((ReadOnlySpan<byte>)carry100Buf),
            Vector256.Create((ReadOnlySpan<byte>)carry1000Buf));
    }

    /// <summary>
    /// The value of the one to eight canonical digits <c>s[start..start + count)</c>, read as the
    /// word that ends at the last of them. The caller has checked that they are digits and that
    /// the first is not a zero unless it is the only one.
    /// </summary>
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static uint LeanIndex(ReadOnlySpan<byte> s, int start, int count)
    {
        ulong word = BinaryPrimitives.ReadUInt64LittleEndian(s.Slice(start + count - 8, 8));
        ulong digits = word & (0x0F0F0F0F0F0F0F0FUL << ((8 - count) << 3));
        if (Ssse3.IsSupported)
        {
            // Eight digits, the first the most significant, in bytes of value 0 to 9: each pair
            // is at most 99, each quad at most 9999, so no lane carries.
            Vector128<short> pairs8 = Ssse3.MultiplyAddAdjacent(
                Vector128.CreateScalar(digits).AsByte(), Vector128.Create((sbyte)10, 1, 10, 1, 10, 1, 10, 1, 10, 1, 10, 1, 10, 1, 10, 1));
            ulong quads = Sse2.MultiplyAddAdjacent(pairs8, Vector128.Create((short)100, 1, 100, 1, 100, 1, 100, 1))
                .AsUInt64().ToScalar();
            return (uint)quads * 10_000u + (uint)(quads >> 32);
        }

        ulong pairs = (digits * 10 + (digits >> 8)) & 0x00FF00FF00FF00FFUL;
        ulong groups = (pairs * 100 + (pairs >> 16)) & 0x0000FFFF0000FFFFUL;
        return (uint)(groups & 0xFFFF) * 10_000u + (uint)(groups >> 32);
    }

    // Little-endian words of the literals around a function or function type.
    private const ulong IeHead = 0x00003A226569227BUL;
    private const ulong BinderDefault = 0x22746C7561666564UL;
    private const ulong BinderImplicit = 0x746963696C706D69UL;
    private const ulong BinderInstImpl = 0x6C706D4974736E69UL;
    private const ulong BinderStrictIm = 0x6D49746369727473UL;
    private const uint BinderIcit = 0x74696369u;
    private const ulong BodySep = 0x3A2279646F62222CUL;
    private const ulong NameSep = 0x3A22656D616E222CUL;
    private const ulong TypeSep = 0x3A2265707974222CUL;

    /// <summary>
    /// After <c>"binderInfo":"</c>, the binder's text and <c>","body":</c> for all four
    /// canonical binder annotations: how many bytes they take from <paramref name="q"/>, with
    /// the binder in <paramref name="binder"/>. Zero for any other text.
    /// </summary>
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static int LeanBinderText(ReadOnlySpan<byte> s, int q, out BinderInfo binder)
    {
        ulong word = BinaryPrimitives.ReadUInt64LittleEndian(s.Slice(q, 8));
        if (word == BinderDefault)
        {
            binder = BinderInfo.Default;
            return BinaryPrimitives.ReadUInt64LittleEndian(s.Slice(q + 8, 8)) == BodySep ? 16 : 0;
        }

        binder = BinderInfo.Implicit;
        if (word == BinderImplicit)
        {
            return s[q + 8] == (byte)'"' && BinaryPrimitives.ReadUInt64LittleEndian(s.Slice(q + 9, 8)) == BodySep ? 17 : 0;
        }

        binder = BinderInfo.InstImplicit;
        if (word == BinderInstImpl)
        {
            return BinaryPrimitives.ReadUInt32LittleEndian(s.Slice(q + 8, 4)) == BinderIcit
                && s[q + 12] == (byte)'"' && BinaryPrimitives.ReadUInt64LittleEndian(s.Slice(q + 13, 8)) == BodySep ? 21 : 0;
        }

        binder = BinderInfo.StrictImplicit;
        if (word == BinderStrictIm)
        {
            return s.Slice(q + 8, 7).SequenceEqual("plicit\""u8)
                && BinaryPrimitives.ReadUInt64LittleEndian(s.Slice(q + 15, 8)) == BodySep ? 23 : 0;
        }

        return 0;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static ulong NonDigitsUnsafe(ref byte fields)
    {
        Vector256<byte> add = Vector256.Create((byte)0x50);
        Vector256<sbyte> lim = Vector256.Create((sbyte)-119);
        Vector256<sbyte> first = (Vector256.LoadUnsafe(ref fields) + add).AsSByte();
        Vector128<sbyte> last = (Vector128.LoadUnsafe(ref fields, 32) + add.GetLower()).AsSByte();
        uint low = Vector256.GreaterThan(first, lim).ExtractMostSignificantBits();
        uint high = Vector128.GreaterThan(last, lim.GetLower()).ExtractMostSignificantBits();
        return low | ((ulong)high << 32);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static uint LeanIndexUnsafe(ref byte line, int start, int count)
    {
        ulong word = Unsafe.ReadUnaligned<ulong>(ref Unsafe.Add(ref line, start + count - 8));
        ulong digits = word & (0x0F0F0F0F0F0F0F0FUL << ((8 - count) << 3));
        Vector128<short> pairs8 = Ssse3.MultiplyAddAdjacent(
            Vector128.CreateScalar(digits).AsByte(), Vector128.Create((sbyte)10, 1, 10, 1, 10, 1, 10, 1, 10, 1, 10, 1, 10, 1, 10, 1));
        ulong quads = Sse2.MultiplyAddAdjacent(pairs8, Vector128.Create((short)100, 1, 100, 1, 100, 1, 100, 1))
            .AsUInt64().ToScalar();
        return (uint)quads * 10_000u + (uint)(quads >> 32);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static int LeanBinderTextUnsafe(ref byte line, int q, out BinderInfo binder)
    {
        ref byte p = ref Unsafe.Add(ref line, q);
        ulong word = Unsafe.ReadUnaligned<ulong>(ref p);
        if (word == BinderDefault)
        {
            binder = BinderInfo.Default;
            return Unsafe.ReadUnaligned<ulong>(ref Unsafe.Add(ref p, 8)) == BodySep ? 16 : 0;
        }

        binder = BinderInfo.Implicit;
        if (word == BinderImplicit)
        {
            return Unsafe.Add(ref p, 8) == (byte)'"' && Unsafe.ReadUnaligned<ulong>(ref Unsafe.Add(ref p, 9)) == BodySep ? 17 : 0;
        }

        binder = BinderInfo.InstImplicit;
        if (word == BinderInstImpl)
        {
            return Unsafe.ReadUnaligned<uint>(ref Unsafe.Add(ref p, 8)) == BinderIcit
                && Unsafe.Add(ref p, 12) == (byte)'"' && Unsafe.ReadUnaligned<ulong>(ref Unsafe.Add(ref p, 13)) == BodySep ? 21 : 0;
        }

        binder = BinderInfo.StrictImplicit;
        if (word == BinderStrictIm)
        {
            return (Unsafe.ReadUnaligned<ulong>(ref Unsafe.Add(ref p, 8)) & 0x00FFFFFFFFFFFFFFUL) == 0x0022746963696C70UL
                && Unsafe.ReadUnaligned<ulong>(ref Unsafe.Add(ref p, 15)) == BodySep ? 23 : 0;
        }

        return 0;
    }

    private static ReadOnlySpan<ulong> DigitMasks =>
    [
        0x0F00000000000000UL,
        0x0F0F000000000000UL,
        0x0F0F0F0000000000UL,
        0x0F0F0F0F00000000UL,
        0x0F0F0F0F0F000000UL,
        0x0F0F0F0F0F0F0000UL,
        0x0F0F0F0F0F0F0F00UL,
        0x0F0F0F0F0F0F0F0FUL,
    ];

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static ref readonly Node RefBulkNode(
        uint id, Node[]? contiguous, Node[] curNodes, uint blockBase, Node[][] blocks)
    {
        if (contiguous is not null && id < (uint)contiguous.Length)
            return ref contiguous[id];
        uint off = id - blockBase;
        if (off < (uint)curNodes.Length)
            return ref curNodes[off];
        return ref blocks[id >> 18][id & 0x3FFFFu];
    }

    /// <summary>
    /// Enters canonical constant, application, function and function-type lines that begin at
    /// <paramref name="pos"/>, one after another, and returns the position after the last. It
    /// stops, having changed nothing for the line it stopped at, on any line it does not enter
    /// itself: another kind of record, another layout (a binder other than default, implicit or
    /// instance implicit among them), a reference that is not yet defined, or fewer than 128 bytes left in the buffer. The
    /// caller reads that line as it reads any other, so each line is entered, or refused,
    /// exactly as the line-at-a-time scanner would. Only the counters of the lines entered are
    /// updated.
    /// </summary>
    private ref struct RunBulkState
    {
        // The run asks for its reader only between its loops, which have the registers.
        internal ExportReader Reader;
        internal Node[][] Blocks;
        internal Node[]? Contiguous;
        internal Node[] CurNodes;
        internal uint[]?[] SupportBlocks;
        internal uint[]? CurSupport;
        // Words with the masks of all earlier terms, or none. See ExprArena.BulkMaskWords.
        internal ulong[] MaskWords;
        internal uint BlockBase;
        internal uint SupBlockBase;
        // The same, for a reference to a node that has been widened already.
        internal readonly nint SupportOrigin => (nint)SupBlockBase;
        internal int BlockEnd;
        internal int Pos;
        internal int IdCount;
        internal int IndexLength;
        internal int TailLen;
        // Used only where a run stops at an index that ends in zero: below this offset the tens
        // digit has room for one more, and so has the run for ten more lines.
        internal nint Simple;
        // Of the run alone: where its loops look up, and the bytes from the end of a line's
        // content to the next line. They stay here so that the loops have the registers.
        internal nint Stop, Tail;
        // What the arena notes of constants. It moves when a constant is entered in another way.
        internal uint[] FirstConstants;
        internal LevelText[] LevelTexts;
        // The names by their index in the file. Set where a run starts: a name line can move them.
        internal ReadOnlySpan<NameId> DenseNames;
        internal Vector256<byte> TailExpected;
        internal Vector256<byte> TailMask;
        internal Vector256<byte> TailWide;
        internal Vector256<byte> TailStep;
        internal Vector256<byte> TailCarry10;
        // The carry into the tens when the step has been added already.
        internal Vector256<byte> TailTens;
        internal Vector256<byte> TailCarry100;
        internal Vector256<byte> TailCarry1000;
    }

    // Below this the first of nine digits is at most three, so that five times any number read
    // from nine digits, checked or not, is below 2^32. Later lines are read one at a time.
    private const int MostRunTerms = 400_000_000;

    private int ConsumeRun(byte[] buf, int pos, int end, int maxLineBytes)
    {
        // No line entered here is as long as 128 bytes, so no line limit that is at least that
        // is reached; a smaller one is left to the scanner that checks every line.
        ExprArena exprs = _exprs;
        int idCount = _exprIdentityCount;
        if (!Avx2.IsSupported || !Bmi2.IsSupported || maxLineBytes < 128 || _exprIdentityLocked
            || exprs.Count != idCount || !exprs.CanAppendBulkLean)
            return pos;

        // Every line's own index is the next one, so its trailing `},"ie":<id>}\n` (up to 17
        // bytes for an 8-digit index) is validated in one Vector256 compare and incremented in
        // place between lines.
        if (_runCount != idCount)
        {
            if (idCount >= MostRunTerms) return pos;
            TailState init = MakeAppTail(idCount);
            _runCount = idCount;
            _runLength = init.Length;
            _runTailExpected = init.Expected;
            _runTailMask = init.Mask;
            _runTailWide = init.Wide;
            _runTailStep = init.Step;
            _runTailCarry10 = init.Carry10;
            _runTailCarry100 = init.Carry100;
            _runTailCarry1000 = init.Carry1000;
        }

        int firstId = idCount;

        ExprArena.BulkCursor cursor = exprs.GetBulkCursor();
        if (cursor.CurNodes is null) return pos;
        RunBulkState st = new()
        {
            Blocks = cursor.Blocks!,
            Reader = this,
            Contiguous = cursor.Contiguous,
            CurNodes = cursor.CurNodes,
            SupportBlocks = cursor.SupportBlocks!,
            CurSupport = cursor.CurSupport,
            MaskWords = exprs.BulkMaskWords(idCount),
            BlockBase = cursor.BlockBase,
            SupBlockBase = cursor.SupBlockBase,
            BlockEnd = cursor.BlockEnd,
            Pos = pos,
            IdCount = idCount,
            IndexLength = _runLength,
            TailLen = 9 + _runLength,
            TailExpected = _runTailExpected,
            TailMask = _runTailMask,
            TailWide = _runTailWide,
            TailStep = _runTailStep,
            TailCarry10 = _runTailCarry10,
            TailTens = _runTailCarry10 - _runTailStep,
            TailCarry100 = _runTailCarry100,
            TailCarry1000 = _runTailCarry1000,
        };

        ref byte bufBase = ref MemoryMarshal.GetArrayDataReference(buf);
        ref Node nodesBase = ref MemoryMarshal.GetArrayDataReference(st.CurNodes);
        int limit = end - 128;

        while (st.Pos <= limit)
        {
            byte c2 = Unsafe.Add(ref bufBase, st.Pos + 2);
            if (st.IdCount < st.BlockEnd)
            {
                if (st.BlockBase == 0u)
                {
                    if (c2 is (byte)'a' or (byte)'f' or (byte)'c' || (c2 == (byte)'i' && Unsafe.Add(ref bufBase, st.Pos + 3) == (byte)'e'))
                    {
                        bool carry;
                        if (st.MaskWords.Length >= st.BlockEnd)
                        {
                            exprs.BulkMaskWords(st.IdCount);
                            carry = st.IndexLength <= 8
                                ? ConsumeTermRunFast<InWords>(ref bufBase, limit, ref nodesBase, ref nodesBase, ref st)
                                : ConsumeTermRunFast<NineInWords>(ref bufBase, limit, ref nodesBase, ref nodesBase, ref st);
                            // Before anything else asks for the mask of one of these terms.
                            exprs.Masked(st.IdCount);
                        }
                        else
                        {
                            carry = st.IndexLength <= 8
                                ? ConsumeTermRunFast<InFirstBlock>(ref bufBase, limit, ref nodesBase, ref nodesBase, ref st)
                                : ConsumeTermRunFast<NineInFirstBlock>(ref bufBase, limit, ref nodesBase, ref nodesBase, ref st);
                        }
                        if (carry) goto carry;
                        if (st.Pos > limit) break;
                        // An application or a binder here is one that the run refused.
                        c2 = Unsafe.Add(ref bufBase, st.Pos + 2);
                    }
                    if (c2 == (byte)'c' && st.IdCount < st.BlockEnd)
                    {
                        ref byte cLine = ref Unsafe.Add(ref bufBase, st.Pos);
                        int cUsed = ConsumeConstLine(
                            ref cLine, st.IdCount, in st.TailExpected, in st.TailMask, st.IndexLength, ref st);
                        if (cUsed > 0)
                        {
                            st.IdCount++;
                            st.Pos += cUsed;
                            goto carry;
                        }
                        if (cUsed == 0) break;
                    }
                }
                else if (st.Contiguous is { } contig && st.BlockBase == (uint)contig.Length)
                {
                    if (c2 is (byte)'a' or (byte)'f' or (byte)'c' || (c2 == (byte)'i' && Unsafe.Add(ref bufBase, st.Pos + 3) == (byte)'e'))
                    {
                        if (st.IndexLength <= 8
                            ? ConsumeTermRunFast<AfterContiguous>(ref bufBase, limit, ref MemoryMarshal.GetArrayDataReference(contig), ref nodesBase, ref st)
                            : ConsumeTermRunFast<NineAfterContiguous>(ref bufBase, limit, ref MemoryMarshal.GetArrayDataReference(contig), ref nodesBase, ref st))
                            goto carry;
                        if (st.Pos > limit) break;
                        c2 = Unsafe.Add(ref bufBase, st.Pos + 2);
                    }
                }
            }

            if (c2 == (byte)'i' && Unsafe.Add(ref bufBase, st.Pos + 3) == (byte)'n')
            {
                int afterNames = ConsumeNameRun(buf, st.Pos, end, maxLineBytes);
                if (afterNames != st.Pos)
                {
                    st.Pos = afterNames;
                    continue;
                }
                break;
            }
            if (c2 is (byte)'t' or (byte)'d')
            {
                int enteredDecl = st.IdCount - _exprIdentityCount;
                if (enteredDecl != 0)
                {
                    _exprIdentityCount = st.IdCount;
                    _line += enteredDecl;
                    PlainRecords += enteredDecl;
                }
                if (TryConsumeDecl(buf, ref st.Pos, end, maxLineBytes))
                    continue;
                break;
            }

            ref byte line = ref Unsafe.Add(ref bufBase, st.Pos);
            int used;
            if (c2 == (byte)'a')
            {
                used = ConsumeAppLineSlow(ref line, ref nodesBase, ref st);
            }
            else if (c2 == (byte)'f' || (c2 == (byte)'i' && Unsafe.Add(ref line, 3) == (byte)'e'))
            {
                used = ConsumeBinderLine(
                    ref line, st.IdCount, st.TailExpected, st.TailMask, st.IndexLength, ref st);
            }
            else if (c2 == (byte)'c')
            {
                used = ConsumeConstLine(
                    ref line, st.IdCount, in st.TailExpected, in st.TailMask, st.IndexLength, ref st);
            }
            else
            {
                break;
            }
            if (used == 0) break;
            int lineBytes;
            if (used < 0)
            {
                lineBytes = -used;
                cursor = exprs.GetBulkCursor();
                if (cursor.CurNodes is null)
                {
                    st.IdCount++;
                    st.Pos += lineBytes;
                    _runCount = -1;
                    break;
                }
                st.Blocks = cursor.Blocks!;
                st.Contiguous = cursor.Contiguous;
                st.CurNodes = cursor.CurNodes;
                nodesBase = ref MemoryMarshal.GetArrayDataReference(st.CurNodes);
                st.SupportBlocks = cursor.SupportBlocks!;
                st.CurSupport = cursor.CurSupport;
                st.BlockBase = cursor.BlockBase;
                st.SupBlockBase = cursor.SupBlockBase;
                st.BlockEnd = cursor.BlockEnd;
            }
            else
            {
                lineBytes = used;
            }

            st.IdCount++;
            st.Pos += lineBytes;
            carry:
            if ((uint)st.IdCount % 10 == 0)
            {
                // The next index has one more digit, or a carry into the digits before.
                if ((uint)st.IdCount % 100 != 0 && st.IndexLength >= 2)
                {
                    st.TailExpected += st.TailCarry10;
                }
                else if ((uint)st.IdCount % 1000 != 0 && st.IndexLength >= 3)
                {
                    st.TailExpected += st.TailCarry100;
                }
                else if ((uint)st.IdCount % 10_000 != 0 && st.IndexLength >= 4)
                {
                    st.TailExpected += st.TailCarry1000;
                }
                else
                {
                    if (st.IdCount >= MostRunTerms)
                    {
                        // Nothing is kept: the next call starts again from the count.
                        _runCount = -1;
                        break;
                    }

                    TailState next = MakeAppTail(st.IdCount);
                    st.IndexLength = next.Length;
                    st.TailExpected = next.Expected;
                    st.TailMask = next.Mask;
                    st.TailWide = next.Wide;
                    st.TailStep = next.Step;
                    st.TailCarry10 = next.Carry10;
                    st.TailTens = next.Carry10 - next.Step;
                    st.TailCarry100 = next.Carry100;
                    st.TailCarry1000 = next.Carry1000;
                    _runTailCarry10 = next.Carry10;
                    _runTailCarry100 = next.Carry100;
                    _runTailCarry1000 = next.Carry1000;
                    st.TailLen = 9 + next.Length;
                }
            }
            else
            {
                st.TailExpected += st.TailStep;
            }
        }

        if (st.IdCount != firstId)
        {
            exprs.CommitBulk(st.IdCount);
            FlushRun(st.IdCount);
            if (_runCount >= 0)
            {
                _runCount = st.IdCount;
                _runTailExpected = st.TailExpected;
                _runTailMask = st.TailMask;
                _runTailWide = st.TailWide;
                _runTailStep = st.TailStep;
                _runLength = st.IndexLength;
            }
        }
        return st.Pos;
    }

    private const ulong AppSepFnShifted = AppSepFn << 16;

    [MethodImpl(MethodImplOptions.NoInlining)]
    private int ConsumeAppLineSlow(ref byte line, ref Node nodesBase, ref RunBulkState st)
    {
        Vector128<byte> appHeadVec = Vector128.Create(
            (byte)'{', (byte)'"', (byte)'a', (byte)'p', (byte)'p', (byte)'"', (byte)':', (byte)'{',
            (byte)'"', (byte)'a', (byte)'r', (byte)'g', (byte)'"', (byte)':', (byte)0, (byte)0);
        Vector128<byte> appHeadMask = Vector128.Create(
            (byte)0xFF, (byte)0xFF, (byte)0xFF, (byte)0xFF, (byte)0xFF, (byte)0xFF, (byte)0xFF, (byte)0xFF,
            (byte)0xFF, (byte)0xFF, (byte)0xFF, (byte)0xFF, (byte)0xFF, (byte)0xFF, (byte)0x00, (byte)0x00);
        if (!Sse41.TestZ(Vector128.LoadUnsafe(ref line) ^ appHeadVec, appHeadMask)) return 0;

        Vector256<byte> fields = Vector256.LoadUnsafe(ref line, 14);
        uint nonDigits = Vector256.GreaterThan((fields + Vector256.Create((byte)0x50)).AsSByte(), Vector256.Create((sbyte)-119)).ExtractMostSignificantBits();

        int n1 = BitOperations.TrailingZeroCount(nonDigits);
        int p = 14 + n1;
        int n2 = BitOperations.TrailingZeroCount(nonDigits >> (n1 + 6));
        if (((uint)(n1 - 1) | (uint)(n2 - 1)) > 7u) return 0;
        ulong sepWord = Unsafe.ReadUnaligned<ulong>(ref Unsafe.Add(ref line, p));
        if ((sepWord << 16) != AppSepFnShifted) return 0;
        ulong rawArg = fields.AsUInt64().ToScalar();
        if (((byte)rawArg == (byte)'0' && n1 != 1) || ((byte)(sepWord >> 48) == (byte)'0' && n2 != 1)) return 0;
        int pEnd = p + 6 + n2;

        if (st.IndexLength <= 7)
        {
            if (!Sse41.TestZ(Vector128.LoadUnsafe(ref line, (nuint)pEnd) ^ st.TailExpected.GetLower(), st.TailMask.GetLower())) return 0;
        }
        else if (!Avx.TestZ(Vector256.LoadUnsafe(ref line, (nuint)pEnd) ^ st.TailExpected, st.TailMask)) return 0;

        ulong rawFn = Unsafe.ReadUnaligned<ulong>(ref Unsafe.Add(ref line, p + 6));
        Vector128<byte> vDigits = Vector128.Create(
            rawArg << ((8 - n1) << 3),
            rawFn << ((8 - n2) << 3)).AsByte() & Vector128.Create((byte)0x0F);
        Vector128<short> pairs = Ssse3.MultiplyAddAdjacent(vDigits, Vector128.Create((sbyte)10, 1, 10, 1, 10, 1, 10, 1, 10, 1, 10, 1, 10, 1, 10, 1));
        Vector128<int> quads = Sse2.MultiplyAddAdjacent(pairs, Vector128.Create((short)100, 1, 100, 1, 100, 1, 100, 1));
        Vector128<int> scaled = Sse41.MultiplyLow(quads, Vector128.Create(10_000, 1, 10_000, 1));
        ulong both = Ssse3.HorizontalAdd(scaled, scaled).AsUInt64().ToScalar();
        uint arg = (uint)both;
        uint fn = (uint)(both >> 32);

        int curId = st.IdCount;
        if (fn >= (uint)curId || arg >= (uint)curId) return 0;
        int lineBytes = pEnd + st.TailLen;
        if (curId < st.BlockEnd)
        {
            scoped ref readonly Node fnNode = ref Unsafe.NullRef<Node>();
            scoped ref readonly Node argNode = ref Unsafe.NullRef<Node>();
            uint nodeOff;
            if (st.BlockBase == 0u)
            {
                fnNode = ref Unsafe.Add(ref nodesBase, (nint)fn);
                argNode = ref Unsafe.Add(ref nodesBase, (nint)arg);
                nodeOff = (uint)curId;
            }
            else
            {
                fnNode = ref RefBulkNode(fn, st.Contiguous, st.CurNodes, st.BlockBase, st.Blocks);
                argNode = ref RefBulkNode(arg, st.Contiguous, st.CurNodes, st.BlockBase, st.Blocks);
                nodeOff = (uint)curId - st.BlockBase;
            }
            ushort fnF = (ushort)fnNode.Flags;
            ushort argF = (ushort)argNode.Flags;
            ushort combined = (ushort)(fnF | argF);
            uint fnLoose = fnNode.LooseBVars;
            uint argLoose = argNode.LooseBVars;
            uint loose = fnLoose >= argLoose ? fnLoose : argLoose;
            uint head = fnNode.Tag == ExprKind.App ? fnNode.C : fn;
            if ((combined & (ushort)ExprTraits.InlineSupportOverflow) == 0)
            {
                Unsafe.Add(ref nodesBase, (nint)nodeOff) = new Node(ExprKind.App, BinderInfo.Default, (ExprTraits)combined, loose, fn, arg, head);
                return lineBytes;
            }

            uint sFn = (fnF & 0x83E0) == 0x83E0
                ? _exprs.OverflowSupport(fn)
                : ExprArena.InlineOrSmallOverflowMask(fnF, fnLoose);
            uint sArg = (argF & 0x83E0) == 0x83E0
                ? _exprs.OverflowSupport(arg)
                : ExprArena.InlineOrSmallOverflowMask(argF, argLoose);
            uint sup = sFn | sArg;
            ushort packed;
            if (loose > 31u || (fnF & 0x83E0) == 0x83E0 || (argF & 0x83E0) == 0x83E0)
            {
                packed = (ushort)((combined & 0x001Fu) | 0x83E0u);
            }
            else
            {
                packed = (ushort)((uint)(combined & (ushort)ExprTraits.PublicMask) | ExprArena.PackInlineSupportOverflow(sup));
            }
            if ((packed & 0x03E0) == 0x03E0)
            {
                uint[] supArr = st.CurSupport ?? (st.CurSupport = _exprs.EnsureCurrentBulkSupport((int)(st.SupBlockBase >> 18)));
                supArr[(uint)curId - st.SupBlockBase] = sup;
            }
            Unsafe.Add(ref nodesBase, (nint)nodeOff) = new Node(ExprKind.App, BinderInfo.Default, (ExprTraits)packed, loose, fn, arg, head);
            return lineBytes;
        }
        _exprs.CommitBulk(curId);
        AppendAppSlow(curId, fn, arg);
        return -lineBytes;
    }

    // Each pair of decimal widths gives one layout of the 32 bytes after AppHead.
    // A byte x is valid iff (byte)(x - Lower) <= Range. Literal punctuation has
    // range zero, multi-digit numbers must start at '1', and bytes belonging to
    // the separately validated tail have range 255.
    [StructLayout(LayoutKind.Sequential, Size = 128)]
    private struct AppLayout
    {
        internal Vector256<byte> Lower;
        internal Vector256<byte> Range;
        internal Vector128<byte> Digits;
        // Moves the digits of the argument to the end of the upper half.
        internal Vector128<byte> Argument;
        // Moves the first of nine digits before the last eight, for either number.
        internal Vector128<byte> Lead;
        internal nint Tail;
        // The whole line, in a reader's own copy: see LayoutsFor.
        internal nint Line;
    }

    // Which layout a line has is predicted from nine bytes, each compared with a limit of its
    // own. Bit i of the comparison says that byte i is above its limit as a signed byte, and
    // the extraction puts the nine bits next to each other, after four that are always zero
    // because no byte is above 127. So eight times the result is the offset of one of 512
    // whole entries of 128 bytes, whatever the bytes are. It is only a prediction: every entry
    // describes a real layout, and every byte is checked against the one chosen.
    private const uint AppSlotBits = 0x003C235Fu;
    private const uint FieldSlotBits = 0x00E521AFu;
    // The same for lines whose own index has nine digits, with one bit more: 1024 entries.
    private const uint NineAppSlotBits = 0x10780E5Fu;
    private const uint NineFieldSlotBits = 0x20B834AFu;

    private static Vector256<sbyte> AppLimits
    {
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        get => Vector256.Create(
            127, 127, 127, 127, (sbyte)'9', (sbyte)'9', (sbyte)'9', (sbyte)'9',
            (sbyte)'9', (sbyte)'9', (sbyte)'9', (sbyte)'9', (sbyte)'9', (sbyte)'9', (sbyte)'9', (sbyte)'9',
            (sbyte)'9', (sbyte)'9', (sbyte)'9', (sbyte)'9', (sbyte)'9', (sbyte)'9', (sbyte)'9', (sbyte)'9',
            (sbyte)'9', (sbyte)'9', (sbyte)'9', (sbyte)'9', (sbyte)'9', (sbyte)'9', (sbyte)'9', (sbyte)'9');
    }

    private static Vector256<sbyte> FieldLimits
    {
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        get => Vector256.Create(
            127, 127, 127, 127, 127, (sbyte)':', 127, (sbyte)'9',
            (sbyte)'a', 127, 127, 127, 127, (sbyte)'9', 127, 127,
            (sbyte)'a', 127, (sbyte)',', 127, 127, (sbyte)'9', (sbyte)',', (sbyte)'a',
            127, 127, 127, 127, 127, 127, 127, 127);
    }

    private static Vector256<sbyte> NineAppLimits
    {
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        get => Vector256.Create(
            127, 127, 127, 127, (sbyte)'a', 127, (sbyte)'9', 127,
            127, (sbyte)'9', (sbyte)':', (sbyte)'a', 127, 127, 127, 127,
            127, 127, 127, (sbyte)'9', (sbyte)':', (sbyte)'9', (sbyte)'a', 127,
            127, 127, 127, 127, (sbyte)':', 127, 127, 127);
    }

    private static Vector256<sbyte> NineFieldLimits
    {
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        get => Vector256.Create(
            127, 127, 127, 127, 127, (sbyte)'9', 127, (sbyte)'9',
            127, 127, (sbyte)'9', 127, (sbyte)',', (sbyte)'9', 127, 127,
            127, 127, 127, (sbyte)'a', (sbyte)',', (sbyte)'a', 127, (sbyte)',',
            127, 127, 127, 127, 127, (sbyte)'9', 127, 127);
    }

    // The entry that the comparison of a text chooses, for building the tables.
    private static int SlotOf(ReadOnlySpan<byte> text, Vector256<sbyte> limits, uint bits)
        => (int)Bmi2.ParallelBitExtract(
            Vector256.GreaterThan(Vector256.Create(text).AsSByte(), limits).ExtractMostSignificantBits(), bits) >> 4;

    // The tail of a line whose own index has the given number of digits, and the start of the
    // next line, as far as they fit.
    private static void PutTail(Span<byte> text, int index)
    {
        Span<byte> all = stackalloc byte[32];
        all.Fill((byte)'0');
        "},\"ie\":"u8.CopyTo(all);
        "}\n{\""u8.CopyTo(all[(7 + index)..]);
        all[..text.Length].CopyTo(text);
    }

    private static AppLayout[] BuildApps(bool nine)
    {
        var table = new AppLayout[nine ? 1024 : 512];
        int most = nine ? 9 : 8;
        Span<byte> lead = stackalloc byte[16];
        Span<byte> shuffle = stackalloc byte[16];
        Span<byte> text = stackalloc byte[32];
        Span<byte> lower = stackalloc byte[32];
        Span<byte> range = stackalloc byte[32];
        for (int arg = 1; arg <= most; arg++)
        {
            for (int fn = 1; fn <= most; fn++)
            {
                lower.Clear();
                range.Clear();
                int second = arg + 6;
                int end = second + fn;
                ",\"fn\":"u8.CopyTo(lower[arg..]);
                shuffle.Fill(0x80);
                for (int i = Math.Max(arg - 8, 0); i < arg; i++) shuffle[16 - arg + i] = (byte)i;
                lead.Fill(0x80);
                if (fn == 9) lead[0] = (byte)second;
                if (arg == 9) lead[8] = 0;
                BinderLayouts.SetNumber(lower, range, 0, arg);
                BinderLayouts.SetNumber(lower, range, second, fn);
                range[end..].Fill(255);
                var layout = new AppLayout
                {
                    Lower = Vector256.Create((ReadOnlySpan<byte>)lower),
                    Range = Vector256.Create((ReadOnlySpan<byte>)range),
                    Digits = Vector128.Create(DigitMasks[Math.Min(fn, 8) - 1], DigitMasks[Math.Min(arg, 8) - 1]).AsByte(),
                    Argument = Vector128.Create((ReadOnlySpan<byte>)shuffle),
                    Lead = Vector128.Create((ReadOnlySpan<byte>)lead),
                    Tail = 14 + end,
                };
                if (arg == 1 && fn == 1) Array.Fill(table, layout);
                // A line's own index has at least as many digits as the indices before it.
                for (int index = nine ? 9 : Math.Max(3, Math.Max(arg, fn)); index <= most; index++)
                {
                    lower.CopyTo(text);
                    PutTail(text[end..], index);
                    table[nine ? SlotOf(text, NineAppLimits, NineAppSlotBits) : SlotOf(text, AppLimits, AppSlotBits)] = layout;
                }
            }
        }
        return table;
    }

    // The bytes from a function's binder text to its body, by the text's second letter.
    [StructLayout(LayoutKind.Sequential, Size = 128)]
    private struct BinderText
    {
        internal Vector256<byte> Text;
        internal Vector256<byte> Mask;
        internal Vector128<uint> Head;
        internal nint Length;
    }

    // The bytes from the first digit of the body: the body, ,"name": the name, ,"type":.
    // At most 32. A byte x is valid iff (byte)(x - Lower) <= Range, as in AppLayout.
    [StructLayout(LayoutKind.Sequential, Size = 128)]
    private struct BinderFields
    {
        internal Vector256<byte> Lower;
        internal Vector256<byte> Range;
        internal Vector128<byte> Digits;
        // Moves the digits of the body to the end of the upper half.
        internal Vector128<byte> Body;
        // Moves the first of nine digits of the body to the start of the upper half.
        internal Vector128<byte> Lead;
        internal nint NameEnd;
    }

    private static class BinderLayouts
    {
        // One array, so that one pointer reaches every table: 512 layouts of applications, 512
        // of binder fields, 32 binder texts for each kind of binder, the types, and the bits
        // that choose a layout.
        internal const int Fields = 512 * 128;
        internal const int Texts = Fields + 512 * 128;
        // Each kind of binder has its texts and its types together, the types at this offset.
        internal const int TypeSize = 64 * 8 + 16;
        internal const int Types = 32 * 128;
        internal const int OfLam = Texts;
        internal const int OfForall = OfLam + Types + 3 * TypeSize;
        internal const int AppBits = OfForall + Types + 3 * TypeSize;
        internal const int FieldBits = AppBits + 4;
        // The variable besides the highest that each support code of an overflowed node names.
        internal const int Lower = FieldBits + 4;
        // For own indices of nine digits the layouts are here, and nothing is in their usual
        // place. All else is found where it is for shorter ones.
        internal const int NineApps = ConstKeep + 32;
        // The name of a constant and what follows it, as for a type. Its end is told by bit four.
        internal const int ConstNames = Lower + 32 * 4;
        // Sixteen bytes that are kept, then sixteen that are not.
        internal const int ConstKeep = ConstNames + 3 * TypeSize;
        internal const int NineFields = NineApps + 1024 * 128;
        // A type of up to nine digits: four tables of eleven entries, by the number of digits.
        internal const int NineTypeSize = 11 * 16;
        internal static readonly byte[] All = Join(nine: false);

        internal static byte[] Join(bool nine)
        {
            var all = new byte[nine ? NineFields + 1024 * 128 : NineApps];
            MemoryMarshal.AsBytes(BuildApps(nine).AsSpan()).CopyTo(all.AsSpan(nine ? NineApps : 0));
            MemoryMarshal.AsBytes(BuildFields(nine).AsSpan()).CopyTo(all.AsSpan(nine ? NineFields : Fields));
            MemoryMarshal.AsBytes(BuildTexts(ExprKind.Lam).AsSpan()).CopyTo(all.AsSpan(OfLam));
            MemoryMarshal.AsBytes(BuildTexts(ExprKind.ForallE).AsSpan()).CopyTo(all.AsSpan(OfForall));
            if (nine)
            {
                BuildNineTypes(all.AsSpan(OfLam + Types, 4 * NineTypeSize), "}}\n"u8);
                BuildNineTypes(all.AsSpan(OfForall + Types, 4 * NineTypeSize), []);
            }
            else
            {
                BuildTypes(all.AsSpan(OfLam + Types, 3 * TypeSize), "}}\n"u8);
                BuildTypes(all.AsSpan(OfForall + Types, 3 * TypeSize), []);
            }
            BuildTypes(all.AsSpan(ConstNames, 3 * TypeSize), ",\"us\":["u8, bit: 4);
            all.AsSpan(ConstKeep, 16).Fill(0xFF);
            BinaryPrimitives.WriteUInt32LittleEndian(all.AsSpan(AppBits), nine ? NineAppSlotBits : AppSlotBits);
            BinaryPrimitives.WriteUInt32LittleEndian(all.AsSpan(FieldBits), nine ? NineFieldSlotBits : FieldSlotBits);
            for (int code = 0; code < 32; code++)
            {
                BinaryPrimitives.WriteUInt32LittleEndian(
                    all.AsSpan(Lower + code * 4), code == (int)ExprArena.OverflowCaptureSingle ? 0u : 1u << code);
            }
            return all;
        }

        private static BinderText[] BuildTexts(ExprKind kind)
        {
            var table = new BinderText[32];
            Array.Fill(table, Text("default"u8, BinderInfo.Default, kind));
            table['m' & 31] = Text("implicit"u8, BinderInfo.Implicit, kind);
            table['n' & 31] = Text("instImplicit"u8, BinderInfo.InstImplicit, kind);
            table['t' & 31] = Text("strictImplicit"u8, BinderInfo.StrictImplicit, kind);
            return table;
        }

        private static BinderText Text(ReadOnlySpan<byte> text, BinderInfo binder, ExprKind kind)
        {
            Span<byte> expected = stackalloc byte[32];
            Span<byte> mask = stackalloc byte[32];
            expected.Clear();
            mask.Clear();
            text.CopyTo(expected);
            "\",\"body\":"u8.CopyTo(expected[text.Length..]);
            int length = text.Length + 9;
            mask[..length].Fill(0xFF);
            return new BinderText
            {
                Text = Vector256.Create((ReadOnlySpan<byte>)expected),
                Mask = Vector256.Create((ReadOnlySpan<byte>)mask),
                Head = Vector128.CreateScalar((uint)kind | ((uint)binder << 8)),
                Length = length,
            };
        }

        private static BinderFields[] BuildFields(bool nine)
        {
            // Every entry is a real layout, so a wrong slot selects one that the bytes then do
            // not match.
            var table = new BinderFields[nine ? 1024 : 512];
            int most = nine ? 9 : 8;
            Span<byte> shuffle = stackalloc byte[16];
            Span<byte> lead = stackalloc byte[16];
            var used = new bool[table.Length];
            Span<byte> text = stackalloc byte[32];
            Span<byte> lower = stackalloc byte[32];
            Span<byte> range = stackalloc byte[32];
            for (int body = 1; body <= most; body++)
            {
                shuffle.Fill(0x80);
                for (int i = Math.Max(body - 8, 0); i < body; i++) shuffle[16 - body + i] = (byte)i;
                lead.Fill(0x80);
                if (body == 9) lead[8] = 0;
                // The fields have to end within the 32 bytes that are compared.
                for (int name = 1; name <= Math.Min(8, 16 - body); name++)
                {
                    lower.Clear();
                    range.Clear();
                    int second = body + 8;
                    int end = second + name;
                    ",\"name\":"u8.CopyTo(lower[body..]);
                    ",\"type\":"u8.CopyTo(lower[end..]);
                    SetNumber(lower, range, 0, body);
                    SetNumber(lower, range, second, name);
                    range[(end + 8)..].Fill(255);
                    var layout = new BinderFields
                    {
                        Lower = Vector256.Create((ReadOnlySpan<byte>)lower),
                        Range = Vector256.Create((ReadOnlySpan<byte>)range),
                        Digits = Vector128.Create(DigitMasks[name - 1], DigitMasks[Math.Min(body, 8) - 1]).AsByte(),
                        Body = Vector128.Create((ReadOnlySpan<byte>)shuffle),
                        Lead = Vector128.Create((ReadOnlySpan<byte>)lead),
                        NameEnd = end,
                    };
                    if (body == 1 && name == 1) Array.Fill(table, layout);
                    if (nine)
                    {
                        for (int type = 1; type <= 9; type++)
                        {
                            for (int next = 0; next < 8; next++)
                            {
                                text.Fill((byte)'0');
                                lower[..(end + 8)].CopyTo(text);
                                int after = end + 8 + type;
                                if (after < 32)
                                {
                                    ReadOnlySpan<byte> ending = AfterType(next);
                                    ending[..Math.Min(ending.Length, 32 - after)].CopyTo(text[after..]);
                                }
                                int slot = SlotOf(text, NineFieldLimits, NineFieldSlotBits);
                                if (used[slot]) continue;
                                used[slot] = true;
                                table[slot] = layout;
                            }
                        }
                        continue;
                    }
                    // What follows is a type of any width and the end of either kind of binder.
                    // Only a name of eight digits after a body of eight shares slots, with one
                    // of seven, which came first and keeps them.
                    for (int type = 1; type <= 8; type++)
                    {
                        for (int index = 2; index <= 8; index++)
                        {
                            text.Fill((byte)'0');
                            lower[..(end + 8)].CopyTo(text);
                            int after = end + 8 + type;
                            if (after < 32)
                            {
                                if (index > 2) PutTail(text[after..], index);
                                else "}}\n{\"ie\":0000000"u8[..Math.Min(15, 32 - after)].CopyTo(text[after..]);
                            }
                            int slot = SlotOf(text, FieldLimits, FieldSlotBits);
                            if (used[slot]) continue;
                            used[slot] = true;
                            table[slot] = layout;
                        }
                    }
                }
            }
            return table;
        }

        // The end of a function type, and that of a function with the line after it.
        private static ReadOnlySpan<byte> AfterType(int next) => next switch
        {
            0 => "},\"ie\":000000000}\n{\""u8,
            1 => "}}\n{\"ie\":0000000"u8,
            2 => "}}\n{\"app\":{\"ar"u8,
            3 => "}}\n{\"forallE\""u8,
            4 => "}}\n{\"const\":{"u8,
            5 => "}}\n{\"in\":0000"u8,
            6 => "}}\n{\"thm\":{\""u8,
            _ => "}}\n{\"def\":{\""u8,
        };

        // Four tables, the lowest bytes, the ranges, what moves the last eight digits to the
        // start, and the first of nine. Each has sixteen bytes for each number of digits: one
        // that is the first of nine, then those of the last eight, then what ends the line.
        private static void BuildNineTypes(Span<byte> types, ReadOnlySpan<byte> ending)
        {
            for (int digits = 0; digits <= 10; digits++)
            {
                int at = digits * 16;
                Span<byte> lower = types.Slice(at, 16);
                Span<byte> range = types.Slice(NineTypeSize + at, 16);
                Span<byte> move = types.Slice(2 * NineTypeSize + at, 16);
                move.Fill(0x80);
                if (digits is 0 or 10)
                {
                    // Byte 255 is asked for, which neither a digit nor the literal before is.
                    lower.Fill(255);
                    continue;
                }
                range.Fill(255);
                SetNumber(lower, range, 9 - digits, digits);
                ending.CopyTo(lower[9..]);
                range.Slice(9, ending.Length).Clear();
                for (int i = Math.Max(9 - digits, 1); i <= 8; i++) move[i - 1] = (byte)i;
                if (digits == 9) types[3 * NineTypeSize + at] = 3;
            }
        }

        // Three tables, the lowest bytes, the ranges and the digits, each found with eight times
        // the place of a bit that tells the byte after the digits, six for a closing brace: 8d + 6
        // after d digits, or 64 when there is none among eight bytes. What ends the line, if given, is asked for after the type.
        private static void BuildTypes(Span<byte> types, ReadOnlySpan<byte> ending, int bit = 6)
        {
            for (int digits = 0; digits <= 8; digits++)
            {
                int at = digits == 8 ? 64 * 8 : (digits * 8 + bit) * 8;
                Span<byte> lower = types.Slice(at, 16);
                Span<byte> range = types.Slice(TypeSize + at, 16);
                if (digits == 0)
                {
                    // Byte 255 is asked for, which is not in the literal before the type.
                    lower.Fill(255);
                    continue;
                }
                range.Fill(255);
                SetNumber(lower, range, 8 - digits, digits);
                ending.CopyTo(lower[8..]);
                range.Slice(8, ending.Length).Clear();
                BinaryPrimitives.WriteUInt64LittleEndian(types[(2 * TypeSize + at)..], DigitMasks[digits - 1]);
            }
        }

        internal static void SetNumber(Span<byte> lower, Span<byte> range, int start, int width)
        {
            lower.Slice(start, width).Fill((byte)'0');
            range.Slice(start, width).Fill(9);
            if (width > 1)
            {
                lower[start]++;
                range[start]--;
            }
            // See MostRunTerms.
            if (width == 9) range[start] = 2;
        }
    }

    // Where the run writes: the first block, whose base holds every earlier node, or the block
    // that follows the contiguous loaded array, whose earlier nodes are in that array. The
    // type argument is a struct, so each place gets its own code and pays nothing for the other.
    private interface IRunPlace
    {
        static abstract bool Tail { get; }

        // Whether the lines' own indices have nine digits.
        static abstract bool Nine { get; }

        // Whether the masks of all terms are kept in the arena's words, and not in blocks for
        // the terms that need one.
        static abstract bool Words { get; }
    }

    private readonly struct InWords : IRunPlace
    {
        public static bool Tail => false;
        public static bool Nine => false;
        public static bool Words => true;
    }

    private readonly struct NineInWords : IRunPlace
    {
        public static bool Tail => false;
        public static bool Nine => true;
        public static bool Words => true;
    }

    private readonly struct InFirstBlock : IRunPlace
    {
        public static bool Tail => false;
        public static bool Nine => false;
        public static bool Words => false;
    }

    private readonly struct NineInFirstBlock : IRunPlace
    {
        public static bool Tail => false;
        public static bool Nine => true;
        public static bool Words => false;
    }

    private readonly struct NineAfterContiguous : IRunPlace
    {
        public static bool Tail => true;
        public static bool Nine => true;
        public static bool Words => false;
    }

    // Built only once a file gets so far.
    private static class NineLayouts
    {
        internal static readonly byte[] All = BinderLayouts.Join(nine: true);
    }

    // A hundred times the first of nine digits belongs to the first pair of the last eight.
    private static Vector128<sbyte> LeadWeights
    {
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        get => Vector128.Create((sbyte)100, 0, 0, 0, 0, 0, 0, 0, 100, 0, 0, 0, 0, 0, 0, 0);
    }

    private readonly struct AfterContiguous : IRunPlace
    {
        public static bool Tail => true;
        public static bool Nine => false;
        public static bool Words => false;
    }

    // The words of an earlier node, by its offset in words from the first node of the arena.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static ref uint NodeWords<TPlace>(ref uint below, ref uint words, nint at, nint origin)
        where TPlace : struct, IRunPlace
    {
        if (!TPlace.Tail) return ref Unsafe.Add(ref words, at);
        if (at < origin) return ref Unsafe.Add(ref below, at);
        return ref Unsafe.Add(ref words, at - origin);
    }

    // Canonical `app`, `forallE`, `lam` and constant records in any order in the contiguous
    // loaded array, or in the block after it, with indices of up to nine digits. True when the next index
    // needs its tail built anew. Applications have a loop of their own inside, and going from
    // one kind to another keeps every value in place. Node offsets are kept in 32-bit words,
    // five to a node, so one counter gives the next index, the bound on both children, the
    // place to write and, against the end of the decade, the carry. The farthest byte read is
    // that of a function type with the longest binder text, two numbers of nine digits and one
    // of seven: 26 + 23 + 41 bytes, then a 32-byte tail.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private static bool ConsumeTermRunFast<TPlace>(
        ref byte bufBase,
        int limit,
        ref Node belowBase,
        ref Node nodesBase,
        ref RunBulkState st)
        where TPlace : struct, IRunPlace
    {
        st.DenseNames = st.Reader._nameTable.DenseSpan;
        // Everything the loops use is taken from the state here, so that nothing of theirs is
        // kept across the call that enters a constant.
        while (true)
        {
            ref byte line = ref Unsafe.Add(ref bufBase, st.Pos);
            ref uint words = ref Unsafe.As<Node, uint>(ref nodesBase);
            ref uint below = ref Unsafe.As<Node, uint>(ref belowBase);
            // The word offset of the block's first node: zero in the first block.
            nint origin = TPlace.Tail ? (nint)st.BlockBase * 5 : 0;
            ref byte tables = ref MemoryMarshal.GetArrayDataReference(TPlace.Words ? st.Reader.LayoutsFor(st.IndexLength) : TPlace.Nine ? NineLayouts.All : BinderLayouts.All);
            nint next = (nint)st.IdCount * 5;
            // The upper halves of the words, by twice a term's index, and that of the next term.
            ref uint masks = ref Unsafe.Add(ref Unsafe.As<ulong, uint>(ref MemoryMarshal.GetArrayDataReference(st.MaskWords)), 1);
            ref uint mark = ref Unsafe.NullRef<uint>();
            if (TPlace.Words) mark = ref Unsafe.Add(ref masks, (nint)st.IdCount * 2);
            st.Tail = st.TailLen;
            st.FirstConstants = st.Reader._exprs.BulkFirstConstants;
            st.LevelTexts = st.Reader._levelTexts;
            Vector256<byte> tailExp = st.TailExpected;
            Vector256<byte> tailWide = st.TailWide;
            Vector256<byte> tailStep = st.TailStep;
            // The own index in `{"ie":N` is in bytes 1 to 5 + its length, one before its place in the tail.
            Vector128<sbyte> indexMask = Vector128.GreaterThan(
                Vector128.Create((sbyte)(6 + st.IndexLength)),
                Vector128.Create((sbyte)127, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15));

            bool needsCarry = false;
            while (true)
            {
                // No line entered here is as long as 128 bytes, and one may start at the limit.
                // So this many lines, at least one, all start at or before it.
                nint room = limit - Unsafe.ByteOffset(ref bufBase, ref line);
                nint bound = (nint)st.BlockEnd * 5;
                if (room < 0 || next >= bound) goto done;
                bound = Math.Min(bound, next + (room >> 7) * 5 + 5);
                // These offsets have room in 32 bits: see MostRunTerms.
                st.Stop = (nint)((uint)next / 50 * 50 + 50);
                st.Simple = 0;
                if (st.Stop > bound) st.Stop = bound;
                else if (st.IndexLength >= 2)
                    st.Simple = Math.Min((nint)((uint)next / 500 * 500 + 500), bound - 49);

                // Below the stop, neither the decade, the block nor the buffer can end.
                while (true)
                {
                    uint start = Unsafe.ReadUnaligned<uint>(ref line);
                    if (start == 0x7061227Bu) // {"ap
                    {
                        if (!Sse41.TestZ(Vector128.LoadUnsafe(ref line) ^ Vector128.Create(
                                (byte)'{', (byte)'"', (byte)'a', (byte)'p', (byte)'p', (byte)'"', (byte)':', (byte)'{',
                                (byte)'"', (byte)'a', (byte)'r', (byte)'g', (byte)'"', (byte)':', 0, 0),
                            Vector128.Create(ulong.MaxValue, 0x0000FFFFFFFFFFFFUL).AsByte()))
                            goto done;

                        // The bytes up to the argument are checked here, or were with the line before.
                        app:
                        Vector256<byte> appFields = Vector256.LoadUnsafe(ref line, 14);
                        ref AppLayout appLayout = ref Unsafe.As<byte, AppLayout>(ref Unsafe.Add(ref tables,
                            (nint)Bmi2.ParallelBitExtract(
                                Vector256.GreaterThan(appFields.AsSByte(), TPlace.Nine ? NineAppLimits : AppLimits).ExtractMostSignificantBits(),
                                Unsafe.ReadUnaligned<uint>(ref Unsafe.Add(ref tables, BinderLayouts.AppBits))) * 8));
                        if (TPlace.Nine) appLayout = ref Unsafe.AddByteOffset(ref appLayout, (nint)BinderLayouts.NineApps);
                        nint tail = appLayout.Tail;
                        // Nothing is entered before both are checked, at the end. Until then the two
                        // numbers can be wrong, but both are below 2^32 / 5 and compared with next.
                        Vector256<byte> appErrors = Avx2.SubtractSaturate(appFields - appLayout.Lower, appLayout.Range);
                        Vector256<byte> tailErrors = Vector256.LoadUnsafe(ref line, (nuint)tail) ^ tailExp;

                        Vector128<byte> vDigits = Ssse3.Shuffle(appFields.GetLower(), appLayout.Argument).AsUInt64()
                            .WithElement(0, Unsafe.ReadUnaligned<ulong>(ref Unsafe.Add(ref line, tail - 8))).AsByte() & appLayout.Digits;
                        Vector128<short> appPairs = Ssse3.MultiplyAddAdjacent(vDigits, Vector128.Create((sbyte)10, 1, 10, 1, 10, 1, 10, 1, 10, 1, 10, 1, 10, 1, 10, 1));
                        if (TPlace.Nine)
                            appPairs += Ssse3.MultiplyAddAdjacent(
                                Ssse3.Shuffle(appFields.GetLower(), appLayout.Lead) & Vector128.Create((byte)3), LeadWeights);
                        Vector128<int> appQuads = Sse2.MultiplyAddAdjacent(appPairs, Vector128.Create((short)100, 1, 100, 1, 100, 1, 100, 1));
                        nint fnAt, argAt;
                        uint head;
                        if (TPlace.Words)
                        {
                            // The first word of an application with nothing in its upper half, a zero,
                            // and the two numbers.
                            Vector128<uint> ids = Ssse3.HorizontalAdd(Vector128.Create((int)ExprKind.App, 0, 0, 0),
                                Sse41.MultiplyLow(appQuads, Vector128.Create(10_000, 1, 10_000, 1))).AsUInt32();
                            nint fn = (nint)ids.GetElement(2);
                            nint arg = (nint)ids.GetElement(3);
                            fnAt = fn * 5;
                            argAt = arg * 5;
                            // Neither product wraps around, and a child is earlier than its parent.
                            if (fnAt >= next || argAt >= next) goto done;

                            // The first four words of a 20-byte node are header, loose count, A and B.
                            // Of the flags only the upper half of the first word is used below, and
                            // only the second word of the maximum.
                            Vector128<uint> function = Vector128.LoadUnsafe(ref Unsafe.Add(ref words, fnAt));
                            Vector128<uint> flags = function | Vector128.LoadUnsafe(ref Unsafe.Add(ref words, argAt));
                            // The place is free until the line is entered, so this may be early.
                            uint union = Unsafe.Add(ref masks, fn * 2) | Unsafe.Add(ref masks, arg * 2);
                            mark = union;
                            if (!Avx.TestZ(flags.AsSingle(), Vector128.CreateScalar(0x80000000u).AsSingle()))
                            {
                                // A mask of one or two bits, none of them the last, has a code of
                                // its own. All others share one, and the public traits and the flag
                                // for index zero are the children's.
                                Vector128<uint> children = flags & Vector128.CreateScalar(0x001FFFFFu);
                                flags = children | Vector128.CreateScalar(0x83E00000u);
                                uint others = Bmi1.ResetLowestSetBit(union);
                                if (Bmi1.ResetLowestSetBit(others) == 0 && (int)union >= 0)
                                    flags = children | Vector128.CreateScalar(SmallCode(union, others));
                            }

                            // The argument is read again: as an operand it costs no step of its own.
                            Vector128<ushort> node = Sse41.Blend(
                                Sse41.Max(function, Vector128.LoadUnsafe(ref Unsafe.Add(ref words, argAt))).AsUInt16(), flags.AsUInt16(), 0x02);
                            Sse41.Blend(ids.AsUInt16(), node, 0x0E).AsUInt32().StoreUnsafe(ref Unsafe.Add(ref words, next));
                            // An application's fifth word is the head of its spine.
                            head = Unsafe.Add(ref words, fnAt + 4);
                            if ((byte)Unsafe.Add(ref words, fnAt) != (byte)ExprKind.App) head = (uint)fn;
                        }
                        else
                        {
                            // The two numbers, and then five times each.
                            Vector128<uint> ids = Ssse3.HorizontalAdd(
                                Sse41.MultiplyLow(appQuads, Vector128.Create(10_000, 1, 10_000, 1)),
                                Sse41.MultiplyLow(appQuads, Vector128.Create(50_000, 5, 50_000, 5))).AsUInt32();
                            ulong offsets = ids.AsUInt64().GetElement(1);
                            fnAt = (nint)(uint)offsets;
                            argAt = (nint)(offsets >> 32);

                            // Neither product wraps around, and a child is earlier than its parent.
                            if (fnAt >= next || argAt >= next) goto done;

                            // AVX2 implies little-endian x86. The first four words of
                            // a 20-byte node are header, loose count, A and B. The two ids
                            // from HorizontalAdd already occupy adjacent 32-bit lanes.
                            Vector128<uint> f = Vector128.LoadUnsafe(ref NodeWords<TPlace>(ref below, ref words, fnAt, origin));
                            Vector128<uint> a = Vector128.LoadUnsafe(ref NodeWords<TPlace>(ref below, ref words, argAt, origin));
                            Vector128<uint> appEither = f | a;
                            Vector128<uint> max = Sse41.Max(f, a);
                            Vector128<ushort> header = Sse41.Blend(max.AsUInt16(), appEither.AsUInt16(), 0x02);
                            header = Sse41.Blend(header, Vector128.Create((ushort)ExprKind.App), 0x01);
                            if (!Avx.TestZ(appEither.AsSingle(), Vector128.CreateScalar(0x80000000u).AsSingle()))
                            {
                                // A wide child has its full mask in the support slabs, and then the
                                // parent is wide too: its mask holds the child's. A child whose flags
                                // from bit four are zero is closed, and the union of the headers is
                                // already the parent's.
                                Vector128<uint> wideFlags = Vector128.CreateScalar(0x83E00000u);
                                uint support;
                                uint[]? slab;
                                if (Sse41.TestC(f, wideFlags))
                                {
                                    slab = st.CurSupport;
                                    if (slab is null) goto done;
                                    support = st.Reader.WideSupport(ids.ToScalar(), slab, ref st)
                                        | (Sse41.TestC(a, wideFlags) ? st.Reader.WideSupport(ids.GetElement(1), slab, ref st) : SmallSupport(ref tables, a));
                                }
                                else if (Sse41.TestC(a, wideFlags))
                                {
                                    slab = st.CurSupport;
                                    if (slab is null) goto done;
                                    support = st.Reader.WideSupport(ids.GetElement(1), slab, ref st) | SmallSupport(ref tables, f);
                                }
                                else
                                {
                                    if (f.ToScalar() < 0x00100000u || a.ToScalar() < 0x00100000u) goto enter;

                                    support = SmallSupport(ref tables, f) | SmallSupport(ref tables, a);
                                    // Both children already include conservative support for
                                    // index zero. Their union preserves that flag and the public
                                    // traits. Only the overflow capture code needs rebuilding.
                                    int captures = BitOperations.PopCount(support);
                                    if (captures <= 2 && (int)support >= 0)
                                    {
                                        uint code = captures == 1 ? ExprArena.OverflowCaptureSingle : (uint)BitOperations.TrailingZeroCount(support);
                                        header = ((header.AsUInt32() & Vector128.Create(0x001FFFFFu, uint.MaxValue, uint.MaxValue, uint.MaxValue))
                                            | Vector128.CreateScalar(0x80000000u | (code << 21))).AsUInt16();
                                        goto enter;
                                    }
                                    slab = st.CurSupport;
                                    if (slab is null) goto done;
                                }

                                // The node's index in the arena is next / 5, and next is a multiple of five
                                // below 2^32, so multiplying by the inverse of five modulo 2^32 divides it.
                                Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(slab), (nint)((uint)next * 0xCCCCCCCDu - st.SupBlockBase)) = support;
                                // The flags are the children's, with the code for many in bits five to nine
                                // and nothing in the bits above it that an inline child may have set.
                                header = ((header.AsUInt32() & Vector128.Create(0x83FFFFFFu, uint.MaxValue, uint.MaxValue, uint.MaxValue)) | wideFlags).AsUInt16();
                            }

                            enter:
                            Sse2.UnpackLow(header.AsUInt64(), ids.AsUInt64()).AsUInt32().StoreUnsafe(ref Unsafe.Add(ref words, next - origin));
                            // An application's fifth word is the head of its spine.
                            ref uint function = ref NodeWords<TPlace>(ref below, ref words, fnAt, origin);
                            head = Unsafe.Add(ref function, 4);
                            if ((byte)function != (byte)ExprKind.App) head = ids.ToScalar();
                        }
                        Unsafe.Add(ref words, next - origin + 4) = head;

                        if (Avx.TestZ(appErrors | tailErrors, tailWide))
                        {
                            // The next line begins as an application does.
                            next += 5;
                            if (TPlace.Words) mark = ref Unsafe.Add(ref mark, 2);
                            line = ref Unsafe.Add(ref line, TPlace.Words ? appLayout.Line : tail + st.Tail);
                            tailExp += tailStep;
                            if (next != st.Stop) goto app;
                            // The step past the last line is in the expected tail already, and the
                            // carry is added to it.
                            if (next >= st.Simple) goto refill;
                            st.Stop += 50;
                            tailExp += st.TailTens;
                            goto app;
                        }

                        if (!Avx.TestZ(appErrors, appErrors) || !Avx.TestZ(tailErrors, st.TailMask)) goto done;
                        next += 5;
                        if (TPlace.Words) mark = ref Unsafe.Add(ref mark, 2);
                        line = ref Unsafe.Add(ref line, TPlace.Words ? appLayout.Line : tail + st.Tail);
                        tailExp += tailStep;
                        if (next != st.Stop) continue;
                        if (next >= st.Simple) goto refill;
                        st.Stop += 50;
                        tailExp += st.TailTens;
                        continue;
                    }

                    ref byte kind = ref tables;
                    ref byte text = ref line;
                    // The most frequent first: a lambda, a function type, a constant.
                    if (start == 0x6569227Bu) // {"ie
                    {
                        Vector128<byte> index = Sse2.ShiftRightLogical128BitLane(tailExp.GetLower(), 1) ^ Vector128.LoadUnsafe(ref line);
                        if (!Sse41.TestZ(index, indexMask.AsByte())) goto done;
                        text = ref Unsafe.Add(ref line, (nint)st.IndexLength + 6);
                        Vector256<byte> prefix = Vector256.LoadUnsafe(ref text) ^ Vector256.Create(
                            (byte)',', (byte)'"', (byte)'l', (byte)'a', (byte)'m', (byte)'"', (byte)':', (byte)'{',
                            (byte)'"', (byte)'b', (byte)'i', (byte)'n', (byte)'d', (byte)'e', (byte)'r', (byte)'I',
                            (byte)'n', (byte)'f', (byte)'o', (byte)'"', (byte)':', (byte)'"', 0, 0,
                            0, 0, 0, 0, 0, 0, 0, 0);
                        if (!Avx.TestZ(prefix, Vector256.Create(ulong.MaxValue, ulong.MaxValue, 0x0000FFFFFFFFFFFFUL, 0UL).AsByte()))
                            goto done;
                        text = ref Unsafe.Add(ref text, 22);
                        kind = ref Unsafe.Add(ref tables, BinderLayouts.OfLam);
                    }
                    else if (start == 0x6F66227Bu) // {"fo
                    {
                        Vector256<byte> prefix = Vector256.LoadUnsafe(ref line) ^ Vector256.Create(
                            (byte)'{', (byte)'"', (byte)'f', (byte)'o', (byte)'r', (byte)'a', (byte)'l', (byte)'l',
                            (byte)'E', (byte)'"', (byte)':', (byte)'{', (byte)'"', (byte)'b', (byte)'i', (byte)'n',
                            (byte)'d', (byte)'e', (byte)'r', (byte)'I', (byte)'n', (byte)'f', (byte)'o', (byte)'"',
                            (byte)':', (byte)'"', 0, 0, 0, 0, 0, 0);
                        if (!Avx.TestZ(prefix, Vector256.Create(ulong.MaxValue, ulong.MaxValue, ulong.MaxValue, 0xFFFFUL).AsByte()))
                            goto done;
                        kind = ref Unsafe.Add(ref tables, BinderLayouts.OfForall);
                        text = ref Unsafe.Add(ref line, 26);
                    }
                    else
                    {
                        if (start != 0x6F63227Bu) goto done; // {"co
                        Vector128<byte> named = Vector128.LoadUnsafe(ref line, 1) ^ Vector128.Create(
                            (byte)'"', (byte)'c', (byte)'o', (byte)'n', (byte)'s', (byte)'t', (byte)'"', (byte)':',
                            (byte)'{', (byte)'"', (byte)'n', (byte)'a', (byte)'m', (byte)'e', (byte)'"', (byte)':');
                        if (!Sse41.TestZ(named, named)) goto done;
                        // The comma after the name is the first byte from its start without bit four.
                        nint comma = (nint)Bmi1.X64.TrailingZeroCount(
                            Bmi1.X64.AndNot(Unsafe.ReadUnaligned<ulong>(ref Unsafe.Add(ref line, 17)), 0x1010101010101010UL));
                        ref byte width = ref Unsafe.Add(ref Unsafe.Add(ref tables, comma * 8), BinderLayouts.ConstNames);
                        ref byte nameWord = ref Unsafe.Add(ref line, (comma >>> 3) + 9);
                        Vector128<byte> nameBytes = Vector128.LoadUnsafe(ref nameWord);
                        Vector128<byte> nameErrors = Sse2.SubtractSaturate(
                            nameBytes - Vector128.LoadUnsafe(ref width), Vector128.LoadUnsafe(ref width, BinderLayouts.TypeSize));
                        if (!Sse41.TestZ(nameErrors, nameErrors)) goto done;

                        // The levels up to the bracket after them, and that one.
                        ref byte levels = ref Unsafe.Add(ref nameWord, 15);
                        Vector128<byte> levelText = Vector128.LoadUnsafe(ref levels);
                        uint bracket = Vector128.Equals(levelText, Vector128.Create((byte)']')).ExtractMostSignificantBits();
                        if (bracket == 0) goto done;
                        nint length = (nint)(uint)BitOperations.TrailingZeroCount(bracket);
                        levelText &= Vector128.LoadUnsafe(ref Unsafe.Subtract(ref Unsafe.Add(ref tables, BinderLayouts.ConstKeep + 15), length));
                        ref LevelText list = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(st.LevelTexts), LevelText.SlotOf(levelText));
                        Vector128<byte> other = levelText ^ list.Text;
                        if (!Sse41.TestZ(other, other)) goto done;
                        ref byte ending = ref Unsafe.Add(ref levels, length + 1);
                        if (!Avx.TestZ(Vector256.LoadUnsafe(ref ending) ^ tailExp, st.TailMask)) goto done;

                        Vector128<int> nameQuads = Sse2.MultiplyAddAdjacent(
                            Ssse3.MultiplyAddAdjacent(
                                nameBytes & Vector128.LoadUnsafe(ref width, 2 * BinderLayouts.TypeSize),
                                Vector128.Create((sbyte)10, 1, 10, 1, 10, 1, 10, 1, 10, 1, 10, 1, 10, 1, 10, 1)),
                            Vector128.Create((short)100, 1, 100, 1, 100, 1, 100, 1));
                        uint constant = Sse2.MultiplyAddAdjacent(
                            Sse2.PackSignedSaturate(nameQuads, nameQuads), Vector128.Create((short)10_000, 1, 10_000, 1, 10_000, 1, 10_000, 1)).AsUInt32().ToScalar();
                        if (constant >= (uint)st.DenseNames.Length) goto done;
                        constant = (uint)Unsafe.Add(ref MemoryMarshal.GetReference(st.DenseNames), (nint)constant).Value;
                        if (constant >= (uint)st.FirstConstants.Length) goto done;
                        ref uint first = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(st.FirstConstants), (nint)constant);
                        // The index, as below, and one more.
                        if (first == 0) first = (uint)next * 0xCCCCCCCDu + 1;

                        list.Node.WithElement(2, constant).StoreUnsafe(ref Unsafe.Add(ref words, next - origin));
                        Unsafe.Add(ref words, next - origin + 4) = 0;
                        if (TPlace.Words)
                        {
                            // A constant is closed.
                            mark = 0;
                            mark = ref Unsafe.Add(ref mark, 2);
                        }
                        line = ref Unsafe.Add(ref ending, st.Tail);
                        next += 5;
                        tailExp += tailStep;
                        if (next != st.Stop) continue;
                        if (next >= st.Simple) goto refill;
                        st.Stop += 50;
                        tailExp += st.TailTens;
                        continue;
                    }

                    // Five bits index a table of 32 whole entries.
                    ref BinderText known = ref Unsafe.As<byte, BinderText>(
                        ref Unsafe.Add(ref kind, (nint)((Unsafe.Add(ref text, 1) & 31u) * 128u)));
                    if (!Avx.TestZ(Vector256.LoadUnsafe(ref text) ^ known.Text, known.Mask)) goto done;
                    ref byte at = ref Unsafe.Add(ref text, known.Length);
                    Vector128<uint> knownHead = known.Head;

                    Vector256<byte> fields = Vector256.LoadUnsafe(ref at);
                    ref BinderFields layout = ref Unsafe.As<byte, BinderFields>(ref Unsafe.Add(ref Unsafe.Add(ref tables,
                        (nint)Bmi2.ParallelBitExtract(
                            Vector256.GreaterThan(fields.AsSByte(), TPlace.Nine ? NineFieldLimits : FieldLimits).ExtractMostSignificantBits(),
                            Unsafe.ReadUnaligned<uint>(ref Unsafe.Add(ref tables, BinderLayouts.FieldBits))) * 8),
                        TPlace.Nine ? BinderLayouts.NineFields : BinderLayouts.Fields));
                    Vector256<byte> errors = Avx2.SubtractSaturate(fields - layout.Lower, layout.Range);

                    // The brace after the type is the first byte from its start with bit six set.
                    nint nameEnd = layout.NameEnd;
                    ref byte last = ref kind;
                    ref byte typeWord = ref at;
                    Vector128<byte> typeBytes, typeErrors;
                    if (TPlace.Nine)
                    {
                        // From one byte earlier, so that a first digit of nine is among them.
                        Vector128<ushort> sixths = Vector128.LoadUnsafe(ref at, (nuint)nameEnd + 8).AsUInt16() << 1;
                        nint digits = (nint)(uint)BitOperations.TrailingZeroCount(sixths.AsByte().ExtractMostSignificantBits() | (1u << 10));
                        last = ref Unsafe.Add(ref Unsafe.Add(ref kind, digits * 16), BinderLayouts.Types);
                        typeWord = ref Unsafe.Add(ref at, nameEnd + digits);
                        typeBytes = Vector128.LoadUnsafe(ref Unsafe.Subtract(ref typeWord, 1));
                        typeErrors = Sse2.SubtractSaturate(
                            typeBytes - Vector128.LoadUnsafe(ref last), Vector128.LoadUnsafe(ref last, BinderLayouts.NineTypeSize));
                    }
                    else
                    {
                        ulong typeText = Unsafe.ReadUnaligned<ulong>(ref Unsafe.Add(ref at, nameEnd + 8));
                        nint brace = (nint)Bmi1.X64.TrailingZeroCount(typeText & 0x4040404040404040UL);
                        last = ref Unsafe.Add(ref Unsafe.Add(ref kind, brace * 8), BinderLayouts.Types);
                        typeWord = ref Unsafe.Add(ref at, nameEnd + (brace >>> 3));
                        typeBytes = Vector128.LoadUnsafe(ref typeWord);
                        typeErrors = Sse2.SubtractSaturate(
                            typeBytes - Vector128.LoadUnsafe(ref last), Vector128.LoadUnsafe(ref last, BinderLayouts.TypeSize));
                    }
                    // Whatever the upper half holds, it can only refuse the line.
                    errors |= typeErrors.ToVector256Unsafe();
                    if (!Avx.TestZ(errors, errors)) goto done;

                    ref byte after = ref Unsafe.Add(ref typeWord, 11);
                    if (start == 0x6F66227Bu)
                    {
                        after = ref Unsafe.Add(ref typeWord, 8);
                        if (!Avx.TestZ(Vector256.LoadUnsafe(ref after) ^ tailExp, st.TailMask)) goto done;
                        after = ref Unsafe.Add(ref after, st.Tail);
                    }

                    Vector128<byte> nameBody = Ssse3.Shuffle(fields.GetLower(), layout.Body).AsUInt64()
                        .WithElement(0, Unsafe.ReadUnaligned<ulong>(ref Unsafe.Add(ref at, nameEnd - 8))).AsByte() & layout.Digits;
                    Vector128<byte> typeDigits = TPlace.Nine
                        ? Ssse3.Shuffle(typeBytes, Vector128.LoadUnsafe(ref last, 2 * BinderLayouts.NineTypeSize)) & Vector128.Create((byte)0x0F)
                        : typeBytes & Vector128.LoadUnsafe(ref last, 2 * BinderLayouts.TypeSize);
                    Vector128<byte> typeBody = Sse41.Blend(typeDigits.AsUInt16(), nameBody.AsUInt16(), 0xF0).AsByte();
                    Vector256<short> pairs = Avx2.MultiplyAddAdjacent(
                        Vector256.Create(typeBody, nameBody),
                        Vector256.Create((sbyte)10, 1, 10, 1, 10, 1, 10, 1, 10, 1, 10, 1, 10, 1, 10, 1,
                            10, 1, 10, 1, 10, 1, 10, 1, 10, 1, 10, 1, 10, 1, 10, 1));
                    if (TPlace.Nine)
                        pairs += Ssse3.MultiplyAddAdjacent(
                            (typeBytes & Vector128.LoadUnsafe(ref last, 3 * BinderLayouts.NineTypeSize))
                                | (Ssse3.Shuffle(fields.GetLower(), layout.Lead) & Vector128.Create((byte)3)), LeadWeights).ToVector256();
                    Vector256<int> quads = Avx2.MultiplyAddAdjacent(
                        pairs, Vector256.Create((short)100, 1, 100, 1, 100, 1, 100, 1, 100, 1, 100, 1, 100, 1, 100, 1));
                    // The type and the body, then five times each, and in the upper half the name.
                    Vector256<int> scaledParts = Avx2.MultiplyLow(quads, Vector256.Create(10_000, 1, 10_000, 1, 10_000, 1, 10_000, 1));
                    Vector256<int> summed;
                    nint typeAt, bodyAt, type = 0, body = 0;
                    if (TPlace.Words)
                    {
                        summed = Avx2.HorizontalAdd(scaledParts, scaledParts);
                        type = (nint)summed.AsUInt32().ToScalar();
                        body = (nint)summed.GetLower().AsUInt32().GetElement(1);
                        typeAt = type * 5;
                        bodyAt = body * 5;
                    }
                    else
                    {
                        summed = Avx2.HorizontalAdd(
                            scaledParts, Avx2.MultiplyLow(quads, Vector256.Create(50_000, 5, 50_000, 5, 50_000, 5, 50_000, 5)));
                        ulong childOffsets = summed.GetLower().AsUInt64().GetElement(1);
                        typeAt = (nint)(uint)childOffsets;
                        bodyAt = (nint)(childOffsets >> 32);
                    }
                    uint name = summed.GetUpper().AsUInt32().ToScalar();
                    Vector128<uint> typeAndBody = summed.GetLower().AsUInt32();
                    if (typeAt >= next || bodyAt >= next || name >= (uint)st.DenseNames.Length) goto done;
                    // The place is free until the line is entered, so this may be written early.
                    nint place = next - origin;
                    Unsafe.Add(ref words, place + 4) = (uint)Unsafe.Add(ref MemoryMarshal.GetReference(st.DenseNames), (nint)name).Value;

                    // The header and the loose count of each child. A binder is one below its type and
                    // its body less one: the larger of type + 1 and body, less one, without a case for
                    // a closed body. A loose count is one past a variable's index, an int, so it has room.
                    Vector128<uint> dom = Vector128.CreateScalar(Unsafe.ReadUnaligned<ulong>(
                        ref Unsafe.As<uint, byte>(ref NodeWords<TPlace>(ref below, ref words, typeAt, origin)))).AsUInt32();
                    Vector128<uint> under = Vector128.CreateScalar(Unsafe.ReadUnaligned<ulong>(
                        ref Unsafe.As<uint, byte>(ref NodeWords<TPlace>(ref below, ref words, bodyAt, origin)))).AsUInt32();
                    Vector128<uint> loose = Sse41.Max(dom + Vector128.Create(0u, 1u, 0u, 0u), under) - Vector128.Create(0u, 1u, 0u, 0u);
                    Vector128<uint> either = dom | under;
                    Vector128<uint> binderHead;
                    uint inside = 0, around = 0;
                    if (TPlace.Words)
                    {
                        // Right unless the body has the last bit, which the case below sees to.
                        inside = Unsafe.Add(ref masks, body * 2);
                        around = Unsafe.Add(ref masks, type * 2) | (inside >> 1);
                        mark = around;
                    }
                    if (Avx.TestZ(either.AsSingle(), Vector128.CreateScalar(0x80000000u).AsSingle()))
                    {
                        // Inline support is in bits 4 to 14 of the flags. One shift takes the body's under the binder.
                        binderHead = ((dom | (under >>> 1)) & Vector128.CreateScalar(0xFFF00000u))
                            | (either & Vector128.CreateScalar(0x000F0000u));
                    }
                    else
                    {
                        Vector128<uint> wideFlags = Vector128.CreateScalar(0x83E00000u);
                        uint[]? slab = st.CurSupport;
                        uint support;
                        if (TPlace.Words)
                        {
                            // The last bit stands for all later variables, so it stays where it is.
                            // A body that has its own variable at most adds nothing.
                            if ((int)inside < 0)
                            {
                                around = Unsafe.Add(ref masks, type * 2);
                                if (under.GetElement(1) > 1u) around |= ExprArena.ShiftSupportUnder(inside);
                                mark = around;
                            }
                            // More than two variables, one of them past the inline ones.
                            binderHead = (around & 0xFFFFF800u) != 0 && BitOperations.PopCount(around) > 2
                                ? Vector128.CreateScalar(0x83E00000u | (((around | (around >> 31)) & 1u) << 20))
                                : Vector128.CreateScalar((uint)ExprArena.PackInlineSupport(around) << 16);
                            binderHead |= either & Vector128.CreateScalar(0x000F0000u);
                            goto binderEnter;
                        }
                        if (Sse41.TestC(dom, wideFlags))
                        {
                            if (slab is null) goto done;
                            support = st.Reader.WideSupport(typeAndBody.ToScalar(), slab, ref st);
                        }
                        else
                        {
                            support = SmallSupport(ref tables, dom);
                        }

                        // A body that has its own variable at most adds nothing.
                        if (under.GetElement(1) > 1u)
                        {
                            uint inner;
                            if (Sse41.TestC(under, wideFlags))
                            {
                                if (slab is null) goto done;
                                inner = st.Reader.WideSupport(typeAndBody.GetElement(1), slab, ref st);
                            }
                            else
                            {
                                inner = SmallSupport(ref tables, under);
                            }
                            support |= ExprArena.ShiftSupportUnder(inner);
                        }

                        uint flags = ExprArena.PackInlineSupport(support);
                        if ((flags & 0x83E0) == 0x83E0)
                        {
                            if (slab is null) goto done;
                            Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(slab), (nint)((uint)next * 0xCCCCCCCDu - st.SupBlockBase)) = support;
                        }
                        binderHead = Vector128.CreateScalar(flags << 16) | (either & Vector128.CreateScalar(0x000F0000u));
                    }

                    binderEnter:
                    line = ref after;
                    Vector128<ushort> front = Sse41.Blend(loose.AsUInt16(), (binderHead | knownHead).AsUInt16(), 0x03);
                    Sse2.UnpackLow(front.AsUInt64(), typeAndBody.AsUInt64()).AsUInt32().StoreUnsafe(ref Unsafe.Add(ref words, place));

                    next += 5;
                    if (TPlace.Words) mark = ref Unsafe.Add(ref mark, 2);
                    tailExp += tailStep;
                    if (next != st.Stop) continue;
                    if (next >= st.Simple) goto refill;
                    st.Stop += 50;
                    tailExp += st.TailTens;
                }

                refill:
                // A line was entered, so an index that ends in zero has just had its carry.
                uint passed = (uint)((nuint)next / 5);
                if (passed % 10 == 0)
                {
                    if (passed % 100 != 0 && st.IndexLength >= 2)
                    {
                        tailExp += st.TailTens;
                    }
                    else if (passed % 1000 != 0 && st.IndexLength >= 3)
                    {
                        tailExp += st.TailCarry100 - tailStep;
                    }
                    else if (passed % 10_000 != 0 && st.IndexLength >= 4)
                    {
                        tailExp += st.TailCarry1000 - tailStep;
                    }
                    else
                    {
                        tailExp -= tailStep;
                        needsCarry = true;
                        goto done;
                    }
                }
            }

            done:
            st.Pos = (int)Unsafe.ByteOffset(ref bufBase, ref line);
            st.IdCount = (int)((nuint)next / 5);
            st.TailExpected = tailExp;
            if (needsCarry) return true;
            if (st.Pos > limit || st.IdCount >= st.BlockEnd) return false;

            // The block has room for this node, so the line is entered in place or not at all.
            uint kindOf = Unsafe.ReadUnaligned<uint>(ref Unsafe.Add(ref bufBase, st.Pos));
            int used;
            if (kindOf == 0x6F63227Bu) // {"co
            {
                used = st.Reader.ConsumeConstLine(
                    ref Unsafe.Add(ref bufBase, st.Pos), st.IdCount, in st.TailExpected, in st.TailMask, st.IndexLength, ref st);
                if (used <= 0) return false;
                st.Reader.LearnLevels(ref Unsafe.Add(ref bufBase, st.Pos), in Unsafe.Add(ref nodesBase, (nint)st.IdCount - (TPlace.Tail ? (nint)st.BlockBase : 0)));
                // A constant is closed.
                if (TPlace.Words) mark = 0;
            }
            else
            {
                if (!TPlace.Words || kindOf != 0x6569227Bu) return false; // {"ie
                used = st.Reader.ConsumeLetInWords(ref Unsafe.Add(ref bufBase, st.Pos), st.DenseNames, ref nodesBase, ref st);
                if (used == 0) return false;
            }
            st.IdCount++;
            st.Pos += used;
            if ((uint)st.IdCount % 10 == 0) return true;
            st.TailExpected += st.TailStep;
        }
    }

    // A let line in the usual layout, with its support written into the words. The bytes used, or
    // zero with nothing changed for any other line, which ConsumeBinderLine then looks at.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private int ConsumeLetInWords(ref byte line, ReadOnlySpan<NameId> denseNames, ref Node nodes, ref RunBulkState st)
    {
        // `{"ie":N` without its first byte is the line's tail, `},"ie":N`, without its first two.
        uint own = (1u << (5 + st.IndexLength)) - 1;
        Vector128<byte> index = Sse2.ShiftRightLogical128BitLane(st.TailExpected.GetLower(), 2);
        if ((Vector128.Equals(Vector128.LoadUnsafe(ref line, 1), index).ExtractMostSignificantBits() & own) != own) return 0;
        int start = 6 + st.IndexLength;
        int length = TryReadLet(ref Unsafe.Add(ref line, start), out IndexTriple parts, out int last);
        if (length == 0) return 0;
        uint id = (uint)st.IdCount, type = parts.C, value = (uint)last, body = parts.A;
        if (Math.Max(Math.Max(type, value), body) >= id || parts.B >= (uint)denseNames.Length) return 0;

        ref readonly Node typeNode = ref Unsafe.Add(ref nodes, (nint)type);
        ref readonly Node valueNode = ref Unsafe.Add(ref nodes, (nint)value);
        ref readonly Node bodyNode = ref Unsafe.Add(ref nodes, (nint)body);
        ulong[] words = st.MaskWords;
        // A body that has its own variable at most adds nothing.
        uint support = (uint)(words[type] >> 32) | (uint)(words[value] >> 32)
            | (bodyNode.LooseBVars <= 1 ? 0u : ExprArena.ShiftSupportUnder((uint)(words[body] >> 32)));
        uint loose = Math.Max(Math.Max(typeNode.LooseBVars, valueNode.LooseBVars), Math.Max(bodyNode.LooseBVars, 1u) - 1u);
        ExprTraits flags = ((typeNode.Flags | valueNode.Flags | bodyNode.Flags) & ExprTraits.PublicMask) | (ExprTraits)ExprArena.PackInlineSupport(support);
        Unsafe.Add(ref nodes, (nint)id) = new Node(ExprKind.LetE, BinderInfo.Default, flags, loose, type, value, body);
        // Another thread may be naming earlier terms, but nobody looks at this word yet.
        words[id] = (ulong)support << 32;
        _exprs.RecordBulkLetName(id, denseNames[(int)parts.B]);
        return start + length;
    }

    // The levels of a constant as they are written, up to and including the bracket after them,
    // with zeros behind, and the constant without its name. An index names the same level for
    // the whole file, so the same text always stands for the same list. The bracket is in every
    // text that is looked for, so an entry not yet made is like none of them.
    private struct LevelText
    {
        internal Vector128<byte> Text;
        internal Vector128<uint> Node;

        internal const int Count = 2048;

        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        internal static nint SlotOf(Vector128<byte> text)
            => (nint)(uint)(Sse42.X64.Crc32(Sse42.X64.Crc32(0, text.AsUInt64().ToScalar()), text.AsUInt64().GetElement(1)) & (Count - 1));
    }

    private readonly LevelText[] _levelTexts = new LevelText[LevelText.Count];

    // Notes the levels of a constant that was just entered from this line.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private void LearnLevels(ref byte line, in Node made)
    {
        ReadOnlySpan<byte> text = MemoryMarshal.CreateReadOnlySpan(ref line, 128);
        text = text[(text.IndexOf((byte)'[') + 1)..];
        int length = text.IndexOf((byte)']') + 1;
        if (length is 0 or > 16) return;
        Unsafe.SkipInit(out Inline16<byte> frame);
        Span<byte> kept = frame;
        kept.Clear();
        text[..length].CopyTo(kept);
        Vector128<byte> key = Vector128.Create((ReadOnlySpan<byte>)kept);
        _levelTexts[LevelText.SlotOf(key)] = new LevelText
        {
            Text = key,
            Node = Vector128.LoadUnsafe(ref Unsafe.As<Node, uint>(ref Unsafe.AsRef(in made))).WithElement(2, 0u),
        };
    }

    // The layouts with the length of a whole application in each, for one length of its index.
    private byte[] _layouts = [];
    private int _layoutsLength;

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private byte[] LayoutsFor(int indexLength) => _layoutsLength == indexLength ? _layouts : MakeLayouts(indexLength);

    [MethodImpl(MethodImplOptions.NoInlining)]
    private byte[] MakeLayouts(int indexLength)
    {
        bool nine = indexLength == 9;
        byte[] shared = nine ? NineLayouts.All : BinderLayouts.All;
        if (_layouts.Length != shared.Length) _layouts = [.. shared];
        Span<AppLayout> apps = MemoryMarshal.Cast<byte, AppLayout>(nine
            ? _layouts.AsSpan(BinderLayouts.NineApps, 1024 * 128) : _layouts.AsSpan(0, 512 * 128));
        foreach (ref AppLayout layout in apps) layout.Line = layout.Tail + 9 + indexLength;
        _layoutsLength = indexLength;
        return _layouts;
    }

    // The flags, in the upper half of a header, of a node with one or two loose variables of
    // which one is past the inline ones. See ExprArena.PackInlineSupportOverflow.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static uint SmallCode(uint support, uint others)
    {
        uint code = others == 0 ? ExprArena.OverflowCaptureSingle : (uint)BitOperations.TrailingZeroCount(support);
        return 0x80000000u | (code << 21);
    }

    // ExprArena.InlineOrSmallOverflowMask of a node by its first words, its flags in the upper
    // half of the first and its loose count in the second, with the case for a single variable
    // in a table. The code of an overflowed node is five bits, so the 32 entries hold every one.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static uint SmallSupport(ref byte tables, Vector128<uint> node)
    {
        uint header = node.ToScalar();
        if ((int)header >= 0) return header >> 20;
        return Unsafe.ReadUnaligned<uint>(ref Unsafe.Add(ref Unsafe.Add(ref tables, (nint)((header >> 21) & 31u) * 4), BinderLayouts.Lower))
            | (1u << (int)(node.GetElement(1) - 1u));
    }

    // The support word of an earlier node whose flags say that it has one, nearly always in the
    // slab of the block being written. One further back may be packed, or be in the words of the
    // terms before this block, which the arena knows.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private uint WideSupport(uint id, uint[] current, ref RunBulkState st)
    {
        nint offset = (nint)id - st.SupportOrigin;
        if ((nuint)offset >= 262144u)
        {
            return _exprs.OverflowSupport(id);
        }
        return Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(current), offset);
    }

    /// <summary>
    /// One function, function-type, constant, let, projection, or sort line, for
    /// <see cref="ConsumeRun"/>: positive byte length when written directly through the caller's
    /// cursor, negative byte length when a slow path updated the arena directly (so the caller
    /// refreshes its cursor), and zero with nothing changed when the line was not entered.
    /// </summary>
    [MethodImpl(MethodImplOptions.NoInlining)]
    private int ConsumeBinderLine(
        ref byte line, int idCount,
        Vector256<byte> tailExpected, Vector256<byte> tailMask, int indexLength,
        ref RunBulkState st)
    {
        ExprKind tag;
        int q;
        byte b2 = Unsafe.Add(ref line, 2);
        if (b2 == (byte)'f')
        {
            Vector256<byte> forallVec = Vector256.Create(
                (byte)'{', (byte)'"', (byte)'f', (byte)'o', (byte)'r', (byte)'a', (byte)'l', (byte)'l',
                (byte)'E', (byte)'"', (byte)':', (byte)'{', (byte)'"', (byte)'b', (byte)'i', (byte)'n',
                (byte)'d', (byte)'e', (byte)'r', (byte)'I', (byte)'n', (byte)'f', (byte)'o', (byte)'"',
                (byte)':', (byte)'"', 0, 0, 0, 0, 0, 0);
            Vector256<byte> forallMask = Vector256.Create(
                (byte)0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF,
                0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF,
                0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF,
                0xFF, 0xFF, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00);
            if (!Avx.TestZ(Vector256.LoadUnsafe(ref line) ^ forallVec, forallMask))
                return 0;
            tag = ExprKind.ForallE;
            q = 26;
        }
        else if (b2 == (byte)'i')
        {
            // `{"ie":`, the line's own index, then `,"lam":` / `,"letE":` / `,"proj":` / `,"sort":`.
            ulong indexMask = ulong.MaxValue >> (64 - 8 * Math.Min(indexLength, 8));
            ulong indexText = Sse2.ShiftRightLogical128BitLane(tailExpected.GetLower(), 7).AsUInt64().ToScalar();
            if (((Unsafe.ReadUnaligned<ulong>(ref line) ^ IeHead) & 0x0000FFFFFFFFFFFFUL) != 0
                || ((Unsafe.ReadUnaligned<ulong>(ref Unsafe.Add(ref line, 6)) ^ indexText) & indexMask) != 0
                || (indexLength > 8 && Unsafe.Add(ref line, 14) != tailExpected.GetElement(15)))
                return 0;
            q = 6 + indexLength;
            if (Unsafe.Add(ref line, q) != (byte)',' || Unsafe.Add(ref line, q + 1) != (byte)'"') return 0;
            byte k2 = Unsafe.Add(ref line, q + 2);
            if (k2 == (byte)'l' && Unsafe.Add(ref line, q + 3) == (byte)'a')
            {
                Vector256<byte> lamVec = Vector256.Create(
                    (byte)',', (byte)'"', (byte)'l', (byte)'a', (byte)'m', (byte)'"', (byte)':', (byte)'{',
                    (byte)'"', (byte)'b', (byte)'i', (byte)'n', (byte)'d', (byte)'e', (byte)'r', (byte)'I',
                    (byte)'n', (byte)'f', (byte)'o', (byte)'"', (byte)':', (byte)'"', 0, 0,
                    0, 0, 0, 0, 0, 0, 0, 0);
                Vector256<byte> lamMask = Vector256.Create(
                    (byte)0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF,
                    0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF,
                    0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0x00, 0x00,
                    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00);
                if (!Avx.TestZ(Vector256.LoadUnsafe(ref line, (nuint)q) ^ lamVec, lamMask))
                    return 0;
                tag = ExprKind.Lam;
                q += 22;
            }
            else if (k2 == (byte)'l' && Unsafe.Add(ref line, q + 3) == (byte)'e')
            {
                return ConsumeLetLine(MemoryMarshal.CreateReadOnlySpan(ref line, 128), q, idCount, st.Blocks, st.Contiguous, st.CurNodes, st.SupportBlocks, ref st.CurSupport,
                    st.BlockBase, st.SupBlockBase, st.BlockEnd);
            }
            else if (k2 == (byte)'p')
            {
                return ConsumeProjLine(MemoryMarshal.CreateReadOnlySpan(ref line, 128), q, idCount, st.Blocks, st.Contiguous, st.CurNodes, st.SupportBlocks, ref st.CurSupport,
                    st.BlockBase, st.SupBlockBase, st.BlockEnd);
            }
            else if (k2 == (byte)'s')
            {
                return ConsumeSortLine(MemoryMarshal.CreateReadOnlySpan(ref line, 128), q, idCount, st.CurNodes, st.BlockBase, st.BlockEnd);
            }
            else
            {
                return 0;
            }
        }
        else if (b2 == (byte)'c')
        {
            return ConsumeConstLine(ref line, idCount, in tailExpected, in tailMask, indexLength, ref st);
        }
        else
        {
            return 0;
        }

        int text = LeanBinderTextUnsafe(ref line, q, out BinderInfo binder);
        if (text == 0) return 0;
        int bodyAt = q + text;

        // Bit i is set when byte bodyAt + i is not a digit: the three numbers take at
        // most twenty-four digits and their separators sixteen bytes.
        ulong nonDigits = NonDigitsUnsafe(ref Unsafe.Add(ref line, bodyAt));
        int n1 = BitOperations.TrailingZeroCount(nonDigits);
        if ((uint)(n1 - 1) > 7u || (Unsafe.Add(ref line, bodyAt) == (byte)'0' && n1 != 1)) return 0;
        int p1 = bodyAt + n1;
        if (Unsafe.ReadUnaligned<ulong>(ref Unsafe.Add(ref line, p1)) != NameSep) return 0;
        int nameAt = p1 + 8;

        int n2 = BitOperations.TrailingZeroCount(nonDigits >> (nameAt - bodyAt));
        if ((uint)(n2 - 1) > 7u || (Unsafe.Add(ref line, nameAt) == (byte)'0' && n2 != 1)) return 0;
        int p2 = nameAt + n2;
        if (Unsafe.ReadUnaligned<ulong>(ref Unsafe.Add(ref line, p2)) != TypeSep) return 0;
        int typeAt = p2 + 8;

        int n3 = BitOperations.TrailingZeroCount(nonDigits >> (typeAt - bodyAt));
        if ((uint)(n3 - 1) > 7u || (Unsafe.Add(ref line, typeAt) == (byte)'0' && n3 != 1)) return 0;
        int pEnd = typeAt + n3;

        int used;
        if (tag == ExprKind.ForallE)
        {
            if (indexLength <= 7)
            {
                if (pEnd + 16 > 128 || !Sse41.TestZ(Vector128.LoadUnsafe(ref line, (nuint)pEnd) ^ tailExpected.GetLower(), tailMask.GetLower())) return 0;
            }
            else if (pEnd + 32 > 128 || !Avx.TestZ(Vector256.LoadUnsafe(ref line, (nuint)pEnd) ^ tailExpected, tailMask)) return 0;
            used = pEnd + 9 + indexLength;
        }
        else
        {
            if (pEnd + 4 > 128 || (Unsafe.ReadUnaligned<uint>(ref Unsafe.Add(ref line, pEnd)) & 0x00FFFFFFu) != 0x0A7D7Du) return 0;
            used = pEnd + 3;
        }

        ulong wBody = Unsafe.ReadUnaligned<ulong>(ref Unsafe.Add(ref line, p1 - 8)) & (0x0F0F0F0F0F0F0F0FUL << ((8 - n1) << 3));
        ulong wName = Unsafe.ReadUnaligned<ulong>(ref Unsafe.Add(ref line, p2 - 8)) & (0x0F0F0F0F0F0F0F0FUL << ((8 - n2) << 3));
        ulong wType = Unsafe.ReadUnaligned<ulong>(ref Unsafe.Add(ref line, pEnd - 8)) & (0x0F0F0F0F0F0F0F0FUL << ((8 - n3) << 3));
        IndexTriple vals = LeanIndex3(wBody, wName, wType);
        uint body = vals.A;
        uint nameIndex = vals.B;
        uint type = vals.C;

        uint maxChild = type >= body ? type : body;
        if (maxChild >= (uint)idCount || !_nameTable.TryGet((int)nameIndex, out NameId nameId))
            return 0;

        if (idCount < st.BlockEnd)
        {
            ref Node nodesBase = ref MemoryMarshal.GetArrayDataReference(st.CurNodes);
            ref readonly Node domNode = ref (st.BlockBase == 0u
                ? ref Unsafe.Add(ref nodesBase, (nint)type)
                : ref RefBulkNode(type, st.Contiguous, st.CurNodes, st.BlockBase, st.Blocks));
            ref readonly Node bodyNode = ref (st.BlockBase == 0u
                ? ref Unsafe.Add(ref nodesBase, (nint)body)
                : ref RefBulkNode(body, st.Contiguous, st.CurNodes, st.BlockBase, st.Blocks));
            ushort domF = (ushort)domNode.Flags;
            ushort bodyF = (ushort)bodyNode.Flags;
            uint bodyUnder = bodyNode.LooseBVars == 0 ? 0u : bodyNode.LooseBVars - 1u;
            uint loose = domNode.LooseBVars >= bodyUnder ? domNode.LooseBVars : bodyUnder;
            ushort lowTraits = (ushort)((domF | bodyF) & (ushort)ExprTraits.PublicMask);
            uint nodeOff = (uint)idCount - st.BlockBase;
            if (((domF | bodyF) & (ushort)ExprTraits.InlineSupportOverflow) == 0)
            {
                ushort combined = (ushort)(lowTraits | (((uint)(domF >> 4) | (uint)(bodyF >> 5)) << 4));
                Unsafe.Add(ref nodesBase, (nint)nodeOff) = new Node(tag, binder, (ExprTraits)combined, loose, type, body, (uint)nameId.Value);
                return used;
            }

            uint sDom = (domF & 0x83E0) == 0x83E0
                ? _exprs.OverflowSupport(type)
                : ExprArena.InlineOrSmallOverflowMask(domF, domNode.LooseBVars);
            uint sBody = bodyUnder == 0u ? 0u
                : ExprArena.ShiftSupportUnder(
                    (bodyF & 0x83E0) == 0x83E0
                        ? _exprs.OverflowSupport(body)
                        : ExprArena.InlineOrSmallOverflowMask(bodyF, bodyNode.LooseBVars));
            uint sup = sDom | sBody;
            ushort packed = (ushort)(lowTraits | ExprArena.PackInlineSupport(sup));
            if ((packed & 0x83E0) == 0x83E0)
            {
                uint[] supArr = st.CurSupport ?? (st.CurSupport = _exprs.EnsureCurrentBulkSupport((int)(st.SupBlockBase >> 18)));
                supArr[(uint)idCount - st.SupBlockBase] = sup;
            }
            Unsafe.Add(ref nodesBase, (nint)nodeOff) = new Node(tag, binder, (ExprTraits)packed, loose, type, body, (uint)nameId.Value);
            return used;
        }

        _exprs.CommitBulk(idCount);
        AppendBinderSlow(idCount, tag, binder, nameId, type, body);
        return -used;
    }

    // The numbers of a let whose own index was read, from the comma after that on, in the layout
    // that nearly all have, each of one to eight digits. The bytes used, or zero.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static int TryReadLet(ref byte start, out IndexTriple parts, out int value)
    {
        parts = default;
        value = 0;
        if (Vector128.LoadUnsafe(ref start) != Vector128.Create(",\"letE\":{\"body\":"u8)) return 0;
        ref byte at = ref Unsafe.Add(ref start, 16);
        if (!TakeDigits(ref at, out ulong body, out int bits)) return 0;
        at = ref Unsafe.Add(ref at, (nint)((uint)bits >> 3));
        if (Unsafe.ReadUnaligned<ulong>(ref at) != NameSep) return 0;
        at = ref Unsafe.Add(ref at, 8);
        if (!TakeDigits(ref at, out ulong name, out bits)) return 0;
        at = ref Unsafe.Add(ref at, (nint)((uint)bits >> 3));
        if (Vector128.LoadUnsafe(ref at) != Vector128.Create(",\"nondep\":false,"u8)
            || Unsafe.ReadUnaligned<ulong>(ref Unsafe.Add(ref at, 15)) != TypeSep)
            return 0;
        at = ref Unsafe.Add(ref at, 23);
        if (!TakeDigits(ref at, out ulong type, out bits)) return 0;
        at = ref Unsafe.Add(ref at, (nint)((uint)bits >> 3));
        if (Unsafe.ReadUnaligned<ulong>(ref at) != 0x2265756C6176222CUL // ,"value"
            || Unsafe.Add(ref at, 8) != (byte)':')
            return 0;
        at = ref Unsafe.Add(ref at, 9);
        if (!TakeDigits(ref at, out ulong last, out bits)) return 0;
        at = ref Unsafe.Add(ref at, (nint)((uint)bits >> 3));
        if ((Unsafe.ReadUnaligned<uint>(ref at) << 8) != 0x0A7D7D00u) return 0; // }}\n
        parts = LeanIndex3(body, name, type);
        value = (int)DigitsValue(last);
        return (int)Unsafe.ByteOffset(ref start, ref at) + 3;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private static int ReadLetSlow(ReadOnlySpan<byte> s, int q, out int body, out int nameIdx, out int type, out int value)
    {
        body = nameIdx = type = value = 0;
        if (!s[q..].StartsWith(",\"letE\":{\"body\":"u8)) return 0;
        int p = q + ",\"letE\":{\"body\":".Length;
        if (!TryParsePlainIntAt(s, ref p, out body) || !s[p..].StartsWith(",\"name\":"u8)) return 0;
        p += ",\"name\":".Length;
        if (!TryParsePlainIntAt(s, ref p, out nameIdx)) return 0;
        ReadOnlySpan<byte> rest = s[p..];
        if (rest.StartsWith(",\"nondep\":false,\"type\":"u8)) p += ",\"nondep\":false,\"type\":".Length;
        else if (rest.StartsWith(",\"nondep\":true,\"type\":"u8)) p += ",\"nondep\":true,\"type\":".Length;
        else return 0;
        if (!TryParsePlainIntAt(s, ref p, out type) || !s[p..].StartsWith(",\"value\":"u8)) return 0;
        p += ",\"value\":".Length;
        if (!TryParsePlainIntAt(s, ref p, out value)) return 0;
        if (p + 3 > 128 || s[p] != (byte)'}' || s[p + 1] != (byte)'}' || s[p + 2] != (byte)'\n') return 0;
        return p + 3;
    }

    private int ConsumeLetLine(
        ReadOnlySpan<byte> s, int q, int idCount,
        Node[][] blocks, Node[]? contiguous, Node[] curNodes, uint[]?[] supportBlocks, ref uint[]? curSupport,
        uint blockBase, uint supBlockBase, int blockEnd)
    {
        if (idCount >= blockEnd) return 0;
        int p = TryReadLet(ref Unsafe.Add(ref MemoryMarshal.GetReference(s), q), out IndexTriple parts, out int value);
        int body = (int)parts.A, nameIdx = (int)parts.B, type = (int)parts.C;
        if (p != 0) p += q;
        else if ((p = ReadLetSlow(s, q, out body, out nameIdx, out type, out value)) == 0) return 0;

        uint uType = (uint)type;
        uint uVal = (uint)value;
        uint uBody = (uint)body;
        if (uType >= (uint)idCount || uVal >= (uint)idCount || uBody >= (uint)idCount
            || !_nameTable.TryGet(nameIdx, out NameId nameId))
            return 0;

        ref readonly Node tyNode = ref RefBulkNode(uType, contiguous, curNodes, blockBase, blocks);
        ref readonly Node valNode = ref RefBulkNode(uVal, contiguous, curNodes, blockBase, blocks);
        ref readonly Node bodyNode = ref RefBulkNode(uBody, contiguous, curNodes, blockBase, blocks);

        uint bodyUnder = bodyNode.LooseBVars == 0 ? 0u : bodyNode.LooseBVars - 1u;
        uint loose = tyNode.LooseBVars >= valNode.LooseBVars ? tyNode.LooseBVars : valNode.LooseBVars;
        if (bodyUnder > loose) loose = bodyUnder;
        ushort tyF = (ushort)tyNode.Flags;
        ushort valF = (ushort)valNode.Flags;
        ushort bodyF = (ushort)bodyNode.Flags;
        ushort lowTraits = (ushort)((tyF | valF | bodyF) & (ushort)ExprTraits.PublicMask);
        ushort packed;
        if (((tyF | valF | bodyF) & (ushort)ExprTraits.InlineSupportOverflow) == 0)
        {
            packed = (ushort)(lowTraits | (((uint)(tyF >> 4) | (uint)(valF >> 4) | (uint)(bodyF >> 5)) << 4));
        }
        else
        {
            uint sTy = (tyF & 0x83E0) == 0x83E0
                ? _exprs.OverflowSupport(uType)
                : ExprArena.InlineOrSmallOverflowMask(tyF, tyNode.LooseBVars);
            uint sVal = (valF & 0x83E0) == 0x83E0
                ? _exprs.OverflowSupport(uVal)
                : ExprArena.InlineOrSmallOverflowMask(valF, valNode.LooseBVars);
            uint sBody = bodyUnder == 0u ? 0u
                : ExprArena.ShiftSupportUnder(
                    (bodyF & 0x83E0) == 0x83E0
                        ? _exprs.OverflowSupport(uBody)
                        : ExprArena.InlineOrSmallOverflowMask(bodyF, bodyNode.LooseBVars));
            uint sup = sTy | sVal | sBody;
            packed = (ushort)(lowTraits | ExprArena.PackInlineSupport(sup));
            if ((packed & 0x83E0) == 0x83E0)
            {
                uint[] supArr = curSupport ?? (curSupport = _exprs.EnsureCurrentBulkSupport((int)(supBlockBase >> 18)));
                supArr[(uint)idCount - supBlockBase] = sup;
            }
        }
        curNodes[(uint)idCount - blockBase] = new Node(ExprKind.LetE, BinderInfo.Default, (ExprTraits)packed, loose, uType, uVal, uBody);
        _exprs.RecordBulkLetName((uint)idCount, nameId);
        return p;
    }

    private int ConsumeProjLine(
        ReadOnlySpan<byte> s, int q, int idCount,
        Node[][] blocks, Node[]? contiguous, Node[] curNodes, uint[]?[] supportBlocks, ref uint[]? curSupport,
        uint blockBase, uint supBlockBase, int blockEnd)
    {
        if (idCount >= blockEnd) return 0;
        if (!s[q..].StartsWith(",\"proj\":{\"idx\":"u8)) return 0;
        int p = q + ",\"proj\":{\"idx\":".Length;
        if (!TryParsePlainIntAt(s, ref p, out int idx) || !s[p..].StartsWith(",\"struct\":"u8)) return 0;
        p += ",\"struct\":".Length;
        if (!TryParsePlainIntAt(s, ref p, out int structExpr) || !s[p..].StartsWith(",\"typeName\":"u8)) return 0;
        p += ",\"typeName\":".Length;
        if (!TryParsePlainIntAt(s, ref p, out int typeNameIdx)) return 0;
        if (p + 3 > 128 || s[p] != (byte)'}' || s[p + 1] != (byte)'}' || s[p + 2] != (byte)'\n') return 0;

        uint uStruct = (uint)structExpr;
        if (uStruct >= (uint)idCount || !_nameTable.TryGet(typeNameIdx, out NameId typeName)) return 0;

        ref readonly Node stNode = ref RefBulkNode(uStruct, contiguous, curNodes, blockBase, blocks);
        ExprTraits flags = stNode.Flags;
        if (((ushort)flags & 0x83E0) == 0x83E0)
        {
            uint[] supArr = curSupport ?? (curSupport = _exprs.EnsureCurrentBulkSupport((int)(supBlockBase >> 18)));
            supArr[(uint)idCount - supBlockBase] = _exprs.OverflowSupport(uStruct);
        }
        curNodes[(uint)idCount - blockBase] = new Node(ExprKind.Proj, BinderInfo.Default, flags, stNode.LooseBVars, (uint)typeName.Value, (uint)idx, uStruct);
#if DIESIS_V5
        _exprs.NoteBulkProjection((uint)idCount);
#endif
        return p + 3;
    }

    private int ConsumeSortLine(ReadOnlySpan<byte> s, int q, int idCount, Node[] curNodes, uint blockBase, int blockEnd)
    {
        if (idCount >= blockEnd) return 0;
        if (!s[q..].StartsWith(",\"sort\":"u8)) return 0;
        int p = q + ",\"sort\":".Length;
        if (!TryParsePlainIntAt(s, ref p, out int lvlIdx)) return 0;
        if (p + 2 > 128 || s[p] != (byte)'}' || s[p + 1] != (byte)'\n') return 0;
        if (!_levelTable.TryGet(lvlIdx, out LevelId lvlId)) return 0;

        curNodes[(uint)idCount - blockBase] = new Node(ExprKind.Sort, BinderInfo.Default, _exprs.BulkLevelFlags(lvlId), 0, (uint)lvlId.Value, 0, 0);
        return p + 2;
    }

    private const ulong ConstUsSep = 0x005B3A227375222CUL;
    private const ulong ConstUsSepMask = 0x00FFFFFFFFFFFFFFUL;

    [InlineArray(16)]
    private struct LevelBuf16
    {
        private LevelId _e0;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private int ConsumeConstLine(
        ref byte line, int idCount,
        in Vector256<byte> tailExpected, in Vector256<byte> tailMask, int indexLength,
        ref RunBulkState st)
    {
        Vector256<byte> constVec = Vector256.Create(
            (byte)'{', (byte)'"', (byte)'c', (byte)'o', (byte)'n', (byte)'s', (byte)'t', (byte)'"',
            (byte)':', (byte)'{', (byte)'"', (byte)'n', (byte)'a', (byte)'m', (byte)'e', (byte)'"',
            (byte)':', 0, 0, 0, 0, 0, 0, 0,
            0, 0, 0, 0, 0, 0, 0, 0);
        Vector256<byte> constMask = Vector256.Create(
            (byte)0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF,
            0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF,
            0xFF, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
            0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00);
        if (!Avx.TestZ(Vector256.LoadUnsafe(ref line) ^ constVec, constMask)) return 0;

        // The name, seven bytes and two levels with a comma between are at most 32 bytes. A
        // number that goes on to the end of them has no bit after it, and is left to the caller.
        ulong nonDigits = Vector256.GreaterThan(
            (Vector256.LoadUnsafe(ref line, 17) + Vector256.Create((byte)0x50)).AsSByte(),
            Vector256.Create((sbyte)-119)).ExtractMostSignificantBits();
        nint n1 = BitOperations.TrailingZeroCount(nonDigits);
        if ((uint)(n1 - 1) > 7u || (Unsafe.Add(ref line, 17) == (byte)'0' && n1 != 1)) return 0;
        nint p = 17 + n1;
        if (((Unsafe.ReadUnaligned<ulong>(ref Unsafe.Add(ref line, p)) ^ ConstUsSep) & ConstUsSepMask) != 0) return 0;
        ref ulong masksBase = ref MemoryMarshal.GetReference(DigitMasks);
        ulong wName = Unsafe.ReadUnaligned<ulong>(ref Unsafe.Add(ref line, p - 8)) & Unsafe.Add(ref masksBase, n1 - 1);
        ReadOnlySpan<NameId> denseNames = _nameTable.DenseSpan;
        uint namesCount = (uint)denseNames.Length;
        ref NameId namesBase = ref MemoryMarshal.GetReference(denseNames);
        p += 7;

        byte nextByte = Unsafe.Add(ref line, p);
        if (nextByte == (byte)']')
        {
            p++;
            if (!Avx.TestZ(Vector256.LoadUnsafe(ref line, (nuint)p) ^ tailExpected, tailMask)) return 0;
            uint nameIndex0 = (uint)LeanIndex2(wName, 0UL);
            if (nameIndex0 >= namesCount) return 0;
            NameId nameId0 = Unsafe.Add(ref namesBase, (nint)nameIndex0);
            int used0 = (int)p + 9 + indexLength;
            if (idCount < st.BlockEnd)
            {
                Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(st.CurNodes), (nint)((uint)idCount - st.BlockBase))
                    = new Node(ExprKind.Const, BinderInfo.Default, ExprTraits.None, 0, (uint)nameId0.Value, 0, 0);
                _exprs.NoteBulkConstant((uint)nameId0.Value, (uint)idCount);
                return used0;
            }
            AppendConstAtBoundary(idCount, nameId0, 0, default, default);
            return -used0;
        }

        ReadOnlySpan<LevelId> denseLevels = _levelTable.DenseSpan;
        uint levelsCount = (uint)denseLevels.Length;
        ref LevelId levelsBase = ref MemoryMarshal.GetReference(denseLevels);

        nint nl0 = BitOperations.TrailingZeroCount(nonDigits >> ((int)p - 17));
        if ((uint)(nl0 - 1) > 7u || (nextByte == (byte)'0' && nl0 != 1)) return 0;
        p += nl0;
        ulong wL0 = Unsafe.ReadUnaligned<ulong>(ref Unsafe.Add(ref line, p - 8)) & Unsafe.Add(ref masksBase, nl0 - 1);
        byte delim0 = Unsafe.Add(ref line, p);
        if (delim0 == (byte)']')
        {
            p++;
            if (!Avx.TestZ(Vector256.LoadUnsafe(ref line, (nuint)p) ^ tailExpected, tailMask)) return 0;
            ulong nameAndL0 = LeanIndex2(wName, wL0);
            uint nameIndex1 = (uint)nameAndL0;
            uint li0 = (uint)(nameAndL0 >> 32);
            if (nameIndex1 >= namesCount || li0 >= levelsCount) return 0;
            NameId nameId1 = Unsafe.Add(ref namesBase, (nint)nameIndex1);
            LevelId lv0 = Unsafe.Add(ref levelsBase, (nint)li0);
            int used1 = (int)p + 9 + indexLength;
            if (idCount < st.BlockEnd)
            {
                ref readonly ExprArena.BulkLevelEntry list = ref _exprs.BulkConstLevels1(lv0);
                Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(st.CurNodes), (nint)((uint)idCount - st.BlockBase))
                    = new Node(ExprKind.Const, BinderInfo.Default, list.Flags, 0, (uint)nameId1.Value, list.Id, 0);
                _exprs.NoteBulkConstant((uint)nameId1.Value, (uint)idCount);
                return used1;
            }
            AppendConstAtBoundary(idCount, nameId1, 1, lv0, default);
            return -used1;
        }
        if (delim0 != (byte)',') return 0;
        p++;

        nint nl1 = BitOperations.TrailingZeroCount(nonDigits >> ((int)p - 17));
        if ((uint)(nl1 - 1) > 7u || (Unsafe.Add(ref line, p) == (byte)'0' && nl1 != 1)) return 0;
        p += nl1;
        ulong wL1 = Unsafe.ReadUnaligned<ulong>(ref Unsafe.Add(ref line, p - 8)) & Unsafe.Add(ref masksBase, nl1 - 1);
        IndexTriple tri = LeanIndex3(wName, wL0, wL1);
        if (tri.A >= namesCount || tri.B >= levelsCount || tri.C >= levelsCount) return 0;
        NameId nameId = Unsafe.Add(ref namesBase, (nint)tri.A);
        LevelId firstLv = Unsafe.Add(ref levelsBase, (nint)tri.B);
        LevelId secondLv = Unsafe.Add(ref levelsBase, (nint)tri.C);

        byte delim1 = Unsafe.Add(ref line, p);
        if (delim1 == (byte)']')
        {
            p++;
            if (!Avx.TestZ(Vector256.LoadUnsafe(ref line, (nuint)p) ^ tailExpected, tailMask)) return 0;
            int used2 = (int)p + 9 + indexLength;
            if (idCount < st.BlockEnd)
            {
                ref readonly ExprArena.BulkLevelEntry list = ref _exprs.BulkConstLevels2(firstLv, secondLv);
                Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(st.CurNodes), (nint)((uint)idCount - st.BlockBase))
                    = new Node(ExprKind.Const, BinderInfo.Default, list.Flags, 0, (uint)nameId.Value, list.Id, 0);
                _exprs.NoteBulkConstant((uint)nameId.Value, (uint)idCount);
                return used2;
            }
            AppendConstAtBoundary(idCount, nameId, 2, firstLv, secondLv);
            return -used2;
        }
        if (delim1 != (byte)',') return 0;
        return ConsumeConstLineMany(ref line, idCount, nameId, firstLv, secondLv, (int)p + 1, in tailExpected, in tailMask, indexLength, ref st);
    }

    // Kept out of the reading of a line so that its stack space is not cleared for every one.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private void AppendConstAtBoundary(int idCount, NameId name, int levels, LevelId first, LevelId second)
    {
        _exprs.CommitBulk(idCount);
        FlushRun(idCount);
        ReadOnlySpan<LevelId> list = [first, second];
        _exprs.AppendConstBulk(name, list[..levels]);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private int ConsumeConstLineMany(
        ref byte line, int idCount, NameId nameId, LevelId lv0, LevelId lv1, int p,
        in Vector256<byte> tailExpected, in Vector256<byte> tailMask, int indexLength,
        ref RunBulkState st)
    {
        Unsafe.SkipInit(out LevelBuf16 lvlStorage);
        Span<LevelId> lvls = lvlStorage;
        lvls[0] = lv0;
        lvls[1] = lv1;
        ulong nonDigits = NonDigitsUnsafe(ref Unsafe.Add(ref line, 17));
        int lvlCount = 2;
        ref ulong masksBase = ref MemoryMarshal.GetReference(DigitMasks);
        ReadOnlySpan<LevelId> denseLevels = _levelTable.DenseSpan;
        uint levelsCount = (uint)denseLevels.Length;
        ref LevelId levelsBase = ref MemoryMarshal.GetReference(denseLevels);
        while (true)
        {
            if (lvlCount == 16) return 0;
            LevelId lv;
            int rel = p - 17;
            if (rel <= 39)
            {
                nint nl = BitOperations.TrailingZeroCount(nonDigits >> rel);
                if ((uint)(nl - 1) > 7u || (Unsafe.Add(ref line, p) == (byte)'0' && nl != 1)) return 0;
                p += (int)nl;
                ulong wL = Unsafe.ReadUnaligned<ulong>(ref Unsafe.Add(ref line, p - 8)) & Unsafe.Add(ref masksBase, nl - 1);
                uint li = (uint)LeanIndex2(wL, 0UL);
                if (li >= levelsCount) return 0;
                lv = Unsafe.Add(ref levelsBase, (nint)li);
            }
            else
            {
                if (!TryParsePlainIntAt(MemoryMarshal.CreateReadOnlySpan(ref line, 128), ref p, out int li) || !_levelTable.TryGet(li, out lv)) return 0;
            }
            lvls[lvlCount++] = lv;
            if (p >= 96) return 0;
            if (Unsafe.Add(ref line, p) != (byte)',') break;
            p++;
        }
        if (Unsafe.Add(ref line, p) != (byte)']') return 0;
        p++;

        if (indexLength <= 7)
        {
            if (p + 16 > 128 || !Sse41.TestZ(Vector128.LoadUnsafe(ref line, (nuint)p) ^ tailExpected.GetLower(), tailMask.GetLower())) return 0;
        }
        else if (p + 32 > 128 || !Avx.TestZ(Vector256.LoadUnsafe(ref line, (nuint)p) ^ tailExpected, tailMask)) return 0;

        int used = p + 9 + indexLength;
        if (idCount < st.BlockEnd)
        {
            uint listId = _exprs.BulkConstLevels(lvls[..lvlCount], out ExprTraits flags);
            st.CurNodes[(uint)idCount - st.BlockBase] = new Node(ExprKind.Const, BinderInfo.Default, flags, 0, (uint)nameId.Value, listId, 0);
            _exprs.NoteBulkConstant((uint)nameId.Value, (uint)idCount);
            return used;
        }

        _exprs.CommitBulk(idCount);
        FlushRun(idCount);
        _exprs.AppendConstBulk(nameId, lvls[..lvlCount]);
        return -used;
    }

    /// <summary>
    /// The arena's own method for an application the lean one declined, a block boundary or
    /// wide loose-variable support. The lines entered so far in the run are counted first, as
    /// an error at this line would find them counted.
    /// </summary>
    [MethodImpl(MethodImplOptions.NoInlining)]
    private void AppendAppSlow(int idCount, uint fn, uint arg)
    {
        FlushRun(idCount);
        _exprs.AppendAppBulk(new ExprId(fn), new ExprId(arg));
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private void AppendBinderSlow(int idCount, ExprKind tag, BinderInfo binder, NameId name, uint type, uint body)
    {
        FlushRun(idCount);
        _exprs.AppendBinderBulk(tag, binder, name, new ExprId(type), new ExprId(body));
    }

    /// <summary>
    /// Counts the lines of a run that have been entered since the last time they were counted:
    /// those from the index <see cref="_exprIdentityCount"/> up to <paramref name="idCount"/>.
    /// </summary>
    private void FlushRun(int idCount)
    {
        int entered = idCount - _exprIdentityCount;
        _exprIdentityCount = idCount;
        _line += entered;
        PlainRecords += entered;
    }

    // The trailing `},"ie":<id>}\n` vector, mask and last-digit increment for the next record
    // of a run, and the count they describe; minus one when there is none.
    private int _runCount = -1;
    private Vector256<byte> _runTailExpected;
    private Vector256<byte> _runTailMask;
    private Vector256<byte> _runTailWide;
    private Vector256<byte> _runTailStep;
    private Vector256<byte> _runTailCarry10;
    private Vector256<byte> _runTailCarry100;
    private Vector256<byte> _runTailCarry1000;
    private int _runLength;

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static int DecimalLength(int value)
    {
        int length = 1;
        for (uint rest = (uint)value; rest >= 10; rest /= 10) length++;
        return length;
    }
#endif

    // Little-endian 8-byte constants for `{"app":{"arg":` (14 bytes).
    private const ulong AppPrefixLo = 0x227B3A2270706122UL; // `"app":{"` at bytes 1..8
    private const ulong AppPrefixHi = 0x3A22677261227B3AUL; // `:{"arg":` at bytes 6..13

    /// <summary>
    /// Single-pass in-place scanner for canonical <c>app</c>, <c>forallE</c>, <c>lam</c>, and
    /// <c>const</c> lines directly from <paramref name="buf"/> without a prior newline scan.
    /// Returns false with zero side effects on any non-canonical line, forward reference, or
    /// boundary condition so the caller falls through to the general line splitter and parser.
    /// </summary>
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private bool TryConsumePlainLineInPlace(byte[] buf, ref int pos, int end, int maxLineBytes)
    {
        int start = pos;
        ReadOnlySpan<byte> span = buf.AsSpan(start, end - start);
        switch (span[2])
        {
            case (byte)'a':
            {
                if (!TryScanApp(span, out int arg, out int fn, out int ie, out int lineLen)
                    || lineLen > maxLineBytes) return false;

                int idCount = _exprIdentityCount;
                if (_exprIdentityLocked || ie != idCount || (uint)fn >= (uint)idCount || (uint)arg >= (uint)idCount)
                    return false;

                ExprId made = _exprs.AppendAppBulk(new ExprId((uint)fn), new ExprId((uint)arg));
                if (made.Value != (uint)idCount) DefineExprSlow(ie, made);
                else _exprIdentityCount = idCount + 1;

                _line++;
                PlainRecords++;
                pos = start + lineLen + 1;
                return true;
            }

            case (byte)'f':
                return TryConsumePlainForallInPlace(span, ref pos, start, maxLineBytes);

            case (byte)'i' when span[3] == (byte)'e':
                return TryConsumePlainIeInPlace(span, ref pos, start, maxLineBytes);

            case (byte)'i' when span[3] == (byte)'n':
                return TryConsumePlainNameInPlace(span, ref pos, start, maxLineBytes);

            case (byte)'c':
                return TryConsumePlainConstInPlace(span, ref pos, start, maxLineBytes);

            case (byte)'b':
                return TryConsumePlainBVarInPlace(span, ref pos, start, maxLineBytes);

#if DIESIS_V5
            case (byte)'t':
            case (byte)'d':
                return TryConsumePlainDeclInPlace(span, ref pos, start, maxLineBytes);
#endif

            default:
                return false;
        }
    }

#if DIESIS_V5
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static bool TryParsePlainIntRef(ref byte s, int len, ref int pos, out int value)
    {
        int i = pos;
        if (i >= len) { value = 0; return false; }
        uint d = (uint)(Unsafe.Add(ref s, i) - (byte)'0');
        if (d > 9u) { value = 0; return false; }
        if (d == 0u)
        {
            if (i + 1 < len && (uint)(Unsafe.Add(ref s, i + 1) - (byte)'0') <= 9u)
            {
                value = 0;
                return false;
            }
            pos = i + 1;
            value = 0;
            return true;
        }

        ulong acc = d;
        i++;
        while (i < len)
        {
            uint next = (uint)(Unsafe.Add(ref s, i) - (byte)'0');
            if (next > 9u) break;
            acc = acc * 10u + next;
            if (acc > int.MaxValue) { value = 0; return false; }
            i++;
        }
        pos = i;
        value = (int)acc;
        return true;
    }

    // The parameters written as Text up to and including the bracket after them. An index names
    // the same name for the whole file, so the same text always stands for the same list.
    private struct ParameterText
    {
        internal Vector256<byte> Text;
        internal NameId[]? Names;
    }

    private readonly ParameterText[] _parameterTexts = new ParameterText[1024];

    /// <summary>
    /// A theorem or a definition in the exporter's own layout, naming only itself in its list,
    /// whose level parameters were written alike before. Anything else is left, with nothing
    /// changed, to <see cref="TryConsumePlainDeclInPlace"/>, which also adds to that memo.
    /// </summary>
    [MethodImpl(MethodImplOptions.NoInlining)]
    private bool TryConsumeDecl(byte[] buf, ref int pos, int end, int maxLineBytes)
    {
        // The longest line taken: 15 + 8 + 41 + 17 + 32 + 9 + 8 + 24 + 8 + 9 + 8 + 3 bytes.
        if (end - pos < 256 || !Avx2.IsSupported)
            return TryConsumePlainDeclInPlace(buf.AsSpan(pos, end - pos), ref pos, pos, maxLineBytes);

        ref byte line = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(buf), pos);
        ref ParameterText known = ref Unsafe.NullRef<ParameterText>();
        ulong kind = Unsafe.ReadUnaligned<ulong>(ref line);
        bool theorem = kind == 0x7B3A226D6874227BUL; // {"thm":{
        if ((!theorem && kind != 0x7B3A22666564227BUL) // {"def":{
            || Unsafe.ReadUnaligned<ulong>(ref Unsafe.Add(ref line, 7)) != 0x5B3A226C6C61227BUL) // {"all":[
            goto general;

        ref byte at = ref Unsafe.Add(ref line, 15);
        if (!TakeDigits(ref at, out ulong all, out int bits)) goto general;
        at = ref Unsafe.Add(ref at, (nint)((uint)bits >> 3));
        if (at != (byte)']') goto general;
        at = ref Unsafe.Add(ref at, 1);

        ReducibilityHint hint = ReducibilityHint.Opaque;
        if (!theorem)
        {
            if (Unsafe.ReadUnaligned<ulong>(ref at) != 0x2273746E6968222CUL // ,"hints"
                || Unsafe.Add(ref at, 8) != (byte)':')
                goto general;
            at = ref Unsafe.Add(ref at, 9);
            ulong word = Unsafe.ReadUnaligned<ulong>(ref at);
            if (word == 0x616C75676572227BUL) // {"regula
            {
                if (Unsafe.ReadUnaligned<uint>(ref Unsafe.Add(ref at, 7)) != 0x3A227261u // ar":
                    || !TakeDigits(ref Unsafe.Add(ref at, 11), out ulong height, out bits))
                    goto general;
                at = ref Unsafe.Add(ref at, 11 + (nint)((uint)bits >> 3));
                if (at != (byte)'}') goto general;
                at = ref Unsafe.Add(ref at, 1);
                hint = ReducibilityHint.Regular(DigitsValue(height));
            }
            else
            {
                if (word == 0x2276657262626122UL) hint = ReducibilityHint.Abbrev; // "abbrev"
                else if (word != 0x2265757161706F22UL) goto general; // "opaque"
                at = ref Unsafe.Add(ref at, 8);
            }
        }

        if (Unsafe.ReadUnaligned<ulong>(ref at) != 0x506C6576656C222CUL // ,"levelP
            || Unsafe.ReadUnaligned<ulong>(ref Unsafe.Add(ref at, 8)) != 0x5B3A22736D617261UL) // arams":[
            goto general;
        at = ref Unsafe.Add(ref at, 16);
        Vector256<byte> text = Vector256.LoadUnsafe(ref at);
        uint brackets = Vector256.Equals(text, Vector256.Create((byte)']')).ExtractMostSignificantBits();
        if (brackets == 0) goto general;
        // The bytes up to the first bracket, and that one.
        uint wanted = brackets ^ (brackets - 1);
        int length = BitOperations.TrailingZeroCount(brackets);
        ulong lead = Unsafe.ReadUnaligned<ulong>(ref at);
        if (length < 8) lead &= (1UL << (length << 3)) - 1;
        known = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(_parameterTexts),
            (nint)(BitOperations.Crc32C((uint)length, lead) & 1023u));
        NameId[]? parameters = known.Names;
        if (parameters is null || (wanted & ~Vector256.Equals(text, known.Text).ExtractMostSignificantBits()) != 0)
            goto learn;

        at = ref Unsafe.Add(ref at, (nint)(uint)length + 1);
        if (Unsafe.ReadUnaligned<ulong>(ref at) != NameSep) goto general;
        at = ref Unsafe.Add(ref at, 8);
        if (!TakeDigits(ref at, out ulong name, out bits) || name != all) goto general;
        at = ref Unsafe.Add(ref at, (nint)((uint)bits >> 3));
        if (!theorem)
        {
            if (Unsafe.ReadUnaligned<ulong>(ref at) != 0x797465666173222CUL // ,"safety
                || Unsafe.ReadUnaligned<ulong>(ref Unsafe.Add(ref at, 8)) != 0x2265666173223A22UL) // ":"safe"
                goto general;
            at = ref Unsafe.Add(ref at, 16);
        }
        if (Unsafe.ReadUnaligned<ulong>(ref at) != TypeSep) goto general;
        at = ref Unsafe.Add(ref at, 8);
        if (!TakeDigits(ref at, out ulong type, out bits)) goto general;
        at = ref Unsafe.Add(ref at, (nint)((uint)bits >> 3));
        if (Unsafe.ReadUnaligned<ulong>(ref at) != 0x2265756C6176222CUL // ,"value"
            || Unsafe.Add(ref at, 8) != (byte)':')
            goto general;
        at = ref Unsafe.Add(ref at, 9);
        if (!TakeDigits(ref at, out ulong value, out bits)) goto general;
        at = ref Unsafe.Add(ref at, (nint)((uint)bits >> 3));
        if ((Unsafe.ReadUnaligned<uint>(ref at) << 8) != 0x0A7D7D00u) goto general; // }}\n

        int used = (int)Unsafe.ByteOffset(ref line, ref at) + 3;
        IndexTriple ids = LeanIndex3(name, type, value);
        uint idCount = (uint)_exprIdentityCount;
        if (used - 1 > maxLineBytes || _exprIdentityLocked || ids.B >= idCount || ids.C >= idCount
            || !_nameTable.TryGet((int)ids.A, out NameId id))
            goto general;

        _decls.Add(theorem
            ? new ExportedTheorem(id, parameters, new ExprId(ids.B), new ExprId(ids.C))
            : new ExportedDefinition(id, parameters, new ExprId(ids.B), new ExprId(ids.C), hint, DefinitionSafety.Safe));
        _line++;
        PlainRecords++;
        pos += used;
        return true;

        learn:
        if (!TryConsumePlainDeclInPlace(buf.AsSpan(pos, end - pos), ref pos, pos, maxLineBytes)) return false;
        known.Names = _decls[^1].LevelParams;
        known.Text = text;
        return true;

        general:
        return TryConsumePlainDeclInPlace(buf.AsSpan(pos, end - pos), ref pos, pos, maxLineBytes);
    }

    private bool TryConsumePlainDeclInPlace(ReadOnlySpan<byte> span, ref int pos, int start, int maxLineBytes)
    {
        int len = span.Length;
        if (len < 64) return false;
        ref byte s = ref MemoryMarshal.GetReference(span);
        bool theorem = Unsafe.Add(ref s, 2) == (byte)'t';
        // `{"thm":{"all":[` or `{"def":{"all":[` (15 bytes).
        ulong w0 = Unsafe.ReadUnaligned<ulong>(ref s);
        ulong w1 = Unsafe.ReadUnaligned<ulong>(ref Unsafe.Add(ref s, 7));
        if (w1 != 0x5B3A226C6C61227BUL) return false; // `{"all":[`
        if (theorem)
        {
            if (w0 != 0x7B3A226D6874227BUL) return false; // `{"thm":{`
        }
        else
        {
            if (w0 != 0x7B3A22666564227BUL) return false; // `{"def":{`
        }

        int p = 15;
        if (!TryParsePlainIntRef(ref s, len, ref p, out int member)) return false;
        if (p >= len || Unsafe.Add(ref s, p) != (byte)']') return false;
        p++;

        ReducibilityHint hint = ReducibilityHint.Opaque;
        if (!theorem)
        {
            if (p + 20 >= len) return false;
            // `,"hints":` (9 bytes) = `,"hints"` (8) + `:` (1)
            if (Unsafe.ReadUnaligned<ulong>(ref Unsafe.Add(ref s, p)) != 0x2273746E6968222CUL
                || Unsafe.Add(ref s, p + 8) != (byte)':')
                return false;
            p += 9;
            byte hc = Unsafe.Add(ref s, p);
            if (hc == (byte)'"')
            {
                ulong hw = Unsafe.ReadUnaligned<ulong>(ref Unsafe.Add(ref s, p));
                if (hw == 0x2276657262626122UL) // `"abbrev"`
                {
                    hint = ReducibilityHint.Abbrev;
                    p += 8;
                }
                else if (hw == 0x2265757161706F22UL) // `"opaque"`
                {
                    hint = ReducibilityHint.Opaque;
                    p += 8;
                }
                else
                {
                    return false;
                }
            }
            else if (hc == (byte)'{')
            {
                // `{"regular":` (11 bytes)
                if (Unsafe.ReadUnaligned<ulong>(ref Unsafe.Add(ref s, p)) != 0x616C75676572227BUL
                    || (Unsafe.ReadUnaligned<uint>(ref Unsafe.Add(ref s, p + 7)) & 0xFFFFFFFFu) != 0x3A227261u)
                    return false;
                p += 11;
                if (!TryParsePlainIntRef(ref s, len, ref p, out int height) || p >= len || Unsafe.Add(ref s, p) != (byte)'}')
                    return false;
                p++;
                hint = ReducibilityHint.Regular((uint)height);
            }
            else
            {
                return false;
            }
        }

        // `,"levelParams":[` (16 bytes)
        if (p + 16 >= len
            || Unsafe.ReadUnaligned<ulong>(ref Unsafe.Add(ref s, p)) != 0x506C6576656C222CUL
            || Unsafe.ReadUnaligned<ulong>(ref Unsafe.Add(ref s, p + 8)) != 0x5B3A22736D617261UL)
            return false;
        p += 16;

        ReadOnlySpan<NameId> denseNames = _nameTable.DenseSpan;
        uint namesCount = (uint)denseNames.Length;
        ref NameId namesBase = ref MemoryMarshal.GetReference(denseNames);

        Unsafe.SkipInit(out Inline16<NameId> lpBufFrame);
        Span<NameId> lpBuf = lpBufFrame;
        int lpCount = 0;
        if (p < len && Unsafe.Add(ref s, p) != (byte)']')
        {
            while (true)
            {
                if (lpCount == 16 || !TryParsePlainIntRef(ref s, len, ref p, out int lpIdx) || p >= len)
                    return false;
                NameId lpId;
                if ((uint)lpIdx < namesCount) lpId = Unsafe.Add(ref namesBase, (nint)(uint)lpIdx);
                else if (!_nameTable.TryGet(lpIdx, out lpId)) return false;
                lpBuf[lpCount++] = lpId;
                if (Unsafe.Add(ref s, p) != (byte)',') break;
                p++;
            }
        }

        // `],"name":` (9 bytes)
        if (p + 10 >= len
            || Unsafe.Add(ref s, p) != (byte)']'
            || Unsafe.ReadUnaligned<ulong>(ref Unsafe.Add(ref s, p + 1)) != NameSep)
            return false;
        p += 9;
        if (!TryParsePlainIntRef(ref s, len, ref p, out int nameIdx)) return false;

        if (theorem)
        {
            // `,"type":` (8 bytes)
            if (p + 9 >= len || Unsafe.ReadUnaligned<ulong>(ref Unsafe.Add(ref s, p)) != TypeSep)
                return false;
            p += 8;
        }
        else
        {
            // `,"safety":"safe","type":` (24 bytes)
            if (p + 25 >= len
                || Unsafe.ReadUnaligned<ulong>(ref Unsafe.Add(ref s, p)) != 0x797465666173222CUL
                || Unsafe.ReadUnaligned<ulong>(ref Unsafe.Add(ref s, p + 8)) != 0x2265666173223A22UL
                || Unsafe.ReadUnaligned<ulong>(ref Unsafe.Add(ref s, p + 16)) != TypeSep)
                return false;
            p += 24;
        }
        if (!TryParsePlainIntRef(ref s, len, ref p, out int typeIdx)) return false;

        // `,"value":` (9 bytes)
        if (p + 10 >= len
            || Unsafe.ReadUnaligned<ulong>(ref Unsafe.Add(ref s, p)) != 0x2265756C6176222CUL
            || Unsafe.Add(ref s, p + 8) != (byte)':')
            return false;
        p += 9;
        if (!TryParsePlainIntRef(ref s, len, ref p, out int valueIdx)) return false;

        if (p + 2 >= len || Unsafe.Add(ref s, p) != (byte)'}'
            || Unsafe.Add(ref s, p + 1) != (byte)'}' || Unsafe.Add(ref s, p + 2) != (byte)'\n')
            return false;
        if (p + 2 > maxLineBytes) return false;

        int idCount = _exprIdentityCount;
        if (_exprIdentityLocked
            || (uint)typeIdx >= (uint)idCount
            || (uint)valueIdx >= (uint)idCount)
            return false;
        NameId memberId;
        if ((uint)member < namesCount) memberId = Unsafe.Add(ref namesBase, (nint)(uint)member);
        else if (!_nameTable.TryGet(member, out memberId)) return false;
        NameId nameId;
        if ((uint)nameIdx < namesCount) nameId = Unsafe.Add(ref namesBase, (nint)(uint)nameIdx);
        else if (!_nameTable.TryGet(nameIdx, out nameId)) return false;

        NameId[] all = [memberId];
        NameId[] parameters = lpCount == 0 ? [] : lpBuf[..lpCount].ToArray();
        ExprId t = new((uint)typeIdx);
        ExprId v = new((uint)valueIdx);
        _decls.Add(theorem
            ? new ExportedTheorem(nameId, parameters, t, v, all)
            : new ExportedDefinition(nameId, parameters, t, v, hint, DefinitionSafety.Safe, all));
        _line++;
        PlainRecords++;
        pos = start + p + 3;
        return true;
    }
#endif

    private bool TryConsumePlainForallInPlace(ReadOnlySpan<byte> span, ref int pos, int start, int maxLineBytes)
    {
        if (!span.StartsWith("{\"forallE\":{\"binderInfo\":\""u8)) return false;
        int p = "{\"forallE\":{\"binderInfo\":\"".Length;
        if (!TryParseBinderPayloadInPlace(span, ref p, out BinderInfo binder, out int body, out int name, out int type))
            return false;
        if (p + 6 >= span.Length
            || span[p] != (byte)',' || span[p + 1] != (byte)'"' || span[p + 2] != (byte)'i'
            || span[p + 3] != (byte)'e' || span[p + 4] != (byte)'"' || span[p + 5] != (byte)':')
            return false;
        p += 6;
        if (!TryParsePlainIntAt(span, ref p, out int ie)) return false;
        if (p + 1 >= span.Length || span[p] != (byte)'}' || span[p + 1] != (byte)'\n') return false;
        if (p + 1 > maxLineBytes) return false;

        int idCount = _exprIdentityCount;
        if (_exprIdentityLocked || ie != idCount
            || (uint)type >= (uint)idCount || (uint)body >= (uint)idCount
            || !_nameTable.TryGet(name, out NameId nameId))
            return false;

        ExprId made = _exprs.AppendBinderBulk(ExprKind.ForallE, binder, nameId, new ExprId((uint)type), new ExprId((uint)body));
        if (made.Value != (uint)idCount) DefineExprSlow(ie, made);
        else _exprIdentityCount = idCount + 1;

        _line++;
        PlainRecords++;
        pos = start + p + 2;
        return true;
    }

    private bool TryConsumePlainIeInPlace(ReadOnlySpan<byte> span, ref int pos, int start, int maxLineBytes)
    {
        if (!span.StartsWith("{\"ie\":"u8)) return false;
        int p = "{\"ie\":".Length;
        if (!TryParsePlainIntAt(span, ref p, out int ie)) return false;
        if (p + 4 >= span.Length || span[p] != (byte)',' || span[p + 1] != (byte)'"') return false;

        switch (span[p + 2])
        {
            case (byte)'l' when span[p..].StartsWith(",\"lam\":{\"binderInfo\":\""u8):
            {
                p += ",\"lam\":{\"binderInfo\":\"".Length;
                if (!TryParseBinderPayloadInPlace(span, ref p, out BinderInfo binder, out int body, out int name, out int type))
                    return false;
                if (p + 1 >= span.Length || span[p] != (byte)'}' || span[p + 1] != (byte)'\n') return false;
                if (p + 1 > maxLineBytes) return false;

                int idCount = _exprIdentityCount;
                if (_exprIdentityLocked || ie != idCount
                    || (uint)type >= (uint)idCount || (uint)body >= (uint)idCount
                    || !_nameTable.TryGet(name, out NameId nameId))
                    return false;

                ExprId made = _exprs.AppendBinderBulk(ExprKind.Lam, binder, nameId, new ExprId((uint)type), new ExprId((uint)body));
                if (made.Value != (uint)idCount) DefineExprSlow(ie, made);
                else _exprIdentityCount = idCount + 1;

                _line++;
                PlainRecords++;
                pos = start + p + 2;
                return true;
            }

            case (byte)'s' when span[p..].StartsWith(",\"sort\":"u8):
            {
                p += ",\"sort\":".Length;
                if (!TryParsePlainIntAt(span, ref p, out int lvlIdx)) return false;
                if (p + 1 >= span.Length || span[p] != (byte)'}' || span[p + 1] != (byte)'\n') return false;
                if (p + 1 > maxLineBytes) return false;

                int idCount = _exprIdentityCount;
                if (_exprIdentityLocked || ie != idCount || !_levelTable.TryGet(lvlIdx, out LevelId lvlId))
                    return false;

                ExprId made = _exprs.Sort(lvlId);
                if (made.Value != (uint)idCount) DefineExprSlow(ie, made);
                else _exprIdentityCount = idCount + 1;

                _line++;
                pos = start + p + 2;
                return true;
            }

            case (byte)'p' when span[p..].StartsWith(",\"proj\":{\"idx\":"u8):
            {
                p += ",\"proj\":{\"idx\":".Length;
                if (!TryParsePlainIntAt(span, ref p, out int idx)) return false;
                if (p + 10 >= span.Length || !span[p..].StartsWith(",\"struct\":"u8)) return false;
                p += 10;
                if (!TryParsePlainIntAt(span, ref p, out int structExpr)) return false;
                if (p + 12 >= span.Length || !span[p..].StartsWith(",\"typeName\":"u8)) return false;
                p += 12;
                if (!TryParsePlainIntAt(span, ref p, out int typeNameIdx)) return false;
                if (p + 2 >= span.Length || span[p] != (byte)'}' || span[p + 1] != (byte)'}' || span[p + 2] != (byte)'\n')
                    return false;
                if (p + 2 > maxLineBytes) return false;

                int idCount = _exprIdentityCount;
                if (_exprIdentityLocked || ie != idCount
                    || (uint)structExpr >= (uint)idCount
                    || !_nameTable.TryGet(typeNameIdx, out NameId typeName))
                    return false;

                ExprId made = _exprs.Proj(typeName, (uint)idx, new ExprId((uint)structExpr));
                if (made.Value != (uint)idCount) DefineExprSlow(ie, made);
                else _exprIdentityCount = idCount + 1;

                _line++;
                pos = start + p + 3;
                return true;
            }

            default:
                return false;
        }
    }

    // Lean keeps the range of a term's loose variables in 20 bits and ends with an error when it does
    // not fit, whether the term is used or not. No other record can make the range larger than the
    // variables below it do.
    private const int MaxBoundVariable = (1 << 20) - 2;

    private bool TryConsumePlainBVarInPlace(ReadOnlySpan<byte> span, ref int pos, int start, int maxLineBytes)
    {
        if (!span.StartsWith("{\"bvar\":"u8)) return false;
        int p = "{\"bvar\":".Length;
        if (!TryParsePlainIntAt(span, ref p, out int bvar) || bvar > MaxBoundVariable) return false;
        if (p + 6 >= span.Length || !span[p..].StartsWith(",\"ie\":"u8)) return false;
        p += 6;
        if (!TryParsePlainIntAt(span, ref p, out int ie)) return false;
        if (p + 1 >= span.Length || span[p] != (byte)'}' || span[p + 1] != (byte)'\n') return false;
        if (p + 1 > maxLineBytes) return false;

        int idCount = _exprIdentityCount;
        if (_exprIdentityLocked || ie != idCount) return false;

        ExprId made = _exprs.BVar((uint)bvar);
        if (made.Value != (uint)idCount) DefineExprSlow(ie, made);
        else _exprIdentityCount = idCount + 1;

        _line++;
        pos = start + p + 2;
        return true;
    }

#if DIESIS_V5
    private const ulong NameStrText = 0x223A22727473222CUL;
    private const ulong NameNumPreSep = 0x003A22657270222CUL;
    private const ulong NameNumPreSepMask = 0x00FFFFFFFFFFFFFFUL;
    private const uint NameEnd = 0x0A7D7D22u;

    private int _nameRunCount = -1;
    private NameHeadState _nameHead;

    // `{"in":N,"str":{"pre":` for the next index N, at most 28 bytes. Under Num it is, with
    // the same bytes up to the kind, `{"in":N,"num":{"i":`.
    private struct NameHeadState
    {
        internal Vector256<byte> Expected, Mask, Num, NumMask, Step;
        // The carry into the tens and into the hundreds, when the step has been added already.
        internal Vector256<byte> Tens, Hundreds;
        internal int Length;
    }

    // The sixteen bytes after `"str":{"pre":`: a number of one to eight digits, then `,"str":"`.
    // A byte x is valid iff (byte)(x - Lower) <= Range, as in AppLayout. Digits selects the
    // number from the eight bytes that end with its last digit.
    [StructLayout(LayoutKind.Sequential, Size = 64)]
    private struct NamePrefix
    {
        internal Vector128<byte> Lower;
        internal Vector128<byte> Range;
        internal Vector128<byte> Digits;
    }

    // By the place of the first byte below '0', 0 to 15, or by 32 when there is none.
    private static NamePrefix[] MakeNamePrefixes()
    {
        var table = new NamePrefix[33];
        Span<byte> lower = stackalloc byte[16];
        Span<byte> range = stackalloc byte[16];
        for (int digits = 0; digits <= 32; digits++)
        {
            range.Clear();
            if (digits is 0 or > 8)
            {
                // Not a prefix. Below sixteen one byte is below '0', so not all can be 'x', and
                // from sixteen on none is, so none can be zero.
                lower.Fill(digits < 16 ? (byte)'x' : (byte)0);
            }
            else
            {
                lower.Clear();
                range.Fill(255);
                range.Slice(0, digits + 8).Clear();
                lower[..digits].Fill((byte)'0');
                range[..digits].Fill(9);
                if (digits > 1)
                {
                    lower[0]++;
                    range[0]--;
                }
                ",\"str\":\""u8.CopyTo(lower[digits..]);
            }
            table[digits] = new NamePrefix
            {
                Lower = Vector128.Create((ReadOnlySpan<byte>)lower),
                Range = Vector128.Create((ReadOnlySpan<byte>)range),
                Digits = Vector128.CreateScalar(DigitMasks[Math.Clamp(digits, 1, 8) - 1]).AsByte(),
            };
        }
        return table;
    }

    // The bytes after `"num":{"i":`: a number of one to ten digits and a prefix of one to eight,
    // with what is between and after them. Digits has the last eight of each.
    [StructLayout(LayoutKind.Sequential, Size = 128)]
    private struct NameNumber
    {
        internal Vector256<byte> Lower;
        internal Vector256<byte> Range;
        internal Vector128<byte> Digits;
        internal nint NumberEnd;
        internal nint PrefixEnd;
    }

    // Indexed by the place of the first byte above '9' and by how far after the colon the next
    // one is, each 0 to 32. Every entry is a real layout, so a wrong place selects one that the
    // bytes then do not match.
    private static readonly NameNumber[] NameNumbers = MakeNameNumbers();

    // Behind them in the same array, so that one pointer reaches both, are the prefixes.
    private const int NamePrefixesAt = 32 + 32 * 16 + 1;

    private static NameNumber[] MakeNameNumbers()
    {
        var table = new NameNumber[NamePrefixesAt + 17];
        Span<byte> lower = stackalloc byte[32];
        Span<byte> range = stackalloc byte[32];
        for (int number = 1; number <= 10; number++)
        {
            for (int prefix = 1; prefix <= 8; prefix++)
            {
                int second = number + 7;
                int end = second + prefix;
                lower.Clear();
                range.Clear();
                Number(lower, range, 0, number);
                ",\"pre\":"u8.CopyTo(lower[number..]);
                Number(lower, range, second, prefix);
                "}}\n"u8.CopyTo(lower[end..]);
                range[(end + 3)..].Fill(255);
                var layout = new NameNumber
                {
                    Lower = Vector256.Create((ReadOnlySpan<byte>)lower),
                    Range = Vector256.Create((ReadOnlySpan<byte>)range),
                    Digits = Vector128.Create(DigitMasks[Math.Min(number, 8) - 1], DigitMasks[prefix - 1]).AsByte(),
                    NumberEnd = number,
                    PrefixEnd = end,
                };
                if (number == 1 && prefix == 1) Array.Fill(table, layout);
                table[(number + 2) + prefix * 16] = layout;
            }
        }
        MakeNamePrefixes().CopyTo(MemoryMarshal.Cast<NameNumber, NamePrefix>(table.AsSpan(NamePrefixesAt)));
        return table;

        static void Number(Span<byte> lower, Span<byte> range, int start, int width)
        {
            lower.Slice(start, width).Fill((byte)'0');
            range.Slice(start, width).Fill(9);
            if (width > 1)
            {
                lower[start]++;
                range[start]--;
            }
        }
    }

    // One line whose component is a number, from the number on. The bytes used, or zero for a
    // line left to the general reader.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private int NumberName(ref byte line, nint from, NameId[] items, int count, out NameId name)
    {
        name = default;
        ref byte at = ref Unsafe.Add(ref line, from);
        if (!TakeDigits(ref at, out ulong numDigits, out int numBits)) return 0;
        at = ref Unsafe.Add(ref at, (nint)((uint)numBits >> 3));
        long num = DigitsValue(numDigits);
        if (numBits == 64 && (uint)(at - (byte)'0') <= 9u)
        {
            // Nine to sixteen digits. The second word may start with a zero.
            TakeDigits(ref at, out ulong lowDigits, out int lowBits);
            int low = lowBits >> 3;
            num = num * PowersOfTen[low] + DigitsValue(lowDigits);
            at = ref Unsafe.Add(ref at, (nint)(uint)low);
        }
        if (((Unsafe.ReadUnaligned<ulong>(ref at) ^ NameNumPreSep) & NameNumPreSepMask) != 0) return 0;
        at = ref Unsafe.Add(ref at, 7);
        if (!TakeDigits(ref at, out ulong preDigits, out int preBits)) return 0;
        at = ref Unsafe.Add(ref at, (nint)((uint)preBits >> 3));
        if ((Unsafe.ReadUnaligned<uint>(ref at) << 8) != 0x0A7D7D00u) return 0; // }}\n
        uint before = DigitsValue(preDigits);
        if (before >= (uint)count) return 0;
        name = _names.InternPlainNum(items[before], num);
        return (int)Unsafe.ByteOffset(ref line, ref at) + 3;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private static void MakeNameHead(int value, out NameHeadState head)
    {
        Span<byte> expected = stackalloc byte[32];
        Span<byte> mask = stackalloc byte[32];
        Span<byte> num = stackalloc byte[32];
        Span<byte> numMask = stackalloc byte[32];
        Span<byte> step = stackalloc byte[32];
        Span<byte> carry = stackalloc byte[32];
        Span<byte> carry100 = stackalloc byte[32];
        carry100.Clear();
        expected.Clear();
        mask.Clear();
        num.Clear();
        numMask.Clear();
        step.Clear();
        carry.Clear();

        "{\"in\":"u8.CopyTo(expected);
        int len = DecimalLength(value);
        uint rest = (uint)value;
        for (int i = len - 1; i >= 0; i--)
        {
            expected[6 + i] = (byte)('0' + rest % 10);
            rest /= 10;
        }
        ",\""u8.CopyTo(expected[(6 + len)..]);
        int kind = 8 + len;
        "str\":{\"pre\":"u8.CopyTo(expected[kind..]);
        "num\":{\"i\":"u8.CopyTo(num[kind..]);
        mask[..(kind + 12)].Fill(0xFF);
        numMask[..(kind + 10)].Fill(0xFF);
        for (int i = kind; i < kind + 12; i++) num[i] ^= expected[i];
        step[5 + len] = 1;
        if (len >= 2)
        {
            carry[4 + len] = 1;
            carry[5 + len] = unchecked((byte)-10);
        }
        if (len >= 3)
        {
            carry100[3 + len] = 1;
            carry100[4 + len] = unchecked((byte)-9);
            carry100[5 + len] = unchecked((byte)-10);
        }

        head = new NameHeadState
        {
            Expected = Vector256.Create((ReadOnlySpan<byte>)expected),
            Mask = Vector256.Create((ReadOnlySpan<byte>)mask),
            Num = Vector256.Create((ReadOnlySpan<byte>)num),
            NumMask = Vector256.Create((ReadOnlySpan<byte>)numMask),
            Step = Vector256.Create((ReadOnlySpan<byte>)step),
            Tens = Vector256.Create((ReadOnlySpan<byte>)carry),
            Hundreds = Vector256.Create((ReadOnlySpan<byte>)carry100),
            Length = len,
        };
    }

    /// <summary>
    /// The decimal digits at <paramref name="at"/>, at most eight, as byte values at the top of
    /// the word with zeros below: <paramref name="bits"/> is eight times their number. False when
    /// there is none, or a zero before another digit. A ninth digit is left for the caller, who
    /// compares the bytes after the last digit taken.
    /// </summary>
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static bool TakeDigits(ref byte at, out ulong digits, out int bits)
    {
        // The first byte that is no digit leaves a bit in its high nibble. The sum can carry
        // into the next byte only from such a byte, so the lowest bit found is exact.
        ulong values = Unsafe.ReadUnaligned<ulong>(ref at) ^ 0x3030303030303030UL;
        bits = BitOperations.TrailingZeroCount((values | (values + 0x0606060606060606UL)) & 0xF0F0F0F0F0F0F0F0UL) & 0x78;
        digits = values << (64 - bits);
        return bits != 0 && ((byte)values != 0 || bits == 8);
    }

    /// <summary>The number whose digits <see cref="TakeDigits"/> found.</summary>
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static uint DigitsValue(ulong digits)
    {
        Vector128<short> pairs = Ssse3.MultiplyAddAdjacent(
            Vector128.CreateScalar(digits).AsByte(), Vector128.Create((sbyte)10, 1, 10, 1, 10, 1, 10, 1, 10, 1, 10, 1, 10, 1, 10, 1));
        ulong quads = Sse2.MultiplyAddAdjacent(pairs, Vector128.Create((short)100, 1, 100, 1, 100, 1, 100, 1))
            .AsUInt64().ToScalar();
        return (uint)quads * 10_000u + (uint)(quads >> 32);
    }

    private static ReadOnlySpan<uint> PowersOfTen =>
        [1, 10, 100, 1_000, 10_000, 100_000, 1_000_000, 10_000_000, 100_000_000];

    /// <summary>
    /// How many bytes from <paramref name="start"/> are printable ASCII that a name's string
    /// needs no escape for: neither a quote nor a backslash. Negative when the run is not
    /// followed by a byte within the first 128 of the span, which the caller then leaves to the
    /// scalar reader.
    /// </summary>
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static int PlainTextLength(ReadOnlySpan<byte> span, int start)
    {
        if (!Vector256.IsHardwareAccelerated) return -1;
        for (int i = start; i + 32 <= span.Length && i + 32 <= 128; i += 32)
        {
            Vector256<byte> v = Vector256.Create(span.Slice(i, 32));
            // Printable ASCII is 0x20..0x7E; +0x60 maps it to 0x80..0xDE (-128..-34 as sbyte).
            Vector256<byte> bad = Vector256.GreaterThan(
                (v + Vector256.Create((byte)0x60)).AsSByte(), Vector256.Create((sbyte)-34)).AsByte()
                | Vector256.Equals(v, Vector256.Create((byte)'"'))
                | Vector256.Equals(v, Vector256.Create((byte)'\\'));
            uint bits = bad.ExtractMostSignificantBits();
            if (bits != 0) return i + BitOperations.TrailingZeroCount(bits) - start;
        }

        return -1;
    }

    /// <summary>
    /// Enters consecutive canonical string and numeric name records beginning at
    /// <paramref name="pos"/> and returns the position after the last. Stops without side
    /// effects on any non-canonical, long (&gt;= 128 bytes), non-ASCII, escaped, or
    /// non-sequential line so the scalar/general reader handles it identically.
    /// </summary>
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static int PlainTextLengthUnsafe(ref byte line, int start)
    {
        Vector256<byte> add60 = Vector256.Create((byte)0x60);
        Vector256<sbyte> neg34 = Vector256.Create((sbyte)-34);
        Vector256<byte> quote = Vector256.Create((byte)'"');
        Vector256<byte> slash = Vector256.Create((byte)'\\');
        if (start + 32 <= 128)
        {
            Vector256<byte> v0 = Vector256.LoadUnsafe(ref line, (nuint)start);
            uint bits0 = (Vector256.GreaterThan((v0 + add60).AsSByte(), neg34).AsByte()
                | Vector256.Equals(v0, quote)
                | Vector256.Equals(v0, slash)).ExtractMostSignificantBits();
            if (bits0 != 0) return BitOperations.TrailingZeroCount(bits0);
        }
        for (int i = start + 32; i + 32 <= 128; i += 32)
        {
            Vector256<byte> v = Vector256.LoadUnsafe(ref line, (nuint)i);
            uint bits = (Vector256.GreaterThan((v + add60).AsSByte(), neg34).AsByte()
                | Vector256.Equals(v, quote)
                | Vector256.Equals(v, slash)).ExtractMostSignificantBits();
            if (bits != 0) return i + BitOperations.TrailingZeroCount(bits) - start;
        }
        return -1;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private int ConsumeNameRun(byte[] buf, int pos, int end, int maxLineBytes)
    {
        if (!Avx2.IsSupported || !Bmi2.X64.IsSupported || maxLineBytes < 128) return pos;
        IndexTable<NameId> table = _nameTable;
        int first = table.DenseCount;
        if (!table.IsSequentialNext(first)) return pos;

        ref NameHeadState head = ref _nameHead;
        if (_nameRunCount != first)
        {
            if (DecimalLength(first) > 8) return pos;
            MakeNameHead(first, out head);
        }

        NameTable names = _names;
        // The expected head moves with each line, and is kept for the next call only at the end.
        _nameRunCount = -1;
        int count = first;
        bool kept = true;
        ref byte start = ref MemoryMarshal.GetArrayDataReference(buf);
        ref byte line = ref Unsafe.Add(ref start, pos);
        ref NameNumber layouts = ref MemoryMarshal.GetArrayDataReference(NameNumbers);

        while (true)
        {
            // No line entered here is as long as 128 bytes, and nothing is read further than that.
            // So this many lines all start at or before the last place where one may start.
            nint bytes = end - 128 - Unsafe.ByteOffset(ref start, ref line);
            if (bytes < 0) break;
            int stop = Math.Min(count - (int)((uint)count % 10) + 10, count + (int)(bytes >> 7) + 1);
            NameId[] items = table.DenseItems(count);
            bool left = false;
            if (Math.Min(names.RoomForNames(out NameTable.Entry[] entries, out int[] slots, out uint mask, out byte[] slab, out int slabPos, out int next),
                items.Length - count) < 10)
            {
                left = true;
            }
            else
            {
                // There is no call in this loop, so nothing it uses leaves its register.
                ref NameId known = ref MemoryMarshal.GetArrayDataReference(items);
                ref NameTable.Entry entry = ref Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(entries), (nint)(uint)next);
                Vector256<byte> expected = head.Expected;
                nint kindAt = 8 + head.Length;
                long origin = names.SlabOrigin;
                do
                {
                    Vector256<byte> difference = Vector256.LoadUnsafe(ref line) ^ expected;
                    uint hash;
                    ref byte after = ref line;
                    if (Avx.TestZ(difference, head.Mask))
                    {
                        ref byte at = ref Unsafe.Add(ref line, kindAt + 12);
                        Vector128<byte> fields = Vector128.LoadUnsafe(ref at);
                        nint digits = (nint)(uint)BitOperations.TrailingZeroCount(
                            Vector128.GreaterThan(Vector128.Create((sbyte)'0'), fields.AsSByte()).ExtractMostSignificantBits());
                        ref NamePrefix layout = ref Unsafe.Add(ref Unsafe.As<NameNumber, NamePrefix>(ref Unsafe.Add(ref layouts, NamePrefixesAt)), digits);
                        Vector128<byte> errors = Sse2.SubtractSaturate(fields - layout.Lower, layout.Range);
                        if (!Sse41.TestZ(errors, errors)) { left = true; break; }

                        Vector128<short> pairs = Ssse3.MultiplyAddAdjacent(
                            Vector128.CreateScalar(Unsafe.ReadUnaligned<ulong>(ref Unsafe.Add(ref at, digits - 8))).AsByte() & layout.Digits,
                            Vector128.Create((sbyte)10, 1, 10, 1, 10, 1, 10, 1, 10, 1, 10, 1, 10, 1, 10, 1));
                        ulong quads = Sse2.MultiplyAddAdjacent(pairs, Vector128.Create((short)100, 1, 100, 1, 100, 1, 100, 1))
                            .AsUInt64().ToScalar();
                        uint before = (uint)quads * 10_000u + (uint)(quads >> 32);
                        if (before >= (uint)count) { left = true; break; }
                        uint prefix = (uint)Unsafe.Add(ref known, (nint)before).Value;

                        // Printable ASCII is 0x20 to 0x7E, which 0x60 more takes to -128 to -34.
                        at = ref Unsafe.Add(ref at, digits + 8);
                        Vector256<byte> text = Vector256.LoadUnsafe(ref at);
                        uint special = (Vector256.GreaterThan((text + Vector256.Create((byte)0x60)).AsSByte(), Vector256.Create((sbyte)-34)).AsByte()
                            | Vector256.Equals(text, Vector256.Create((byte)'"'))
                            | Vector256.Equals(text, Vector256.Create((byte)'\\'))).ExtractMostSignificantBits();
                        if (special == 0) { left = true; break; }
                        nint length = (nint)(uint)BitOperations.TrailingZeroCount(special);
                        after = ref Unsafe.Add(ref at, length);
                        if (Unsafe.ReadUnaligned<uint>(ref after) != NameEnd) { left = true; break; }

                        // As NameTable.ByteHash does.
                        hash = unchecked(prefix * 0x9E3779B1u + (uint)length);
                        ulong word;
                        if (length < 8)
                        {
                            word = Bmi2.X64.ZeroHighBits(Unsafe.ReadUnaligned<ulong>(ref at), (ulong)length << 3);
                        }
                        else
                        {
                            for (nint i = 8; i < length; i += 8)
                                hash = BitOperations.Crc32C(hash, Unsafe.ReadUnaligned<ulong>(ref Unsafe.Add(ref at, i - 8)));
                            word = Unsafe.ReadUnaligned<ulong>(ref Unsafe.Subtract(ref after, 8));
                        }
                        hash = BitOperations.Crc32C(hash, word);
                        text.StoreUnsafe(ref MemoryMarshal.GetArrayDataReference(slab), (nuint)(uint)slabPos);
                        entry = new NameTable.Entry(new NameId((int)prefix), hash, (int)length, origin | (uint)slabPos);
                        after = ref Unsafe.Add(ref after, 4);
                    }
                    else if (Avx.TestZ(difference ^ head.Num, head.NumMask))
                    {
                        // The number, `,"pre":`, the prefix and `}}` with the end of the line are at
                        // most 28 bytes. The first byte above '9' is the p, two past the number, and the
                        // first one after the colon is the brace after the prefix.
                        ref byte at = ref Unsafe.Add(ref line, kindAt + 10);
                        Vector256<byte> fields = Vector256.LoadUnsafe(ref at);
                        uint above = Vector256.GreaterThan(fields.AsSByte(), Vector256.Create((sbyte)'9')).ExtractMostSignificantBits();
                        int letter = BitOperations.TrailingZeroCount(above);
                        int brace = BitOperations.TrailingZeroCount(above >> (letter + 5));
                        // The shift counts modulo 32, so both places are 0 to 32 whatever the bytes are.
                        ref NameNumber layout = ref Unsafe.Add(ref layouts, (nint)(uint)(letter + brace * 16));
                        Vector256<byte> errors = Avx2.SubtractSaturate(fields - layout.Lower, layout.Range);
                        if (!Avx.TestZ(errors, errors)) { left = true; break; }
                        nint used = layout.PrefixEnd, numberEnd = layout.NumberEnd;
                        Vector128<byte> digits = Vector128.Create(
                            Unsafe.ReadUnaligned<ulong>(ref Unsafe.Add(ref at, numberEnd - 8)),
                            Unsafe.ReadUnaligned<ulong>(ref Unsafe.Add(ref at, used - 8))).AsByte() & layout.Digits;
                        Vector128<short> pairs = Ssse3.MultiplyAddAdjacent(digits, Vector128.Create((sbyte)10, 1, 10, 1, 10, 1, 10, 1, 10, 1, 10, 1, 10, 1, 10, 1));
                        Vector128<int> quads = Sse2.MultiplyAddAdjacent(pairs, Vector128.Create((short)100, 1, 100, 1, 100, 1, 100, 1));
                        Vector128<int> scaled = Sse41.MultiplyLow(quads, Vector128.Create(10_000, 1, 10_000, 1));
                        Vector128<uint> both = Ssse3.HorizontalAdd(scaled, scaled).AsUInt32();
                        uint before = both.GetElement(1);
                        if (before >= (uint)count) { left = true; break; }
                        ulong number = both.ToScalar();
                        if (numberEnd > 8)
                        {
                            // One or two digits before the last eight.
                            uint lead = at - (uint)'0';
                            if (numberEnd == 10) lead = lead * 10 + (Unsafe.Add(ref at, 1) - (uint)'0');
                            number += lead * 100_000_000UL;
                        }
                        uint prefix = (uint)Unsafe.Add(ref known, (nint)before).Value;
                        // As InternPlainNum does.
                        hash = BitOperations.Crc32C(unchecked(prefix * 0x9E3779B1u), number);
                        entry = new NameTable.Entry(new NameId((int)prefix), hash, -1, (long)number);
                        after = ref Unsafe.Add(ref at, used + 3);
                    }
                    else
                    {
                        break;
                    }

                    // The free slot for the hash. An entry with the same hash may be this very name:
                    // nothing counts what was written so far, and the line is read in the other way.
                    nint bucket = (nint)(hash & mask);
                    int other;
                    while ((other = Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(slots), bucket)) != 0)
                    {
                        if (Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(entries), (nint)(uint)other).Hash == hash) { left = true; break; }
                        bucket = (nint)(((uint)bucket + 1u) & mask);
                    }
                    if (left) break;
                    Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(slots), bucket) = next;
                    Unsafe.Add(ref known, (nint)(uint)count) = new NameId(next);
                    // A number's length is minus one.
                    slabPos += Math.Max(entry.StrLen, 0);
                    entry = ref Unsafe.Add(ref entry, 1);
                    line = ref after;
                    next++;
                    count++;
                    expected += head.Step;
                }
                while (count != stop);
                head.Expected = expected;
                names.EnteredNames(next, slabPos);
                table.SetDenseCount(count);
            }

            if (count != stop)
            {
                if (!left) break;
                int used = SlowName(ref line, 8 + head.Length, items, count, out NameId name);
                if (used == 0) break;
                Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(items), (nint)(uint)count) = name;
                table.SetDenseCount(++count);
                line = ref Unsafe.Add(ref line, used);
                head.Expected += head.Step;
            }

            if ((uint)count % 10 != 0) continue;
            if ((uint)count % 100 != 0 && head.Length >= 2) head.Expected += head.Tens;
            else if ((uint)count % 1000 != 0 && head.Length >= 3) head.Expected += head.Hundreds;
            else if (DecimalLength(count) <= 8) MakeNameHead(count, out head);
            else
            {
                // Nothing is kept: the next call starts again from the count.
                kept = false;
                break;
            }
        }

        if (kept) _nameRunCount = count;
        _line += count - first;
        PlainRecords += count - first;
        return (int)Unsafe.ByteOffset(ref start, ref line);
    }

    // One line for which the loop has no room, or that has a long string, a longer number, or the
    // hash of an earlier name: the bytes used, or zero with nothing changed for any other line.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private int SlowName(ref byte line, nint kindAt, NameId[] items, int count, out NameId name)
    {
        name = default;
        Vector256<byte> difference = Vector256.LoadUnsafe(ref line) ^ _nameHead.Expected;
        if (!Avx.TestZ(difference, _nameHead.Mask))
            return Avx.TestZ(difference ^ _nameHead.Num, _nameHead.NumMask) ? NumberName(ref line, kindAt + 10, items, count, out name) : 0;

        ref byte at = ref Unsafe.Add(ref line, kindAt + 12);
        if (!TakeDigits(ref at, out ulong digits, out int bits)) return 0;
        at = ref Unsafe.Add(ref at, (nint)((uint)bits >> 3));
        if (Unsafe.ReadUnaligned<ulong>(ref at) != 0x223A22727473222CUL) return 0; // ,"str":"
        uint before = DigitsValue(digits);
        if (before >= (uint)count) return 0;
        at = ref Unsafe.Add(ref at, 8);
        return LongName(ref line, (int)Unsafe.ByteOffset(ref line, ref at), items[before], out name);
    }

    // A string of any length, in a line shorter than 128: the length of the line, or zero.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private int LongName(ref byte line, int textAt, NameId prefix, out NameId name)
    {
        name = default;
        int length = PlainTextLengthUnsafe(ref line, textAt);
        if (length < 0) return 0;
        int end = textAt + length;
        if (end + 4 > 128 || Unsafe.ReadUnaligned<uint>(ref Unsafe.Add(ref line, end)) != NameEnd) return 0;
        name = _names.StrUtf8Unchecked(prefix, MemoryMarshal.CreateReadOnlySpan(ref Unsafe.Add(ref line, textAt), length));
        return end + 4;
    }
#endif

    private bool TryConsumePlainNameInPlace(ReadOnlySpan<byte> span, ref int pos, int start, int maxLineBytes)
    {
        if (!span.StartsWith("{\"in\":"u8)) return false;
        int p = "{\"in\":".Length;
        if (!TryParsePlainIntAt(span, ref p, out int index)) return false;
        if (!_nameTable.IsSequentialNext(index)) return false;

        if (span[p..].StartsWith(",\"str\":{\"pre\":"u8))
        {
            p += ",\"str\":{\"pre\":".Length;
            if (!TryParsePlainIntAt(span, ref p, out int pre)) return false;
            if (p + 8 >= span.Length || !span[p..].StartsWith(",\"str\":\""u8)) return false;
            p += 8;
            int strStart = p;
            while (p < span.Length && span[p] is >= 0x20 and < 0x7F and not (byte)'"' and not (byte)'\\')
                p++;
            if (p + 3 >= span.Length || span[p] != (byte)'"' || span[p + 1] != (byte)'}'
                || span[p + 2] != (byte)'}' || span[p + 3] != (byte)'\n')
                return false;
            if (p + 3 > maxLineBytes) return false;
            if (!_nameTable.TryGet(pre, out NameId prefix)) return false;

#if DIESIS_V5
            _nameTable.Define(index, _names.StrUtf8(prefix, span.Slice(strStart, p - strStart)));
#else
            string text = Encoding.ASCII.GetString(span.Slice(strStart, p - strStart));
            _nameTable.Define(index, _names.Str(prefix, text));
#endif
            _line++;
            PlainRecords++;
            pos = start + p + 4;
            return true;
        }

        if (span[p..].StartsWith(",\"num\":{\"i\":"u8))
        {
            p += ",\"num\":{\"i\":".Length;
            if (!TryParsePlainLong(span[p..], out long num, out int consumed)) return false;
            p += consumed;
            if (p + 7 >= span.Length || !span[p..].StartsWith(",\"pre\":"u8)) return false;
            p += 7;
            if (!TryParsePlainIntAt(span, ref p, out int pre)) return false;
            if (p + 2 >= span.Length || span[p] != (byte)'}' || span[p + 1] != (byte)'}' || span[p + 2] != (byte)'\n')
                return false;
            if (p + 2 > maxLineBytes) return false;
            if (!_nameTable.TryGet(pre, out NameId prefix)) return false;

            _nameTable.Define(index, _names.Num(prefix, num));
            _line++;
            PlainRecords++;
            pos = start + p + 3;
            return true;
        }

        return false;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static bool TryParseBinderPayloadInPlace(
        ReadOnlySpan<byte> span, ref int p,
        out BinderInfo binder, out int body, out int name, out int type)
    {
        binder = default; body = 0; name = 0; type = 0;
        if (p + 15 >= span.Length) return false;
        switch (span[p])
        {
            case (byte)'d' when span[p..].StartsWith("default\",\"body\":"u8):
                binder = BinderInfo.Default; p += "default\",\"body\":".Length; break;
            case (byte)'i' when span[p..].StartsWith("implicit\",\"body\":"u8):
                binder = BinderInfo.Implicit; p += "implicit\",\"body\":".Length; break;
            case (byte)'i' when span[p..].StartsWith("instImplicit\",\"body\":"u8):
                binder = BinderInfo.InstImplicit; p += "instImplicit\",\"body\":".Length; break;
            case (byte)'s' when span[p..].StartsWith("strictImplicit\",\"body\":"u8):
                binder = BinderInfo.StrictImplicit; p += "strictImplicit\",\"body\":".Length; break;
            default:
                return false;
        }
        if (!TryParsePlainIntAt(span, ref p, out body)) return false;
        if (p + 8 >= span.Length || !span[p..].StartsWith(",\"name\":"u8)) return false;
        p += 8;
        if (!TryParsePlainIntAt(span, ref p, out name)) return false;
        if (p + 8 >= span.Length || !span[p..].StartsWith(",\"type\":"u8)) return false;
        p += 8;
        if (!TryParsePlainIntAt(span, ref p, out type)) return false;
        if (p >= span.Length || span[p] != (byte)'}') return false;
        p++;
        return true;
    }

    private bool TryConsumePlainConstInPlace(ReadOnlySpan<byte> span, ref int pos, int start, int maxLineBytes)
    {
        if (!span.StartsWith("{\"const\":{\"name\":"u8)) return false;
        int p = "{\"const\":{\"name\":".Length;
        if (!TryParsePlainIntAt(span, ref p, out int nameIdx)) return false;
        if (p + 7 >= span.Length || !span[p..].StartsWith(",\"us\":["u8)) return false;
        p += 7;

        Unsafe.SkipInit(out Inline16<LevelId> lvlBufFrame);
        Span<LevelId> lvlBuf = lvlBufFrame;
        int lvlCount = 0;
        if (span[p] != (byte)']')
        {
            while (true)
            {
                if (lvlCount == 16 || !TryParsePlainIntAt(span, ref p, out int lvlIdx)
                    || !_levelTable.TryGet(lvlIdx, out LevelId lvlId) || p >= span.Length)
                    return false;
                lvlBuf[lvlCount++] = lvlId;
                if (span[p] != (byte)',') break;
                p++;
            }
        }
        if (p + 8 >= span.Length || !span[p..].StartsWith("]},\"ie\":"u8)) return false;
        p += 8;
        if (!TryParsePlainIntAt(span, ref p, out int ie)) return false;
        if (p + 1 >= span.Length || span[p] != (byte)'}' || span[p + 1] != (byte)'\n') return false;
        if (p + 1 > maxLineBytes) return false;

        int idCount = _exprIdentityCount;
        if (_exprIdentityLocked || ie != idCount || !_nameTable.TryGet(nameIdx, out NameId nameId))
            return false;

        ExprId made = _exprs.AppendConstBulk(nameId, lvlCount == 0 ? ReadOnlySpan<LevelId>.Empty : lvlBuf[..lvlCount]);
        if (made.Value != (uint)idCount) DefineExprSlow(ie, made);
        else _exprIdentityCount = idCount + 1;

        _line++;
        PlainRecords++;
        pos = start + p + 2;
        return true;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private bool TryConsumePlainAppFast(ReadOnlySpan<byte> line)
    {
        // Minimum valid plain app: `{"app":{"arg":0,"fn":0},"ie":0}` (31 bytes).
        if (line.Length < 31 || line[0] != (byte)'{') return false;
        if (BinaryPrimitives.ReadUInt64LittleEndian(line.Slice(1, 8)) != AppPrefixLo) return false;
        if (BinaryPrimitives.ReadUInt64LittleEndian(line.Slice(6, 8)) != AppPrefixHi) return false;

        int p = 14;
        if (!TryParsePlainIntAt(line, ref p, out int arg)) return false;

        // `,"fn":` (6 bytes)
        if (p + 6 >= line.Length
            || line[p] != (byte)',' || line[p + 1] != (byte)'"' || line[p + 2] != (byte)'f'
            || line[p + 3] != (byte)'n' || line[p + 4] != (byte)'"' || line[p + 5] != (byte)':')
            return false;
        p += 6;
        if (!TryParsePlainIntAt(line, ref p, out int fn)) return false;

        // `},"ie":` (7 bytes)
        if (p + 7 >= line.Length
            || line[p] != (byte)'}' || line[p + 1] != (byte)',' || line[p + 2] != (byte)'"'
            || line[p + 3] != (byte)'i' || line[p + 4] != (byte)'e' || line[p + 5] != (byte)'"'
            || line[p + 6] != (byte)':')
            return false;
        p += 7;
        if (!TryParsePlainIntAt(line, ref p, out int ie)) return false;
        if (p != line.Length - 1 || line[p] != (byte)'}') return false;

        int idCount = _exprIdentityCount;
        if (_exprIdentityLocked || ie != idCount || (uint)fn >= (uint)idCount || (uint)arg >= (uint)idCount)
            return false;

        ExprId made = _exprs.AppendAppBulk(new ExprId((uint)fn), new ExprId((uint)arg));
        if (made.Value != (uint)idCount)
        {
            DefineExprSlow(ie, made);
        }
        else
        {
            _exprIdentityCount = idCount + 1;
        }
        PlainRecords++;
        return true;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static bool TryParsePlainIntAt(ReadOnlySpan<byte> line, ref int pos, out int value)
    {
        int len = line.Length;
        int i = pos;
        if (i >= len) { value = 0; return false; }
        uint d0 = (uint)(line[i] - (byte)'0');
        if (d0 > 9u) { value = 0; return false; }
        i++;
        if (d0 == 0u)
        {
            if (i < len && (uint)(line[i] - (byte)'0') <= 9u) { value = 0; return false; }
            pos = i;
            value = 0;
            return true;
        }

        uint acc = d0;
        while (i < len)
        {
            uint d = (uint)(line[i] - (byte)'0');
            if (d > 9u) break;
            if (acc > 214748364u || (acc == 214748364u && d > 7u)) { value = 0; return false; }
            acc = acc * 10u + d;
            i++;
        }
        pos = i;
        value = (int)acc;
        return true;
    }

    private sealed class RawChunk
    {
        public long ChunkId;
        public byte[]? Buffer;
        public int Length;
        public bool IsEof;
        public int LineLimitLength;
        public ExceptionDispatchInfo? Failure;
    }

    private sealed class DecodedChunk
    {
        public long ChunkId;
        public bool IsEof;
        public int Count;
        public int[] Lengths = new int[8192];
        public PlainRecord[] Records = new PlainRecord[8192];
        public object?[] Payloads = new object?[8192];
        public readonly List<int> Levels = new(4096);
        public int LineLimitLength;
        public ExceptionDispatchInfo? Failure;

        public void EnsureCapacity(int needed)
        {
            if (needed <= Lengths.Length) return;
            int next = Lengths.Length * 2;
            while (next < needed) next *= 2;
            Array.Resize(ref Lengths, next);
            Array.Resize(ref Records, next);
            Array.Resize(ref Payloads, next);
        }

        public void Clear()
        {
            Array.Clear(Payloads, 0, Count);
            Count = 0;
            Levels.Clear();
            IsEof = false;
            LineLimitLength = 0;
            Failure = null;
        }
    }

    /// <summary>
    /// Reads the stream in raw byte chunks split at newline boundaries, decodes lines in parallel
    /// across <paramref name="workers"/> threads using <see cref="TryReadPlain"/>, and enters the
    /// decoded batches into the tables in strict chunk/file order on the calling thread.
    /// </summary>
    private void ReadDecodedParallel(Stream stream, int workers, ref ReadProgress progress)
    {
        int workerCount = Math.Max(2, workers);
        int maxInFlight = workerCount + 2;

        using var stop = new CancellationTokenSource();
        using var inFlight = new SemaphoreSlim(maxInFlight, maxInFlight);
        using var rawQueue = new System.Collections.Concurrent.BlockingCollection<RawChunk>();
        var emptyDecoded = new System.Collections.Concurrent.ConcurrentBag<DecodedChunk>();

        var readyLock = new object();
        var ready = new Dictionary<long, DecodedChunk>(maxInFlight);
        bool workersDone = false;
        int activeWorkers = workerCount;

        bool plain = _options.ReadPlainRecords;
        int maxLineBytes = _options.MaxLineBytes;
        CancellationToken stopping = stop.Token;

        int readChunkBytes = Math.Min(EffectiveReadChunkBytes(), 256 << 10);
        var readerThread = new Thread(() => ReadRawChunks(stream, maxLineBytes, readChunkBytes, inFlight, rawQueue, stopping))
        {
            IsBackground = true,
            Name = "diesis-chunk-read",
        };

        var workerThreads = new Thread[workerCount];
        for (int w = 0; w < workerCount; w++)
        {
            workerThreads[w] = new Thread(() =>
            {
                try
                {
                    DecodeChunkWorker(maxLineBytes, plain, rawQueue, emptyDecoded, readyLock, ready, stopping);
                }
                finally
                {
                    lock (readyLock)
                    {
                        if (--activeWorkers == 0)
                        {
                            workersDone = true;
                            Monitor.PulseAll(readyLock);
                        }
                    }
                }
            })
            {
                IsBackground = true,
                Name = $"diesis-decode-{w}",
            };
        }

        readerThread.Start();
        for (int w = 0; w < workerCount; w++) workerThreads[w].Start();

        try
        {
            long nextChunkId = 0;
            while (true)
            {
                DecodedChunk chunk;
                lock (readyLock)
                {
                    while (!ready.Remove(nextChunkId, out chunk!))
                    {
                        if (workersDone) return;
                        Monitor.Wait(readyLock);
                    }
                }
                nextChunkId++;

                try
                {
                    bool skipBeforeLine = _options.ResourceBudget is null && progress.NextEstimate == int.MaxValue;
                    PlainRecord[] records = chunk.Records;
                    int[] lengths = chunk.Lengths;
                    object?[] payloads = chunk.Payloads;
                    List<int> chunkLevels = chunk.Levels;
                    int chunkCount = chunk.Count;
                    for (int i = 0; i < chunkCount; i++)
                    {
                        _line++;
                        int length = lengths[i];
                        if (length == 0) { BlankLine(); continue; }
                        if (!skipBeforeLine) BeforeLine(length, ref progress);

                        ref readonly PlainRecord rec = ref records[i];
                        if (rec.Kind == PlainKind.App)
                        {
                            int idCount = _exprIdentityCount;
                            if (!_exprIdentityLocked && rec.Index == idCount
                                && (uint)rec.A < (uint)idCount && (uint)rec.B < (uint)idCount)
                            {
                                ExprId made = _exprs.AppendAppBulk(new ExprId((uint)rec.A), new ExprId((uint)rec.B));
                                if (made.Value != (uint)idCount) DefineExprSlow(rec.Index, made);
                                else _exprIdentityCount = idCount + 1;
                                PlainRecords++;
                                continue;
                            }
                            PlainRecords++;
                            ApplyPlain(in rec, chunkLevels, null);
                        }
                        else if (rec.Kind == PlainKind.None)
                        {
                            ParseLine((byte[])payloads[i]!);
                        }
                        else
                        {
                            PlainRecords++;
                            ApplyPlain(in rec, chunkLevels, payloads[i] as string);
                        }
                    }

                    if (chunk.LineLimitLength > 0)
                    {
                        throw new ResourceLimitException(
                            "line-bytes",
                            _line + 1,
                            chunk.LineLimitLength,
                            maxLineBytes,
                            "a single NDJSON record is larger than the configured line limit");
                    }

                    chunk.Failure?.Throw();
                    if (chunk.IsEof) break;
                }
                finally
                {
                    chunk.Clear();
                    emptyDecoded.Add(chunk);
                    inFlight.Release();
                }
            }
        }
        finally
        {
            stop.Cancel();
            lock (readyLock) Monitor.PulseAll(readyLock);
            readerThread.Join();
            for (int w = 0; w < workerCount; w++) workerThreads[w].Join();
            while (rawQueue.TryTake(out RawChunk? leftover))
            {
                if (leftover.Buffer is not null) ArrayPool<byte>.Shared.Return(leftover.Buffer);
            }
        }
    }

    private static void ReadRawChunks(
        Stream stream,
        int maxLineBytes,
        int readChunkBytes,
        SemaphoreSlim inFlight,
        System.Collections.Concurrent.BlockingCollection<RawChunk> rawQueue,
        CancellationToken stopping)
    {
        long chunkId = 0;
        int chunkCap = Math.Min(readChunkBytes, checked(maxLineBytes + 1));
        byte[]? buf = ArrayPool<byte>.Shared.Rent(chunkCap);
        int filled = 0;
        try
        {
            while (!stopping.IsCancellationRequested)
            {
                int read = stream.Read(buf, filled, buf.Length - filled);
                if (read == 0)
                {
                    inFlight.Wait(stopping);
                    if (filled > 0)
                    {
                        byte[] finalBuf = buf;
                        buf = null;
                        rawQueue.Add(new RawChunk { ChunkId = chunkId++, Buffer = finalBuf, Length = filled, IsEof = true }, stopping);
                    }
                    else
                    {
                        rawQueue.Add(new RawChunk { ChunkId = chunkId++, IsEof = true }, stopping);
                    }
                    break;
                }

                filled += read;
                int lastNl = Array.LastIndexOf(buf, (byte)'\n', filled - 1, filled);
                if (lastNl >= 0)
                {
                    inFlight.Wait(stopping);
                    int emitLen = lastNl + 1;
                    int carry = filled - emitLen;

                    // The start of the next line, carried over, is longer than a chunk when
                    // the line before it grew the buffer and this one is long too. The next
                    // buffer holds it and leaves room to read into, by the rule that grows a
                    // buffer a line has filled.
                    int nextCap = carry < chunkCap
                        ? chunkCap
                        : (int)Math.Min((long)carry * 2, (long)maxLineBytes + 1);
                    byte[] nextBuf = ArrayPool<byte>.Shared.Rent(nextCap);
                    if (carry > 0) Buffer.BlockCopy(buf, emitLen, nextBuf, 0, carry);

                    byte[] emitBuf = buf;
                    buf = nextBuf;
                    filled = carry;
                    rawQueue.Add(new RawChunk { ChunkId = chunkId++, Buffer = emitBuf, Length = emitLen }, stopping);
                }
                else if (filled == buf.Length)
                {
                    if (buf.Length > maxLineBytes)
                    {
                        inFlight.Wait(stopping);
                        rawQueue.Add(new RawChunk { ChunkId = chunkId++, LineLimitLength = filled }, stopping);
                        break;
                    }

                    int nextSize = (int)Math.Min((long)buf.Length * 2, (long)maxLineBytes + 1);
                    byte[] bigger = ArrayPool<byte>.Shared.Rent(nextSize);
                    Buffer.BlockCopy(buf, 0, bigger, 0, filled);
                    ArrayPool<byte>.Shared.Return(buf);
                    buf = bigger;
                }
            }
        }
        catch (OperationCanceledException)
        {
        }
        catch (Exception ex)
        {
            try
            {
                inFlight.Wait(stopping);
                rawQueue.Add(new RawChunk { ChunkId = chunkId++, Failure = ExceptionDispatchInfo.Capture(ex) }, stopping);
            }
            catch (OperationCanceledException) { }
        }
        finally
        {
            if (buf is not null) ArrayPool<byte>.Shared.Return(buf);
            rawQueue.CompleteAdding();
        }
    }

    private static void DecodeChunkWorker(
        int maxLineBytes,
        bool plain,
        System.Collections.Concurrent.BlockingCollection<RawChunk> rawQueue,
        System.Collections.Concurrent.ConcurrentBag<DecodedChunk> emptyDecoded,
        object readyLock,
        Dictionary<long, DecodedChunk> ready,
        CancellationToken stopping)
    {
        try
        {
            foreach (RawChunk raw in rawQueue.GetConsumingEnumerable(stopping))
            {
                DecodedChunk decoded = emptyDecoded.TryTake(out DecodedChunk? reused) ? reused : new DecodedChunk();
                try
                {
                    decoded.ChunkId = raw.ChunkId;
                    decoded.IsEof = raw.IsEof;
                    decoded.LineLimitLength = raw.LineLimitLength;
                    decoded.Failure = raw.Failure;

                    if (raw.Buffer is not null && raw.Length > 0)
                    {
                        ReadOnlySpan<byte> data = raw.Buffer.AsSpan(0, raw.Length);
                        int pos = 0;
                        while (pos < data.Length)
                        {
                            // Single-pass fast path for canonical `app` lines (~82% of Mathlib) without IndexOf('\n').
                            if (plain && data.Length - pos >= 64
                                && data[pos] == (byte)'{' && data[pos + 1] == (byte)'"' && data[pos + 2] == (byte)'a')
                            {
                                if (TryScanApp(data[pos..], out int arg, out int fn, out int ie, out int appLength)
                                    && appLength <= maxLineBytes)
                                {
                                    int idxFast = decoded.Count;
                                    if (idxFast >= decoded.Lengths.Length) decoded.EnsureCapacity(idxFast + 1);
                                    decoded.Lengths[idxFast] = appLength;
                                    decoded.Records[idxFast] = new PlainRecord
                                    {
                                        Kind = PlainKind.App,
                                        Index = ie,
                                        A = fn,
                                        B = arg,
                                    };
                                    decoded.Payloads[idxFast] = null;
                                    decoded.Count = idxFast + 1;
                                    pos += appLength + 1;
                                    continue;
                                }
                            }

                            ReadOnlySpan<byte> rem = data[pos..];
                            int nl = rem.IndexOf((byte)'\n');
                            int lineLen;
                            int nextPos;
                            if (nl >= 0)
                            {
                                lineLen = nl;
                                nextPos = pos + nl + 1;
                            }
                            else
                            {
                                lineLen = rem.Length;
                                nextPos = data.Length;
                            }

                            if (lineLen > 0 && data[pos + lineLen - 1] == (byte)'\r')
                                lineLen--;

                            if (lineLen > maxLineBytes)
                            {
                                decoded.LineLimitLength = lineLen;
                                break;
                            }

                            int idx = decoded.Count;
                            if (idx >= decoded.Lengths.Length) decoded.EnsureCapacity(idx + 1);
                            decoded.Lengths[idx] = lineLen;
                            if (lineLen == 0)
                            {
                                decoded.Records[idx] = default;
                                decoded.Payloads[idx] = null;
                            }
                            else
                            {
                                ReadOnlySpan<byte> line = data.Slice(pos, lineLen);
                                if (plain && TryReadPlain(line, decoded.Levels, out decoded.Records[idx]))
                                {
                                    decoded.Payloads[idx] = decoded.Records[idx].Kind == PlainKind.NameStr
                                        ? Encoding.ASCII.GetString(line.Slice(decoded.Records[idx].B, decoded.Records[idx].C))
                                        : null;
                                }
                                else
                                {
                                    decoded.Records[idx] = default;
                                    decoded.Payloads[idx] = line.ToArray();
                                }
                            }

                            decoded.Count = idx + 1;
                            pos = nextPos;
                        }
                    }
                }
                finally
                {
                    if (raw.Buffer is not null) ArrayPool<byte>.Shared.Return(raw.Buffer);
                }

                lock (readyLock)
                {
                    ready[decoded.ChunkId] = decoded;
                    Monitor.PulseAll(readyLock);
                }
            }
        }
        catch (OperationCanceledException)
        {
        }
    }

    /// <summary>
    /// How many terms a file will hold in all, if the rest of it holds them as densely as the
    /// part read so far.
    /// </summary>
    /// <remarks>
    /// Asked each time the term table is about to double. The first sample may cover just
    /// the header and a few thousand terms, so the first reservation uses the geometric mean
    /// of the observed and projected counts. Later reservations use the whole projection
    /// (<see cref="ExprArena.ExpectTerms"/>). An error costs a later doubling or empty slots.
    /// A stream of unknown length uses ordinary doubling throughout.
    /// </remarks>
    internal static long ProjectTerms(long termsSoFar, long bytesSoFar, long bytesInAll)
    {
        if (bytesSoFar <= 0 || bytesInAll <= bytesSoFar) return termsSoFar;
        double projected = (double)termsSoFar * bytesInAll / bytesSoFar;
        return projected >= long.MaxValue ? long.MaxValue : (long)projected;
    }

    // ---- line dispatch ---------------------------------------------------

    /// <summary>A line without a byte, or with a carriage return alone. Lean reads every line as a record.</summary>
    private void BlankLine()
    {
        // Before the header it is the header that is missing, and such a file is left undecided.
        if (_asLean && _metadata is not null)
            throw Error(ExportErrorCode.MalformedJson, "A blank line is not a record.");
    }

    private void ParseLine(ReadOnlySpan<byte> line)
    {
        try
        {
            ParseLineCore(line);
        }
        catch (JsonException ex)
        {
            // Every rejection this reader makes must carry an ExportErrorCode, so that a
            // test can assert which check fired. A raw parser exception
            // escaping would be an untyped hole in that contract.
            throw Error(ExportErrorCode.MalformedJson, ex.Message);
        }
    }

    private void ParseLineCore(ReadOnlySpan<byte> line)
    {
        _plainLevels.Clear();
        if (_options.ReadPlainRecords && TryReadPlain(line, _plainLevels, out PlainRecord plain))
        {
            PlainRecords++;
            ApplyPlain(in plain, _plainLevels,
                plain.Kind == PlainKind.NameStr ? Encoding.ASCII.GetString(line.Slice(plain.B, plain.C)) : null);
            return;
        }

        if (_options.ReadPlainRecords && TryReadPlainDeclaration(line))
        {
            PlainRecords++;
            return;
        }

#if DIESIS_V5
        // The remaining records in the writer's own layout. Not counted in PlainRecords,
        // which measures the six original direct readers.
        if (_options.ReadPlainRecords && TryReadDirectV5(line))
        {
            DirectRecords++;
            return;
        }
#endif

        var r = new Utf8JsonReader(line, isFinalBlock: true, state: FreshState);

        if (!r.Read() || r.TokenType != JsonTokenType.StartObject)
            throw Error(ExportErrorCode.MalformedJson, "Expected a JSON object.");

        // Peek the record's discriminator without committing to property order: scan a copy
        // for the first property that names a record kind.
        RecordKind kind = PeekKind(line, out string discriminator, out bool sawIndex);

        if (kind is not RecordKind.Meta) RequireDistinctKeys(line);

        switch (kind)
        {
            case RecordKind.Meta: ReadMeta(ref r); break;
            case RecordKind.Name: ReadName(ref r); break;
            case RecordKind.Level: ReadLevel(ref r); break;
            case RecordKind.Expr: ReadExpr(ref r); break;
            case RecordKind.Declaration: ReadDeclaration(ref r, discriminator); break;
            default:
                // An index with no payload is a different defect from an unrecognizable
                // record, and saying so is the difference between a usable error and a
                // shrug. The reader tests assert on this distinction.
                throw sawIndex
                    ? Error(ExportErrorCode.MissingProperty,
                        "The record declares a table index but carries no payload.")
                    : Error(ExportErrorCode.UnknownRecordKind,
                        "No known record kind among this object's properties.");
        }

        // A line is one record and nothing else. The JSON reader stops at the brace that closes
        // the record and looks no further unless asked, so without this a second record on the
        // same line would be dropped unread and the file still reported as checked in full.
        // Reading on returns false at the end of the line and throws on anything but white space.
        if (r.CurrentDepth != 0 || r.TokenType != JsonTokenType.EndObject || r.Read())
            throw Error(ExportErrorCode.MalformedJson, "Bytes follow the record on its line.");
    }

    // ---- records in the writer's own layout ------------------------------

    /// <summary>The kinds of record <see cref="TryReadPlain"/> reads.</summary>
    internal enum PlainKind : byte { None, App, Lam, Forall, Const, NameStr, NameNum }

    /// <summary>
    /// A record read from a line that has exactly the layout lean4export writes for its kind:
    /// the numbers the line states, not yet looked up in any table.
    /// </summary>
    /// <remarks>
    /// <c>Index</c> is the table index the record defines. For an application <c>A</c> is the
    /// function and <c>B</c> the argument. For a binder <c>A</c> is the name, <c>B</c> the
    /// type and <c>C</c> the body. For a constant <c>A</c> is the name, and its universe
    /// arguments are the <c>C</c> numbers from position <c>B</c> of the list the reader was
    /// given. For a name <c>A</c> is the prefix; a string component is the <c>C</c> bytes at
    /// offset <c>B</c> of the line, a numeric one is <c>Num</c>.
    /// </remarks>
    internal struct PlainRecord
    {
        public PlainKind Kind;
        public BinderInfo Binder;
        public int Index;
        public int A;
        public int B;
        public int C;
        public long Num;
    }

    private readonly List<int> _plainLevels = [];

    /// <summary>How many lines the direct readers took, for tests of their coverage.</summary>
    internal long PlainRecords { get; private set; }

    /// <summary>How many lines were read, empty ones included.</summary>
    internal long Lines => _line;

    /// <summary>
    /// Reads a line that is, byte for byte, one of the six records that make up almost all of
    /// an export, in the layout the exporter writes: an application, a lambda, a pi, a
    /// constant, and the two kinds of name component. False for every other line, which the
    /// general reader then reads; nothing about the line has been decided.
    /// </summary>
    /// <remarks>
    /// <para>
    /// These are 99 of 100 lines of a library. Each has one payload and one index by
    /// construction, so it needs no scan for the record kind and no JSON reader: on the first
    /// 100,000 declarations of Mathlib the fifth of the lines that are not applications took
    /// nearly half of the reading time through the general reader.
    /// </para>
    /// <para>
    /// A line is taken here only when the general reader would read the same record from it.
    /// Numbers are plain decimal digits with no sign, no leading zero and no fraction, within
    /// the range the general reader accepts. A name's text is taken only when it is printable
    /// ASCII with no quote and no backslash, so that its bytes are its characters. Anything
    /// else, down to a space or a carriage return, makes the line the general reader's. This
    /// method reads no table and changes nothing, so it can run on any thread.
    /// </para>
    /// </remarks>
    internal static bool TryReadPlain(ReadOnlySpan<byte> line, List<int> levels, out PlainRecord record)
    {
        record = default;
        if (line.Length < 4 || line[0] != (byte)'{' || line[1] != (byte)'"') return false;

        switch (line[2])
        {
            case (byte)'a':
            {
                if (line.Length < 31
                    || BinaryPrimitives.ReadUInt64LittleEndian(line.Slice(1, 8)) != AppPrefixLo
                    || BinaryPrimitives.ReadUInt64LittleEndian(line.Slice(6, 8)) != AppPrefixHi)
                    return false;
                int p = 14;
                if (!TryParsePlainIntAt(line, ref p, out record.B)) return false;
                if (p + 6 >= line.Length
                    || line[p] != (byte)',' || line[p + 1] != (byte)'"' || line[p + 2] != (byte)'f'
                    || line[p + 3] != (byte)'n' || line[p + 4] != (byte)'"' || line[p + 5] != (byte)':')
                    return false;
                p += 6;
                if (!TryParsePlainIntAt(line, ref p, out record.A)) return false;
                if (p + 7 >= line.Length
                    || line[p] != (byte)'}' || line[p + 1] != (byte)',' || line[p + 2] != (byte)'"'
                    || line[p + 3] != (byte)'i' || line[p + 4] != (byte)'e' || line[p + 5] != (byte)'"'
                    || line[p + 6] != (byte)':')
                    return false;
                p += 7;
                if (!TryParsePlainIntAt(line, ref p, out record.Index)) return false;
                if (p != line.Length - 1 || line[p] != (byte)'}') return false;
                record.Kind = PlainKind.App;
                return true;
            }

            case (byte)'f':
                if (!TryReadBinder(ref line, "{\"forallE\":{\"binderInfo\":\""u8, ref record)
                    || !TryReadIndex(ref line, ",\"ie\":"u8, out record.Index)
                    || !line.SequenceEqual("}"u8))
                    return false;
                record.Kind = PlainKind.Forall;
                return true;

            case (byte)'c':
            {
                if (!TryReadIndex(ref line, "{\"const\":{\"name\":"u8, out record.A)
                    || !line.StartsWith(",\"us\":["u8))
                    return false;
                line = line[",\"us\":[".Length..];

                int first = levels.Count;
                if (line.Length > 0 && line[0] != (byte)']')
                {
                    while (true)
                    {
                        if (!TryReadIndex(ref line, default, out int level) || line.Length == 0)
                        {
                            levels.RemoveRange(first, levels.Count - first);
                            return false;
                        }

                        levels.Add(level);
                        if (line[0] != (byte)',') break;
                        line = line[1..];
                    }
                }

                if (!TryReadIndex(ref line, "]},\"ie\":"u8, out record.Index) || !line.SequenceEqual("}"u8))
                {
                    levels.RemoveRange(first, levels.Count - first);
                    return false;
                }

                record.B = first;
                record.C = levels.Count - first;
                record.Kind = PlainKind.Const;
                return true;
            }

            case (byte)'i' when line[3] == (byte)'e':
                if (!TryReadIndex(ref line, "{\"ie\":"u8, out record.Index)
                    || !TryReadBinder(ref line, ",\"lam\":{\"binderInfo\":\""u8, ref record)
                    || !line.SequenceEqual("}"u8))
                    return false;
                record.Kind = PlainKind.Lam;
                return true;

            case (byte)'i' when line[3] == (byte)'n':
            {
                int length = line.Length;
                if (!TryReadIndex(ref line, "{\"in\":"u8, out record.Index)) return false;

                if (TryReadIndex(ref line, ",\"str\":{\"pre\":"u8, out record.A))
                {
                    if (!line.StartsWith(",\"str\":\""u8)) return false;
                    line = line[",\"str\":\"".Length..];

                    int end = 0;
                    while (end < line.Length && line[end] is >= 0x20 and < 0x7F and not (byte)'"' and not (byte)'\\')
                        end++;
                    if (!line[end..].SequenceEqual("\"}}"u8)) return false;

                    record.B = length - line.Length;
                    record.C = end;
                    record.Kind = PlainKind.NameStr;
                    return true;
                }

                if (!line.StartsWith(",\"num\":{\"i\":"u8)) return false;
                ReadOnlySpan<byte> digits = line[",\"num\":{\"i\":".Length..];
                if (!TryParsePlainLong(digits, out record.Num, out int consumed))
                    return false;
                line = digits[consumed..];
                if (!TryReadIndex(ref line, ",\"pre\":"u8, out record.A) || !line.SequenceEqual("}}"u8))
                    return false;
                record.Kind = PlainKind.NameNum;
                return true;
            }

            default:
                return false;
        }
    }

    /// <summary>
    /// Reads a binder's payload after <paramref name="prefix"/>, up to and including the brace
    /// that closes it: the annotation, the body, the name and the type, in the writer's order.
    /// </summary>
    private static bool TryReadBinder(ref ReadOnlySpan<byte> line, ReadOnlySpan<byte> prefix, ref PlainRecord record)
    {
        if (!line.StartsWith(prefix)) return false;
        line = line[prefix.Length..];

        if (line.StartsWith("default"u8)) { record.Binder = BinderInfo.Default; line = line[7..]; }
        else if (line.StartsWith("implicit"u8)) { record.Binder = BinderInfo.Implicit; line = line[8..]; }
        else if (line.StartsWith("instImplicit"u8)) { record.Binder = BinderInfo.InstImplicit; line = line[12..]; }
        else if (line.StartsWith("strictImplicit"u8)) { record.Binder = BinderInfo.StrictImplicit; line = line[14..]; }
        else return false;

        if (!TryReadIndex(ref line, "\",\"body\":"u8, out record.C)
            || !TryReadIndex(ref line, ",\"name\":"u8, out record.A)
            || !TryReadIndex(ref line, ",\"type\":"u8, out record.B)
            || line.Length == 0 || line[0] != (byte)'}')
            return false;
        line = line[1..];
        return true;
    }

    /// <summary>
    /// Enters a record <see cref="TryReadPlain"/> read into the tables: every reference is
    /// looked up and every index checked, in the order the general reader does both for the
    /// same line, so that a record that is wrong is refused with the same error.
    /// </summary>
    private void ApplyPlain(in PlainRecord record, List<int> levels, string? text)
    {
        switch (record.Kind)
        {
            case PlainKind.App:
                DefineExpr(record.Index, _exprs.AppendAppBulk(ResolveExpr(record.A), ResolveExpr(record.B)));
                break;

            case PlainKind.Lam:
                DefineExpr(record.Index,
                    _exprs.AppendBinderBulk(ExprKind.Lam, record.Binder, ResolveName(record.A), ResolveExpr(record.B), ResolveExpr(record.C)));
                break;

            case PlainKind.Forall:
                DefineExpr(record.Index,
                    _exprs.AppendBinderBulk(ExprKind.ForallE, record.Binder, ResolveName(record.A), ResolveExpr(record.B), ResolveExpr(record.C)));
                break;

            case PlainKind.Const:
            {
                // The universe arguments are looked up as they are read, before the name.
                int count = record.C;
                if (count == 0)
                {
                    DefineExpr(record.Index, _exprs.AppendConstBulk(ResolveName(record.A), ReadOnlySpan<LevelId>.Empty));
                }
                else if (count <= 16)
                {
                    Inline16<LevelId> stackLevelsFrame = default;
                    Span<LevelId> stackLevels = stackLevelsFrame[..count];
                    for (int i = 0; i < count; i++)
                        stackLevels[i] = ResolveLevel(levels[record.B + i]);
                    DefineExpr(record.Index, _exprs.AppendConstBulk(ResolveName(record.A), stackLevels));
                }
                else
                {
                    LevelId[] rented = ArrayPool<LevelId>.Shared.Rent(count);
                    try
                    {
                        for (int i = 0; i < count; i++)
                            rented[i] = ResolveLevel(levels[record.B + i]);
                        DefineExpr(record.Index, _exprs.AppendConstBulk(ResolveName(record.A), rented.AsSpan(0, count)));
                    }
                    finally
                    {
                        ArrayPool<LevelId>.Shared.Return(rented);
                    }
                }

                break;
            }

            case PlainKind.NameStr:
            {
                CheckIndex(record.Index, _nameTable, "name");
                NameId prefix = ResolveName(record.A);
                _nameTable.Define(record.Index, _names.Str(prefix, text!));
                break;
            }

            case PlainKind.NameNum:
            {
                CheckIndex(record.Index, _nameTable, "name");
                NameId prefix = ResolveName(record.A);
                _nameTable.Define(record.Index, _names.Num(prefix, record.Num));
                break;
            }

            default:
                throw new InvalidOperationException("No record was read.");
        }
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static bool TryReadIndex(ref ReadOnlySpan<byte> line, ReadOnlySpan<byte> prefix, out int index)
    {
        if (!line.StartsWith(prefix)) { index = 0; return false; }

        ReadOnlySpan<byte> digits = line[prefix.Length..];
        if (!TryParsePlainInt(digits, out index, out int consumed))
            return false;

        line = digits[consumed..];
        return true;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static bool TryParsePlainInt(ReadOnlySpan<byte> digits, out int value, out int consumed)
    {
        if (digits.IsEmpty) { value = 0; consumed = 0; return false; }
        uint d0 = (uint)(digits[0] - (byte)'0');
        if (d0 > 9u) { value = 0; consumed = 0; return false; }
        if (d0 == 0u)
        {
            if (digits.Length > 1 && (uint)(digits[1] - (byte)'0') <= 9u)
            {
                value = 0; consumed = 0; return false;
            }
            value = 0; consumed = 1; return true;
        }

        uint acc = d0;
        int i = 1;
        while (i < digits.Length)
        {
            uint d = (uint)(digits[i] - (byte)'0');
            if (d > 9u) break;
            if (acc > 214748364u || (acc == 214748364u && d > 7u))
            {
                value = 0; consumed = 0; return false;
            }
            acc = acc * 10u + d;
            i++;
        }

        value = (int)acc;
        consumed = i;
        return true;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static bool TryParsePlainLong(ReadOnlySpan<byte> digits, out long value, out int consumed)
    {
        if (digits.IsEmpty) { value = 0; consumed = 0; return false; }
        uint d0 = (uint)(digits[0] - (byte)'0');
        if (d0 > 9u) { value = 0; consumed = 0; return false; }
        if (d0 == 0u)
        {
            if (digits.Length > 1 && (uint)(digits[1] - (byte)'0') <= 9u)
            {
                value = 0; consumed = 0; return false;
            }
            value = 0; consumed = 1; return true;
        }

        ulong acc = d0;
        int i = 1;
        while (i < digits.Length)
        {
            uint d = (uint)(digits[i] - (byte)'0');
            if (d > 9u) break;
            if (acc > 922337203685477580UL || (acc == 922337203685477580UL && d > 7u))
            {
                value = 0; consumed = 0; return false;
            }
            acc = acc * 10UL + d;
            i++;
        }

        value = (long)acc;
        consumed = i;
        return true;
    }

    private enum RecordKind { Unknown, Meta, Name, Level, Expr, Declaration }

    private static readonly string[] NamePayloads = ["str", "num"];
    private static readonly string[] LevelPayloads = ["succ", "max", "imax", "param"];
    private static readonly string[] ExprPayloads =
        ["bvar", "sort", "const", "app", "lam", "forallE", "letE", "proj", "natVal", "strVal", "byteArrayVal", "mdata"];
    private static readonly string[] DeclPayloads =
        ["axiom", "def", "thm", "opaque", "quot", "inductive"];

    private RecordKind PeekKind(ReadOnlySpan<byte> line, out string discriminator, out bool sawIndex)
    {
        var r = new Utf8JsonReader(line, isFinalBlock: true, state: FreshState);
        r.Read();   // StartObject

        RecordKind found = RecordKind.Unknown;
        discriminator = string.Empty;
        sawIndex = false;

        while (r.Read())
        {
            if (r.TokenType == JsonTokenType.EndObject) break;
            if (r.TokenType != JsonTokenType.PropertyName) { r.Skip(); continue; }

            string prop = PropertyName(ref r);
            if (prop is "in" or "il" or "ie") sawIndex = true;
            RecordKind k = ClassifyProperty(prop);
            if (k != RecordKind.Unknown)
            {
                if (found != RecordKind.Unknown)
                    throw Error(ExportErrorCode.AmbiguousRecordKind,
                        $"Both '{discriminator}' and '{prop}' name a record kind.");
                found = k;
                discriminator = prop;
            }

            r.Read();
            r.Skip();
        }

        return found;
    }

    private static RecordKind ClassifyProperty(string prop)
    {
        if (prop == "meta") return RecordKind.Meta;
        foreach (string p in NamePayloads) if (p == prop) return RecordKind.Name;
        foreach (string p in LevelPayloads) if (p == prop) return RecordKind.Level;
        foreach (string p in ExprPayloads) if (p == prop) return RecordKind.Expr;
        foreach (string p in DeclPayloads) if (p == prop) return RecordKind.Declaration;
        return RecordKind.Unknown;
    }

    /// <summary>
    /// Refuses a record with an object that has a key twice, at any depth. JSON leaves open which of
    /// the two values counts, so two readers could take one file for two different ones; Lean refuses it.
    /// </summary>
    /// <remarks>
    /// Only the general reader needs this. Each direct reader matches the keys of its record byte
    /// for byte, in one order, and leaves every other line to the general one. The header has its
    /// own check, <see cref="NextHeaderProperty"/>.
    /// </remarks>
    private void RequireDistinctKeys(ReadOnlySpan<byte> line)
    {
        var r = new Utf8JsonReader(line, isFinalBlock: true, state: FreshState);
        int open = 0;
        bool annotation = false;
        while (r.Read())
        {
            if (r.TokenType == JsonTokenType.StartObject)
            {
                if (open == _openKeys.Count) _openKeys.Add(new(StringComparer.Ordinal));
                // Emptying a set takes time for its size, not for what is in it.
                else if (_openKeys[open].Count > 64) _openKeys[open] = new(StringComparer.Ordinal);
                else _openKeys[open].Clear();
                open++;
            }
            else if (r.TokenType == JsonTokenType.EndObject)
            {
                if (--open == 0) return;
            }
            else if (r.TokenType == JsonTokenType.PropertyName)
            {
                string key = annotation && open > 2 ? AnnotationKey(ref r) : PropertyName(ref r);
                if (!_openKeys[open - 1].Add(key))
                    throw Error(ExportErrorCode.DuplicateProperty, $"The property '{key}' occurs twice in one object.");
                if (open == 1) annotation = key == "mdata";
                else if (open == 2 && annotation && _format32 && key == "data") SkipValue(ref r);
            }
        }
    }

    // ---- meta ------------------------------------------------------------

    private void ReadMeta(ref Utf8JsonReader r)
    {
        if (_line != 1 || _metadata is not null)
            throw Error(ExportErrorCode.BadHeader, "Expected a single meta record on the first line.");

        string exporterName = "", exporterVersion = "", formatVersion = "", leanVersion = "", githash = "";

        while (NextProperty(ref r, out string prop))
        {
            switch (prop)
            {
                case "meta":
                    ExpectStartObject(ref r);
                    var groups = new HashSet<string>(StringComparer.Ordinal);
                    var fields = new HashSet<string>(StringComparer.Ordinal);
                    while (NextHeaderProperty(ref r, groups, out string inner))
                    {
                        fields.Clear();
                        switch (inner)
                        {
                            case "exporter":
                                ExpectStartObject(ref r);
                                while (NextHeaderProperty(ref r, fields, out string e))
                                {
                                    if (e == "name") exporterName = ReadString(ref r);
                                    else if (e == "version") exporterVersion = ReadString(ref r);
                                    else SkipValue(ref r);
                                }
                                break;
                            case "format":
                                ExpectStartObject(ref r);
                                while (NextHeaderProperty(ref r, fields, out string f))
                                {
                                    if (f == "version") formatVersion = ReadString(ref r);
                                    else SkipValue(ref r);
                                }
                                break;
                            case "lean":
                                ExpectStartObject(ref r);
                                while (NextHeaderProperty(ref r, fields, out string l))
                                {
                                    if (l == "version") leanVersion = ReadString(ref r);
                                    else if (l == "githash") githash = ReadString(ref r);
                                    else SkipValue(ref r);
                                }
                                break;
                            default:
                                SkipValue(ref r);
                                break;
                        }
                    }
                    break;
                default:
                    throw Error(ExportErrorCode.UnknownProperty, $"Unexpected property '{prop}' on a meta record.");
            }
        }

        _metadata = new ExportMetadata(exporterName, exporterVersion, formatVersion, leanVersion, githash);
        _format32 = LeanProfile.Renovated && formatVersion == "3.2.0";
        if (_format32 && _asLean && !_options.IsExcerpt) _sequential = true;
        if (_options.RequireMatchingToolchain && (formatVersion != LeanProfile.ExportVersion
            || !MatchesToolchain(_metadata, _options.ArenaHeaders)))
            throw Error(ExportErrorCode.BadHeader,
                $"Expected Lean {LeanProfile.Version} ({LeanProfile.GitHash}) with lean4export {LeanProfile.ExportVersion}.");

        if (_options.RequireKnownFormatVersion)
        {
            bool known = false;
            foreach (string v in ExportReaderOptions.SupportedFormatVersions)
                if (v == formatVersion) { known = true; break; }

            if (!known)
                throw Error(ExportErrorCode.BadHeader,
                    $"Format version '{formatVersion}' is not among the versions this reader has been " +
                    $"validated against ({string.Join(", ", ExportReaderOptions.SupportedFormatVersions)}). " +
                    "The format has changed shape between versions before, so this is refused rather than guessed.");
        }
    }

    private bool NextHeaderProperty(ref Utf8JsonReader r, HashSet<string> seen, out string property)
    {
        if (!NextProperty(ref r, out property)) return false;
        if (!seen.Add(property))
            throw Error(ExportErrorCode.BadHeader, $"Duplicate header property '{property}'.");
        return true;
    }

    private static bool MatchesToolchain(ExportMetadata m, bool arena)
    {
        bool bundled = m.ExporterName == "lean4export" && m.ExporterVersion == LeanProfile.ExportVersion;
        if (m.LeanVersion == LeanProfile.Version) return bundled && m.LeanGitHash == LeanProfile.GitHash;
        if (bundled && LeanProfile.HasTheRulesOf(m.LeanVersion, m.LeanGitHash)) return true;

        // The Arena converted hand-written inputs to format 3.2, keeping
        // the version of the exporter from which each example was derived.
        // Format and build always agree. No header can switch kernel rules.
        if (LeanProfile.Renovated && arena && m.ExporterName is "lean4export" or "hand-crafted")
        {
            if (m.ExporterVersion == "3.2.0")
                return m.LeanVersion == "4.38.0, commit a8ad4dbebef375bdba9a6233afdb8ad52dbb16cd"
                    && m.LeanGitHash == "a8ad4dbebef375bdba9a6233afdb8ad52dbb16cd";
            return m.ExporterVersion == "3.1.0" && (m.LeanVersion switch
            {
                "4.36.0" => m.LeanGitHash == "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9",
                "4.37.0" => m.LeanGitHash == "8ace68f13a4e75a6379035dc8cb6366221ca8c1d",
                _ => HistoricalVersion(m),
            });
        }

        // Arena revision 83450d67 includes historical libraries and synthetic cases.
        // They always get the original rules, never the new structure eta rule.
        if (LeanProfile.Version != "4.36.0") return false;
        if (!bundled)
            return m is { ExporterName: "handcrafted", ExporterVersion: "0.1.0", LeanVersion: "4.29.1",
                          LeanGitHash: "2fcce7258eeb6e324366bc25f9058293b04b7547" };

        return HistoricalVersion(m);
    }

    private static bool HistoricalVersion(ExportMetadata m)
    {
        const string Synthetic = "0000000000000000000000000000000000000000";
        return m.LeanVersion switch
        {
            "4.29.1" => m.LeanGitHash is "f72c35b3f637c8c6571d353742168ab66cc22c00"
                or "83e54b65b65d1d3ce31d99d820a7bd5f3e219295" or Synthetic,
            "4.34.0-rc2" => m.LeanGitHash == "6a10ac8c22beadecabdbb0919c2b50214762f91d",
            "4.34.1" => m.LeanGitHash is "5045d0056413266e57c625dcd7c365b10e377c52" or Synthetic,
            "4.35.0" => m.LeanGitHash is "eb6cafb7290e8bd5f2937522d8d804f58f02bafc" or "generated",
            _ => false,
        };
    }

    // ---- names -----------------------------------------------------------

    private void ReadName(ref Utf8JsonReader r)
    {
        int index = -1;
        int pre = -1;
        string? str = null;
        BigInteger? num = null;
        bool isNum = false, sawPayload = false;

        while (NextProperty(ref r, out string prop))
        {
            switch (prop)
            {
                case "in": index = ReadIndex(ref r); break;
                case "str":
                    ExpectStartObject(ref r);
                    while (NextProperty(ref r, out string p))
                    {
                        if (p == "pre") pre = ReadInt(ref r);
                        else if (p == "str") str = ReadString(ref r);
                        else throw Error(ExportErrorCode.UnknownProperty, $"Unexpected '{p}' in a name payload.");
                    }
                    sawPayload = true;
                    break;
                case "num":
                    ExpectStartObject(ref r);
                    while (NextProperty(ref r, out string p))
                    {
                        if (p == "pre") pre = ReadInt(ref r);
                        // A numeric name component is a Nat, not a table index, so it is not
                        // bounded. Real Lean core contains components above 2^31 (they are
                        // hashes), which a naive integer read rejects.
                        else if (p == "i") num = ReadNatural(ref r);
                        else throw Error(ExportErrorCode.UnknownProperty, $"Unexpected '{p}' in a name payload.");
                    }
                    isNum = true;
                    sawPayload = true;
                    break;
                default:
                    throw Error(ExportErrorCode.UnknownProperty, $"Unexpected property '{prop}' on a name record.");
            }
        }

        if (index < 0) throw Error(ExportErrorCode.MissingProperty, "A name record is missing 'in'.");
        if (!sawPayload) throw Error(ExportErrorCode.MissingProperty, "A name record is missing its payload.");
        if (pre < 0) throw Error(ExportErrorCode.MissingProperty, "A name payload is missing 'pre'.");

        CheckIndex(index, _nameTable, "name");
        NameId prefix = ResolveName(pre);

        NameId id = isNum
            ? _names.Num(prefix, num ?? throw Error(ExportErrorCode.MissingProperty, "A numeric name is missing 'i'."))
            : _names.Str(prefix, str ?? throw Error(ExportErrorCode.MissingProperty, "A string name is missing 'str'."));

        _nameTable.Define(index, id);
    }

    // ---- levels ----------------------------------------------------------

    private void ReadLevel(ref Utf8JsonReader r)
    {
        int index = -1;
        LevelId? result = null;

        while (NextProperty(ref r, out string prop))
        {
            switch (prop)
            {
                case "il": index = ReadIndex(ref r); break;
                case "succ": result = _levels.Succ(ResolveLevel(ReadInt(ref r))); break;
                case "param": result = _levels.Param(ResolveName(ReadInt(ref r))); break;
                case "max":
                {
                    (int a, int b) = ReadIntPair(ref r);
                    result = _levels.MaxAsWritten(ResolveLevel(a), ResolveLevel(b));
                    break;
                }
                case "imax":
                {
                    (int a, int b) = ReadIntPair(ref r);
                    result = _levels.IMaxAsWritten(ResolveLevel(a), ResolveLevel(b));
                    break;
                }
                default:
                    throw Error(ExportErrorCode.UnknownProperty, $"Unexpected property '{prop}' on a level record.");
            }
        }

        if (index < 0) throw Error(ExportErrorCode.MissingProperty, "A level record is missing 'il'.");
        if (result is null) throw Error(ExportErrorCode.MissingProperty, "A level record is missing its payload.");

        CheckIndex(index, _levelTable, "level");
        _levelTable.Define(index, result.Value);
    }

    // ---- expressions -----------------------------------------------------

    private void ReadExpr(ref Utf8JsonReader r)
    {
        int index = -1;
        ExprId? result = null;

        while (NextProperty(ref r, out string prop))
        {
            switch (prop)
            {
                case "ie": index = ReadIndex(ref r); break;
                case "bvar":
                {
                    int variable = ReadInt(ref r);
                    if (variable > MaxBoundVariable)
                        throw Error(ExportErrorCode.IndexOutOfRange, $"A bound variable has the number {variable}. Lean takes at most {MaxBoundVariable}.");
                    result = _exprs.BVar((uint)variable);
                    break;
                }
                case "sort": result = _exprs.Sort(ResolveLevel(ReadInt(ref r))); break;
                case "natVal": result = _exprs.NatLit(ReadBigInteger(ref r)); break;
                case "byteArrayVal" when HasFeatures: result = ReadByteArray(ref r); break;
                case "strVal": result = _exprs.StrLit(ReadString(ref r)); break;

                case "const":
                {
                    ExpectStartObject(ref r);
                    int name = -1;
                    List<LevelId>? us = null;
                    while (NextProperty(ref r, out string p))
                    {
                        if (p == "name") name = ReadInt(ref r);
                        else if (p == "us")
                        {
                            us = [];
                            ExpectStartArray(ref r);
                            while (r.Read() && r.TokenType != JsonTokenType.EndArray)
                                us.Add(ResolveLevel(GetInt(ref r)));
                        }
                        else throw Error(ExportErrorCode.UnknownProperty, $"Unexpected '{p}' in a const payload.");
                    }
                    if (name < 0) throw Error(ExportErrorCode.MissingProperty, "A const is missing 'name'.");
                    if (us is null) MissingMember("us");
                    result = _exprs.Const(ResolveName(name),
                        us is null ? ReadOnlySpan<LevelId>.Empty : System.Runtime.InteropServices.CollectionsMarshal.AsSpan(us));
                    break;
                }

                case "app":
                {
                    ExpectStartObject(ref r);
                    int fn = -1, arg = -1;
                    while (NextProperty(ref r, out string p))
                    {
                        if (p == "fn") fn = ReadInt(ref r);
                        else if (p == "arg") arg = ReadInt(ref r);
                        else throw Error(ExportErrorCode.UnknownProperty, $"Unexpected '{p}' in an app payload.");
                    }
                    if (fn < 0 || arg < 0) throw Error(ExportErrorCode.MissingProperty, "An app is missing 'fn' or 'arg'.");
                    result = _exprs.App(ResolveExpr(fn), ResolveExpr(arg));
                    break;
                }

                case "lam":
                case "forallE":
                {
                    ExpectStartObject(ref r);
                    int name = -1, type = -1, body = -1;
                    BinderInfo bi = BinderInfo.Default;
                    bool sawBi = false;
                    while (NextProperty(ref r, out string p))
                    {
                        switch (p)
                        {
                            case "name": name = ReadInt(ref r); break;
                            case "type": type = ReadInt(ref r); break;
                            case "body": body = ReadInt(ref r); break;
                            case "binderInfo": bi = ParseBinderInfo(ReadString(ref r)); sawBi = true; break;
                            default: throw Error(ExportErrorCode.UnknownProperty, $"Unexpected '{p}' in a binder payload.");
                        }
                    }
                    if (name < 0 || type < 0 || body < 0 || !sawBi)
                        throw Error(ExportErrorCode.MissingProperty, "A binder payload is missing a required field.");

                    result = prop == "lam"
                        ? _exprs.Lam(ResolveName(name), ResolveExpr(type), ResolveExpr(body), bi)
                        : _exprs.Forall(ResolveName(name), ResolveExpr(type), ResolveExpr(body), bi);
                    break;
                }

                case "letE":
                {
                    ExpectStartObject(ref r);
                    int name = -1, type = -1, value = -1, body = -1;
                    bool sawNondep = false;
                    while (NextProperty(ref r, out string p))
                    {
                        switch (p)
                        {
                            case "name": name = ReadInt(ref r); break;
                            case "type": type = ReadInt(ref r); break;
                            case "value": value = ReadInt(ref r); break;
                            case "body": body = ReadInt(ref r); break;
                            case "nondep": _ = ReadBool(ref r); sawNondep = true; break;   // not kernel-relevant
                            default: throw Error(ExportErrorCode.UnknownProperty, $"Unexpected '{p}' in a letE payload.");
                        }
                    }
                    if (name < 0 || type < 0 || value < 0 || body < 0)
                        throw Error(ExportErrorCode.MissingProperty, "A letE payload is missing a required field.");
                    if (!sawNondep) MissingMember("nondep");
                    result = _exprs.Let(ResolveName(name), ResolveExpr(type), ResolveExpr(value), ResolveExpr(body));
                    break;
                }

                case "proj":
                {
                    ExpectStartObject(ref r);
                    int typeName = -1, idx = -1, str = -1;
                    while (NextProperty(ref r, out string p))
                    {
                        switch (p)
                        {
                            case "typeName": typeName = ReadInt(ref r); break;
                            case "idx": idx = ReadFieldNumber(ref r); break;
                            case "struct": str = ReadInt(ref r); break;
                            default: throw Error(ExportErrorCode.UnknownProperty, $"Unexpected '{p}' in a proj payload.");
                        }
                    }
                    if (typeName < 0 || idx < 0 || str < 0)
                        throw Error(ExportErrorCode.MissingProperty, "A proj payload is missing a required field.");
                    result = _exprs.Proj(ResolveName(typeName), (uint)idx, ResolveExpr(str));
                    break;
                }

                case "mdata":
                {
                    // Metadata is not kernel-relevant and is stripped: the wrapped expression
                    // stands in for the whole node.
                    ExpectStartObject(ref r);
                    int inner = -1;
                    bool sawData = false;
                    while (NextProperty(ref r, out string p))
                    {
                        if (p == "expr") inner = ReadInt(ref r);
                        else if (p == "data" && _asLean) { SkipAnnotation(ref r); sawData = true; }
                        else if (_format32 && _asLean) throw Error(ExportErrorCode.UnknownProperty, $"Unexpected '{p}' in an mdata payload.");
                        else SkipValue(ref r);
                    }
                    if (!sawData) MissingMember("data");
                    if (inner < 0) throw Error(ExportErrorCode.MissingProperty, "An mdata payload is missing 'expr'.");
                    result = ResolveExpr(inner);
                    _annotated ??= [];
                    _metAnnotation = true;
                    break;
                }

                default:
                    throw Error(ExportErrorCode.UnknownProperty, $"Unexpected property '{prop}' on an expression record.");
            }
        }

        if (index < 0) throw Error(ExportErrorCode.MissingProperty, "An expression record is missing 'ie'.");
        if (result is null) throw Error(ExportErrorCode.MissingProperty, "An expression record is missing its payload.");

        DefineExpr(index, result.Value);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private void DefineExpr(int index, ExprId result)
    {
        if (!_exprIdentityLocked && index == _exprIdentityCount && result.Value == (uint)index)
        {
            _exprIdentityCount++;
            return;
        }
        DefineExprSlow(index, result);
    }

    private void DefineExprSlow(int index, ExprId result)
    {
        if (index < 0)
            throw Error(ExportErrorCode.IndexOutOfRange, $"Negative expression index {index}.");
        if ((uint)index < (uint)_exprIdentityCount)
            throw Error(ExportErrorCode.DuplicateIndex, $"The expression index {index} is already defined.");

        _exprIdentityLocked = true;
        int shifted = index - _exprIdentityCount;
        if (_exprTable.IsDefined(shifted))
            throw Error(ExportErrorCode.DuplicateIndex, $"The expression index {index} is already defined.");
        if (_sequential && shifted != _exprTable.DenseCount)
            throw Error(ExportErrorCode.NonSequentialIndex,
                $"Expected expression index {_exprIdentityCount + _exprTable.DenseCount}, found {index}.");
        _exprTable.Define(shifted, result);
        if (_annotated is null) return;
        if (_metAnnotation) _annotated.Add(index);
        _metAnnotation = false;
    }

    /// <summary>Takes a declaration that Lean compares with its own as written, annotations included.</summary>
    /// <remarks>
    /// Lean refuses an inductive type or a constructor inside an annotation, and a recursor or a
    /// quotient constant that differs from its own by one. The terms here have no annotations, so
    /// this kernel cannot tell such a file from a good one, and leaves it undecided.
    /// </remarks>
    private void AddCompared(ExportedDeclaration declaration)
    {
        if (_metAnnotation)
            throw Error(ExportErrorCode.AnnotatedDeclaration, "An inductive type or quotient constant is stated with an annotation (mdata) inside.");
        _decls.Add(declaration);
    }

    // ---- declarations ----------------------------------------------------

    // Recognize a whole line before resolving references. On a different layout
    // the JSON reader owns error priority, including malformed and ambiguous records.
    private bool TryReadPlainDeclaration(ReadOnlySpan<byte> line)
    {
        bool theorem = line.StartsWith("{\"thm\":{\"all\":["u8);
        if (!TryReadIndex(ref line, theorem ? "{\"thm\":{\"all\":["u8 : "{\"def\":{\"all\":["u8, out int member)
            || !Consume(ref line, "]"u8))
            return false;

        ReducibilityHint hint = ReducibilityHint.Opaque;
        if (!theorem)
        {
            if (Consume(ref line, ",\"hints\":\"abbrev\""u8))
                hint = ReducibilityHint.Abbrev;
#if DIESIS_V5
            else if (Consume(ref line, ",\"hints\":\"opaque\""u8))
                hint = ReducibilityHint.Opaque;
#endif
            else if (TryReadIndex(ref line, ",\"hints\":{\"regular\":"u8, out int height) && Consume(ref line, "}"u8))
                hint = ReducibilityHint.Regular((uint)height);
            else
                return false;
        }

        if (!Consume(ref line, ",\"levelParams\":["u8)) return false;
        ReadOnlySpan<byte> indices = line;
        int count = 0;
        if (!line.StartsWith("]"u8))
        {
            do
            {
                if (!TryReadIndex(ref line, default, out int index) || !_nameTable.IsDefined(index))
                    return false;
                count++;
            }
            while (Consume(ref line, ","u8));
        }

        if (!TryReadIndex(ref line, "],\"name\":"u8, out int name)
            || !TryReadIndex(ref line, theorem ? ",\"type\":"u8 : ",\"safety\":\"safe\",\"type\":"u8, out int type)
            || !TryReadIndex(ref line, ",\"value\":"u8, out int value)
            || !line.SequenceEqual("}}"u8))
            return false;

        NameId[] all = [ResolveName(member)];
        NameId[] parameters = count == 0 ? [] : new NameId[count];
        for (int i = 0; i < count; i++)
        {
            if (!TryReadIndex(ref indices, i == 0 ? default : ","u8, out int index)) return false;
            parameters[i] = ResolveName(index);
        }
        NameId n = ResolveName(name);
        ExprId t = ResolveExpr(type);
        ExprId v = ResolveExpr(value);
        _decls.Add(theorem
            ? new ExportedTheorem(n, parameters, t, v, all)
            : new ExportedDefinition(n, parameters, t, v, hint, DefinitionSafety.Safe, all));
        _metAnnotation = false;
        return true;

        static bool Consume(ref ReadOnlySpan<byte> rest, ReadOnlySpan<byte> prefix)
        {
            if (!rest.StartsWith(prefix)) return false;
            rest = rest[prefix.Length..];
            return true;
        }
    }

#if DIESIS_V5
    // ---- direct readers for the rest of the writer's layout ----------------
    //
    // The general reader below scans each line twice (once for the record kind, once for the
    // payload) through a JSON tokenizer and decodes property names. On a library that is a
    // quarter of the reading time for about one line in a hundred and fifty: inductive
    // declarations, let terms, universe levels, names whose text is not ASCII and literals.
    //
    // Each reader here first recognizes the whole line, byte for byte, in the exact layout
    // lean4export writes (keys sorted, no white space, plain decimal numbers in the range the
    // general reader accepts, strings with no escape and no control character and valid UTF-8).
    // Recognition reads no table and changes nothing; any difference returns false and the line
    // goes to the general reader, which then owns every error. A recognized line is
    // syntactically valid and names one record kind, so the general reader could fail on it
    // only while resolving references or checking indices and safety. Those steps are then
    // taken in the very order the general reader takes them, so the same error, line and
    // message come out, and the same tables, terms and declarations otherwise.

    /// <summary>How many lines these readers took, for tests of their coverage.</summary>
    internal long DirectRecords { get; private set; }

    private bool TryReadDirectV5(ReadOnlySpan<byte> line)
    {
        if (line.Length < 8 || line[0] != (byte)'{' || line[1] != (byte)'"') return false;
        switch (line[2])
        {
            case (byte)'i' when line[3] == (byte)'e':
                return TryReadDirectExprV5(line);
            case (byte)'i' when line[3] == (byte)'l':
                return TryReadDirectLevelV5(line);
            case (byte)'i' when line[3] == (byte)'n':
                return line[4] == (byte)'"'
                    ? TryReadDirectNameV5(line)
                    : line.StartsWith("{\"inductive\":{\"ctors\":["u8) && TryReadDirectInductiveV5(line);
            default:
                return false;
        }
    }

    // A JSON string body that decodes to its own UTF-8 bytes: no quote, no backslash, no control
    // character, and valid UTF-8 (which also excludes encoded surrogates). Returns the number of
    // bytes up to the closing quote, or -1.
    private static int PlainStringLength(ReadOnlySpan<byte> s, out bool ascii)
    {
        ascii = true;
        int i = s.IndexOfAny(StringStops.Bytes);
        if (i < 0 || s[i] != (byte)'"') return -1;
        ascii = System.Text.Ascii.IsValid(s[..i]);
        return ascii || System.Text.Unicode.Utf8.IsValid(s[..i]) ? i : -1;
    }

    // What ends a plain string or makes it another one: a quote, a backslash or a control byte.
    // In a class of its own, so that a file without strings does not pay for the table.
    private static class StringStops
    {
        internal static readonly SearchValues<byte> Bytes = SearchValues.Create(
            [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, (byte)'"', (byte)'\\']);
    }

    // The text of the one string that takes the whole of these bytes, both quotes included, read as
    // the general reader reads it. False for anything else, which that reader then refuses.
    private bool TryWholeString(ReadOnlySpan<byte> s, out string text)
    {
        text = "";
        try
        {
            var r = new Utf8JsonReader(s, isFinalBlock: true, state: default);
            if (!r.Read() || r.TokenType != JsonTokenType.String || r.BytesConsumed != s.Length) return false;
            text = DecodeText(ref r);
            return !r.Read();
        }
        catch (JsonException) { return false; }
    }

    private static string PlainStringText(ReadOnlySpan<byte> s, bool ascii)
        => ascii ? Encoding.ASCII.GetString(s) : Encoding.UTF8.GetString(s);

    private bool TryReadDirectNameV5(ReadOnlySpan<byte> line)
    {
        // Only string components reach here: ASCII ones and numeric ones are taken earlier.
        int p = "{\"in\":".Length;
        if (!line.StartsWith("{\"in\":"u8) || !TryParsePlainIntAt(line, ref p, out int index)
            || !line[p..].StartsWith(",\"str\":{\"pre\":"u8))
            return false;
        p += ",\"str\":{\"pre\":".Length;
        if (!TryParsePlainIntAt(line, ref p, out int pre) || !line[p..].StartsWith(",\"str\":\""u8)) return false;
        p += ",\"str\":\"".Length;
        int length = PlainStringLength(line[p..], out bool _);
        if (length < 0 || !line[(p + length)..].SequenceEqual("\"}}"u8)) return false;

        CheckIndex(index, _nameTable, "name");
        NameId prefix = ResolveName(pre);
        _nameTable.Define(index, _names.StrUtf8(prefix, line.Slice(p, length)));
        return true;
    }

    private bool TryReadDirectLevelV5(ReadOnlySpan<byte> line)
    {
        int p = "{\"il\":".Length;
        if (!line.StartsWith("{\"il\":"u8) || !TryParsePlainIntAt(line, ref p, out int index)) return false;
        ReadOnlySpan<byte> rest = line[p..];
        int a, b = 0;
        int kind;
        if (rest.StartsWith(",\"succ\":"u8)) { kind = 0; p += ",\"succ\":".Length; }
        else if (rest.StartsWith(",\"param\":"u8)) { kind = 1; p += ",\"param\":".Length; }
        else if (rest.StartsWith(",\"max\":["u8)) { kind = 2; p += ",\"max\":[".Length; }
        else if (rest.StartsWith(",\"imax\":["u8)) { kind = 3; p += ",\"imax\":[".Length; }
        else return false;
        if (!TryParsePlainIntAt(line, ref p, out a)) return false;
        if (kind >= 2)
        {
            if (p >= line.Length || line[p] != (byte)',') return false;
            p++;
            if (!TryParsePlainIntAt(line, ref p, out b) || p >= line.Length || line[p] != (byte)']') return false;
            p++;
        }
        if (p != line.Length - 1 || line[p] != (byte)'}') return false;

        LevelId result = kind switch
        {
            0 => _levels.Succ(ResolveLevel(a)),
            1 => _levels.Param(ResolveName(a)),
            2 => _levels.MaxAsWritten(ResolveLevel(a), ResolveLevel(b)),
            _ => _levels.IMaxAsWritten(ResolveLevel(a), ResolveLevel(b)),
        };
        CheckIndex(index, _levelTable, "level");
        _levelTable.Define(index, result);
        return true;
    }

    private bool TryReadDirectExprV5(ReadOnlySpan<byte> line)
    {
        int p = "{\"ie\":".Length;
        if (!line.StartsWith("{\"ie\":"u8) || !TryParsePlainIntAt(line, ref p, out int index)) return false;
        ReadOnlySpan<byte> rest = line[p..];

        if (rest.StartsWith(",\"letE\":{\"body\":"u8))
        {
            p += ",\"letE\":{\"body\":".Length;
            if (!TryParsePlainIntAt(line, ref p, out int body) || !line[p..].StartsWith(",\"name\":"u8)) return false;
            p += ",\"name\":".Length;
            if (!TryParsePlainIntAt(line, ref p, out int name)) return false;
            rest = line[p..];
            if (rest.StartsWith(",\"nondep\":false,\"type\":"u8)) p += ",\"nondep\":false,\"type\":".Length;
            else if (rest.StartsWith(",\"nondep\":true,\"type\":"u8)) p += ",\"nondep\":true,\"type\":".Length;
            else return false;
            if (!TryParsePlainIntAt(line, ref p, out int type) || !line[p..].StartsWith(",\"value\":"u8)) return false;
            p += ",\"value\":".Length;
            if (!TryParsePlainIntAt(line, ref p, out int value) || !line[p..].SequenceEqual("}}"u8)) return false;

            DefineExpr(index, _exprs.Let(ResolveName(name), ResolveExpr(type), ResolveExpr(value), ResolveExpr(body)));
            return true;
        }

        if (rest.StartsWith(",\"strVal\":\""u8))
        {
            p += ",\"strVal\":\"".Length;
            int length = PlainStringLength(line[p..], out bool ascii);
            if (length < 0)
            {
                // With an escape. The record is over after the string, so there is no other property.
                if (line[^1] != (byte)'}' || !TryWholeString(line[(p - 1)..^1], out string text)) return false;
                DefineExpr(index, _exprs.StrLit(text));
                return true;
            }
            if (!line[(p + length)..].SequenceEqual("\"}"u8)) return false;
            DefineExpr(index, _exprs.StrLit(PlainStringText(line.Slice(p, length), ascii)));
            return true;
        }

        if (rest.StartsWith(",\"natVal\":\""u8))
        {
            p += ",\"natVal\":\"".Length;
            int start = p;
            while (p < line.Length && (uint)(line[p] - (byte)'0') <= 9u) p++;
            if (p == start || !line[p..].SequenceEqual("\"}"u8)) return false;
            BigInteger value = BigInteger.Parse(Encoding.ASCII.GetString(line[start..p]),
                System.Globalization.NumberStyles.None, System.Globalization.CultureInfo.InvariantCulture);
            DefineExpr(index, _exprs.NatLit(value));
            return true;
        }

        return false;
    }

    // ---- inductive declarations --------------------------------------------

    // The numbers and flags of a recognized inductive line, in the order they occur. An array is
    // its length followed by its elements.
    private int[] _tape = new int[256];
    private int _tapeCount;

    private ref struct Canon(ReadOnlySpan<byte> line)
    {
        private readonly ReadOnlySpan<byte> _s = line;
        public int P;

        public readonly bool AtEnd => P == _s.Length;

        public bool Lit(ReadOnlySpan<byte> text)
        {
            if (!_s[P..].StartsWith(text)) return false;
            P += text.Length;
            return true;
        }

        public bool Next(byte b)
        {
            if (P >= _s.Length || _s[P] != b) return false;
            P++;
            return true;
        }

        public bool Int(out int value) => TryParsePlainIntAt(_s, ref P, out value);

        public bool Bool(out int value)
        {
            if (Lit("false"u8)) { value = 0; return true; }
            if (Lit("true"u8)) { value = 1; return true; }
            value = 0;
            return false;
        }
    }

    private void Push(int value)
    {
        if (_tapeCount == _tape.Length) Array.Resize(ref _tape, _tape.Length * 2);
        _tape[_tapeCount++] = value;
    }

    private bool TapeInt(ref Canon c, ReadOnlySpan<byte> key)
    {
        if (!c.Lit(key) || !c.Int(out int v)) return false;
        Push(v);
        return true;
    }

    private bool TapeBool(ref Canon c, ReadOnlySpan<byte> key)
    {
        if (!c.Lit(key) || !c.Bool(out int v)) return false;
        Push(v);
        return true;
    }

    private bool TapeArray(ref Canon c, ReadOnlySpan<byte> key)
    {
        if (!c.Lit(key) || !c.Next((byte)'[')) return false;
        int at = _tapeCount;
        Push(0);
        if (c.Next((byte)']')) return true;
        int count = 0;
        do
        {
            if (!c.Int(out int v)) return false;
            Push(v);
            count++;
        }
        while (c.Next((byte)','));
        _tape[at] = count;
        return c.Next((byte)']');
    }

    private bool TapeConstructor(ref Canon c)
        => TapeInt(ref c, "{\"cidx\":"u8) && TapeInt(ref c, ",\"induct\":"u8)
            && TapeBool(ref c, ",\"isUnsafe\":"u8) && TapeArray(ref c, ",\"levelParams\":"u8)
            && TapeInt(ref c, ",\"name\":"u8) && TapeInt(ref c, ",\"numFields\":"u8)
            && TapeInt(ref c, ",\"numParams\":"u8) && TapeInt(ref c, ",\"type\":"u8) && c.Next((byte)'}');

    private bool TapeRule(ref Canon c)
        => TapeInt(ref c, "{\"ctor\":"u8) && TapeInt(ref c, ",\"nfields\":"u8)
            && TapeInt(ref c, ",\"rhs\":"u8) && c.Next((byte)'}');

    private bool TapeRecursor(ref Canon c)
    {
        if (!(TapeArray(ref c, "{\"all\":"u8) && TapeBool(ref c, ",\"isUnsafe\":"u8)
            && TapeBool(ref c, ",\"k\":"u8) && TapeArray(ref c, ",\"levelParams\":"u8)
            && TapeInt(ref c, ",\"name\":"u8) && TapeInt(ref c, ",\"numIndices\":"u8)
            && TapeInt(ref c, ",\"numMinors\":"u8) && TapeInt(ref c, ",\"numMotives\":"u8)
            && TapeInt(ref c, ",\"numParams\":"u8) && c.Lit(",\"rules\":["u8)))
            return false;
        int at = _tapeCount;
        Push(0);
        if (!c.Next((byte)']'))
        {
            int count = 0;
            do
            {
                if (!TapeRule(ref c)) return false;
                count++;
            }
            while (c.Next((byte)','));
            _tape[at] = count;
            if (!c.Next((byte)']')) return false;
        }
        return TapeInt(ref c, ",\"type\":"u8) && c.Next((byte)'}');
    }

    private bool TapeType(ref Canon c, bool features)
    {
        if (!(TapeArray(ref c, "{\"all\":"u8) && TapeArray(ref c, ",\"ctors\":"u8))) return false;
        if (features)
        {
            if (!(TapeBool(ref c, ",\"hasEta\":"u8) && TapeBool(ref c, ",\"hasLargeElim\":"u8)
                && TapeBool(ref c, ",\"hasProjections\":"u8) && TapeBool(ref c, ",\"isImpredicative\":"u8)
                && TapeBool(ref c, ",\"isK\":"u8) && TapeBool(ref c, ",\"isRec\":"u8)))
                return false;
        }
        else if (!(TapeBool(ref c, ",\"isRec\":"u8) && TapeBool(ref c, ",\"isReflexive\":"u8)))
        {
            return false;
        }
        return TapeBool(ref c, ",\"isUnsafe\":"u8) && TapeArray(ref c, ",\"levelParams\":"u8)
            && TapeInt(ref c, ",\"name\":"u8) && TapeInt(ref c, ",\"numIndices\":"u8)
            && TapeInt(ref c, ",\"numNested\":"u8) && TapeInt(ref c, ",\"numParams\":"u8)
            && TapeInt(ref c, ",\"type\":"u8) && c.Next((byte)'}');
    }

    // Reads a list of objects after its opening bracket. Kind 0 is constructors, 1 recursors
    // and 2 types; the count is returned rather than taped.
    private bool TapeList(ref Canon c, int kind, bool features, out int count)
    {
        count = 0;
        if (c.Next((byte)']')) return true;
        do
        {
            bool ok = kind switch
            {
                0 => TapeConstructor(ref c),
                1 => TapeRecursor(ref c),
                _ => TapeType(ref c, features),
            };
            if (!ok) return false;
            count++;
        }
        while (c.Next((byte)','));
        return c.Next((byte)']');
    }

    private bool TryReadDirectInductiveV5(ReadOnlySpan<byte> line)
    {
        bool features = HasFeatures;
        _tapeCount = 0;
        var c = new Canon(line) { P = "{\"inductive\":{\"ctors\":[".Length };
        if (!TapeList(ref c, 0, features, out int ctorCount)
            || !c.Lit(",\"recs\":["u8) || !TapeList(ref c, 1, features, out int recCount)
            || !c.Lit(",\"types\":["u8) || !TapeList(ref c, 2, features, out int typeCount)
            || typeCount == 0 || !c.Lit("}}"u8) || !c.AtEnd)
            return false;

        // Resolve in the general reader's order: the objects in line order; within each, the
        // name arrays as they occur, then the safety check, then the trailing references.
        int t = 0;
        int[] tape = _tape;
        var ctors = new ConstructorInfo[ctorCount];
        for (int i = 0; i < ctorCount; i++)
        {
            int cidx = tape[t++], induct = tape[t++];
            bool isUnsafe = tape[t++] != 0;
            NameId[] lp = TapeNames(tape, ref t);
            int name = tape[t++], numFields = tape[t++], numParams = tape[t++], type = tape[t++];
            CheckSafety(isUnsafe);
            ctors[i] = new ConstructorInfo(ResolveName(name), lp, ResolveExpr(type), ResolveName(induct),
                (uint)cidx, (uint)numParams, (uint)numFields, isUnsafe);
        }

        var recs = new RecursorInfo[recCount];
        for (int i = 0; i < recCount; i++)
        {
            NameId[] all = TapeNames(tape, ref t);
            bool isUnsafe = tape[t++] != 0, k = tape[t++] != 0;
            NameId[] lp = TapeNames(tape, ref t);
            int name = tape[t++], numIndices = tape[t++], numMinors = tape[t++], numMotives = tape[t++], numParams = tape[t++];
            var rules = new RecursorRule[tape[t++]];
            for (int j = 0; j < rules.Length; j++)
            {
                int ctor = tape[t++], nfields = tape[t++], rhs = tape[t++];
                rules[j] = new RecursorRule(ResolveName(ctor), (uint)nfields, ResolveExpr(rhs));
            }
            int type = tape[t++];
            CheckSafety(isUnsafe);
            recs[i] = new RecursorInfo(ResolveName(name), lp, ResolveExpr(type), all,
                (uint)numParams, (uint)numIndices, (uint)numMotives, (uint)numMinors, rules, k, isUnsafe);
        }

        var types = new InductiveType[typeCount];
        for (int i = 0; i < typeCount; i++)
        {
            NameId[] all = TapeNames(tape, ref t);
            NameId[] ctorNames = TapeNames(tape, ref t);
            bool eta = false, large = false, projections = false, imp = false, kFlag = false, isReflexive = false;
            bool isRec;
            if (features)
            {
                eta = tape[t++] != 0; large = tape[t++] != 0; projections = tape[t++] != 0;
                imp = tape[t++] != 0; kFlag = tape[t++] != 0; isRec = tape[t++] != 0;
            }
            else
            {
                isRec = tape[t++] != 0; isReflexive = tape[t++] != 0;
            }
            bool isUnsafe = tape[t++] != 0;
            NameId[] lp = TapeNames(tape, ref t);
            int name = tape[t++], numIndices = tape[t++], numNested = tape[t++], numParams = tape[t++], type = tape[t++];
            CheckSafety(isUnsafe);
            InductiveFeatures? flags = features ? new InductiveFeatures(imp, kFlag, projections, eta, large) : null;
            types[i] = new InductiveType(ResolveName(name), lp, ResolveExpr(type), (uint)numParams, (uint)numIndices,
                all, ctorNames, (uint)numNested, isRec, isUnsafe, isReflexive, flags);
        }

        AddCompared(new ExportedInductive(types, ctors, recs));
        return true;
    }

    private NameId[] TapeNames(int[] tape, ref int t)
    {
        int count = tape[t++];
        if (count == 0) return [];
        var names = new NameId[count];
        for (int i = 0; i < count; i++) names[i] = ResolveName(tape[t++]);
        return names;
    }
#endif

    private void ReadDeclaration(ref Utf8JsonReader r, string discriminator)
    {
        while (NextProperty(ref r, out string prop))
        {
            if (prop != discriminator)
                throw Error(ExportErrorCode.UnknownProperty, $"Unexpected property '{prop}' on a declaration record.");

            switch (prop)
            {
                case "axiom": _decls.Add(ReadAxiom(ref r)); break;
                case "def": _decls.Add(ReadDefinition(ref r)); break;
                case "thm": _decls.Add(ReadTheorem(ref r)); break;
                case "opaque": _decls.Add(ReadOpaque(ref r)); break;
                case "quot": AddCompared(ReadQuot(ref r)); break;
                case "inductive": if (ReadInductive(ref r) is { } group) AddCompared(group); break;
                default: throw Error(ExportErrorCode.UnknownRecordKind, $"Unknown declaration kind '{prop}'.");
            }

            _metAnnotation = false;
        }
    }

    private ExportedAxiom ReadAxiom(ref Utf8JsonReader r)
    {
        ExpectStartObject(ref r);
        int name = -1, type = -1;
        NameId[]? lp = null;
        bool? isUnsafe = null;

        while (NextProperty(ref r, out string p))
        {
            switch (p)
            {
                case "name": name = ReadInt(ref r); break;
                case "type": type = ReadInt(ref r); break;
                case "levelParams": lp = ReadNameArray(ref r); break;
                case "isUnsafe": isUnsafe = ReadBool(ref r); break;
                default: throw Error(ExportErrorCode.UnknownProperty, $"Unexpected '{p}' on an axiom.");
            }
        }

        Require(name >= 0 && type >= 0, "An axiom is missing a required field.");
        bool declaredUnsafe = Stated(isUnsafe, "isUnsafe");
        CheckSafety(declaredUnsafe);
        return new ExportedAxiom(ResolveName(name), Stated(lp, "levelParams"), ResolveExpr(type), declaredUnsafe);
    }

    private ExportedDefinition ReadDefinition(ref Utf8JsonReader r)
    {
        ExpectStartObject(ref r);
        int name = -1, type = -1, value = -1;
        NameId[]? lp = null, all = null;
        ReducibilityHint hints = ReducibilityHint.Opaque;
        DefinitionSafety safety = DefinitionSafety.Safe;
        bool sawHints = false, sawSafety = false;

        while (NextProperty(ref r, out string p))
        {
            switch (p)
            {
                case "name": name = ReadInt(ref r); break;
                case "type": type = ReadInt(ref r); break;
                case "value": value = ReadInt(ref r); break;
                case "levelParams": lp = ReadNameArray(ref r); break;
                case "all": all = ReadNameArray(ref r); break;
                case "hints": hints = ReadHints(ref r); sawHints = true; break;
                case "safety": safety = ParseSafety(ReadString(ref r)); sawSafety = true; break;
                default: throw Error(ExportErrorCode.UnknownProperty, $"Unexpected '{p}' on a definition.");
            }
        }

        Require(name >= 0 && type >= 0 && value >= 0 && sawHints && sawSafety,
            "A definition is missing a required field.");
        CheckSafety(safety != DefinitionSafety.Safe);
        return new ExportedDefinition(ResolveName(name), Stated(lp, "levelParams"), ResolveExpr(type), ResolveExpr(value), hints, safety, Stated(all, "all"));
    }

    private ExportedTheorem ReadTheorem(ref Utf8JsonReader r)
    {
        ExpectStartObject(ref r);
        int name = -1, type = -1, value = -1;
        NameId[]? lp = null, all = null;

        while (NextProperty(ref r, out string p))
        {
            switch (p)
            {
                case "name": name = ReadInt(ref r); break;
                case "type": type = ReadInt(ref r); break;
                case "value": value = ReadInt(ref r); break;
                case "levelParams": lp = ReadNameArray(ref r); break;
                case "all": all = ReadNameArray(ref r); break;
                default: throw Error(ExportErrorCode.UnknownProperty, $"Unexpected '{p}' on a theorem.");
            }
        }

        Require(name >= 0 && type >= 0 && value >= 0, "A theorem is missing a required field.");
        return new ExportedTheorem(ResolveName(name), Stated(lp, "levelParams"), ResolveExpr(type), ResolveExpr(value), Stated(all, "all"));
    }

    private ExportedOpaque ReadOpaque(ref Utf8JsonReader r)
    {
        ExpectStartObject(ref r);
        int name = -1, type = -1, value = -1;
        NameId[]? lp = null, all = null;
        bool? isUnsafe = null;

        while (NextProperty(ref r, out string p))
        {
            switch (p)
            {
                case "name": name = ReadInt(ref r); break;
                case "type": type = ReadInt(ref r); break;
                case "value": value = ReadInt(ref r); break;
                case "levelParams": lp = ReadNameArray(ref r); break;
                case "all": all = ReadNameArray(ref r); break;
                case "isUnsafe": isUnsafe = ReadBool(ref r); break;
                default: throw Error(ExportErrorCode.UnknownProperty, $"Unexpected '{p}' on an opaque.");
            }
        }

        Require(name >= 0 && type >= 0 && value >= 0, "An opaque is missing a required field.");
        // Lean's reader before format 3.2 takes an opaque constant without this member as safe.
        bool declaredUnsafe = _format32 ? Stated(isUnsafe, "isUnsafe") : isUnsafe == true;
        CheckSafety(declaredUnsafe);
        return new ExportedOpaque(ResolveName(name), Stated(lp, "levelParams"), ResolveExpr(type), ResolveExpr(value), declaredUnsafe, Stated(all, "all"));
    }

    private ExportedQuot ReadQuot(ref Utf8JsonReader r)
    {
        ExpectStartObject(ref r);
        int name = -1, type = -1;
        NameId[]? lp = null;
        QuotKind kind = QuotKind.Type;
        bool sawKind = false;

        while (NextProperty(ref r, out string p))
        {
            switch (p)
            {
                case "name": name = ReadInt(ref r); break;
                case "type": type = ReadInt(ref r); break;
                case "levelParams": lp = ReadNameArray(ref r); break;
                case "kind": kind = ParseQuotKind(ReadString(ref r)); sawKind = true; break;
                default: throw Error(ExportErrorCode.UnknownProperty, $"Unexpected '{p}' on a quot.");
            }
        }

        Require(name >= 0 && type >= 0 && sawKind, "A quot is missing a required field.");
        return new ExportedQuot(ResolveName(name), Stated(lp, "levelParams"), ResolveExpr(type), kind);
    }

    private ExportedInductive? ReadInductive(ref Utf8JsonReader r)
    {
        ExpectStartObject(ref r);
        List<InductiveType>? types = null;
        List<ConstructorInfo>? ctors = null;
        List<RecursorInfo>? recs = null;

        while (NextProperty(ref r, out string p))
        {
            switch (p)
            {
                case "types":
                    ExpectStartArray(ref r);
                    types = [];
                    while (StartOfArrayElement(ref r)) types.Add(ReadInductiveType(ref r));
                    break;
                case "ctors":
                    ExpectStartArray(ref r);
                    ctors = [];
                    while (StartOfArrayElement(ref r)) ctors.Add(ReadConstructor(ref r));
                    break;
                case "recs":
                    ExpectStartArray(ref r);
                    recs = [];
                    while (StartOfArrayElement(ref r)) recs.Add(ReadRecursor(ref r));
                    break;
                default:
                    throw Error(ExportErrorCode.UnknownProperty, $"Unexpected '{p}' on an inductive.");
            }
        }

        if (types is null) MissingMember("types");
        if (ctors is null) MissingMember("ctors");
        if (recs is null) MissingMember("recs");
        // Lean takes a group with nothing in it, and it declares nothing.
        if (_asLean && types is [] && ctors is [] && recs is []) return null;
        Require(types is { Count: > 0 }, "An inductive declaration has no types.");
        return new ExportedInductive([.. types!], [.. ctors ?? []], [.. recs ?? []]);
    }

    private bool HasFeatures => LeanProfile.Renovated && _metadata?.FormatVersion == "3.2.0";

    private InductiveType ReadInductiveType(ref Utf8JsonReader r)
    {
        int name = -1, type = -1;
        long numParams = -1, numIndices = -1, numNested = -1;
        NameId[]? lp = null, all = null, ctors = null;
        bool? isRec = null, isUnsafe = null, isReflexive = null;
        bool? imp = null, k = null, projections = null, eta = null, large = null;

        while (NextProperty(ref r, out string p))
        {
            switch (p)
            {
                case "name": name = ReadInt(ref r); break;
                case "type": type = ReadInt(ref r); break;
                case "levelParams": lp = ReadNameArray(ref r); break;
                case "all": all = ReadNameArray(ref r); break;
                case "ctors": ctors = ReadNameArray(ref r); break;
                case "numParams": numParams = ReadInt(ref r); break;
                case "numIndices": numIndices = ReadInt(ref r); break;
                case "numNested": numNested = ReadInt(ref r); break;
                case "isRec": isRec = ReadBool(ref r); break;
                case "isUnsafe": isUnsafe = ReadBool(ref r); break;
                case "isImpredicative" when HasFeatures: imp = ReadBool(ref r); break;
                case "isK" when HasFeatures: k = ReadBool(ref r); break;
                case "hasProjections" when HasFeatures: projections = ReadBool(ref r); break;
                case "hasEta" when HasFeatures: eta = ReadBool(ref r); break;
                case "hasLargeElim" when HasFeatures: large = ReadBool(ref r); break;
                case "isReflexive" when !HasFeatures: isReflexive = ReadBool(ref r); break;
                default: throw Error(ExportErrorCode.UnknownProperty, $"Unexpected '{p}' on an inductive type.");
            }
        }

        Require(name >= 0 && type >= 0 && numParams >= 0 && numIndices >= 0,
            "An inductive type is missing a required field.");
        bool declaredUnsafe = Stated(isUnsafe, "isUnsafe");
        CheckSafety(declaredUnsafe);
        if (numNested < 0) MissingMember("numNested");
        InductiveFeatures? features = null;
        if (HasFeatures)
        {
            Require(imp.HasValue && k.HasValue && projections.HasValue && eta.HasValue && large.HasValue,
                "An inductive type is missing a feature flag.");
            features = new InductiveFeatures(imp == true, k == true, projections == true, eta == true, large == true);
        }
        return new InductiveType(ResolveName(name), Stated(lp, "levelParams"), ResolveExpr(type), (uint)numParams, (uint)numIndices,
            Stated(all, "all"), Stated(ctors, "ctors"), (uint)Math.Max(numNested, 0), Stated(isRec, "isRec"), declaredUnsafe,
            HasFeatures ? false : Stated(isReflexive, "isReflexive"), features);
    }

    private ConstructorInfo ReadConstructor(ref Utf8JsonReader r)
    {
        int name = -1, type = -1, induct = -1;
        long cidx = -1, numParams = -1, numFields = -1;
        NameId[]? lp = null;
        bool? isUnsafe = null;

        while (NextProperty(ref r, out string p))
        {
            switch (p)
            {
                case "name": name = ReadInt(ref r); break;
                case "type": type = ReadInt(ref r); break;
                case "induct": induct = ReadInt(ref r); break;
                case "levelParams": lp = ReadNameArray(ref r); break;
                case "cidx": cidx = ReadInt(ref r); break;
                case "numParams": numParams = ReadInt(ref r); break;
                case "numFields": numFields = ReadInt(ref r); break;
                case "isUnsafe": isUnsafe = ReadBool(ref r); break;
                default: throw Error(ExportErrorCode.UnknownProperty, $"Unexpected '{p}' on a constructor.");
            }
        }

        Require(name >= 0 && type >= 0 && induct >= 0 && cidx >= 0 && numParams >= 0 && numFields >= 0,
            "A constructor is missing a required field.");
        bool declaredUnsafe = Stated(isUnsafe, "isUnsafe");
        CheckSafety(declaredUnsafe);
        return new ConstructorInfo(ResolveName(name), Stated(lp, "levelParams"), ResolveExpr(type), ResolveName(induct),
            (uint)cidx, (uint)numParams, (uint)numFields, declaredUnsafe);
    }

    private RecursorInfo ReadRecursor(ref Utf8JsonReader r)
    {
        int name = -1, type = -1;
        long numParams = -1, numIndices = -1, numMotives = -1, numMinors = -1;
        NameId[]? lp = null, all = null;
        List<RecursorRule>? rules = null;
        bool? k = null, isUnsafe = null;

        while (NextProperty(ref r, out string p))
        {
            switch (p)
            {
                case "name": name = ReadInt(ref r); break;
                case "type": type = ReadInt(ref r); break;
                case "levelParams": lp = ReadNameArray(ref r); break;
                case "all": all = ReadNameArray(ref r); break;
                case "numParams": numParams = ReadInt(ref r); break;
                case "numIndices": numIndices = ReadInt(ref r); break;
                case "numMotives": numMotives = ReadInt(ref r); break;
                case "numMinors": numMinors = ReadInt(ref r); break;
                case "k": k = ReadBool(ref r); break;
                case "isUnsafe": isUnsafe = ReadBool(ref r); break;
                case "rules":
                    ExpectStartArray(ref r);
                    rules = [];
                    while (StartOfArrayElement(ref r)) rules.Add(ReadRule(ref r));
                    break;
                default: throw Error(ExportErrorCode.UnknownProperty, $"Unexpected '{p}' on a recursor.");
            }
        }

        Require(name >= 0 && type >= 0 && numParams >= 0 && numIndices >= 0 && numMotives >= 0 && numMinors >= 0,
            "A recursor is missing a required field.");
        if (rules is null) MissingMember("rules");
        bool declaredUnsafe = Stated(isUnsafe, "isUnsafe");
        CheckSafety(declaredUnsafe);
        return new RecursorInfo(ResolveName(name), Stated(lp, "levelParams"), ResolveExpr(type), Stated(all, "all"),
            (uint)numParams, (uint)numIndices, (uint)numMotives, (uint)numMinors, [.. rules ?? []], Stated(k, "k"), declaredUnsafe);
    }

    private RecursorRule ReadRule(ref Utf8JsonReader r)
    {
        int ctor = -1, rhs = -1;
        long nfields = -1;

        while (NextProperty(ref r, out string p))
        {
            switch (p)
            {
                case "ctor": ctor = ReadInt(ref r); break;
                case "nfields": nfields = ReadInt(ref r); break;
                case "rhs": rhs = ReadInt(ref r); break;
                default: throw Error(ExportErrorCode.UnknownProperty, $"Unexpected '{p}' on a recursor rule.");
            }
        }

        Require(ctor >= 0 && nfields >= 0 && rhs >= 0, "A recursor rule is missing a required field.");
        return new RecursorRule(ResolveName(ctor), (uint)nfields, ResolveExpr(rhs));
    }

    // ---- primitives ------------------------------------------------------

    private bool NextProperty(ref Utf8JsonReader r, out string prop)
    {
        if (!r.Read() || r.TokenType == JsonTokenType.EndObject)
        {
            prop = string.Empty;
            return false;
        }

        if (r.TokenType != JsonTokenType.PropertyName)
            throw Error(ExportErrorCode.MalformedJson, $"Expected a property name, found {r.TokenType}.");

        prop = PropertyName(ref r);
        return true;
    }

    /// <summary>
    /// The current property name, decoded once per distinct spelling rather than once per
    /// occurrence.
    /// </summary>
    /// <remarks>
    /// The general reader scans for the record kind and then parses the payload. An export
    /// uses a few dozen property names, so decoding every occurrence into a new string was
    /// most of the reader's allocation. A slot answers only when its bytes equal the current
    /// ones. Escaped names are decoded because their raw bytes differ from their text.
    /// </remarks>
    private string PropertyName(ref Utf8JsonReader r)
    {
        if (r.ValueIsEscaped || r.HasValueSequence) return DecodeText(ref r);

        ReadOnlySpan<byte> raw = r.ValueSpan;
        uint hash = 2166136261;
        foreach (byte b in raw) hash = (hash ^ b) * 16777619;

        ref PropertyNameSlot slot = ref _propertyNames[hash & (PropertyNameSlots - 1)];
        if (slot.Text is not null && raw.SequenceEqual(slot.Utf8)) return slot.Text;

        string text = DecodeText(ref r);
        slot = new PropertyNameSlot(raw.ToArray(), text);
        return text;
    }

    private readonly record struct PropertyNameSlot(byte[] Utf8, string Text);

    private const int PropertyNameSlots = 256;
    private readonly PropertyNameSlot[] _propertyNames = new PropertyNameSlot[PropertyNameSlots];

    private void ExpectStartObject(ref Utf8JsonReader r)
    {
        if (!r.Read() || r.TokenType != JsonTokenType.StartObject)
            throw Error(ExportErrorCode.WrongPropertyType, "Expected an object.");
    }

    private void ExpectStartArray(ref Utf8JsonReader r)
    {
        if (!r.Read() || r.TokenType != JsonTokenType.StartArray)
            throw Error(ExportErrorCode.WrongPropertyType, "Expected an array.");
    }

    /// <summary>Advances to the next array element, returning false at the end of the array.</summary>
    private bool StartOfArrayElement(ref Utf8JsonReader r)
    {
        if (!r.Read()) throw Error(ExportErrorCode.MalformedJson, "Unterminated array.");
        if (r.TokenType == JsonTokenType.EndArray) return false;
        if (r.TokenType != JsonTokenType.StartObject)
            throw Error(ExportErrorCode.WrongPropertyType, "Expected an object inside an array.");
        return true;
    }

    private int ReadInt(ref Utf8JsonReader r)
    {
        if (!r.Read()) throw Error(ExportErrorCode.MalformedJson, "Expected a value.");
        return GetInt(ref r);
    }

    private int GetInt(ref Utf8JsonReader r)
    {
        if (r.TokenType != JsonTokenType.Number)
            throw Error(ExportErrorCode.WrongPropertyType, $"Expected a number, found {r.TokenType}.");
        if (r.TryGetInt32(out int v) && v >= 0) return v;
        if (TryGetNatural(ref r, out BigInteger number) && number <= int.MaxValue) return (int)number;
        throw Error(ExportErrorCode.IndexOutOfRange, "Expected a non-negative 32-bit integer.");
    }

    // The number a record gives itself. Lean before format 3.2 takes any natural number here. A
    // larger one than the tables can hold says nothing against the file, so it is left undecided.
    private int ReadIndex(ref Utf8JsonReader r)
    {
        if (!r.Read()) throw Error(ExportErrorCode.MalformedJson, "Expected a value.");
        if (_asLean && !_sequential && r.TokenType == JsonTokenType.Number && !r.TryGetInt32(out _)
            && TryGetNatural(ref r, out BigInteger number) && number > int.MaxValue)
            throw Error(ExportErrorCode.TermTableFull, "A record has a number of 2147483648 or more.");
        return GetInt(ref r);
    }

    // A field number of a projection may be any natural number. No structure has as many fields as
    // the largest number kept here, so a larger one is ill-typed just like it wherever it is used.
    private int ReadFieldNumber(ref Utf8JsonReader r)
    {
        if (!r.Read()) throw Error(ExportErrorCode.MalformedJson, "Expected a value.");
        return r.TokenType == JsonTokenType.Number && !r.TryGetInt32(out _)
            && TryGetNatural(ref r, out BigInteger number) && number > int.MaxValue ? int.MaxValue : GetInt(ref r);
    }

    // The number at the reader's place, of any size, as Lean takes it. Before format 3.2 that is also
    // one with an exponent: 1e0 is 1 and 1.5e1 is 15, but 1.0 and 10e-1 are no natural numbers, and
    // an exponent is at most 100000.
    private bool TryGetNatural(ref Utf8JsonReader r, out BigInteger number)
    {
        number = default;
        ReadOnlySpan<byte> text = r.ValueSpan;
        if ((_format32 || !_asLean) && text.IndexOfAny((byte)'.', (byte)'e', (byte)'E') >= 0) return false;
        bool minus = text[0] == (byte)'-';
        if (minus) text = text[1..];
        int shift = 0;
        int e = text.IndexOfAny((byte)'e', (byte)'E');
        if (e >= 0)
        {
            ReadOnlySpan<byte> exponent = text[(e + 1)..];
            bool down = exponent[0] == (byte)'-';
            if (exponent[0] is (byte)'-' or (byte)'+') exponent = exponent[1..];
            exponent = exponent.TrimStart((byte)'0');
            if (exponent.Length > 6) return false;
            foreach (byte digit in exponent) shift = shift * 10 + (digit - '0');
            if (shift > 100000 || (down && shift > 0)) return false;
            text = text[..e];
        }
        int point = text.IndexOf((byte)'.');
        int decimals = point < 0 ? 0 : text.Length - point - 1;
        if (decimals > shift) return false;
        string digits = Encoding.ASCII.GetString(text).Replace(".", "", StringComparison.Ordinal);
        number = BigInteger.Parse(digits, NumberStyles.None, CultureInfo.InvariantCulture) * BigInteger.Pow(10, shift - decimals);
        return !minus || number.IsZero;
    }

    // A natural number of any size.
    private BigInteger ReadNatural(ref Utf8JsonReader r)
    {
        if (!r.Read()) throw Error(ExportErrorCode.MalformedJson, "Expected a value.");
        if (r.TokenType != JsonTokenType.Number)
            throw Error(ExportErrorCode.WrongPropertyType, $"Expected a number, found {r.TokenType}.");
        if (r.TryGetInt64(out long v) && v >= 0) return v;
        string digits = Encoding.ASCII.GetString(r.HasValueSequence ? r.ValueSequence.ToArray() : r.ValueSpan);
        if (!BigInteger.TryParse(digits, NumberStyles.None, CultureInfo.InvariantCulture, out BigInteger number)
            && !TryGetNatural(ref r, out number))
            throw Error(ExportErrorCode.InvalidLiteral, "Expected a natural number.");
        return number;
    }

    private (int, int) ReadIntPair(ref Utf8JsonReader r)
    {
        ExpectStartArray(ref r);
        int a = ReadInt(ref r);
        int b = ReadInt(ref r);
        if (!r.Read() || r.TokenType != JsonTokenType.EndArray)
            throw Error(ExportErrorCode.WrongPropertyType, "Expected exactly two elements.");
        return (a, b);
    }

    private static readonly SearchValues<char> HexDigits = SearchValues.Create("0123456789abcdef");

    // Lean's byte_array_lit_data is Array.mk (List.cons (UInt8.ofNat b) ...).
    // Elaborate to ordinary checked terms, with no reduction rule for an
    // unverified primitive. The annotation also checks the literal's type.
    private ExprId ReadByteArray(ref Utf8JsonReader r)
    {
        string hex = ReadString(ref r);
        if ((hex.Length & 1) != 0 || hex.AsSpan().ContainsAnyExcept(HexDigits))
            throw Error(ExportErrorCode.InvalidLiteral, "Expected pairs of lowercase hexadecimal digits.");

        ExprId u8 = _exprs.Const(_names.FromParts("UInt8"), []);
        ExprId ofNat = _exprs.Const(_names.FromParts("UInt8", "ofNat"), []);
        ExprId AtByte(string type, string ctor) =>
            _exprs.App(_exprs.Const(_names.FromParts(type, ctor), [LevelArena.Zero]), u8);
        ExprId cons = AtByte("List", "cons");
        ExprId bytes = AtByte("List", "nil");
        static int Digit(char c) => c <= '9' ? c - '0' : c - 'a' + 10;
        for (int i = hex.Length - 2; i >= 0; i -= 2)
        {
            int b = Digit(hex[i]) * 16 + Digit(hex[i + 1]);
            bytes = _exprs.App(_exprs.App(cons, _exprs.App(ofNat, _exprs.NatLit(b))), bytes);
        }
        ExprId data = _exprs.App(AtByte("Array", "mk"), bytes);
        ExprId value = _exprs.App(_exprs.Const(_names.FromParts("ByteArray", "mk"), []), data);
        return _exprs.Let(NameId.Anonymous, _exprs.Const(_names.FromParts("ByteArray"), []), value, _exprs.BVar(0));
    }

    private string DecodeText(ref Utf8JsonReader r)
    {
        try { return r.GetString()!; }
        catch (InvalidOperationException) when (r.TokenType is JsonTokenType.PropertyName or JsonTokenType.String)
        {
            throw Error(ExportErrorCode.MalformedJson, "Invalid UTF-8 or unpaired surrogate in JSON text.");
        }
    }

    private string ReadString(ref Utf8JsonReader r)
    {
        if (!r.Read() || r.TokenType != JsonTokenType.String)
            throw Error(ExportErrorCode.WrongPropertyType, "Expected a string.");
        return DecodeText(ref r);
    }

    private bool ReadBool(ref Utf8JsonReader r)
    {
        if (!r.Read() || r.TokenType is not (JsonTokenType.True or JsonTokenType.False))
            throw Error(ExportErrorCode.WrongPropertyType, "Expected a boolean.");
        return r.TokenType == JsonTokenType.True;
    }

    private BigInteger ReadBigInteger(ref Utf8JsonReader r)
    {
        // Nat literals are strings precisely because they are unbounded.
        string s = ReadString(ref r);
        // Lean before format 3.2 takes single underscores between digits.
        string digits = _format32 || s.StartsWith('_') || s.EndsWith('_') || s.Contains("__", StringComparison.Ordinal)
            ? s : s.Replace("_", "", StringComparison.Ordinal);
        // Digits and nothing else: the parser below would take zero characters after them.
        if (digits.Length == 0 || digits.AsSpan().ContainsAnyExceptInRange('0', '9'))
            throw Error(ExportErrorCode.InvalidLiteral, $"'{s}' is not a natural number literal.");
        return BigInteger.Parse(digits, NumberStyles.None, CultureInfo.InvariantCulture);
    }

    private NameId[] ReadNameArray(ref Utf8JsonReader r)
    {
        ExpectStartArray(ref r);
        List<NameId> result = [];
        while (r.Read() && r.TokenType != JsonTokenType.EndArray)
            result.Add(ResolveName(GetInt(ref r)));
        return [.. result];
    }

    private ReducibilityHint ReadHints(ref Utf8JsonReader r)
    {
        if (!r.Read()) throw Error(ExportErrorCode.MalformedJson, "Expected a hints value.");

        if (r.TokenType == JsonTokenType.String)
        {
            string s = DecodeText(ref r);
            return s switch
            {
                "opaque" => ReducibilityHint.Opaque,
                "abbrev" => ReducibilityHint.Abbrev,
                _ => throw Error(ExportErrorCode.InvalidEnumValue, $"'{s}' is not a reducibility hint."),
            };
        }

        if (r.TokenType != JsonTokenType.StartObject)
            throw Error(ExportErrorCode.WrongPropertyType, "Expected a hints string or object.");

        uint height = 0;
        bool saw = false;
        while (NextProperty(ref r, out string p))
        {
            // Lean keeps a height in 32 bits, and takes any natural number modulo 2^32.
            if (p == "regular") { height = (uint)(ReadNatural(ref r) & uint.MaxValue); saw = true; }
            else throw Error(ExportErrorCode.UnknownProperty, $"Unexpected '{p}' in hints.");
        }

        if (!saw) throw Error(ExportErrorCode.MissingProperty, "A hints object is missing 'regular'.");
        return ReducibilityHint.Regular(height);
    }

    // Lean asks for every member of a record. A format-only reader takes the usual value.
    private void MissingMember(string member)
    {
        if (_asLean) throw Error(ExportErrorCode.MissingProperty, $"A record is missing '{member}'.");
    }

    private NameId[] Stated(NameId[]? names, string member)
    {
        if (names is null) MissingMember(member);
        return names ?? [];
    }

    private bool Stated(bool? flag, string member)
    {
        if (flag is null) MissingMember(member);
        return flag == true;
    }

    // The data of an annotation, which is not kept. Lean wants an object, and in format 3.2 whole
    // numbers without an exponent and well-formed text in it.
    private void SkipAnnotation(ref Utf8JsonReader r)
    {
        ExpectStartObject(ref r);
        if (!_format32) { r.Skip(); return; }
        int depth = r.CurrentDepth;
        while (r.Read() && (r.TokenType != JsonTokenType.EndObject || r.CurrentDepth != depth))
        {
            if (r.TokenType is JsonTokenType.PropertyName or JsonTokenType.String) DecodeText(ref r);
            else if (r.TokenType == JsonTokenType.Number && r.ValueSpan.IndexOfAny((byte)'.', (byte)'e', (byte)'E') >= 0)
                throw Error(ExportErrorCode.InvalidLiteral, "Expected a whole number without an exponent.");
        }
    }

    // A key inside an annotation before format 3.2. Lean reads half of a surrogate pair there as
    // the replacement character, and so two different halves are the same key.
    private static string AnnotationKey(ref Utf8JsonReader r)
    {
        string raw = Encoding.UTF8.GetString(r.ValueSpan);
        if (!r.ValueIsEscaped) return raw;
        var text = new StringBuilder(raw.Length);
        for (int i = 0; i < raw.Length; i++)
        {
            if (raw[i] != '\\') { text.Append(raw[i]); continue; }
            char escaped = raw[++i];
            if (escaped != 'u') text.Append(escaped switch { 'b' => '\b', 'f' => '\f', 'n' => '\n', 'r' => '\r', 't' => '\t', _ => escaped });
            else
            {
                text.Append((char)int.Parse(raw.AsSpan(i + 1, 4), NumberStyles.AllowHexSpecifier, CultureInfo.InvariantCulture));
                i += 4;
            }
        }
        return Encoding.Unicode.GetString(Encoding.Unicode.GetBytes(text.ToString()));
    }

    private void SkipValue(ref Utf8JsonReader r)
    {
        if (!r.Read()) throw Error(ExportErrorCode.MalformedJson, "Expected a value.");
        r.Skip();
    }

    private BinderInfo ParseBinderInfo(string s) => s switch
    {
        "default" => BinderInfo.Default,
        "implicit" => BinderInfo.Implicit,
        "strictImplicit" => BinderInfo.StrictImplicit,
        "instImplicit" => BinderInfo.InstImplicit,
        _ => throw Error(ExportErrorCode.InvalidEnumValue, $"'{s}' is not a binder annotation."),
    };

    private DefinitionSafety ParseSafety(string s) => s switch
    {
        "safe" => DefinitionSafety.Safe,
        "unsafe" => DefinitionSafety.Unsafe,
        "partial" => DefinitionSafety.Partial,
        _ => throw Error(ExportErrorCode.InvalidEnumValue, $"'{s}' is not a safety level."),
    };

    private QuotKind ParseQuotKind(string s) => s switch
    {
        "type" => QuotKind.Type,
        "ctor" => QuotKind.Ctor,
        "lift" => QuotKind.Lift,
        "ind" => QuotKind.Ind,
        _ => throw Error(ExportErrorCode.InvalidEnumValue, $"'{s}' is not a quotient constant kind."),
    };

    // ---- table discipline ------------------------------------------------

    private void CheckIndex<T>(int declared, IndexTable<T> table, string tableName)
    {
        if (declared < 0)
            throw Error(ExportErrorCode.IndexOutOfRange, $"Negative {tableName} index {declared}.");

        if (table.IsDefined(declared))
            throw Error(ExportErrorCode.DuplicateIndex, $"The {tableName} index {declared} is already defined.");

        if (_sequential && declared != table.DenseCount)
            throw Error(ExportErrorCode.NonSequentialIndex,
                $"Expected {tableName} index {table.DenseCount}, found {declared}.");
    }

    private NameId ResolveName(int index)
    {
        if (!_nameTable.TryGet(index, out NameId value))
            throw Error(ExportErrorCode.ForwardReference, $"Name index {index} is not yet defined.");
        return value;
    }

    private LevelId ResolveLevel(int index)
    {
        if (!_levelTable.TryGet(index, out LevelId value))
            throw Error(ExportErrorCode.ForwardReference, $"Level index {index} is not yet defined.");
        return value;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private ExprId ResolveExpr(int index)
    {
        if ((uint)index < (uint)_exprIdentityCount)
            return new ExprId((uint)index);
        if (index < _exprIdentityCount || !_exprTable.TryGet(index - _exprIdentityCount, out ExprId value))
            throw Error(ExportErrorCode.ForwardReference, $"Expression index {index} is not yet defined.");
        if (_annotated is not null && _annotated.Contains(index)) _metAnnotation = true;
        return value;
    }

    /// <summary>
    /// The indices a file has defined so far in one of its three tables.
    /// </summary>
    /// <remarks>
    /// Before format 3.2 an index only has to be unused when it is defined and defined before it is
    /// referred to. Real exporters number consecutively, so the consecutive run lives in a list;
    /// an index beyond it is kept aside rather than padded up to, because a single record naming
    /// index two billion would otherwise ask for eight gigabytes of nothing. A gap is never a
    /// defined entry: referring to one is a forward reference like any other.
    /// </remarks>
    private sealed class IndexTable<T>
    {
#if DIESIS_V5
        private T[] _items = new T[16];
        private int _count;
#else
        private readonly List<T> _dense = [];
#endif
        private Dictionary<int, T>? _sparse;

        public IndexTable() { }

        public IndexTable(T first) => AppendDense(first);

#if DIESIS_V5
        /// <summary>The length of the consecutive run starting at zero.</summary>
        public int DenseCount => _count;
#else
        /// <summary>The length of the consecutive run starting at zero.</summary>
        public int DenseCount => _dense.Count;

        private void AppendDense(T value) => _dense.Add(value);
#endif

        public bool IsSequentialNext(int index) => _sparse is null && index == DenseCount;

        public bool IsDefined(int index)
            => (uint)index < (uint)DenseCount || (_sparse is not null && _sparse.ContainsKey(index));

#if DIESIS_V5
        public ReadOnlySpan<T> DenseSpan
        {
            [MethodImpl(MethodImplOptions.AggressiveInlining)]
            get => MemoryMarshal.CreateReadOnlySpan(ref MemoryMarshal.GetArrayDataReference(_items), _count);
        }

        /// <summary>
        /// The array with room for one more after the first <paramref name="count"/> items.
        /// </summary>
        public T[] DenseItems(int count)
        {
            if (count == _items.Length) Grow();
            return _items;
        }

        /// <summary>Takes in an item the caller has written at the end of <see cref="DenseItems"/>.</summary>
        public void SetDenseCount(int count) => _count = count;

        public void EnsureDenseCapacity(int capacity)
        {
            if (capacity > _items.Length) Array.Resize(ref _items, capacity);
        }

        [MethodImpl(MethodImplOptions.NoInlining)]
        private void Grow() => Array.Resize(ref _items, (int)Math.Min(Array.MaxLength, 2L * _items.Length));

        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public void AppendDense(T value)
        {
            int count = _count;
            if (count == _items.Length) Grow();
            _items[count] = value;
            _count = count + 1;
        }

        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public bool TryGet(int index, out T value)
        {
            if ((uint)index < (uint)_count)
            {
                value = Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(_items), (nint)(uint)index);
                return true;
            }

            return TryGetSparse(index, out value);
        }

        private bool TryGetSparse(int index, out T value)
        {
            if (_sparse is not null && _sparse.TryGetValue(index, out T? found))
            {
                value = found;
                return true;
            }

            value = default!;
            return false;
        }
#else
        public bool TryGet(int index, out T value)
        {
            if ((uint)index < (uint)_dense.Count)
            {
                value = _dense[index];
                return true;
            }

            if (_sparse is not null && _sparse.TryGetValue(index, out T? found))
            {
                value = found;
                return true;
            }

            value = default!;
            return false;
        }
#endif

        public void Define(int index, T value)
        {
            if (index != DenseCount)
            {
                (_sparse ??= []).Add(index, value);
                return;
            }

            AppendDense(value);
            while (_sparse is not null && _sparse.Remove(DenseCount, out T? next))
                AppendDense(next);
        }
    }

    private void CheckSafety(bool isUnsafe)
    {
        if (isUnsafe && _options.RejectUnsafe)
            throw Error(ExportErrorCode.InvalidEnumValue,
                "The export contains an unsafe declaration. Unsafe declarations bypass termination " +
                "checking and are not admitted to a checking run.");
    }

    private void Require(bool condition, string message)
    {
        if (!condition) throw Error(ExportErrorCode.MissingProperty, message);
    }

    private ExportFormatException Error(ExportErrorCode code, string message)
        => new(code, _line, message);

    /// <summary>
    /// Splits a stream into UTF-8 lines without materializing the file.
    /// </summary>
    /// <remarks>
    /// A Mathlib export runs to tens of gigabytes, so reading it into memory is not an
    /// option. The buffer slides and grows only when a single line exceeds it.
    /// </remarks>
    private sealed class LineSplitter(
        Stream stream,
        int maxLineBytes,
        Func<long> getLine,
        int initialSize = 1 << 20) : IDisposable
    {
        private readonly int _maxLineBytes = maxLineBytes;
        private readonly Func<long> _getLine = getLine;
        private byte[] _buffer = ArrayPool<byte>.Shared.Rent(
            Math.Min(initialSize, checked(maxLineBytes + 1)));
        private int _start;
        private int _end;
        private bool _eof;
        private bool _disposed;

        public bool TryReadLine(out ReadOnlySpan<byte> line)
        {
            while (true)
            {
                int nl = Array.IndexOf(_buffer, (byte)'\n', _start, _end - _start);
                if (nl >= 0)
                {
                    int stop = nl;
                    if (stop > _start && _buffer[stop - 1] == (byte)'\r') stop--;
                    EnsureLineFits(stop - _start);
                    line = _buffer.AsSpan(_start, stop - _start);
                    _start = nl + 1;
                    return true;
                }

                if (_eof)
                {
                    if (_start >= _end) { line = default; return false; }
                    int stop = _end;
                    if (stop > _start && _buffer[stop - 1] == (byte)'\r') stop--;
                    EnsureLineFits(stop - _start);
                    line = _buffer.AsSpan(_start, stop - _start);
                    _start = _end;
                    return true;
                }

                Refill();
            }
        }

        private void Refill()
        {
            if (_start > 0)
            {
                Buffer.BlockCopy(_buffer, _start, _buffer, 0, _end - _start);
                _end -= _start;
                _start = 0;
            }

            if (_end == _buffer.Length)
            {
                if (_buffer.Length > _maxLineBytes)
                    throw new ResourceLimitException(
                        "line-bytes",
                        _getLine() + 1,
                        _end,
                        _maxLineBytes,
                        "a single NDJSON record is larger than the configured line limit");

                int next = (int)Math.Min(
                    (long)_buffer.Length * 2,
                    (long)_maxLineBytes + 1);
                byte[] bigger = ArrayPool<byte>.Shared.Rent(next);
                Buffer.BlockCopy(_buffer, 0, bigger, 0, _end);
                ArrayPool<byte>.Shared.Return(_buffer);
                _buffer = bigger;
            }

            int read = stream.Read(_buffer, _end, _buffer.Length - _end);
            if (read == 0) _eof = true;
            else _end += read;
        }

        private void EnsureLineFits(int length)
        {
            if (length <= _maxLineBytes) return;
            throw new ResourceLimitException(
                "line-bytes",
                _getLine() + 1,
                length,
                _maxLineBytes,
                "a single NDJSON record is larger than the configured line limit");
        }

        public void Dispose()
        {
            if (_disposed) return;
            ArrayPool<byte>.Shared.Return(_buffer);
            _buffer = Array.Empty<byte>();
            _disposed = true;
        }
    }
}
