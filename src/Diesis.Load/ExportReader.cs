using System;
using System.Buffers;
using System.Buffers.Binary;
using System.Buffers.Text;
using System.Collections.Generic;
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

    /// <summary>Require the checker build's inputs. Format-only readers can inspect other toolchains.</summary>
    public bool RequireMatchingToolchain { get; init; }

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

    private readonly List<ExportedDeclaration> _decls = [];
    private ExportMetadata? _metadata;
    private long _line;

    public ExportReader(ExportReaderOptions? options = null)
    {
        _options = options ?? new ExportReaderOptions();
        if (_options.MaxLineBytes <= 0 || _options.MaxLineBytes >= int.MaxValue)
            throw new ArgumentOutOfRangeException(nameof(options), "MaxLineBytes must be between 1 and Int32.MaxValue - 1.");
        if (_options.ProgressIntervalBytes <= 0)
            throw new ArgumentOutOfRangeException(nameof(options), "ProgressIntervalBytes must be positive.");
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
            long expectedNodes = bytesToRead > 0
                ? bytesToRead / (bytesToRead >= 500_000_000L ? 63L : 59L)
                : 0L;
            _exprs.BeginBulkLoad(expectedNodes);
        }
        if (_options.ResourceBudget is null && bytesToRead >= (1 << 19))
        {
            int expectedNames = (int)Math.Min(bytesToRead >> 10, 1 << 21);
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
                    if (line.Length == 0) continue;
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
#if DIESIS_V5
        _runCount = -1;
        _nameRunCount = -1;
#endif

        if (bulkLoad) _exprs.CompactLoadedBlocks();
        return new ExportFile(_metadata, _names, _levels, _exprs, _decls);
    }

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
                    if (length == 0) continue;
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

    private readonly struct TailState(
        int length, Vector256<byte> expected, Vector256<byte> mask, Vector256<byte> step,
        Vector256<byte> carry10, Vector256<byte> carry100)
    {
        internal readonly int Length = length;
        internal readonly Vector256<byte> Expected = expected;
        internal readonly Vector256<byte> Mask = mask;
        internal readonly Vector256<byte> Step = step;
        internal readonly Vector256<byte> Carry10 = carry10;
        internal readonly Vector256<byte> Carry100 = carry100;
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
        expBuf.Clear();
        maskBuf.Clear();
        stepBuf.Clear();
        carryBuf.Clear();
        carry100Buf.Clear();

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

        return new TailState(
            len,
            Vector256.Create((ReadOnlySpan<byte>)expBuf),
            Vector256.Create((ReadOnlySpan<byte>)maskBuf),
            Vector256.Create((ReadOnlySpan<byte>)stepBuf),
            Vector256.Create((ReadOnlySpan<byte>)carryBuf),
            Vector256.Create((ReadOnlySpan<byte>)carry100Buf));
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
    private static uint SupportOverflowAt(uint id, uint supBlockBase, uint[]? curSupport, uint[]?[] supportBlocks)
    {
        uint off = id - supBlockBase;
        if (curSupport is not null && off < (uint)curSupport.Length)
            return curSupport[off];
        uint[]? block = supportBlocks[id >> 18];
        if (block is null) return 0u;
        uint o = id & 0x3FFFFu;
        return block.Length == (1 << 18) ? block[o] : ExprArena.PackedSupportAt(block, o);
    }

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
        internal Node[][] Blocks;
        internal Node[]? Contiguous;
        internal Node[] CurNodes;
        internal uint[]?[] SupportBlocks;
        internal uint[]? CurSupport;
        internal uint BlockBase;
        internal uint SupBlockBase;
        internal int BlockEnd;
        internal int Pos;
        internal int IdCount;
        internal int IndexLength;
        internal int TailLen;
        internal int LastDigit;
        internal int TensDigit;
        internal int HundredsDigit;
        internal Vector256<byte> TailExpected;
        internal Vector256<byte> TailMask;
        internal Vector256<byte> TailStep;
        internal Vector256<byte> TailCarry10;
        internal Vector256<byte> TailCarry100;
    }

    private int ConsumeRun(byte[] buf, int pos, int end, int maxLineBytes)
    {
        // No line entered here is as long as 128 bytes, so no line limit that is at least that
        // is reached; a smaller one is left to the scanner that checks every line.
        ExprArena exprs = _exprs;
        int idCount = _exprIdentityCount;
        if (!Avx2.IsSupported || maxLineBytes < 128 || _exprIdentityLocked
            || exprs.Count != idCount || !exprs.CanAppendBulkLean)
            return pos;

        // Every line's own index is the next one, so its trailing `},"ie":<id>}\n` (up to 17
        // bytes for an 8-digit index) is validated in one Vector256 compare and incremented in
        // place between lines.
        if (_runCount != idCount)
        {
            if (DecimalLength(idCount) > 8) return pos;
            TailState init = MakeAppTail(idCount);
            _runCount = idCount;
            _runLength = init.Length;
            _runTailExpected = init.Expected;
            _runTailMask = init.Mask;
            _runTailStep = init.Step;
            _runTailCarry10 = init.Carry10;
            _runTailCarry100 = init.Carry100;
            _runDigit = idCount % 10;
            _runTensDigit = (idCount / 10) % 10;
            _runHundredsDigit = (idCount / 100) % 10;
        }

        int firstId = idCount;

        ExprArena.BulkCursor cursor = exprs.GetBulkCursor();
        if (cursor.CurNodes is null) return pos;
        RunBulkState st = new()
        {
            Blocks = cursor.Blocks!,
            Contiguous = cursor.Contiguous,
            CurNodes = cursor.CurNodes,
            SupportBlocks = cursor.SupportBlocks!,
            CurSupport = cursor.CurSupport,
            BlockBase = cursor.BlockBase,
            SupBlockBase = cursor.SupBlockBase,
            BlockEnd = cursor.BlockEnd,
            Pos = pos,
            IdCount = idCount,
            IndexLength = _runLength,
            TailLen = 9 + _runLength,
            LastDigit = _runDigit,
            TensDigit = _runTensDigit,
            HundredsDigit = _runHundredsDigit,
            TailExpected = _runTailExpected,
            TailMask = _runTailMask,
            TailStep = _runTailStep,
            TailCarry10 = _runTailCarry10,
            TailCarry100 = _runTailCarry100,
        };

        ref byte bufBase = ref MemoryMarshal.GetArrayDataReference(buf);
        ref Node nodesBase = ref MemoryMarshal.GetArrayDataReference(st.CurNodes);
        int limit = end - 128;

        while (st.Pos <= limit)
        {
            byte c2 = Unsafe.Add(ref bufBase, st.Pos + 2);
            if (st.IndexLength <= 8 && st.IdCount < st.BlockEnd)
            {
                if (st.BlockBase == 0u)
                {
                    if (c2 is (byte)'a' or (byte)'f' || (c2 == (byte)'i' && Unsafe.Add(ref bufBase, st.Pos + 3) == (byte)'e'))
                    {
                        if (ConsumeTermRunFast(_nameTable.DenseSpan, ref bufBase, limit, ref nodesBase, ref st))
                            goto carry;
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
                    if (c2 == (byte)'a')
                    {
                        if (ConsumeAppRunTail(ref bufBase, limit, ref MemoryMarshal.GetArrayDataReference(contig), ref nodesBase, ref st))
                            goto carry;
                        if (st.Pos > limit) break;
                        c2 = Unsafe.Add(ref bufBase, st.Pos + 2);
                    }
                    if (c2 == (byte)'f' || (c2 == (byte)'i' && Unsafe.Add(ref bufBase, st.Pos + 3) == (byte)'e'))
                    {
                        if (ConsumeBinderRunTail(_nameTable.DenseSpan, ref bufBase, limit, ref MemoryMarshal.GetArrayDataReference(contig), ref nodesBase, ref st))
                            goto carry;
                        if (st.Pos > limit) break;
                        c2 = Unsafe.Add(ref bufBase, st.Pos + 2);
                        if (c2 == (byte)'a') continue;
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
                if (TryConsumePlainDeclInPlace(buf.AsSpan(st.Pos, end - st.Pos), ref st.Pos, st.Pos, maxLineBytes))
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
            if (++st.LastDigit == 10)
            {
                // The next index has one more digit, or a carry into the digits before.
                st.LastDigit = 0;
                if (++st.TensDigit < 10 && st.IndexLength >= 2)
                {
                    st.TailExpected += st.TailCarry10;
                }
                else if (st.TensDigit == 10 && ++st.HundredsDigit < 10 && st.IndexLength >= 3)
                {
                    st.TensDigit = 0;
                    st.TailExpected += st.TailCarry100;
                }
                else
                {
                    int nextLength = DecimalLength(st.IdCount);
                    if (nextLength > 8)
                    {
                        // Nothing is kept: the next call starts again from the count.
                        _runCount = -1;
                        break;
                    }

                    TailState next = MakeAppTail(st.IdCount);
                    st.IndexLength = next.Length;
                    st.TailExpected = next.Expected;
                    st.TailMask = next.Mask;
                    st.TailStep = next.Step;
                    st.TailCarry10 = next.Carry10;
                    st.TailCarry100 = next.Carry100;
                    _runTailCarry10 = next.Carry10;
                    _runTailCarry100 = next.Carry100;
                    st.TailLen = 9 + next.Length;
                    st.TensDigit = (st.IdCount / 10) % 10;
                    st.HundredsDigit = (st.IdCount / 100) % 10;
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
                _runTailStep = st.TailStep;
                _runLength = st.IndexLength;
                _runDigit = st.LastDigit;
                _runTensDigit = st.TensDigit;
                _runHundredsDigit = st.HundredsDigit;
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
                ? SupportOverflowAt(fn, st.SupBlockBase, st.CurSupport, st.SupportBlocks)
                : ExprArena.InlineOrSmallOverflowMask(fnF, fnLoose);
            uint sArg = (argF & 0x83E0) == 0x83E0
                ? SupportOverflowAt(arg, st.SupBlockBase, st.CurSupport, st.SupportBlocks)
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

    // Each pair of decimal widths gives one layout of the bytes at offsets 4..35.
    // A byte x is valid iff (byte)(x - Lower) <= Range. Literal punctuation has
    // range zero, multi-digit numbers must start at '1', and bytes belonging to
    // the separately validated tail have range 255.
    [StructLayout(LayoutKind.Sequential, Size = 128)]
    private struct AppLayout
    {
        internal Vector256<byte> Lower;
        internal Vector256<byte> Range;
        internal Vector128<byte> Digits;
        internal nint ArgEnd;
        internal nint Tail;
    }

    // Bit i says that the byte at offset 4 + i is above '9' as a signed byte. The high byte
    // of the product tells the 64 pairs of widths apart when the line's own index has at
    // least three digits. This is only a prediction: every slot describes a real layout, and every byte
    // is checked against the one chosen.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static uint AppSlot(uint above) => unchecked(above * 0x542D5165u) >> 24;

    private static class AppLayouts
    {
        internal static readonly AppLayout[] Table = Build();

        private static AppLayout[] Build()
        {
            var table = new AppLayout[256];
            Span<byte> lower = stackalloc byte[32];
            Span<byte> range = stackalloc byte[32];
            for (int arg = 1; arg <= 8; arg++)
            {
                for (int fn = 1; fn <= 8; fn++)
                {
                    lower.Clear();
                    range.Clear();
                    "p\":{\"arg\":"u8.CopyTo(lower);
                    int second = 10 + arg + 6;
                    ",\"fn\":"u8.CopyTo(lower[(10 + arg)..]);
                    SetNumber(lower, range, 10, arg);
                    SetNumber(lower, range, second, fn);
                    range[(second + fn)..].Fill(255);
                    var layout = new AppLayout
                    {
                        Lower = Vector256.Create((ReadOnlySpan<byte>)lower),
                        Range = Vector256.Create((ReadOnlySpan<byte>)range),
                        Digits = Vector128.Create(DigitMasks[fn - 1], DigitMasks[arg - 1]).AsByte(),
                        ArgEnd = 14 + arg,
                        Tail = 20 + arg + fn,
                    };
                    if (arg == 1 && fn == 1) Array.Fill(table, layout);
                    // The letters and the colon after arg, then those of the tail with an index
                    // of three to eight digits and its closing brace.
                    uint head = 0x2EDu | (0x2Cu << (10 + arg));
                    int tail = 16 + arg + fn;
                    for (int index = 3; index <= 8; index++)
                    {
                        ulong after = 0x59UL | (1UL << (7 + index)) | (1UL << (9 + index)) | (0x1CUL << (9 + index));
                        table[AppSlot(head | (uint)(after << tail))] = layout;
                    }
                }
            }
            return table;
        }

        private static void SetNumber(Span<byte> lower, Span<byte> range, int start, int width)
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

    // Zero-call leaf inner loop for canonical `{"app":...}` records in the partial tail block
    // immediately following the contiguous loaded array (BlockBase == Contiguous.Length).
    [MethodImpl(MethodImplOptions.NoInlining)]
    private static bool ConsumeAppRunTail(
        ref byte bufBase,
        int limit,
        ref Node contigBase,
        ref Node curBase,
        ref RunBulkState st)
    {
        ref byte line = ref Unsafe.Add(ref bufBase, st.Pos);
        ref byte limitRef = ref Unsafe.Add(ref bufBase, limit);
        nint idCount = st.IdCount;
        nuint blockBase = st.BlockBase;
        int remDigits = 10 - st.LastDigit;
        ref Node dst = ref Unsafe.Add(ref curBase, (nint)((nuint)idCount - blockBase));
        ref ulong masksBase = ref MemoryMarshal.GetReference(DigitMasks);
        Vector256<byte> tailExp = st.TailExpected;
        Vector256<byte> tailMask = st.TailMask;
        Vector256<byte> tailStep = st.TailStep;

        Vector128<byte> appHeadVec = Vector128.Create(
            (byte)'{', (byte)'"', (byte)'a', (byte)'p', (byte)'p', (byte)'"', (byte)':', (byte)'{',
            (byte)'"', (byte)'a', (byte)'r', (byte)'g', (byte)'"', (byte)':', (byte)0, (byte)0);
        Vector128<byte> appHeadMask = Vector128.Create(
            (byte)0xFF, (byte)0xFF, (byte)0xFF, (byte)0xFF, (byte)0xFF, (byte)0xFF, (byte)0xFF, (byte)0xFF,
            (byte)0xFF, (byte)0xFF, (byte)0xFF, (byte)0xFF, (byte)0xFF, (byte)0xFF, (byte)0x00, (byte)0x00);
        Vector256<byte> vec0x50 = Vector256.Create((byte)0x50);
        Vector256<sbyte> vecNeg119 = Vector256.Create((sbyte)-119);
        Vector128<sbyte> mul10 = Vector128.Create((sbyte)10, 1, 10, 1, 10, 1, 10, 1, 10, 1, 10, 1, 10, 1, 10, 1);
        Vector128<short> mul100 = Vector128.Create((short)100, 1, 100, 1, 100, 1, 100, 1);
        Vector128<int> mul10000 = Vector128.Create(10_000, 1, 10_000, 1);

        bool needsCarry = false;
        while (!Unsafe.IsAddressGreaterThan(ref line, ref limitRef) && (int)idCount < st.BlockEnd)
        {
            if (!Sse41.TestZ(Vector128.LoadUnsafe(ref line) ^ appHeadVec, appHeadMask))
                break;

            Vector256<byte> fields = Vector256.LoadUnsafe(ref line, 14);
            uint nonDigits = Vector256.GreaterThan((fields + vec0x50).AsSByte(), vecNeg119).ExtractMostSignificantBits();

            nint n1 = BitOperations.TrailingZeroCount(nonDigits);
            nint p = 14 + n1;
            nint n2 = BitOperations.TrailingZeroCount(nonDigits >> ((int)n1 + 6));
            if (((uint)(n1 - 1) | (uint)(n2 - 1)) > 7u) break;

            ulong sepWord = Unsafe.ReadUnaligned<ulong>(ref Unsafe.Add(ref line, p));
            if ((sepWord << 16) != AppSepFnShifted) break;

            if (Unsafe.Add(ref line, 14) == (byte)'0' && n1 != 1) break;
            if (Unsafe.Add(ref line, p + 6) == (byte)'0' && n2 != 1) break;

            nint pEnd = p + 6 + n2;
            if (!Avx.TestZ(Vector256.LoadUnsafe(ref line, (nuint)pEnd) ^ tailExp, tailMask))
                break;

            ulong wArg = Unsafe.ReadUnaligned<ulong>(ref Unsafe.Add(ref line, p - 8)) & Unsafe.Add(ref masksBase, n1 - 1);
            ulong wFn = Unsafe.ReadUnaligned<ulong>(ref Unsafe.Add(ref line, pEnd - 8)) & Unsafe.Add(ref masksBase, n2 - 1);
            Vector128<byte> vDigits = Vector128.Create(wFn, wArg).AsByte();
            Vector128<short> pairs = Ssse3.MultiplyAddAdjacent(vDigits, mul10);
            Vector128<int> quads = Sse2.MultiplyAddAdjacent(pairs, mul100);
            Vector128<int> scaled = Sse41.MultiplyLow(quads, mul10000);
            ulong fnArg = Ssse3.HorizontalAdd(scaled, scaled).AsUInt64().ToScalar();
            nuint fn = (uint)fnArg;
            nuint arg = (uint)(fnArg >> 32);

            if (fn >= (nuint)idCount || arg >= (nuint)idCount) break;

            ref readonly Node fnNode = ref (fn < blockBase
                ? ref Unsafe.Add(ref contigBase, (nint)fn)
                : ref Unsafe.Add(ref curBase, (nint)(fn - blockBase)));
            ref readonly Node argNode = ref (arg < blockBase
                ? ref Unsafe.Add(ref contigBase, (nint)arg)
                : ref Unsafe.Add(ref curBase, (nint)(arg - blockBase)));
            ushort fnF = (ushort)fnNode.Flags;
            ushort argF = (ushort)argNode.Flags;
            ushort combined = (ushort)(fnF | argF);
            uint fnLoose = fnNode.LooseBVars;
            uint argLoose = argNode.LooseBVars;
            uint loose = fnLoose >= argLoose ? fnLoose : argLoose;
            uint head = fnNode.Tag == ExprKind.App ? fnNode.C : (uint)fn;
            if ((combined & (ushort)ExprTraits.InlineSupportOverflow) != 0
                && ((combined & 0x03E0) == 0x03E0 || (fnLoose != 0u && argLoose != 0u)))
            {
                uint supBlockBase = st.SupBlockBase;
                uint[]? curSupport = st.CurSupport;
                uint sFn;
                if ((fnF & 0x83E0) == 0x83E0)
                {
                    uint fnOff = (uint)fn - supBlockBase;
                    if (curSupport is not null && fnOff < 262144u)
                    {
                        sFn = Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(curSupport), (nint)fnOff);
                    }
                    else
                    {
                        uint[]? sb = st.SupportBlocks[fn >> 18];
                        if (sb is null || sb.Length != 262144) break;
                        sFn = Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(sb), (nint)(fn & 0x3FFFFu));
                    }
                }
                else
                {
                    sFn = ExprArena.InlineOrSmallOverflowMask(fnF, fnLoose);
                }

                uint sArg;
                if ((argF & 0x83E0) == 0x83E0)
                {
                    uint argOff = (uint)arg - supBlockBase;
                    if (curSupport is not null && argOff < 262144u)
                    {
                        sArg = Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(curSupport), (nint)argOff);
                    }
                    else
                    {
                        uint[]? sb = st.SupportBlocks[arg >> 18];
                        if (sb is null || sb.Length != 262144) break;
                        sArg = Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(sb), (nint)(arg & 0x3FFFFu));
                    }
                }
                else
                {
                    sArg = ExprArena.InlineOrSmallOverflowMask(argF, argLoose);
                }

                uint sup = sFn | sArg;
                if (loose > 31u || (fnF & 0x83E0) == 0x83E0 || (argF & 0x83E0) == 0x83E0)
                {
                    if (curSupport is null) break;
                    Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(curSupport), (nint)((uint)idCount - supBlockBase)) = sup;
                    combined = (ushort)((combined & 0x001Fu) | 0x83E0u);
                }
                else
                {
                    combined = (ushort)((combined & (ushort)ExprTraits.PublicMask) | ExprArena.PackInlineSupportOverflow(sup));
                    if ((combined & 0x03E0) == 0x03E0)
                    {
                        if (curSupport is null) break;
                        Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(curSupport), (nint)((uint)idCount - supBlockBase)) = sup;
                    }
                }
            }
            if (BitConverter.IsLittleEndian)
            {
                ref byte dstBytes = ref Unsafe.As<Node, byte>(ref dst);
                Unsafe.WriteUnaligned<ushort>(ref dstBytes, (ushort)(byte)ExprKind.App);
                Unsafe.WriteUnaligned<ushort>(ref Unsafe.Add(ref dstBytes, 2), combined);
                Unsafe.WriteUnaligned<uint>(ref Unsafe.Add(ref dstBytes, 4), loose);
                Unsafe.WriteUnaligned<ulong>(ref Unsafe.Add(ref dstBytes, 8), fnArg);
                Unsafe.WriteUnaligned<uint>(ref Unsafe.Add(ref dstBytes, 16), head);
            }
            else
            {
                dst = new Node(ExprKind.App, BinderInfo.Default, (ExprTraits)combined, loose, (uint)fn, (uint)arg, head);
            }
            dst = ref Unsafe.Add(ref dst, 1);

            idCount++;
            line = ref Unsafe.Add(ref line, pEnd + st.TailLen);
            if (--remDigits != 0)
            {
                tailExp += tailStep;
            }
            else if (st.IndexLength >= 2 && st.TensDigit < 9)
            {
                remDigits = 10;
                st.TensDigit++;
                tailExp += st.TailCarry10;
            }
            else if (st.IndexLength >= 3 && st.HundredsDigit < 9)
            {
                remDigits = 10;
                st.TensDigit = 0;
                st.HundredsDigit++;
                tailExp += st.TailCarry100;
            }
            else
            {
                remDigits = 1;
                needsCarry = true;
                break;
            }
        }

        st.Pos = (int)Unsafe.ByteOffset(ref bufBase, ref line);
        st.IdCount = (int)idCount;
        st.LastDigit = 10 - remDigits;
        st.TailExpected = tailExp;
        return needsCarry;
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
        internal nint BodyEnd;
        internal nint NameEnd;
    }

    // The eight bytes that end at the last digit of the type, by its number of digits.
    [StructLayout(LayoutKind.Sequential, Size = 64)]
    private struct LastNumber
    {
        internal Vector128<byte> Lower;
        internal Vector128<byte> Range;
        internal Vector128<byte> Digits;
    }

    private static class BinderLayouts
    {
        // One array, so that one pointer reaches every table: the applications' 256 layouts,
        // 289 pairs of binder fields, 32 binder texts for each kind of binder, and the types.
        internal const int Fields = 256 * 128;
        internal const int Texts = Fields + 289 * 128;
        internal const int Types = Texts + 64 * 128;
        internal static readonly byte[] All = Join();

        private static byte[] Join()
        {
            var all = new byte[Types + 9 * 64];
            MemoryMarshal.AsBytes(AppLayouts.Table.AsSpan()).CopyTo(all);
            MemoryMarshal.AsBytes(BuildFields().AsSpan()).CopyTo(all.AsSpan(Fields));
            MemoryMarshal.AsBytes(BuildTexts(ExprKind.Lam).AsSpan()).CopyTo(all.AsSpan(Texts));
            MemoryMarshal.AsBytes(BuildTexts(ExprKind.ForallE).AsSpan()).CopyTo(all.AsSpan(Texts + 32 * 128));
            MemoryMarshal.AsBytes(BuildTypes().AsSpan()).CopyTo(all.AsSpan(Types));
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

        private static BinderFields[] BuildFields()
        {
            // Indexed by the places of the first two letters e, each 0 to 32. Every entry is
            // a real layout, so a wrong place selects one that the bytes then do not match.
            var table = new BinderFields[32 + 32 * 8 + 1];
            Span<byte> lower = stackalloc byte[32];
            Span<byte> range = stackalloc byte[32];
            for (int body = 1; body <= 8; body++)
            {
                for (int name = 1; name <= 8; name++)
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
                        Digits = Vector128.Create(DigitMasks[name - 1], DigitMasks[body - 1]).AsByte(),
                        BodyEnd = body,
                        NameEnd = end,
                    };
                    if (body == 1 && name == 1) Array.Fill(table, layout);
                    table[(body + 5) + (end + 5) * 8] = layout;
                }
            }
            return table;
        }

        private static LastNumber[] BuildTypes()
        {
            var table = new LastNumber[9];
            Span<byte> lower = stackalloc byte[16];
            Span<byte> range = stackalloc byte[16];
            // No digits: byte 255 is asked for, which is not in the literal before the type.
            lower.Fill(255);
            range.Clear();
            table[0] = new LastNumber
            {
                Lower = Vector128.Create((ReadOnlySpan<byte>)lower),
                Range = Vector128.Create((ReadOnlySpan<byte>)range),
            };
            for (int digits = 1; digits <= 8; digits++)
            {
                lower.Clear();
                range.Fill(255);
                SetNumber(lower, range, 8 - digits, digits);
                table[digits] = new LastNumber
                {
                    Lower = Vector128.Create((ReadOnlySpan<byte>)lower),
                    Range = Vector128.Create((ReadOnlySpan<byte>)range),
                    Digits = Vector128.Create(DigitMasks[digits - 1], 0UL).AsByte(),
                };
            }
            return table;
        }

        private static void SetNumber(Span<byte> lower, Span<byte> range, int start, int width)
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

    // Canonical `app`, `forallE` and `lam` records in any order in the contiguous loaded array
    // with <= 8-digit indices. Applications have a loop of their own inside, and going from one
    // kind to another keeps every value in place. Node offsets are kept in 32-bit words,
    // five to a node, so one counter gives the next index, the bound on both children, the
    // place to write and, against the end of the decade, the carry. The farthest byte read is that of a function type with the longest
    // binder text and three eight-digit numbers: 26 + 23 + 40 bytes, then a 32-byte tail.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private static bool ConsumeTermRunFast(
        ReadOnlySpan<NameId> denseNames,
        ref byte bufBase,
        int limit,
        ref Node nodesBase,
        ref RunBulkState st)
    {
        ref byte line = ref Unsafe.Add(ref bufBase, st.Pos);
        ref uint words = ref Unsafe.As<Node, uint>(ref nodesBase);
        ref byte tables = ref MemoryMarshal.GetArrayDataReference(BinderLayouts.All);
        nint next = (nint)st.IdCount * 5;
        nint stop = next;
        // The index at which the last digit carries.
        int decade = st.IdCount - st.LastDigit + 10;
        nint tailLen = st.TailLen;
        Vector256<byte> tailExp = st.TailExpected;
        Vector256<byte> tailMask = st.TailMask;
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
            int count = (int)((nuint)next / 5);
            if (room < 0 || count >= st.BlockEnd) goto done;
            stop = (nint)Math.Min(Math.Min(decade, st.BlockEnd), count + (int)(room >> 7) + 1) * 5;

            // Below stop, neither the decade, the block nor the buffer can end.
            while (true)
            {
                uint start = Unsafe.ReadUnaligned<uint>(ref line);
                while (start == 0x7061227Bu) // {"ap
                {
                    Vector256<byte> appFields = Vector256.LoadUnsafe(ref line, 4);
                    uint above = Vector256.GreaterThan(appFields.AsSByte(), Vector256.Create((sbyte)'9')).ExtractMostSignificantBits();
                    ref AppLayout appLayout = ref Unsafe.As<byte, AppLayout>(ref Unsafe.Add(ref tables, (nint)(AppSlot(above) * 128u)));
                    Vector256<byte> appErrors = Avx2.SubtractSaturate(appFields - appLayout.Lower, appLayout.Range);
                    if (!Avx.TestZ(appErrors, appErrors)) goto done;

                    nint pEnd = appLayout.Tail;
                    if (!Avx.TestZ(Vector256.LoadUnsafe(ref line, (nuint)pEnd) ^ tailExp, tailMask)) goto done;

                    ulong wFn = Unsafe.ReadUnaligned<ulong>(ref Unsafe.Add(ref line, pEnd - 8));
                    ulong wArg = Unsafe.ReadUnaligned<ulong>(ref Unsafe.Add(ref line, appLayout.ArgEnd - 8));
                    Vector128<byte> vDigits = Vector128.Create(wFn, wArg).AsByte() & appLayout.Digits;
                    Vector128<short> appPairs = Ssse3.MultiplyAddAdjacent(vDigits, Vector128.Create((sbyte)10, 1, 10, 1, 10, 1, 10, 1, 10, 1, 10, 1, 10, 1, 10, 1));
                    Vector128<int> appQuads = Sse2.MultiplyAddAdjacent(appPairs, Vector128.Create((short)100, 1, 100, 1, 100, 1, 100, 1));
                    Vector128<int> appScaled = Sse41.MultiplyLow(appQuads, Vector128.Create(10_000, 1, 10_000, 1));
                    Vector128<uint> ids = Ssse3.HorizontalAdd(appScaled, appScaled).AsUInt32();
                    ulong fnArg = ids.AsUInt64().ToScalar();
                    nint fn = (nint)(uint)fnArg;
                    nint arg = (nint)(fnArg >> 32);
                    nint fnAt = fn * 5;
                    nint argAt = arg * 5;

                    // Both are at most 5 * 99,999,999, and a child is earlier than its parent.
                    if (fnAt >= next || argAt >= next) goto done;

                    // AVX2 implies little-endian x86. The first four words of
                    // a 20-byte node are header, loose count, A and B. The two ids
                    // from HorizontalAdd already occupy adjacent 32-bit lanes.
                    Vector128<uint> f = Vector128.LoadUnsafe(ref Unsafe.Add(ref words, fnAt));
                    Vector128<uint> a = Vector128.LoadUnsafe(ref Unsafe.Add(ref words, argAt));
                    Vector128<uint> appEither = f | a;
                    Vector128<uint> max = Sse41.Max(f, a);
                    Vector128<ushort> header = Sse41.Blend(max.AsUInt16(), appEither.AsUInt16(), 0x02);
                    header = Sse41.Blend(header, Vector128.Create((ushort)ExprKind.App), 0x01);
                    if (!Avx.TestZ(appEither.AsSingle(), Vector128.CreateScalar(0x80000000u).AsSingle()))
                    {
                        uint fnF = f.ToScalar() >> 16;
                        uint argF = a.ToScalar() >> 16;
                        uint sFn;
                        if ((~fnF & 0x83E0u) == 0)
                        {
                            uint[]?[] blocks = st.SupportBlocks;
                            uint slab = (uint)fn >> 18;
                            if (slab >= (uint)blocks.Length) goto done;
                            uint[]? sb = Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(blocks), (nint)slab);
                            if (sb is null || sb.Length != 262144) goto done;
                            sFn = Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(sb), (nint)((uint)fn & 0x3FFFFu));
                        }
                        else sFn = ExprArena.InlineOrSmallOverflowMask((ushort)fnF, f.GetElement(1));

                        uint sArg;
                        if ((~argF & 0x83E0u) == 0)
                        {
                            uint[]?[] blocks = st.SupportBlocks;
                            uint slab = (uint)arg >> 18;
                            if (slab >= (uint)blocks.Length) goto done;
                            uint[]? sb = Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(blocks), (nint)slab);
                            if (sb is null || sb.Length != 262144) goto done;
                            sArg = Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(sb), (nint)((uint)arg & 0x3FFFFu));
                        }
                        else sArg = ExprArena.InlineOrSmallOverflowMask((ushort)argF, a.GetElement(1));

                        // Both children already include conservative support for
                        // index zero. Their union preserves that flag and the public
                        // traits. Only the overflow capture code needs rebuilding.
                        uint support = sFn | sArg;
                        uint combined = (fnF | argF) & 0x001Fu;
                        int captures = BitOperations.PopCount(support);
                        if (captures > 2 || (int)support < 0)
                        {
                            uint[]? curSupport = st.CurSupport;
                            if (curSupport is null) goto done;
                            // The run is in block zero, so next / 5 is the index in it.
                            Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(curSupport), (nint)((uint)((nuint)next / 5) - st.SupBlockBase)) = support;
                            combined |= 0x83E0u;
                        }
                        else
                        {
                            uint code = captures == 1 ? ExprArena.OverflowCaptureSingle : (uint)BitOperations.TrailingZeroCount(support);
                            combined |= (uint)ExprTraits.InlineSupportOverflow | (code << 5);
                        }
                        header = header.WithElement(1, (ushort)combined);
                    }

                    Sse2.UnpackLow(header.AsUInt64(), ids.AsUInt64()).AsUInt32().StoreUnsafe(ref Unsafe.Add(ref words, next));
                    // An application's fifth word is the head of its spine.
                    uint head = Unsafe.Add(ref words, fnAt + 4);
                    if ((byte)Unsafe.Add(ref words, fnAt) != (byte)ExprKind.App) head = (uint)fn;
                    Unsafe.Add(ref words, next + 4) = head;

                    next += 5;
                    line = ref Unsafe.Add(ref line, pEnd);
                    line = ref Unsafe.Add(ref line, tailLen);
                    if (next == stop) goto refill;
                    tailExp += tailStep;
                    start = Unsafe.ReadUnaligned<uint>(ref line);
                }

                nint texts;
                ref byte text = ref line;
                if (start == 0x6F66227Bu) // {"fo
                {
                    Vector256<byte> prefix = Vector256.LoadUnsafe(ref line) ^ Vector256.Create(
                        (byte)'{', (byte)'"', (byte)'f', (byte)'o', (byte)'r', (byte)'a', (byte)'l', (byte)'l',
                        (byte)'E', (byte)'"', (byte)':', (byte)'{', (byte)'"', (byte)'b', (byte)'i', (byte)'n',
                        (byte)'d', (byte)'e', (byte)'r', (byte)'I', (byte)'n', (byte)'f', (byte)'o', (byte)'"',
                        (byte)':', (byte)'"', 0, 0, 0, 0, 0, 0);
                    if (!Avx.TestZ(prefix, Vector256.Create(ulong.MaxValue, ulong.MaxValue, ulong.MaxValue, 0xFFFFUL).AsByte()))
                        goto done;
                    texts = BinderLayouts.Texts + 32 * 128;
                    text = ref Unsafe.Add(ref line, 26);
                }
                else if (start == 0x6569227Bu) // {"ie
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
                    texts = BinderLayouts.Texts;
                    text = ref Unsafe.Add(ref text, 22);
                }
                else
                {
                    goto done;
                }

                // Five bits index a table of 32 whole entries.
                ref BinderText known = ref Unsafe.As<byte, BinderText>(
                    ref Unsafe.Add(ref tables, texts + (nint)((Unsafe.Add(ref text, 1) & 31u) * 128u)));
                if (!Avx.TestZ(Vector256.LoadUnsafe(ref text) ^ known.Text, known.Mask)) goto done;
                ref byte at = ref Unsafe.Add(ref text, known.Length);

                Vector256<byte> fields = Vector256.LoadUnsafe(ref at);
                uint letters = Vector256.Equals(fields, Vector256.Create((byte)'e')).ExtractMostSignificantBits();
                // Both counts are at most 32, so the slot is inside the table of 289.
                uint first = (uint)BitOperations.TrailingZeroCount(letters);
                uint second = (uint)BitOperations.TrailingZeroCount(letters & (letters - 1));
                ref BinderFields layout = ref Unsafe.As<byte, BinderFields>(
                    ref Unsafe.Add(ref tables, BinderLayouts.Fields + (nint)((first + second * 8u) * 128u)));
                Vector256<byte> errors = Avx2.SubtractSaturate(fields - layout.Lower, layout.Range);

                // The brace after the type is the first byte from its start with bit six set.
                nint nameEnd = layout.NameEnd;
                ulong typeText = Unsafe.ReadUnaligned<ulong>(ref Unsafe.Add(ref at, nameEnd + 8));
                nint typeDigits = (nint)(BitOperations.TrailingZeroCount(typeText & 0x4040404040404040UL) >>> 3);
                ref LastNumber last = ref Unsafe.As<byte, LastNumber>(
                    ref Unsafe.Add(ref tables, BinderLayouts.Types + typeDigits * 64));
                ref byte typeWord = ref Unsafe.Add(ref at, nameEnd + typeDigits);
                Vector128<byte> typeBytes = Vector128.CreateScalar(Unsafe.ReadUnaligned<ulong>(ref typeWord)).AsByte();
                Vector128<byte> typeErrors = Sse2.SubtractSaturate(typeBytes - last.Lower, last.Range);
                errors |= typeErrors.ToVector256();
                if (!Avx.TestZ(errors, errors)) goto done;

                ref byte after = ref Unsafe.Add(ref typeWord, 8);
                if (texts != BinderLayouts.Texts)
                {
                    if (!Avx.TestZ(Vector256.LoadUnsafe(ref after) ^ tailExp, tailMask)) goto done;
                    after = ref Unsafe.Add(ref after, tailLen);
                }
                else
                {
                    if ((Unsafe.ReadUnaligned<uint>(ref after) << 8) != 0x0A7D7D00u) goto done; // }}\n
                    after = ref Unsafe.Add(ref after, 3);
                }

                Vector128<byte> nameBody = Vector128.Create(
                    Unsafe.ReadUnaligned<ulong>(ref Unsafe.Add(ref at, nameEnd - 8)),
                    Unsafe.ReadUnaligned<ulong>(ref Unsafe.Add(ref at, layout.BodyEnd - 8))).AsByte() & layout.Digits;
                Vector128<byte> typeBody = Sse41.Blend(
                    (typeBytes & last.Digits).AsUInt16(), nameBody.AsUInt16(), 0xF0).AsByte();
                Vector256<short> pairs = Avx2.MultiplyAddAdjacent(
                    Vector256.Create(typeBody, nameBody),
                    Vector256.Create((sbyte)10, 1, 10, 1, 10, 1, 10, 1, 10, 1, 10, 1, 10, 1, 10, 1,
                        10, 1, 10, 1, 10, 1, 10, 1, 10, 1, 10, 1, 10, 1, 10, 1));
                Vector256<int> quads = Avx2.MultiplyAddAdjacent(
                    pairs, Vector256.Create((short)100, 1, 100, 1, 100, 1, 100, 1, 100, 1, 100, 1, 100, 1, 100, 1));
                Vector256<int> scaled = Avx2.MultiplyLow(quads, Vector256.Create(10_000, 1, 10_000, 1, 10_000, 1, 10_000, 1));
                Vector256<int> summed = Avx2.HorizontalAdd(scaled, scaled);
                Vector128<uint> typeAndBody = summed.GetLower().AsUInt32();
                ulong bodyType = typeAndBody.AsUInt64().ToScalar();
                uint name = (uint)summed.GetUpper().ToScalar();
                nint type = (nint)(uint)bodyType;
                nint body = (nint)(bodyType >> 32);
                nint typeAt = type * 5;
                nint bodyAt = body * 5;
                if (typeAt >= next || bodyAt >= next || name >= (uint)denseNames.Length) goto done;

                // The header and the loose count of each child. A binder is one below its type and
                // its body less one: the larger of type + 1 and body, less one, without a case for
                // a closed body. A loose count is one past a variable's index, an int, so it has room.
                Vector128<uint> dom = Vector128.CreateScalar(Unsafe.ReadUnaligned<ulong>(
                    ref Unsafe.As<uint, byte>(ref Unsafe.Add(ref words, typeAt)))).AsUInt32();
                Vector128<uint> under = Vector128.CreateScalar(Unsafe.ReadUnaligned<ulong>(
                    ref Unsafe.As<uint, byte>(ref Unsafe.Add(ref words, bodyAt)))).AsUInt32();
                Vector128<uint> loose = Sse41.Max(dom + Vector128.Create(0u, 1u, 0u, 0u), under) - Vector128.Create(0u, 1u, 0u, 0u);
                Vector128<uint> either = dom | under;
                Vector128<uint> binderHead;
                if (Avx.TestZ(either.AsSingle(), Vector128.CreateScalar(0x80000000u).AsSingle()))
                {
                    // Inline support is in bits 4 to 14 of the flags. One shift takes the body's under the binder.
                    binderHead = ((dom | (under >>> 1)) & Vector128.CreateScalar(0xFFF00000u))
                        | (either & Vector128.CreateScalar(0x000F0000u));
                }
                else
                {
                    ushort domF = (ushort)(dom.ToScalar() >> 16);
                    ushort bodyF = (ushort)(under.ToScalar() >> 16);
                    uint domLoose = dom.GetElement(1);
                    uint bodyLoose = under.GetElement(1);
                    uint supBlockBase = st.SupBlockBase;
                    uint[]? curSupport = st.CurSupport;
                    uint sDom;
                    if ((domF & 0x83E0) == 0x83E0)
                    {
                        if (!TryWideSupport((uint)type, supBlockBase, curSupport, st.SupportBlocks, out sDom)) goto done;
                    }
                    else
                    {
                        sDom = ExprArena.InlineOrSmallOverflowMask(domF, domLoose);
                    }

                    uint sBody = 0u;
                    if (bodyLoose > 1u)
                    {
                        if ((bodyF & 0x83E0) == 0x83E0)
                        {
                            if (!TryWideSupport((uint)body, supBlockBase, curSupport, st.SupportBlocks, out sBody)) goto done;
                        }
                        else
                        {
                            sBody = ExprArena.InlineOrSmallOverflowMask(bodyF, bodyLoose);
                        }
                        sBody = ExprArena.ShiftSupportUnder(sBody);
                    }

                    uint sup = sDom | sBody;
                    uint flags = ((uint)(domF | bodyF) & (uint)ExprTraits.PublicMask) | ExprArena.PackInlineSupport(sup);
                    if ((flags & 0x83E0) == 0x83E0)
                    {
                        if (curSupport is null) goto done;
                        Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(curSupport), (nint)((uint)((nuint)next / 5) - supBlockBase)) = sup;
                    }
                    binderHead = Vector128.CreateScalar(flags << 16);
                }

                Vector128<ushort> front = Sse41.Blend(loose.AsUInt16(), (binderHead | known.Head).AsUInt16(), 0x03);
                Sse2.UnpackLow(front.AsUInt64(), typeAndBody.AsUInt64()).AsUInt32().StoreUnsafe(ref Unsafe.Add(ref words, next));
                Unsafe.Add(ref words, next + 4) = (uint)Unsafe.Add(ref MemoryMarshal.GetReference(denseNames), (nint)name).Value;

                next += 5;
                line = ref after;
                if (next == stop) goto refill;
                tailExp += tailStep;
            }

            refill:
            if (next != (nint)decade * 5)
            {
                tailExp += tailStep;
            }
            else
            {
                if (st.IndexLength >= 2 && st.TensDigit < 9)
                {
                    st.TensDigit++;
                    tailExp += st.TailCarry10;
                }
                else if (st.IndexLength >= 3 && st.HundredsDigit < 9)
                {
                    st.TensDigit = 0;
                    st.HundredsDigit++;
                    tailExp += st.TailCarry100;
                }
                else
                {
                    needsCarry = true;
                    goto done;
                }
                decade += 10;
            }
        }

        done:
        st.Pos = (int)Unsafe.ByteOffset(ref bufBase, ref line);
        st.IdCount = (int)((nuint)next / 5);
        st.LastDigit = needsCarry ? 9 : st.IdCount - decade + 10;
        st.TailExpected = tailExp;
        return needsCarry;
    }

    // The support word of a node whose flags say that it has one. False when its block is not
    // in the loading layout, which leaves the line to the general path.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static bool TryWideSupport(
        uint id, uint supBlockBase, uint[]? curSupport, uint[]?[] supportBlocks, out uint support)
    {
        uint offset = id - supBlockBase;
        uint[]? block = curSupport;
        if (block is null || offset >= 262144u)
        {
            block = supportBlocks[id >> 18];
            offset = id & 0x3FFFFu;
            if (block is null || block.Length != 262144)
            {
                support = 0;
                return false;
            }
        }
        support = Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(block), (nint)offset);
        return true;
    }

    // Zero-call leaf inner loop for consecutive canonical `forallE` and `lam` records in the
    // partial tail block immediately following the contiguous loaded array.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private static bool ConsumeBinderRunTail(
        ReadOnlySpan<NameId> denseNames,
        ref byte bufBase,
        int limit,
        ref Node contigBase,
        ref Node curBase,
        ref RunBulkState st)
    {
        ref byte line = ref Unsafe.Add(ref bufBase, st.Pos);
        ref byte limitRef = ref Unsafe.Add(ref bufBase, limit);
        nint idCount = st.IdCount;
        nuint blockBase = st.BlockBase;
        int remDigits = 10 - st.LastDigit;
        int indexLength = st.IndexLength;
        ref Node dst = ref Unsafe.Add(ref curBase, (nint)((nuint)idCount - blockBase));
        ref ulong masksBase = ref MemoryMarshal.GetReference(DigitMasks);
        Vector256<byte> tailExp = st.TailExpected;
        Vector256<byte> tailMask = st.TailMask;
        Vector256<byte> tailStep = st.TailStep;
        ulong indexMask = indexLength == 8 ? ulong.MaxValue : ulong.MaxValue >> (64 - 8 * indexLength);
        nint lamBaseQ = 6 + indexLength;
        ref NameId namesBase = ref MemoryMarshal.GetReference(denseNames);
        nuint namesCount = (nuint)denseNames.Length;

        Vector256<byte> forallVec = Vector256.Create(
            (byte)'{', (byte)'"', (byte)'f', (byte)'o', (byte)'r', (byte)'a', (byte)'l', (byte)'l',
            (byte)'E', (byte)'"', (byte)':', (byte)'{', (byte)'"', (byte)'b', (byte)'i', (byte)'n',
            (byte)'d', (byte)'e', (byte)'r', (byte)'I', (byte)'n', (byte)'f', (byte)'o', (byte)'"',
            (byte)':', (byte)'"', 0, 0, 0, 0, 0, 0);
        Vector256<byte> forallMask = Vector256.Create(
            (byte)0xFF, (byte)0xFF, (byte)0xFF, (byte)0xFF, (byte)0xFF, (byte)0xFF, (byte)0xFF, (byte)0xFF,
            (byte)0xFF, (byte)0xFF, (byte)0xFF, (byte)0xFF, (byte)0xFF, (byte)0xFF, (byte)0xFF, (byte)0xFF,
            (byte)0xFF, (byte)0xFF, (byte)0xFF, (byte)0xFF, (byte)0xFF, (byte)0xFF, (byte)0xFF, (byte)0xFF,
            (byte)0xFF, (byte)0xFF, (byte)0x00, (byte)0x00, (byte)0x00, (byte)0x00, (byte)0x00, (byte)0x00);
        Vector256<byte> lamVec = Vector256.Create(
            (byte)',', (byte)'"', (byte)'l', (byte)'a', (byte)'m', (byte)'"', (byte)':', (byte)'{',
            (byte)'"', (byte)'b', (byte)'i', (byte)'n', (byte)'d', (byte)'e', (byte)'r', (byte)'I',
            (byte)'n', (byte)'f', (byte)'o', (byte)'"', (byte)':', (byte)'"', 0, 0,
            0, 0, 0, 0, 0, 0, 0, 0);
        Vector256<byte> lamMask = Vector256.Create(
            (byte)0xFF, (byte)0xFF, (byte)0xFF, (byte)0xFF, (byte)0xFF, (byte)0xFF, (byte)0xFF, (byte)0xFF,
            (byte)0xFF, (byte)0xFF, (byte)0xFF, (byte)0xFF, (byte)0xFF, (byte)0xFF, (byte)0xFF, (byte)0xFF,
            (byte)0xFF, (byte)0xFF, (byte)0xFF, (byte)0xFF, (byte)0xFF, (byte)0xFF, (byte)0x00, (byte)0x00,
            (byte)0x00, (byte)0x00, (byte)0x00, (byte)0x00, (byte)0x00, (byte)0x00, (byte)0x00, (byte)0x00);
        Vector256<byte> vec0x50 = Vector256.Create((byte)0x50);
        Vector256<sbyte> vecNeg119 = Vector256.Create((sbyte)-119);
        Vector256<sbyte> mul10 = Vector256.Create(
            (sbyte)10, 1, 10, 1, 10, 1, 10, 1, 10, 1, 10, 1, 10, 1, 10, 1,
            10, 1, 10, 1, 10, 1, 10, 1, 10, 1, 10, 1, 10, 1, 10, 1);
        Vector256<short> mul100 = Vector256.Create(
            (short)100, 1, 100, 1, 100, 1, 100, 1,
            100, 1, 100, 1, 100, 1, 100, 1);
        Vector256<int> mul10000 = Vector256.Create(10_000, 1, 10_000, 1, 10_000, 1, 10_000, 1);

        bool needsCarry = false;
        while (!Unsafe.IsAddressGreaterThan(ref line, ref limitRef) && (int)idCount < st.BlockEnd)
        {
            byte b2 = Unsafe.Add(ref line, 2);
            ExprKind tag;
            nint q;
            if (b2 == (byte)'f')
            {
                if (!Avx.TestZ(Vector256.LoadUnsafe(ref line) ^ forallVec, forallMask))
                    break;
                tag = ExprKind.ForallE;
                q = 26;
            }
            else if (b2 == (byte)'i')
            {
                ulong indexText = Sse2.ShiftRightLogical128BitLane(tailExp.GetLower(), 7).AsUInt64().ToScalar();
                if (((Unsafe.ReadUnaligned<ulong>(ref line) ^ IeHead) & 0x0000FFFFFFFFFFFFUL) != 0
                    || ((Unsafe.ReadUnaligned<ulong>(ref Unsafe.Add(ref line, 6)) ^ indexText) & indexMask) != 0)
                    break;
                if (!Avx.TestZ(Vector256.LoadUnsafe(ref line, (nuint)lamBaseQ) ^ lamVec, lamMask))
                    break;
                tag = ExprKind.Lam;
                q = lamBaseQ + 22;
            }
            else
            {
                break;
            }

            int text = LeanBinderTextUnsafe(ref line, (int)q, out BinderInfo binder);
            if (text == 0) break;
            nint bodyAt = q + text;

            ref byte fieldRef = ref Unsafe.Add(ref line, bodyAt);
            Vector256<byte> bodyFields = Vector256.LoadUnsafe(ref fieldRef);
            uint lowNd = Vector256.GreaterThan((bodyFields + vec0x50).AsSByte(), vecNeg119).ExtractMostSignificantBits();
            uint highNd = Vector128.GreaterThan((Vector128.LoadUnsafe(ref fieldRef, 32) + vec0x50.GetLower()).AsSByte(), vecNeg119.GetLower()).ExtractMostSignificantBits();
            ulong nonDigits = lowNd | ((ulong)highNd << 32);

            nint n1 = BitOperations.TrailingZeroCount(nonDigits);
            if ((uint)(n1 - 1) > 7u || (Unsafe.Add(ref line, bodyAt) == (byte)'0' && n1 != 1)) break;
            nint p1 = bodyAt + n1;
            if (Unsafe.ReadUnaligned<ulong>(ref Unsafe.Add(ref line, p1)) != NameSep) break;
            nint nameAt = p1 + 8;

            nint n2 = BitOperations.TrailingZeroCount(nonDigits >> ((int)n1 + 8));
            if ((uint)(n2 - 1) > 7u || (Unsafe.Add(ref line, nameAt) == (byte)'0' && n2 != 1)) break;
            nint p2 = nameAt + n2;
            if (Unsafe.ReadUnaligned<ulong>(ref Unsafe.Add(ref line, p2)) != TypeSep) break;
            nint typeAt = p2 + 8;

            nint n3 = BitOperations.TrailingZeroCount(nonDigits >> ((int)n1 + (int)n2 + 16));
            if ((uint)(n3 - 1) > 7u || (Unsafe.Add(ref line, typeAt) == (byte)'0' && n3 != 1)) break;
            nint pEnd = typeAt + n3;

            nint used;
            if (tag == ExprKind.ForallE)
            {
                if (pEnd + 32 > 128 || !Avx.TestZ(Vector256.LoadUnsafe(ref line, (nuint)pEnd) ^ tailExp, tailMask))
                    break;
                used = pEnd + st.TailLen;
            }
            else
            {
                if (pEnd + 4 > 128 || (Unsafe.ReadUnaligned<uint>(ref Unsafe.Add(ref line, pEnd)) & 0x00FFFFFFu) != 0x0A7D7Du)
                    break;
                used = pEnd + 3;
            }

            ulong wBody = Unsafe.ReadUnaligned<ulong>(ref Unsafe.Add(ref line, p1 - 8)) & Unsafe.Add(ref masksBase, n1 - 1);
            ulong wName = Unsafe.ReadUnaligned<ulong>(ref Unsafe.Add(ref line, p2 - 8)) & Unsafe.Add(ref masksBase, n2 - 1);
            ulong wType = Unsafe.ReadUnaligned<ulong>(ref Unsafe.Add(ref line, pEnd - 8)) & Unsafe.Add(ref masksBase, n3 - 1);
            Vector256<byte> vDigits = Vector256.Create(wType, wBody, wName, 0UL).AsByte();
            Vector256<short> pairs = Avx2.MultiplyAddAdjacent(vDigits, mul10);
            Vector256<int> quads = Avx2.MultiplyAddAdjacent(pairs, mul100);
            Vector256<int> scaled = Avx2.MultiplyLow(quads, mul10000);
            Vector256<int> summed = Avx2.HorizontalAdd(scaled, scaled);
            ulong typeBody = summed.GetLower().AsUInt64().ToScalar();
            nuint type = (uint)typeBody;
            nuint body = (uint)(typeBody >> 32);
            nuint nameIndex = (uint)summed.GetUpper().ToScalar();

            if (type >= (nuint)idCount || body >= (nuint)idCount || nameIndex >= namesCount) break;
            uint nameVal = (uint)Unsafe.Add(ref namesBase, (nint)nameIndex).Value;

            ref readonly Node domNode = ref (type < blockBase
                ? ref Unsafe.Add(ref contigBase, (nint)type)
                : ref Unsafe.Add(ref curBase, (nint)(type - blockBase)));
            ref readonly Node bodyNode = ref (body < blockBase
                ? ref Unsafe.Add(ref contigBase, (nint)body)
                : ref Unsafe.Add(ref curBase, (nint)(body - blockBase)));
            ushort domF = (ushort)domNode.Flags;
            ushort bodyF = (ushort)bodyNode.Flags;
            uint domLoose = domNode.LooseBVars;
            uint bodyLoose = bodyNode.LooseBVars;
            uint bodyUnder = bodyLoose == 0 ? 0u : bodyLoose - 1u;
            uint loose = domLoose >= bodyUnder ? domLoose : bodyUnder;
            ushort lowTraits = (ushort)((domF | bodyF) & (ushort)ExprTraits.PublicMask);
            ushort combined;
            if (((domF | bodyF) & (ushort)ExprTraits.InlineSupportOverflow) == 0)
            {
                combined = (ushort)(lowTraits | (((uint)(domF >> 4) | (uint)(bodyF >> 5)) << 4));
            }
            else
            {
                uint supBlockBase = st.SupBlockBase;
                uint[]? curSupport = st.CurSupport;
                uint sDom;
                if ((domF & 0x83E0) == 0x83E0)
                {
                    uint dOff = (uint)type - supBlockBase;
                    if (curSupport is not null && dOff < 262144u)
                    {
                        sDom = Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(curSupport), (nint)dOff);
                    }
                    else
                    {
                        uint[]? sb = st.SupportBlocks[type >> 18];
                        if (sb is null || sb.Length != 262144) break;
                        sDom = Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(sb), (nint)(type & 0x3FFFFu));
                    }
                }
                else
                {
                    sDom = ExprArena.InlineOrSmallOverflowMask(domF, domLoose);
                }

                uint sBody = 0u;
                if (bodyUnder != 0u)
                {
                    uint rawBody;
                    if ((bodyF & 0x83E0) == 0x83E0)
                    {
                        uint bOff = (uint)body - supBlockBase;
                        if (curSupport is not null && bOff < 262144u)
                        {
                            rawBody = Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(curSupport), (nint)bOff);
                        }
                        else
                        {
                            uint[]? sb = st.SupportBlocks[body >> 18];
                            if (sb is null || sb.Length != 262144) break;
                            rawBody = Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(sb), (nint)(body & 0x3FFFFu));
                        }
                    }
                    else
                    {
                        rawBody = ExprArena.InlineOrSmallOverflowMask(bodyF, bodyLoose);
                    }
                    sBody = ExprArena.ShiftSupportUnder(rawBody);
                }

                uint sup = sDom | sBody;
                combined = (ushort)(lowTraits | ExprArena.PackInlineSupport(sup));
                if ((combined & 0x83E0) == 0x83E0)
                {
                    if (curSupport is null) break;
                    Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(curSupport), (nint)((uint)idCount - supBlockBase)) = sup;
                }
            }
            if (BitConverter.IsLittleEndian)
            {
                ref byte dstBytes = ref Unsafe.As<Node, byte>(ref dst);
                Unsafe.WriteUnaligned<ushort>(ref dstBytes, (ushort)((uint)(byte)tag | ((uint)(byte)binder << 8)));
                Unsafe.WriteUnaligned<ushort>(ref Unsafe.Add(ref dstBytes, 2), combined);
                Unsafe.WriteUnaligned<uint>(ref Unsafe.Add(ref dstBytes, 4), loose);
                Unsafe.WriteUnaligned<ulong>(ref Unsafe.Add(ref dstBytes, 8), typeBody);
                Unsafe.WriteUnaligned<uint>(ref Unsafe.Add(ref dstBytes, 16), nameVal);
            }
            else
            {
                dst = new Node(tag, binder, (ExprTraits)combined, loose, (uint)type, (uint)body, nameVal);
            }
            dst = ref Unsafe.Add(ref dst, 1);

            idCount++;
            line = ref Unsafe.Add(ref line, used);
            if (--remDigits != 0)
            {
                tailExp += tailStep;
            }
            else if (indexLength >= 2 && st.TensDigit < 9)
            {
                remDigits = 10;
                st.TensDigit++;
                tailExp += st.TailCarry10;
            }
            else if (indexLength >= 3 && st.HundredsDigit < 9)
            {
                remDigits = 10;
                st.TensDigit = 0;
                st.HundredsDigit++;
                tailExp += st.TailCarry100;
            }
            else
            {
                remDigits = 1;
                needsCarry = true;
                break;
            }
        }

        st.Pos = (int)Unsafe.ByteOffset(ref bufBase, ref line);
        st.IdCount = (int)idCount;
        st.LastDigit = 10 - remDigits;
        st.TailExpected = tailExp;
        return needsCarry;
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
            ulong indexMask = ulong.MaxValue >> (64 - 8 * indexLength);
            ulong indexText = Sse2.ShiftRightLogical128BitLane(tailExpected.GetLower(), 7).AsUInt64().ToScalar();
            if (((Unsafe.ReadUnaligned<ulong>(ref line) ^ IeHead) & 0x0000FFFFFFFFFFFFUL) != 0
                || ((Unsafe.ReadUnaligned<ulong>(ref Unsafe.Add(ref line, 6)) ^ indexText) & indexMask) != 0)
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
                ? SupportOverflowAt(type, st.SupBlockBase, st.CurSupport, st.SupportBlocks)
                : ExprArena.InlineOrSmallOverflowMask(domF, domNode.LooseBVars);
            uint sBody = bodyUnder == 0u ? 0u
                : ExprArena.ShiftSupportUnder(
                    (bodyF & 0x83E0) == 0x83E0
                        ? SupportOverflowAt(body, st.SupBlockBase, st.CurSupport, st.SupportBlocks)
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

    private int ConsumeLetLine(
        ReadOnlySpan<byte> s, int q, int idCount,
        Node[][] blocks, Node[]? contiguous, Node[] curNodes, uint[]?[] supportBlocks, ref uint[]? curSupport,
        uint blockBase, uint supBlockBase, int blockEnd)
    {
        if (idCount >= blockEnd) return 0;
        if (!s[q..].StartsWith(",\"letE\":{\"body\":"u8)) return 0;
        int p = q + ",\"letE\":{\"body\":".Length;
        if (!TryParsePlainIntAt(s, ref p, out int body) || !s[p..].StartsWith(",\"name\":"u8)) return 0;
        p += ",\"name\":".Length;
        if (!TryParsePlainIntAt(s, ref p, out int nameIdx)) return 0;
        ReadOnlySpan<byte> rest = s[p..];
        if (rest.StartsWith(",\"nondep\":false,\"type\":"u8)) p += ",\"nondep\":false,\"type\":".Length;
        else if (rest.StartsWith(",\"nondep\":true,\"type\":"u8)) p += ",\"nondep\":true,\"type\":".Length;
        else return 0;
        if (!TryParsePlainIntAt(s, ref p, out int type) || !s[p..].StartsWith(",\"value\":"u8)) return 0;
        p += ",\"value\":".Length;
        if (!TryParsePlainIntAt(s, ref p, out int value)) return 0;
        if (p + 3 > 128 || s[p] != (byte)'}' || s[p + 1] != (byte)'}' || s[p + 2] != (byte)'\n') return 0;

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
                ? SupportOverflowAt(uType, supBlockBase, curSupport, supportBlocks)
                : ExprArena.InlineOrSmallOverflowMask(tyF, tyNode.LooseBVars);
            uint sVal = (valF & 0x83E0) == 0x83E0
                ? SupportOverflowAt(uVal, supBlockBase, curSupport, supportBlocks)
                : ExprArena.InlineOrSmallOverflowMask(valF, valNode.LooseBVars);
            uint sBody = bodyUnder == 0u ? 0u
                : ExprArena.ShiftSupportUnder(
                    (bodyF & 0x83E0) == 0x83E0
                        ? SupportOverflowAt(uBody, supBlockBase, curSupport, supportBlocks)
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
        return p + 3;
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
            supArr[(uint)idCount - supBlockBase] = SupportOverflowAt(uStruct, supBlockBase, supArr, supportBlocks);
        }
        curNodes[(uint)idCount - blockBase] = new Node(ExprKind.Proj, BinderInfo.Default, flags, stNode.LooseBVars, (uint)typeName.Value, (uint)idx, uStruct);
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

        ulong nonDigits = NonDigitsUnsafe(ref Unsafe.Add(ref line, 17));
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
                return used0;
            }
            _exprs.CommitBulk(idCount);
            FlushRun(idCount);
            _exprs.AppendConstBulk(nameId0, ReadOnlySpan<LevelId>.Empty);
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
                uint listId = _exprs.BulkConstLevels1(lv0, out ExprTraits flags);
                Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(st.CurNodes), (nint)((uint)idCount - st.BlockBase))
                    = new Node(ExprKind.Const, BinderInfo.Default, flags, 0, (uint)nameId1.Value, listId, 0);
                return used1;
            }
            _exprs.CommitBulk(idCount);
            FlushRun(idCount);
            _exprs.AppendConstBulk(nameId1, new ReadOnlySpan<LevelId>(in lv0));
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
                uint listId = _exprs.BulkConstLevels2(firstLv, secondLv, out ExprTraits flags);
                Unsafe.Add(ref MemoryMarshal.GetArrayDataReference(st.CurNodes), (nint)((uint)idCount - st.BlockBase))
                    = new Node(ExprKind.Const, BinderInfo.Default, flags, 0, (uint)nameId.Value, listId, 0);
                return used2;
            }
            _exprs.CommitBulk(idCount);
            FlushRun(idCount);
            Span<LevelId> two = stackalloc LevelId[2];
            two[0] = firstLv;
            two[1] = secondLv;
            _exprs.AppendConstBulk(nameId, two);
            return -used2;
        }
        if (delim1 != (byte)',') return 0;
        return ConsumeConstLineMany(ref line, idCount, nameId, firstLv, secondLv, (int)p + 1, nonDigits, in tailExpected, in tailMask, indexLength, ref st);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private int ConsumeConstLineMany(
        ref byte line, int idCount, NameId nameId, LevelId lv0, LevelId lv1, int p, ulong nonDigits,
        in Vector256<byte> tailExpected, in Vector256<byte> tailMask, int indexLength,
        ref RunBulkState st)
    {
        Unsafe.SkipInit(out LevelBuf16 lvlStorage);
        Span<LevelId> lvls = lvlStorage;
        lvls[0] = lv0;
        lvls[1] = lv1;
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
    private Vector256<byte> _runTailStep;
    private Vector256<byte> _runTailCarry10;
    private Vector256<byte> _runTailCarry100;
    private int _runLength;
    private int _runDigit;
    private int _runTensDigit;
    private int _runHundredsDigit;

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

    private bool TryConsumePlainBVarInPlace(ReadOnlySpan<byte> span, ref int pos, int start, int maxLineBytes)
    {
        if (!span.StartsWith("{\"bvar\":"u8)) return false;
        int p = "{\"bvar\":".Length;
        if (!TryParsePlainIntAt(span, ref p, out int bvar)) return false;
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
    private Vector128<byte> _nameRunHeadExpected;
    private Vector128<byte> _nameRunHeadMask;
    private Vector128<byte> _nameRunHeadStep;
    private Vector128<byte> _nameRunHeadCarry10;
    private int _nameRunLength;
    private int _nameRunDigit;
    private int _nameRunTensDigit;

    private readonly struct NameHeadState(
        int length, Vector128<byte> expected, Vector128<byte> mask, Vector128<byte> step, Vector128<byte> carry10)
    {
        internal readonly int Length = length;
        internal readonly Vector128<byte> Expected = expected;
        internal readonly Vector128<byte> Mask = mask;
        internal readonly Vector128<byte> Step = step;
        internal readonly Vector128<byte> Carry10 = carry10;
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private static NameHeadState MakeNameHead(int value)
    {
        Unsafe.SkipInit(out Inline16<byte> expBufFrame);
        Span<byte> expBuf = expBufFrame;
        Unsafe.SkipInit(out Inline16<byte> maskBufFrame);
        Span<byte> maskBuf = maskBufFrame;
        Unsafe.SkipInit(out Inline16<byte> stepBufFrame);
        Span<byte> stepBuf = stepBufFrame;
        Unsafe.SkipInit(out Inline16<byte> carryBufFrame);
        Span<byte> carryBuf = carryBufFrame;
        expBuf.Clear();
        maskBuf.Clear();
        stepBuf.Clear();
        carryBuf.Clear();

        expBuf[0] = (byte)'{';
        expBuf[1] = (byte)'"';
        expBuf[2] = (byte)'i';
        expBuf[3] = (byte)'n';
        expBuf[4] = (byte)'"';
        expBuf[5] = (byte)':';
        int len = DecimalLength(value);
        uint rest = (uint)value;
        for (int i = len - 1; i >= 0; i--)
        {
            expBuf[6 + i] = (byte)('0' + rest % 10);
            rest /= 10;
        }
        expBuf[6 + len] = (byte)',';
        expBuf[7 + len] = (byte)'"';
        int headLen = 8 + len;
        maskBuf[..headLen].Fill(0xFF);
        stepBuf[5 + len] = 1;
        if (len >= 2)
        {
            carryBuf[4 + len] = 1;
            carryBuf[5 + len] = unchecked((byte)-9);
        }

        return new NameHeadState(
            len,
            Vector128.Create((ReadOnlySpan<byte>)expBuf),
            Vector128.Create((ReadOnlySpan<byte>)maskBuf),
            Vector128.Create((ReadOnlySpan<byte>)stepBuf),
            Vector128.Create((ReadOnlySpan<byte>)carryBuf));
    }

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

    private int ConsumeNameRun(byte[] buf, int pos, int end, int maxLineBytes)
    {
        if (!Avx2.IsSupported || maxLineBytes < 128) return pos;
        int nextName = _nameTable.DenseCount;
        if (!_nameTable.IsSequentialNext(nextName)) return pos;

        if (_nameRunCount != nextName)
        {
            if (DecimalLength(nextName) > 8) return pos;
            NameHeadState init = MakeNameHead(nextName);
            _nameRunCount = nextName;
            _nameRunLength = init.Length;
            _nameRunHeadExpected = init.Expected;
            _nameRunHeadMask = init.Mask;
            _nameRunHeadStep = init.Step;
            _nameRunHeadCarry10 = init.Carry10;
            _nameRunDigit = nextName % 10;
            _nameRunTensDigit = (nextName / 10) % 10;
        }

        Vector128<byte> headExpected = _nameRunHeadExpected;
        Vector128<byte> headMask = _nameRunHeadMask;
        Vector128<byte> headStep = _nameRunHeadStep;
        int nameLength = _nameRunLength;
        int headLen = 8 + nameLength;
        int lastDigit = _nameRunDigit;
        int tensDigit = _nameRunTensDigit;
        int firstName = nextName;
        Vector256<byte> vec0x50 = Vector256.Create((byte)0x50);
        Vector256<sbyte> vecNeg119 = Vector256.Create((sbyte)-119);
        Vector128<byte> strPreVec = Vector128.Create(
            (byte)'s', (byte)'t', (byte)'r', (byte)'"', (byte)':', (byte)'{', (byte)'"', (byte)'p',
            (byte)'r', (byte)'e', (byte)'"', (byte)':', 0, 0, 0, 0);
        Vector128<byte> strPreMask = Vector128.Create(
            (byte)0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF,
            0xFF, 0xFF, 0xFF, 0xFF, 0x00, 0x00, 0x00, 0x00);
        Vector128<byte> numPreVec = Vector128.Create(
            (byte)'n', (byte)'u', (byte)'m', (byte)'"', (byte)':', (byte)'{', (byte)'"', (byte)'i',
            (byte)'"', (byte)':', 0, 0, 0, 0, 0, 0);
        Vector128<byte> numPreMask = Vector128.Create(
            (byte)0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF,
            0xFF, 0xFF, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00);
        ref byte bufBase = ref MemoryMarshal.GetArrayDataReference(buf);
        int limit = end - 128;

        while (pos <= limit)
        {
            ref byte line = ref Unsafe.Add(ref bufBase, pos);
            if (!Sse41.TestZ(Vector128.LoadUnsafe(ref line) ^ headExpected, headMask))
                break;

            int lineBytes;
            byte kind = Unsafe.Add(ref line, headLen);
            if (kind == (byte)'s')
            {
                if (!Sse41.TestZ(Vector128.LoadUnsafe(ref line, (nuint)headLen) ^ strPreVec, strPreMask))
                    break;
                int preAt = headLen + 12;
                uint nonDigits = Vector256.GreaterThan((Vector256.LoadUnsafe(ref line, (nuint)preAt) + vec0x50).AsSByte(), vecNeg119).ExtractMostSignificantBits();
                int nPre = BitOperations.TrailingZeroCount(nonDigits);
                if ((uint)(nPre - 1) > 7u || (Unsafe.Add(ref line, preAt) == (byte)'0' && nPre != 1)) break;
                int p = preAt + nPre;
                if (Unsafe.ReadUnaligned<ulong>(ref Unsafe.Add(ref line, p)) != NameStrText) break;
                p += 8;

                int strLen = PlainTextLengthUnsafe(ref line, p);
                if (strLen < 0) break;
                int endPos = p + strLen;
                if (endPos + 4 > 128 || Unsafe.ReadUnaligned<uint>(ref Unsafe.Add(ref line, endPos)) != NameEnd) break;

                uint pre = LeanIndexUnsafe(ref line, preAt, nPre);
                if (!_nameTable.TryGet((int)pre, out NameId prefix)) break;

                _nameTable.AppendDense(_names.StrUtf8Unchecked(prefix, MemoryMarshal.CreateReadOnlySpan(ref Unsafe.Add(ref line, p), strLen)));
                lineBytes = endPos + 4;
            }
            else if (kind == (byte)'n')
            {
                if (!Sse41.TestZ(Vector128.LoadUnsafe(ref line, (nuint)headLen) ^ numPreVec, numPreMask))
                    break;
                int numAt = headLen + 10;
                uint nonDigits = Vector256.GreaterThan((Vector256.LoadUnsafe(ref line, (nuint)numAt) + vec0x50).AsSByte(), vecNeg119).ExtractMostSignificantBits();
                int nNum = BitOperations.TrailingZeroCount(nonDigits);
                long num;
                int pre;
                int pEnd;
                if ((uint)(nNum - 1) <= 7u)
                {
                    if (Unsafe.Add(ref line, numAt) == (byte)'0' && nNum != 1) break;
                    int p = numAt + nNum;
                    if (((Unsafe.ReadUnaligned<ulong>(ref Unsafe.Add(ref line, p)) ^ NameNumPreSep) & NameNumPreSepMask) != 0) break;
                    int preAt = p + 7;
                    int nPre = BitOperations.TrailingZeroCount(nonDigits >> (nNum + 7));
                    if ((uint)(nPre - 1) > 7u || (Unsafe.Add(ref line, preAt) == (byte)'0' && nPre != 1)) break;
                    pEnd = preAt + nPre;
                    if ((Unsafe.ReadUnaligned<uint>(ref Unsafe.Add(ref line, pEnd)) & 0x00FFFFFFu) != 0x0A7D7Du) break;

                    ulong wNum = Unsafe.ReadUnaligned<ulong>(ref Unsafe.Add(ref line, p - 8)) & (0x0F0F0F0F0F0F0F0FUL << ((8 - nNum) << 3));
                    ulong wPre = Unsafe.ReadUnaligned<ulong>(ref Unsafe.Add(ref line, pEnd - 8)) & (0x0F0F0F0F0F0F0F0FUL << ((8 - nPre) << 3));
                    ulong both = LeanIndex2(wNum, wPre);
                    num = (uint)both;
                    pre = (int)(uint)(both >> 32);
                }
                else if ((uint)(nNum - 9) <= 7u)
                {
                    if (Unsafe.Add(ref line, numAt) == (byte)'0') break;
                    int p = numAt + nNum;
                    if (((Unsafe.ReadUnaligned<ulong>(ref Unsafe.Add(ref line, p)) ^ NameNumPreSep) & NameNumPreSepMask) != 0) break;
                    int preAt = p + 7;
                    int nPre = BitOperations.TrailingZeroCount(nonDigits >> (nNum + 7));
                    if ((uint)(nPre - 1) > 7u || (Unsafe.Add(ref line, preAt) == (byte)'0' && nPre != 1)) break;
                    pEnd = preAt + nPre;
                    if ((Unsafe.ReadUnaligned<uint>(ref Unsafe.Add(ref line, pEnd)) & 0x00FFFFFFu) != 0x0A7D7Du) break;

                    int nHi = nNum - 8;
                    ulong wHi = Unsafe.ReadUnaligned<ulong>(ref Unsafe.Add(ref line, p - 16)) & (0x0F0F0F0F0F0F0F0FUL << ((8 - nHi) << 3));
                    ulong wLo = Unsafe.ReadUnaligned<ulong>(ref Unsafe.Add(ref line, p - 8)) & 0x0F0F0F0F0F0F0F0FUL;
                    ulong wPre = Unsafe.ReadUnaligned<ulong>(ref Unsafe.Add(ref line, pEnd - 8)) & (0x0F0F0F0F0F0F0F0FUL << ((8 - nPre) << 3));
                    IndexTriple tri = LeanIndex3(wHi, wLo, wPre);
                    num = (long)tri.A * 100_000_000L + tri.B;
                    pre = (int)tri.C;
                }
                else
                {
                    ReadOnlySpan<byte> s = MemoryMarshal.CreateReadOnlySpan(ref line, 128);
                    if (!TryParsePlainLong(s[numAt..], out num, out int consumed)) break;
                    int p = numAt + consumed;
                    if (p + 10 >= 128
                        || ((BinaryPrimitives.ReadUInt64LittleEndian(s.Slice(p, 8)) ^ NameNumPreSep) & NameNumPreSepMask) != 0)
                        break;
                    p += 7;
                    if (!TryParsePlainIntAt(s, ref p, out pre)) break;
                    if (p + 2 >= 128 || s[p] != (byte)'}' || s[p + 1] != (byte)'}' || s[p + 2] != (byte)'\n') break;
                    pEnd = p;
                }

                if (!_nameTable.TryGet(pre, out NameId prefix)) break;
                _nameTable.AppendDense(_names.NumUnchecked(prefix, num));
                lineBytes = pEnd + 3;
            }
            else
            {
                break;
            }

            nextName++;
            pos += lineBytes;
            if (++lastDigit == 10)
            {
                lastDigit = 0;
                if (++tensDigit < 10 && nameLength >= 2)
                {
                    headExpected += _nameRunHeadCarry10;
                }
                else
                {
                    int nextLength = DecimalLength(nextName);
                    if (nextLength > 8)
                    {
                        _nameRunCount = -1;
                        break;
                    }
                    NameHeadState next = MakeNameHead(nextName);
                    nameLength = next.Length;
                    headExpected = next.Expected;
                    headMask = next.Mask;
                    headStep = next.Step;
                    _nameRunHeadCarry10 = next.Carry10;
                    headLen = 8 + nameLength;
                    tensDigit = (nextName / 10) % 10;
                }
            }
            else
            {
                headExpected += headStep;
            }
        }

        int entered = nextName - firstName;
        if (entered != 0)
        {
            _line += entered;
            PlainRecords += entered;
            if (_nameRunCount >= 0)
            {
                _nameRunCount = nextName;
                _nameRunHeadExpected = headExpected;
                _nameRunHeadMask = headMask;
                _nameRunHeadStep = headStep;
                _nameRunLength = nameLength;
                _nameRunDigit = lastDigit;
                _nameRunTensDigit = tensDigit;
            }
        }
        return pos;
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
                        if (length == 0) continue;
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

        var r = new Utf8JsonReader(line, isFinalBlock: true, state: default);

        if (!r.Read() || r.TokenType != JsonTokenType.StartObject)
            throw Error(ExportErrorCode.MalformedJson, "Expected a JSON object.");

        // Peek the record's discriminator without committing to property order: scan a copy
        // for the first property that names a record kind.
        RecordKind kind = PeekKind(line, out string discriminator, out bool sawIndex);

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
        var r = new Utf8JsonReader(line, isFinalBlock: true, state: default);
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
        long num = -1;
        bool isNum = false, sawPayload = false;

        while (NextProperty(ref r, out string prop))
        {
            switch (prop)
            {
                case "in": index = ReadInt(ref r); break;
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
                        // bounded by Int32. Real Lean core contains components above 2^31
                        // (they are hashes), which a naive integer read rejects.
                        else if (p == "i") num = ReadLong(ref r);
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
            ? _names.Num(prefix, num)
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
                case "il": index = ReadInt(ref r); break;
                case "succ": result = _levels.Succ(ResolveLevel(ReadInt(ref r))); break;
                case "param": result = _levels.Param(ResolveName(ReadInt(ref r))); break;
                case "max":
                {
                    (int a, int b) = ReadIntPair(ref r);
                    result = _levels.Max(ResolveLevel(a), ResolveLevel(b));
                    break;
                }
                case "imax":
                {
                    (int a, int b) = ReadIntPair(ref r);
                    result = _levels.IMax(ResolveLevel(a), ResolveLevel(b));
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
                case "ie": index = ReadInt(ref r); break;
                case "bvar": result = _exprs.BVar((uint)ReadInt(ref r)); break;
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
                    while (NextProperty(ref r, out string p))
                    {
                        switch (p)
                        {
                            case "name": name = ReadInt(ref r); break;
                            case "type": type = ReadInt(ref r); break;
                            case "value": value = ReadInt(ref r); break;
                            case "body": body = ReadInt(ref r); break;
                            case "nondep": _ = ReadBool(ref r); break;   // not kernel-relevant
                            default: throw Error(ExportErrorCode.UnknownProperty, $"Unexpected '{p}' in a letE payload.");
                        }
                    }
                    if (name < 0 || type < 0 || value < 0 || body < 0)
                        throw Error(ExportErrorCode.MissingProperty, "A letE payload is missing a required field.");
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
                            case "idx": idx = ReadInt(ref r); break;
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
                    while (NextProperty(ref r, out string p))
                    {
                        if (p == "expr") inner = ReadInt(ref r);
                        else SkipValue(ref r);
                    }
                    if (inner < 0) throw Error(ExportErrorCode.MissingProperty, "An mdata payload is missing 'expr'.");
                    result = ResolveExpr(inner);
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
        if (_options.RequireSequentialIndices && shifted != _exprTable.DenseCount)
            throw Error(ExportErrorCode.NonSequentialIndex,
                $"Expected expression index {_exprIdentityCount + _exprTable.DenseCount}, found {index}.");
        _exprTable.Define(shifted, result);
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
        int i = 0;
        while (i < s.Length)
        {
            byte b = s[i];
            if (b == (byte)'"')
            {
                if (!ascii && !System.Text.Unicode.Utf8.IsValid(s[..i])) return -1;
                return i;
            }
            if (b < 0x20 || b == (byte)'\\') return -1;
            if (b >= 0x80) ascii = false;
            i++;
        }
        return -1;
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
            2 => _levels.Max(ResolveLevel(a), ResolveLevel(b)),
            _ => _levels.IMax(ResolveLevel(a), ResolveLevel(b)),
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
            if (length < 0 || !line[(p + length)..].SequenceEqual("\"}"u8)) return false;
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

        _decls.Add(new ExportedInductive(types, ctors, recs));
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
                case "quot": _decls.Add(ReadQuot(ref r)); break;
                case "inductive": _decls.Add(ReadInductive(ref r)); break;
                default: throw Error(ExportErrorCode.UnknownRecordKind, $"Unknown declaration kind '{prop}'.");
            }
        }
    }

    private ExportedAxiom ReadAxiom(ref Utf8JsonReader r)
    {
        ExpectStartObject(ref r);
        int name = -1, type = -1;
        NameId[] lp = [];
        bool isUnsafe = false;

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
        CheckSafety(isUnsafe);
        return new ExportedAxiom(ResolveName(name), lp, ResolveExpr(type), isUnsafe);
    }

    private ExportedDefinition ReadDefinition(ref Utf8JsonReader r)
    {
        ExpectStartObject(ref r);
        int name = -1, type = -1, value = -1;
        NameId[] lp = [], all = [];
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
        return new ExportedDefinition(ResolveName(name), lp, ResolveExpr(type), ResolveExpr(value), hints, safety, all);
    }

    private ExportedTheorem ReadTheorem(ref Utf8JsonReader r)
    {
        ExpectStartObject(ref r);
        int name = -1, type = -1, value = -1;
        NameId[] lp = [], all = [];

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
        return new ExportedTheorem(ResolveName(name), lp, ResolveExpr(type), ResolveExpr(value), all);
    }

    private ExportedOpaque ReadOpaque(ref Utf8JsonReader r)
    {
        ExpectStartObject(ref r);
        int name = -1, type = -1, value = -1;
        NameId[] lp = [], all = [];
        bool isUnsafe = false;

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
        CheckSafety(isUnsafe);
        return new ExportedOpaque(ResolveName(name), lp, ResolveExpr(type), ResolveExpr(value), isUnsafe, all);
    }

    private ExportedQuot ReadQuot(ref Utf8JsonReader r)
    {
        ExpectStartObject(ref r);
        int name = -1, type = -1;
        NameId[] lp = [];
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
        return new ExportedQuot(ResolveName(name), lp, ResolveExpr(type), kind);
    }

    private ExportedInductive ReadInductive(ref Utf8JsonReader r)
    {
        ExpectStartObject(ref r);
        List<InductiveType> types = [];
        List<ConstructorInfo> ctors = [];
        List<RecursorInfo> recs = [];

        while (NextProperty(ref r, out string p))
        {
            switch (p)
            {
                case "types":
                    ExpectStartArray(ref r);
                    while (StartOfArrayElement(ref r)) types.Add(ReadInductiveType(ref r));
                    break;
                case "ctors":
                    ExpectStartArray(ref r);
                    while (StartOfArrayElement(ref r)) ctors.Add(ReadConstructor(ref r));
                    break;
                case "recs":
                    ExpectStartArray(ref r);
                    while (StartOfArrayElement(ref r)) recs.Add(ReadRecursor(ref r));
                    break;
                default:
                    throw Error(ExportErrorCode.UnknownProperty, $"Unexpected '{p}' on an inductive.");
            }
        }

        Require(types.Count > 0, "An inductive declaration has no types.");
        return new ExportedInductive([.. types], [.. ctors], [.. recs]);
    }

    private bool HasFeatures => LeanProfile.Renovated && _metadata?.FormatVersion == "3.2.0";

    private InductiveType ReadInductiveType(ref Utf8JsonReader r)
    {
        int name = -1, type = -1;
        long numParams = -1, numIndices = -1, numNested = 0;
        NameId[] lp = [], all = [], ctors = [];
        bool isRec = false, isUnsafe = false, isReflexive = false;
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
        CheckSafety(isUnsafe);
        InductiveFeatures? features = null;
        if (HasFeatures)
        {
            Require(imp.HasValue && k.HasValue && projections.HasValue && eta.HasValue && large.HasValue,
                "An inductive type is missing a feature flag.");
            features = new InductiveFeatures(imp == true, k == true, projections == true, eta == true, large == true);
        }
        return new InductiveType(ResolveName(name), lp, ResolveExpr(type), (uint)numParams, (uint)numIndices,
            all, ctors, (uint)numNested, isRec, isUnsafe, isReflexive, features);
    }

    private ConstructorInfo ReadConstructor(ref Utf8JsonReader r)
    {
        int name = -1, type = -1, induct = -1;
        long cidx = -1, numParams = -1, numFields = -1;
        NameId[] lp = [];
        bool isUnsafe = false;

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
        CheckSafety(isUnsafe);
        return new ConstructorInfo(ResolveName(name), lp, ResolveExpr(type), ResolveName(induct),
            (uint)cidx, (uint)numParams, (uint)numFields, isUnsafe);
    }

    private RecursorInfo ReadRecursor(ref Utf8JsonReader r)
    {
        int name = -1, type = -1;
        long numParams = -1, numIndices = -1, numMotives = -1, numMinors = -1;
        NameId[] lp = [], all = [];
        List<RecursorRule> rules = [];
        bool k = false, isUnsafe = false;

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
                    while (StartOfArrayElement(ref r)) rules.Add(ReadRule(ref r));
                    break;
                default: throw Error(ExportErrorCode.UnknownProperty, $"Unexpected '{p}' on a recursor.");
            }
        }

        Require(name >= 0 && type >= 0 && numParams >= 0 && numIndices >= 0 && numMotives >= 0 && numMinors >= 0,
            "A recursor is missing a required field.");
        CheckSafety(isUnsafe);
        return new RecursorInfo(ResolveName(name), lp, ResolveExpr(type), all,
            (uint)numParams, (uint)numIndices, (uint)numMotives, (uint)numMinors, [.. rules], k, isUnsafe);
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
        if (!r.TryGetInt32(out int v) || v < 0)
            throw Error(ExportErrorCode.IndexOutOfRange, "Expected a non-negative 32-bit integer.");
        return v;
    }

    private long ReadLong(ref Utf8JsonReader r)
    {
        if (!r.Read()) throw Error(ExportErrorCode.MalformedJson, "Expected a value.");
        if (r.TokenType != JsonTokenType.Number)
            throw Error(ExportErrorCode.WrongPropertyType, $"Expected a number, found {r.TokenType}.");
        if (!r.TryGetInt64(out long v) || v < 0)
            throw Error(ExportErrorCode.InvalidLiteral, "Expected a non-negative 64-bit integer.");
        return v;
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
        if (s.Length == 0 || !BigInteger.TryParse(s, out BigInteger v) || v.Sign < 0)
            throw Error(ExportErrorCode.InvalidLiteral, $"'{s}' is not a natural number literal.");
        return v;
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
            if (p == "regular") { height = (uint)ReadInt(ref r); saw = true; }
            else throw Error(ExportErrorCode.UnknownProperty, $"Unexpected '{p}' in hints.");
        }

        if (!saw) throw Error(ExportErrorCode.MissingProperty, "A hints object is missing 'regular'.");
        return ReducibilityHint.Regular(height);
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

        if (_options.RequireSequentialIndices && declared != table.DenseCount)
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
        return value;
    }

    /// <summary>
    /// The indices a file has defined so far in one of its three tables.
    /// </summary>
    /// <remarks>
    /// The format asks only that an index be unused when it is defined and defined before it is
    /// referred to. Real exporters number consecutively, so the consecutive run lives in a list;
    /// an index beyond it is kept aside rather than padded up to, because a single record naming
    /// index two billion would otherwise ask for eight gigabytes of nothing. A gap is never a
    /// defined entry: referring to one is a forward reference like any other.
    /// </remarks>
    private sealed class IndexTable<T>
    {
        private readonly List<T> _dense = [];
        private Dictionary<int, T>? _sparse;

        public IndexTable() { }

        public IndexTable(T first) => _dense.Add(first);

        /// <summary>The length of the consecutive run starting at zero.</summary>
        public int DenseCount => _dense.Count;

        public bool IsSequentialNext(int index) => _sparse is null && index == _dense.Count;

        public bool IsDefined(int index)
            => (uint)index < (uint)_dense.Count || (_sparse is not null && _sparse.ContainsKey(index));

#if DIESIS_V5
        public ReadOnlySpan<T> DenseSpan
        {
            [MethodImpl(MethodImplOptions.AggressiveInlining)]
            get => CollectionsMarshal.AsSpan(_dense);
        }

        public void EnsureDenseCapacity(int capacity) => _dense.EnsureCapacity(capacity);

        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public void AppendDense(T value) => _dense.Add(value);

        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        public bool TryGet(int index, out T value)
        {
            if ((uint)index < (uint)_dense.Count)
            {
                value = _dense[index];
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
            if (index != _dense.Count)
            {
                (_sparse ??= []).Add(index, value);
                return;
            }

            _dense.Add(value);
            while (_sparse is not null && _sparse.Remove(_dense.Count, out T? next))
                _dense.Add(next);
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
