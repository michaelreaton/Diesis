// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using System.Text;
using Diesis.Load;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// Reading with the lines decoded on a second thread gives the file, or the error, that
/// reading on one thread gives.
/// </summary>
/// <remarks>
/// Each test fails under one way of that not being so: a batch of lines entered out of order
/// or twice or not at all, a line's universe arguments or name taken from another line's, a
/// fault of the decoding thread raised before the lines that precede it or not raised, a line
/// counted differently, the decoding thread left reading after the reader has returned.
/// </remarks>
public sealed class ReaderDecodeAheadTests
{
    private const string Header = ReaderTests.Header;

    private static ExportReaderOptions Options(bool ahead, bool plain = true, int? maxLineBytes = null)
        => maxLineBytes is int max
            ? new ExportReaderOptions
            {
                DecodeAhead = ahead, ReadPlainRecords = plain, RequireSequentialIndices = false, MaxLineBytes = max,
            }
            : new ExportReaderOptions { DecodeAhead = ahead, ReadPlainRecords = plain, RequireSequentialIndices = false };

    private static ExportFile Read(bool ahead, string text, out ExportReader reader, bool plain = true)
    {
        using var ms = new MemoryStream(Encoding.UTF8.GetBytes(text));
        reader = new ExportReader(Options(ahead, plain));
        return reader.Read(ms);
    }

    private static void AssertSameFile(ExportFile one, ExportFile two)
    {
        Assert.Equal(one.Names.Count, two.Names.Count);
        Assert.Equal(one.Levels.Count, two.Levels.Count);
        Assert.Equal(one.Exprs.Count, two.Exprs.Count);
        Assert.Equal(one.Declarations.Count, two.Declarations.Count);
        for (int i = 0; i < one.Names.Count; i++)
            Assert.Equal(one.Names.Format(new NameId(i)), two.Names.Format(new NameId(i)));
        for (uint i = 0; i < (uint)one.Exprs.Count; i++)
        {
            var id = new ExprId(i);
            ExprKind kind = one.Exprs.Kind(id);
            Assert.Equal(kind, two.Exprs.Kind(id));
            switch (kind)
            {
                case ExprKind.App:
                    Assert.Equal((one.Exprs.AppFn(id), one.Exprs.AppArg(id)), (two.Exprs.AppFn(id), two.Exprs.AppArg(id)));
                    break;
                case ExprKind.Lam:
                case ExprKind.ForallE:
                    Assert.Equal(
                        (one.Exprs.BindingDomain(id), one.Exprs.BindingBody(id), one.Exprs.Binder(id), one.Exprs.BinderName(id)),
                        (two.Exprs.BindingDomain(id), two.Exprs.BindingBody(id), two.Exprs.Binder(id), two.Exprs.BinderName(id)));
                    break;
                case ExprKind.Const:
                    Assert.Equal(one.Exprs.ConstName(id), two.Exprs.ConstName(id));
                    Assert.True(one.Exprs.ConstLevels(id).SequenceEqual(two.Exprs.ConstLevels(id)), $"constant {i}");
                    break;
                case ExprKind.Sort:
                    Assert.Equal(one.Exprs.SortLevel(id), two.Exprs.SortLevel(id));
                    break;
                case ExprKind.BVar:
                    Assert.Equal(one.Exprs.BVarIndex(id), two.Exprs.BVarIndex(id));
                    break;
            }
        }

        for (int i = 0; i < one.Declarations.Count; i++)
        {
            Assert.Equal(one.Declarations[i].GetType(), two.Declarations[i].GetType());
            Assert.Equal(one.Declarations[i].Name, two.Declarations[i].Name);
        }
    }

    // ---- the same file ---------------------------------------------------

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void Leans_own_declarations_read_the_same_decoded_ahead(bool plain)
    {
        string text = LeanCorePrelude.Text();

        ExportFile alone = Read(ahead: false, text, out ExportReader aloneReader, plain);
        ExportFile ahead = Read(ahead: true, text, out ExportReader aheadReader, plain);

        Assert.Equal(aloneReader.Lines, aheadReader.Lines);
        Assert.Equal(aloneReader.PlainRecords, aheadReader.PlainRecords);
        AssertSameFile(alone, ahead);
    }

    /// <summary>
    /// A file of many batches in which every line is told from every other by what it
    /// defines: a chain of names, of constants with their own universe arguments, and of
    /// applications of each constant to the one before, with empty lines and lines the
    /// direct readers do not take among them.
    /// </summary>
    private static string ManyBatches(int count)
    {
        var lines = new List<string>
        {
            Header,
            """{"il":1,"succ":0}""",
            """{"il":2,"succ":1}""",
            """{"il":3,"succ":2}""",
            """{"ie":0,"sort":1}""",
        };
        int expr = 1;
        for (int i = 1; i <= count; i++)
        {
            // Chains of a hundred components, so that printing a name stays cheap.
            int prefix = i % 100 == 1 ? 0 : i - 1;
            lines.Add(i % 7 == 0
                ? "{\"in\":" + i + ",\"num\":{\"i\":" + i + ",\"pre\":" + prefix + "}}"
                : "{\"in\":" + i + ",\"str\":{\"pre\":" + prefix + ",\"str\":\"n" + i + "\"}}");
            string universes = (i % 4) switch { 0 => "", 1 => "1", 2 => "2,1", _ => "3,0,2" };
            lines.Add("{\"const\":{\"name\":" + i + ",\"us\":[" + universes + "]},\"ie\":" + expr + "}");
            lines.Add("{\"app\":{\"arg\":" + (expr - 1) + ",\"fn\":" + expr + "},\"ie\":" + (expr + 1) + "}");
            expr += 2;
            if (i % 5 == 0) lines.Add("");
            if (i % 11 == 0)
            {
                // The same record with a space in it, which only the general reader takes.
                lines.Add("{\"app\": {\"arg\":" + (expr - 1) + ",\"fn\":" + (expr - 2) + "},\"ie\":" + expr + "}");
                expr++;
            }
        }

        return string.Join('\n', lines) + "\n";
    }

    [Fact]
    public void A_file_of_many_batches_reads_the_same_decoded_ahead()
    {
        string text = ManyBatches(30_000);

        ExportFile alone = Read(ahead: false, text, out ExportReader aloneReader);
        ExportFile ahead = Read(ahead: true, text, out ExportReader aheadReader);

        Assert.True(aloneReader.Lines > 20 * 4096, "the file was meant to be many batches long");
        Assert.Equal(aloneReader.Lines, aheadReader.Lines);
        Assert.Equal(aloneReader.PlainRecords, aheadReader.PlainRecords);
        AssertSameFile(alone, ahead);

        // And it is the file that was written: the last name, and the last constant's universes.
        Assert.EndsWith("n29999", ahead.Names.Format(new NameId(29_999)), StringComparison.Ordinal);
        Assert.Equal(alone.Exprs.Count, ahead.Exprs.Count);
    }

    // ---- the same error --------------------------------------------------

    [Theory]
    [MemberData(nameof(ReaderPlainRecordTests.WrongRecords), MemberType = typeof(ReaderPlainRecordTests))]
    public void A_wrong_record_is_refused_with_the_same_error_decoded_ahead(string[] lines)
    {
        string text = string.Join('\n',
        [
            Header,
            """{"in":1,"str":{"pre":0,"str":"A"}}""",
            """{"il":1,"succ":0}""",
            """{"ie":0,"sort":1}""",
            .. lines,
        ]);

        foreach (bool plain in (bool[])[true, false])
        {
            var alone = Assert.Throws<ExportFormatException>(() => Read(ahead: false, text, out _, plain));
            var ahead = Assert.Throws<ExportFormatException>(() => Read(ahead: true, text, out _, plain));

            Assert.Equal(alone.Code, ahead.Code);
            Assert.Equal(alone.Line, ahead.Line);
            Assert.Equal(alone.Message, ahead.Message);
        }
    }

    [Theory]
    [InlineData(1)]
    [InlineData(4_000)]
    [InlineData(4_096)]
    [InlineData(4_097)]
    [InlineData(50_000)]
    public void A_wrong_record_deep_in_the_file_is_refused_at_its_own_line(int at)
    {
        // A reference to an application that is not defined yet, as line `at` after the prelude
        // of a long file whose every other line is good.
        var lines = new List<string>(ManyBatches(20_000).Split('\n'));
        int index = 5 + at;
        lines.Insert(index, """{"app":{"arg":0,"fn":999999999},"ie":999999998}""");
        string text = string.Join('\n', lines);

        var alone = Assert.Throws<ExportFormatException>(() => Read(ahead: false, text, out _));
        var ahead = Assert.Throws<ExportFormatException>(() => Read(ahead: true, text, out _));

        Assert.Equal(index + 1, alone.Line);
        Assert.Equal(alone.Code, ahead.Code);
        Assert.Equal(alone.Line, ahead.Line);
        Assert.Equal(alone.Message, ahead.Message);
    }

    [Fact]
    public void A_file_without_a_header_is_refused_the_same_decoded_ahead()
    {
        string text = """{"in":1,"str":{"pre":0,"str":"A"}}""" + "\n";

        var alone = Assert.Throws<ExportFormatException>(() => Read(ahead: false, text, out _));
        var ahead = Assert.Throws<ExportFormatException>(() => Read(ahead: true, text, out _));

        Assert.Equal((alone.Code, alone.Line, alone.Message), (ahead.Code, ahead.Line, ahead.Message));
    }

    // ---- faults of the decoding thread ------------------------------------

    /// <summary>
    /// A line longer than a line may be stops the decoding thread. The lines before it are
    /// entered first, so a line among them that is refused is what the reader reports, and
    /// with none the report is the long line's, as on one thread.
    /// </summary>
    /// <remarks>
    /// The long line is tried in the batch of lines the refused line is in, where the fault
    /// travels with that very batch, and two batches on.
    /// </remarks>
    [Theory]
    [InlineData(false, 3_000)]
    [InlineData(true, 3_000)]
    [InlineData(false, 9_000)]
    [InlineData(true, 9_000)]
    public void A_line_that_is_too_long_is_reported_after_the_lines_before_it(bool wrongLineFirst, int longAt)
    {
        var lines = new List<string>(ManyBatches(3_000).Split('\n'));
        if (wrongLineFirst)
            lines.Insert(2_000, """{"app":{"arg":0,"fn":999999999},"ie":999999998}""");
        lines.Insert(longAt, "{\"in\":777777,\"str\":{\"pre\":0,\"str\":\"" + new string('x', 5_000) + "\"}}");
        byte[] bytes = Encoding.UTF8.GetBytes(string.Join('\n', lines));

        Exception Fault(bool ahead)
        {
            using var ms = new MemoryStream(bytes);
            return Assert.ThrowsAny<Exception>(() => new ExportReader(Options(ahead, maxLineBytes: 1_000)).Read(ms));
        }

        Exception alone = Fault(ahead: false);
        Exception aheadFault = Fault(ahead: true);

        Assert.Equal(alone.GetType(), aheadFault.GetType());
        Assert.Equal(alone.Message, aheadFault.Message);
        if (wrongLineFirst)
            Assert.Equal(2_001, Assert.IsType<ExportFormatException>(aheadFault).Line);
        else
            Assert.IsType<ResourceLimitException>(aheadFault);
    }

    /// <summary>
    /// A stream that fails after a number of bytes, is slow from a given byte on, and counts
    /// the reads begun and the reads ended.
    /// </summary>
    private sealed class FailingStream(byte[] bytes, int failAt, int slowFrom = int.MaxValue) : Stream
    {
        private int _position;
        private int _ended;

        public int Reads { get; private set; }

        public int Ended => System.Threading.Volatile.Read(ref _ended);

        public override bool CanRead => true;
        public override bool CanSeek => false;
        public override bool CanWrite => false;
        public override long Length => throw new NotSupportedException();
        public override long Position { get => _position; set => throw new NotSupportedException(); }

        public override int Read(byte[] buffer, int offset, int count)
        {
            Reads++;
            try
            {
                if (_position >= slowFrom) System.Threading.Thread.Sleep(2);
                if (_position >= failAt) throw new IOException("the disk is gone");
                int n = Math.Min(Math.Min(count, 1_000), Math.Min(failAt, bytes.Length) - _position);
                Array.Copy(bytes, _position, buffer, offset, n);
                _position += n;
                return n;
            }
            finally
            {
                System.Threading.Interlocked.Increment(ref _ended);
            }
        }

        public override void Flush() { }
        public override long Seek(long offset, SeekOrigin origin) => throw new NotSupportedException();
        public override void SetLength(long value) => throw new NotSupportedException();
        public override void Write(byte[] buffer, int offset, int count) => throw new NotSupportedException();
    }

    /// <remarks>
    /// The stream fails within the batch of lines the refused line is in, and batches later.
    /// </remarks>
    [Theory]
    [InlineData(false, 3_000)]
    [InlineData(true, 3_000)]
    [InlineData(false, 20_000)]
    [InlineData(true, 20_000)]
    public void A_stream_that_fails_is_reported_as_it_is_on_one_thread(bool wrongLineFirst, int failAtLine)
    {
        var lines = new List<string>(ManyBatches(10_000).Split('\n'));
        if (wrongLineFirst)
            lines.Insert(2_000, """{"app":{"arg":0,"fn":999999999},"ie":999999998}""");
        Assert.True(lines.Count > failAtLine + 5_000, "the file was meant to go on after the failure");
        byte[] bytes = Encoding.UTF8.GetBytes(string.Join('\n', lines));
        int failAt = Encoding.UTF8.GetByteCount(string.Join('\n', lines.GetRange(0, failAtLine)));

        Exception Fault(bool ahead)
            => Assert.ThrowsAny<Exception>(
                () => new ExportReader(Options(ahead)).Read(new FailingStream(bytes, failAt)));

        Exception alone = Fault(ahead: false);
        Exception aheadFault = Fault(ahead: true);

        Assert.Equal(alone.GetType(), aheadFault.GetType());
        Assert.Equal(alone.Message, aheadFault.Message);
        Assert.Equal(wrongLineFirst ? typeof(ExportFormatException) : typeof(IOException), aheadFault.GetType());
    }

    [Fact]
    public void Nothing_reads_the_stream_once_the_reader_has_returned()
    {
        // The wrong line is early, and the file goes on for many batches after it: the
        // decoding thread is ahead, or waiting for an empty batch, when the reader gives up.
        var lines = new List<string>(ManyBatches(40_000).Split('\n'));
        lines.Insert(100, """{"app":{"arg":0,"fn":999999999},"ie":999999998}""");
        byte[] bytes = Encoding.UTF8.GetBytes(string.Join('\n', lines));
        var stream = new FailingStream(bytes, int.MaxValue);

        Assert.Throws<ExportFormatException>(() => new ExportReader(Options(ahead: true)).Read(stream));

        int reads = stream.Reads;
        System.Threading.Thread.Sleep(50);
        Assert.Equal(reads, stream.Reads);
        Assert.True(reads * 1_000L < bytes.Length, "the decoding thread was meant to be stopped before the end");
    }

    /// <summary>
    /// The reader waits for the decoding thread before it returns: a read of the stream that
    /// was under way when the reader gave up has ended by then, and none follows.
    /// </summary>
    [Fact]
    public void No_read_of_the_stream_is_under_way_once_the_reader_has_returned()
    {
        // The first batch of lines arrives quickly and holds a line that is refused. Every
        // read after it takes two milliseconds, so the decoding thread is inside one, with
        // most of a batch still to read, when the entering thread gives up.
        var lines = new List<string>(ManyBatches(10_000).Split('\n'));
        lines.Insert(100, """{"app":{"arg":0,"fn":999999999},"ie":999999998}""");
        Assert.True(lines.Count > 20_000);
        byte[] bytes = Encoding.UTF8.GetBytes(string.Join('\n', lines));
        int slowFrom = Encoding.UTF8.GetByteCount(string.Join('\n', lines.GetRange(0, 4_200)));
        var stream = new FailingStream(bytes, int.MaxValue, slowFrom);

        Assert.Throws<ExportFormatException>(() => new ExportReader(Options(ahead: true)).Read(stream));

        int begun = stream.Reads;
        int ended = stream.Ended;
        Assert.Equal(begun, ended);
        System.Threading.Thread.Sleep(100);
        Assert.Equal(begun, stream.Reads);
        Assert.Equal(ended, stream.Ended);
        Assert.True(begun * 1_000L < bytes.Length, "the decoding thread was meant to be stopped before the end");
    }
}
