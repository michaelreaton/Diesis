// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

#if DIESIS_V5
using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Runtime.CompilerServices;
using System.Runtime.Intrinsics.X86;
using System.Text;
using Diesis.Load;
using Xunit;
using static Diesis.Tests.TermArrays;

namespace Diesis.Tests;

/// <summary>
/// Lines whose own index has nine digits give the terms, support and errors of the general
/// reader, and the storage for the terms is made for the number that the last lines state.
/// </summary>
/// <remarks>
/// A file with so many terms takes gigabytes. These tests make the storage for it, which takes
/// address space only, enter the first few terms, and go on at an index near a hundred
/// million. The reference is the general reader at the same place.
/// </remarks>
public sealed class Round34Slot256ReaderTests
{
    private const int Block = 1 << 18;
    private const int Hundred = 100_000_000;
    // The block in which a term begins.
    private static int BlockOf(int term) => (int)((long)term * TermNodes.Step >> (18 + TermNodes.BlockShift));
    // Terms 0 to 199 exist in every such reader: a sort, variables 0 to 74, then applications.
    private const int Seeds = 200;

    [UnsafeAccessor(UnsafeAccessorKind.Field, Name = "_exprs")]
    private static extern ref ExprArena Arena(ExportReader reader);
    [UnsafeAccessor(UnsafeAccessorKind.Field, Name = "_exprIdentityCount")]
    private static extern ref int Count(ExportReader reader);
    [UnsafeAccessor(UnsafeAccessorKind.Field, Name = "_line")]
    private static extern ref long Line(ExportReader reader);
    [UnsafeAccessor(UnsafeAccessorKind.Field, Name = "_runCount")]
    private static extern ref int RunCount(ExportReader reader);
    [UnsafeAccessor(UnsafeAccessorKind.Method, Name = "ReadSequentialFast")]
    private static extern void ReadFast(ExportReader reader, Stream stream);
    [UnsafeAccessor(UnsafeAccessorKind.Method, Name = "ParseLine")]
    private static extern void ParseLine(ExportReader reader, ReadOnlySpan<byte> line);
    [UnsafeAccessor(UnsafeAccessorKind.Method, Name = "ConsumeRun")]
    private static extern int ConsumeRun(ExportReader reader, byte[] buffer, int from, int end, int maxLineBytes);
    [UnsafeAccessor(UnsafeAccessorKind.Field, Name = "_blocks")]
    private static extern ref TermUnit[][] Blocks(ExprArena arena);
    [UnsafeAccessor(UnsafeAccessorKind.Field, Name = "_maxFVarBlocks")]
    private static extern ref uint[]?[] FreeVariableBlocks(ExprArena arena);
    [UnsafeAccessor(UnsafeAccessorKind.Field, Name = "_bulkContiguous")]
    private static extern ref TermUnit[]? Contiguous(ExprArena arena);

    [UnsafeAccessor(UnsafeAccessorKind.Field, Name = "_letNames")]
    private static extern ref List<ExprArena.LetName> LetNames(ExprArena arena);

    private static byte[] Bytes(IEnumerable<string> lines) => Encoding.UTF8.GetBytes(string.Join('\n', lines) + "\n");

    private static string App(int ie, long fn, long arg) => $"{{\"app\":{{\"arg\":{arg},\"fn\":{fn}}},\"ie\":{ie}}}";
    private static string Forall(int ie, long type, long body, string binder, int name = 2)
        => $"{{\"forallE\":{{\"binderInfo\":\"{binder}\",\"body\":{body},\"name\":{name},\"type\":{type}}},\"ie\":{ie}}}";
    private static string Lam(int ie, long type, long body, string binder, int name = 2)
        => $"{{\"ie\":{ie},\"lam\":{{\"binderInfo\":\"{binder}\",\"body\":{body},\"name\":{name},\"type\":{type}}}}}";
    private static string Let(int ie, long type, long value, long body)
        => $"{{\"ie\":{ie},\"letE\":{{\"body\":{body},\"name\":2,\"nondep\":false,\"type\":{type},\"value\":{value}}}}}";
    private static string Proj(int ie, long of) => $"{{\"ie\":{ie},\"proj\":{{\"idx\":1,\"struct\":{of},\"typeName\":1}}}}";

    private static readonly string[] Binders = ["default", "implicit", "instImplicit", "strictImplicit"];

    /// <summary>A reader that has the seeds and goes on at a chosen index.</summary>
    private sealed class Far
    {
        internal readonly ExportReader Reader;
        internal readonly ExprArena Terms;
        internal readonly int From;
        private readonly bool _direct;

        /// <param name="tail">Whether the lines go to the block after the contiguous storage.</param>
        internal Far(int from, bool direct, bool tail = false)
        {
            From = from;
            _direct = direct;
            Reader = new ExportReader(new ExportReaderOptions { InternLoadedNodes = false, ReadPlainRecords = direct, DecodeAhead = false });
            Terms = Arena(Reader);
            // What earlier tests left behind takes room as well.
            GC.Collect(2, GCCollectionMode.Forced, blocking: true, compacting: false);
            // The store takes this room only where half of the free memory holds it, and with 14 GB in all the second
            // reader of a test did not get it beside the first. Here it is address space, most of which nobody writes
            // to, so what is free does not matter.
            Func<bool, long> usual = ExprArena.FreeMemory;
            ExprArena.FreeMemory = static _ => long.MaxValue;
            try { Terms.BeginBulkLoad(tail ? TermsIn(BlockOf(from), 18) : from + 4L * Block); }
            finally { ExprArena.FreeMemory = usual; }
            Assert.NotNull(Contiguous(Terms));
            var lines = new List<string>
            {
                ReaderTests.Header,
                "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"C\"}}",
                "{\"in\":2,\"str\":{\"pre\":0,\"str\":\"x\"}}",
                "{\"ie\":0,\"sort\":0}",
            };
            for (int v = 0; v < 75; v++) lines.Add($"{{\"bvar\":{v},\"ie\":{v + 1}}}");
            for (int ie = 76; ie < Seeds; ie++) lines.Add(App(ie, ie % 75 + 1, ie * 7 % 75));
            foreach (string line in lines)
            {
                Line(Reader)++;
                ParseLine(Reader, Encoding.UTF8.GetBytes(line));
            }
            Assert.Equal(Seeds, Terms.Count);
            // The terms between the seeds and the chosen index are not there, and the array holds what lay in its memory
            // before. A changed byte can cut a number short, and the reader enters a term with it before it
            // refuses the line. Those that such a number can name are the same in every reader.
            for (int ie = from; ie < from + 64; ie++)
                for (int cut = ie / 10; cut >= Seeds; cut /= 10)
                    Contiguous(Terms).AsSpan(cut * TermNodes.Step, TermNodes.Step).Clear();
            Back();
        }

        internal void Back()
        {
            Terms.CommitBulk(From);
            LetNames(Terms).Clear();
            Count(Reader) = From;
            Line(Reader) = 0;
            RunCount(Reader) = -1;
        }

        internal string? Read(byte[] text)
        {
            Back();
            try
            {
                if (_direct) ReadFast(Reader, new MemoryStream(text));
                else
                {
                    for (int at = 0; at < text.Length;)
                    {
                        int end = Array.IndexOf(text, (byte)'\n', at);
                        if (end < 0) end = text.Length;
                        Line(Reader)++;
                        if (end > at) ParseLine(Reader, text.AsSpan(at, end - at));
                        at = end + 1;
                    }
                }
                return null;
            }
            catch (ExportFormatException e)
            {
                return $"{e.Code} at {e.Line}: {e.Message}";
            }
        }
    }

    private static bool Room => GC.GetGCMemoryInfo().TotalAvailableMemoryBytes > 12L << 30;

    private static bool Same(Far general, Far direct, byte[] text)
    {
        string? expected = general.Read(text);
        Assert.Equal(expected, direct.Read(text));
        Assert.Equal(Line(general.Reader), Line(direct.Reader));
        Assert.Equal(general.Terms.Count, direct.Terms.Count);
        Assert.Equal(LetNames(general.Terms), LetNames(direct.Terms));
        for (uint i = (uint)general.From; i < (uint)general.Terms.Count; i++)
        {
            var id = Nth(i);
            if (!general.Terms[id].Equals(direct.Terms[id]) || general.Terms.SupportMask(id) != direct.Terms.SupportMask(id))
                Assert.Fail($"Term {i}: {general.Terms[id]} / {direct.Terms[id]}, "
                    + $"{general.Terms.SupportMask(id):x8} / {direct.Terms.SupportMask(id):x8}");
        }
        return expected is null;
    }

    private static List<string> Mixed(int from, int count, int seed)
    {
        var random = new Random(seed);
        var lines = new List<string>(count);
        for (int ie = from; ie < from + count; ie++)
        {
            long Child() => ie == from || random.Next(3) == 0
                ? random.Next(Seeds) : ie - 1 - random.Next(Math.Min(ie - from, random.Next(2) == 0 ? 8 : 2000));
            string binder = Binders[random.Next(4)];
            // Runs of one kind, and any kind in between.
            int kind = (ie / 41 % 3) switch { 0 => 0, 1 => random.Next(3), _ => random.Next(7) };
            lines.Add(kind switch
            {
                0 => App(ie, Child(), Child()),
                1 => Forall(ie, Child(), Child(), binder),
                2 => Lam(ie, Child(), Child(), binder),
                3 => $"{{\"const\":{{\"name\":1,\"us\":[]}},\"ie\":{ie}}}",
                4 => Let(ie, Child(), Child(), Child()),
                5 => Proj(ie, Child()),
                _ => $"{{\"ie\":{ie},\"sort\":0}}",
            });
        }
        return lines;
    }

    [Theory]
    // Over the change from eight digits to nine, and over the start of a block.
    [InlineData(Hundred - 1500, false)]
    [InlineData(Hundred - 1500, true)]
    [InlineData(382 * Block - 1500, false)]
    [InlineData(382 * Block + 7, true)]
    [InlineData(200_000_000 - 1500, false)]
    public void Terms_past_a_hundred_million_are_those_of_the_general_reader(int from, bool tail)
    {
        if (!Room) return;
        var general = new Far(from, direct: false, tail);
        var direct = new Far(from, direct: true, tail);
        for (int seed = 1; seed <= 4; seed++) Assert.True(Same(general, direct, Bytes(Mixed(from, 6000, seed))));
    }

    // One id of each width that is a term, with the seeds' terms at the places between.
    private static readonly int[] OfWidth = [0, 7, 42, 123, 4321, 54321, 654321, 7654321, 87654321, Hundred + 5];

    // A variable at another place. A leaf holds its own id.
    private static Node At(in Node variable, int id)
    {
        Assert.Equal(ExprKind.BVar, variable.Tag);
        return new(variable.Tag, variable.Binder, variable.Flags, variable.LooseBVars, variable.Reads, variable.A, variable.B, Nth(id).Value);
    }

    private static void Fill(Far far)
    {
        TermUnit[] terms = Contiguous(far.Terms)!;
        ref Node Term(int id) => ref TermNodes.At(terms, Nth(id).Value);
        for (int width = 4; width <= 8; width++) Term(OfWidth[width]) = At(Term(width * 2), OfWidth[width]);
        for (int i = 0; i < 10; i++) Term(Hundred + i) = At(Term(i + 1), Hundred + i);
    }

    // Names of up to eight digits, all of them the anonymous one but the first few.
    private static void ManyNames(Far far)
    {
        object table = typeof(ExportReader).GetField("_nameTable", BindingFlags.NonPublic | BindingFlags.Instance)!.GetValue(far.Reader)!;
        table.GetType().GetMethod("EnsureDenseCapacity")!.Invoke(table, [20_000_000]);
        table.GetType().GetMethod("SetDenseCount")!.Invoke(table, [20_000_000]);
    }

    [Fact]
    public void Every_pair_of_widths_is_read_in_the_run()
    {
        if (!Room || !Avx2.IsSupported || !Bmi2.IsSupported) return;
        const int from = Hundred + 10;
        var general = new Far(from, direct: false);
        var direct = new Far(from, direct: true);
        Fill(general);
        Fill(direct);
        ManyNames(general);
        ManyNames(direct);
        int[] names = [0, 2, 10, 234, 2345, 23456, 234567, 2345678, 12345678];

        var lines = new List<string>();
        int ie = from;
        for (int fn = 1; fn <= 9; fn++)
            for (int arg = 1; arg <= 9; arg++) lines.Add(App(ie++, OfWidth[fn], OfWidth[arg]));
        // Each layout before a line of every kind.
        for (int next = 0; next < 4; next++)
        {
            for (int body = 1; body <= 9; body++)
                for (int name = 1; name <= Math.Min(8, 16 - body); name++)
                    for (int type = 1; type <= 9; type++)
                    {
                        string binder = Binders[(body + name + type) % 4];
                        lines.Add(next < 2
                            ? Lam(ie++, OfWidth[type], OfWidth[body], binder, names[name])
                            : Forall(ie++, OfWidth[type], OfWidth[body], binder, names[name]));
                        if (next == 0) lines.Add(App(ie++, 3, OfWidth[body]));
                        if (next == 1) lines.Add($"{{\"const\":{{\"name\":1,\"us\":[]}},\"ie\":{ie++}}}");
                    }
        }
        for (int i = 0; i < 6; i++) lines.Add(App(ie++, 3, 4));
        byte[] text = Bytes(lines);
        Assert.True(Same(general, direct, text));

        // The run takes all of them itself, up to the end of the buffer. Read alone, a line with
        // a child of nine digits is one that it leaves, so none was.
        direct.Back();
        int at = ConsumeRun(direct.Reader, text, 0, text.Length, int.MaxValue - 1);
        Assert.InRange(text.Length - at, 0, 127);

        // Together these are longer than what is compared at once.
        lines = [Lam(from, 3, OfWidth[9], "default", 12345678), Forall(from + 1, 3, OfWidth[9], "implicit", 12345678)];
        for (int i = 2; i < 12; i++) lines.Add(App(from + i, 3, 4));
        Assert.True(Same(general, direct, Bytes(lines)));
    }

    public static TheoryData<int> Shapes() => [.. Enumerable.Range(0, 13)];

    [Theory]
    [MemberData(nameof(Shapes))]
    public void Every_byte_of_a_line_with_nine_digits_is_compared(int shape)
    {
        if (Room) EveryByteIsCompared(Hundred + 10, shape, tail: false);
    }

    public static TheoryData<int> ShapesOfEightDigits() => [.. Enumerable.Range(0, 16)];

    /// <summary>
    /// With eight digits the end of a line is longer than the sixteen bytes that are compared for shorter ones. A line
    /// that the run refuses is compared again by the reader of single lines, which must refuse it too.
    /// </summary>
    [Theory]
    [MemberData(nameof(ShapesOfEightDigits))]
    public void Every_byte_of_a_line_with_eight_digits_is_compared(int shape)
    {
        EveryByteIsCompared(12_345_670, shape, tail: false);
        EveryByteIsCompared((47 * Block) + 10, shape, tail: true);
    }

    private static void EveryByteIsCompared(int from, int shape, bool tail)
    {
        int at = from + 30, digits = at < Hundred ? 8 : 9;
        var general = new Far(from, direct: false, tail);
        var direct = new Far(from, direct: true, tail);
        var lines = new List<string>();
        for (int ie = from; ie < at; ie++) lines.Add(App(ie, ie % 75 + 1, ie * 7L % 75));
        lines.Add(shape switch
        {
            0 => App(at, at - 1, at - 7),
            1 => App(at, 40, at - 3),
            2 => App(at, at - 2, 5),
            < 7 => Forall(at, at - 4, at - 5, Binders[shape - 3]),
            < 11 => Lam(at, at - 4, at - 5, Binders[shape - 7]),
            11 => Let(at, 1, at - 1, 3),
            12 => $"{{\"ie\":{at},\"sort\":0}}",
            13 => $"{{\"const\":{{\"name\":1,\"us\":[]}},\"ie\":{at}}}",
            14 => $"{{\"const\":{{\"name\":1,\"us\":[0,0,0]}},\"ie\":{at}}}",
            _ => $"{{\"const\":{{\"name\":1,\"us\":[0,0,0,0,0,0,0,0,0]}},\"ie\":{at}}}",
        });
        lines.Add(shape % 2 == 0 ? App(at + 1, at, 3) : Lam(at + 1, 1, at, "default"));
        for (int ie = at + 2; ie < at + 14; ie++) lines.Add(App(ie, ie - 1, 3));
        byte[] good = Bytes(lines);
        Assert.True(Same(general, direct, good));

        int start = Bytes(lines.Take(30)).Length;
        for (int i = start; i < start + lines[30].Length + 20; i++)
        {
            // Digits would name terms that are not there: see the numbers below.
            foreach (byte other in "/:a}\n\"\0,\u007f"u8)
            {
                if (good[i] == other) continue;
                byte old = good[i];
                good[i] = other;
                Same(general, direct, good);
                good[i] = old;
            }
        }

        // The own index is compared in every digit.
        int index = lines[30].IndexOf("\"ie\":", StringComparison.Ordinal) + 5;
        for (int digit = 0; digit < digits; digit++)
        {
            byte old = good[start + index + digit];
            good[start + index + digit] = (byte)(old == '9' ? '8' : old + 1);
            Assert.False(Same(general, direct, good));
            good[start + index + digit] = old;
        }
    }

    [Theory]
    [InlineData("100000040")] // the term itself
    [InlineData("100000041")]
    [InlineData("199999999")]
    [InlineData("300000000")]
    [InlineData("400000000")] // a first digit that the run does not read
    [InlineData("500000001")]
    [InlineData("858993460")] // five times this, once kept in 32 bits, is 4 more than 2^32
    [InlineData("899999999")]
    [InlineData("999999999")]
    [InlineData("000000001")]
    [InlineData("010000001")]
    [InlineData("1000000001")]
    [InlineData("4294967296")]
    [InlineData("10000000001")]
    [InlineData("")]
    [InlineData("-10000001")]
    public void Numbers_that_name_no_earlier_term_are_refused_alike(string number)
    {
        if (!Room) return;
        const int from = Hundred + 10, at = from + 30;
        var general = new Far(from, direct: false);
        var direct = new Far(from, direct: true);
        string[] bad =
        [
            App(at, 3, 77777).Replace("77777", number, StringComparison.Ordinal),
            App(at, 77777, at - 1).Replace("77777", number, StringComparison.Ordinal),
            Forall(at, 77777, 1, "default").Replace("77777", number, StringComparison.Ordinal),
            Forall(at, 1, 77777, "implicit").Replace("77777", number, StringComparison.Ordinal),
            Lam(at, 77777, at - 1, "default").Replace("77777", number, StringComparison.Ordinal),
            Lam(at, at - 1, 77777, "instImplicit").Replace("77777", number, StringComparison.Ordinal),
        ];
        foreach (string line in bad)
        {
            var lines = new List<string>();
            for (int ie = from; ie < at; ie++) lines.Add(App(ie, ie % 75 + 1, ie * 7L % 75));
            lines.Add(line);
            for (int ie = at + 1; ie < at + 12; ie++) lines.Add(App(ie, 2, 3));
            Assert.False(Same(general, direct, Bytes(lines)));
        }
    }

    [Fact]
    public void Lines_go_on_where_the_run_ends_for_good()
    {
        const int from = 400_000_000 - 700;
        Far At(bool direct)
        {
            // Only the block that is written exists.
            var far = new Far(Block + 1, direct);
            Array.Resize(ref Blocks(far.Terms), 4096);
            Array.Resize(ref FreeVariableBlocks(far.Terms), 4096);
            Blocks(far.Terms)[BlockOf(from)] = new TermUnit[BlockBytes(18) / TermNodes.UnitBytes];
            return far;
        }

        Far general = At(false), direct = At(true);
        byte[] text = Bytes(Mixed(from, 1500, 5));
        Assert.Equal(BlockOf(from), BlockOf(from + 1500));
        foreach (Far far in new[] { general, direct })
        {
            typeof(Far).GetField(nameof(Far.From), BindingFlags.NonPublic | BindingFlags.Instance)!.SetValue(far, from);
        }
        Assert.True(Same(general, direct, text));
        Assert.Equal(from + 1500, direct.Terms.Count);
    }

    // ---- the storage made before reading --------------------------------

    private static ExportFile ReadAll(byte[] bytes, bool plain)
        => new ExportReader(new ExportReaderOptions { InternLoadedNodes = false, ReadPlainRecords = plain }).Read(new MemoryStream(bytes));

    private static List<string> Dense(int terms)
    {
        var lines = new List<string>(terms + 8)
        {
            ReaderTests.Header,
            "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"C\"}}",
            "{\"in\":2,\"str\":{\"pre\":0,\"str\":\"x\"}}",
        };
        for (int ie = 0; ie < terms; ie++)
        {
            lines.Add(ie < 40 ? $"{{\"bvar\":{ie},\"ie\":{ie}}}" : (ie % 11) switch
            {
                0 => Lam(ie, ie - 1, ie - 30, "default"),
                1 => Forall(ie, 13, ie / 2, "implicit"),
                2 => $"{{\"ie\":{ie},\"sort\":0}}",
                _ => App(ie, ie - 7, ie % 40),
            });
        }
        return lines;
    }

    [Theory]
    [InlineData(2 * Block, true)]
    [InlineData(2 * Block + 1, true)]
    [InlineData(2 * Block - 1, true)]
    [InlineData(3 * Block - 5000, true)]
    // Long lines without an index at the end leave the estimate from the length, which is short
    // of what these lines need by more than a block.
    [InlineData(5 * Block + 9, false)]
    public void Storage_of_any_size_gives_the_same_terms(int terms, bool stated)
    {
        List<string> lines = Dense(terms);
        if (!stated)
        {
            for (int i = 0; i < 2000; i++)
                lines.Add($"{{\"in\":{i + 3},\"str\":{{\"pre\":0,\"str\":\"{new string('n', 40)}{i}\"}}}}");
        }
        byte[] bytes = Bytes(lines);
        long made = ExportReader.ExpectedTerms(new MemoryStream(bytes), bytes.Length);
        if (stated) Assert.Equal(terms, made);
        else Assert.NotEqual(terms, made);

        ExportFile direct = ReadAll(bytes, plain: true), general = ReadAll(bytes, plain: false);
        Assert.Equal(terms, direct.Exprs.Count);
        Assert.Equal(terms, general.Exprs.Count);
        for (uint i = 0; i < (uint)terms; i++)
        {
            var id = Nth(i);
            if (!general.Exprs[id].Equals(direct.Exprs[id]) || general.Exprs.SupportMask(id) != direct.Exprs.SupportMask(id))
                Assert.Fail($"Term {i}: {general.Exprs[id]} / {direct.Exprs[id]}");
        }
        Assert.Equal(TermsIn(BlockOf(terms), 18), direct.Exprs.LoadedCount);
    }

    private sealed class Failing(byte[] bytes, long failFrom) : MemoryStream(bytes)
    {
        public override int Read(byte[] buffer, int offset, int count)
            => Position >= failFrom ? throw new IOException("gone") : base.Read(buffer, offset, count);

        public override int Read(Span<byte> buffer)
            => Position >= failFrom ? throw new IOException("gone") : base.Read(buffer);
    }

    [Fact]
    public void The_stated_number_is_only_a_hint()
    {
        const int length = 40_000_000;
        long usual = length / 59;
        long Of(string end, int start = 0)
        {
            var bytes = new byte[length + start];
            Array.Fill(bytes, (byte)' ');
            Encoding.UTF8.GetBytes(end).CopyTo(bytes, bytes.Length - end.Length);
            var stream = new MemoryStream(bytes) { Position = start };
            long made = ExportReader.ExpectedTerms(stream, length);
            // The reading starts where it would have.
            Assert.Equal(start, stream.Position);
            return made;
        }

        Assert.Equal(700_001, Of("{\"ie\":700000,\"sort\":0}\n"));
        Assert.Equal(700_001, Of("{\"bvar\":1,\"ie\":700000}", start: 12345));
        Assert.Equal(700_001, Of("{\"ie\":3}\n{\"bvar\":1,\"ie\":700000}\n{\"thm\":{\"all\":[1]}}\n"));
        Assert.Equal(usual, Of(""));
        Assert.Equal(usual, Of("{\"bvar\":1,\"ie\":}"));
        Assert.Equal(usual, Of("{\"bvar\":1,\"ie\":-5}"));
        // More than the bytes can hold, and more than fits a number.
        Assert.Equal(usual, Of("{\"bvar\":1,\"ie\":2000000}"));
        Assert.Equal(usual, Of("{\"bvar\":1,\"ie\":2147483647}"));
        Assert.Equal(usual, Of("{\"bvar\":1,\"ie\":99999999999999999999}"));
        Assert.Equal(0, ExportReader.ExpectedTerms(new MemoryStream(), 0));

        var failing = new Failing(new byte[length], length / 2);
        Assert.Equal(usual, ExportReader.ExpectedTerms(failing, length));
        Assert.Equal(0, failing.Position);
    }

    [Fact]
    public void A_wrong_last_index_is_refused_as_before()
    {
        List<string> lines = Dense(2 * Block + 20);
        lines[^1] = App(3 * Block, 1, 2);
        byte[] bytes = Bytes(lines);
        var general = Assert.Throws<ExportFormatException>(() => ReadAll(bytes, plain: false));
        var direct = Assert.Throws<ExportFormatException>(() => ReadAll(bytes, plain: true));
        Assert.Equal(general.Code, direct.Code);
        Assert.Equal(general.Line, direct.Line);
        Assert.Equal(general.Message, direct.Message);
    }
}
#endif
