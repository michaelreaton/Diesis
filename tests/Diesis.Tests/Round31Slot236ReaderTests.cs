// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Text;
using Diesis.Load;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// The run of applications and binders gives the terms, support and errors of the general reader
/// when a line is entered before all of its bytes have been compared, and when the start of an
/// application was compared together with the end of the line before it.
/// </summary>
/// <remarks>
/// Each test fails under one way of the run differing: a byte that no comparison covers, a line
/// refused after its node was written that leaves something behind, a pair of widths read with
/// another pair's layout, a carry into the tens taken twice, left out or taken past the end of
/// the buffer.
/// </remarks>
public sealed class Round31Slot236ReaderTests
{
    private sealed record Outcome(ExportFile? File, long Lines, string? Error);

    private static Outcome Run(byte[] bytes, bool plain, int chunk)
    {
        var reader = new ExportReader(new ExportReaderOptions
        {
            ReadPlainRecords = plain,
            DecodeAhead = false,
            InternLoadedNodes = false,
            ReadChunkBytes = chunk,
        });
        try
        {
            return new Outcome(reader.Read(new MemoryStream(bytes)), reader.Lines, null);
        }
        catch (ExportFormatException e)
        {
            return new Outcome(null, reader.Lines, $"{e.Code} at {e.Line}: {e.Message}");
        }
    }

    /// <summary>Reads both ways, asserts the same outcome, and says whether the file was accepted.</summary>
    private static bool Same(byte[] bytes, int chunk = 1 << 20)
    {
        Outcome general = Run(bytes, plain: false, chunk);
        Outcome direct = Run(bytes, plain: true, chunk);
        Assert.Equal(general.Error, direct.Error);
        Assert.Equal(general.Lines, direct.Lines);
        if (general.File is not { } one) return false;
        ExportFile two = direct.File!;
        Assert.Equal(one.Exprs.Count, two.Exprs.Count);
        for (uint i = 0; i < (uint)one.Exprs.Count; i++)
        {
            var id = new ExprId(i);
            if (!one.Exprs[id].Equals(two.Exprs[id]) || one.Exprs.SupportMask(id) != two.Exprs.SupportMask(id))
                Assert.Fail($"Term {i}: {one.Exprs[id]} / {two.Exprs[id]}, "
                    + $"{one.Exprs.SupportMask(id):x8} / {two.Exprs.SupportMask(id):x8}");
        }
        return true;
    }

    private static byte[] Bytes(IEnumerable<string> lines)
        => Encoding.UTF8.GetBytes(string.Join('\n', lines) + "\n");

    private static readonly string[] Binders = ["default", "implicit", "instImplicit", "strictImplicit"];

    private static string App(int ie, int fn, int arg)
        => "{\"app\":{\"arg\":" + arg + ",\"fn\":" + fn + "},\"ie\":" + ie + "}";

    private static string Forall(int ie, int type, int body, string binder, int name = 2)
        => "{\"forallE\":{\"binderInfo\":\"" + binder + "\",\"body\":" + body + ",\"name\":" + name + ",\"type\":" + type + "},\"ie\":" + ie + "}";

    private static string Lam(int ie, int type, int body, string binder, int name = 2)
        => "{\"ie\":" + ie + ",\"lam\":{\"binderInfo\":\"" + binder + "\",\"body\":" + body + ",\"name\":" + name + ",\"type\":" + type + "}}";

    // A sort at 0 and forty-five variables at 1 to 45, so 13 and above are wide, then
    // applications up to the given index.
    private static List<string> Start(int until)
    {
        var lines = new List<string>
        {
            ReaderTests.Header,
            "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"C\"}}",
            "{\"in\":2,\"str\":{\"pre\":0,\"str\":\"x\"}}",
            "{\"ie\":0,\"sort\":0}",
        };
        for (int v = 0; v < 45; v++) lines.Add("{\"bvar\":" + v + ",\"ie\":" + (v + 1) + "}");
        for (int ie = 46; ie < until; ie++) lines.Add(App(ie, ie % 45 + 1, ie * 7 % 45));
        return lines;
    }

    // Enough lines that the one under test is not among the last 128 bytes.
    private static void Finish(List<string> lines, int ie)
    {
        for (int end = ie + 12; ie < end; ie++) lines.Add(App(ie, ie - 1, 3));
    }

    public static TheoryData<int, bool> Shapes()
    {
        var data = new TheoryData<int, bool>();
        for (int shape = 0; shape < 10; shape++)
        {
            data.Add(shape, true);
            data.Add(shape, false);
        }
        return data;
    }

    [Theory]
    [MemberData(nameof(Shapes))]
    public void Every_byte_of_a_line_in_a_run_is_compared(int shape, bool beforeApplication)
    {
        const int at = 215;
        List<string> lines = Start(at);
        lines.Add(shape switch
        {
            0 => App(at, 104, 117),
            1 => App(at, 40, 5),
            < 6 => Forall(at, 104, 117, Binders[shape - 2]),
            _ => Lam(at, 104, 117, Binders[shape - 6]),
        });
        lines.Add(beforeApplication ? App(at + 1, at, 3) : Lam(at + 1, 1, at, "default"));
        Finish(lines, at + 2);

        byte[] good = Bytes(lines);
        Assert.True(Same(good));
        int from = Bytes(lines.Take(lines.Count - 14)).Length;
        int length = lines[^14].Length;
        // The whole line, its end and the first bytes of the one that follows.
        for (int i = 0; i < length + 20; i++)
        {
            foreach (byte other in "09:/a}\n\"\0\u007f"u8)
            {
                if (good[from + i] == other) continue;
                byte[] bad = [.. good];
                bad[from + i] = other;
                Same(bad);
            }
            byte[] high = [.. good];
            high[from + i] |= 0x80;
            Same(high);
            byte[] near = [.. good];
            near[from + i] ^= 1;
            Same(near);
        }
    }

    [Theory]
    [InlineData("{\"app\":{\"arg\":44,\"fn\":45},\"ie\":@ }", true)]
    [InlineData("{\"app\":{\"arg\":44,\"fn\":45 },\"ie\":@}", true)]
    [InlineData("{\"app\":{\"arg\":44, \"fn\":45},\"ie\":@}", true)]
    [InlineData("{\"app\":{\"fn\":45,\"arg\":44},\"ie\":@}", true)]
    [InlineData("{\"app\":{\"arg\":2,\"fn\":3},\"ie\":@ }", true)]
    [InlineData("{\"forallE\":{\"binderInfo\":\"default\",\"body\":44,\"name\":2,\"type\":45},\"ie\":@ }", true)]
    [InlineData("{\"ie\":@,\"lam\":{\"binderInfo\":\"default\",\"body\":44,\"name\":2,\"type\":45} }", true)]
    [InlineData("{\"ie\":@,\"lam\":{\"binderInfo\":\"default\",\"body\":2,\"name\":2 ,\"type\":3}}", true)]
    [InlineData("{\"app\":{\"arg\":44,\"fn\":45},\"ie\":0@}", false)]
    [InlineData("{\"app\":{\"arg\":44,\"fn\":45},\"ie\":7}", false)]
    [InlineData("{\"app\":{\"arg\":044,\"fn\":45},\"ie\":@}", false)]
    [InlineData("{\"app\":{\"arg\":44,\"fn\":45,\"fn\":45},\"ie\":@}", false)]
    [InlineData("{\"app\":{\"arg\":44,\"fn\":45,\"x\":45},\"ie\":@}", false)]
    [InlineData("{\"app\":{\"arg\":@,\"fn\":45},\"ie\":@}", false)]
    [InlineData("{\"app\":{\"arg\":44,\"fn\":99999999},\"ie\":@}", false)]
    [InlineData("{\"app\":{\"arg\":4294967295,\"fn\":45},\"ie\":@}", false)]
    [InlineData("{\"forallE\":{\"binderInfo\":\"default\",\"body\":2,\"name\":3,\"type\":1},\"ie\":@}", false)]
    [InlineData("{\"ie\":@,\"lam\":{\"binderInfo\":\"default\",\"body\":2,\"name\":2,\"type\":1}]", false)]
    public void A_line_the_run_leaves_to_the_general_reader_leaves_nothing_behind(string line, bool accepted)
    {
        // Closed, inline and wide terms follow in the place that a refused line had written.
        for (int follow = 0; follow < 3; follow++)
        {
            const int at = 140;
            List<string> lines = Start(at);
            lines.Add(line.Replace("@", at.ToString(System.Globalization.CultureInfo.InvariantCulture)));
            lines.Add(follow switch { 0 => App(at + 1, 0, 0), 1 => App(at + 1, 2, 1), _ => App(at + 1, at, 40) });
            lines.Add(Forall(at + 2, at + 1, at, "implicit"));
            Finish(lines, at + 3);
            Assert.Equal(accepted, Same(Bytes(lines)));
        }
    }

    [Fact]
    public void Every_pair_of_widths_is_read_beside_every_width_of_the_index()
    {
        const int total = 101_500;
        int[] places = [3, 47, 512, 7_031, 60_013];
        List<string> lines = Start(200);
        var random = new Random(236);
        for (int ie = 200; ie < total; ie++)
        {
            // Around every change of the index's width and at its end, all pairs of widths.
            int Child(int turn)
            {
                int place = places[turn % 5];
                return place < ie ? place + random.Next(Math.Min(3, ie - place)) : random.Next(1, ie);
            }
            int fn = Child(ie), arg = Child(ie / 5);
            lines.Add((ie / 25 % 4) switch
            {
                0 or 1 => App(ie, fn, arg),
                2 => Forall(ie, fn, arg, Binders[random.Next(4)], 1 + ie % 2),
                _ => Lam(ie, fn, arg, Binders[random.Next(4)], 1 + ie % 2),
            });
        }
        Assert.True(Same(Bytes(lines)));
    }

    [Theory]
    [InlineData(256)]
    [InlineData(700)]
    [InlineData(1_999)]
    [InlineData(4_096)]
    [InlineData(9_001)]
    public void Carries_beside_the_end_of_the_buffer_give_the_next_index(int chunk)
    {
        // Lines of many lengths, so that buffers end at every distance from a carry.
        var random = new Random(chunk);
        List<string> lines = Start(60);
        for (int ie = 60; ie < 3_200; ie++)
        {
            int fn = random.Next(1, ie), arg = random.Next(1, ie);
            lines.Add(random.Next(12) switch
            {
                0 => Forall(ie, fn, arg, Binders[random.Next(4)]),
                1 => Lam(ie, fn, arg, Binders[random.Next(4)]),
                2 => "{\"const\":{\"name\":1,\"us\":[]},\"ie\":" + ie + "}",
                _ => App(ie, fn, arg),
            });
        }
        Assert.True(Same(Bytes(lines), chunk));

        // An index that a missed or doubled carry would expect is refused, at each kind of carry.
        foreach (int at in new[] { 90, 100, 110, 990, 1_000, 1_010, 2_000 })
        {
            foreach (int wrong in new[] { at - 10, at + 10, at - 1, at + 1, at + 90 })
            {
                List<string> bad = [.. lines];
                int line = bad.FindIndex(l => l.EndsWith("\"ie\":" + at + "}", StringComparison.Ordinal)
                    || l.StartsWith("{\"ie\":" + at + ",", StringComparison.Ordinal));
                bad[line] = App(wrong, 1, 2);
                Assert.False(Same(Bytes(bad), chunk));
            }
        }
    }
}
