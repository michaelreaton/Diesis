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
/// The run of applications and binders in the block after the contiguous loaded array: the
/// same loop as in the first block, with the earlier nodes in two places. The reference for
/// every node and every refusal is the reader with no direct record reading.
/// </summary>
/// <remarks>
/// The contiguous array is sized from the length of the input and only in whole blocks, so
/// these exports are long enough to get one block and hold more nodes than it does.
/// </remarks>
public sealed class Round29Slot223TailRunTests
{
    private const int Block = 1 << 18;
    private const int Total = Block + 200_000;

    // Terms 1..Seeds-1 of the first block: variables whose support is inline, held in the
    // node's flags, or wide, and a constant.
    private static readonly int[] Variables = [0, 1, 7, 10, 11, 12, 19, 30, 31, 45];

    private static List<string> Lines()
    {
        var lines = new List<string>(Total + 16)
        {
            ReaderTests.Header,
            "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"C\"}}",
            "{\"in\":2,\"str\":{\"pre\":0,\"str\":\"x\"}}",
            "{\"ie\":0,\"sort\":0}",
            "{\"const\":{\"name\":1,\"us\":[]},\"ie\":1}",
        };
        int ie = 2;
        foreach (int variable in Variables)
        {
            lines.Add($"{{\"bvar\":{variable},\"ie\":{ie}}}");
            ie++;
        }
        int seeds = ie;

        string[] binders = ["default", "implicit", "instImplicit", "strictImplicit"];
        var random = new Random(29);
        for (; ie < Total; ie++)
        {
            // A child from the seeds, from the recent terms of either block, or from anywhere.
            int Child() => random.Next(4) switch
            {
                0 => random.Next(1, seeds),
                1 => ie - 1 - random.Next(Math.Min(64, ie - 1)),
                2 when ie > Block => Block - 64 + random.Next(Math.Min(128, ie - Block + 64)),
                _ => random.Next(1, ie),
            };

            // Long runs of one kind and single lines of each, in both blocks.
            int kind = (ie / 97 % 3) == 0 ? random.Next(3) : ie / 97 % 3 - 1;
            if (kind == 0)
                lines.Add($"{{\"app\":{{\"arg\":{Child()},\"fn\":{Child()}}},\"ie\":{ie}}}");
            else if (kind == 1)
                lines.Add($"{{\"forallE\":{{\"binderInfo\":\"{binders[random.Next(4)]}\",\"body\":{Child()},\"name\":2,\"type\":{Child()}}},\"ie\":{ie}}}");
            else
                lines.Add($"{{\"ie\":{ie},\"lam\":{{\"binderInfo\":\"{binders[random.Next(4)]}\",\"body\":{Child()},\"name\":2,\"type\":{Child()}}}}}");
        }
        return lines;
    }

    private static byte[] Bytes(List<string> lines)
        => Encoding.UTF8.GetBytes(string.Join('\n', lines) + "\n");

    private static ExportFile Read(byte[] bytes, bool plain)
        => new ExportReader(new ExportReaderOptions { InternLoadedNodes = false, ReadPlainRecords = plain })
            .Read(new MemoryStream(bytes));

    [Fact]
    public void Tail_block_runs_give_the_nodes_and_support_of_the_general_reader()
    {
        byte[] bytes = Bytes(Lines());
        // What makes the loader pre-allocate one contiguous block.
        Assert.True(bytes.Length / 63 >= Block);

        ExportFile fast = Read(bytes, plain: true);
        ExportFile reference = Read(bytes, plain: false);

        Assert.Equal(Total, fast.Exprs.Count);
        Assert.Equal(Total, reference.Exprs.Count);
        for (uint i = 0; i < Total; i++)
        {
            var id = new ExprId(i);
            if (!reference.Exprs[id].Equals(fast.Exprs[id])
                || reference.Exprs.SupportMask(id) != fast.Exprs.SupportMask(id))
            {
                Assert.Fail($"Term {i} differs: {reference.Exprs[id]} / {fast.Exprs[id]}, "
                    + $"{reference.Exprs.SupportMask(id):x8} / {fast.Exprs.SupportMask(id):x8}");
            }
        }
    }

    [Theory]
    [InlineData("{\"app\":{\"arg\":1,\"fn\":@},\"ie\":@}")]
    [InlineData("{\"app\":{\"arg\":@,\"fn\":1},\"ie\":@}")]
    [InlineData("{\"app\":{\"arg\":99999999,\"fn\":1},\"ie\":@}")]
    [InlineData("{\"app\":{\"arg\":01,\"fn\":1},\"ie\":@}")]
    [InlineData("{\"app\":{\"arg\":1,\"fn\":01},\"ie\":@}")]
    [InlineData("{\"app\":{\"arg\":1,\"fn\":1},\"ie\":0@}")]
    [InlineData("{\"app\":{\"arg\":1,\"fn\":1},\"ie\":1}")]
    [InlineData("{\"app\":{\"arg\":1,\"fn\":1},\"ie\":@}x")]
    [InlineData("{\"app\":{\"arg\":1,\"fn\":1},\"ie\":@")]
    [InlineData("{\"forallE\":{\"binderInfo\":\"default\",\"body\":@,\"name\":2,\"type\":1},\"ie\":@}")]
    [InlineData("{\"forallE\":{\"binderInfo\":\"default\",\"body\":1,\"name\":99,\"type\":1},\"ie\":@}")]
    [InlineData("{\"forallE\":{\"binderInfo\":\"default\",\"body\":1,\"name\":2,\"type\":@},\"ie\":@}")]
    [InlineData("{\"forallE\":{\"binderInfo\":\"bogus\",\"body\":1,\"name\":2,\"type\":1},\"ie\":@}")]
    [InlineData("{\"ie\":@,\"lam\":{\"binderInfo\":\"default\",\"body\":@,\"name\":2,\"type\":1}}")]
    [InlineData("{\"ie\":@,\"lam\":{\"binderInfo\":\"default\",\"body\":1,\"name\":2,\"type\":99999999}}")]
    [InlineData("{\"ie\":@,\"lam\":{\"binderInfo\":\"default\",\"body\":1,\"name\":2,\"type\":1}]")]
    public void Refusals_in_the_tail_block_are_those_of_the_general_reader(string bad)
    {
        List<string> lines = Lines();
        // In the middle of the tail block, with runs on both sides.
        const int at = Block + 100_000;
        int line = lines.FindIndex(l => l.EndsWith($"\"ie\":{at}}}", StringComparison.Ordinal)
            || l.StartsWith($"{{\"ie\":{at},", StringComparison.Ordinal));
        Assert.True(line > 0);
        lines[line] = bad.Replace("@", at.ToString(System.Globalization.CultureInfo.InvariantCulture));
        byte[] bytes = Bytes(lines);

        Exception reference = Assert.ThrowsAny<Exception>(() => Read(bytes, plain: false));
        Exception fast = Assert.ThrowsAny<Exception>(() => Read(bytes, plain: true));
        Assert.Equal(reference.GetType(), fast.GetType());
        Assert.Equal(reference.Message, fast.Message);
    }
}
