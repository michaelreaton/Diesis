// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.IO;
using System.Linq;
using System.Text;
using Diesis.Load;
using Xunit;
using static Diesis.Tests.TermArrays;

namespace Diesis.Tests;

/// <summary>
/// Round 34: the words that name the loaded terms also hold their support masks, and the arena
/// keeps no other copy. Every mask is set beside one worked out from the masks of the parts.
/// </summary>
public sealed class Round34Slot258Tests
{
    private const int Block = 1 << 18;

    private static ulong Under(ulong reads) => ((reads & ~PlainNodes.Far) >> 1) | (reads & PlainNodes.Far);

    // Follows the terms and never asks the arena for a mask.
    private static uint[] Masks(ExprArena a, int count)
    {
        var masks = new ulong[count];
        for (int id = 0; id < count; id++)
        {
            Node n = a.PlacedTerm(Nth(id));
            masks[id] = n.Tag switch
            {
                ExprKind.BVar => n.A < 63 ? 1UL << (int)n.A : PlainNodes.Far,
                ExprKind.App => masks[n.A] | masks[n.B],
                ExprKind.Lam or ExprKind.ForallE => masks[n.A] | Under(masks[n.B]),
                ExprKind.LetE => masks[n.A] | masks[n.B] | Under(masks[n.C]),
                ExprKind.Proj => masks[n.C],
                _ => 0UL,
            };
        }
        // Read as one word of 32 bits, the last of which stands for all variables from the 32nd on.
        return [.. masks.Select(reads => ((uint)reads & 0x7FFF_FFFF) | (reads >> 31 != 0 ? 0x8000_0000u : 0u))];
    }

    private static byte[] Text(int seed, int terms, int width, int padding)
    {
        var random = new Random(seed);
        var text = new StringBuilder(terms * 48);
        text.Append(ProfileFixtures.Header).Append("\n{\"il\":1,\"succ\":0}\n");
        text.Append("{\"in\":1,\"str\":{\"pre\":0,\"str\":\"g\"}}\n{\"in\":2,\"str\":{\"pre\":0,\"str\":\"x\"}}\n");
        string filler = new('p', 1 << 16);
        for (int i = 0; i < padding; i++)
            text.Append("{\"in\":").Append(i + 3).Append(",\"str\":{\"pre\":0,\"str\":\"").Append(filler).Append(i).Append("\"}}\n");
        text.Append("{\"const\":{\"name\":1,\"us\":[]},\"ie\":0}\n");
        for (int id = 1; id < terms; id++)
        {
            int one = random.Next(4) == 0 ? random.Next(id) : id - 1 - random.Next(Math.Min(id, 60));
            int two = random.Next(2) == 0 ? random.Next(Math.Min(id, width)) : random.Next(id);
            string line = (id <= width ? 0 : 1 + random.Next(12)) switch
            {
                0 => $$$"""{"bvar":{{{id - 1}}},"ie":{{{id}}}}""",
                1 => $$$"""{"bvar":{{{random.Next(width)}}},"ie":{{{id}}}}""",
                2 or 3 or 4 => $$$"""{"ie":{{{id}}},"lam":{"binderInfo":"default","body":{{{one}}},"name":2,"type":{{{two}}}}}""",
                5 => $$$"""{"forallE":{"binderInfo":"implicit","body":{{{one}}},"name":2,"type":{{{two}}}},"ie":{{{id}}}}""",
                6 => $$$"""{"ie":{{{id}}},"proj":{"idx":0,"struct":{{{one}}},"typeName":1}}""",
                7 => $$$"""{"ie":{{{id}}},"letE":{"body":{{{one}}},"name":2,"nondep":false,"type":0,"value":{{{two}}}}}""",
                _ => $$$"""{"app":{"arg":{{{two}}},"fn":{{{one}}}},"ie":{{{id}}}}""",
            };
            text.Append(line).Append('\n');
        }
        return Encoding.UTF8.GetBytes(text.ToString());
    }

    private static ExprArena Read(byte[] text, bool ahead)
        => new ExportReader(new ExportReaderOptions { InternLoadedNodes = false, NumberAhead = ahead })
            .Read(new MemoryStream(text)).Exprs;

    private static void Same(uint[] expected, ExprArena a)
    {
        for (int id = 0; id < expected.Length; id++)
            if (expected[id] != a.SupportMask(Nth(id)))
                Assert.Fail($"term {id}: {a.SupportMask(Nth(id)):X8}, not {expected[id]:X8}");
    }

    // Without padding the storage made ahead is too short for the terms, with it too long.
    [Theory]
    [InlineData(1, 700_000, 14, 0, false)]
    [InlineData(1, 700_000, 14, 0, true)]
    [InlineData(2, 600_000, 31, 900, true)]
    [InlineData(3, 600_000, 75, 900, true)]
    [InlineData(4, 600_000, 75, 900, false)]
    [InlineData(5, 900_000, 33, 160, true)]
    [InlineData(6, 900_000, 70, 160, true)]
    public void A_term_holds_its_mask_beside_its_number(int seed, int terms, int width, int padding, bool ahead)
    {
        if (!ProcessorParts.NamesOfTerms) return;
        ExprArena a = Read(Text(seed, terms, width, padding), ahead);
        Assert.Equal(terms, a.Count);
        uint[] expected = Masks(a, terms);
        Assert.True(expected.Count(m => (m & 0x7FFF_F800u) != 0) > 10_000);
        if (width > 31) Assert.True(expected.Count(m => m >> 31 != 0) > 1000);
        uint[] words = a.PlacedShapes();
        Assert.Equal(a.LoadedCount, words.Length);
        Assert.True(a.LoadedCount >= 2 * Block);
        for (int id = 0; id < a.LoadedCount; id++)
            if ((a[Nth(id)].Reads >> 63 != 0) != ((words[id] & ShapeNumbers.Named) != 0)) Assert.Fail($"number {id}");
        Same(expected, a);

        a.Mark();
        a.Freeze();
        Same(expected, a.Fork(a.Levels.Fork()));
    }

    // A base that is kept gives the words back, and loses no mask.
    [Theory]
    [InlineData(8, 600_000, 75, 900)]
    [InlineData(9, 700_000, 14, 0)]
    [InlineData(10, 2 * Block, 33, 160)]
    public void Masks_outlive_words_that_are_given_back(int seed, int terms, int width, int padding)
    {
        if (!ProcessorParts.NamesOfTerms) return;
        ExprArena a = Read(Text(seed, terms, width, padding), true);
        uint[] expected = Masks(a, terms);
        Node[] nodes = [.. Enumerable.Range(0, terms).Select(id => a[Nth(id)])];
        Assert.NotEmpty(a.LoadedShapes);
        a.Mark();
        a.DropShapeNumbers();
        Assert.Empty(a.LoadedShapes);
        Same(expected, a);
        for (int id = 0; id < terms; id++) Assert.Equal(nodes[id], a[Nth(id)]);
        a.DropShapeNumbers();
        a.Freeze();
        Same(expected, a.Fork(a.Levels.Fork()));
    }

    // A file too small to be numbered has the masks as well.
    [Fact]
    public void Terms_without_words_keep_their_masks()
    {
        ExprArena a = Read(Text(6, 300_000, 75, 0), true);
        Assert.Empty(a.LoadedShapes);
        Same(Masks(a, 300_000), a);
    }

    // The words go with the first loaded term taken back, and the masks of the rest must not.
    [Theory]
    [InlineData(2 * Block - 1)]
    [InlineData(2 * Block - 40_001)]
    [InlineData(Block)]
    [InlineData(Block + 33)]
    [InlineData(777)]
    public void Masks_outlive_the_words(int keep)
    {
        if (!ProcessorParts.NamesOfTerms) return;
        ExprArena a = Read(Text(7, 600_000, 75, 900), true);
        uint[] expected = Masks(a, keep);
        Assert.NotEmpty(a.LoadedShapes);
        ExprArena.ArenaMark mark = a.Mark();
        a.RollbackTo(mark with { Nodes = keep });
        Assert.Empty(a.LoadedShapes);
        Assert.Equal(keep, a.Count);
        Same(expected, a);

        // Terms made in the place of others get masks of their own, not what was left there.
        for (int i = 0; i < 2000; i++)
        {
            var f = Nth(keep - 1 - i % 500);
            var x = Nth(1 + i % 45);
            ExprId app = a.App(f, x);
            Assert.Equal(a.SupportMask(f) | a.SupportMask(x), a.SupportMask(app));
        }
        Same(expected, a);
    }
}
