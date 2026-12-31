// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Text;
using Diesis.Load;
using Xunit;
using static Diesis.Tests.TermArrays;

namespace Diesis.Tests;

/// <summary>
/// What a term says of its loose variables: one bit for each of the first 63, one for all later ones,
/// and one more than the last one, which has 16 bits of its own and more room where that is too few.
/// </summary>
public sealed class LooseVariableTests
{
    private static readonly uint[] Indices =
        [0, 1, 2, 10, 11, 30, 31, 32, 61, 62, 63, 64, 65, 65_532, 65_533, 65_534, 65_535, 65_536, 65_537, 1 << 20, (1u << 31) - 1, 1u << 31, uint.MaxValue - 1];

    // The first 31 bits as they are, and one for the rest.
    private static uint Mask(ulong reads) => ((uint)reads & 0x7FFF_FFFF) | (reads >> 31 != 0 ? ExprArena.SupportWideBit : 0);

    private static ulong Bit(uint index) => index < 63 ? 1UL << (int)index : PlainNodes.Far;

    // The variables above the bound one, each one less. The last bit stays while a variable is loose.
    private static ulong Under(ulong reads, uint loose) => loose <= 1 ? 0 : ((reads & ~PlainNodes.Far) >> 1) | (reads & PlainNodes.Far);

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void Every_term_says_how_far_it_reads(bool bulk)
    {
        var a = new ExprArena(new LevelArena());
        var names = new NameTable();
        NameId x = names.FromParts("x");
        if (bulk) a.BeginBulkLoad();
        ExprId sort = a.Sort(LevelArena.Zero), zero = a.BVar(0);
        void Is(ExprId term, uint loose, ulong reads)
        {
            Assert.Equal(loose, a.LooseBVars(term));
            Assert.Equal(loose, a[term].LooseBVars);
            Assert.Equal(loose == 0, a.IsClosed(term));
            Assert.Equal(Mask(reads), a.SupportMask(term));
            Assert.Equal((reads & (1 | PlainNodes.Far)) != 0, a.UsesBVar0(term));
            // Where the count needs the room of the bits, only the last one is there.
            if (loose < Node.Most) Assert.Equal(reads, a[term].Reads);
            else Assert.True(a[term].Reads >= PlainNodes.Far);
        }
        ExprId App(ExprId f, ExprId e) => bulk ? a.AppendAppBulk(f, e) : a.App(f, e);
        ExprId Lam(ExprId type, ExprId body) => bulk ? a.AppendBinderBulk(ExprKind.Lam, BinderInfo.Default, x, type, body) : a.Lam(x, type, body);
        foreach (uint index in Indices)
        {
            ExprId v = a.BVar(index);
            uint loose = index + 1;
            // A term with so many loose variables says nothing of the near ones.
            ulong Known(ulong reads, uint count) => count < Node.Most ? reads : PlainNodes.Far;
            Is(v, loose, Bit(index));
            Is(App(sort, v), loose, Bit(index));
            Is(App(v, zero), loose, Known(Bit(index) | 1, loose));
            Is(App(zero, v), loose, Known(Bit(index) | 1, loose));
            Is(a.Proj(x, 3, v), loose, Bit(index));
            ulong under = Under(Bit(index), loose);
            Is(Lam(sort, v), index, Known(under, index));
            Is(Lam(zero, v), Math.Max(index, 1), Known(under | 1, index));
            Is(Lam(v, zero), loose, Bit(index));
            Is(Lam(v, v), loose, Known(under | Bit(index), loose));
            Is(Lam(sort, Lam(sort, v)), Math.Max(index, 1) - 1, Known(Under(under, index), index));
            Is(a.Let(x, sort, zero, v), Math.Max(index, 1), Known(under | 1, index));
            Is(a.Let(x, v, sort, zero), loose, Bit(index));
            Is(a.Let(x, sort, v, v), loose, Known(under | Bit(index), loose));
        }
    }

    // One binder after another, from where the count does not fit to where nothing is loose.
    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void Binders_lead_back_from_the_farthest_variable(bool bulk)
    {
        const uint Last = 65_540;
        var a = new ExprArena(new LevelArena());
        if (bulk) a.BeginBulkLoad();
        ExprId sort = a.Sort(LevelArena.Zero), term = a.App(a.BVar(Last), a.BVar(3));
        for (uint loose = Last + 1; loose > 0; loose--)
        {
            if (loose != a.LooseBVars(term)) Assert.Fail($"{a.LooseBVars(term)}, not {loose}");
            if ((a.SupportMask(term) & ExprArena.SupportWideBit) == 0) Assert.Fail($"{loose} variables are loose");
            if (!a.UsesBVar0(term)) Assert.Fail($"{loose} variables are loose");
            term = bulk ? a.AppendBinderBulk(ExprKind.ForallE, BinderInfo.Default, default, sort, term) : a.Forall(default, sort, term);
        }
        Assert.Equal(0u, a.LooseBVars(term));
        Assert.Equal(0u, a.SupportMask(term));
        Assert.False(a.UsesBVar0(term));
        Assert.Equal(0u, a.LooseBVars(a.App(term, term)));
    }

    private static ExportFile Read(List<string> lines, bool plain, bool ahead)
        => new ExportReader(new ExportReaderOptions { InternLoadedNodes = false, ReadPlainRecords = plain, NumberAhead = ahead, DecodeAhead = false })
            .Read(new MemoryStream(Encoding.UTF8.GetBytes(string.Join('\n', lines) + "\n")));

    // Lines of every kind over variables on both sides of the borders, read by each of the readers.
    [Theory]
    [InlineData(1, 4_000, false)]
    [InlineData(2, 4_000, true)]
    [InlineData(3, (2 << 18) + 4_000, true)]
    public void Every_reader_gives_the_same_terms(int seed, int terms, bool farthest)
    {
        var random = new Random(seed);
        var lines = new List<string>
        {
            ProfileFixtures.Header, """{"il":1,"succ":0}""",
            """{"in":1,"str":{"pre":0,"str":"g"}}""", """{"in":2,"str":{"pre":0,"str":"x"}}""",
        };
        uint[] indices = [.. Indices.Where(i => i < 1000), 127, 128, 65_532];
        // These come late, so that the terms before them are entered by the run.
        uint[] late = [65_533, 65_534, 65_535, 70_000, (1 << 20) - 2];
        for (int id = 0; id < terms; id++)
        {
            int Any() => random.Next(3) == 0 ? random.Next(Math.Min(id, indices.Length + 1)) : id - 1 - random.Next(Math.Min(id, 30));
            bool open = id > 0 && (id < 3_000 || id > terms - 1_000);
            string line = id == 0 ? $$$"""{"const":{"name":1,"us":[]},"ie":0}"""
                : id <= indices.Length ? $$$"""{"bvar":{{{indices[id - 1]}}},"ie":{{{id}}}}"""
                : !open ? $$$"""{"app":{"arg":0,"fn":0},"ie":{{{id}}}}"""
                : farthest && id > terms - 900 && id % 100 < late.Length ? $$$"""{"bvar":{{{late[id % 100]}}},"ie":{{{id}}}}"""
                : random.Next(9) switch
                {
                    0 or 1 => $$$"""{"ie":{{{id}}},"lam":{"binderInfo":"default","body":{{{Any()}}},"name":2,"type":{{{Any()}}}}}""",
                    2 => $$$"""{"forallE":{"binderInfo":"implicit","body":{{{Any()}}},"name":2,"type":{{{Any()}}}},"ie":{{{id}}}}""",
                    3 => $$$"""{"ie":{{{id}}},"letE":{"body":{{{Any()}}},"name":2,"nondep":false,"type":{{{Any()}}},"value":{{{Any()}}}}}""",
                    4 => $$$"""{"ie":{{{id}}},"proj":{"idx":0,"struct":{{{Any()}}},"typeName":1}}""",
                    _ => $$$"""{"app":{"arg":{{{Any()}}},"fn":{{{Any()}}}},"ie":{{{id}}}}""",
                };
            lines.Add(line);
        }
        ExprArena general = Read(lines, plain: false, ahead: false).Exprs;
        Assert.Equal(terms, general.Count);
        if (farthest) Assert.True(Enumerable.Range(0, terms).Count(id => general.LooseBVars(Nth(id)) > 65_534) > 100);
        foreach (bool ahead in new[] { false, true })
        {
            ExprArena a = Read(lines, plain: true, ahead).Exprs;
            Assert.Equal(terms, a.Count);
            for (uint id = 0; id < (uint)terms; id++)
            {
                ref readonly Node one = ref general[Nth(id)], other = ref a[Nth(id)];
                if (!one.Equals(other)) Assert.Fail($"{id}, {one.Tag}: {one.LooseBVars} {one.Reads:x} and {other.LooseBVars} {other.Reads:x}");
            }
            if (a.LoadedShapes.Length == 0) continue;
            var plain = new WideWords(a.PlacedTerms());
            plain.Near(a.PlacedShapes(), a.PlacedWideShapes());
            Assert.True(plain.Wide > 100, $"{plain.Wide} far terms");
        }
    }
}
