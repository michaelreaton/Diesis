// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.IO;
using System.Text;
using Diesis.Load;
using Xunit;
using static Diesis.Tests.TermArrays;

namespace Diesis.Tests;

/// <summary>
/// Equivalence and boundary tests for the inline 12-bit loose-bvar support mask in
/// <see cref="ExprArena"/>, non-interning bulk loading (<see cref="ExportReaderOptions.InternLoadedNodes"/>),
/// single-pass sequential scanning, and multi-worker chunk decoding
/// (<see cref="ExportReaderOptions.DecodeWorkers"/>).
/// </summary>
public sealed class FastReaderTests
{
    private const string Header = ReaderTests.Header;

    [Fact]
    public void Numbers_read_by_the_digit_parse_are_the_numbers_written()
    {
        var random = new Random(11);
        for (int count = 1; count <= 8; count++)
        {
            for (int trial = 0; trial < 300; trial++)
            {
                long low = count == 1 ? 0 : (long)Math.Pow(10, count - 1);
                long high = (long)Math.Pow(10, count) - 1;
                long value = trial == 0 ? low : trial == 1 ? high : random.NextInt64(low, high + 1);
                byte[] buffer = new byte[24];
                Array.Fill(buffer, (byte)'7');
                int start = 8 + trial % 5;
                Encoding.ASCII.GetBytes(value.ToString(System.Globalization.CultureInfo.InvariantCulture)).CopyTo(buffer, start);
                buffer[start + count] = (byte)',';
                Assert.Equal((uint)value, ExportReader.LeanIndex(buffer, start, count));
            }
        }
    }

    [Fact]
    public void Bulk_level_lists_distinguish_arity_and_forget_rolled_back_ids()
    {
        var lv = new LevelArena();
        var a = new ExprArena(lv);
        LevelId zero = LevelArena.Zero;
        LevelId one = lv.Succ(zero);
        NameId name = new NameTable().FromParts("a");
        a.BeginBulkLoad();
        ExprId single = a.AppendConstBulk(name, [zero]);
        ExprId pair = a.AppendConstBulk(name, [zero, zero]);
        Assert.NotEqual(a.ConstLevelsId(single), a.ConstLevelsId(pair));
        Assert.Equal(a.ConstLevelsId(single), a.ConstLevelsId(a.AppendConstBulk(name, [zero])));
        Assert.Equal(a.ConstLevelsId(single), a.ConstLevelsId(a.AppendConstBulk(name, [zero])));
        Assert.Equal(4L, a.InternLevelListCalls);

        // Reuse the id for a different list before requesting the old key.
        a.RollbackTo(new ExprArena.ArenaMark(0, 0, 1, 0));
        ExprId replacement = a.AppendConstBulk(name, [one]);
        ExprId again = a.AppendConstBulk(name, [zero]);
        a.EndBulkLoad();
        Assert.NotEqual(a.ConstLevelsId(replacement), a.ConstLevelsId(again));
        Assert.Equal(one, Assert.Single(a.ConstLevels(replacement).ToArray()));
        Assert.Equal(zero, Assert.Single(a.ConstLevels(again).ToArray()));
    }

    // ---- inline 12-bit support mask & overflow --------------------------

    [Fact]
    public void Inline_support_mask_matches_exact_bvar_positions_and_preserves_public_flags()
    {
        var lv = new LevelArena();
        var a = new ExprArena(lv);
        var names = new NameTable();
        NameId x = names.FromParts("x");
        ExprId sort0 = a.Sort(LevelArena.Zero);

        // Variables 0 to 10.
        for (int i = 0; i <= 10; i++)
        {
            ExprId bv = a.BVar((uint)i);
            Assert.Equal(1u << i, a.SupportMask(bv));
            Assert.Equal(i == 0, a.UsesBVar0(bv));
            Assert.Equal(ExprTraits.None, a.Flags(bv));
        }

        // App(BVar(0), BVar(10)) has bits 0 and 10 set, and UsesBVar0 == true.
        ExprId app010 = a.App(a.BVar(0), a.BVar(10));
        Assert.Equal((1u << 0) | (1u << 10), a.SupportMask(app010));
        Assert.True(a.UsesBVar0(app010));
        Assert.Equal(ExprTraits.None, a.Flags(app010));

        // Binder shifts mask right by 1: Lam(_, Sort 0, App(BVar(0), BVar(10))) uses only BVar(9).
        ExprId lamShifted = a.Lam(x, sort0, app010);
        Assert.Equal(1u << 9, a.SupportMask(lamShifted));
        Assert.False(a.UsesBVar0(lamShifted));

        // Variables 11 to 30 have a bit of their own in the mask as well.
        ExprId bv15 = a.BVar(15);
        Assert.Equal(1u << 15, a.SupportMask(bv15));
        Assert.False(a.UsesBVar0(bv15));
        Assert.Equal(ExprTraits.None, a.Flags(bv15));

        ExprId app0And15 = a.App(a.BVar(0), bv15);
        Assert.Equal((1u << 0) | (1u << 15), a.SupportMask(app0And15));
        Assert.True(a.UsesBVar0(app0And15));

        // One past the 30th sets SupportWideBit (bit 31), and the term holds the variable itself.
        ExprId bv35 = a.BVar(35);
        Assert.Equal(ExprArena.SupportWideBit, a.SupportMask(bv35));
        Assert.Equal(1UL << 35, a[bv35].Reads);
        Assert.False(a.UsesBVar0(bv35));
        Assert.Equal(ExprTraits.None, a.Flags(bv35));

        // Five binders bring it into the mask.
        ExprId wrapped = bv35;
        for (int i = 34; i >= 30; i--)
        {
            wrapped = a.Lam(x, sort0, wrapped);
            Assert.Equal(i > 30 ? ExprArena.SupportWideBit : 1u << 30, a.SupportMask(wrapped));
            Assert.False(a.UsesBVar0(wrapped));
        }

        // One past the 62nd only sets the last bit, AND conservatively sets UsesBVar0 == true, so that
        // nested binders shifting it down to 0 can never falsely drop an argument.
        ExprId bv70 = a.BVar(70);
        Assert.Equal(ExprArena.SupportWideBit, a.SupportMask(bv70));
        Assert.True(a.UsesBVar0(bv70));
        Assert.Equal(ExprTraits.None, a.Flags(bv70));
        ExprId far = a.Lam(x, sort0, bv70);
        Assert.Equal(ExprArena.SupportWideBit, a.SupportMask(far));
        Assert.True(a.UsesBVar0(far));
    }

    // ---- non-interning bulk load & structural equality ------------------

    [Fact]
    public void Bulk_load_without_interning_preserves_structural_equality_and_support_masks()
    {
        var lv = new LevelArena();
        var a = new ExprArena(lv);
        var names = new NameTable();
        NameId f = names.FromParts("f");
        NameId x = names.FromParts("x");

        a.BeginBulkLoad();
        ExprId c1 = a.AppendConstBulk(f, ReadOnlySpan<LevelId>.Empty);
        ExprId c2 = a.AppendConstBulk(f, ReadOnlySpan<LevelId>.Empty);
        ExprId bv0 = a.BVar(0);
        ExprId bv12 = a.BVar(12);
        ExprId app1 = a.AppendAppBulk(c1, bv0);
        ExprId app2 = a.AppendAppBulk(c2, bv0);
        ExprId appWide = a.AppendAppBulk(c1, bv12);
        ExprId lam1 = a.AppendBinderBulk(ExprKind.Lam, BinderInfo.Default, x, c1, app1);
        ExprId lam2 = a.AppendBinderBulk(ExprKind.Lam, BinderInfo.Default, x, c2, app2);
        a.EndBulkLoad();

        // Bulk-loaded duplicates occupy distinct ExprIds but compare structurally equal.
        Assert.NotEqual(c1, c2);
        Assert.True(a.SameLeaf(c1, c2));
        Assert.True(a.StructurallyEqual(app1, app2));
        Assert.True(a.StructurallyEqual(lam1, lam2));
        Assert.False(a.StructurallyEqual(app1, appWide));

        // Support masks computed during bulk load match normal arena invariants.
        Assert.Equal(1u, a.SupportMask(app1));
        Assert.True(a.UsesBVar0(app1));
        Assert.Equal(1u << 12, a.SupportMask(appWide));
        Assert.False(a.UsesBVar0(appWide));
        Assert.Equal(0u, a.SupportMask(lam1));
        Assert.False(a.UsesBVar0(lam1));
    }

    /// <summary>
    /// The bulk constructor for binders writes the tag it is given with flags worked out as a
    /// binder's. Given the tag of a free variable it made a free variable that did not carry
    /// the flag of one, which the refusal of free variables in declarations reads.
    /// </summary>
    [Theory]
    [InlineData(ExprKind.FVar, true)]
    [InlineData(ExprKind.FVar, false)]
    [InlineData(ExprKind.App, true)]
    [InlineData(ExprKind.LetE, true)]
    [InlineData(ExprKind.BVar, false)]
    public void Bulk_binder_constructor_makes_only_functions_and_function_types(ExprKind tag, bool bulk)
    {
        var a = new ExprArena(new LevelArena());
        if (bulk) a.BeginBulkLoad();
        ExprId prop = a.Sort(LevelArena.Zero);
        int before = a.Count;

        Assert.Throws<ArgumentOutOfRangeException>(() =>
            a.AppendBinderBulk(tag, BinderInfo.Default, NameId.Anonymous, prop, prop));
        Assert.Equal(before, a.Count);

        ExprId lam = a.AppendBinderBulk(ExprKind.Lam, BinderInfo.Default, NameId.Anonymous, prop, prop);
        ExprId pi = a.AppendBinderBulk(ExprKind.ForallE, BinderInfo.Default, NameId.Anonymous, prop, prop);
        if (bulk) a.EndBulkLoad();
        Assert.Equal(ExprKind.Lam, a.Kind(lam));
        Assert.Equal(ExprKind.ForallE, a.Kind(pi));
        Assert.False(a.HasFVar(lam));
    }

    [Fact]
    public void Bulk_rollback_invalidates_cached_append_pointers_before_reentering_a_block()
    {
        var a = new ExprArena(new LevelArena(), blockShift: 8);
        a.BeginBulkLoad();
        ExprId x = a.BVar(0);
        ExprId y = a.BVar(17);
        int block = TermsIn(1);
        while (a.Count < block) a.BVar(0);
        ExprId first = a.AppendAppBulk(x, y);
        Assert.Equal(Nth(block), first);

        a.RollbackTo(new ExprArena.ArenaMark(block - 56, 0, 1, 0));
        while (a.Count < block) a.BVar(0);
        ExprId second = a.AppendAppBulk(y, x);
        a.EndBulkLoad();

        Assert.Equal(first, second);
        Assert.Equal(y, a.AppFn(second));
        Assert.Equal(x, a.AppArg(second));
        Assert.Equal((1u << 17) | 1u, a.SupportMask(second));
    }

    [Fact]
    public void Bulk_binding_drops_the_wide_marker_when_the_last_variable_is_bound()
    {
        var a = new ExprArena(new LevelArena(), blockShift: 8);
        a.BeginBulkLoad();
        ExprId domain = a.Sort(LevelArena.Zero);
        ExprId term = a.BVar(63);
        while (a.Count < 256) a.BVar(0);
        for (int i = 0; i < 63; i++)
            term = a.AppendBinderBulk(ExprKind.ForallE, BinderInfo.Default, default, domain, term);
        Assert.Equal(1u, a.LooseBVars(term));
        Assert.Equal(ExprArena.SupportWideBit, a.SupportMask(term));
        ExprId closed = a.AppendBinderBulk(ExprKind.ForallE, BinderInfo.Default, default, domain, term);
        ExprId open = a.AppendAppBulk(closed, a.BVar(11));
        a.EndBulkLoad();
        Assert.Equal(0u, a.SupportMask(closed));
        Assert.Equal(1u << 11, a.SupportMask(open));
    }

    [Fact]
    public void Packed_support_preserves_every_mask_across_groups_blocks_and_forks()
    {
        var levels = new LevelArena();
        var a = new ExprArena(levels, blockShift: 8);
        var expected = new uint[3 * 256];
        a.BeginBulkLoad();
        for (int i = 0; i < expected.Length; i++)
        {
            // Sparse, then dense, then sparse. Include bits 0 and 31 of each
            // directory word, empty groups, and distinct masks at adjacent ranks.
            int pos = i & 255;
            bool wide = i / 256 == 1 || (pos / 32 != 4 && (pos & 31) is 0 or 1 or 17 or 31);
            int variable = wide ? 11 + i % 23 : i % 11;
            expected[i] = 1u << Math.Min(31, variable);
            Assert.Equal(Nth(i), a.BVar((uint)variable));
        }
        ExprId app = a.AppendAppBulk(Nth(31), Nth(512));
        uint combined = expected[31] | expected[512];
        ExprId lam = a.AppendBinderBulk(ExprKind.Lam, BinderInfo.Default, default,
            Nth(255), app);
        a.EndBulkLoad();

        Assert.Equal(combined, a.SupportMask(app));
        Assert.Equal(expected[255] | (combined >> 1), a.SupportMask(lam));
        a.Freeze();
        ExprArena fork = a.Fork(levels.Fork());
        for (int i = 0; i < expected.Length; i++)
        {
            var id = Nth(i);
            Assert.Equal(expected[i], a.SupportMask(id));
            Assert.Equal(expected[i], fork.SupportMask(id));
            Assert.Equal((expected[i] & 1u) != 0, fork.UsesBVar0(id));
        }
        var mark = fork.Mark();
        Assert.Equal(combined, fork.SupportMask(fork.App(Nth(31), Nth(512))));
        fork.RollbackTo(mark);
        Assert.Equal(expected[512], fork.SupportMask(Nth(512)));
        a.Thaw();
    }

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void Packed_support_expands_a_cut_block_and_never_recycles_short_arrays(bool duringLoad)
    {
        var a = new ExprArena(new LevelArena(), blockShift: 8);
        a.BeginBulkLoad();
        for (int i = 0; i < 3 * 256; i++)
            a.BVar(i % 32 == 31 ? 20u : 0u);
        if (!duringLoad) a.EndBulkLoad();

        // Even an explicit position inside the bulk prefix must leave a
        // writable tail and full-sized spares for all later appends.
        a.RollbackTo(new ExprArena.ArenaMark(200, 0, 1, 0));
        Assert.Equal(1u << 20, a.SupportMask(Nth(191)));
        for (uint i = 0; i < 600; i++)
        {
            ExprId id = a.BVar(32 + i);
            Assert.Equal(ExprArena.SupportWideBit, a.SupportMask(id));
        }
        if (duringLoad) a.EndBulkLoad();
        Assert.Equal(1u << 20, a.SupportMask(Nth(191)));
    }

    [Fact]
    public void Compact_blocks_keep_ids_masks_and_accounting_across_forks()
    {
        var levels = new LevelArena();
        var a = new ExprArena(levels, blockShift: 8);
        a.BeginBulkLoad();
        for (uint i = 0; i < 513; i++)
            a.BVar(i % 32 == 31 ? 20u : i % 11);
        Assert.False(a.CompactLoadedBlocks());
        a.EndBulkLoad();

        ArenaRetention before = a.RetainedBytes;
        Assert.True(a.CompactLoadedBlocks());
        Assert.False(a.CompactLoadedBlocks());
        Assert.Equal(before, a.RetainedBytes);
        Assert.Equal(RoomFor(513), a.AllocatedNodes);
        Assert.Throws<ArgumentOutOfRangeException>(() => a.Kind(Nth(513)));
        a.Freeze();
        Assert.Throws<InvalidOperationException>(() => a.CompactLoadedBlocks());
        var fork = a.Fork(levels.Fork());
        for (uint i = 0; i < 513; i++)
        {
            uint variable = i % 32 == 31 ? 20u : i % 11;
            var id = Nth(i);
            Assert.Equal(variable, a.BVarIndex(id));
            Assert.Equal(variable, fork.BVarIndex(id));
            Assert.Equal(1u << (int)variable, fork.SupportMask(id));
        }
        var mark = fork.Mark();
        var app = fork.App(Nth(31), Nth(256));
        Assert.Equal((1u << 20) | (1u << (256 % 11)), fork.SupportMask(app));
        fork.RollbackTo(mark);
        Assert.Throws<ArgumentOutOfRangeException>(() => fork.Kind(app));
        Assert.Throws<ArgumentOutOfRangeException>(() => fork.RollbackTo(mark with { Nodes = 256 }));
        a.Thaw();
        ExprId tail = a.App(Nth(511), Nth(512));
        Assert.Equal(Nth(513), tail);
        Assert.Equal((1u << 20) | (1u << (512 % 11)), a.SupportMask(tail));
    }

    [Theory]
    [InlineData(0)]
    [InlineData(200)]
    [InlineData(256)]
    [InlineData(456)]
    [InlineData(768)]
    public void Compact_blocks_release_discarded_ids_and_allow_regrowth(int keep)
    {
        var a = new ExprArena(new LevelArena(), blockShift: 8);
        a.BeginBulkLoad();
        for (int i = 0; i < 769; i++)
            a.BVar(i % 32 == 31 ? 20u : 0u);
        a.EndBulkLoad();
        Assert.True(a.CompactLoadedBlocks());
        a.RollbackTo(new ExprArena.ArenaMark(keep, 0, 1, 0));
        Assert.Throws<ArgumentOutOfRangeException>(() => a.Kind(Nth(keep)));
        Assert.Equal(RoomFor(keep), a.AllocatedNodes);
        for (uint i = (uint)keep; i < 800; i++)
        {
            ExprId id = a.BVar(32 + i);
            Assert.Equal(Nth(i), id);
            Assert.Equal(32 + i, a.BVarIndex(id));
            Assert.Equal(ExprArena.SupportWideBit, a.SupportMask(id));
        }
        for (uint i = 0; i < keep; i++)
            Assert.Equal(i % 32 == 31 ? 1u << 20 : 1u, a.SupportMask(Nth(i)));
    }

    private sealed class Budget : IResourceBudget
    {
        public void Check(string phase, long progress) { }
    }

    [Fact]
    public void Budgeted_load_keeps_ordinary_blocks()
    {
        var a = new ExprArena(new LevelArena(), blockShift: 8, resourceBudget: new Budget());
        a.BeginBulkLoad();
        for (int i = 0; i < 512; i++) a.BVar((uint)i);
        a.EndBulkLoad();
        Assert.False(a.CompactLoadedBlocks());
        Assert.Equal(511u, a.BVarIndex(Nth(511)));
    }

    // ---- single-pass sequential & parallel chunk reader equivalence -----

    private static string BuildSampleExport(int extraApps)
    {
        var sb = new StringBuilder();
        sb.AppendLine(Header);
        sb.AppendLine("""{"in":1,"str":{"pre":0,"str":"T"}}""");
        sb.AppendLine("""{"in":2,"str":{"pre":0,"str":"f"}}""");
        sb.AppendLine("""{"in":3,"str":{"pre":0,"str":"x"}}""");
        sb.AppendLine("""{"in":4,"str":{"pre":0,"str":"d"}}""");
        sb.AppendLine("""{"in":5,"num":{"i":7,"pre":4}}""");
        sb.AppendLine("""{"il":1,"succ":0}""");
        sb.AppendLine("""{"ie":0,"sort":1}""");
        sb.AppendLine("""{"const":{"name":1,"us":[]},"ie":1}""");
        sb.AppendLine("""{"bvar":0,"ie":2}""");
        sb.AppendLine("""{"forallE":{"binderInfo":"default","body":1,"name":3,"type":1},"ie":3}""");
        sb.AppendLine("""{"ie":4,"lam":{"binderInfo":"implicit","body":2,"name":3,"type":1}}""");
        sb.AppendLine("""{"const":{"name":2,"us":[]},"ie":5}""");
        sb.AppendLine("""{"app":{"arg":2,"fn":5},"ie":6}""");
        int nextIe = 7;
        for (int i = 0; i < extraApps; i++)
        {
            sb.Append("{\"app\":{\"arg\":2,\"fn\":");
            sb.Append(nextIe - 1);
            sb.Append("},\"ie\":");
            sb.Append(nextIe);
            sb.AppendLine("}");
            nextIe++;
        }
        sb.AppendLine("""{"axiom":{"levelParams":[],"name":1,"type":0}}""");
        sb.AppendLine("""{"axiom":{"levelParams":[],"name":2,"type":3}}""");
        sb.AppendLine("""{"def":{"all":[5],"hints":"abbrev","levelParams":[],"name":5,"safety":"safe","type":3,"value":4}}""");
        return sb.ToString();
    }

    /// <summary>
    /// Two lines in a row, each longer than a chunk, are read on several threads as on one.
    /// </summary>
    /// <remarks>
    /// The first long line grows the reading thread's buffer. What follows its end in that
    /// buffer is the start of the second line, and it is carried into the next buffer; that
    /// buffer was once always one chunk long, so a carried start longer than a chunk did not
    /// fit, the copy threw, and a file that one thread accepts ended in an internal error on
    /// three or more.
    /// </remarks>
    [Theory]
    [InlineData(64, 130, 200)]
    [InlineData(64, 130, 64)]
    [InlineData(64, 1000, 5000)]
    [InlineData(256 << 10, 520 << 10, 600 << 10)]
    public void Parallel_chunk_decoder_reads_two_long_lines_in_a_row(int chunk, int first, int second)
    {
        var sb = new StringBuilder();
        sb.Append(ReaderTests.Header).Append('\n');
        sb.Append("{\"in\":1,\"str\":{\"pre\":0,\"str\":\"").Append('a', first).Append("\"}}\n");
        sb.Append("{\"in\":2,\"str\":{\"pre\":0,\"str\":\"").Append('b', second).Append("\"}}\n");
        sb.Append("{\"in\":3,\"str\":{\"pre\":0,\"str\":\"c\"}}\n");
        byte[] bytes = Encoding.UTF8.GetBytes(sb.ToString());

        ExportFile sequential = new ExportReader(
            new ExportReaderOptions { InternLoadedNodes = false, DecodeAhead = false, ReadChunkBytes = chunk })
            .Read(new MemoryStream(bytes));
        ExportFile parallel = new ExportReader(
            new ExportReaderOptions { InternLoadedNodes = false, DecodeAhead = true, DecodeWorkers = 2, ReadChunkBytes = chunk })
            .Read(new MemoryStream(bytes));

        Assert.Equal(sequential.Names.Count, parallel.Names.Count);
        bool secondSeen = false;
        string secondName = new('b', second);
        for (int i = 0; i < sequential.Names.Count; i++)
        {
            string name = parallel.Names.Format(new NameId(i));
            Assert.Equal(sequential.Names.Format(new NameId(i)), name);
            secondSeen |= name == secondName;
        }

        Assert.True(secondSeen, "the second long name was not read");
    }

    [Fact]
    public void Inline_applications_preserve_each_decimal_width_and_stop_before_the_next_record()
    {
        int[] indices = [0, 3, 98, 105, 4567, 65536, 123456, 7890123, 98765432, 123456789, 999999999, int.MaxValue];
        foreach (int arg in indices)
        foreach (int fn in indices)
        foreach (int ie in indices)
        {
            string line = "{\"app\":{\"arg\":" + arg + ",\"fn\":" + fn + "},\"ie\":" + ie + "}";
            byte[] buffer = Encoding.ASCII.GetBytes(line + "\n" + new string('9', 64));
            Assert.True(ExportReader.TryScanApp(buffer, out int a, out int f, out int id, out int length));
            Assert.Equal((arg, fn, ie, line.Length), (a, f, id, length));
        }
    }

    [Fact]
    public void Inline_applications_require_exact_delimiters_decimal_digits_and_newline()
    {
        const string line = "{\"app\":{\"arg\":123456789,\"fn\":98765432},\"ie\":2147483647}\n";
        byte[] bytes = Encoding.ASCII.GetBytes(line.PadRight(64));
        Assert.True(ExportReader.TryScanApp(bytes, out _, out _, out _, out _));
        for (int i = 0; i < line.Length; i++)
        {
            byte original = bytes[i];
            // Include high bytes with the same low nibble as a valid digit.
            foreach (byte invalid in new byte[] { 0, (byte)' ', (byte)'/', (byte)':', (byte)(original | 128) })
            {
                if (invalid == original) continue;
                bytes[i] = invalid;
                Assert.False(ExportReader.TryScanApp(bytes, out _, out _, out _, out _));
            }
            bytes[i] = original;
        }
    }

    [Theory]
    [InlineData("00")]
    [InlineData("01")]
    [InlineData("02147483647")]
    [InlineData("2147483648")]
    [InlineData("4294967296")]
    [InlineData("99999999999999999999")]
    [InlineData("-1")]
    [InlineData("")]
    public void Invalid_indices_never_reach_the_inline_application_consumer(string bad)
    {
        const string valid = "123456789";
        foreach (string line in new[]
        {
            "{\"app\":{\"arg\":" + bad + ",\"fn\":" + valid + "},\"ie\":" + valid + "}\n",
            "{\"app\":{\"arg\":" + valid + ",\"fn\":" + bad + "},\"ie\":" + valid + "}\n",
            "{\"app\":{\"arg\":" + valid + ",\"fn\":" + valid + "},\"ie\":" + bad + "}\n",
        })
        {
            byte[] bytes = Encoding.ASCII.GetBytes(line.PadRight(64));
            Assert.False(ExportReader.TryScanApp(bytes, out _, out _, out _, out _));
        }
    }

    [Fact]
    public void Sequential_fast_path_and_parallel_chunk_decoder_match_general_json_reader()
    {
        // > 2 MiB so ReadDecodedParallel exercises multiple chunks across worker threads.
        string text = BuildSampleExport(extraApps: 75_000);
        byte[] bytes = Encoding.UTF8.GetBytes(text);

        ExportFile reference = new ExportReader(
            new ExportReaderOptions { ReadPlainRecords = false, DecodeAhead = false, InternLoadedNodes = true })
            .Read(new MemoryStream(bytes));

        ExportFile seqFast = new ExportReader(
            new ExportReaderOptions { ReadPlainRecords = true, DecodeAhead = false, InternLoadedNodes = false })
            .Read(new MemoryStream(bytes));

        ExportFile parFast = new ExportReader(
            new ExportReaderOptions { ReadPlainRecords = true, DecodeAhead = true, DecodeWorkers = 4, InternLoadedNodes = false })
            .Read(new MemoryStream(bytes));

        Assert.Equal(reference.Names.Count, seqFast.Names.Count);
        Assert.Equal(reference.Names.Count, parFast.Names.Count);
        Assert.Equal(reference.Levels.Count, seqFast.Levels.Count);
        Assert.Equal(reference.Levels.Count, parFast.Levels.Count);
        Assert.Equal(reference.Declarations.Count, seqFast.Declarations.Count);
        Assert.Equal(reference.Declarations.Count, parFast.Declarations.Count);

        // Verify both fast-loaded files type-check identically to the reference.
        foreach (ExportFile file in new[] { reference, seqFast, parFast })
        {
            var env = new Env();
            var tc = new TypeChecker(env, file.Exprs);
            foreach (ExportedDeclaration decl in file.Declarations)
            {
                switch (decl)
                {
                    case ExportedAxiom ax:
                        tc.AddDeclaration(ConstantKind.Axiom, ax.Name, ax.LevelParams, ax.Type, null);
                        break;
                    case ExportedDefinition def:
                        tc.AddDeclaration(ConstantKind.Definition, def.Name, def.LevelParams, def.Type, def.Value);
                        break;
                }
            }
            Assert.Equal(3, env.Count);
        }
    }

    [Theory]
    [InlineData("""{"app":{"arg":99,"fn":0},"ie":1}""", ExportErrorCode.ForwardReference)]
    [InlineData("""{"app":{"arg":0,"fn":0},"ie":0}""", ExportErrorCode.DuplicateIndex)]
    [InlineData("""{"ie":1,"lam":{"binderInfo":"bogus","body":0,"name":0,"type":0}}""", ExportErrorCode.InvalidEnumValue)]
    public void Sequential_fast_path_and_parallel_decoder_preserve_error_codes(string badLine, object expected)
    {
        var expectedCode = (ExportErrorCode)expected;
        string text = Header + "\n"
            + """{"ie":0,"sort":0}""" + "\n"
            + badLine + "\n";
        byte[] bytes = Encoding.UTF8.GetBytes(text);

        var exRef = Assert.Throws<ExportFormatException>(() => new ExportReader(
            new ExportReaderOptions { ReadPlainRecords = false, DecodeAhead = false })
            .Read(new MemoryStream(bytes)));
        var exSeq = Assert.Throws<ExportFormatException>(() => new ExportReader(
            new ExportReaderOptions { ReadPlainRecords = true, DecodeAhead = false, InternLoadedNodes = false })
            .Read(new MemoryStream(bytes)));
        var exPar = Assert.Throws<ExportFormatException>(() => new ExportReader(
            new ExportReaderOptions { ReadPlainRecords = true, DecodeAhead = true, DecodeWorkers = 2, InternLoadedNodes = false })
            .Read(new MemoryStream(bytes)));

        Assert.Equal(expectedCode, exRef.Code);
        Assert.Equal(expectedCode, exSeq.Code);
        Assert.Equal(expectedCode, exPar.Code);
    }

    [Fact]
    public void Small_read_chunk_buffer_matches_default_buffer_on_sequential_and_parallel_readers()
    {
        // Exercise 64-byte initial chunks across hundreds of line boundaries and lines longer
        // than the initial chunk size (buffer doubling) on both sequential and parallel readers.
        string text = BuildSampleExport(extraApps: 2_000);
        byte[] bytes = Encoding.UTF8.GetBytes(text);

        ExportFile reference = new ExportReader(
            new ExportReaderOptions { ReadPlainRecords = false, DecodeAhead = false, InternLoadedNodes = true })
            .Read(new MemoryStream(bytes));

        ExportFile seqTiny = new ExportReader(
            new ExportReaderOptions { ReadPlainRecords = true, DecodeAhead = false, InternLoadedNodes = false, ReadChunkBytes = 64 })
            .Read(new MemoryStream(bytes));

        ExportFile parTiny = new ExportReader(
            new ExportReaderOptions { ReadPlainRecords = true, DecodeAhead = true, DecodeWorkers = 3, InternLoadedNodes = false, ReadChunkBytes = 64 })
            .Read(new MemoryStream(bytes));

        Assert.Equal(reference.Names.Count, seqTiny.Names.Count);
        Assert.Equal(reference.Names.Count, parTiny.Names.Count);
        Assert.Equal(reference.Exprs.Count, seqTiny.Exprs.Count);
        Assert.Equal(reference.Exprs.Count, parTiny.Exprs.Count);
        Assert.Equal(reference.Declarations.Count, seqTiny.Declarations.Count);
        Assert.Equal(reference.Declarations.Count, parTiny.Declarations.Count);
    }

    [Fact]
    public void Paired_and_triple_digit_conversions_match_all_digit_widths()
    {
        static ulong PackDigits(uint value, out int count)
        {
            string s = value.ToString(System.Globalization.CultureInfo.InvariantCulture);
            count = s.Length;
            byte[] buf = new byte[16];
            Array.Fill(buf, (byte)'9');
            Encoding.ASCII.GetBytes(s).CopyTo(buf, 8);
            ulong word = System.Buffers.Binary.BinaryPrimitives.ReadUInt64LittleEndian(buf.AsSpan(count, 8));
            return word & (0x0F0F0F0F0F0F0F0FUL << ((8 - count) << 3));
        }

        uint[] edges = [0, 1, 9, 10, 19, 99, 100, 999, 1000, 9999, 10000, 99999, 123456, 999999, 1000000, 9999999, 10000000, 99999999];
        var rng = new Random(136);

        if (System.Runtime.Intrinsics.X86.Sse41.IsSupported)
        {
            foreach (uint a in edges)
            {
                ulong wa = PackDigits(a, out _);
                foreach (uint b in edges)
                {
                    ulong wb = PackDigits(b, out _);
                    ulong both = ExportReader.LeanIndex2(wa, wb);
                    Assert.Equal(a, (uint)both);
                    Assert.Equal(b, (uint)(both >> 32));
                }
            }

            for (int t = 0; t < 2000; t++)
            {
                int ca = 1 + rng.Next(8);
                int cb = 1 + rng.Next(8);
                uint a = (uint)rng.NextInt64(ca == 1 ? 0 : (long)Math.Pow(10, ca - 1), (long)Math.Pow(10, ca));
                uint b = (uint)rng.NextInt64(cb == 1 ? 0 : (long)Math.Pow(10, cb - 1), (long)Math.Pow(10, cb));
                ulong both = ExportReader.LeanIndex2(PackDigits(a, out _), PackDigits(b, out _));
                Assert.Equal(a, (uint)both);
                Assert.Equal(b, (uint)(both >> 32));
            }
        }

        if (System.Runtime.Intrinsics.X86.Avx2.IsSupported)
        {
            for (int t = 0; t < 2000; t++)
            {
                int ca = 1 + rng.Next(8);
                int cb = 1 + rng.Next(8);
                int cc = 1 + rng.Next(8);
                uint a = (uint)rng.NextInt64(ca == 1 ? 0 : (long)Math.Pow(10, ca - 1), (long)Math.Pow(10, ca));
                uint b = (uint)rng.NextInt64(cb == 1 ? 0 : (long)Math.Pow(10, cb - 1), (long)Math.Pow(10, cb));
                uint c = (uint)rng.NextInt64(cc == 1 ? 0 : (long)Math.Pow(10, cc - 1), (long)Math.Pow(10, cc));
                ExportReader.IndexTriple res = ExportReader.LeanIndex3(
                    PackDigits(a, out _), PackDigits(b, out _), PackDigits(c, out _));
                Assert.Equal(a, res.A);
                Assert.Equal(b, res.B);
                Assert.Equal(c, res.C);
            }
        }
    }

    [Fact]
    public void Support_block_zero_invariant_holds_across_packing_rollback_and_fork_reuse()
    {
        var levels = new LevelArena();
        var arena = new ExprArena(levels, blockShift: 8);
        arena.BeginBulkLoad();

        // Block 0: a few terms with a variable at specific positions.
        ExprId sort0 = arena.Sort(LevelArena.Zero);
        ExprId bv15 = arena.BVar(15);
        for (int i = 2; i < 256; i++)
        {
            if (i is 33 or 100 or 255) arena.AppendAppBulk(sort0, bv15);
            else arena.AppendAppBulk(sort0, sort0);
        }

        // Block 1: positions 33/100/255 are closed.
        for (int i = 0; i < 256; i++)
        {
            if (i == 10) arena.AppendAppBulk(sort0, bv15);
            else arena.AppendAppBulk(sort0, sort0);
        }

        // Block 2: verify no stale bits leaked from block 0 into block 1.
        arena.AppendAppBulk(sort0, sort0);
        arena.EndBulkLoad();

        for (int i = 0; i < 513; i++)
        {
            var id = Nth(i);
            uint expected = i is 1 or 33 or 100 or 255 or (256 + 10) ? (1u << 15) : 0u;
            Assert.Equal(expected, arena.SupportMask(id));
        }

        // Rollback mid-block and across full blocks after wide support writes, then overwrite with closed terms.
        var mark = arena.Mark();
        for (int i = 0; i < 300; i++)
            arena.App(sort0, arena.BVar(20));
        arena.RollbackTo(mark);

        var closedIds = new ExprId[300];
        for (int i = 0; i < 300; i++)
            closedIds[i] = arena.App(arena.Sort(levels.Literal(i % 5)), sort0);
        for (int i = 0; i < 300; i++)
            Assert.Equal(0u, arena.SupportMask(closedIds[i]));
        arena.RollbackTo(mark);

        // Fork reuse (TakeBlockOf): spent fork writes wide support, next fork takes its block and writes closed terms.
        arena.Freeze();
        ExprArena spent = arena.Fork(levels.Fork());
        for (int i = 0; i < 64; i++)
            spent.App(sort0, spent.BVar(22));
        ExprArena nextFork = arena.Fork(levels.Fork(), spent);
        var forkClosed = new ExprId[64];
        for (int i = 0; i < 64; i++)
            forkClosed[i] = nextFork.App(nextFork.Sort(nextFork.Levels.Literal(i % 5)), sort0);
        ExprId forkWide = nextFork.App(sort0, nextFork.BVar(24));
        for (int i = 0; i < 64; i++)
            Assert.Equal(0u, nextFork.SupportMask(forkClosed[i]));
        Assert.Equal(1u << 24, nextFork.SupportMask(forkWide));
        arena.Thaw();
    }
}
