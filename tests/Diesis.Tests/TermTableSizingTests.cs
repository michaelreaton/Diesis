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
/// The hash-consing table can be told how many terms to expect, and the export reader tells it
/// from the length of the file. That decides how large the table is and must decide nothing
/// else: which terms exist, which id each has, and what a file reads as.
/// </summary>
public sealed class TermTableSizingTests
{
    private const int SmallMax = 1 << 12;

    private static ExprArena Arena() => new(new LevelArena());

    /// <summary>Makes <paramref name="count"/> distinct terms and returns their ids in order.</summary>
    private static List<ExprId> Fill(ExprArena arena, int count)
    {
        var ids = new List<ExprId>(count);
        ExprId previous = arena.BVar(0);
        ids.Add(previous);
        for (int i = 1; i < count; i++)
        {
            // Variables and applications of them alternately, so that both leaves and nodes
            // with children go through the table.
            previous = i % 2 == 0 ? arena.BVar((uint)i) : arena.App(previous, arena.BVar((uint)i - 1));
            ids.Add(previous);
        }

        return ids;
    }

    [Fact]
    public void A_table_told_what_to_expect_does_not_double_on_the_way_there()
    {
        ExprArena doubling = Arena();
        Fill(doubling, 50_000);
        Assert.True(doubling.InternResizes >= 3, $"{doubling.InternResizes} doublings");

        ExprArena told = Arena();
        told.ExpectTerms(50_000);
        Assert.Equal(1, told.InternResizes);
        Assert.True(told.InternGrowthPoint > 50_000);
        Fill(told, 50_000);
        Assert.Equal(1, told.InternResizes);
    }

    [Fact]
    public void The_terms_and_their_ids_do_not_depend_on_what_was_expected()
    {
        ExprArena doubling = Arena();
        ExprArena told = Arena();
        told.ExpectTerms(1_000_000);

        Assert.Equal(Fill(doubling, 20_000), Fill(told, 20_000));
        Assert.Equal(doubling.Count, told.Count);
        Assert.Equal(doubling.InternedTerms, told.InternedTerms);
    }

    [Fact]
    public void Terms_made_before_the_table_was_enlarged_are_still_the_same_terms_after()
    {
        ExprArena arena = Arena();
        List<ExprId> before = Fill(arena, 3_000);
        int count = arena.Count;

        arena.ExpectTerms(1_000_000);

        // Made again, each is found, not made a second time under a new id.
        Assert.Equal(before, Fill(arena, 3_000));
        Assert.Equal(count, arena.Count);
    }

    [Fact]
    public void Expecting_no_more_than_the_table_already_holds_room_for_changes_nothing()
    {
        ExprArena arena = Arena();
        int growsAt = arena.InternGrowthPoint;

        arena.ExpectTerms(0);
        arena.ExpectTerms(growsAt - 1);

        Assert.Equal(0, arena.InternResizes);
        Assert.Equal(growsAt, arena.InternGrowthPoint);
    }

    [Fact]
    public void The_growth_point_is_the_number_of_terms_at_which_the_table_doubles()
    {
        ExprArena arena = Arena();
        int growsAt = arena.InternGrowthPoint;

        for (uint i = 0; arena.InternedTerms < growsAt - 1; i++) arena.BVar(i);
        Assert.Equal(0, arena.InternResizes);

        arena.BVar(uint.MaxValue);
        Assert.Equal(growsAt, arena.InternedTerms);
        Assert.Equal(1, arena.InternResizes);
        Assert.True(arena.InternGrowthPoint > growsAt);
    }

    [Fact]
    public void Expecting_more_than_the_largest_table_holds_gives_the_largest_table()
    {
        var arena = new ExprArena(
            new LevelArena(), blockShift: 8, expectedNodes: 0, resourceBudget: null, maxInternSlots: SmallMax);

        arena.ExpectTerms(long.MaxValue);

        // As large as it may be, so it will not grow again; and it still takes terms.
        Assert.Equal(int.MaxValue, arena.InternGrowthPoint);
        Assert.Equal(Fill(arena, 1_000), Fill(arena, 1_000));
    }

    [Fact]
    public void A_frozen_arena_and_a_fork_keep_the_table_they_have()
    {
        ExprArena arena = Arena();
        Fill(arena, 100);
        arena.Freeze();

        Assert.Throws<InvalidOperationException>(() => arena.ExpectTerms(1_000_000));

        ExprArena fork = arena.Fork(new LevelArena());
        Assert.Throws<InvalidOperationException>(() => fork.ExpectTerms(1_000_000));
    }

    [Fact]
    public void A_negative_expectation_is_refused()
        => Assert.Throws<ArgumentOutOfRangeException>(() => Arena().ExpectTerms(-1));

#if DIESIS_V5
    [Fact]
    public void Bulk_scratch_transfer_preserves_ids_across_growth_and_rollback()
    {
        ExprArena arena = Arena();
        arena.BeginBulkLoad();
        for (uint i = 0; i < 100_000; ++i) arena.BVar(i);
        arena.EndBulkLoad();
        ExprArena.ArenaMark loaded = arena.Mark();
        List<ExprId> first = Fill(arena, 16_000);
        long before = arena.InternResizes;
        ExprArena.ArenaMark kept = arena.Mark();
        Assert.Equal(before + 1, arena.InternResizes);
        Assert.Equal(first, Fill(arena, first.Count));
        ExprId extra = arena.BVar(200_000);
        arena.RollbackTo(kept);
        Assert.Equal(first, Fill(arena, first.Count));
        Assert.Equal(extra, arena.BVar(200_001));
        Assert.NotEqual(extra, arena.BVar(200_000));
        arena.RollbackTo(loaded);
        Assert.Equal(0, arena.InternedTerms);
        Assert.Equal(first, Fill(arena, first.Count));
    }

    [Fact]
    public void Full_scratch_transfer_fails_before_changing_the_main_table()
    {
        var arena = new ExprArena(
            new LevelArena(), blockShift: 8, expectedNodes: 0, resourceBudget: null, maxInternSlots: SmallMax);
        arena.BeginBulkLoad();
        arena.BVar(0);
        arena.EndBulkLoad();
        ExprArena.ArenaMark loaded = arena.Mark();
        for (uint i = 0; i < SmallMax - 1; ++i) arena.BVar(i);
        Assert.Throws<ArenaCapacityException>(() => arena.Mark());
        Assert.Equal(0, arena.InternedTerms);
        Assert.Equal(new ExprId(1), arena.BVar(0));
        arena.RollbackTo(loaded);
        Assert.Equal(new ExprId(1), arena.BVar(1));
    }
#endif

    // ---- the reader's projection ------------------------------------------

    [Theory]
    [InlineData(1_000, 100, 1_000, 10_000)]       // a tenth read: ten times as many in all
    [InlineData(1_000, 1_000, 1_000, 1_000)]      // all read
    [InlineData(1_000, 2_000, 1_000, 1_000)]      // read past the stated length: no fewer than seen
    [InlineData(1_000, 0, 1_000, 1_000)]          // nothing read yet
    [InlineData(0, 100, 1_000, 0)]
    [InlineData(3, 7, 70, 30)]
    public void The_projection_scales_the_terms_seen_by_the_share_of_the_file_read(
        long terms, long bytesSoFar, long bytesInAll, long expected)
        => Assert.Equal(expected, ExportReader.ProjectTerms(terms, bytesSoFar, bytesInAll));

    [Fact]
    public void A_projection_too_large_to_state_is_the_largest_number()
        => Assert.Equal(long.MaxValue, ExportReader.ProjectTerms(long.MaxValue / 2, 1, long.MaxValue));

    /// <summary>A stream that hides its length, or states a wrong one.</summary>
    private sealed class LengthOf(byte[] bytes, long? stated) : Stream
    {
        private readonly MemoryStream _inner = new(bytes);

        public override bool CanRead => true;
        public override bool CanSeek => stated is not null;
        public override bool CanWrite => false;
        public override long Length => stated ?? throw new NotSupportedException();
        public override long Position
        {
            get => stated is not null ? _inner.Position : throw new NotSupportedException();
            set => throw new NotSupportedException();
        }

        public override int Read(byte[] buffer, int offset, int count) => _inner.Read(buffer, offset, count);
        public override int Read(Span<byte> buffer) => _inner.Read(buffer);
        public override void Flush() { }
        public override long Seek(long offset, SeekOrigin origin) => throw new NotSupportedException();
        public override void SetLength(long value) => throw new NotSupportedException();
        public override void Write(byte[] buffer, int offset, int count) => throw new NotSupportedException();

        protected override void Dispose(bool disposing)
        {
            if (disposing) _inner.Dispose();
            base.Dispose(disposing);
        }
    }

    private static ExportFile Read(byte[] bytes, long? statedLength)
    {
        using var stream = new LengthOf(bytes, statedLength);
        return new ExportReader(new ExportReaderOptions { RequireSequentialIndices = false }).Read(stream);
    }

    private static byte[] Applications(int count, int padded, bool repeat)
    {
        var text = new StringBuilder(ReaderTests.Header).Append('\n').Append("{\"bvar\":0,\"ie\":0}\n");
        for (int i = 1; i < count; i++)
        {
            // The first part has fewer terms per byte. In the other direction a long
            // tail of aliases adds bytes but no new terms at all.
            if (!repeat && i < padded) text.Append(' ', 64);
            int fn = repeat && i >= padded ? 0 : i - 1;
            text.Append(System.Globalization.CultureInfo.InvariantCulture,
                $"{{\"app\":{{\"arg\":0,\"fn\":{fn}}},\"ie\":{i}}}\n");
        }

        return Encoding.UTF8.GetBytes(text.ToString());
    }

    [Fact]
    public void A_long_tail_of_aliases_does_not_reserve_the_whole_first_projection()
    {
        int distinct = Arena().InternGrowthPoint;
        byte[] bytes = Applications(distinct * 16, distinct, repeat: true);
        ExprArena terms = Read(bytes, bytes.Length).Exprs;

        Assert.Equal(distinct, terms.Count);
        Assert.True(terms.InternGrowthPoint < distinct * 8);
        Assert.Equal(new ExprId(1), terms.App(terms.BVar(0), terms.BVar(0)));
    }

    [Fact]
    public void Every_application_survives_both_estimates_when_the_file_gets_denser()
    {
        int sample = Arena().InternGrowthPoint;
        int count = sample * 48;
        byte[] bytes = Applications(count, sample, repeat: false);
        ExprArena terms = Read(bytes, bytes.Length).Exprs;

        Assert.Equal(2, terms.InternResizes);
        ExprId leaf = terms.BVar(0);
        ExprId previous = leaf;
        for (int i = 1; i < count; i++)
        {
            previous = terms.App(previous, leaf);
            Assert.Equal((uint)i, previous.Value);
        }
        Assert.Equal(count, terms.Count);
    }

    public static TheoryData<double> StatedLengths => new()
    {
        1.0,        // the true length
        1000.0,     // far too long: the table is made far too large
        0.01,       // far too short: the projection is no more than what was seen
    };

    [Theory]
    [MemberData(nameof(StatedLengths))]
    public void A_file_reads_the_same_whatever_length_it_states_and_when_it_states_none(double factor)
    {
        byte[] bytes = Encoding.UTF8.GetBytes(LeanCorePrelude.Text());

        ExportFile unknown = Read(bytes, statedLength: null);
        ExportFile stated = Read(bytes, (long)(bytes.Length * factor));

        Assert.Equal(unknown.Names.Count, stated.Names.Count);
        Assert.Equal(unknown.Levels.Count, stated.Levels.Count);
        Assert.Equal(unknown.Exprs.Count, stated.Exprs.Count);
        Assert.Equal(unknown.Declarations.Count, stated.Declarations.Count);
        for (uint i = 0; i < (uint)unknown.Exprs.Count; i++)
        {
            var id = new ExprId(i);
            Assert.Equal(unknown.Exprs.Kind(id), stated.Exprs.Kind(id));
            switch (unknown.Exprs.Kind(id))
            {
                case ExprKind.App:
                    Assert.Equal(unknown.Exprs.AppFn(id), stated.Exprs.AppFn(id));
                    Assert.Equal(unknown.Exprs.AppArg(id), stated.Exprs.AppArg(id));
                    break;
                case ExprKind.Lam:
                case ExprKind.ForallE:
                    Assert.Equal(unknown.Exprs.BindingDomain(id), stated.Exprs.BindingDomain(id));
                    Assert.Equal(unknown.Exprs.BindingBody(id), stated.Exprs.BindingBody(id));
                    break;
                case ExprKind.Const:
                    Assert.Equal(unknown.Exprs.ConstName(id), stated.Exprs.ConstName(id));
                    break;
            }
        }
    }

    [Fact]
    public void A_file_of_known_length_is_read_with_fewer_doublings_of_the_table()
    {
        byte[] bytes = Encoding.UTF8.GetBytes(LeanCorePrelude.Text());

        ExportFile unknown = Read(bytes, statedLength: null);
        ExportFile known = Read(bytes, bytes.Length);

        Assert.True(unknown.Exprs.InternResizes >= 3, $"{unknown.Exprs.InternResizes} doublings without a length");
        Assert.True(known.Exprs.InternResizes < unknown.Exprs.InternResizes,
            $"{known.Exprs.InternResizes} with a length, {unknown.Exprs.InternResizes} without");
    }
}
