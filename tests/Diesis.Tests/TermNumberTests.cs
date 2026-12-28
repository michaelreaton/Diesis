// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Runtime.CompilerServices;
using System.Text;
using Diesis.Load;
using Xunit;
using static Diesis.Tests.TermArrays;

namespace Diesis.Tests;

/// <summary>
/// The numbers of the terms: every way to make a term takes one step, no term is lost where one block
/// ends and the next begins, and at the last number a term is refused and nothing else changes.
/// </summary>
public sealed class TermNumberTests
{
    // Blocks of 256 or 512 numbers, so that a few thousand terms fill many.
    private const int Shift = 8;

    private static ExprArena Small(LevelArena? levels = null) => new(levels ?? new LevelArena(), blockShift: Shift);

    private static int TermsBefore(int block) => TermNodes.From((long)block << (Shift + TermNodes.BlockShift)) / TermNodes.Step;

    [Fact]
    public void A_step_is_one_term()
    {
        Assert.Equal(ExprArena.NodeBytes, Unsafe.SizeOf<Node>());
        Assert.Equal(ExprArena.NodeBytes, TermNodes.Step * TermNodes.UnitBytes);
        Assert.Equal(TermNodes.UnitBytes, Unsafe.SizeOf<TermUnit>());
        var random = new Random(1);
        for (int i = 0; i < 100_000; i++)
        {
            int index = i < 1000 ? i : random.Next(int.MaxValue / TermNodes.Step);
            ExprId term = ExprArena.TermAt(index);
            Assert.Equal((uint)index * TermNodes.Step, term.Value);
            Assert.Equal(index, ExprArena.IndexOf(term));
            int place = random.Next(int.MaxValue - TermNodes.Step), from = TermNodes.From(place);
            Assert.InRange(from, place, place + TermNodes.Step - 1);
            Assert.Equal(0, from % TermNodes.Step);
        }
        var units = new TermUnit[4 * TermNodes.Step];
        for (uint i = 0; i < 4; i++)
        {
            TermNodes.At(units, i * TermNodes.Step) = PlainNodes.Leaf(ExprKind.Const, i + 1);
            Assert.Equal(i + 1, TermNodes.At(ref units[0], (nint)i * TermNodes.Step).A);
            Assert.Equal(i + 1, TermNodes.At(ref units[0], (nuint)i * TermNodes.Step).A);
        }
        Assert.Throws<IndexOutOfRangeException>(() => TermNodes.At(units, 4 * TermNodes.Step).A);
    }

    // Every term is an application of the two before it, so a lost one is seen.
    private static ExprId Next(ExprArena a, int index)
        => index < 2 ? a.BVar((uint)index) : a.App(Nth(index - 1), Nth(index - 2 - index % 2));

    private static void Same(ExprArena a, int index)
    {
        if (index < 2) { Assert.Equal((uint)index, a.BVarIndex(Nth(index))); return; }
        Assert.Equal((Nth(index - 1), Nth(index - 2 - index % 2)), (a.AppFn(Nth(index)), a.AppArg(Nth(index))));
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void Every_term_takes_one_step_and_stays_where_it_is(bool scratch)
    {
        ExprArena a = Small();
        if (scratch) a.Mark();
        const int Count = 5_000;
        for (int i = 0; i < Count; i++)
        {
            Assert.Equal(Nth(i), Next(a, i));
            Assert.Equal((i + 1, (i + 1) * TermNodes.Step), (a.Count, a.End));
        }
        for (int i = 0; i < Count; i++)
        {
            Same(a, i);
            Assert.Equal(Nth(i), Next(a, i));
        }
        Assert.Equal(Count, a.Count);
        Assert.Throws<ArgumentOutOfRangeException>(() => a.Kind(Nth(Count)));
    }

    private static void Load(ExprArena a, int count)
    {
        a.BeginBulkLoad();
        for (int i = 0; i < count; i++)
        {
            ExprId made = i switch
            {
                < 2 => a.BVar((uint)i),
                _ => a.AppendAppBulk(Nth(i - 1), Nth(i - 2 - i % 2)),
            };
            Assert.Equal(Nth(i), made);
        }
        a.EndBulkLoad();
    }

    // The number of the first term after a block can be one or two words into the next one.
    [Fact]
    public void Loaded_terms_stay_the_same_in_one_array_and_after_each_cut()
    {
        for (int extra = -4; extra <= 4; extra++)
        {
            ExprArena a = Small();
            int count = TermsBefore(4) + extra;
            Load(a, count);
            ExprArena.ArenaMark all = a.Mark();
            Assert.True(a.CompactLoadedBlocks());
            int whole = extra >= 0 ? 4 : 3;
            Assert.Equal(TermsBefore(whole), a.LoadedCount);
            for (int i = 0; i < count; i++) Same(a, i);

            for (int back = -3; back <= 3; back++)
            {
                ExprArena b = Small();
                Load(b, count);
                all = b.Mark();
                Assert.True(b.CompactLoadedBlocks());
                int keep = TermsBefore(2) + back;
                b.RollbackTo(all with { Nodes = keep });
                Assert.Equal((keep, 0), (b.Count, b.LoadedCount));
                for (int i = 0; i < keep; i++) Same(b, i);
                for (int i = keep; i < count + 20; i++) Assert.Equal(Nth(i), b.App(Nth(i - 1), Nth(i - 2 - i % 2)));
                for (int i = 0; i < count + 20; i++) Same(b, i);
            }
        }
    }

    [Fact]
    public void A_rollback_to_any_term_near_the_end_of_a_block_loses_none()
    {
        for (int keep = TermsBefore(2) - 4; keep <= TermsBefore(2) + 4; keep++)
        {
            ExprArena a = Small();
            for (int i = 0; i < keep; i++) Next(a, i);
            for (int round = 0; round < 3; round++)
            {
                ExprArena.ArenaMark mark = a.Mark();
                for (int i = 0; i < 1_000; i++) a.Lam(NameId.Anonymous, Nth(keep + i - 1), Nth(i));
                for (int i = 0; i < 1_000; i++)
                    Assert.Equal((Nth(keep + i - 1), Nth(i)), (a.BindingDomain(Nth(keep + i)), a.BindingBody(Nth(keep + i))));
                a.RollbackTo(mark);
                Assert.Equal(keep, a.Count);
                Assert.True(a.RetainedBytes.NodeBlockBytes >= (long)keep * ExprArena.NodeBytes);
                for (int i = 0; i < keep; i++) Same(a, i);
            }
        }
    }

    // A small rollback takes the entries out one by one, a large one builds the table again.
    [Theory]
    [InlineData(1_000, 1)]
    [InlineData(1_000, 100)]
    [InlineData(1_000, 1_000)]
    [InlineData(20_000, 100_000)]
    public void After_a_rollback_behind_a_mark_each_term_that_stays_is_found_again(int keep, int gone)
    {
        ExprArena a = Small();
        for (int i = 0; i < keep; i++) Next(a, i);
        ExprArena.ArenaMark mark = a.Mark();
        for (int i = keep; i < keep + gone; i++) Next(a, i);
        // This mark puts them into the table of the terms that stay.
        a.Mark();
        Assert.Equal(keep + gone, a.InternedTerms);
        a.RollbackTo(mark);
        Assert.Equal((keep, keep), (a.Count, a.InternedTerms));
        for (int i = 0; i < keep; i++) Assert.Equal(Nth(i), Next(a, i));
        Assert.Equal(keep, a.Count);
        for (int i = keep; i < keep + gone; i++) Assert.Equal(Nth(i), Next(a, i));
        for (int i = 0; i < keep + gone; i++) Same(a, i);
    }

#if DIESIS_V5
    // The reader's array becomes blocks when the load ends, and the last of them is filled up afterwards.
    [Theory]
    [InlineData(0, 100)]
    [InlineData(1, 0)]
    [InlineData(1, 1)]
    [InlineData(1, 100)]
    public void The_last_block_of_a_load_has_room_for_the_term_that_ends_behind_it(int blocks, int more)
    {
        const int Shift = ExprArena.BulkBlockShift - TermNodes.BlockShift;
        var a = new ExprArena(new LevelArena(), Shift);
        int loaded = TermsIn(blocks, Shift) + more, all = TermsIn(blocks + 2, Shift) + 10;
        a.BeginBulkLoad(TermsIn(blocks + 1, Shift) + 1);
        for (int i = 0; i < loaded; i++) Assert.Equal(Nth(i), i < 2 ? a.BVar((uint)i) : a.AppendAppBulk(Nth(i - 1), Nth(i - 2 - i % 2)));
        a.EndBulkLoad();
        for (int i = loaded; i < all; i++) Assert.Equal(Nth(i), a.App(Nth(i - 1), Nth(i - 2 - i % 2)));
        for (int i = 0; i < all; i++) Same(a, i);
    }
#endif

    [Fact]
    public void A_mark_counts_terms_and_one_ahead_is_refused()
    {
        var levels = new LevelArena();
        ExprArena a = Small(levels);
        for (int i = 0; i < 100; i++) Next(a, i);
        ExprArena.ArenaMark mark = a.Mark();
        Assert.Equal(100, mark.Nodes);
        for (int ahead = 1; ahead <= 3 * TermNodes.Step; ahead++)
            Assert.Throws<ArgumentOutOfRangeException>(() => a.RollbackTo(mark with { Nodes = 100 + ahead }));
        Assert.Equal(100, a.Count);

        // A branch takes its marks above terms of its own that stay.
        a.Freeze();
        ExprArena branch = a.Branch(levels.Fork());
        branch.Mark();
        int first = branch.Count;
        ExprId kept = branch.App(Nth(0), Nth(0));
        Assert.Equal((Nth(first), first + 1), (kept, branch.Count));
        mark = branch.Mark();
        Assert.Equal((branch.Count, branch.End), (mark.Nodes, mark.Nodes * TermNodes.Step));
        ExprId gone = branch.App(Nth(0), kept);
        branch.RollbackTo(mark);
        Assert.Equal((mark.Nodes, kept), (branch.Count, branch.App(Nth(0), Nth(0))));
        Assert.Equal(gone, branch.App(kept, kept));
    }

#if DIESIS_V5
    // Without what the arena noted while it was loaded, all terms are looked through: those in the one array
    // together, the others one by one.
    [Fact]
    public void All_terms_are_searched_for_a_later_constant()
    {
        var random = new Random(393);
        MethodInfo forget = typeof(ExprArena).GetMethod("ForgetFirstConstants", BindingFlags.Instance | BindingFlags.NonPublic)!;
        int[] answers = new int[2];
        int whole = TermsBefore(2);
        for (int n = 0; n < 400; n++)
        {
            var names = new NameTable();
            var levels = new LevelArena();
            ExprArena a = Small(levels);
            var tc = new TypeChecker(new Env(), a);
            const int Declared = 6;
            NameId[] name = [.. Enumerable.Range(0, Declared).Select(i => names.FromParts("c" + i))];
            int terms = whole + random.Next(-3, 40), each = terms / Declared;
            // One term names a constant that is too late, or none does.
            int wrong = n % 2 == 0 ? -1 : n % 4 == 1 ? random.Next(1, terms) : Math.Min(terms - 1, whole + random.Next(-4, 4));
            a.BeginBulkLoad();
            ExprId sort = a.Sort(levels.Literal(1));
            for (int i = 1; i < terms; i++)
            {
                int by = Math.Min(i / each, Declared - 1);
                NameId? names1 = i == wrong ? name[random.Next(by, Declared)] : by > 0 && random.Next(4) == 0 ? name[random.Next(by)] : null;
                if (names1 is not { } named) a.AppendAppBulk(Nth(random.Next(i)), Nth(random.Next(i)));
                else if (random.Next(2) == 0) a.Const(named, []);
                else a.Proj(named, 0, Nth(random.Next(i)));
            }
            a.EndBulkLoad();
            Assert.True(a.CompactLoadedBlocks());
            Assert.Equal(terms / (whole / 2) * (whole / 2), a.LoadedCount);
            for (int i = 0; i < Declared; i++)
                tc.Register(ConstantKind.Definition, name[i], [], sort, Nth(i == Declared - 1 ? terms - 1 : ((i + 1) * each) - 1));
            bool expected = wrong < 0;
            Assert.Equal(expected, tc.NamesOnlyEarlierConstants());
            forget.Invoke(a, null);
            Assert.Equal(0u, a.NamingTerms(out _, out _));
            Assert.Equal(expected, tc.NamesOnlyEarlierConstants());
            answers[expected ? 1 : 0]++;
        }
        Assert.Equal([200, 200], answers);
    }

    [Fact]
    public void The_names_have_room_for_each_number()
    {
        Assert.True((long)ShapeNumbers.MostTerms * TermNodes.Step <= ShapeNumbers.BareVar);
        Assert.True((ShapeNumbers.MostTerms + 1L) * TermNodes.Step > ShapeNumbers.BareVar);
        ExprArena a = Small();
        Load(a, TermsBefore(20));
        a.Mark();
        Assert.True(a.CompactLoadedBlocks());
        ushort[] numbers = ShapeNumbers.Number(a.LoadedNodes, ShapeNumbers.SlotsFor(a.LoadedCount), out _);
        Assert.Equal(6L * a.LoadedCount, Buffer.ByteLength(numbers));
        Assert.Equal(Buffer.ByteLength(numbers) + 11L * ShapeNumbers.SlotsFor(a.LoadedCount), ShapeNumbers.BytesFor(a.LoadedCount));
    }
#endif

    [Fact]
    public void A_fork_begins_with_a_block_of_its_own()
    {
        for (int count = TermsBefore(2) - 4; count <= TermsBefore(2) + 4; count++)
        {
            var levels = new LevelArena();
            ExprArena a = Small(levels);
            for (int i = 0; i < count; i++) Next(a, i);
            a.Freeze();
            ExprArena one = a.Fork(levels.Fork()), other = a.Fork(levels.Fork());
            int first = TermsBefore(count <= TermsBefore(2) ? 2 : 3);
            for (int i = 0; i < 1_000; i++)
            {
                Assert.Equal(Nth(first + i), one.App(i == 0 ? Nth(0) : Nth(first + i - 1), Nth(i)));
                Assert.Equal(Nth(first + i), other.App(Nth(i), i == 0 ? Nth(0) : Nth(first + i - 1)));
            }
            for (int i = 1; i < 1_000; i++)
            {
                Assert.Equal((Nth(first + i - 1), Nth(i)), (one.AppFn(Nth(first + i)), one.AppArg(Nth(first + i))));
                Assert.Equal((Nth(i), Nth(first + i - 1)), (other.AppFn(Nth(first + i)), other.AppArg(Nth(first + i))));
            }
            for (int i = 0; i < count; i++) { Same(one, i); Same(other, i); Same(a, i); }
        }
    }

    // ---- the last number ----

    [Theory]
    [InlineData(8)]
    [InlineData(16)]
    [InlineData(18)]
    [InlineData(24)]
    public void The_last_number_and_the_one_after_it_fit_in_31_bits(int shift)
    {
        var a = new ExprArena(new LevelArena(), shift);
        shift += TermNodes.BlockShift;
        Assert.True(TermNodes.From((long)a.MostBlocks << shift) > 0);
        Assert.Throws<OverflowException>(() => TermNodes.From((long)(a.MostBlocks + 1) << shift));
#if DIESIS_V5
        // The reader's own array ends before that.
        if (shift == ExprArena.BulkBlockShift) Assert.True(Array.MaxLength >> shift <= a.MostBlocks);
#endif
    }

#if DIESIS_V5
    // The first number of the block behind the last one does not fit in 31 bits. So there is no place to write to: the
    // reader takes the ordinary way, which refuses the term. The arena only claims to be full, it would be 17 GB.
    [Fact]
    public void The_reader_gets_no_place_behind_the_last_block()
    {
        var a = new ExprArena(new LevelArena(), blockShift: 18);
        a.BeginBulkLoad();
        FieldInfo count = typeof(ExprArena).GetField("_count", BindingFlags.Instance | BindingFlags.NonPublic)!;
        count.SetValue(a, TermNodes.From((long)a.MostBlocks << ExprArena.BulkBlockShift));
        Assert.True(a.CanAppendBulkLean);
        Assert.Null(a.GetBulkCursor().CurNodes);
    }
#endif

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void After_the_last_number_a_new_term_is_refused_and_nothing_changes(bool scratch)
    {
        ExprArena a = Small();
        a.MostBlocks = 5;
        int most = TermsBefore(5);
        ExprArena.ArenaMark half = default;
        for (int i = 0; i < most; i++)
        {
            if (scratch && i == most / 2) half = a.Mark();
            Assert.Equal(Nth(i), Next(a, i));
        }
        for (int again = 0; again < 3; again++)
        {
            var full = Assert.Throws<ArenaCapacityException>(() => Next(a, most));
            Assert.Contains(most.ToString("N0"), full.Message);
            Assert.Equal((most, most * TermNodes.Step), (a.Count, a.End));
            for (int i = 0; i < most; i++) Assert.Equal(Nth(i), Next(a, i));
        }
        if (!scratch) return;
        a.RollbackTo(half);
        for (int i = most / 2; i < most; i++) Assert.Equal(Nth(i), Next(a, i));
        Assert.Throws<ArenaCapacityException>(() => Next(a, most));
    }

    [Fact]
    public void A_fork_ends_where_its_arena_would()
    {
        var levels = new LevelArena();
        ExprArena a = Small(levels);
        a.MostBlocks = 3;
        for (int i = 0; i < 10; i++) Next(a, i);
        a.Freeze();
        ExprArena fork = a.Fork(levels.Fork());
        for (int i = TermsBefore(1); i < TermsBefore(3); i++) Assert.Equal(Nth(i), fork.FVar((uint)i));
        Assert.Throws<ArenaCapacityException>(() => fork.FVar(0));
        Same(fork, 9);

        ExprArena full = Small(levels);
        full.MostBlocks = 3;
        for (int i = 0; i < TermsBefore(3); i++) Next(full, i);
        full.Freeze();
        fork = full.Fork(levels.Fork());
        Assert.Throws<ArenaCapacityException>(() => fork.FVar(0));
        Same(fork, TermsBefore(3) - 1);
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void A_declaration_that_needs_one_more_number_is_declined_and_not_refuted(bool values)
    {
        var names = new NameTable();
        ExprArena a = Small();
        a.MostBlocks = 2;
        var env = new Env();
        var tc = new TypeChecker(env, a) { UseValueChecker = values };
        NameId name = names.FromParts("One"), maker = names.FromParts("One", "mk"), recursor = names.FromParts("One", "rec");
        ExprId type = a.Sort(a.Levels.Literal(1)), one = a.Const(name, []);
        tc.MotiveUniverse = names.FromParts("u");
        for (uint i = 0; a.Count < TermsBefore(2); i++) a.BVar(i);
        // The type of its recursor is made of new terms.
        void Add() => tc.AddInductive(new InductiveDecl(name, [], type, 0, 0, [new ConstructorDecl(maker, one)]), recursor);
        Assert.Throws<ArenaCapacityException>(Add);
        Assert.False(env.Contains(name) || env.Contains(maker) || env.Contains(recursor));
        // It was no fault of the declaration: with more room it is admitted.
        a.MostBlocks = 3;
        Add();
        Assert.True(env.Contains(name) && env.Contains(maker) && env.Contains(recursor));
    }

    // Each way to read, on each side of the last term that fits.
    [Theory]
    [InlineData(false, true)]
    [InlineData(false, false)]
    [InlineData(true, true)]
    public void A_file_with_a_term_too_many_is_declined(bool ahead, bool plain)
    {
        const int Most = 2;
        int room = TermNodes.From((long)Most << (18 + TermNodes.BlockShift)) / TermNodes.Step;
        foreach (int over in (int[])[0, 1])
        {
            var text = new StringBuilder(ProfileFixtures.Header);
            if (text[^1] != '\n') text.Append('\n');
            text.Append("{\"bvar\":0,\"ie\":0}\n");
            for (int i = 1; i < room + over; i++) text.Append("{\"app\":{\"arg\":0,\"fn\":").Append(i - 1).Append("},\"ie\":").Append(i).Append("}\n");
            var reader = new ExportReader(new ExportReaderOptions { InternLoadedNodes = false, DecodeAhead = ahead, ReadPlainRecords = plain });
            var arena = (ExprArena)typeof(ExportReader).GetField("_exprs", BindingFlags.Instance | BindingFlags.NonPublic)!.GetValue(reader)!;
            arena.MostBlocks = Most;
            using var stream = new MemoryStream(Encoding.UTF8.GetBytes(text.ToString()));
            if (over == 0)
            {
                Assert.Equal(room, reader.Read(stream).Exprs.Count);
                continue;
            }
            var refused = Assert.Throws<ExportFormatException>(() => reader.Read(stream));
            Assert.Equal(ExportErrorCode.TermTableFull, refused.Code);
        }
    }
}
