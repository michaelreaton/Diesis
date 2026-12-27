// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using System.Runtime.CompilerServices;
using System.Runtime.InteropServices;
using System.Runtime.Intrinsics;
using System.Text;
using Diesis.Cli;
using Diesis.Load;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// Work for the garbage collector that was taken away: a number where a reference stood, tables that
/// are large enough at once, and copies of a few words. None of it may change what is found.
/// </summary>
public sealed class ParameterRowsAndShortCopyTests
{
    private const BindingFlags Hidden = BindingFlags.NonPublic | BindingFlags.Instance | BindingFlags.Static;

    // ---- substitutions keep the number of their parameters, not the parameters ----

    private static T Field<T>(object target, string name) => (T)target.GetType().GetField(name, Hidden)!.GetValue(target)!;

    private static NameId[] Row(int seed) => [.. Enumerable.Range(0, 1 + seed % 5).Select(i => new NameId(1 + seed * 7 + i))];

    private static uint[] Enter(ValueStore store, uint list, int count, int seed)
        => [.. Enumerable.Range(0, count).Select(i => store.InternSub(Row(seed + i), list))];

    private static void HoldsTheRows(ValueStore store, uint list, uint[] subs, int seed)
    {
        Assert.Equal(subs.Length, subs.Distinct().Count());
#if DIESIS_V5
        var groups = new Dictionary<uint, NameId[]>();
#endif
        for (int i = 0; i < subs.Length; i++)
        {
            LevelSubNode found = store.Subs[subs[i]];
            Assert.Equal((int)subs[i], found.Id);
            Assert.Equal(Row(seed + i), store.ParamsOf(in found));
#if DIESIS_V5
            // Rows as long as the list have a number, and rows with one number are the same.
            Assert.Equal(Row(seed + i).Length == store.LevelListSpan(list).Length, found.Group != 0);
            if (found.Group != 0 && groups.TryGetValue(found.Group, out NameId[]? row)) Assert.Equal(row, Row(seed + i));
            else if (found.Group != 0) groups.Add(found.Group, Row(seed + i));
#else
            Assert.Equal(Row(seed + i).Length, found.ParamCount);
#endif
            Assert.Equal(list, found.LevelListId);
            Assert.Equal(subs[i], store.InternSub(Row(seed + i), list));
        }
        Assert.True(Field<NameId[][]>(store, "_subParams").Length >= store.Subs.Length);
    }

    [Fact]
    public void A_substitution_names_its_own_parameters_after_growth_reset_and_a_smaller_table()
    {
        var levels = new LevelArena();
        var store = new ValueStore();
        LevelId[] values = [.. Enumerable.Range(1, 5).Select(i => levels.Literal(i))];
        uint list = store.InternLevelList(values);
        // The tables double several times on the way.
        HoldsTheRows(store, list, Enter(store, list, 5_000, 0), 0);
        Assert.True(store.Subs.Length >= 5_000);

        // The same numbers stand for others afterwards, in the arrays that were there before.
        store.ResetSession(1 << 20);
        Assert.Equal(1, store.SubCount);
        Assert.True(store.Subs.Length >= 5_000);
        list = store.InternLevelList(values);
        HoldsTheRows(store, list, Enter(store, list, 700, 40_000), 40_000);

        // And in new, smaller ones.
        HoldsTheRows(store, list, Enter(store, list, 9_000, 100_000), 100_000);
        store.ResetSession(1);
        Assert.Equal(512, store.Subs.Length);
        LevelSubNode none = store.Subs[ValueStore.EmptySub];
        Assert.Empty(store.ParamsOf(in none));
        list = store.InternLevelList(values);
        HoldsTheRows(store, list, Enter(store, list, 1_500, 900_000), 900_000);
    }

    // The table keeps the hash, so rows with one hash are told apart by their parameters alone.
    [Fact]
    public void Rows_of_parameters_with_one_hash_get_a_substitution_each()
    {
        var levels = new LevelArena();
        var store = new ValueStore();
        uint list = store.InternLevelList([levels.Literal(1), levels.Literal(2)]);
        // The hash of two names is ((h ^ a) * c ^ b) * c, so for another a there is a b that gives the same.
        uint start = unchecked((list * 0x9E3779B1u) ^ (2 * 0x85EBCA77u));
        uint After(int name) => unchecked((start ^ (uint)name) * 0xC2B2AE3Du);
        NameId[][] rows = [.. Enumerable.Range(1, 40).Select(a => (A: a, B: 77u ^ After(1) ^ After(a)))
            .Where(r => r.B <= int.MaxValue).Select(r => new[] { new NameId(r.A), new NameId((int)r.B) })];
        Assert.True(rows.Length > 5);
        uint[] subs = [.. rows.Select(row => store.InternSub(row, list))];
        // So they are: each but the first was put behind the ones before it.
        Assert.Equal(rows.Length, subs.Distinct().Count());
        for (int i = 0; i < rows.Length; i++)
        {
            LevelSubNode found = store.Subs[subs[i]];
            Assert.Equal(rows[i], store.ParamsOf(in found));
            Assert.Equal(subs[i], store.InternSub([.. rows[i]], list));
        }
    }

    // A copy of a substitution looks its parameters up in the store it is of.
    [Fact]
    public void Two_stores_give_one_number_to_different_parameters()
    {
        var levels = new LevelArena();
        ValueStore one = new(), two = new();
        uint a = one.InternSub(Row(3), one.InternLevelList([levels.Literal(1)]));
        uint b = two.InternSub(Row(8), two.InternLevelList([levels.Literal(1)]));
        Assert.Equal(a, b);
        LevelSubNode first = one.Subs[a], second = two.Subs[b];
        Assert.Equal(Row(3), one.ParamsOf(in first));
        Assert.Equal(Row(8), two.ParamsOf(in second));
    }

    // A value that goes to another store takes its substitution along under a number of that store.
    [Fact]
    public void A_substitution_copied_to_another_store_keeps_its_parameters_and_levels()
    {
        var levels = new LevelArena();
        ValueStore from = new(), to = new();
        LevelId[] Values(int i) => [levels.Literal(i), levels.Literal(i + 1), levels.Literal(i + 2), levels.Literal(i + 3), levels.Literal(i + 4)];
        for (int i = 0; i < 30; i++) to.InternSub(Row(500 + i), to.InternLevelList(Values(i)));
        MethodInfo copy = typeof(ValueChecker).GetMethod("CopySubBetween", Hidden)!;
        for (int i = 0; i < 20; i++)
        {
            uint sub = from.InternSub(Row(i), from.InternLevelList(Values(i + 3)));
            var copied = (uint)copy.Invoke(null, [from, to, sub])!;
            Assert.NotEqual(sub, copied);
            LevelSubNode found = to.Subs[copied];
            Assert.Equal(Row(i), to.ParamsOf(in found));
            Assert.Equal(Values(i + 3), to.LevelListSpan(found.LevelListId).ToArray());
        }
        Assert.Equal(ValueStore.EmptySub, copy.Invoke(null, [from, to, ValueStore.EmptySub]));
    }

    // The first parameters of a longer list are not the whole list.
    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void A_constant_that_passes_on_its_first_level_parameters_passes_on_just_those(bool useValueChecker)
    {
        var names = new NameTable();
        var arena = new ExprArena(new LevelArena());
        LevelArena levels = arena.Levels;
        var checker = new TypeChecker(new Env(), arena) { UseValueChecker = useValueChecker };
        NameId[] row = [.. "uvwxy".Select(c => names.Str(default, c.ToString()))];
        LevelId[] own = [.. row.Select(n => levels.Param(n))], given = [.. Enumerable.Range(2, 5).Select(i => levels.Literal(i))];
        ExprId type = arena.Sort(levels.Succ(LevelArena.Zero));
        for (int first = 1; first <= 4; first++)
        {
            NameId head = names.Str(default, "head" + first);
            checker.AddDeclaration(ConstantKind.Axiom, head, row[..first], type, null);
            for (int all = first; all <= 5; all++)
            {
                NameId user = names.Str(default, "user" + first + all);
                checker.AddDeclaration(ConstantKind.Definition, user, row[..all], type, arena.Const(head, own.AsSpan(0, first)));
                ExprId used = arena.Const(user, given.AsSpan(0, all));
                Assert.True(checker.IsDefEq(used, arena.Const(head, given.AsSpan(0, first))));
                Assert.False(checker.IsDefEq(used, arena.Const(head, [.. given.Take(first - 1), levels.Literal(9)])));
            }
        }
    }

    // Four parameters and more are looked up by name, the first three lie in the entry itself.
    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void A_constant_with_many_level_parameters_takes_each_from_its_place(bool useValueChecker)
    {
        var names = new NameTable();
        var arena = new ExprArena(new LevelArena());
        var checker = new TypeChecker(new Env(), arena) { UseValueChecker = useValueChecker };
        NameId[] row = [.. "uvwxy".Select(c => names.Str(default, c.ToString()))];
        for (int at = 0; at < row.Length; at++)
        {
            NameId name = names.Str(default, "sort" + at);
            LevelId own = arena.Levels.Param(row[at]);
            checker.AddDeclaration(ConstantKind.Definition, name, row, arena.Sort(arena.Levels.Succ(own)), arena.Sort(own));
            LevelId[] given = [.. Enumerable.Range(0, row.Length).Select(i => arena.Levels.Literal(i + 2))];
            ExprId used = arena.Const(name, given);
            for (int other = 0; other < row.Length; other++)
                Assert.Equal(other == at, checker.IsDefEq(used, arena.Sort(given[other])));
        }
    }

    // ---- a round is confirmed element by element, whatever holds it ----------

    private static IEnumerable<ConstantInfo> OneByOne(IEnumerable<ConstantInfo> round)
    {
        foreach (ConstantInfo c in round) yield return c;
    }

    [Theory]
    [InlineData(0)]
    [InlineData(1)]
    [InlineData(2)]
    public void A_round_is_confirmed_up_to_the_first_that_was_not_scheduled(int held)
    {
        (TypeChecker checker, ConstantInfo[] all) = Registered(6);
        ConstantInfo[] scheduled = [.. checker.ScheduleRest()];
        Assert.Equal(all, scheduled);
        (_, ConstantInfo[] others) = Registered(9_000);

        void Confirm(params ConstantInfo[] round) => checker.ConfirmChecked(
            held == 0 ? new List<ConstantInfo>(round) : held == 1 ? round : (IReadOnlyList<ConstantInfo>)new ReadOnly(round));

        Confirm();
        Assert.Equal(6, checker.UncheckedCount);
        Confirm(all[1], all[4]);
        Assert.Equal(4, checker.UncheckedCount);
        // The ones before it count, it and those after it do not.
        Assert.Throws<InvalidOperationException>(() => Confirm(all[0], all[1], all[2]));
        Assert.Equal(3, checker.UncheckedCount);
        // The same place, but a constant of another checker, and a place this one does not have.
        Assert.Throws<InvalidOperationException>(() => Confirm(others[2]));
        Assert.Throws<InvalidOperationException>(() => Confirm(others[^1]));
        Assert.Equal(3, checker.UncheckedCount);
        Confirm(all[2], all[3], all[5]);
        Assert.Equal(0, checker.UncheckedCount);
    }

    private sealed class ReadOnly(ConstantInfo[] all) : IReadOnlyList<ConstantInfo>
    {
        public ConstantInfo this[int index] => all[index];
        public int Count => all.Length;
        public IEnumerator<ConstantInfo> GetEnumerator() => OneByOne(all).GetEnumerator();
        System.Collections.IEnumerator System.Collections.IEnumerable.GetEnumerator() => GetEnumerator();
    }

    private static (TypeChecker, ConstantInfo[]) Registered(int count)
    {
        var names = new NameTable();
        var arena = new ExprArena(new LevelArena());
        var env = new Env();
        var checker = new TypeChecker(env, arena);
        return (checker, [.. Enumerable.Range(0, count).Select(i => checker.Register(
            ConstantKind.Axiom, names.Str(default, "a" + i), [], arena.Sort(LevelArena.Zero), null))]);
    }

#if DIESIS_V5

    [Fact]
    public void A_list_of_declarations_has_the_places_of_an_array()
    {
        var names = new NameTable();
        var all = new List<ExportedDeclaration>(64);
        for (int i = 0; i < 20; i++)
        {
            NameId outer = names.Str(default, "n" + i % 4), inner = names.Str(outer, "m" + i);
            all.Add(new ExportedAxiom(inner, [], default, false));
        }
        ExportedDeclaration[] array = [.. all];
        RelatedOrder.NamePlaces fromList = RelatedOrder.Places(names, all, names.Count)!, fromArray = RelatedOrder.Places(names, array, names.Count)!;
        foreach (FieldInfo field in typeof(RelatedOrder.NamePlaces).GetFields(Hidden | BindingFlags.Public))
            if (!field.IsStatic) Assert.Equal(field.GetValue(fromArray), field.GetValue(fromList));
        all.Add(new ExportedAxiom(new NameId(names.Count), [], default, false));
        Assert.Null(RelatedOrder.Places(names, all, names.Count));
    }

    // A store may go from one checker to the next. It then asks the one that uses it now.
    [Fact]
    public void A_store_that_changes_hands_reads_the_shapes_of_its_new_checker()
    {
        var arena = new ExprArena(new LevelArena());
        var env = new Env();
        var owner = new TypeChecker(env, arena);
        var held = new ValueStore();
        MethodInfo sync = typeof(ValueChecker).GetMethod("SyncShapeLoaded", Hidden)!;
        for (int hands = 0; hands < 3; hands++)
        {
            // It holds what the one before held, whose shapes these were.
            ValueChecker checker = new(owner, env, arena, arena.Levels, reuseStore: held);
            Assert.NotSame(checker, checker.Shapes);
            for (int entry = 0; entry < 2; entry++)
            {
                sync.Invoke(checker, null);
                Assert.Same(checker, checker.Shapes);
            }
            held = checker.DetachStore();
        }
    }

    // ---- room for the names of wide terms ------------------------------------

    [Fact]
    public void The_first_room_follows_the_table_and_the_next_ones_double()
    {
        const int Block = 1 << 15;
        MethodInfo grow = typeof(ShapeNumbers).GetMethod("GrowWide", Hidden)!;
        foreach ((int places, int first) in new[]
        {
            (2, 4 * Block), (8 * Block, 4 * Block), (8 * Block + 2, 4 * Block), (32 * Block, 4 * Block),
            (64 * Block, 4 * Block), (64 * Block + 15, 4 * Block), (64 * Block + 16, 4 * Block + 1),
            (256 * Block, 16 * Block),
        })
        {
            var wide = new ShapeNumbers.WideNames();
            Assert.Equal(true, grow.Invoke(null, [wide, places]));
            Assert.Equal(first, wide.Entries.Length);
            // Entry zero is like no term.
            Assert.Equal((ulong.MaxValue, ShapeNumbers.Named), (wide.Entries[0].Support, wide.Entries[0].Name));
            for (int i = 1; i < first; i += 997) wide.Entries[i] = new ShapeNumbers.WideName { Support = (ulong)i, Name = (uint)i + 1, Far = (uint)i + 2 };
            wide.Count = first;
            Assert.Equal(true, grow.Invoke(null, [wide, places]));
            Assert.Equal(2 * first, wide.Entries.Length);
            Assert.Equal((ulong.MaxValue, ShapeNumbers.Named), (wide.Entries[0].Support, wide.Entries[0].Name));
            for (int i = 1; i < first; i += 997)
                Assert.Equal(((ulong)i, (uint)i + 1, (uint)i + 2), (wide.Entries[i].Support, wide.Entries[i].Name, wide.Entries[i].Far));
        }
        var closed = new ShapeNumbers.WideNames { Closed = true };
        Assert.Equal(false, grow.Invoke(null, [closed, 64 * Block]));
        Assert.Empty(closed.Entries);
    }

    // ---- copies --------------------------------------------------------------

    // Eight bytes are written where fewer count, so the last places of the room are the ones to look at.
    [Fact]
    public void Arguments_of_an_operation_arrive_wherever_the_room_ends()
    {
        MethodInfo append = typeof(ValueChecker).GetMethod("AppendTeleArgOps", Hidden, [typeof(ulong), typeof(int)])!;
        FieldInfo pool = typeof(ValueChecker).GetField("_teleArgOps", Hidden)!, used = typeof(ValueChecker).GetField("_teleArgOpCount", Hidden)!;
        const ulong Slots = 0x8877665544332211;
        for (int count = 1; count <= 8; count++)
            for (int left = 0; left <= 10; left++)
            {
                var arena = new ExprArena(new LevelArena());
                var env = new Env();
                var checker = new ValueChecker(new TypeChecker(env, arena), env, arena, arena.Levels);
                var before = (byte[])pool.GetValue(checker)!;
                int start = before.Length - left;
                before.AsSpan(0, start).Fill(0xEE);
                used.SetValue(checker, start);
                Assert.Equal((uint)start, append.Invoke(checker, [Slots, count]));
                Assert.Equal((uint)(start + count), append.Invoke(checker, [~Slots, count]));
                Assert.Equal(start + 2 * count, used.GetValue(checker));
                var after = (byte[])pool.GetValue(checker)!;
                Assert.Equal(start + 2 * count <= before.Length, ReferenceEquals(before, after));
                Assert.All(after[..start], b => Assert.Equal(0xEE, b));
                for (int i = 0; i < count; i++)
                {
                    Assert.Equal((byte)(Slots >> (8 * i)), after[start + i]);
                    Assert.Equal((byte)(~Slots >> (8 * i)), after[start + count + i]);
                }
            }
    }

    private delegate void Learn(ExportReader reader, ref byte line, in Node made);

    // The text of the levels is kept without what follows it in the line.
    [Fact]
    public void Levels_are_learned_as_far_as_their_bracket_and_no_further()
    {
        if (!ProcessorParts.ReaderByBlocks) return;
        var learn = typeof(ExportReader).GetMethod("LearnLevels", Hidden)!.CreateDelegate<Learn>();
        FieldInfo kept = typeof(ExportReader).GetField("_levelTexts", Hidden)!;
        for (int before = 0; before <= 125; before++)
            for (int length = 1; length <= 18; length++)
            {
                byte[] line = new byte[128 + 32];
                line.AsSpan().Fill((byte)'9');
                line[before] = (byte)'[';
                int end = before + length;
                line[end] = (byte)']';
                byte[] want = new byte[16];
                bool fits = length <= 16 && end < 128;
                if (fits) line.AsSpan(before + 1, length).CopyTo(want);
                var reader = new ExportReader();
                var made = new Node(ExprKind.Const, BinderInfo.Default, default, 0, 0, 5, 6, 7);
                learn(reader, ref line[0], in made);
                byte[] texts = MemoryMarshal.AsBytes(Texts(kept, reader)).ToArray();
                byte[][] entries = [.. texts.Chunk(32).Where(e => e.Any(b => b != 0))];
                if (!fits) { Assert.Empty(entries); continue; }
                Assert.Equal(want, Assert.Single(entries)[..16]);
            }
    }

    private static Span<Vector256<byte>> Texts(FieldInfo field, ExportReader reader)
    {
        var array = (Array)field.GetValue(reader)!;
        return MemoryMarshal.CreateSpan(ref Unsafe.As<byte, Vector256<byte>>(ref MemoryMarshal.GetArrayDataReference(array)), array.Length);
    }
#endif
}
