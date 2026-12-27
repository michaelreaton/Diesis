// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

#if DIESIS_V5
using System;
using System.Collections.Generic;
using System.Reflection;
using Diesis.Cli;
using Xunit;

namespace Diesis.Tests;

/// <summary>Sessions of workers that last for their share of a large file, in tables that have the room from the start.</summary>
public sealed class Round39Slot304Tests
{
    private const long Plenty = 1L << 40;

    // What the collector says of a container of 16 GB: three quarters to reserve, nine tenths to use.
    private const long InContainer = 12_884_901_888, ScarceInContainer = 15_461_882_265;

    // A machine of 16 GB outside a container may reserve all it has.
    private const long OfMachine = 16_600_000_000, ScarceOnMachine = 14_940_000_000;

    [Theory]
    [InlineData(113_000_000, 8, Plenty, Plenty, 0, TypeChecker.MostValueRoom)]
    [InlineData(2_000_000_000, 2, Plenty, Plenty, 0, TypeChecker.MostValueRoom)]
    [InlineData(33_554_448, 8, Plenty, Plenty, 0, 1 << 22)]
    [InlineData(33_554_447, 8, Plenty, Plenty, 0, 1 << 21)]
    [InlineData(16_777_232, 8, Plenty, Plenty, 0, 1 << 21)]
    [InlineData(16_777_231, 8, Plenty, Plenty, 0, 0)]
    [InlineData(6_958_569, 8, Plenty, Plenty, 0, 0)]
    [InlineData(0, 8, Plenty, Plenty, 0, 0)]
    [InlineData(1, 1024, Plenty, Plenty, 0, 0)]
    // All of Mathlib in a container of 16 GB: what is reserved decides.
    [InlineData(113_000_000, 8, InContainer, ScarceInContainer, 4_750_000_000, 1 << 22)]
    [InlineData(113_000_000, 8, InContainer, ScarceInContainer, 6_453_063_680, 1 << 22)]
    [InlineData(113_000_000, 8, InContainer, ScarceInContainer, 6_453_063_681, 1 << 21)]
    [InlineData(113_000_000, 8, InContainer, ScarceInContainer, 8_466_329_600, 1 << 21)]
    [InlineData(113_000_000, 8, InContainer, ScarceInContainer, 8_466_329_601, 0)]
    // On a machine of that size: what is filled decides.
    [InlineData(113_000_000, 8, OfMachine, ScarceOnMachine, 7_561_665_664, 1 << 22)]
    [InlineData(113_000_000, 8, OfMachine, ScarceOnMachine, 7_561_665_665, 1 << 21)]
    [InlineData(113_000_000, 8, OfMachine, ScarceOnMachine, 9_205_832_832, 1 << 21)]
    [InlineData(113_000_000, 8, OfMachine, ScarceOnMachine, 9_205_832_833, 0)]
    // Fewer terms fill less of the same room.
    [InlineData(40_000_000, 8, OfMachine, ScarceOnMachine, 8_968_400_000, 1 << 22)]
    [InlineData(40_000_000, 8, OfMachine, ScarceOnMachine, 8_968_400_001, 1 << 21)]
    [InlineData(113_000_000, 8, OfMachine, ScarceOnMachine, OfMachine, 0)]
    [InlineData(113_000_000, 8, 0, 0, 0, 0)]
    [InlineData(113_000_000, 8, Plenty, 0, 0, 0)]
    [InlineData(113_000_000, 8, 0, Plenty, 0, 0)]
    [InlineData(113_000_000, 8, -1, -1, 0, 0)]
    public void The_room_follows_the_file_the_workers_and_the_memory(
        long terms, int jobs, long limit, long scarce, long used, int expected)
    {
        int room = CheckExport.LongSessionRoom(terms, jobs, limit, scarce, used);
        Assert.Equal(expected, room);
        if (room == 0) return;
        // The session ends before the table of values has to grow, and is longer than the default.
        int budget = checked(7 * room) / 8;
        Assert.True(budget < room);
        Assert.True(checked(7 * room) > TypeChecker.DefaultForkRunTerms);
    }

    [Theory]
    [InlineData("MemTotal:       16000000 kB\nMemFree:          100000 kB\nMemAvailable:   12000000 kB\nBuffers:  7 kB\n", 12_288_000_000)]
    [InlineData("MemTotal: 1 kB\nMemAvailable:0 kB", 0)]
    [InlineData("MemTotal:       16000000 kB\nMemFree:          100000 kB\n", -1)]
    [InlineData("MemTotal: 1 kB\nMemAvailable:   12000000", -1)]
    [InlineData("MemTotal: 1 kB\nMemAvailable:   \nBuffers:  7 kB\n", -1)]
    [InlineData("MemTotal: 1 kB\nMemAvailable:   -5 kB\n", -1)]
    [InlineData("MemTotal: 1 kB\nMemAvailable:   9223372036854775807 kB\n", -1)]
    [InlineData("", -1)]
    public void What_the_machine_has_left_is_read_or_refused(string text, long expected)
    {
        Assert.Equal(expected >= 0, ResourceGuard.TryParseMemAvailable(text, out long bytes));
        Assert.Equal(Math.Max(expected, 0), bytes);
    }

    [Fact]
    public void The_machine_says_what_it_has_left()
    {
        Assert.Equal(OperatingSystem.IsLinux(), ResourceGuard.TryReadMachineAvailableBytes(out long bytes));
        Assert.Equal(OperatingSystem.IsLinux(), bytes > 0);
    }

    [Fact]
    public void A_longer_session_does_not_change_which_declarations_lie_together()
    {
        long usual = CheckExport.RelatedChunkTerms(TypeChecker.DefaultForkRunTerms);
        Assert.Equal(TypeChecker.DefaultForkRunTerms * 7L / 32, usual);
        Assert.Equal(usual, CheckExport.RelatedChunkTerms(7 << 23));
        Assert.Equal(usual, CheckExport.RelatedChunkTerms(int.MaxValue));
        Assert.Equal(32_000 * 7L / 32, CheckExport.RelatedChunkTerms(32_000));
        Assert.Equal(0, CheckExport.RelatedChunkTerms(0));
    }

    [Theory]
    [InlineData(65_536, 917_504, 0, 1 << 20)]
    [InlineData(65_536, 917_504, 1 << 20, 1 << 20)]
    [InlineData(65_536, 917_504, 1 << 21, 1 << 21)]
    [InlineData(65_536, 917_504, (1 << 20) + 1, 1 << 21)]
    [InlineData(2_048, 917_504, 1 << 21, 2_048)]
    public void A_store_has_the_room_it_was_given(int capacity, int sessionValues, int valueRoom, int expected)
        => Assert.Equal(expected, new ValueStore(capacity, sessionValues: sessionValues, valueRoom: valueRoom).Nodes.Length);

    /// <summary>The rule for the room counts on this: a table that is made larger has to be counted.</summary>
    [Fact]
    public void A_store_reserves_what_the_rule_counts_for_a_value()
    {
        const int Room = 1 << 21;
        long bytes = 0;
        var store = new ValueStore(65_536, sessionValues: 917_504, valueRoom: Room);
        foreach (Array table in ArraysOf(store)) bytes += SizeOf(table);
        Assert.InRange(bytes, (TypeChecker.BytesReservedForValue - 10L) * Room, (long)TypeChecker.BytesReservedForValue * Room);
        foreach (string name in new[] { "LevelPool", "LevelListStart", "LevelListLen", "Subs", "_lvlListSlots", "_subSlots", "_subParams" })
        {
            var table = (Array)typeof(ValueStore).GetField(name, BindingFlags.Instance | BindingFlags.NonPublic | BindingFlags.Public)!.GetValue(store)!;
            bytes += name == "_subParams" ? table.LongLength * IntPtr.Size : SizeOf(table);
        }
        Assert.True(bytes <= (long)TypeChecker.BytesReservedForValue * Room);
    }

    private static long SizeOf(Array table)
        => table.LongLength * System.Runtime.InteropServices.Marshal.SizeOf(table.GetType().GetElementType()!);

    [Theory]
    [InlineData(0)]
    [InlineData(1_000)]
    [InlineData((4 << 20) / sizeof(uint) - 1)]
    [InlineData((4 << 20) / sizeof(uint))]
    [InlineData(5_000_001)]
    public void Asking_for_large_pages_changes_nothing_in_an_array(int length)
    {
        uint[] array = LargePages.NewArray<uint>(length), neighbour = LargePages.NewArray<uint>(length);
        for (int i = 0; i < length; i += 997) (array[i], neighbour[i]) = ((uint)i + 1, (uint)i + 7);
        LargePages.Advise(array);
        for (int i = 0; i < length; i++)
        {
            Assert.Equal(i % 997 == 0 ? (uint)i + 1 : 0, array[i]);
            Assert.Equal(i % 997 == 0 ? (uint)i + 7 : 0, neighbour[i]);
        }
        Array.Fill(array, 9u);
        GC.Collect(2, GCCollectionMode.Forced, blocking: true, compacting: true);
        Assert.True(Array.TrueForAll(array, v => v == 9u));
    }

    private static readonly string[] Tables =
        ["_valSlots", "_envFrameSlots", "_constPolySlots", "_canonLocalSlots", "_pushSlots", "_captures", "_graphIndex"];

    private static List<Array> ArraysOf(ValueStore s)
    {
        var all = new List<Array> { s.NodeUnits, s.SpinePool, s.EnvUnits, s.EnvPool, s.ClosureUnits };
        foreach (string name in Tables)
            all.Add((Array)typeof(ValueStore).GetField(name, BindingFlags.Instance | BindingFlags.NonPublic)!.GetValue(s)!);
        return all;
    }

    // Makes values of many kinds and returns every id, in order.
    private static List<uint> Fill(ValueStore s, LevelArena levels, int count)
    {
        uint list = s.InternLevelList([levels.Succ(LevelArena.Zero)]);
        var ids = new List<uint>(count * 4);
        uint env = ValueStore.EmptyEnv;
        uint type = s.MkSort(LevelArena.Zero);
        uint function = s.GetOrCreateCanonicalLocal(uint.MaxValue, type);
        for (int i = 0; i < count; i++)
        {
            uint head = i % 8 == 0 ? s.MkConst(new NameId(i + 1), list) : s.MkNatSmall((ulong)i + 1_000);
            uint local = i % 16 == 0 ? s.GetOrCreateCanonicalLocal((uint)i, type) : s.MkNatSmall((ulong)i + 5_000_000);
            env = i % 4 == 0 ? s.EnvPush(i % 64 == 0 ? ValueStore.EmptyEnv : env, local) : env;
            // Many bindings of one parent, and applications of several lengths, fill the other tables.
            if (i % 8 == 1) ids.Add(s.EnvPush(ValueStore.EmptyEnv, head));
            if (i % 4 == 2) ids.Add(s.MkApp(function, [head, local, head, local, head, local, head, local, head]));
            ids.Add(head);
            ids.Add(local);
            ids.Add(env);
        }
        return ids;
    }

    /// <summary>
    /// A store with room gives every value the id that one gives which starts small and grows, moves
    /// no table on the way, and knows nothing of it in the next session.
    /// </summary>
    [Fact]
    public void Room_moves_no_table_and_changes_no_value()
    {
        const int Room = 1 << 21, Count = 780_000;
        var roomy = new ValueStore(65_536, sessionValues: 917_504, valueRoom: Room);
        var growing = new ValueStore(65_536);
        var levels = new LevelArena();
        List<Array> before = ArraysOf(roomy), small = ArraysOf(growing);

        List<uint> a = Fill(roomy, levels, Count), b = Fill(growing, levels, Count);
        Assert.Equal(b, a);
        Assert.InRange(roomy.ValueCount, 1 << 20, Room * 7 / 8);
        List<Array> after = ArraysOf(roomy);
        for (int i = 0; i < before.Count; i++) Assert.Same(before[i], after[i]);
        Assert.NotSame(small[0], growing.NodeUnits);

        // Everything is found again, and nothing is made twice.
        int values = roomy.ValueCount;
        Assert.Equal(a, Fill(roomy, levels, Count));
        Assert.Equal(values, roomy.ValueCount);

        // The next session begins with nothing, in the same tables.
        roomy.ResetSession(Room * 7 / 8);
        Assert.Equal(1, roomy.ValueCount);
        after = ArraysOf(roomy);
        for (int i = 0; i < before.Count; i++) Assert.Same(before[i], after[i]);
        var fresh = new ValueStore(65_536);
        Assert.Equal(Fill(fresh, levels, 5_000), Fill(roomy, levels, 5_000));
    }

    // The operating system may give back some or all of the pages, or none.
    // Check both ordinary reuse and reuse after writing a nonzero pattern to
    // all the places the old session had to let go.
    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void A_new_session_uses_no_old_contents_of_the_six_pools(bool overwrite)
    {
        const int Room = 1 << 20;
        var s = new ValueStore(65_536, sessionValues: 131_072, valueRoom: Room);
        var levels = new LevelArena();
        LevelId u = levels.Succ(LevelArena.Zero);
        uint list = s.InternLevelList([u]);
        var captures = (uint[])typeof(ValueStore).GetField("_captures", BindingFlags.Instance | BindingFlags.NonPublic)!.GetValue(s)!;
        Array[] pools = [s.NodeUnits, s.EnvUnits, s.ClosureUnits, s.SpinePool, s.EnvPool, captures];

        void Run(uint first)
        {
            uint f = s.MkConst(new NameId(7), list);
            for (uint i = 0; i < 4_096; i++)
            {
                uint x = s.MkNatSmall(first + i);
                uint y = s.MkNatSmall(first + i + 1);
                uint app = s.MkApp2(f, x, y);
                uint frame = s.EnvFrame([x, y, app]);
                uint env = s.EnvPush(frame, f);
                int id = s.FindOrAddCaptured(i + 1, env, 0b1110, create: true);
                Assert.Equal((int)(i + 1) * Closures.Step, id);
                Assert.Equal(id, s.FindOrAddCaptured(i + 1, env, 0b1110, create: false));
                Assert.Equal(0u, s.Graph[id].Value);
                Assert.Equal(0u, s.Graph[id].CheckedType);
                s.Graph[id].Value = app;
                s.Graph[id].CheckedType = f;
                Assert.Equal(first + i, s.Nodes[x].A);
                Assert.Equal(f, s.Nodes[app].A);
                Assert.Equal(2u, s.Nodes[app].C);
                Assert.Equal(x, s.SpinePool[s.Nodes[app].B]);
                Assert.Equal(y, s.SpinePool[s.Nodes[app].B + 1]);
                Assert.Equal(f, s.EnvLookup(env, 0));
                Assert.Equal(x, s.EnvLookup(env, 1));
                Assert.Equal(y, s.EnvLookup(env, 2));
                Assert.Equal(app, s.EnvLookup(env, 3));
            }
        }

        Run(10_000);
        s.ResetSession(Room, keepLevels: true);
        Assert.Same(pools[0], s.NodeUnits);
        Assert.Same(pools[1], s.EnvUnits);
        Assert.Same(pools[2], s.ClosureUnits);
        Assert.Same(pools[3], s.SpinePool);
        Assert.Same(pools[4], s.EnvPool);
        Assert.Same(pools[5], typeof(ValueStore).GetField("_captures", BindingFlags.Instance | BindingFlags.NonPublic)!.GetValue(s));
        Assert.Equal((1, 1, 0), (s.ValueCount, s.EnvCount, s.GraphCount));
        Assert.Equal(ValKind.Dummy, s.Nodes[0].Kind);
        Assert.Equal(EnvNode.FrameBit, s.Envs[0].Meta);
        Assert.Equal(u, Assert.Single(s.LevelListSpan(list).ToArray()));
        if (overwrite)
        {
            s.NodeUnits.AsSpan(ValNodes.Step).Fill(ulong.MaxValue);
            s.EnvUnits.AsSpan(EnvNodes.Step).Fill(ulong.MaxValue);
            s.ClosureUnits.AsSpan(Closures.Step).Fill(ulong.MaxValue);
            s.SpinePool.AsSpan().Fill(uint.MaxValue);
            s.EnvPool.AsSpan().Fill(uint.MaxValue);
            captures.AsSpan().Fill(uint.MaxValue);
        }
        Run(20_000);
    }

    [Fact]
    public void A_store_whose_room_is_not_enough_grows()
    {
        const int Room = 1 << 21;
        var store = new ValueStore(65_536, sessionValues: 917_504, valueRoom: Room);
        for (ulong i = 0; i < Room + 10; i++) store.MkNatSmall(i + 100);
        Assert.True(store.Nodes.Length > Room);
        int values = store.ValueCount;
        for (ulong i = 0; i < Room + 10; i += 1_001) Assert.Equal(i + 100, store.Nodes[store.MkNatSmall(i + 100)].A);
        Assert.Equal(values, store.ValueCount);
    }

    private sealed class LargeFile
    {
        public readonly NameTable Names = new();
        public readonly LevelArena Levels = new();
        public readonly ExprArena Arena;
        public readonly Env Env = new();
        public readonly TypeChecker Tc;
        public readonly ConstantInfo[] Good;
        public readonly ConstantInfo Bad;

        public LargeFile(bool large)
        {
            Arena = new ExprArena(Levels);
            Tc = new TypeChecker(Env, Arena) { MotiveUniverse = Names.FromParts("u"), UseValueChecker = true, ForkRunTerms = 7 << 21, ValueRoom = 1 << 21 };
            if (large)
            {
                Arena.BeginBulkLoad();
                ExprId e = C("a");
                while (Arena.Count < 1_400_000) e = Arena.App(C("id"), e);
                Arena.EndBulkLoad();
                Assert.True(Arena.CompactLoadedBlocks());
            }
            NameId x = Names.FromParts("x");
            ConstantInfo t = Tc.Register(ConstantKind.Axiom, Names.FromParts("T"), [], Arena.Sort(Levels.Literal(1)), null);
            ConstantInfo a = Tc.Register(ConstantKind.Axiom, Names.FromParts("a"), [], C("T"), null);
            ConstantInfo id = Tc.Register(ConstantKind.Definition, Names.FromParts("id"), [],
                Arena.Forall(x, C("T"), C("T")), Arena.Lam(x, C("T"), Arena.BVar(0)));
            ConstantInfo use = Tc.Register(ConstantKind.Definition, Names.FromParts("use"), [], C("T"), Arena.App(C("id"), Arena.App(C("id"), C("a"))));
            Bad = Tc.Register(ConstantKind.Definition, Names.FromParts("bad"), [], C("T"), C("id"));
            Good = [t, a, id, use];
            Tc.ScheduleRest();
        }

        private ExprId C(string s) => Arena.Const(Names.FromParts(s), ReadOnlySpan<LevelId>.Empty);

        public TypeChecker Fork()
        {
            if (!Arena.IsFrozen) Arena.Freeze();
            if (!Env.IsFrozen) Env.Freeze();
            return Tc.Fork(Arena.Fork(Levels.Fork()));
        }

        // As the driver does between two rounds: the fork of the last one gives up its storage.
        public TypeChecker NextRound(ref LevelArena? levels, ref ExprArena? arena, TypeChecker? spent)
        {
            if (spent is not null) { Env.Thaw(); Arena.Thaw(); }
            Arena.Freeze();
            Env.Freeze();
            levels = Levels.ForkReusable(levels);
            arena = Arena.Fork(levels, arena);
            return Tc.Fork(arena, spent: spent);
        }

        public void AcceptsAndRefuses(TypeChecker fork)
        {
            foreach (ConstantInfo c in Good) fork.CheckRegistered(c);
            Assert.Throws<TypeCheckException>(() => fork.CheckRegistered(Bad));
            foreach (ConstantInfo c in Good) fork.CheckRegistered(c);
            Assert.Throws<TypeCheckException>(() => fork.CheckRegistered(Bad));
        }
    }

    private static ValueChecker StoreOf(TypeChecker fork)
        => fork.ValueCheckerForTesting!;

    [Theory]
    [InlineData(false, 2_048)]
    [InlineData(true, 1 << 21)]
    public void Only_a_fork_of_a_large_file_takes_the_room(bool large, int expected)
    {
        var k = new LargeFile(large);
        TypeChecker fork = k.Fork();
        k.AcceptsAndRefuses(fork);
        Assert.Equal(expected, StoreOf(fork).Nodes.Length);
        Assert.Equal((7 << 21) / 8, fork.ValueSessionBudget);
        k.Env.Thaw();
        k.Arena.Thaw();
    }

    [Fact]
    public void A_worker_that_can_not_have_the_room_goes_on_with_the_usual_session()
    {
        var k = new LargeFile(large: true);
        var asked = new List<int>();
        k.Tc.MakingRoomForTesting = room => { asked.Add(room); throw new InsufficientMemoryException(); };
        TypeChecker fork = k.Fork();
        k.AcceptsAndRefuses(fork);
        Assert.Equal([1 << 21], asked);
        Assert.Equal(1 << 20, StoreOf(fork).Nodes.Length);
        Assert.Equal(TypeChecker.DefaultForkRunTerms, fork.ForkRunTerms);
        Assert.Equal(TypeChecker.DefaultForkRunTerms / 8, fork.ValueSessionBudget);

        // Another failure is not taken for that one.
        k.Tc.MakingRoomForTesting = _ => throw new InvalidOperationException("other");
        Assert.Throws<InvalidOperationException>(() => k.Fork().CheckRegistered(k.Good[0]));
        k.Env.Thaw();
        k.Arena.Thaw();
    }

    [Fact]
    public void Short_rounds_have_small_tables_and_the_last_begins_with_the_room()
    {
        var k = new LargeFile(large: true);
        var asked = new List<int>();
        k.Tc.MakingRoomForTesting = asked.Add;
        k.Tc.ShortRounds = true;
        LevelArena? levels = null;
        ExprArena? arena = null;
        TypeChecker first = k.NextRound(ref levels, ref arena, null);
        k.AcceptsAndRefuses(first);
        ValueStore small = StoreOf(first);
        Assert.Equal(2_048, small.Nodes.Length);

        // The next short round goes on in the same tables.
        TypeChecker second = k.NextRound(ref levels, ref arena, first);
        k.AcceptsAndRefuses(second);
        Assert.Same(small, StoreOf(second));
        Assert.Empty(asked);

        // The last round does not take them over, and what they knew is found again.
        k.Tc.ShortRounds = false;
        TypeChecker last = k.NextRound(ref levels, ref arena, second);
        k.AcceptsAndRefuses(last);
        Assert.Equal([1 << 21], asked);
        Assert.NotSame(small, StoreOf(last));
        Assert.Equal(1 << 21, StoreOf(last).Nodes.Length);
        Assert.Throws<InvalidOperationException>(() => second.CheckRegistered(k.Good[0]));

        // And the other way round, which the driver does not do.
        k.Tc.ShortRounds = true;
        TypeChecker again = k.NextRound(ref levels, ref arena, last);
        k.AcceptsAndRefuses(again);
        Assert.Equal(2_048, StoreOf(again).Nodes.Length);
        k.Env.Thaw();
        k.Arena.Thaw();
    }
}
#endif
