// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Reflection;
using System.Runtime.CompilerServices;
using System.Runtime.InteropServices;
using Xunit;
using static Diesis.Tests.TermArrays;

namespace Diesis.Tests;

/// <summary>Memory given back without a collection, and what must stay readable meanwhile.</summary>
public sealed class MemoryReleaseTests
{
    // Elements in an array well above the size that is given back.
    private const int Large = 1 << 22;

    private static uint[] Numbered(int length)
    {
        var array = new uint[length];
        for (int i = 0; i < length; i++) array[i] = (uint)i + 1;
        return array;
    }

    [Theory]
    [InlineData(0, Large)]
    [InlineData(12_345, 1_500_001)]
    [InlineData(Large - 1_200_000, 1_200_000)]
    [InlineData(3, 1_000)]
    public void Giving_back_a_range_leaves_every_element_outside_it(int start, int length)
    {
        uint[] array = Numbered(Large);
        LargePages.DiscardRange(array, start, length);
        for (int i = 0; i < array.Length; i++)
        {
            if (i >= start && i < start + length)
                Assert.True(array[i] == 0 || array[i] == (uint)i + 1);
            else
                Assert.Equal((uint)i + 1, array[i]);
        }

        // Still an ordinary array: writable everywhere, and safe for the collector to move.
        Array.Fill(array, 9u);
        GC.Collect(2, GCCollectionMode.Forced, blocking: true, compacting: true);
        Assert.True(Array.TrueForAll(array, v => v == 9u));
    }

    [Theory]
    [InlineData(-1, 10)]
    [InlineData(0, -1)]
    [InlineData(1, Large)]
    [InlineData(int.MaxValue, int.MaxValue)]
    public void A_range_outside_the_array_is_refused_and_changes_nothing(int start, int length)
    {
        uint[] array = Numbered(Large);
        Assert.Throws<ArgumentOutOfRangeException>(() => LargePages.DiscardRange(array, start, length));
        for (int i = 0; i < array.Length; i++) Assert.Equal((uint)i + 1, array[i]);
    }

    [Theory]
    [InlineData(0, 0)]
    [InlineData(77, 1_000)]
    [InlineData(0, (8 << 20) + 5)]
    [InlineData(4_099, (9 << 20) + 1)]
    public void Moving_copies_every_element_and_touches_nothing_else_in_the_target(int at, int length)
    {
        uint[] source = Numbered(length);
        var target = new uint[at + length + 3];
        Array.Fill(target, 7u);
        LargePages.Move(source, target, at, length);
        for (int i = 0; i < at; i++) Assert.Equal(7u, target[i]);
        for (int i = 0; i < length; i++) Assert.Equal((uint)i + 1, target[at + i]);
        for (int i = at + length; i < target.Length; i++) Assert.Equal(7u, target[i]);
    }

    [Fact]
    public void A_move_checks_both_ranges_before_releasing_any_pages()
    {
        uint[] source = Numbered((8 << 20) + 1);
        var target = new uint[source.Length];
        Assert.Throws<ArgumentException>(() => LargePages.Move(source, source, 1, 1));
        Assert.Throws<ArgumentOutOfRangeException>(() => LargePages.Move(source, target, 0, -1));
        Assert.Throws<ArgumentOutOfRangeException>(() => LargePages.Move(source, target, -1, 1));
        Assert.Throws<ArgumentOutOfRangeException>(() => LargePages.Move(source, target, int.MaxValue, 1));
        Assert.Throws<ArgumentOutOfRangeException>(() => LargePages.Move(source, target, 1, source.Length));
        Assert.Throws<ArgumentOutOfRangeException>(() => LargePages.Move(source, target, 0, source.Length + 1));
        Assert.True(Array.TrueForAll(target, v => v == 0));
        for (int i = 0; i < source.Length; i++) Assert.Equal((uint)i + 1, source[i]);
    }

    [Fact]
    public void A_replaced_array_is_intact_until_it_is_released()
    {
        var retired = new RetiredArrays();
        uint[] large = Numbered(Large);
        uint[] small = Numbered(100);
        retired.Add(large);
        retired.Add(small);
        Assert.Equal(1, retired.Count);
        for (int i = 0; i < large.Length; i++) Assert.Equal((uint)i + 1, large[i]);
        retired.Release();
        retired.Release();
        Assert.Equal(0, retired.Count);
        for (int i = 0; i < small.Length; i++) Assert.Equal((uint)i + 1, small[i]);
    }

#if DIESIS_V5
    /// <summary>
    /// An application is evaluated from a span over the spine pool, and evaluating it can grow
    /// the pool. Giving the old pool back as it is replaced would turn the arguments not yet
    /// read into value zero, and a wrong argument is a wrong answer.
    /// </summary>
    [Fact]
    public void A_span_taken_before_the_pools_grow_reads_the_same_values_until_the_declaration_ends()
    {
        var store = new ValueStore(initialCapacity: 65_536);
        uint head = store.MkConstMono(new NameId(1));
        while (store.SpinePool.Length * sizeof(uint) < LargePages.MinDiscardBytes
            || store.Nodes.Length * Unsafe.SizeOf<ValNode>() < LargePages.MinDiscardBytes
            || store.SpinePoolCount < store.SpinePool.Length * 3 / 4)
            store.MkApp(head, [store.MkNatSmall((ulong)store.ValueCount), head]);
        uint[] before = store.SpinePool;
        ReadOnlySpan<uint> held = before.AsSpan(0, store.SpinePoolCount);
        uint[] copy = held.ToArray();
        Array unitsBefore = store.NodeUnits;
        ValNodes nodesBefore = store.Nodes;
        const int fourth = 3 * ValNodes.Step;
        ValNode third = nodesBefore[fourth];

        while (ReferenceEquals(before, store.SpinePool) || ReferenceEquals(unitsBefore, store.NodeUnits))
            store.MkApp(head, [store.MkNatSmall((ulong)store.ValueCount + 1_000_000), head]);
        Assert.True(held.SequenceEqual(copy));
        Assert.Equal(third.A, nodesBefore[fourth].A);
        Assert.Equal(third.Meta, nodesBefore[fourth].Meta);

        store.ReleaseRetired();
        Assert.True(store.SpinePool.AsSpan(0, copy.Length).SequenceEqual(copy));
        Assert.Equal(third.A, store.Nodes[fourth].A);
        uint again = store.MkNatSmall(5_000_000);
        Assert.Equal(again, store.MkNatSmall(5_000_000));
    }

    [Fact]
    public void A_session_after_a_large_one_starts_empty_and_interns_exactly()
    {
        var store = new ValueStore(initialCapacity: 65_536);
        for (int session = 0; session < 3; session++)
        {
            uint head = store.MkConstMono(new NameId(session + 1));
            uint env = ValueStore.EmptyEnv;
            const int count = 1_200_000;
            uint first = 0, last = 0;
            for (int i = 0; i < count; i++)
            {
                last = store.MkNatSmall((ulong)i + 1_000_000UL * (ulong)(session + 1));
                if (i == 0) first = last;
                if (i % 16 == 0)
                {
                    env = store.EnvPush(env, last);
                    Assert.Equal(last, store.EnvLookup(env, 0));
                }
            }
            Assert.NotEqual(first, last);
            Assert.Equal(first, store.MkNatSmall(1_000_000UL * (ulong)(session + 1)));
            uint app = store.MkApp(head, [first, last]);
            Assert.Equal(app, store.MkApp(head, [first, last]));
            Assert.NotEqual(app, store.MkApp(head, [last, first]));
            Assert.True(store.ValueCount > count);

            store.ResetSession(maxRetainedValues: 1 << 21, compactNow: false);
            Assert.Equal(1, store.ValueCount);
            Assert.Equal(0, store.SpinePoolCount);

            // Negative: nothing of the session before is found.
            int fresh = store.NextValue;
            uint value = store.MkNatSmall(1_000_000UL * (ulong)(session + 1));
            Assert.Equal((uint)fresh, value);
        }
    }

    /// <summary>
    /// A fixed-arity application makes room for itself and is then looked up again. Neither
    /// the replaced pools nor the replaced table may change an id, before or after release.
    /// </summary>
    [Fact]
    public void Applications_that_make_room_keep_their_ids_across_release()
    {
        var store = new ValueStore(initialCapacity: 65_536);
        uint head = store.MkConstMono(new NameId(1));
        var ids = new uint[400_000];
        uint Make(int i)
        {
            Span<uint> args = stackalloc uint[8];
            args.Fill(head);
            args[0] = store.MkNatSmall((ulong)i);
            return store.ConstantApplication(head, args[..(i % 8 + 1)]);
        }

        Array first = store.NodeUnits;
        for (int i = 0; i < ids.Length; i++)
        {
            ids[i] = Make(i);
            if (i % 50_000 == 0) store.ReleaseRetired();
        }
        Assert.NotSame(first, store.NodeUnits);
        int count = store.ValueCount;
        for (int round = 0; round < 2; round++)
        {
            for (int i = 0; i < ids.Length; i++) Assert.Equal(ids[i], Make(i));
            Assert.Equal(count, store.ValueCount);
            store.ReleaseRetired();
        }
    }

    /// <summary>
    /// An environment plan names compiled code by position. The code moves to a larger array
    /// as more is compiled, and the old array may be given back between declarations. Wiping
    /// it there is the most a release can do, whatever size release starts at.
    /// </summary>
    [Fact]
    public void Environment_plans_survive_the_growth_and_release_of_compiled_code()
    {
        const BindingFlags Hidden = BindingFlags.Instance | BindingFlags.NonPublic;
        var names = new NameTable();
        var levels = new LevelArena();
        var arena = new ExprArena(levels);
        var env = new Env();
        var tc = new TypeChecker(env, arena) { UseValueChecker = true };
        var checker = new ValueChecker(tc, env, arena, levels);
        new CheckerMember("_burnLimit").SetValue(checker, long.MaxValue);
        var eval = typeof(ValueChecker).GetMethod("Eval", Hidden, [typeof(ExprId), typeof(uint), typeof(uint)])!
            .CreateDelegate<Func<ExprId, uint, uint, uint>>(checker);
        FieldInfo[] code =
        [
            typeof(ValueChecker).GetField("_telePlans", Hidden)!,
            typeof(ValueChecker).GetField("_teleOps", Hidden)!,
            typeof(ValueChecker).GetField("_teleArgOps", Hidden)!,
        ];
        ValueStore store = checker.StoreForTesting;

        const int roots = 20_000, width = 3;
        var exprs = new ExprId[roots];
        var heads = new uint[roots];
        var inner = new ExprId[width];
        var inners = new uint[width];
        for (int j = 0; j < width; j++)
        {
            NameId name = names.FromParts("g" + j.ToString(System.Globalization.CultureInfo.InvariantCulture));
            inner[j] = arena.App(arena.Const(name, []), arena.BVar(1));
            inners[j] = store.MkConstMono(name);
        }
        for (int i = 0; i < roots; i++)
        {
            NameId name = names.FromParts("f" + i.ToString(System.Globalization.CultureInfo.InvariantCulture));
            ExprId root = arena.Const(name, []);
            foreach (ExprId arg in inner) root = arena.App(root, arg);
            exprs[i] = arena.App(root, arena.BVar(0));
            heads[i] = store.MkConstMono(name);
        }

        var moved = new int[code.Length];
        for (int round = 0; round < 14; round++)
        {
            Array[] before = Array.ConvertAll(code, f => (Array)f.GetValue(checker)!);
            uint a = store.MkNatSmall((ulong)round), b = store.MkNatSmall((ulong)round + 1_000);
            uint bindings = store.EnvPush(store.EnvPush(ValueStore.EmptyEnv, b), a);
            var args = new uint[width + 1];
            for (int j = 0; j < width; j++) args[j] = store.MkApp(inners[j], [b]);
            args[width] = a;
            for (int i = 0; i < roots; i++)
                Assert.Equal(store.MkApp(heads[i], args), eval(exprs[i], bindings, ValueStore.EmptySub));
            for (int c = 0; c < code.Length; c++)
            {
                if (ReferenceEquals(before[c], code[c].GetValue(checker))) continue;
                Array.Clear(before[c]);
                moved[c]++;
            }
            store.ReleaseRetired();
        }
        Assert.True(checker.CompiledPlanCountForTesting >= roots);
        Assert.True(moved[0] > 0 && moved[1] > 0, string.Join(" ", moved));
    }

    [Fact]
    public void An_abandoned_store_never_shares_memory_with_a_new_one()
    {
        var old = new ValueStore(initialCapacity: 65_536);
        for (int i = 0; i < 100_000; i++) old.MkNatSmall((ulong)i + 10_000);
        old.Abandon();
        var store = new ValueStore(initialCapacity: 65_536);
        uint a = store.MkNatSmall(10_000), b = store.MkNatSmall(10_001);
        Assert.NotEqual(a, b);
        old.Abandon();
        Assert.Equal(a, store.MkNatSmall(10_000));
        Assert.Equal(b, store.MkNatSmall(10_001));
    }

    // The second store has the room of a long session from the start, also for its levels.
    [Theory]
    [InlineData(0)]
    [InlineData(1 << 21)]
    public void An_abandoned_store_gives_back_every_large_table(int valueRoom)
    {
        // Elsewhere nothing is given back before a collection.
        if (!OperatingSystem.IsLinux()) return;
        var store = new ValueStore(initialCapacity: 65_536, valueRoom: valueRoom);
        MethodInfo size = typeof(MemoryReleaseTests).GetMethod(nameof(Size), BindingFlags.Static | BindingFlags.NonPublic)!;
        var tables = new Dictionary<string, (Array Table, int Bytes)>();
        foreach (FieldInfo field in typeof(ValueStore).GetFields(BindingFlags.Instance | BindingFlags.NonPublic | BindingFlags.Public))
        {
            if (field.GetValue(store) is not Array table) continue;
            int bytes = (int)size.MakeGenericMethod(table.GetType().GetElementType()!).Invoke(null, [table])!;
            if (bytes < LargePages.MinDeadBytes) continue;
            tables.Add(field.Name, (table, bytes));
            Content(table, bytes).Fill(0xFF);
        }
        Assert.Contains("_listPicks", tables);
        Assert.Contains("NodeUnits", tables);

        store.Abandon();
        // All but the first and the last page, which it may share with other objects.
        var kept = new List<string>();
        foreach ((string name, (Array table, int bytes)) in tables)
            if (Content(table, bytes)[Environment.SystemPageSize..^Environment.SystemPageSize].IndexOfAnyExcept((byte)0) >= 0) kept.Add($"{name}, {bytes} bytes");
        Assert.Empty(kept);
    }

    // The bytes of the elements, or none if the collector looks into them.
    private static int Size<T>(T[] array) => RuntimeHelpers.IsReferenceOrContainsReferences<T>() ? 0 : checked(array.Length * Unsafe.SizeOf<T>());

    private static Span<byte> Content(Array array, int bytes) => MemoryMarshal.CreateSpan(ref MemoryMarshal.GetArrayDataReference(array), bytes);
#endif

#if DIESIS_V5
    /// <summary>What is dead and not collected yet counts as taken at first. How a file is loaded must not depend on when the collector ran last.</summary>
    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void Memory_that_a_collection_gives_back_counts_as_free(bool isEnough)
    {
        const int Terms = 1 << 18;
        Func<bool, long> usual = ExprArena.FreeMemory;
        var asked = new List<bool>();
        ExprArena.FreeMemory = afterCollection => { asked.Add(afterCollection); return afterCollection && isEnough ? long.MaxValue : 0; };
        try
        {
            var a = new ExprArena(new LevelArena(), blockShift: 18);
            a.BeginBulkLoad(Terms);
            for (int i = 0; i < Terms; i++) a.BVar((uint)(i % 4_093));
            a.EndBulkLoad();
            Assert.Equal([false, true], asked);
            Assert.Equal(isEnough, a.LoadedNodes.Length != 0);
            Assert.Equal(isEnough, a.CompactLoadedBlocks());
            for (uint i = 0; i < Terms; i++) Assert.Equal(i % 4_093, a.BVarIndex(Nth(i)));
        }
        finally { ExprArena.FreeMemory = usual; }
    }
#endif

    [Theory]
    [InlineData(1 << 18, (2 << 18) + 123)]
    [InlineData(3 << 18, (1 << 18) + 77)]
    [InlineData(2 << 18, 2 << 18)]
    public void Every_loaded_term_survives_the_move_to_one_array(int expected, int actual)
    {
        var a = new ExprArena(new LevelArena(), blockShift: 18);
#if DIESIS_V5
        a.BeginBulkLoad(expected);
#else
        _ = expected;
        a.BeginBulkLoad();
#endif
        for (int i = 0; i < actual; i++) a.BVar((uint)(i % 4_093));
        a.EndBulkLoad();
        Assert.True(a.CompactLoadedBlocks());
        for (uint i = 0; i < actual; i++) Assert.Equal(i % 4_093, a.BVarIndex(Nth(i)));
        Assert.Throws<ArgumentOutOfRangeException>(() => a.Kind(Nth(actual)));

        // A cut into the moved prefix restores writable blocks with the same terms.
        a.RollbackTo(new ExprArena.ArenaMark(1_000, 0, 1, 0));
        for (uint i = 0; i < 1_000; i++) Assert.Equal(i % 4_093, a.BVarIndex(Nth(i)));
    }

    /// <summary>
    /// The checker that admits gives up its value checkers when the rest is scheduled. It must
    /// go on scheduling, admitting and refusing as before.
    /// </summary>
    [Fact]
    public void The_admitting_checker_goes_on_after_the_rest_is_scheduled()
    {
        var names = new NameTable();
        var levels = new LevelArena();
        var arena = new ExprArena(levels);
        var env = new Env();
        var tc = new TypeChecker(env, arena) { UseValueChecker = true };
        NameId N(string s) => names.FromParts(s);
        ExprId prop = arena.Sort(LevelArena.Zero);
        ExprId type0 = arena.Sort(levels.Literal(1));

        ConstantInfo p = tc.Register(ConstantKind.Axiom, N("P"), [], prop, null);
        ConstantInfo h = tc.Register(ConstantKind.Axiom, N("h"), [], arena.Const(N("P"), []), null);
        List<ConstantInfo> cone = tc.ScheduleCone([arena.Const(N("P"), [])]);
        Assert.Equal([p], cone);
        tc.CheckRegistered(p);
        tc.AddDeclaration(ConstantKind.Definition, N("Q"), [], prop, arena.Const(N("P"), []));

        Assert.Equal([h], tc.ScheduleRest());
        tc.CheckRegistered(h);
        Assert.Empty(tc.ScheduleRest());
        Assert.Empty(tc.ScheduleCone([arena.Const(N("h"), [])]));

        ConstantInfo later = tc.Register(ConstantKind.Axiom, N("later"), [], arena.Const(N("Q"), []), null);
        Assert.Equal([later], tc.ScheduleCone([arena.Const(N("later"), [])]));
        tc.CheckRegistered(later);
        tc.AddDeclaration(ConstantKind.Theorem, N("good"), [], arena.Const(N("Q"), []), arena.Const(N("h"), []));
        Assert.Throws<TypeCheckException>(() =>
            tc.AddDeclaration(ConstantKind.Theorem, N("bad"), [], arena.Const(N("Q"), []), prop));
        Assert.Throws<TypeCheckException>(() =>
            tc.AddDeclaration(ConstantKind.Theorem, N("worse"), [], arena.Const(N("P"), []), type0));
        Assert.False(env.Contains(N("bad")));
        Assert.Equal(0, tc.UncheckedCount);
    }

    [Fact]
    public void Paged_metadata_tables_reject_unknown_and_withdrawn_entries()
    {
        var env = new Env();
        var levels = new LevelArena();
        var arena = new ExprArena(levels);
        var tc = new TypeChecker(env, arena) { UseValueChecker = true };
        tc.MotiveUniverse = new NameId(7);
        ExprId type1 = arena.Sort(levels.Literal(1));

        // Negative lookup cases: negative ids, empty pages, populated-page absent slots.
        Assert.Null(tc.FindConstructor(new NameId(-1)));
        Assert.Null(tc.FindRecursor(new NameId(-1)));
        Assert.False(tc.TryStructureConstructor(new NameId(-1), out _));
        Assert.False(tc.TryEtaStructureConstructor(new NameId(-1), out _));
        Assert.Null(tc.FindConstructor(new NameId(500_000)));
        Assert.False(tc.TryStructureConstructor(new NameId(500_000), out _));

        // Admit a valid structure on a high page, then attempt an invalid inductive on the same page
        // so withdrawal must clear only the failed family and leave the valid structure intact.
        var goodFam = new NameId(128_000);
        var goodCtor = new NameId(128_001);
        var goodRec = new NameId(128_002);
        tc.AddInductive(
            new InductiveDecl(goodFam, [], type1, 0, 0,
                [new ConstructorDecl(goodCtor, arena.Const(goodFam, []))]),
            goodRec);

        Assert.NotNull(tc.FindConstructor(goodCtor));
        Assert.NotNull(tc.FindRecursor(goodRec));
        Assert.True(tc.TryStructureConstructor(goodFam, out NameId foundCtor));
        Assert.Equal(goodCtor, foundCtor);

        // Negative case: invalid inductive (constructor returns wrong type) fails and withdraws cleanly.
        var badFam = new NameId(128_010);
        var badCtor = new NameId(128_011);
        var badRec = new NameId(128_012);
        Assert.Throws<InductiveException>(() =>
            tc.AddInductive(
                new InductiveDecl(badFam, [], type1, 0, 0,
                    [new ConstructorDecl(badCtor, type1)]),
                badRec));

        Assert.Null(tc.FindConstructor(badCtor));
        Assert.Null(tc.FindRecursor(badRec));
        Assert.False(tc.TryStructureConstructor(badFam, out _));
        Assert.False(env.Contains(badFam));

        // Valid structure on the same page remains intact.
        Assert.NotNull(tc.FindConstructor(goodCtor));
        Assert.True(tc.TryStructureConstructor(goodFam, out _));
    }

    [Fact]
    public void Reused_fork_value_checker_survives_parent_level_growth_and_rejects_invalid_theorem()
    {
        var names = new NameTable();
        var levels = new LevelArena();
        var arena = new ExprArena(levels);
        var env = new Env();
        var tc = new TypeChecker(env, arena) { UseValueChecker = true };
        NameId N(string s) => names.FromParts(s);

        LevelId u = levels.Param(N("u"));
        ExprId prop = arena.Sort(LevelArena.Zero);
        ExprId sortU = arena.Sort(u);
        tc.AddDeclaration(ConstantKind.Axiom, N("P"), [N("u")], arena.Forall(N("x"), sortU, prop), null);
        tc.AddDeclaration(ConstantKind.Axiom, N("Q"), [], prop, null);
        tc.AddDeclaration(ConstantKind.Axiom, N("hQ"), [], arena.Const(N("Q"), []), null);

        ConstantInfo good1 = tc.Register(
            ConstantKind.Theorem, N("t1"), [N("u")],
            arena.Forall(N("a"), sortU, arena.Forall(N("p"), arena.App(arena.Const(N("P"), [u]), arena.BVar(0)), arena.App(arena.Const(N("P"), [u]), arena.BVar(1)))),
            arena.Lam(N("a"), sortU, arena.Lam(N("p"), arena.App(arena.Const(N("P"), [u]), arena.BVar(0)), arena.BVar(0))));
        List<ConstantInfo> round1 = tc.ScheduleRest();

        arena.Freeze();
        env.Freeze();
        LevelArena lv1 = levels.ForkReusable();
        // Force a fork-local level in round 1 so parent growth overlaps and prevents fork-level reuse.
        LevelId overlapKey = lv1.Max(lv1.Succ(u), lv1.Succ(lv1.Succ(LevelArena.Zero)));
        Assert.True(overlapKey.Value != 0);
        ExprArena ar1 = arena.Fork(lv1);
        TypeChecker fork1 = tc.Fork(ar1);
        fork1.CheckRegistered(good1);
        fork1.FinishFork();
        env.Thaw();
        arena.Thaw();
        tc.ConfirmChecked(round1);

        // Grow parent LevelArena with the exact same level structure so ForkReusable(lv1) cannot reuse lv1.
        _ = levels.Max(levels.Succ(u), levels.Succ(levels.Succ(LevelArena.Zero)));

        ConstantInfo good2 = tc.Register(
            ConstantKind.Theorem, N("t2"), [], arena.Const(N("Q"), []), arena.Const(N("hQ"), []));
        // Negative case: ill-typed theorem checked on the rebound ValueChecker must still be rejected.
        ConstantInfo bad2 = tc.Register(
            ConstantKind.Theorem, N("bad"), [], prop, arena.Const(N("hQ"), []));
        List<ConstantInfo> round2 = tc.ScheduleRest();

        arena.Freeze();
        env.Freeze();
        LevelArena lv2 = levels.ForkReusable(lv1);
        Assert.False(lv2.ReusedForkLevelsFrom(lv1));
        ExprArena ar2 = arena.Fork(lv2, ar1);
        TypeChecker fork2 = tc.Fork(ar2, spent: fork1);
        fork2.CheckRegistered(good2);
        Assert.Throws<TypeCheckException>(() => fork2.CheckRegistered(bad2));
        fork2.FinishFork();
        env.Thaw();
        arena.Thaw();
        Assert.Equal(2, round2.Count);
    }
}
