// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

#if DIESIS_V5
using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Xunit;
using static Diesis.Tests.TermArrays;

namespace Diesis.Tests;

/// <summary>
/// The masks of the tables that are asked most often lie in fields of their own. An index under
/// such a mask is not tested against the array, so the mask of an older or a larger array would
/// read past the end. Every way in which a table gets another array is taken here, and each time
/// all masks are compared with the arrays that are there.
/// </summary>
public sealed class TableMaskTests
{
    private const BindingFlags Hidden = BindingFlags.Instance | BindingFlags.NonPublic | BindingFlags.Public | BindingFlags.DeclaredOnly;

    // Which table a mask belongs to, and by how much its places are multiplied.
    private static readonly (string Mask, string Table, uint Times)[] OfStore =
    [
        ("_valueMask", "_valSlots", 1), ("_graphMask", "_graphIndex", 1), ("_frameMask", "_envFrameSlots", 1),
        ("_monoMask", "_constMonoSlots", 1), ("_sortMask", "_sortSlots", 1), ("_lambdaMask", "_lambdaSlots", 1),
        ("_recentMask", "_recentClosure", 1), ("_openMask", "_checkedOpenBits", 1),
        ("LevelListSubstMask", "_lvlListSubstSlots", 2), ("_picksMask", "_listPicks", 2),
        ("_polyMask", "_constPolySlots", 1), ("_localMask", "_canonLocalSlots", 2), ("_closedMask", "_evalClosedSlots", 2),
        ("_exactMask", "_exactClosures", 2), ("_pushMask", "_pushSlots", 1), ("_trimMask", "_trimSlots", 2),
        ("EvalConstMask", "_evalConstSlots", 2), ("DefEqPosMask", "_conversions", 2),
    ];

    private static readonly (string Mask, string Table, uint Times)[] OfChecker =
    [
        ("_prefixMask", "_prefix", 1), ("_defProjMask", "_defProjs", 1), ("_fieldReadMask", "_fieldReads", 1),
        ("_chainEndMask", "_chainEnds", 1), ("_revLambdaMask", "_revLambdas", 1),
        ("_linkMask", "_links", 1), ("_mask17", "_checkOnly", 1), ("_mask16", "_checkedLists", 1), ("_mask16", "_headResults", 1),
    ];

    // Those that grow, those that a new session cuts back, and those that keep their first array.
    private static readonly string[] Growing =
        ["_valSlots", "_graphIndex", "_envFrameSlots", "_constMonoSlots", "_constPolySlots", "_canonLocalSlots", "_evalClosedSlots", "_pushSlots"];

    /// <summary>
    /// Gives a store or checker another array for one of its tables, and the mask of that array with it, as the kernel
    /// does. Without the mask the next look into a smaller table would lie outside of it.
    /// </summary>
    internal static void Replace(ValueStore target, string table, int places)
    {
        bool ofStore = OfStore.Any(t => t.Table == table);
        Type owner = ofStore ? typeof(ValueStore) : typeof(ValueChecker);
        FieldInfo field = owner.GetField(table, Hidden) ?? throw new InvalidOperationException(table);
        field.SetValue(target, Array.CreateInstance(field.FieldType.GetElementType()!, places));
        foreach ((string mask, string of, uint times) in ofStore ? OfStore : OfChecker)
            if (of == table) owner.GetField(mask, Hidden)!.SetValue(target, (uint)(places - 1) * times);
    }

    private static T Field<T>(Type type, object target, string name)
        => (T)(type.GetField(name, Hidden) ?? throw new InvalidOperationException(name)).GetValue(target)!;

    private static int Places(ValueStore store, string table) => Field<Array>(typeof(ValueStore), store, table).Length;

    private static Dictionary<string, int> Lengths(ValueStore store) => OfStore.ToDictionary(t => t.Table, t => Places(store, t.Table));

    private static void AssertMasks(Type type, object target, (string Mask, string Table, uint Times)[] tables)
    {
        foreach ((string mask, string table, uint times) in tables)
        {
            uint places = (uint)Field<Array>(type, target, table).Length;
            Assert.True((places - 1) * times == Field<uint>(type, target, mask), $"{mask} is not that of {table}, which has {places} places");
        }
    }

    private static void AssertMasks(ValueStore store) => AssertMasks(typeof(ValueStore), store, OfStore);

    // Fills one table until it has another array, by what the kernel itself asks of a store.
    private static void Grow(ValueStore store, string table, int beyond)
    {
        uint parent = store.MkNatSmall(1_000);
        var frame = new uint[4];
        for (uint i = 1; Places(store, table) <= beyond; i++)
        {
            Assert.True(i < 1u << 20, table);
            switch (table)
            {
                case "_valSlots": store.MkNatSmall(i + 1_000_000UL); break;
                case "_graphIndex":
                    store.FindClosure(Nth(i), i, 0, out uint bucket);
                    store.AddClosureNoRecent(Nth(i), i, 0, bucket);
                    break;
                case "_envFrameSlots":
                    frame.AsSpan().Fill(parent);
                    frame[i % 4] = store.MkNatSmall(i + 1_000_000UL);
                    store.EnvFrame(frame);
                    break;
                case "_constMonoSlots": store.MkConstMono(new NameId((int)i)); break;
                case "_constPolySlots": store.MkConst(new NameId((int)i), i % 5 + 1); break;
                case "_canonLocalSlots": store.GetOrCreateCanonicalLocal(i, parent); break;
                case "_evalClosedSlots": store.PutEvalClosed(Nth(i), i % 3, i + 7); break;
                case "_pushSlots": store.EnvPush(ValueStore.EmptyEnv, store.MkNatSmall(i + 1_000_000UL)); break;
                default: throw new ArgumentOutOfRangeException(nameof(table), table, null);
            }
        }
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void The_sibling_index_holds_only_ids_and_releases_them_before_reuse(bool compact)
    {
        var store = new ValueStore(initialCapacity: 2_048);
        uint left = store.MkNatSmall(1_000), right = store.MkNatSmall(2_000);
        uint a = store.EnvPush(ValueStore.EmptyEnv, left);
        uint b = store.EnvPush(ValueStore.EmptyEnv, right);
        uint first = store.EnvPush(a, left);
        uint second = store.EnvPush(a, right);
        uint third = store.EnvPush(a, ValueStore.DummyVal);
        _ = store.EnvPush(b, left);
        uint other = store.EnvPush(b, right);
        var slots = Field<uint[]>(typeof(ValueStore), store, "_pushSlots");
        Assert.DoesNotContain(first, slots);
        Assert.Contains(second, slots);
        Assert.Contains(third, slots);
        Assert.Contains(other, slots);
        Assert.NotEqual(second, third);
        Assert.NotEqual(second, other);
        Assert.Equal(second, store.EnvPush(a, right));
        Assert.Equal(third, store.EnvPush(a, ValueStore.DummyVal));
        Assert.Equal(other, store.EnvPush(b, right));

        if (compact) store.ResetForCompaction();
        else store.ResetSession();
        Assert.Same(slots, Field<uint[]>(typeof(ValueStore), store, "_pushSlots"));
        Assert.All(slots, id => Assert.Equal(0u, id));
        Assert.Equal(left, store.MkNatSmall(3_000));
        Assert.Equal(right, store.GetOrCreateLooseBVar(0));
        Assert.Equal(a, store.EnvPush(ValueStore.EmptyEnv, left));
        _ = store.EnvPush(a, left);
        uint fresh = store.EnvPush(a, right);
        Assert.True(store.Envs[fresh].IsOpen);
        Assert.Equal(right, store.EnvLookup(fresh, 0));
        Assert.Equal(left, store.EnvLookup(fresh, 1));
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void Constants_in_the_index_are_from_this_session_and_keep_both_keys(bool compact)
    {
        var store = new ValueStore(initialCapacity: 2_048);
        var name = new NameId(9);
        uint first = store.MkConst(name, 2);
        uint second = store.MkConst(name, 3);
        uint third = store.MkConst(new NameId(10), 2);
        var slots = Field<uint[]>(typeof(ValueStore), store, "_constPolySlots");
        Assert.Contains(first, slots);
        Assert.Contains(second, slots);
        Assert.Contains(third, slots);
        Assert.NotEqual(first, second);
        Assert.NotEqual(first, third);
        Assert.Equal(first, store.ConstPolyAt(9, 2));
        Assert.Equal(second, store.MkConst(name, 3));
        Assert.Equal(third, store.MkConst(new NameId(10), 2));

        if (compact) store.ResetForCompaction();
        else store.ResetSession();
        Assert.Same(slots, Field<uint[]>(typeof(ValueStore), store, "_constPolySlots"));
        Assert.All(slots, id => Assert.Equal(0u, id));
        // Reuse the same two words and id for a value of a different kind.
        Assert.Equal(first, store.MkNatSmall((2UL << 32) + 9));
        Assert.Equal(0u, store.ConstPolyAt(9, 2));
        uint fresh = store.PutNewEvalConst(Nth(11), 0, 9, 2);
        Assert.NotEqual(first, fresh);
        Assert.Equal(ValKind.NeuConst, store.Nodes[fresh].Kind);
        Assert.Equal(fresh, store.MkConst(name, 2));
        Assert.Equal(fresh, store.ConstPolyAt(9, 2));
    }

    public static TheoryData<string> GrowingTables => [.. Growing];

    [Fact]
    public void No_mask_field_is_missing_here()
    {
        string[] masks = [.. typeof(ValueStore).GetFields(Hidden).Where(f => f.FieldType == typeof(uint)
            && f.Name.StartsWith('_') && f.Name.EndsWith("Mask", StringComparison.Ordinal)).Select(f => f.Name).Order()];
        Assert.Equal(OfStore.Select(t => t.Mask).Where(m => m[0] == '_').Order(), masks);

        // The one name left out says which constants are built in, and is no mask of a table.
        string[] ofChecker = [.. typeof(ValueChecker).GetFields(Hidden).Where(f => f.FieldType == typeof(uint)
            && f.Name.EndsWith("Mask", StringComparison.Ordinal) && f.Name != "_lastBuiltinsMask").Select(f => f.Name).Order()];
        Assert.Equal(OfChecker.Select(t => t.Mask).Where(m => m.EndsWith("Mask", StringComparison.Ordinal)).Order(), ofChecker);
        // The arrays of the checker stay the ones it was made with, so their masks do too.
        foreach (string name in OfChecker.SelectMany(t => new[] { t.Mask, t.Table }))
            Assert.True(typeof(ValueChecker).GetField(name, Hidden)!.IsInitOnly, name);
    }

    [Theory]
    [InlineData(2_048, 0, 0, 0)]
    [InlineData(2_048, 2, 0, 0)]
    [InlineData(2_048, 5, 0, 0)]
    [InlineData(65_536, 0, 0, 0)]
    [InlineData(65_536, 0, 300_000, 0)]
    [InlineData(65_536, 0, 300_000, 700_000)]
    public void A_new_store_has_the_masks_of_its_tables(int capacity, int shift, int session, int room)
        => AssertMasks(new ValueStore(capacity, cacheShift: shift, sessionValues: session, valueRoom: room));

    [Theory]
    [MemberData(nameof(GrowingTables))]
    public void A_table_that_grows_brings_its_mask(string table)
    {
        var store = new ValueStore();
        for (int step = 0; step < 3; step++)
        {
            int before = Places(store, table);
            Grow(store, table, before);
            Assert.True(Places(store, table) > before);
            AssertMasks(store);
        }
    }

    // A session that keeps little gives every large table back. It takes a smaller one with the mask
    // of that one, or the next question would look behind its end.
    [Theory]
    [MemberData(nameof(GrowingTables))]
    public void A_table_that_is_cut_back_brings_its_mask(string table)
    {
        var store = new ValueStore();
        Grow(store, table, 65_536);
        int before = Places(store, table);
        store.ResetSession(maxRetainedValues: 4_096, compactNow: false);
        Assert.True(Places(store, table) < before, table);
        AssertMasks(store);
        Grow(store, table, Places(store, table));
        AssertMasks(store);
    }

    [Fact]
    public void Clearing_keeps_the_arrays_and_their_masks()
    {
        var store = new ValueStore();
        foreach (string table in Growing) Grow(store, table, Places(store, table));
        Dictionary<string, int> before = Lengths(store);
        store.ResetForCompaction();
        Assert.Equal(before, Lengths(store));
        AssertMasks(store);
        store.ResetSession();
        AssertMasks(store);
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void A_wider_filter_brings_its_mask(bool longSession)
    {
        var store = new ValueStore(65_536, valueRoom: longSession ? 700_000 : 0);
        int before = Places(store, "_checkedOpenBits");
        store.MarkCheckedOpen(Nth(5));
        store.WidenCheckedOpen(3_000_000);
        Assert.True(Places(store, "_checkedOpenBits") > before);
        AssertMasks(store);
        Assert.True(store.MayHaveCheckedOpen(Nth(5)));
    }

    // Two stores change all of their tables with one another. Each one goes on with the masks of the
    // tables it has now, and finds there what the other one had entered.
    [Fact]
    public void Stores_that_change_places_change_their_masks()
    {
        var small = new ValueStore(cacheShift: 5);
        var large = new ValueStore(65_536);
        uint seven = small.MkConst(new NameId(7), 3), eight = large.MkConst(new NameId(8), 3);
        foreach (string table in Growing) Grow(small, table, Places(small, table));
        Dictionary<string, int> ofSmall = Lengths(small), ofLarge = Lengths(large);
        Assert.NotEqual(ofSmall, ofLarge);
        small.Exchange(large);
        Assert.Equal(ofSmall, Lengths(large));
        Assert.Equal(ofLarge, Lengths(small));
        AssertMasks(small);
        AssertMasks(large);
        Assert.Equal(seven, large.MkConst(new NameId(7), 3));
        Assert.Equal(eight, small.MkConst(new NameId(8), 3));
        small.Exchange(large);
        AssertMasks(small);
        AssertMasks(large);
    }

    // The place of a local is kept doubled, and its table is refilled with the place itself.
    [Fact]
    public void Locals_are_found_after_their_table_has_grown()
    {
        var store = new ValueStore();
        int before = Places(store, "_canonLocalSlots");
        uint[] types = [store.MkNatSmall(1_000), store.MkNatSmall(1_001), store.MkNatSmall(1_002)];
        var ids = new List<uint>();
        while (Places(store, "_canonLocalSlots") < before * 4)
        {
            ids.Add(store.GetOrCreateCanonicalLocal((uint)ids.Count / 3, types[ids.Count % 3]));
            Assert.True(ids.Count < before * 4);
        }
        Assert.Equal(ids.Count, new HashSet<uint>(ids).Count);
        for (int i = 0; i < ids.Count; i++)
        {
            Assert.Equal(ids[i], store.GetOrCreateCanonicalLocal((uint)i / 3, types[i % 3]));
            Assert.Equal(types[i % 3], store.Nodes[ids[i]].B);
        }
    }

    // Entries of one place, in the two tables whose places are doubled and that forget: the last one
    // is found, and no other answers for it.
    [Fact]
    public void Heads_and_conversions_are_found_at_doubled_places()
    {
        var store = new ValueStore();
        for (uint i = 1; i <= 5_000; i++)
        {
            store.PutEvalConst(Nth(i), i % 3, i + 9);
            Assert.True(store.TryGetEvalConst(Nth(i), i % 3, out uint value));
            Assert.Equal(i + 9, value);
            Assert.False(store.TryGetEvalConst(Nth(i), i % 3 + 3, out _));
            ulong pair = ValueStore.ConversionKey(i * 2, i * 2 + 10);
            Assert.Equal(ValueStore.Conversion.Unknown, store.LookupConversion(pair, out int slot));
            store.RememberConversionAt(slot, pair, ValueStore.Conversion.Equal);
            Assert.Equal(ValueStore.Conversion.Equal, store.LookupConversion(pair));
            Assert.Equal(ValueStore.Conversion.Equal, store.LookupConversion(pair, out int again));
            Assert.Equal(slot, again);
            Assert.InRange(slot, 0, Places(store, "_conversions") * 2 - 2);
        }
    }

    [Theory]
    [InlineData(0, 20)]
    [InlineData(131_072, 19)]
    public void Worker_memos_take_their_masks_from_their_own_sizes(int sessionValues, int bits)
    {
        var levels = new LevelArena();
        var arena = new ExprArena(levels);
        var env = new Env();
        var owner = new TypeChecker(env, arena) { UseValueChecker = true };
        var checker = new ValueChecker(owner, env, arena, levels, sessionValues: sessionValues);
        Assert.Equal(1 << (bits - 1), Field<Array>(typeof(ValueChecker), checker, "_links").Length);
        Assert.Equal(1 << bits, Places(checker, "_lvlListSubstSlots"));
        Assert.Equal(1 << bits, Places(checker, "_conversions"));
        AssertMasks(typeof(ValueChecker), checker, OfChecker);
        AssertMasks(checker);
    }

    // Force both substitutions and distinct source lists to the same cell.
    [Theory]
    [InlineData(0)]
    [InlineData(1)]
    public void A_level_list_memo_hit_needs_the_substitution_list_and_epoch(int shift)
    {
        var store = new ValueStore(cacheShift: shift);
        AssertMasks(store);
        Replace(store, "_lvlListSubstSlots", 1);
        AssertMasks(store);
        store.PutLevelListSubst(1, 2, 3);
        Assert.True(store.TryGetLevelListSubst(1, 2, out uint first));
        Assert.Equal(3u, first);
        Assert.False(store.TryGetLevelListSubst(2, 2, out _));
        Assert.False(store.TryGetLevelListSubst(1, 4, out _));
        store.PutLevelListSubst(2, 2, 5);
        Assert.False(store.TryGetLevelListSubst(1, 2, out _));
        Assert.True(store.TryGetLevelListSubst(2, 2, out uint second));
        Assert.Equal(5u, second);
        store.ResetSession();
        Assert.False(store.TryGetLevelListSubst(2, 2, out _));
    }

    [Fact]
    public void Only_a_power_of_two_has_a_mask()
    {
        Assert.Equal(0u, ValueStore.MaskOf(new int[1]));
        Assert.Equal(4_095u, ValueStore.MaskOf(new ulong[4_096]));
        foreach (int length in (int[])[0, 3, 4_095, 4_097])
            Assert.Throws<InvalidOperationException>(() => ValueStore.MaskOf(new int[length]));
    }

    [Theory]
    [InlineData(false, false)]
    [InlineData(true, false)]
    [InlineData(false, true)]
    public void The_masks_of_a_checker_are_those_of_its_tables(bool brief, bool compact)
    {
        var levels = new LevelArena();
        var arena = new ExprArena(levels);
        var env = new Env();
        var owner = new TypeChecker(env, arena) { UseValueChecker = true };
        var checker = new ValueChecker(owner, env, arena, levels, compact: compact, brief: brief);
        AssertMasks(typeof(ValueChecker), checker, OfChecker);
        AssertMasks(checker);
    }
}
#endif
