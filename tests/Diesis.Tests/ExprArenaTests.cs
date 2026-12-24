// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Runtime.CompilerServices;
using Xunit;

namespace Diesis.Tests;

public sealed class ExprArenaTests
{
    private static (ExprArena Arena, LevelArena Levels, NameTable Names) Setup(int blockShift = 16)
    {
        var names = new NameTable();
        var levels = new LevelArena();
        return (new ExprArena(levels, blockShift: blockShift), levels, names);
    }

    [Fact]
    public void Application_operands_keep_their_order_in_shared_and_private_slots()
    {
        var (arena, levels, _) = Setup(blockShift: 8);
        ExprId f = arena.BVar(0);
        ExprId x = arena.BVar(1);
        ExprId fx = arena.App(f, x);
        // Two reservations during reading change the mask twice before the forks
        // share the resulting table. Both operands must still identify the same id.
        arena.ExpectTerms(arena.InternGrowthPoint);
        arena.ExpectTerms(arena.InternGrowthPoint);
        arena.Freeze();

        ExprArena first = arena.Fork(levels.Fork());
        Assert.Equal(fx, first.App(f, x));
        Assert.Equal(f, first.AppFn(fx));
        Assert.Equal(x, first.AppArg(fx));

        ExprId xf = first.App(x, f);
        Assert.NotEqual(fx, xf);
        Assert.Equal(x, first.AppFn(xf));
        Assert.Equal(f, first.AppArg(xf));
        Assert.Equal(xf, first.App(x, f));

        // The next fork can give the same private id to a different application.
        ExprArena second = arena.Fork(levels.Fork(), first);
        ExprId xx = second.App(x, x);
        Assert.Equal(xf, xx);
        Assert.NotEqual(xx, second.App(x, f));
        Assert.Equal(fx, second.App(f, x));
        Assert.Throws<InvalidOperationException>(() => arena.App(x, f));
        arena.Thaw();
    }

    [Fact]
    public void Freezing_moves_the_scratch_boundary_past_every_term_it_seals()
    {
        var arena = new ExprArena(new LevelArena());
        ExprId function = arena.BVar(0);
        ExprArena.ArenaMark mark = arena.Mark();
        ExprId argument = arena.BVar(1);
        ExprId application = arena.App(function, argument);

        arena.Freeze();
        // The argument was scratch. A lookup of the application must now search the
        // main table, even before thawing, when making a new term would be refused.
        Assert.Equal(application, arena.App(function, argument));
        arena.Thaw();
        Assert.Equal(application, arena.App(function, argument));
        Assert.Equal(arena.Count, arena.InternedTerms);

        arena.RollbackTo(mark);
        Assert.Equal(mark.Nodes, arena.InternedTerms);
        Assert.Equal(argument, arena.FVar(0));
        Assert.Equal(application, arena.App(function, arena.FVar(0)));
        Assert.NotEqual(application, arena.App(function, arena.BVar(1)));
    }

    [Fact]
    public void Node_is_twenty_bytes_and_contains_no_managed_references()
    {
        // The property the entire design rests on. An array of pointer-free structs is one
        // object to the GC and is never traced into; a single reference field here would
        // make every gen2 collection walk 10^8 elements.
        Assert.Equal(20, Unsafe.SizeOf<Node>());
        Assert.False(RuntimeHelpers.IsReferenceOrContainsReferences<Node>());

        // Compile-time counterpart. This call does not typecheck if Node gains a reference.
        Unmanaged.Guard();
    }

    [Fact]
    public void Structurally_identical_terms_intern_to_the_same_id()
    {
        (ExprArena a, LevelArena levels, NameTable names) = Setup();
        NameId f = names.FromParts("f");

        ExprId c1 = a.Const(f, ReadOnlySpan<LevelId>.Empty);
        ExprId c2 = a.Const(f, ReadOnlySpan<LevelId>.Empty);
        Assert.Equal(c1, c2);

        ExprId app1 = a.App(c1, a.BVar(0));
        ExprId app2 = a.App(c2, a.BVar(0));
        Assert.Equal(app1, app2);

        ExprId sort1 = a.Sort(LevelArena.Zero);
        ExprId sort2 = a.Sort(LevelArena.Zero);
        Assert.Equal(sort1, sort2);

        _ = levels;
    }

    [Fact]
    public void Application_head_follows_the_function_when_scratch_ids_are_reused()
    {
        (ExprArena a, _, _) = Setup();
        ExprId first = a.BVar(0);
        ExprId second = a.BVar(1);
        ExprId arg = a.Sort(LevelArena.Zero);
        ExprArena.ArenaMark mark = a.Mark();

        ExprId old = a.App(a.App(first, arg), arg);
        Assert.Equal(first, a.AppHead(old));
        a.RollbackTo(mark);

        ExprId partial = a.App(second, arg);
        ExprId current = a.App(partial, arg);
        Assert.Equal(old, current);
        Assert.Equal(current, a.App(partial, arg));
        Assert.Equal(second, a.AppHead(current));
        Assert.Equal(second, a.AppHead(second));
    }

    [Fact]
    public void Binder_names_do_not_affect_identity()
    {
        // `fun x => x` and `fun y => y` are the same term. Including binder names in the
        // intern key would both destroy sharing and reproduce the class of leak behind the
        // historical trepplein/leanchecker divergence over anonymous binder names.
        (ExprArena a, _, NameTable names) = Setup();
        ExprId ty = a.Sort(LevelArena.Zero);

        ExprId lx = a.Lam(names.FromParts("x"), ty, a.BVar(0));
        ExprId ly = a.Lam(names.FromParts("y"), ty, a.BVar(0));
        ExprId anon = a.Lam(NameId.Anonymous, ty, a.BVar(0));

        Assert.Equal(lx, ly);
        Assert.Equal(lx, anon);

        // First writer wins for the recorded hint.
        Assert.Equal("x", names.Format(a.BinderName(lx)));
    }

    [Fact]
    public void Binder_names_stay_out_of_identity_through_growth_and_rollback()
    {
        // A lambda or forall keeps its name in an operand the intern table must neither hash
        // nor compare. Growing the table rehashes every stored node and a rollback re-probes
        // each discarded one, so both have to leave the name out as well, or a term built
        // again under another name would get a second id.
        (ExprArena a, _, NameTable names) = Setup(blockShift: 8);
        ExprId ty = a.Sort(LevelArena.Zero);
        var lams = new ExprId[3_000];
        var pis = new ExprId[3_000];
        for (int i = 0; i < lams.Length; i++)
        {
            lams[i] = a.Lam(names.FromParts("a", i.ToString()), ty, a.BVar((uint)i));
            pis[i] = a.Forall(names.FromParts("b", i.ToString()), ty, a.BVar((uint)i));
        }

        ExprArena.ArenaMark mark = a.Mark();
        ExprId scratch = a.Lam(names.FromParts("s"), ty, a.BVar(9_999));
        for (int i = 0; i < lams.Length; i++)
        {
            Assert.Equal(lams[i], a.Lam(names.FromParts("c", i.ToString()), ty, a.BVar((uint)i)));
            Assert.Equal(pis[i], a.Forall(NameId.Anonymous, ty, a.BVar((uint)i)));
        }

        a.RollbackTo(mark);
        int count = a.Count;
        for (int i = 0; i < lams.Length; i++)
        {
            Assert.Equal(lams[i], a.Lam(names.FromParts("d", i.ToString()), ty, a.BVar((uint)i)));
            Assert.Equal("a." + i, names.Format(a.BinderName(lams[i])));
            Assert.Equal("b." + i, names.Format(a.BinderName(pis[i])));
        }

        Assert.Equal(count, a.Count);
        Assert.Equal(scratch, a.Lam(names.FromParts("t"), ty, a.BVar(9_999)));
        Assert.Equal("t", names.Format(a.BinderName(scratch)));
        Assert.NotEqual(a.Lam(NameId.Anonymous, ty, a.BVar(0)), a.Forall(NameId.Anonymous, ty, a.BVar(0)));
    }

    [Fact]
    public void Anonymous_first_binder_creation_keeps_the_anonymous_hint()
    {
        (ExprArena a, _, NameTable names) = Setup();
        ExprId type = a.Sort(LevelArena.Zero);
        ExprId anonymous = a.Lam(NameId.Anonymous, type, a.BVar(0));
        ExprId named = a.Lam(names.FromParts("later"), type, a.BVar(0));

        Assert.Equal(anonymous, named);
        Assert.Equal(NameId.Anonymous, a.BinderName(named));
    }

    [Fact]
    public void Binder_info_does_affect_identity()
    {
        // Unlike names, binder info is part of the expression, exactly as in Lean.
        (ExprArena a, _, NameTable names) = Setup();
        ExprId ty = a.Sort(LevelArena.Zero);
        NameId x = names.FromParts("x");

        ExprId explicitLam = a.Lam(x, ty, a.BVar(0), BinderInfo.Default);
        ExprId implicitLam = a.Lam(x, ty, a.BVar(0), BinderInfo.Implicit);

        Assert.NotEqual(explicitLam, implicitLam);
    }

    [Fact]
    public void Loose_bvar_ranges_are_correct()
    {
        (ExprArena a, _, NameTable names) = Setup();
        ExprId ty = a.Sort(LevelArena.Zero);

        Assert.Equal(1u, a.LooseBVars(a.BVar(0)));
        Assert.Equal(4u, a.LooseBVars(a.BVar(3)));
        Assert.Equal(0u, a.LooseBVars(ty));

        // A binder discharges index 0, so `fun _ => #0` is closed.
        ExprId identity = a.Lam(names.FromParts("x"), ty, a.BVar(0));
        Assert.Equal(0u, a.LooseBVars(identity));
        Assert.True(a.IsClosed(identity));

        // `fun _ => #1` still has one loose variable.
        ExprId escaping = a.Lam(names.FromParts("x"), ty, a.BVar(1));
        Assert.Equal(1u, a.LooseBVars(escaping));

        // App takes the maximum of its parts.
        Assert.Equal(3u, a.LooseBVars(a.App(a.BVar(2), a.BVar(0))));

        // Let discharges index 0 in its body only.
        ExprId let = a.Let(names.FromParts("v"), ty, a.BVar(1), a.BVar(2));
        Assert.Equal(2u, a.LooseBVars(let));   // max(0, 2, 3-1)
    }

    [Fact]
    public void Flags_propagate_from_children_and_from_levels()
    {
        (ExprArena a, LevelArena levels, NameTable names) = Setup();
        ExprId prop = a.Sort(LevelArena.Zero);

        Assert.False(a.HasFVar(prop));
        Assert.False(a.HasMVar(prop));
        Assert.Equal(ExprTraits.None, a.Flags(prop));

        ExprId withFVar = a.App(prop, a.FVar(7));
        Assert.True(a.HasFVar(withFVar));

        ExprId withMVar = a.App(prop, a.MVar(3));
        Assert.True(a.HasMVar(withMVar));

        // A universe parameter inside a sort surfaces as a level-param flag on the term.
        LevelId u = levels.Param(names.FromParts("u"));
        ExprId polySort = a.Sort(u);
        Assert.True((a.Flags(polySort) & ExprTraits.HasLevelParam) != 0);

        // And propagates through applications.
        Assert.True((a.Flags(a.App(polySort, prop)) & ExprTraits.HasLevelParam) != 0);

        // Constants carry the flags of their level arguments.
        ExprId poly = a.Const(names.FromParts("List"), [u]);
        Assert.True((a.Flags(poly) & ExprTraits.HasLevelParam) != 0);

        ExprId mono = a.Const(names.FromParts("Nat"), ReadOnlySpan<LevelId>.Empty);
        Assert.Equal(ExprTraits.None, a.Flags(mono));
    }

    [Fact]
    public void Max_free_variable_cache_follows_chunked_nodes()
    {
        (ExprArena a, _, _) = Setup(blockShift: 8);

        ExprId fvar = a.FVar(9);
        ExprId app = a.App(fvar, a.BVar(0));
        Assert.Equal(10u, a.MaxFVarPlus1(fvar));
        Assert.Equal(10u, a.MaxFVarPlus1(app));

        ExprArena.ArenaMark mark = a.Mark();
        ExprId later = a.App(a.FVar(42), app);
        Assert.Equal(43u, a.MaxFVarPlus1(later));
        a.RollbackTo(mark);
        Assert.Throws<ArgumentOutOfRangeException>(() => a.MaxFVarPlus1(later));
        Assert.Equal(10u, a.MaxFVarPlus1(app));
    }

    [Fact]
    public void Constant_level_lists_round_trip_and_intern()
    {
        (ExprArena a, LevelArena levels, NameTable names) = Setup();
        LevelId u = levels.Param(names.FromParts("u"));
        LevelId v = levels.Param(names.FromParts("v"));
        NameId n = names.FromParts("Foo");

        ExprId c1 = a.Const(n, [u, v]);
        ExprId c2 = a.Const(n, [u, v]);
        ExprId c3 = a.Const(n, [v, u]);

        Assert.Equal(c1, c2);                     // identical level lists intern
        Assert.NotEqual(c1, c3);                  // order is significant

        ReadOnlySpan<LevelId> got = a.ConstLevels(c1);
        Assert.Equal(2, got.Length);
        Assert.Equal(u, got[0]);
        Assert.Equal(v, got[1]);

        Assert.Empty(a.ConstLevels(a.Const(n, ReadOnlySpan<LevelId>.Empty)).ToArray());
    }

    [Fact]
    public void Constant_level_list_keys_copy_miss_input_and_keep_empty_sentinel()
    {
        (ExprArena a, LevelArena levels, NameTable names) = Setup();
        NameId n = names.FromParts("Box");
        LevelId u = levels.Param(names.FromParts("u"));
        LevelId v = levels.Succ(u);
        LevelId[] input = [u, v];

        ExprId original = a.Const(n, input);
        input[0] = v;

        // A caller may reuse or mutate its input span after a miss. The retained dictionary key
        // must remain the original immutable sequence, while a changed sequence gets a new id.
        Assert.Equal(original, a.Const(n, [u, v]));
        Assert.NotEqual(original, a.Const(n, input));

        ExprId monomorphic = a.Const(n, ReadOnlySpan<LevelId>.Empty);
        Assert.Equal(0u, a.ConstLevelsId(monomorphic));
        Assert.Empty(a.ConstLevels(monomorphic).ToArray());
    }

    [Fact]
    public void Rolled_back_level_list_can_be_reinterned_without_leaking_identity()
    {
        (ExprArena a, LevelArena levels, NameTable names) = Setup();
        NameId n = names.FromParts("Scratch");
        LevelId u = levels.Param(names.FromParts("u"));
        ExprArena.ArenaMark mark = a.Mark();

        ExprId scratch = a.Const(n, [u]);
        a.RollbackTo(mark);
        ExprId rebuilt = a.Const(n, [u]);

        Assert.Equal(scratch, rebuilt);
        Assert.Equal(mark.Nodes + 1, a.Count);
        Assert.Equal(u, a.ConstLevels(rebuilt)[0]);
    }

    [Fact]
    public void Literals_intern_and_round_trip_across_the_small_and_big_paths()
    {
        (ExprArena a, _, _) = Setup();

        ExprId small1 = a.NatLit(42);
        ExprId small2 = a.NatLit(42);
        Assert.Equal(small1, small2);
        Assert.Equal(42ul, a.Literal(small1).Small);
        Assert.False(a.Literal(small1).IsBig);

        // Values that fit a machine word must take the small path even when handed in as a
        // big integer, otherwise the hot path would be bypassed by accident.
        ExprId viaBig = a.NatLit(new System.Numerics.BigInteger(42));
        Assert.Equal(small1, viaBig);

        System.Numerics.BigInteger huge = System.Numerics.BigInteger.Pow(2, 200);
        ExprId big = a.NatLit(huge);
        Assert.True(a.Literal(big).IsBig);
        Assert.Equal(huge, a.Literal(big).AsBigInteger());

        ExprId s1 = a.StrLit("hello");
        ExprId s2 = a.StrLit("hello");
        Assert.Equal(s1, s2);
        Assert.Equal("hello", a.Literal(s1).Str);
        Assert.NotEqual(s1, a.StrLit("world"));
    }

    [Fact]
    public void Accessors_reject_the_wrong_kind()
    {
        (ExprArena a, _, _) = Setup();
        ExprId sort = a.Sort(LevelArena.Zero);

        Assert.Throws<InvalidOperationException>(() => a.AppFn(sort));
        Assert.Throws<InvalidOperationException>(() => a.BindingDomain(sort));
        Assert.Throws<InvalidOperationException>(() => a.BinderName(sort));
        Assert.Throws<InvalidOperationException>(() => a.Literal(sort));
    }

    [Fact]
    public void Out_of_range_ids_are_rejected_rather_than_read()
    {
        (ExprArena a, _, _) = Setup();
        _ = a.Sort(LevelArena.Zero);
        Assert.Throws<ArgumentOutOfRangeException>(() => a.Kind(new ExprId(9999)));
    }

    [Fact]
    public void Hash_consing_collapses_a_realistic_term_mix()
    {
        // If interning is not collapsing terms, the physical-equality fast paths that IsDefEq
        // depends on cannot fire.
        (ExprArena a, _, NameTable names) = Setup();
        ExprId ty = a.Sort(LevelArena.Zero);
        NameId f = names.FromParts("f");
        ExprId fc = a.Const(f, ReadOnlySpan<LevelId>.Empty);

        int constructed = 0;
        for (int i = 0; i < 200; i++)
        {
            for (int j = 0; j < 200; j++)
            {
                // Deliberately repetitive, as real proof terms are.
                a.App(fc, a.BVar((uint)(j % 8)));
                a.Lam(names.FromParts("x"), ty, a.App(fc, a.BVar((uint)(j % 8))));
                constructed += 2;
            }
        }

        double hitRate = 1.0 - ((double)a.Count / constructed);
        Assert.True(hitRate >= 0.5, $"hash-cons hit rate {hitRate:P1} is below 50%");
    }

    // ---- checkpoint and rollback -----------------------------------------

    /// <summary>Builds a spread of shapes deterministically, so a test can make a lot of them.</summary>
    private static ExprId Shape(ExprArena a, NameTable names, LevelArena levels, int i)
    {
        ExprId c = a.Const(names.FromParts("C", i.ToString()), ReadOnlySpan<LevelId>.Empty);
        ExprId s = a.Sort(levels.Literal(i % 7));
        ExprId app = a.App(c, s);
        ExprId lam = a.Lam(names.FromParts("x"), s, app);
        return a.App(lam, a.NatLit((ulong)i));
    }

    [Fact]
    public void Rollback_restores_the_node_count()
    {
        var (a, levels, names) = Setup();
        for (int i = 0; i < 200; i++) Shape(a, names, levels, i);

        ExprArena.ArenaMark mark = a.Mark();
        int before = a.Count;

        for (int i = 1000; i < 3000; i++) Shape(a, names, levels, i);
        Assert.True(a.Count > before);

        a.RollbackTo(mark);
        Assert.Equal(before, a.Count);
    }

    [Fact]
    public void Terms_built_before_a_rollback_keep_their_identity_after_it()
    {
        // The invariant that matters. Deleting from an open-addressed table without closing the
        // gap behind the hole leaves entries that no probe can reach, and the arena then mints a
        // second node for a term it already holds — at which point physical equality is no
        // longer alpha-equality and every comparison in the kernel is quietly wrong.
        var (a, levels, names) = Setup();

        var kept = new ExprId[400];
        for (int i = 0; i < kept.Length; i++) kept[i] = Shape(a, names, levels, i);

        ExprArena.ArenaMark mark = a.Mark();
        for (int i = 5000; i < 9000; i++) Shape(a, names, levels, i);
        a.RollbackTo(mark);

        for (int i = 0; i < kept.Length; i++)
            Assert.Equal(kept[i], Shape(a, names, levels, i));
    }

    /// <summary>
    /// The rollback above discards more than a quarter of what it keeps and so rebuilds the
    /// table; this one discards less and deletes entry by entry, the path most declarations
    /// take. Deleting the wrong slot, or none, shows here as a kept term minted again under a
    /// new id, a discarded term that cannot be rebuilt in the space it had, or a binder name
    /// that survives its binder.
    /// </summary>
    [Fact]
    public void Small_rollback_deletes_exactly_the_discarded_entries()
    {
        var (a, levels, names) = Setup();
        var kept = new ExprId[20_000];
        for (int i = 0; i < kept.Length; i++) kept[i] = Shape(a, names, levels, i);
        ExprId keptBinder = a.Lam(names.FromParts("kept"), a.Sort(LevelArena.Zero), a.BVar(0));

        ExprArena.ArenaMark mark = a.Mark();
        int atMark = a.Count;
        for (int i = 100_000; i < 102_000; i++) Shape(a, names, levels, i);
        ExprId discardedBinder = a.Lam(names.FromParts("old"), a.Sort(LevelArena.Zero), a.BVar(1));
        int scratch = a.Count - atMark;
        Assert.True(scratch < atMark / 4, "the test must take the entry-by-entry path");

        a.RollbackTo(mark);
        Assert.Equal(atMark, a.Count);

        for (int i = 0; i < kept.Length; i++)
            Assert.Equal(kept[i], Shape(a, names, levels, i));
        Assert.Equal(atMark, a.Count);
        Assert.Equal("kept", names.Format(a.BinderName(keptBinder)));

        for (int i = 100_000; i < 102_000; i++) Shape(a, names, levels, i);
        ExprId rebuiltBinder = a.Lam(names.FromParts("new"), a.Sort(LevelArena.Zero), a.BVar(1));
        Assert.Equal(scratch, a.Count - atMark);
        Assert.Equal(discardedBinder, rebuiltBinder);
        Assert.Equal("new", names.Format(a.BinderName(rebuiltBinder)));
    }

    [Fact]
    public void Rebuilding_a_rolled_back_term_reuses_the_slot_rather_than_growing()
    {
        var (a, levels, names) = Setup();
        for (int i = 0; i < 50; i++) Shape(a, names, levels, i);

        ExprArena.ArenaMark mark = a.Mark();
        for (int i = 2000; i < 2400; i++) Shape(a, names, levels, i);
        a.RollbackTo(mark);

        int atMark = a.Count;
        for (int i = 2000; i < 2400; i++) Shape(a, names, levels, i);
        int afterRebuild = a.Count;

        a.RollbackTo(mark);
        for (int i = 2000; i < 2400; i++) Shape(a, names, levels, i);

        // Identical work from an identical state must cost identical space, or the rollback is
        // leaking interned entries that keep the arena growing across declarations.
        Assert.Equal(afterRebuild - atMark, a.Count - atMark);
    }

    [Fact]
    public void Rollback_survives_repetition()
    {
        var (a, levels, names) = Setup();
        for (int i = 0; i < 100; i++) Shape(a, names, levels, i);

        ExprArena.ArenaMark mark = a.Mark();
        int steady = a.Count;

        for (int round = 0; round < 40; round++)
        {
            for (int i = 0; i < 300; i++) Shape(a, names, levels, round * 1000 + 10_000 + i);
            a.RollbackTo(mark);
            Assert.Equal(steady, a.Count);
        }

        // And the terms from before the first mark are still themselves.
        for (int i = 0; i < 100; i++) Assert.True(Shape(a, names, levels, i).Value < steady);
    }

    [Fact]
    public void Free_variable_bounds_stay_exact_when_blocks_get_their_array_late()
    {
        // A block has a free-variable array only once a node in it has a free variable, and a
        // rolled-back array is handed to the next block that needs one. The nodes already in
        // that block must still read zero, which the abstraction skip test relies on to stay
        // tight, and blocks of closed terms must not get an array at all.
        (ExprArena a, _, _) = Setup(blockShift: 8);
        ExprId ty = a.Sort(LevelArena.Zero);
        for (uint i = 0; i < 600; i++) _ = a.BVar(i);
        Assert.Equal(0, a.RetainedBytes.MaxFVarBlockBytes);

        ExprArena.ArenaMark mark = a.Mark();
        for (uint i = 0; i < 1_000; i++) _ = a.App(a.FVar(i + 500), ty);
        Assert.True(a.RetainedBytes.MaxFVarBlockBytes > 0);
        a.RollbackTo(mark);

        var closed = new System.Collections.Generic.List<ExprId>();
        for (uint i = 10_000; i < 10_300; i++) closed.Add(a.BVar(i));
        ExprId open = a.App(a.FVar(3), ty);
        for (uint i = 20_000; i < 20_300; i++) closed.Add(a.Lam(NameId.Anonymous, ty, a.BVar(i)));

        foreach (ExprId e in closed) Assert.Equal(0u, a.MaxFVarPlus1(e));
        Assert.Equal(4u, a.MaxFVarPlus1(open));
        Assert.Equal(4u, a.MaxFVarPlus1(a.Lam(NameId.Anonymous, open, a.BVar(0))));
    }

    [Fact]
    public void Large_rollback_releases_side_blocks_and_shrinks_intern_capacity()
    {
        (ExprArena a, _, _) = Setup(blockShift: 8);
        ExprArena.ArenaMark mark = a.Mark();

        for (uint i = 0; i < 50_000; i++) _ = a.BVar(i);
        ArenaRetention high = a.RetainedBytes;
        a.RollbackTo(mark);
        ArenaRetention first = a.RetainedBytes;

        for (uint i = 50_000; i < 100_000; i++) _ = a.BVar(i);
        a.RollbackTo(mark);
        ArenaRetention second = a.RetainedBytes;

        Assert.Equal(0, a.Count);
        Assert.True(high.NodeBlockBytes > 0);
        Assert.Equal(0, first.NodeBlockBytes);
        Assert.Equal(0, first.MaxFVarBlockBytes);
        Assert.True(first.SpareBlockBytes > 0);
        Assert.True(first.InternSlotBytes < high.InternSlotBytes / 4);
        Assert.Equal(first.TrackedBytes, second.TrackedBytes);
        Assert.True(a.InternResizes > 0);
    }

    [Fact]
    public void One_released_block_pair_is_reused_without_small_rollback_resizes()
    {
        (ExprArena a, _, _) = Setup(blockShift: 8);
        ExprArena.ArenaMark mark = a.Mark();
        for (uint i = 0; i < 128; i++) _ = a.BVar(i);
        a.RollbackTo(mark);

        long allocated = a.BlocksAllocated;
        long resizes = a.InternResizes;
        for (uint i = 128; i < 256; i++) _ = a.BVar(i);

        Assert.Equal(allocated, a.BlocksAllocated);
        Assert.Equal(1, a.BlocksReused);
        Assert.Equal(resizes, a.InternResizes);

        for (uint i = 256; i < 656; i++) _ = a.BVar(i);
        ExprArena.ArenaMark kept = a.Mark();
        long atKept = a.RetainedBytes.InternSlotBytes;
        for (uint i = 656; i < 756; i++) _ = a.BVar(i);
        a.RollbackTo(kept);

        // Both intern tables are still at their smallest, and the rollback resized neither.
        Assert.Equal(atKept, a.RetainedBytes.InternSlotBytes);
        Assert.True(atKept < 3 * 4096L * 4);
        Assert.Equal(resizes, a.InternResizes);
    }

    [Fact]
    public void Scratch_terms_are_found_once_and_discarded_completely_across_nested_marks()
    {
        // Terms made while a mark is open live in a second intern table until the mark is
        // rolled back, or until a later mark moves them into the main one. Whichever table a
        // term is in, building it again must find it, and a rollback must forget it in both:
        // an entry that outlived its term would answer for a different term that reuses its id.
        (ExprArena a, _, NameTable names) = Setup(blockShift: 8);
        ExprId ty = a.Sort(LevelArena.Zero);
        ExprId Term(int i) => a.Let(names.FromParts("x", i.ToString()), ty, a.BVar((uint)i), a.App(a.BVar(0), a.BVar((uint)i + 1)));

        ExprArena.ArenaMark outer = a.Mark();
        var first = new ExprId[300];
        for (int i = 0; i < first.Length; i++) first[i] = Term(i);

        ExprArena.ArenaMark inner = a.Mark();          // moves the first 300 to the main table
        var second = new ExprId[300];
        for (int i = 0; i < second.Length; i++) second[i] = Term(1_000 + i);
        int both = a.Count;
        for (int i = 0; i < first.Length; i++) Assert.Equal(first[i], Term(i));
        for (int i = 0; i < second.Length; i++) Assert.Equal(second[i], Term(1_000 + i));
        Assert.Equal(both, a.Count);

        a.RollbackTo(inner);                            // only the second 300 go
        for (int i = 0; i < first.Length; i++) Assert.Equal(first[i], Term(i));
        Assert.Equal(inner.Nodes, a.Count);

        var other = new ExprId[300];                    // reuse the ids the second 300 had
        for (int i = 0; i < other.Length; i++) other[i] = Term(5_000 + i);
        a.RollbackTo(outer);                            // both tables
        Assert.Equal(outer.Nodes, a.Count);

        var again = new ExprId[300];
        for (int i = 0; i < again.Length; i++) again[i] = Term(1_000 + i);
        int after = a.Count;
        for (int i = 0; i < again.Length; i++)
        {
            Assert.Equal(again[i], Term(1_000 + i));
            Assert.Equal(ExprKind.LetE, a.Kind(again[i]));
            Assert.Equal("x." + (1_000 + i), names.Format(a.BinderName(again[i])));
        }

        Assert.Equal(after, a.Count);
        var rebuilt = new ExprId[first.Length];
        for (int i = 0; i < first.Length; i++) rebuilt[i] = Term(i);
        int settled = a.Count;
        for (int i = 0; i < first.Length; i++) Assert.Equal(rebuilt[i], Term(i));
        Assert.Equal(settled, a.Count);
    }

    [Fact]
    public void Large_rollback_trims_literal_and_binder_side_tables()
    {
        (ExprArena a, _, NameTable names) = Setup(blockShift: 8);
        ExprId type = a.Sort(LevelArena.Zero);
        ExprArena.ArenaMark mark = a.Mark();

        for (int i = 0; i < 5_000; i++)
        {
            _ = a.StrLit($"literal-{i}");
            _ = a.Let(names.FromParts("x", i.ToString()), type, type, a.BVar((uint)i));
        }

        ArenaRetention high = a.RetainedBytes;
        a.RollbackTo(mark);
        ArenaRetention low = a.RetainedBytes;

        Assert.True(high.LiteralSideTableBytes > low.LiteralSideTableBytes);
        Assert.True(high.BinderNameDictionaryBytes > low.BinderNameDictionaryBytes);
    }

    [Fact]
    public void Rollback_discards_literals_and_level_lists_created_since_the_mark()
    {
        var (a, levels, names) = Setup();
        ExprId keptLit = a.NatLit(11UL);
        NameId f = names.FromParts("F");
        ExprId keptConst = a.Const(f, [levels.Literal(1), levels.Literal(2)]);

        ExprArena.ArenaMark mark = a.Mark();

        a.NatLit(987654321UL);
        a.StrLit("scratch");
        a.Const(names.FromParts("G"), [levels.Literal(3), levels.Literal(4), levels.Literal(5)]);

        a.RollbackTo(mark);

        Assert.Equal(keptLit, a.NatLit(11UL));
        Assert.Equal(keptConst, a.Const(f, [levels.Literal(1), levels.Literal(2)]));
        Assert.Equal(mark.Nodes, a.Count);
    }

    [Fact]
    public void Rollback_rejects_a_mark_from_the_future()
    {
        var (a, levels, names) = Setup();
        for (int i = 0; i < 20; i++) Shape(a, names, levels, i);
        ExprArena.ArenaMark ahead = a.Mark();

        var (b, _, _) = Setup();
        Assert.Throws<ArgumentOutOfRangeException>(() => b.RollbackTo(ahead));
    }

    /// <summary>
    /// A run of declarations fills a few blocks and the next fills about as many. All the
    /// blocks a rollback takes out are kept for the nodes made next; keeping one, as was done
    /// before, allocated the rest again after every rollback.
    /// </summary>
    [Fact]
    public void Every_block_a_rollback_takes_out_is_there_for_the_nodes_made_next()
    {
        (ExprArena a, _, _) = Setup(blockShift: 8);
        ExprArena.ArenaMark mark = a.Mark();
        for (uint i = 0; i < 1_000; i++) _ = a.BVar(i);
        long allocated = a.BlocksAllocated;
        Assert.Equal(4, allocated);

        a.RollbackTo(mark);
        Assert.Equal(4L * 256 * 20, a.RetainedBytes.SpareBlockBytes);

        for (int round = 0; round < 10; round++)
        {
            for (uint i = 0; i < 1_000; i++) Assert.Equal(i, a.BVarIndex(a.BVar(i + 1_000u * (uint)round)) - 1_000u * (uint)round);
            Assert.Equal(0, a.RetainedBytes.SpareBlockBytes);
            a.RollbackTo(mark);
        }

        Assert.Equal(allocated, a.BlocksAllocated);
        Assert.Equal(40, a.BlocksReused);
    }

    /// <summary>
    /// One declaration that fills many blocks must not leave them all in reserve for good: a
    /// quarter of the allowance goes with each later rollback that takes blocks out, down to
    /// what those rollbacks need, and none of them allocates meanwhile.
    /// </summary>
    [Fact]
    public void Blocks_kept_after_one_large_rollback_are_given_up_as_smaller_ones_follow()
    {
        (ExprArena a, _, _) = Setup(blockShift: 8);
        ExprArena.ArenaMark mark = a.Mark();
        for (uint i = 0; i < 40 * 256; i++) _ = a.BVar(i);
        a.RollbackTo(mark);
        Assert.Equal(40L * 256 * 20, a.RetainedBytes.SpareBlockBytes);
        long allocated = a.BlocksAllocated;

        long[] kept = new long[12];
        for (int round = 0; round < kept.Length; round++)
        {
            for (uint i = 0; i < 300; i++) _ = a.BVar(i);
            a.RollbackTo(mark);
            kept[round] = a.RetainedBytes.SpareBlockBytes / (256 * 20);
        }

        Assert.Equal([30, 23, 18, 14, 11, 9, 7, 6, 5, 4, 3, 3], kept);
        Assert.Equal(allocated, a.BlocksAllocated);
    }

    /// <summary>
    /// A block's array of free-variable bounds comes back from the reserve holding the bounds
    /// of the nodes it last described. With several arrays in reserve each has to be cleared
    /// below the node it is first needed for, or a closed term reads as holding a variable.
    /// </summary>
    [Fact]
    public void Bounds_arrays_from_the_reserve_do_not_give_closed_terms_the_old_variables()
    {
        (ExprArena a, _, _) = Setup(blockShift: 8);
        ExprArena.ArenaMark mark = a.Mark();
        for (uint i = 0; i < 3 * 256; i++) Assert.Equal(i + 1, a.MaxFVarPlus1(a.FVar(i)));
        a.RollbackTo(mark);

        var closed = new List<ExprId>();
        for (uint i = 0; i < 3 * 256; i++)
        {
            // One node with a variable in the middle of each block calls its array back in.
            if (i % 256 == 128) Assert.Equal(1u, a.MaxFVarPlus1(a.FVar(0)));
            else closed.Add(a.BVar(i));
        }

        foreach (ExprId term in closed)
        {
            Assert.Equal(0u, a.MaxFVarPlus1(term));
            Assert.False(a.HasFVar(term));
        }
    }
}
