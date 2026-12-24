// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using Xunit;

namespace Diesis.Tests;

public sealed class SubstMemoTests
{
    private static (ExprArena Arena, NameTable Names) Setup()
    {
        Subst.ResourceBudget = null;
        var names = new NameTable();
        return (new ExprArena(new LevelArena()), names);
    }

    [Fact]
    public void Memoized_multi_instantiate_matches_unmemoized_tree_semantics_on_shared_dag()
    {
        (ExprArena a, NameTable names) = Setup();
        ExprId x = a.Const(names.FromParts("x"), ReadOnlySpan<LevelId>.Empty);
        ExprId y = a.Const(names.FromParts("y"), ReadOnlySpan<LevelId>.Empty);

        ExprId shared = a.App(a.BVar(0), a.BVar(2));
        ExprId dag = shared;
        for (int i = 0; i < 12; i++)
            dag = a.App(dag, dag);

        ExprId expected = InstantiateWithoutMemo(a, dag, [x, y]);
        long hitsBefore = Subst.InstantiateMemoHits;

        ExprId actual = Subst.Instantiate(a, dag, [x, y]);

        Assert.Equal(expected, actual);
        Assert.True(Subst.InstantiateMemoHits - hitsBefore >= 12);
    }

    [Fact]
    public void Memo_key_distinguishes_the_same_node_at_different_binder_depths()
    {
        (ExprArena a, NameTable names) = Setup();
        ExprId type = a.Sort(LevelArena.Zero);
        ExprId x = a.Const(names.FromParts("x"), ReadOnlySpan<LevelId>.Empty);
        ExprId y = a.Const(names.FromParts("y"), ReadOnlySpan<LevelId>.Empty);

        ExprId shared = a.BVar(1);
        ExprId body = a.App(shared, a.Lam(names.FromParts("z"), type, shared));

        ExprId actual = Subst.Instantiate(a, body, [x, y]);
        ExprId expected = a.App(y, a.Lam(names.FromParts("z"), type, x));

        Assert.Equal(expected, actual);
    }

    [Fact]
    public void Shared_dag_instantiation_is_linear_and_covers_substitution_and_renumbering()
    {
        const int Depth = 512;

        (ExprArena a, NameTable names) = Setup();
        ExprId x = a.Const(names.FromParts("x"), ReadOnlySpan<LevelId>.Empty);
        ExprId y = a.Const(names.FromParts("y"), ReadOnlySpan<LevelId>.Empty);

        // #0 is substituted and #2 is renumbered to #0 after the two-argument window.
        ExprId dag = a.App(a.BVar(0), a.BVar(2));
        ExprId expected = a.App(x, a.BVar(0));
        for (int i = 0; i < Depth; i++)
        {
            dag = a.App(dag, dag);
            expected = a.App(expected, expected);
        }

        long stepsBefore = Subst.TraverseSteps;
        long hitsBefore = Subst.InstantiateMemoHits;
        ExprId actual = Subst.Instantiate(a, dag, [x, y]);
        long steps = Subst.TraverseSteps - stepsBefore;
        long hits = Subst.InstantiateMemoHits - hitsBefore;

        Assert.Equal(expected, actual);
        Assert.Equal(Depth, hits);
        Assert.Equal(3L * Depth + 4, steps);
    }

    [Fact]
    public void Instantiate1_lazily_collapses_a_pathological_shared_dag()
    {
        const int Depth = 64;

        (ExprArena a, NameTable names) = Setup();
        ExprId x = a.Const(names.FromParts("x"), ReadOnlySpan<LevelId>.Empty);

        ExprId dag = a.App(a.BVar(0), a.BVar(1));
        ExprId expected = a.App(x, a.BVar(0));
        for (int i = 0; i < Depth; i++)
        {
            dag = a.App(dag, dag);
            expected = a.App(expected, expected);
        }

        long stepsBefore = Subst.TraverseSteps;
        long hitsBefore = Subst.Instantiate1MemoHits;
        ExprId actual = Subst.Instantiate1(a, dag, x);
        long steps = Subst.TraverseSteps - stepsBefore;
        long hits = Subst.Instantiate1MemoHits - hitsBefore;

        Assert.Equal(expected, actual);
        Assert.True(hits > 0);
        // Activation occurs at visit 4,096; already-scheduled DFS siblings still have to drain.
        // The result stays bounded below twice the threshold instead of expanding 2^64 leaves.
        Assert.InRange(steps, 4_096, 8_192);
    }

    [Fact]
    public void Small_Instantiate1_does_not_activate_a_memo()
    {
        (ExprArena a, NameTable names) = Setup();
        ExprId x = a.Const(names.FromParts("x"), ReadOnlySpan<LevelId>.Empty);
        ExprId body = a.App(a.BVar(0), a.BVar(1));
        long hitsBefore = Subst.Instantiate1MemoHits;

        Assert.Equal(a.App(x, a.BVar(0)), Subst.Instantiate1(a, body, x));
        Assert.Equal(hitsBefore, Subst.Instantiate1MemoHits);
    }

    [Fact]
    public void Small_repeated_instantiation_does_not_release_or_grow_retained_pool()
    {
        (ExprArena a, NameTable names) = Setup();
        ExprId x = a.Const(names.FromParts("x"), ReadOnlySpan<LevelId>.Empty);
        ExprId body = a.App(a.BVar(0), a.BVar(1));

        long releasesBefore = Subst.PoolReleases;
        long trimsBefore = Subst.PoolTrims;
        Subst.Instantiate1(a, body, x);
        SubstRetention first = Subst.RetainedBytes;

        Subst.Instantiate1(a, body, x);
        SubstRetention second = Subst.RetainedBytes;

        Assert.Equal(releasesBefore, Subst.PoolReleases);
        Assert.Equal(trimsBefore, Subst.PoolTrims);
        Assert.Equal(first, second);
    }

    [Fact]
    public void Large_shared_dag_releases_high_water_pool_and_repeats_steadily()
    {
        const int WarmDepth = 300_000;
        const int Depth = 1_000_000;
        (ExprArena a, NameTable names) = Setup();
        ExprId x = a.Const(names.FromParts("x"), ReadOnlySpan<LevelId>.Empty);
        ExprId y = a.Const(names.FromParts("y"), ReadOnlySpan<LevelId>.Empty);

        ExprId warmDag = a.App(a.BVar(0), a.BVar(2));
        for (int i = 0; i < WarmDepth; i++)
            warmDag = a.App(warmDag, warmDag);
        Subst.Instantiate(a, warmDag, [x, y]);

        SubstRetention before = Subst.RetainedBytes;
        Assert.True(
            before.TrackedBytes >= 8 * 1024 * 1024,
            $"warm traversal retained only {before.TrackedBytes} bytes before cleanup");

        long trimsBefore = Subst.PoolTrims;
        Subst.TrimRetainedPools();
        SubstRetention trimmed = Subst.RetainedBytes;
        Assert.True(Subst.PoolTrims > trimsBefore);
        Assert.True(
            trimmed.TrackedBytes < 8 * 1024 * 1024,
            $"medium traversal retained {trimmed.TrackedBytes} bytes after cleanup");
        Assert.True(trimmed.WorkStackBytes <= 8L * 16_384 * 12);
        Assert.True(trimmed.ResultStackBytes <= 8L * 16_384 * 4);
        Assert.True(trimmed.MemoBytes <= 8L * 4_096 * 32);

        ExprId dag = a.App(a.BVar(0), a.BVar(2));
        ExprId expected = a.App(x, a.BVar(0));
        for (int i = 0; i < Depth; i++)
        {
            dag = a.App(dag, dag);
            expected = a.App(expected, expected);
        }

        long releasesBefore = Subst.PoolReleases;
        long stepsBefore = Subst.TraverseSteps;
        ExprId first = Subst.Instantiate(a, dag, [x, y]);
        long firstSteps = Subst.TraverseSteps - stepsBefore;
        SubstRetention after = Subst.RetainedBytes;

        Assert.Equal(expected, first);
        Assert.Equal(3L * Depth + 4, firstSteps);
        Assert.True(Subst.PoolReleases > releasesBefore);
        Assert.True(
            after.TrackedBytes <= before.TrackedBytes,
            $"large traversal retained {after.TrackedBytes} bytes after starting at {before.TrackedBytes}");

        stepsBefore = Subst.TraverseSteps;
        ExprId second = Subst.Instantiate(a, dag, [x, y]);
        long secondSteps = Subst.TraverseSteps - stepsBefore;
        SubstRetention repeated = Subst.RetainedBytes;

        Assert.Equal(first, second);
        Assert.Equal(firstSteps, secondSteps);
        Assert.Equal(after.TrackedBytes, repeated.TrackedBytes);
        Assert.Equal(after.PooledSlots, repeated.PooledSlots);
        Assert.Equal(releasesBefore + 2, repeated.PoolReleases);
        Assert.Equal(after.PoolTrims, repeated.PoolTrims);
    }

    [Fact]
    public void Lift_lazily_collapses_a_pathological_shared_dag()
    {
        const int Depth = 64;

        (ExprArena a, _) = Setup();
        ExprId dag = a.App(a.BVar(0), a.BVar(1));
        ExprId expected = a.App(a.BVar(1), a.BVar(2));
        for (int i = 0; i < Depth; i++)
        {
            dag = a.App(dag, dag);
            expected = a.App(expected, expected);
        }

        long stepsBefore = Subst.TraverseSteps;
        long hitsBefore = Subst.LiftMemoHits;
        ExprId actual = Subst.Lift(a, dag, 1);
        long steps = Subst.TraverseSteps - stepsBefore;

        Assert.Equal(expected, actual);
        Assert.True(Subst.LiftMemoHits - hitsBefore > 0);
        Assert.InRange(steps, 4_096, 8_192);
    }

    [Fact]
    public void Abstract_lazily_collapses_a_pathological_shared_dag()
    {
        const int Depth = 64;

        (ExprArena a, _) = Setup();
        ExprId dag = a.App(a.FVar(11), a.FVar(12));
        ExprId expected = a.App(a.BVar(0), a.FVar(12));
        for (int i = 0; i < Depth; i++)
        {
            dag = a.App(dag, dag);
            expected = a.App(expected, expected);
        }

        long stepsBefore = Subst.TraverseSteps;
        long hitsBefore = Subst.AbstractMemoHits;
        ExprId actual = Subst.Abstract(a, dag, [11]);
        long steps = Subst.TraverseSteps - stepsBefore;

        Assert.Equal(expected, actual);
        Assert.True(Subst.AbstractMemoHits - hitsBefore > 0);
        Assert.InRange(steps, 4_096, 8_192);
    }

    [Fact]
    public void Nested_lift_does_not_corrupt_the_outer_memo_or_stacks()
    {
        (ExprArena a, NameTable names) = Setup();
        ExprId type = a.Sort(LevelArena.Zero);
        ExprId unused = a.Const(names.FromParts("unused"), ReadOnlySpan<LevelId>.Empty);

        // At depth 1, #1 is replaced by arg0. Arg0 has loose variables, so replacement enters
        // a nested Lift traversal while the outer memoized Instantiate traversal is suspended.
        ExprId arg0 = a.App(a.BVar(0), a.BVar(2));
        ExprId shared = a.App(a.BVar(1), a.BVar(3));
        ExprId body = a.Lam(names.FromParts("z"), type, a.App(shared, shared));

        ExprId liftedArg = a.App(a.BVar(1), a.BVar(3));
        ExprId replaced = a.App(liftedArg, a.BVar(1));
        ExprId expected = a.Lam(names.FromParts("z"), type, a.App(replaced, replaced));

        Assert.Equal(expected, Subst.Instantiate(a, body, [arg0, unused]));
    }

    [Fact]
    public void Suspended_children_keep_their_own_depth_and_order()
    {
        (ExprArena a, NameTable names) = Setup();
        ExprId zero = a.Sort(LevelArena.Zero);
        Assert.Equal(0u, zero.Value);
        ExprId pair = a.App(a.BVar(2), a.BVar(1));
        ExprId nested = a.Lam(names.FromParts("x"), a.BVar(0),
            a.Forall(names.FromParts("y"), pair,
                a.Proj(names.FromParts("R"), 3, a.App(pair, a.BVar(3))), BinderInfo.Implicit),
            BinderInfo.StrictImplicit);
        ExprId root = a.Let(names.FromParts("z"), a.BVar(0), a.BVar(1), a.App(nested, pair));

        // Both the first and the second child can legitimately return id zero.
        ExprId[] args = [zero, a.BVar(1), a.BVar(0)];
        Assert.Equal(InstantiateWithoutMemo(a, root, args), Subst.Instantiate(a, root, args));
        ExprId[] other = [pair, zero, a.BVar(2)];
        Assert.Equal(InstantiateWithoutMemo(a, root, other), Subst.Instantiate(a, root, other));
        Assert.Equal(InstantiateWithoutMemo(a, root, args), Subst.Instantiate(a, root, args));
    }

    [Fact]
    public void A_repeated_argument_under_a_binder_is_lifted_only_once()
    {
        (ExprArena a, NameTable names) = Setup();
        ExprId sort = a.Sort(LevelArena.Zero);
        ExprId v = a.BVar(1);
        ExprId body = a.Lam(names.FromParts("x"), sort, a.App(v, v));
        ExprId arg = a.App(a.BVar(0), v);
        ExprId lifted = a.App(v, a.BVar(2));
        long before = Subst.StepsLift;
        ExprId result = Subst.Instantiate(a, body, [arg, sort]);
        Assert.Equal(a.Lam(names.FromParts("x"), sort, a.App(lifted, lifted)), result);
        Assert.Equal(4, Subst.StepsLift - before);
    }

    private static ExprId InstantiateWithoutMemo(ExprArena a, ExprId node, ExprId[] args, int depth = 0)
    {
        if (a.LooseBVars(node) <= (uint)depth)
            return node;

        if (a.Kind(node) == ExprKind.BVar)
        {
            uint index = a.BVarIndex(node);
            if (index < (uint)depth)
                return node;
            if (index - (uint)depth < (uint)args.Length)
                return Subst.Lift(a, args[index - (uint)depth], depth);
            return a.BVar(index - (uint)args.Length);
        }

        return a.Kind(node) switch
        {
            ExprKind.App => a.App(
                InstantiateWithoutMemo(a, a.AppFn(node), args, depth),
                InstantiateWithoutMemo(a, a.AppArg(node), args, depth)),
            ExprKind.Lam => a.Lam(
                a.BinderName(node),
                InstantiateWithoutMemo(a, a.BindingDomain(node), args, depth),
                InstantiateWithoutMemo(a, a.BindingBody(node), args, depth + 1),
                a.Binder(node)),
            ExprKind.ForallE => a.Forall(
                a.BinderName(node),
                InstantiateWithoutMemo(a, a.BindingDomain(node), args, depth),
                InstantiateWithoutMemo(a, a.BindingBody(node), args, depth + 1),
                a.Binder(node)),
            ExprKind.LetE => a.Let(
                a.BinderName(node),
                InstantiateWithoutMemo(a, a.LetType(node), args, depth),
                InstantiateWithoutMemo(a, a.LetValue(node), args, depth),
                InstantiateWithoutMemo(a, a.LetBody(node), args, depth + 1)),
            ExprKind.Proj => a.Proj(
                a.ProjStruct(node),
                a.ProjIndex(node),
                InstantiateWithoutMemo(a, a.ProjExpr(node), args, depth)),
            _ => node,
        };
    }
}
