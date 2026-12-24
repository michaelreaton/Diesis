// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using Xunit;

namespace Diesis.Tests;

#if DIESIS_V5
/// <summary>
/// Full weak head reduction remembers its result for every value a chain of
/// steps passes through, not just the first few. A later chain that joins an
/// earlier one deep inside stops there. Values of a reduction that did not
/// finish, or of a nested reduction, never receive another chain's result.
/// </summary>
public sealed class WhnfWholeChainMemoTests
{
    private sealed class Fixture
    {
        public NameTable Names { get; } = new();
        public LevelArena Levels { get; } = new();
        public ExprArena Arena { get; }
        public Env Env { get; } = new();
        public TypeChecker Tc { get; }

        public Fixture()
        {
            Arena = new ExprArena(Levels);
            Tc = new TypeChecker(Env, Arena) { MotiveUniverse = Names.FromParts("u"), UseValueChecker = true };
        }

        public ExprId Prop => Arena.Sort(LevelArena.Zero);
        public NameId N(string s) => Names.FromParts(s);
        public ExprId C(string s) => Arena.Const(N(s), ReadOnlySpan<LevelId>.Empty);
        public ExprId Arrow(ExprId a, ExprId b) => Arena.Forall(N("_"), a, b);
        public ExprId App(ExprId f, ExprId x) => Arena.App(f, x);

        public void Axiom(string name, ExprId type)
            => Tc.AddDeclaration(ConstantKind.Axiom, N(name), [], type, null);

        public void Def(string name, ExprId type, ExprId value)
            => Tc.AddDeclaration(ConstantKind.Definition, N(name), [], type, value);

        // d1 := end, d2 := d1, ... dn := d(n-1)
        public void Chain(string prefix, int length, string end)
        {
            for (int i = 1; i <= length; i++)
                Def(prefix + i, Prop, i == 1 ? C(end) : C(prefix + (i - 1)));
        }

        public ValueChecker Checker() => new(Tc, Env, Arena, Levels);
    }

    private static ExprId Whnf(ValueChecker vc, ExprId e, long fuel = TypeChecker.NoLimit)
        => vc.DirectWhnf(e, int.MaxValue, 0, null, 0, null, null, null, null, default, default, ref fuel);

    private static uint Const(ValueChecker vc, Fixture f, string name)
        => vc.StoreForTesting.MkConst(f.N(name), ValueStore.EmptyLevelList);

    [Fact]
    public void Every_value_of_a_long_delta_chain_shares_the_final_result()
    {
        var f = new Fixture();
        f.Axiom("P", f.Prop);
        f.Chain("d", 40, "P");
        ValueChecker vc = f.Checker();

        Assert.Equal(f.C("P"), Whnf(vc, f.C("d40")));
        Assert.Equal(0, vc.ChainDepthForTesting);

        ValueStore store = vc.StoreForTesting;
        uint end = Const(vc, f, "P");
        for (int i = 1; i <= 40; i++)
            Assert.Equal(end + 1, store.Memos[Const(vc, f, "d" + i)].WhnfPlus1);
    }

    [Fact]
    public void A_chain_joining_deep_inside_an_earlier_one_stops_at_the_junction()
    {
        var f = new Fixture();
        f.Axiom("P", f.Prop);
        f.Chain("d", 30, "P");
        // d20 is the tenth value the chain from d30 passes through.
        f.Def("e1", f.Prop, f.C("d20"));
        f.Def("e2", f.Prop, f.C("e1"));

        ValueChecker joined = f.Checker();
        Assert.Equal(f.C("P"), Whnf(joined, f.C("d30")));
        long before = joined.FuelBurned;
        Assert.Equal(f.C("P"), Whnf(joined, f.C("e2")));
        long afterJoin = joined.FuelBurned - before;

        ValueChecker alone = f.Checker();
        Assert.Equal(f.C("P"), Whnf(alone, f.C("e2")));
        // Alone, the walk passes all twenty values below the junction.
        Assert.True(afterJoin * 4 < alone.FuelBurned, $"{afterJoin} steps after the earlier chain, {alone.FuelBurned} alone");
    }

    [Fact]
    public void A_nested_reduction_of_a_major_premise_keeps_its_own_values()
    {
        var f = new Fixture();
        f.Axiom("P", f.Prop);
        f.Axiom("Q", f.Prop);
        // B : Type with bt and bf. The recursor reduces its major premise in a
        // nested chain while the outer chain is still in progress.
        ExprId b = f.C("B");
        f.Tc.AddInductive(new InductiveDecl(f.N("B"), [], f.Arena.Sort(f.Levels.Literal(1)), 0, 0,
        [
            new ConstructorDecl(f.N("bt"), b),
            new ConstructorDecl(f.N("bf"), b),
        ]), f.N("B.rec"));
        for (int i = 1; i <= 8; i++)
            f.Def("m" + i, b, i == 1 ? f.C("bt") : f.C("m" + (i - 1)));
        ExprId rec = f.Arena.Const(f.N("B.rec"), [f.Levels.Literal(1)]);
        ExprId motive = f.Arena.Lam(f.N("x"), b, f.Prop);
        ExprId select = f.App(f.App(f.App(f.App(rec, motive), f.C("P")), f.C("Q")), f.C("m8"));
        f.Def("a1", f.Prop, select);
        f.Chain("s", 8, "a1");
        ValueChecker vc = f.Checker();

        Assert.Equal(f.C("P"), Whnf(vc, f.C("s8")));
        Assert.Equal(0, vc.ChainDepthForTesting);

        ValueStore store = vc.StoreForTesting;
        uint p = Const(vc, f, "P");
        uint bt = Const(vc, f, "bt");
        Assert.Equal(p + 1, store.Memos[Const(vc, f, "a1")].WhnfPlus1);
        for (int i = 1; i <= 8; i++)
        {
            // The outer chain's values end in P, the nested chain's in bt.
            Assert.Equal(p + 1, store.Memos[Const(vc, f, "s" + i)].WhnfPlus1);
            Assert.Equal(bt + 1, store.Memos[Const(vc, f, "m" + i)].WhnfPlus1);
        }
    }

    [Fact]
    public void A_reduction_stopped_by_the_step_ceiling_records_nothing_for_later_chains()
    {
        var f = new Fixture();
        f.Axiom("P", f.Prop);
        f.Axiom("Q", f.Prop);
        f.Chain("d", 40, "P");
        f.Chain("c", 6, "Q");
        ValueChecker vc = f.Checker();

        Assert.Throws<BudgetExceededException>(() => Whnf(vc, f.C("d40"), fuel: 10));
        Assert.Equal(0, vc.ChainDepthForTesting);

        // A later, unrelated chain on the same checker records only its own values.
        Assert.Equal(f.C("Q"), Whnf(vc, f.C("c6")));
        Assert.Equal(0, vc.ChainDepthForTesting);
        ValueStore store = vc.StoreForTesting;
        uint q = Const(vc, f, "Q");
        for (int i = 1; i <= 40; i++)
        {
            uint memo = store.Memos[Const(vc, f, "d" + i)].WhnfPlus1;
            Assert.NotEqual(q + 1, memo);
        }

        Assert.Equal(f.C("P"), Whnf(vc, f.C("d40")));
        uint p = Const(vc, f, "P");
        for (int i = 1; i <= 40; i++)
            Assert.Equal(p + 1, store.Memos[Const(vc, f, "d" + i)].WhnfPlus1);
    }

    [Fact]
    public void A_chain_longer_than_the_buffer_still_reduces_and_agrees()
    {
        var f = new Fixture();
        f.Axiom("P", f.Prop);
        ValueChecker probe = f.Checker();
        int length = probe.ChainCapacityForTesting + 100;
        f.Chain("d", length, "P");
        ValueChecker vc = f.Checker();

        Assert.Equal(f.C("P"), Whnf(vc, f.C("d" + length)));
        Assert.Equal(0, vc.ChainDepthForTesting);

        ValueStore store = vc.StoreForTesting;
        uint end = Const(vc, f, "P");
        int kept = 0;
        for (int i = 1; i <= length; i++)
        {
            uint memo = store.Memos[Const(vc, f, "d" + i)].WhnfPlus1;
            if (memo == 0) continue;
            Assert.Equal(end + 1, memo);
            kept++;
        }
        Assert.True(kept >= probe.ChainCapacityForTesting);
        // Values past the buffer reduce afresh to the same result.
        Assert.Equal(f.C("P"), Whnf(vc, f.C("d50")));
    }
}
#endif
