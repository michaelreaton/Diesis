// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using Xunit;

namespace Diesis.Tests;

#if DIESIS_V5
/// <summary>
/// Full weak head reduction remembers its result for the first values a chain
/// of steps passes through, not only for the start and the end. Every value
/// remembered this way must agree with a fresh reduction of that value, and a
/// later chain that joins an earlier one must stop at the junction.
/// </summary>
public sealed class WhnfChainMemoTests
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

        // d1 := P, d2 := d1, ... dn := d(n-1)
        public void Chain(string prefix, int length)
        {
            for (int i = 1; i <= length; i++)
                Def(prefix + i, Prop, i == 1 ? C("P") : C(prefix + (i - 1)));
        }

        public ValueChecker Checker() => new(Tc, Env, Arena, Levels);
    }

    private static ExprId Whnf(ValueChecker vc, ExprId e)
    {
        long fuel = TypeChecker.NoLimit;
        return vc.DirectWhnf(e, int.MaxValue, 0, null, 0, null, null, null, null, default, default, ref fuel);
    }

    private static uint Const(ValueChecker vc, Fixture f, string name)
        => vc.StoreForTesting.MkConst(f.N(name), ValueStore.EmptyLevelList);

    [Fact]
    public void The_first_values_of_a_delta_chain_share_the_final_result()
    {
        var f = new Fixture();
        f.Axiom("P", f.Prop);
        f.Chain("d", 6);
        ValueChecker vc = f.Checker();

        Assert.Equal(f.C("P"), Whnf(vc, f.C("d6")));

        ValueStore store = vc.StoreForTesting;
        uint end = Const(vc, f, "P");
        Assert.Equal(end + 1, store.Memos[Const(vc, f, "d6")].WhnfPlus1);
        // Values met on the way, however many are kept, never disagree.
        int kept = 0;
        for (int i = 1; i <= 5; i++)
        {
            uint memo = store.Memos[Const(vc, f, "d" + i)].WhnfPlus1;
            if (memo == 0) continue;
            Assert.Equal(end + 1, memo);
            kept++;
        }
        Assert.True(kept >= 3);
    }

    [Fact]
    public void A_chain_that_joins_an_earlier_one_stops_at_the_junction()
    {
        var f = new Fixture();
        f.Axiom("P", f.Prop);
        f.Chain("d", 6);
        f.Def("e1", f.Prop, f.C("d4"));
        f.Def("e2", f.Prop, f.C("e1"));

        ValueChecker joined = f.Checker();
        Assert.Equal(f.C("P"), Whnf(joined, f.C("d6")));
        long before = joined.FuelBurned;
        Assert.Equal(f.C("P"), Whnf(joined, f.C("e2")));
        long afterJoin = joined.FuelBurned - before;

        ValueChecker alone = f.Checker();
        Assert.Equal(f.C("P"), Whnf(alone, f.C("e2")));
        // The junction d4 is among the first values the earlier chain passed. The rest of
        // the walk would cost about as much as the whole chain does alone.
        Assert.True(afterJoin * 2 < alone.FuelBurned, $"{afterJoin} steps after the earlier chain, {alone.FuelBurned} alone");
    }

    [Fact]
    public void A_chain_through_beta_steps_ends_in_one_result_for_each_kept_value()
    {
        var f = new Fixture();
        f.Axiom("P", f.Prop);
        ExprId id = f.Arena.Lam(f.N("p"), f.Prop, f.Arena.BVar(0));
        f.Def("idf", f.Arrow(f.Prop, f.Prop), id);
        f.Def("h1", f.Prop, f.App(f.C("idf"), f.C("P")));
        f.Def("h2", f.Prop, f.App(f.C("idf"), f.C("h1")));
        f.Def("h3", f.Prop, f.App(f.C("idf"), f.C("h2")));
        ValueChecker vc = f.Checker();

        Assert.Equal(f.C("P"), Whnf(vc, f.C("h3")));

        ValueStore store = vc.StoreForTesting;
        uint end = Const(vc, f, "P");
        uint idf = Const(vc, f, "idf");
        uint[] met =
        [
            Const(vc, f, "h3"), Const(vc, f, "h2"), Const(vc, f, "h1"),
            store.MkApp1(idf, Const(vc, f, "h2")), store.MkApp1(idf, Const(vc, f, "h1")),
            store.MkApp1(idf, end),
        ];
        foreach (uint value in met)
        {
            uint memo = store.Memos[value].WhnfPlus1;
            if (memo != 0) Assert.Equal(end + 1, memo);
        }

        // Each value met also reduces to the same result alone.
        foreach (string name in new[] { "h1", "h2", "h3" })
            Assert.Equal(f.C("P"), Whnf(f.Checker(), f.C(name)));
    }

    [Fact]
    public void A_chain_ending_in_a_stuck_application_shares_that_application()
    {
        var f = new Fixture();
        f.Axiom("P", f.Prop);
        f.Axiom("F", f.Arrow(f.Prop, f.Prop));
        f.Def("a1", f.Prop, f.App(f.C("F"), f.C("P")));
        f.Def("a2", f.Prop, f.C("a1"));
        f.Def("a3", f.Prop, f.C("a2"));
        f.Def("a4", f.Prop, f.C("a3"));
        ValueChecker vc = f.Checker();

        ExprId stuck = f.App(f.C("F"), f.C("P"));
        Assert.Equal(stuck, Whnf(vc, f.C("a4")));

        ValueStore store = vc.StoreForTesting;
        uint end = store.MkApp1(Const(vc, f, "F"), Const(vc, f, "P"));
        Assert.Equal(end + 1, store.Memos[end].WhnfPlus1);
        foreach (string name in new[] { "a4", "a3", "a2", "a1" })
        {
            uint memo = store.Memos[Const(vc, f, name)].WhnfPlus1;
            if (memo != 0) Assert.Equal(end + 1, memo);
        }
        Assert.Equal(stuck, Whnf(vc, f.C("a2")));
    }
}
#endif
