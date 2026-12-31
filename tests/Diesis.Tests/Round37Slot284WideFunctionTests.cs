// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Reflection;
using Xunit;
using static Diesis.Tests.TermArrays;

namespace Diesis.Tests;

/// <summary>
/// A function that reads far variables is answered from its last use only for the same term,
/// substitution, environment and session. Each answer is set beside the function that a store
/// makes which was never asked for it before.
/// </summary>
public sealed class Round37Slot284WideFunctionTests
{
    private const BindingFlags Hidden = BindingFlags.Instance | BindingFlags.NonPublic;

    private sealed class Rig
    {
        public readonly NameTable Names = new();
        public readonly LevelArena Levels = new();
        public readonly ExprArena A;
        public readonly ValueStore Store = new();
        public readonly ValueChecker Checker;
        public readonly Func<ExprId, uint, uint, uint> Eval;

        public Rig()
        {
            A = new ExprArena(Levels);
            Checker = new ValueChecker(new TypeChecker(new Env(), A), new Env(), A, Levels, Store);
            Store = Checker; // It has taken over what the store held.
            Type type = typeof(ValueChecker);
            Eval = type.GetMethod("Eval", Hidden)!.CreateDelegate<Func<ExprId, uint, uint, uint>>(Checker);
            type.GetProperty("_fuel", Hidden)!.SetValue(Checker, 1_000_000_000L);
            type.GetField("_maxTraverseSteps", Hidden)!.SetValue(Checker, long.MaxValue);
            Store.Shapes = Checker;
        }

        public NameId N(string s) => Names.FromParts(s);

        // fun (x : Sort level) => g v v .. x, over the variables named.
        public ExprId Function(LevelId level, params int[] read)
        {
            ExprId body = A.Const(N("g"), []);
            foreach (int v in read) body = A.App(body, A.BVar((uint)v + 1));
            return A.Lam(N("x"), A.Sort(level), A.App(body, A.BVar(0)));
        }

        public uint Environment(int count, int changed, string other)
        {
            uint env = ValueStore.EmptyEnv;
            for (int i = count - 1; i >= 0; i--) env = Store.EnvPush(env, Store.MkConstMono(N(i == changed ? other : "v" + i)));
            return env;
        }

        // The function holds each value that its term reads.
        public void Holds(uint function, uint env, int[] read)
        {
            Assert.Equal(ValKind.Lam, Store.Nodes[function].Kind);
            uint frame = Store.Nodes[function].B;
            foreach (int v in read) Assert.Equal(Store.EnvLookup(env, (uint)v), Store.EnvLookup(frame, (uint)v));
        }
    }

    public static IEnumerable<object[]> Supports() =>
    [
        [new[] { 0, 1, 40 }], [new[] { 2, 33, 34, 35, 36 }], [new[] { 0, 5, 9, 30, 62 }], [new[] { 1, 2, 70 }], [new[] { 0, 64, 90, 99 }],
    ];

    [Theory]
    [MemberData(nameof(Supports))]
    public void A_wide_function_is_made_for_its_own_environment(int[] read)
    {
        var r = new Rig();
        ExprId f = r.Function(LevelArena.Zero, read);
        uint env = r.Environment(100, -1, "");
        uint first = r.Eval(f, env, ValueStore.EmptySub);
        r.Holds(first, env, read);
        Assert.Equal(first, r.Eval(f, env, ValueStore.EmptySub));
        for (int i = 0; i < 100; i++)
        {
            uint near = r.Environment(100, i, "w");
            uint made = r.Eval(f, near, ValueStore.EmptySub);
            Assert.Equal(made, r.Eval(f, near, ValueStore.EmptySub));
            r.Holds(made, near, read);
            // Another environment gives another function exactly where the term reads it.
            Assert.Equal(Array.IndexOf(read, i) < 0, made == first);
            Assert.Equal(first, r.Eval(f, env, ValueStore.EmptySub));
        }
    }

    [Fact]
    public void Terms_and_substitutions_that_share_a_place_are_told_apart()
    {
        var r = new Rig();
        int[] read = [0, 1, 40];
        NameId u = r.N("u");
        ExprId f = r.Function(r.Levels.Param(u), read);
        uint env = r.Environment(50, -1, "");
        var made = new HashSet<uint>();
        var subs = new List<uint> { ValueStore.EmptySub };
        for (int i = 0; i < 20; i++) subs.Add(r.Store.InternSub([u], r.Store.InternLevelList([r.Levels.Literal(i)])));
        var known = new Dictionary<uint, uint>();
        for (int round = 0; round < 3; round++)
            foreach (uint sub in subs)
            {
                uint value = r.Eval(f, env, sub);
                Assert.Equal(sub, r.Store.Nodes[value].C);
                if (round == 0) { Assert.True(made.Add(value)); known[sub] = value; }
                else Assert.Equal(known[sub], value);
            }
        // The place is the sum of term and substitution, so some of these terms meet the ones above.
        for (int i = 1; i < 40; i++)
        {
            int[] other = [0, 1, 40 - i % 9, 41 + i % 7];
            ExprId g = r.Function(r.Levels.Param(u), other);
            foreach (uint sub in subs)
            {
                uint value = r.Eval(g, env, sub);
                r.Holds(value, env, other);
                Assert.Equal(g, new ExprId(r.Store.Nodes[value].A));
                Assert.Equal(sub, r.Store.Nodes[value].C);
            }
        }
    }

    // Two keys meet at one place when their sums are a whole table apart.
    [Fact]
    public void Keys_that_meet_at_one_place_are_told_apart()
    {
        ValueStore store = new();
        int length = ((Array)typeof(ValueStore).GetField("_lambdaSlots", Hidden)!.GetValue(store)!).Length;
        var expr = Nth(100);
        store.RememberLambda(expr, 7, 9, 1234);
        Assert.Equal(1234u, store.RecentLambda(expr, 7, 9));
        Assert.Equal(0u, store.RecentLambda(Nth(100 + (uint)length), 7, 9));
        Assert.Equal(0u, store.RecentLambda(expr, 7 + (uint)length, 9));
        Assert.Equal(0u, store.RecentLambda(Nth(101), 6, 9));
        Assert.Equal(0u, store.RecentLambda(expr, 7, 10));
        store.ResetSession();
        Assert.Equal(0u, store.RecentLambda(expr, 7, 9));
    }

    // Environment ids are given out again after a reset.
    [Fact]
    public void Nothing_is_answered_from_an_earlier_session()
    {
        var r = new Rig();
        int[] read = [0, 1, 40];
        ExprId f = r.Function(LevelArena.Zero, read);
        uint same = 0;
        for (int round = 0; round < 4; round++)
        {
            // The environment gets the id of the last one, and its values get others.
            for (int i = 0; i < 60 * (round % 2); i++) r.Store.MkConstMono(r.N("filler" + i));
            uint env = r.Environment(50, round == 0 ? -1 : 40, "w" + round);
            if (round == 0) same = env;
            Assert.Equal(same, env);
            uint value = r.Eval(f, env, ValueStore.EmptySub);
            r.Holds(value, env, read);
            Assert.Equal(value, r.Eval(f, env, ValueStore.EmptySub));
            r.Store.ResetSession();
            r.Store.Shapes = r.Checker;
        }
    }
}
