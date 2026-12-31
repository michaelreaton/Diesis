// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using System.Runtime.CompilerServices;

using Xunit;

namespace Diesis.Tests;

/// <summary>
/// The numbers of environments and of closures count in steps, as those of values do. One number
/// names one of them, whichever way it was made and however often the arrays have grown.
/// </summary>
public sealed class EnvironmentAndClosureNumberTests
{
    [Fact]
    public void A_step_is_one_record()
    {
        var store = new ValueStore();
        Assert.Equal(EnvNodes.Step * sizeof(ulong), Unsafe.SizeOf<EnvNode>());
        Assert.Equal(Closures.Step * sizeof(ulong), Unsafe.SizeOf<ValueStore.Closure>());
        Assert.Equal((1, 0), (store.EnvCount, store.GraphCount));
        const int far = 1_001;
        ref EnvNode env = ref store.Envs[far * EnvNodes.Step];
        Assert.True(Unsafe.AreSame(ref env, ref EnvNodes.At(ref store.EnvUnits[0], (nuint)(far * EnvNodes.Step))));
        Assert.True(Unsafe.AreSame(ref env, ref EnvNodes.At(ref store.EnvUnits[0], (nint)(far * EnvNodes.Step))));
        Assert.True(Unsafe.AreSame(ref env, ref store.Envs[(uint)(far * EnvNodes.Step)]));
        Assert.True(Unsafe.AreSame(ref env, ref Unsafe.Add(ref store.Envs[0], far)));
        ref ValueStore.Closure closure = ref store.Graph[far * Closures.Step];
        Assert.True(Unsafe.AreSame(ref closure, ref Closures.At(ref store.ClosureUnits[0], (nuint)(far * Closures.Step))));
        Assert.True(Unsafe.AreSame(ref closure, ref Closures.At(ref store.ClosureUnits[0], (nint)(far * Closures.Step))));
        Assert.True(Unsafe.AreSame(ref closure, ref store.Graph[(uint)(far * Closures.Step)]));
        Assert.True(Unsafe.AreSame(ref closure, ref Unsafe.Add(ref store.Graph[0], far)));
    }

    [Fact]
    public void The_last_numbers_leave_the_highest_bit_free_and_fit_an_array()
    {
        Assert.Equal(Array.MaxLength / 2, EnvNodes.Most);
        Assert.InRange(Closures.Most, (1 << 29) - 16, 1 << 29);
        // The highest bit of an environment says that a closure keeps values in its place.
        Assert.True((long)EnvNodes.Most * EnvNodes.Step <= Array.MaxLength);
        Assert.True((long)Closures.Most * Closures.Step <= Array.MaxLength);
        Assert.True((long)Array.MaxLength < ValueStore.CaptureTag);
    }

    [Fact]
    public void The_graph_grows_to_its_limit_and_its_index_stays_a_power_of_two()
    {
        int length = 2_048, steps = 0;
        while (length < Closures.Most)
        {
            (int graph, int index) = ValueStore.GrownGraph(length);
            Assert.InRange(graph, length + 1, Closures.Most);
            Assert.True(int.IsPow2(index) && index >= graph * 2L && index <= ValueStore.MaxTableSlots);
            Assert.True(graph == Closures.Most || index == graph * 2L);
            length = graph;
            Assert.InRange(++steps, 1, 30);
        }
        Assert.Equal(Closures.Most, length);
    }

    [Fact]
    public void The_environments_grow_to_their_limit_and_not_past_it()
    {
        int length = 64, steps = 0;
        while (length < EnvNodes.Most)
        {
            int next = ValueStore.GrownEnvs(length);
            Assert.InRange(next, length + 1, EnvNodes.Most);
            Assert.True(next == EnvNodes.Most || next >= 2L * length);
            length = next;
            Assert.InRange(++steps, 1, 30);
        }
        Assert.Equal(Array.MaxLength / 2, length);
        Assert.Throws<BudgetExceededException>(() => ValueStore.GrownEnvs(length));
    }

    // The store looks at the number first, so the real limit needs no memory here.
    [Fact]
    public void At_the_real_limit_a_new_environment_is_refused_and_nothing_changes()
    {
        var store = new ValueStore();
        uint a = store.MkNatSmall(1), b = store.MkNatSmall(2), c = store.MkNatSmall(3);
        uint push = store.EnvPush(ValueStore.EmptyEnv, a), second = store.EnvPush(ValueStore.EmptyEnv, b), frame = store.EnvFrame([a, b, c]);
        Array units = store.EnvUnits;
        store.NextEnv = EnvNodes.Most * EnvNodes.Step;
        Assert.Throws<BudgetExceededException>(() => store.EnvPush(push, a));
        Assert.Throws<BudgetExceededException>(() => store.EnvPush(ValueStore.EmptyEnv, c));
        Assert.Throws<BudgetExceededException>(() => store.EnvFrame([c, b, a]));
        Assert.Equal(EnvNodes.Most, store.EnvCount);
        Assert.Same(units, store.EnvUnits);
        Assert.Equal((push, second, frame), (store.EnvPush(ValueStore.EmptyEnv, a), store.EnvPush(ValueStore.EmptyEnv, b), store.EnvFrame([a, b, c])));
    }

    [Fact]
    public void Every_way_to_make_an_environment_takes_one_step_through_many_growths()
    {
        var store = new ValueStore(initialCapacity: 2_048);
        var values = new uint[40_000];
        for (int i = 0; i < values.Length; i++) values[i] = store.MkNatSmall((ulong)i);
        int first = store.EnvUnits.Length;
        uint next = EnvNodes.Step, chain = ValueStore.EmptyEnv;
        uint Fresh(uint env)
        {
            Assert.Equal(next, env);
            next += EnvNodes.Step;
            Assert.Equal(next, (uint)store.NextEnv);
            return env;
        }
        var known = new List<(uint Env, uint Parent, uint Value)>();
        var frames = new List<(uint Env, uint[] Slots)>();
        int refused = 0;
        for (int i = 0; i + 40 < values.Length; i += 10)
        {
            // The first binding of a parent stands in the parent, the others in a table.
            uint parent = chain;
            chain = Fresh(store.EnvPush(parent, values[i]));
            known.Add((chain, parent, values[i]));
            for (int k = 1; k < 3; k++) known.Add((Fresh(store.EnvPush(parent, values[i + k])), parent, values[i + k]));
            // A frame of one value is a push.
            uint[] slots = values[i..(i + 2 + i / 10 % 32)];
            frames.Add((Fresh(store.EnvFrame(slots)), slots));
            uint[] registers = values[(i + 1)..(i + 10)];
            uint staged = store.TryRegisterFrame(registers, (1u << registers.Length) - 1);
            // It makes none where the pool must grow first, and the last register is the first value.
            if (staged == ValueStore.EmptyEnv) refused++;
            else frames.Add((Fresh(staged), [.. registers.Reverse()]));
        }
        Assert.InRange(refused, 0, 20);
        Assert.True(store.EnvUnits.Length >= 8 * first, "the array did not grow often enough");
        Assert.Equal(1 + known.Count + frames.Count, store.EnvCount);
        foreach ((uint env, uint parent, uint value) in known)
        {
            Assert.Equal((parent, value, false), (store.Envs[env].A, store.Envs[env].B, store.Envs[env].IsFrame));
            Assert.Equal(env, store.EnvPush(parent, value));
            Assert.Equal(value, store.EnvLookup(env, 0));
        }
        foreach ((uint env, uint[] slots) in frames)
        {
            Assert.Equal(slots, store.EnvPool.AsSpan((int)store.Envs[env].A, (int)store.Envs[env].B).ToArray());
            Assert.Equal(env, store.EnvFrame(slots));
        }
        Assert.Equal(next, (uint)store.NextEnv);
    }

    private const int Ways = 5;

    private static int Add(ValueStore store, int i, uint env)
    {
        var expr = new ExprId((uint)i + 1);
        switch (i % Ways)
        {
            case 0:
                return store.FindOrAddCaptured(expr.Value, env, 0b11, create: true);
            case 1:
                return store.FindOrAddClosureNoRecent(expr, env, 1);
            case 2:
                return store.FindOrAddClosure(expr, env, 1, ref store.RecentClosure(expr, 1));
            case 3:
                Assert.Equal(0, store.FindClosure(expr, env, 1, out uint bucket));
                return store.AddClosureNoRecent(expr, env, 1, bucket);
            default:
                Assert.Equal(0, store.FindClosure(expr, env, 1, out uint place));
                return store.AddClosure(expr, env, 1, place);
        }
    }

    // A graph is full at each of its lengths. The shift lets each way of adding meet that moment.
    [Theory]
    [InlineData(0)]
    [InlineData(1)]
    [InlineData(2)]
    [InlineData(3)]
    [InlineData(4)]
    public void Every_way_to_add_a_closure_takes_one_step_through_many_growths(int shift)
    {
        var store = new ValueStore();
        uint value = store.MkNatSmall(1), other = store.MkNatSmall(2);
        uint env = store.EnvPush(store.EnvPush(ValueStore.EmptyEnv, value), other);
        const int count = 40_000;
        int growths = 0, length = store.Graph.Length;
        for (int i = 0; i < count; i++)
        {
            Assert.Equal((i + 1) * Closures.Step, Add(store, i + shift, env));
            Assert.Equal((i + 1, (i + 1) * Closures.Step), (store.GraphCount, store.LastClosure));
            if (store.Graph.Length == length) continue;
            // One place stays free for the closure with the number zero.
            Assert.Equal(length, i + 1);
            length = store.Graph.Length;
            growths++;
        }
        Assert.True(growths >= 2, "the graph did not grow often enough");
        for (int i = 0; i < count; i++)
        {
            int id = (i + 1) * Closures.Step;
            Assert.Equal((uint)(i + shift) + 1, store.Graph[id].Expr);
            Assert.Equal(id, (i + shift) % Ways == 0
                ? store.FindOrAddCaptured((uint)(i + shift) + 1, env, 0b11, create: false)
                : store.FindClosure(new ExprId((uint)(i + shift) + 1), env, 1, out _));
        }
        Assert.Equal(count, store.GraphCount);
    }

    // After few closures only their places are cleared, after many the whole tables. Each round begins with
    // another way to add one, so that the first closure too is once in both tables.
    [Theory]
    [InlineData(1)]
    [InlineData(2)]
    [InlineData(200)]
    [InlineData(2_000)]
    [InlineData(20_000)]
    public void A_reset_forgets_every_closure(int count)
    {
        var store = new ValueStore();
        for (int round = 0; round < 3; round++)
        {
            uint env = store.EnvPush(store.EnvPush(ValueStore.EmptyEnv, store.MkNatSmall(1)), store.MkNatSmall(2));
            for (int i = 0; i < count; i++) Assert.Equal((i + 1) * Closures.Step, Add(store, i + round, env));
            if (round == 0) store.ResetForCompaction();
            else store.ResetSession();
            Assert.Equal(0, store.GraphCount);
            foreach (string name in (string[])["_graphIndex", "_recentClosure"])
            {
                var table = (int[])typeof(ValueStore).GetField(name, BindingFlags.Instance | BindingFlags.NonPublic)!.GetValue(store)!;
                Assert.Equal(-1, table.AsSpan().IndexOfAnyExcept(0));
            }
        }
    }
}
