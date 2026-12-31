// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Reflection;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// Open applications give one canonical value whichever route builds it:
/// the closure walk, a compiled plan or a direct gather, including when two
/// expressions compete for one plan slot.
/// </summary>
public sealed class Round29Slot221EvalTests
{
    private const int Hot = 40;
    private delegate uint Evaluate(ExprId expr, uint env, uint sub);

    private sealed class Fixture
    {
        internal NameTable Names { get; } = new();
        internal LevelArena Levels { get; } = new();
        internal ExprArena Arena { get; }
        internal Env Env { get; } = new();
        internal TypeChecker Tc { get; }
        internal ValueChecker Checker { get; private set; } = null!;
        internal ValueStore Store => Checker.StoreForTesting;
        internal Evaluate Eval { get; private set; } = null!;

        internal Fixture()
        {
            Arena = new ExprArena(Levels);
            Tc = new TypeChecker(Env, Arena) { UseValueChecker = true };
        }

        // Plans compile only for loaded syntax, so build every term first.
        internal void Start()
        {
            Arena.Mark();
            Checker = new ValueChecker(Tc, Env, Arena, Levels);
            Eval = typeof(ValueChecker).GetMethod("Eval", BindingFlags.Instance | BindingFlags.NonPublic,
                [typeof(ExprId), typeof(uint), typeof(uint)])!.CreateDelegate<Evaluate>(Checker);
            Field("_burnLimit").SetValue(Checker, long.MaxValue);
        }

        internal static CheckerMember Field(string name)
            => new(name);

        internal ExprId C(string name) => Arena.Const(Names.FromParts(name), ReadOnlySpan<LevelId>.Empty);
        internal ExprId V(uint index) => Arena.BVar(index);
        internal ExprId App(ExprId head, params ExprId[] args)
        {
            foreach (ExprId arg in args) head = Arena.App(head, arg);
            return head;
        }

        internal uint Const(string name) => Store.MkConstMono(Names.FromParts(name));
        internal uint Nat(int n) => Store.MkNatSmall((ulong)n);
        internal uint Push(params uint[] outerFirst)
        {
            uint env = ValueStore.EmptyEnv;
            foreach (uint value in outerFirst) env = Store.EnvPush(env, value);
            return env;
        }
    }

    [Fact]
    public void Flat_applications_follow_their_bindings_cold_and_hot()
    {
        var f = new Fixture();
        ExprId root = f.App(f.C("g"), f.V(2), f.V(0), f.V(1), f.V(0));
        f.Start();
        var seen = new HashSet<uint>();
        for (int i = 0; i < Hot; i++)
        {
            uint a = f.Nat(i), b = f.Nat(i + 100), c = f.Nat(i + 200);
            uint env = f.Push(c, b, a);
            uint value = f.Eval(root, env, ValueStore.EmptySub);
            Assert.Equal(f.Store.MkApp(f.Const("g"), [c, a, b, a]), value);
            Assert.NotEqual(f.Store.MkApp(f.Const("g"), [a, c, b, c]), value);
            Assert.Equal(value, f.Eval(root, env, ValueStore.EmptySub));
            Assert.True(seen.Add(value));
            // The same bindings held in one frame give the same value.
            Assert.Equal(value, f.Eval(root, f.Store.EnvFrame([a, b, c]), ValueStore.EmptySub));
        }
    }

    [Fact]
    public void Expressions_sharing_a_plan_slot_keep_their_own_values()
    {
        var f = new Fixture();
        ExprId first = f.App(f.C("P"), f.App(f.C("g"), f.V(0)), f.V(1));
        // Pad the arena until the second root has the same low sixteen bits.
        ExprId head = f.C("Q");
        ExprId inner = f.App(f.C("h"), f.V(1));
        ExprId partial = f.App(head, inner);
        uint filler = 1000;
        while (((uint)f.Arena.End & 0xFFFF) != (first.Value & 0xFFFF)) f.V(filler++);
        ExprId second = f.App(partial, f.V(0));
        Assert.Equal(first.Value & 0xFFFF, second.Value & 0xFFFF);
        f.Start();
        for (int i = 0; i < Hot * 4; i++)
        {
            uint a = f.Nat(i), b = f.Nat(i + 1000);
            uint env = f.Push(b, a);
            // Long runs let one expression compile before the other collides.
            ExprId root = (i / Hot) % 2 == 0 || i % 3 == 0 ? first : second;
            uint expected = root == first
                ? f.Store.MkApp(f.Const("P"), [f.Store.MkApp(f.Const("g"), [a]), b])
                : f.Store.MkApp(f.Const("Q"), [f.Store.MkApp(f.Const("h"), [b]), a]);
            Assert.Equal(expected, f.Eval(root, env, ValueStore.EmptySub));
        }

        // The compiled plan still owns the slot after all those collisions.
        var plans = (Array)Fixture.Field("_envPlans").GetValue(f.Checker)!;
        object slot = plans.GetValue((int)(first.Value & 0xFFFF))!;
        const BindingFlags Hidden = BindingFlags.Instance | BindingFlags.NonPublic;
        Assert.Equal(first.Value, (uint)slot.GetType().GetField("Expr", Hidden)!.GetValue(slot)!);
        Assert.True((int)slot.GetType().GetField("State", Hidden)!.GetValue(slot)! > 0);
    }

    [Fact]
    public void A_short_environment_is_rejected_cold_and_hot()
    {
        var f = new Fixture();
        ExprId root = f.App(f.C("g"), f.V(0), f.V(2));
        f.Start();
        uint a = f.Nat(1);
        Assert.Throws<TypeCheckException>(() => f.Eval(root, f.Push(a, a), ValueStore.EmptySub));
        for (int i = 0; i < Hot; i++) f.Eval(root, f.Push(f.Nat(i), f.Nat(7), f.Nat(8)), ValueStore.EmptySub);
        Assert.Throws<TypeCheckException>(() => f.Eval(root, f.Push(a, f.Nat(2)), ValueStore.EmptySub));
    }

    [Fact]
    public void An_explicit_traversal_limit_is_charged_the_same_cold_and_hot()
    {
        var f = new Fixture();
        ExprId root = f.App(f.C("g"), f.V(0), f.V(1));
        f.Start();
        void Allow(long steps) => Fixture.Field("_maxTraverseSteps")
            .SetValue(f.Checker, f.Checker.TraverseStepsThisDeclaration + steps);
        uint Run(int i) => f.Eval(root, f.Push(f.Nat(i), f.Nat(i + 500)), ValueStore.EmptySub);

        Allow(1_000);
        long before = f.Checker.TraverseStepsThisDeclaration;
        Run(0);
        long cold = f.Checker.TraverseStepsThisDeclaration - before;
        for (int i = 1; i < Hot; i++) { Allow(1_000); Run(i); }
        Allow(cold);
        Run(Hot);
        CheckerWays.CompareTraverseCeiling(f.Checker);
        Allow(cold - 1);
        Assert.Throws<BudgetExceededException>(() => { Run(Hot + 1); CheckerWays.CompareTraverseCeiling(f.Checker); });
    }
}
