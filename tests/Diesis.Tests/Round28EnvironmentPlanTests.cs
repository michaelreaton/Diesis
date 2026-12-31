// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Reflection;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// Repeated open applications run as plans over a copy of their environment.
/// The value, its id and the reported failure must match closure evaluation.
/// </summary>
public sealed class Round28EnvironmentPlanTests
{
    private const int Hot = 24;
    private delegate uint Evaluate(ExprId expr, uint env, uint sub);

    private sealed class Fixture
    {
        internal NameTable Names { get; } = new();
        internal LevelArena Levels { get; } = new();
        internal ExprArena Arena { get; }
        internal Env Env { get; } = new();
        internal TypeChecker Tc { get; }
        internal ValueChecker Checker { get; private set; }
        internal ValueStore Store => Checker.StoreForTesting;
        internal Evaluate Eval { get; private set; }

        internal Fixture()
        {
            Arena = new ExprArena(Levels);
            Tc = new TypeChecker(Env, Arena) { UseValueChecker = true };
            Checker = null!;
            Eval = null!;
            Fresh();
        }

        internal void Fresh()
        {
            Checker = new ValueChecker(Tc, Env, Arena, Levels);
            Eval = typeof(ValueChecker).GetMethod("Eval", BindingFlags.Instance | BindingFlags.NonPublic,
                [typeof(ExprId), typeof(uint), typeof(uint)])!.CreateDelegate<Evaluate>(Checker);
            // A session sets the step limit. These calls enter below it.
            new CheckerMember("_burnLimit").SetValue(Checker, long.MaxValue);
        }

        internal ExprId C(string name) => Arena.Const(Names.FromParts(name), ReadOnlySpan<LevelId>.Empty);
        internal ExprId V(uint index) => Arena.BVar(index);
        internal ExprId App(ExprId head, params ExprId[] args)
        {
            foreach (ExprId arg in args) head = Arena.App(head, arg);
            return head;
        }

        internal uint Const(string name) => Store.MkConstMono(Names.FromParts(name));
        internal uint Push(params uint[] outerFirst)
        {
            uint env = ValueStore.EmptyEnv;
            foreach (uint value in outerFirst) env = Store.EnvPush(env, value);
            return env;
        }
    }

    [Fact]
    public void Bindings_copy_every_dense_and_pushed_environment_and_refuse_the_rest()
    {
        var store = new ValueStore(initialCapacity: 2_048);
        var v = new uint[40];
        for (int i = 0; i < v.Length; i++) v[i] = store.MkNatSmall((ulong)i);
        uint frame = store.EnvFrame(v.AsSpan(0, 5));
        uint chain = ValueStore.EmptyEnv, mixed = frame;
        for (int i = 0; i < 12; i++) chain = store.EnvPush(chain, v[10 + i]);
        for (int i = 0; i < 7; i++) mixed = store.EnvPush(mixed, v[25 + i]);
        uint one = store.EnvPush(frame, v[39]);

        // Alternate the environments so primary, secondary and unsynced views all serve.
        for (int round = 0; round < 3; round++)
            foreach ((uint env, int size) in new[] { (frame, 5), (chain, 12), (mixed, 12), (one, 6), (chain, 12) })
                for (int count = 0; count <= size + 2; count++)
                {
                    var copied = new uint[count + 2];
                    copied[0] = copied[^1] = uint.MaxValue;
                    bool read = store.TryReadBindings(env, ref copied[1], count);
                    Assert.Equal(count <= size, read);
                    Assert.Equal(uint.MaxValue, copied[0]);
                    Assert.Equal(uint.MaxValue, copied[^1]);
                    if (!read) continue;
                    for (int i = 0; i < count; i++) Assert.Equal(store.EnvLookup(env, (uint)i), copied[count - i]);
                }

        var sparse = store.EnvFrameSparse([0u, v[1], 9u, v[2]]);
        var target = new uint[10];
        Assert.False(store.TryReadBindings(sparse, ref target[0], 10));
        uint above = store.EnvPush(sparse, v[3]);
        Assert.True(store.TryReadBindings(above, ref target[0], 1));
        Assert.Equal(v[3], target[0]);
        Assert.False(store.TryReadBindings(above, ref target[0], 2));
    }

    [Fact]
    public void A_repeated_application_becomes_a_plan_with_the_same_canonical_values()
    {
        var f = new Fixture();
        ExprId inner = f.App(f.C("g"), f.V(1), f.C("k"));
        ExprId closed = f.App(f.C("g"), f.C("k"), f.C("k"));
        ExprId lambda = f.Arena.Lam(f.Names.FromParts("x"), f.C("T"), f.App(f.C("g"), f.V(0), f.V(3)));
        ExprId pi = f.Arena.Forall(f.Names.FromParts("x"), f.App(f.C("F"), f.V(0)), f.App(f.C("F"), f.V(0), f.V(2)));
        ExprId arrow = f.Arena.Forall(f.Names.FromParts("x"), f.C("T"), f.App(f.C("F"), f.V(1)));
        ExprId root = f.App(f.C("P"), inner, f.V(0), closed, lambda, pi, arrow, f.App(f.C("h"), inner));
        int before = f.Checker.CompiledPlanCountForTesting;
        var seen = new HashSet<uint>();
        uint k = f.Const("k"), g = f.Const("g");
        for (int i = 0; i < Hot; i++)
        {
            uint a = f.Store.MkNatSmall((ulong)i), b = f.Store.MkNatSmall((ulong)(i + 100)), c = f.Store.MkNatSmall((ulong)(i + 200));
            uint env = f.Push(c, b, a);
            uint value = f.Eval(root, env, ValueStore.EmptySub);
            uint gb = f.Store.MkApp(g, [b, k]);
            uint expected = f.Store.MkApp(f.Const("P"),
            [
                gb, a, f.Store.MkApp(g, [k, k]),
                f.Eval(lambda, env, ValueStore.EmptySub), f.Eval(pi, env, ValueStore.EmptySub), f.Eval(arrow, env, ValueStore.EmptySub),
                f.Store.MkApp(f.Const("h"), [gb]),
            ]);
            Assert.Equal(expected, value);
            Assert.Equal(value, f.Eval(root, env, ValueStore.EmptySub));
            Assert.True(seen.Add(value));
        }
        Assert.True(f.Checker.CompiledPlanCountForTesting > before);
    }

    [Fact]
    public void Beta_reducing_applications_keep_closure_evaluation()
    {
        var f = new Fixture();
        ExprId root = f.App(f.C("P"), f.App(f.V(0), f.V(1)));
        ExprId identity = f.Arena.Lam(f.Names.FromParts("x"), f.C("T"), f.V(0));
        uint id = f.Eval(identity, ValueStore.EmptyEnv, ValueStore.EmptySub);
        for (int i = 0; i < Hot; i++)
        {
            uint a = f.Store.MkNatSmall((ulong)i);
            Assert.Equal(f.Store.MkApp(f.Const("P"), [a]), f.Eval(root, f.Push(a, id), ValueStore.EmptySub));
        }
    }

    // The function comes from the environment: one that reduces, one that throws its argument away,
    // one that wants more arguments than it gets, and one that does not reduce. The same term runs
    // as a plan with each of them, and one more variable in between shows that no slot is mixed up.
    [Theory]
    [InlineData(1)]
    [InlineData(2)]
    [InlineData(3)]
    [InlineData(5)]
    public void A_plan_applies_a_function_from_the_environment(int arity)
    {
        var f = new Fixture();
        NameId x = f.Names.FromParts("x");
        ExprId head = f.V(1);
        for (int i = 0; i < arity; i++) head = f.Arena.App(head, i % 2 == 0 ? f.V(0) : f.App(f.C("g"), f.V(2)));
        ExprId root = f.App(f.C("P"), head, f.V(2));
        ExprId Lams(int count, ExprId body)
        {
            for (int i = 0; i < count; i++) body = f.Arena.Lam(x, f.C("T"), body);
            return body;
        }
        ExprId first = Lams(arity, f.App(f.C("q"), f.V((uint)arity - 1), f.V(0)));
        ExprId away = Lams(arity, f.C("k"));
        ExprId longer = Lams(arity + 1, f.App(f.C("q"), f.V((uint)arity), f.V(0)));
        uint Value(ExprId e) => f.Eval(e, ValueStore.EmptyEnv, ValueStore.EmptySub);
        int before = f.Checker.CompiledPlanCountForTesting;
        for (int i = 0; i < 2 * Hot; i++)
        {
            uint a = f.Store.MkNatSmall((ulong)i), c = f.Store.MkNatSmall((ulong)i + 1_000), gc = f.Store.MkApp(f.Const("g"), [c]);
            var args = new uint[arity];
            for (int k = 0; k < arity; k++) args[k] = k % 2 == 0 ? a : gc;
            (uint function, uint applied) = (i % 4) switch
            {
                0 => (Value(first), f.Store.MkApp(f.Const("q"), [args[0], args[^1]])),
                1 => (Value(away), f.Const("k")),
                2 => (f.Const("h"), f.Store.MkApp(f.Const("h"), args)),
                _ => (Value(longer), 0u),
            };
            uint value = f.Eval(root, f.Push(c, function, a), ValueStore.EmptySub);
            if (i % 4 == 3)
            {
                // What is left is a function of one more argument.
                ValNode n = f.Store.Nodes[value];
                Assert.Equal(2u, n.C);
                uint rest = f.Store.SpinePool[(int)n.B];
                Assert.Equal(ValKind.Lam, f.Store.Nodes[rest].Kind);
                Assert.Equal(c, f.Store.SpinePool[(int)n.B + 1]);
                uint end = f.Eval(f.App(f.V(1), f.V(0)), f.Push(rest, c), ValueStore.EmptySub);
                Assert.Equal(f.Store.MkApp(f.Const("q"), [a, c]), end);
            }
            else Assert.Equal(f.Store.MkApp(f.Const("P"), [applied, c]), value);
        }
        Assert.True(f.Checker.CompiledPlanCountForTesting > before);
        var plan = (Array)typeof(ValueChecker).GetField("_envPlans", BindingFlags.Instance | BindingFlags.NonPublic)!.GetValue(f.Checker)!;
        object slot = plan.GetValue((int)(root.Value & (uint)(plan.Length - 1)))!;
        object Get(string name) => slot.GetType().GetField(name, BindingFlags.Instance | BindingFlags.NonPublic)!.GetValue(slot)!;
        Assert.Equal(root.Value, (uint)Get("Expr"));
        Assert.True((int)Get("State") > 0, "the term does not run as a plan");
    }

    [Fact]
    public void A_compiled_plan_respects_the_original_traversal_boundary()
    {
        var f = new Fixture();
        ExprId root = f.App(f.C("P"), f.App(f.C("g"), f.V(0)));
        uint Run(int i) => f.Eval(root, f.Push(f.Store.MkNatSmall((ulong)i)), ValueStore.EmptySub);
        Run(0);
        long before = f.Checker.TraverseStepsThisDeclaration;
        Run(1);
        long ordinary = f.Checker.TraverseStepsThisDeclaration - before;
        Assert.True(ordinary > 1);
        for (int i = 2; i < Hot; i++) Run(i);
        Assert.True(f.Checker.CompiledPlanCountForTesting > 0);

        void Allow(long steps) => typeof(ValueChecker)
            .GetField("_maxTraverseSteps", BindingFlags.Instance | BindingFlags.NonPublic)!
            .SetValue(f.Checker, f.Checker.TraverseStepsThisDeclaration + steps);
        Allow(ordinary);
        Run(Hot);
        CheckerWays.CompareTraverseCeiling(f.Checker);
        Allow(ordinary - 1);
        Assert.Throws<BudgetExceededException>(() => { Run(Hot + 1); CheckerWays.CompareTraverseCeiling(f.Checker); });
    }

    [Fact]
    public void A_hot_application_still_rejects_an_environment_that_is_too_short()
    {
        var f = new Fixture();
        ExprId root = f.App(f.C("P"), f.V(0), f.App(f.C("g"), f.V(2)));
        uint a = f.Store.MkNatSmall(1);
        string cold = Assert.Throws<TypeCheckException>(() => f.Eval(root, f.Push(a, a), ValueStore.EmptySub)).Message;
        f.Fresh();
        for (int i = 0; i < Hot; i++)
            f.Eval(root, f.Push(f.Store.MkNatSmall((ulong)i), f.Store.MkNatSmall(7), f.Store.MkNatSmall(8)), ValueStore.EmptySub);
        a = f.Store.MkNatSmall(1);
        Assert.Equal(cold, Assert.Throws<TypeCheckException>(() => f.Eval(root, f.Push(a, a), ValueStore.EmptySub)).Message);
    }

    [Fact]
    public void A_rollback_that_reuses_an_id_does_not_run_the_old_plan()
    {
        var f = new Fixture();
        foreach (string name in new[] { "T", "a", "b" })
            f.Tc.AddDeclaration(ConstantKind.Axiom, f.Names.FromParts(name), [],
                name == "T" ? f.Arena.Sort(f.Levels.Literal(1)) : f.C("T"), null);
        ExprId t = f.C("T"), a = f.C("a"), b = f.C("b");
        NameId x = f.Names.FromParts("x");
        ExprId arrow = f.Arena.Forall(x, t, t);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.Names.FromParts("g"), [], arrow, null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.Names.FromParts("P"), [], f.Arena.Forall(x, t, f.Arena.Sort(f.Levels.Literal(1))), null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.Names.FromParts("pa"), [], f.App(f.C("P"), f.App(f.C("g"), a)), null);
        ExprId pa = f.C("pa"), wantA = f.App(f.C("P"), f.App(f.C("g"), a)), wantB = f.App(f.C("P"), f.App(f.C("g"), b));
        ExprArena.ArenaMark outer = f.Arena.Mark();
        int serial = 0;
        for (int round = 0; round < 4; round++)
        {
            // The same ids name a body that reads its argument, then one that ignores it.
            bool reads = round % 2 == 0;
            ExprId body = f.App(f.C("P"), f.App(f.C("g"), reads ? f.V(0) : a));
            ExprId family = f.Arena.Lam(x, t, body);
            f.Arena.Mark();
            for (int i = 0; i < Hot; i++)
            {
                f.Tc.AddDeclaration(ConstantKind.Definition, f.Names.FromParts("ok" + serial++), [], f.App(family, a), pa);
                if (reads)
                    Assert.Throws<TypeCheckException>(() => f.Tc.AddDeclaration(
                        ConstantKind.Definition, f.Names.FromParts("bad" + serial++), [], f.App(family, b), pa));
                else
                    f.Tc.AddDeclaration(ConstantKind.Definition, f.Names.FromParts("ok" + serial++), [], f.App(family, b), pa);
            }
            Assert.Throws<TypeCheckException>(() => f.Tc.AddDeclaration(
                ConstantKind.Definition, f.Names.FromParts("bad" + serial++), [], wantB, pa));
            for (int i = 0; i < serial; i++) f.Env.Withdraw(f.Names.FromParts("ok" + i));
            f.Arena.RollbackTo(outer);
        }
    }

    [Fact]
    public void Direct_eval_after_rollback_forgets_a_plan_for_a_reused_id()
    {
        var f = new Fixture();
        ExprId p = f.C("P"), g = f.C("g");
        f.V(0); f.V(1);
        ExprArena.ArenaMark mark = f.Arena.Mark();
        ExprId Build(uint index) => f.App(p, f.App(g, f.V(index)));
        MethodInfo reset = typeof(ValueChecker).GetMethod("ResetPrograms", BindingFlags.Instance | BindingFlags.NonPublic)!;
        reset.Invoke(f.Checker, null);
        ExprId first = Build(0);
        ExprId scratch = f.App(p, f.V(0));
        for (int i = 0; i < Hot; i++)
            f.Eval(scratch, f.Push(f.Store.MkNatSmall(50), f.Store.MkNatSmall((ulong)(i + 1000))), ValueStore.EmptySub);
        Assert.Equal(0, f.Checker.CompiledPlanCountForTesting);
        // Scratch syntax never compiles. A second mark makes the rest permanent.
        f.Arena.Mark();
        for (int i = 0; i < Hot; i++)
            f.Eval(first, f.Push(f.Store.MkNatSmall(50), f.Store.MkNatSmall((ulong)i)), ValueStore.EmptySub);
        Assert.True(f.Checker.CompiledPlanCountForTesting > 0);
        f.Arena.RollbackTo(mark);
        ExprId second = Build(1);
        Assert.Equal(first, second);
        // Every entry to the checker resets the session and revalidates its code.
        f.Store.ResetSession();
        reset.Invoke(f.Checker, null);
        uint outer = f.Store.MkNatSmall(50), inner = f.Store.MkNatSmall(3);
        Assert.Equal(f.Store.MkApp(f.Const("P"), [f.Store.MkApp(f.Const("g"), [outer])]),
            f.Eval(second, f.Push(outer, inner), ValueStore.EmptySub));
    }
}
