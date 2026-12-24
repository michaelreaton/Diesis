// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

#if DIESIS_V5
using System;
using System.Reflection;
using System.Runtime.CompilerServices;
using System.Threading;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// Compiling an application's plan can stop at the stack limit. The slot it leaves
/// behind must not name a plan, because the first one belongs to another term.
/// </summary>
public sealed class EnvironmentPlanStackLimitTests
{
    private const int Roots = 512;
    private const int Step = 16;
    private const BindingFlags Hidden = BindingFlags.Instance | BindingFlags.NonPublic;
    private delegate uint Evaluate(ExprId expr, uint env, uint sub);

    [Fact]
    public void A_plan_interrupted_at_the_stack_limit_never_runs_another_plan()
    {
        var names = new NameTable();
        var levels = new LevelArena();
        var arena = new ExprArena(levels);
        var env = new Env();
        var tc = new TypeChecker(env, arena) { UseValueChecker = true };
        ExprId C(string name) => arena.Const(names.FromParts(name), ReadOnlySpan<LevelId>.Empty);

        // The first compiled plan builds `other x`.
        ExprId other = arena.App(C("other"), arena.BVar(0));
        var roots = new ExprId[Roots];
        for (int i = 0; i < Roots; i++) roots[i] = arena.App(C("root" + i), arena.App(C("g"), arena.BVar(0)));
        arena.Mark();

        var checker = new ValueChecker(tc, env, arena, levels);
        ValueStore store = checker.StoreForTesting;
        var eval = typeof(ValueChecker).GetMethod("Eval", Hidden, [typeof(ExprId), typeof(uint), typeof(uint)])!
            .CreateDelegate<Evaluate>(checker);
        typeof(ValueChecker).GetField("_burnLimit", Hidden)!.SetValue(checker, long.MaxValue);
        FieldInfo floor = typeof(ValueChecker).GetField("_stackFloor", Hidden)!;
        var plans = (Array)typeof(ValueChecker).GetField("_envPlans", Hidden)!.GetValue(checker)!;
        FieldInfo state = plans.GetType().GetElementType()!.GetField("State", Hidden)!;
        int State(ExprId root) => (int)state.GetValue(plans.GetValue((int)(root.Value & 0xFFFF))!)!;

        uint value = 0;
        uint Visit(ExprId root) => eval(root, store.EnvPush(ValueStore.EmptyEnv, store.MkNatSmall(value++)), ValueStore.EmptySub);
        uint Expected(int i, uint x) => store.MkApp(store.MkConstMono(names.FromParts("root" + i)),
            [store.MkApp(store.MkConstMono(names.FromParts("g")), [store.MkNatSmall(x)])]);

        int interrupted = 0;
        Exception? failure = null;
        var thread = new Thread(() =>
        {
            try
            {
                floor.SetValue(checker, nuint.MaxValue);
                while (State(other) <= 0) Visit(other);
                Assert.Equal(1, State(other));

                // Leave every root one visit short of compiling.
                foreach (ExprId root in roots)
                {
                    do Visit(root); while (State(root) < -1);
                    Assert.Equal(-1, State(root));
                }

                // Find a depth that only just leaves no room, then approach it
                // in small steps, so that some visit gets as far as compiling.
                int used = 0;
                while (Fits(used)) used += 1024;
                used -= Roots / 2 * Step;
                for (int i = 0; i < Roots; i++, used += Step)
                {
                    ExprId root = roots[i];
                    bool threw = false;
                    try { Below(used, () => Visit(root)); }
                    catch (BudgetExceededException) { threw = true; }
                    if (threw && State(root) != -1) interrupted++;

                    for (int again = 0; again < 12; again++)
                    {
                        uint x = value;
                        Assert.Equal(Expected(i, x), Visit(root));
                    }
                }
            }
            catch (Exception ex) { failure = ex; }
        }, maxStackSize: 1024 * 1024);
        thread.Start();
        thread.Join();

        Assert.Null(failure);
        Assert.True(interrupted > 0, "no visit reached the stack limit while compiling");
    }

    private static bool Fits(int bytes)
    {
        bool fits = false;
        Below(bytes, () => fits = RuntimeHelpers.TryEnsureSufficientExecutionStack());
        return fits;
    }

    // Runs the action with that much more of the stack in use.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private static void Below(int bytes, Action action)
    {
        Span<byte> used = stackalloc byte[Math.Max(bytes, Step)];
        used[0] = 1;
        action();
        Assert.Equal(1, used[0]);
    }
}
#endif
