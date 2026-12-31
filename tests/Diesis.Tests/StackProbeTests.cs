// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// The value checker asks the runtime whether enough stack remains only after the stack has
/// grown past what the last answer covered, and still declines a check that would run out of it.
/// </summary>
public sealed class StackProbeTests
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
            Tc = new TypeChecker(Env, Arena) { UseValueChecker = true };
            Axiom("T", Type0);
            Axiom("a", C("T"));
            Axiom("f", Arrow(C("T"), C("T")));
        }

        public ExprId Type0 => Arena.Sort(Levels.Literal(1));
        public NameId N(string s) => Names.FromParts(s);
        public ExprId C(string s) => Arena.Const(N(s), ReadOnlySpan<LevelId>.Empty);
        public ExprId Arrow(ExprId a, ExprId b) => Arena.Forall(N("_"), a, b);
        public void Axiom(string name, ExprId type)
            => Tc.AddDeclaration(ConstantKind.Axiom, N(name), [], type, null);

        /// <summary>A constant that takes <paramref name="arity"/> arguments of type <c>T</c>, applied to all of them.</summary>
        public ExprId WideApplication(int arity)
        {
            ExprId type = C("T");
            for (int i = 0; i < arity; i++) type = Arrow(C("T"), type);
            Axiom("wide", type);
            ExprId term = C("wide");
            for (int i = 0; i < arity; i++) term = Arena.App(term, C("a"));
            return term;
        }

        /// <summary><c>f (f (… a))</c> with <paramref name="depth"/> applications of <c>f</c>.</summary>
        public ExprId Nested(int depth)
        {
            ExprId term = C("a");
            for (int i = 0; i < depth; i++) term = Arena.App(C("f"), term);
            return term;
        }
    }

    private static ExprId DirectInfer(ValueChecker vc, ExprId term)
    {
        long fuel = TypeChecker.NoLimit;
        return vc.DirectInfer(term, int.MaxValue, 0, null, 0, null, null, null, null, default, default, ref fuel);
    }

    [Fact]
    public void Many_shallow_steps_share_checks_at_the_same_depth()
    {
        var f = new Fixture();
        ExprId term = f.WideApplication(400);
        var vc = new ValueChecker(f.Tc, f.Env, f.Arena, f.Levels);

        DirectInfer(vc, term);

        Assert.True(vc.FuelBurned >= 400, $"only {vc.FuelBurned} steps were taken");
        Assert.InRange(vc.StackChecksWithRuntime, 1, vc.FuelBurned - 1);
    }

    [Fact]
    public void Later_sessions_on_the_same_thread_keep_the_measured_depth()
    {
        var f = new Fixture();
        ExprId term = f.WideApplication(64);
        var vc = new ValueChecker(f.Tc, f.Env, f.Arena, f.Levels);

        DirectInfer(vc, term);
        Assert.True(vc.StackChecksWithRuntime > 0);
        long after = vc.StackChecksWithRuntime;
        for (int session = 2; session <= 3; session++)
        {
            DirectInfer(vc, term);
            Assert.Equal(after, vc.StackChecksWithRuntime);
        }
    }

    [Fact]
    public void Later_declarations_on_the_same_thread_keep_the_measured_depth()
    {
        var f = new Fixture();
        ExprId term = f.WideApplication(64);
        ExprId type = f.C("T");
        var vc = new ValueChecker(f.Tc, f.Env, f.Arena, f.Levels);

        long first = 0;
        for (int i = 1; i <= 3; i++)
        {
            vc.CheckDeclaration(ConstantKind.Definition, f.N("d" + i), [], type, term,
                order: f.Env.NextOrder + i, visibleBelow: int.MaxValue, builtinsMask: 0, checkState: null,
                readableState: 0, cancellation: null, resourceBudget: null, nat: null, str: null,
                natName: default, stringName: default);
            if (i == 1)
            {
                first = vc.StackChecksWithRuntime;
                Assert.True(first > 0);
            }
            else Assert.Equal(first, vc.StackChecksWithRuntime);
        }
    }

    [Fact]
    public void Returning_from_another_thread_asks_the_runtime_again()
    {
        var f = new Fixture();
        ExprId term = f.WideApplication(64);
        var vc = new ValueChecker(f.Tc, f.Env, f.Arena, f.Levels);

        DirectInfer(vc, term);
        long here = vc.StackChecksWithRuntime;
        Assert.Null(OnStackOf(1024 * 1024, () => DirectInfer(vc, term)));
        long there = vc.StackChecksWithRuntime;
        Assert.True(there > here);

        // The watermark now describes the other thread's stack. The first
        // thread measures its own again before relying on any depth.
        DirectInfer(vc, term);
        Assert.True(vc.StackChecksWithRuntime > there);
    }

    [Fact]
    public void A_deep_check_on_a_small_stack_after_a_large_one_is_still_declined()
    {
        var f = new Fixture();
        var vc = new ValueChecker(f.Tc, f.Env, f.Arena, f.Levels);
        ExprId shallow = f.WideApplication(64);
        ExprId deep = f.Nested(300_000);

        // Measure a deep watermark on a large stack first. A later thread with a
        // much smaller stack must not inherit it.
        Assert.Null(OnStackOf(256 * 1024 * 1024, () => DirectInfer(vc, f.Nested(20_000))));
        Exception? thrown = OnStackOf(1024 * 1024, () => DirectInfer(vc, deep));
        Assert.IsType<BudgetExceededException>(thrown);
        Assert.Null(OnStackOf(1024 * 1024, () => DirectInfer(vc, shallow)));
    }

    [Fact]
    public void Steps_deeper_in_the_stack_ask_again_as_the_stack_grows()
    {
        var f = new Fixture();
        var vc = new ValueChecker(f.Tc, f.Env, f.Arena, f.Levels);

        // On a stack of its own: the one of the test runner is too small on Windows for code that is not optimized yet.
        Assert.Null(OnStackOf(64 * 1024 * 1024, () => DirectInfer(vc, f.Nested(2_000))));

        // Each new application level pushes a new caller frame.
        Assert.True(vc.StackChecksWithRuntime >= 2_000,
            $"asked {vc.StackChecksWithRuntime} times in {vc.FuelBurned} steps");
    }

    [Fact]
    public void A_new_thread_checks_its_own_stack()
    {
        var f = new Fixture();
        ExprId term = f.WideApplication(400);
        var vc = new ValueChecker(f.Tc, f.Env, f.Arena, f.Levels);
        DirectInfer(vc, term);
        long before = vc.StackChecksWithRuntime;
        Assert.Null(OnStackOf(1024 * 1024, () => DirectInfer(vc, term)));
        Assert.True(vc.StackChecksWithRuntime > before);
    }

    private static Exception? OnStackOf(int bytes, Action check)
    {
        Exception? thrown = null;
        var thread = new System.Threading.Thread(
            () =>
            {
                try { check(); }
                catch (Exception ex) { thrown = ex; }
            },
            bytes);
        thread.Start();
        thread.Join();
        return thrown;
    }

    /// <summary>Nesting deeper than the stack is declined; a stack overflow would end the process.</summary>
    [Fact]
    public void Nesting_deeper_than_the_stack_is_declined()
    {
        var f = new Fixture();
        ExprId deep = f.Nested(300_000);

        Exception? thrown = OnStackOf(1024 * 1024, () =>
            f.Tc.AddDeclaration(ConstantKind.Definition, f.N("deep"), [], f.C("T"), deep));

        Assert.IsType<BudgetExceededException>(thrown);
        Assert.Contains("stack", thrown.Message, StringComparison.OrdinalIgnoreCase);
    }

    /// <summary>The same stack takes a nesting that fits it: the guard does not fire early.</summary>
    [Fact]
    public void Nesting_that_fits_the_stack_is_accepted()
    {
        var f = new Fixture();
        ExprId shallow = f.Nested(200);

        Exception? thrown = OnStackOf(1024 * 1024, () =>
            f.Tc.AddDeclaration(ConstantKind.Definition, f.N("shallow"), [], f.C("T"), shallow));

        Assert.Null(thrown);
    }

    /// <summary>After a declined declaration the checker still checks the next one.</summary>
    [Fact]
    public void A_declined_declaration_leaves_the_checker_usable()
    {
        var f = new Fixture();
        ExprId deep = f.Nested(300_000);
        ExprId shallow = f.Nested(10);

        Exception? thrown = OnStackOf(1024 * 1024, () =>
        {
            Assert.ThrowsAny<BudgetExceededException>(() =>
                f.Tc.AddDeclaration(ConstantKind.Definition, f.N("deep"), [], f.C("T"), deep));
            f.Tc.AddDeclaration(ConstantKind.Definition, f.N("shallow"), [], f.C("T"), shallow);
        });

        Assert.Null(thrown);
    }
}
