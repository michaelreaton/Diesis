using System;
using System.Threading;
using LeanSharp;
using Xunit;

namespace LeanSharp.Tests;

public sealed class SubstTests
{
    private static (ExprArena Arena, LevelArena Levels, NameTable Names) Setup()
    {
        var names = new NameTable();
        var levels = new LevelArena();
        return (new ExprArena(levels), levels, names);
    }

    [Fact]
    public void Instantiate_replaces_the_outermost_bound_variable()
    {
        (ExprArena a, _, NameTable names) = Setup();
        ExprId ty = a.Sort(LevelArena.Zero);
        ExprId c = a.Const(names.FromParts("c"), ReadOnlySpan<LevelId>.Empty);

        // (fun x => x) c  ~>  c
        ExprId body = a.BVar(0);
        Assert.Equal(c, Subst.Instantiate1(a, body, c));

        // (fun x => f x) c  ~>  f c
        ExprId f = a.Const(names.FromParts("f"), ReadOnlySpan<LevelId>.Empty);
        ExprId applied = a.App(f, a.BVar(0));
        Assert.Equal(a.App(f, c), Subst.Instantiate1(a, applied, c));

        _ = ty;
    }

    [Fact]
    public void Instantiate_closes_the_gap_left_by_the_substituted_variable()
    {
        (ExprArena a, _, NameTable names) = Setup();
        ExprId c = a.Const(names.FromParts("c"), ReadOnlySpan<LevelId>.Empty);

        // #1 sits past the substituted window, so it slides down to #0.
        Assert.Equal(a.BVar(0), Subst.Instantiate1(a, a.BVar(1), c));
        Assert.Equal(a.BVar(2), Subst.Instantiate1(a, a.BVar(3), c));
    }

    [Fact]
    public void Instantiate_does_not_capture_under_binders()
    {
        (ExprArena a, _, NameTable names) = Setup();
        ExprId ty = a.Sort(LevelArena.Zero);

        // Substituting a term containing a loose #0 under one binder must lift it to #1.
        ExprId arg = a.BVar(0);
        ExprId body = a.Lam(names.FromParts("y"), ty, a.BVar(1));   // fun y => <hole>
        ExprId got = Subst.Instantiate1(a, body, arg);

        ExprId expected = a.Lam(names.FromParts("y"), ty, a.BVar(1));
        Assert.Equal(expected, got);
    }

    [Fact]
    public void Instantiate_leaves_closed_terms_untouched()
    {
        (ExprArena a, _, NameTable names) = Setup();
        ExprId ty = a.Sort(LevelArena.Zero);
        ExprId closed = a.Lam(names.FromParts("x"), ty, a.BVar(0));
        ExprId c = a.Const(names.FromParts("c"), ReadOnlySpan<LevelId>.Empty);

        Assert.True(a.IsClosed(closed));
        Assert.Equal(closed, Subst.Instantiate1(a, closed, c));
    }

    [Fact]
    public void Instantiate_with_several_arguments_maps_positionally()
    {
        (ExprArena a, _, NameTable names) = Setup();
        ExprId x = a.Const(names.FromParts("x"), ReadOnlySpan<LevelId>.Empty);
        ExprId y = a.Const(names.FromParts("y"), ReadOnlySpan<LevelId>.Empty);

        // #0 -> x, #1 -> y
        Assert.Equal(x, Subst.Instantiate(a, a.BVar(0), [x, y]));
        Assert.Equal(y, Subst.Instantiate(a, a.BVar(1), [x, y]));
        Assert.Equal(a.BVar(0), Subst.Instantiate(a, a.BVar(2), [x, y]));

        Assert.Equal(a.App(x, y), Subst.Instantiate(a, a.App(a.BVar(0), a.BVar(1)), [x, y]));
    }

    [Fact]
    public void Lift_shifts_only_loose_variables()
    {
        (ExprArena a, _, NameTable names) = Setup();
        ExprId ty = a.Sort(LevelArena.Zero);

        Assert.Equal(a.BVar(3), Subst.Lift(a, a.BVar(0), 3));

        // Bound occurrences are untouched: `fun _ => #0` lifts to itself.
        ExprId identity = a.Lam(names.FromParts("x"), ty, a.BVar(0));
        Assert.Equal(identity, Subst.Lift(a, identity, 5));

        // But a loose one inside a binder shifts.
        ExprId escaping = a.Lam(names.FromParts("x"), ty, a.BVar(1));
        ExprId expected = a.Lam(names.FromParts("x"), ty, a.BVar(3));
        Assert.Equal(expected, Subst.Lift(a, escaping, 2));

        Assert.Equal(escaping, Subst.Lift(a, escaping, 0));
    }

    [Fact]
    public void Abstract_then_instantiate_round_trips()
    {
        (ExprArena a, _, NameTable names) = Setup();
        ExprId f = a.Const(names.FromParts("f"), ReadOnlySpan<LevelId>.Empty);

        ExprId term = a.App(f, a.FVar(11));
        ExprId abstracted = Subst.Abstract(a, term, [11u]);

        Assert.Equal(a.App(f, a.BVar(0)), abstracted);
        Assert.Equal(term, Subst.Instantiate1(a, abstracted, a.FVar(11)));
    }

    [Fact]
    public void Abstract_handles_several_variables_and_ignores_others()
    {
        (ExprArena a, _, NameTable names) = Setup();
        ExprId f = a.Const(names.FromParts("f"), ReadOnlySpan<LevelId>.Empty);

        // Listed innermost-last: the final entry becomes #0.
        ExprId term = a.App(a.App(f, a.FVar(1)), a.FVar(2));
        ExprId abstracted = Subst.Abstract(a, term, [1u, 2u]);
        Assert.Equal(a.App(a.App(f, a.BVar(1)), a.BVar(0)), abstracted);

        // A free variable not in the list survives.
        ExprId other = a.App(f, a.FVar(99));
        Assert.Equal(other, Subst.Abstract(a, other, [1u, 2u]));
    }

    [Fact]
    public void Abstract_descends_into_terms_that_are_closed_for_bound_variables()
    {
        // The skip condition for abstraction is "has no free variable", not "is closed":
        // a term with no loose bvars can still contain the fvar being abstracted.
        (ExprArena a, _, NameTable names) = Setup();
        ExprId ty = a.Sort(LevelArena.Zero);
        ExprId inner = a.Lam(names.FromParts("x"), ty, a.FVar(5));

        Assert.True(a.IsClosed(inner));
        ExprId abstracted = Subst.Abstract(a, inner, [5u]);

        Assert.Equal(a.Lam(names.FromParts("x"), ty, a.BVar(1)), abstracted);
    }

    /// <summary>
    /// The hard gate. A StackOverflowException in .NET is uncatchable and kills the test
    /// process, so this either passes or the whole run dies — which is exactly the signal
    /// wanted.
    /// </summary>
    [Fact]
    public void A_million_deep_term_survives_instantiation()
    {
        const int Depth = 1_000_000;
        Exception? failure = null;

        // Run on a thread with a large stack so that a failure indicates recursion in our
        // traversal rather than merely a tight default stack.
        var thread = new Thread(() =>
        {
            try
            {
                (ExprArena a, _, NameTable names) = Setup();
                ExprId f = a.Const(names.FromParts("f"), ReadOnlySpan<LevelId>.Empty);

                // A left-nested spine ending in a loose bound variable. The loose variable
                // matters: without it the cached loose-bvar range would let the traversal
                // skip the whole term and the test would prove nothing.
                ExprId deep = a.BVar(0);
                for (int i = 0; i < Depth; i++)
                    deep = a.App(f, deep);

                Assert.Equal(1u, a.LooseBVars(deep));

                ExprId c = a.Const(names.FromParts("c"), ReadOnlySpan<LevelId>.Empty);
                ExprId result = Subst.Instantiate1(a, deep, c);

                // The substituted term is the same spine with the hole filled.
                Assert.NotEqual(deep, result);
                Assert.Equal(0u, a.LooseBVars(result));

                // And walking back down finds the constant at the bottom.
                ExprId cursor = result;
                int walked = 0;
                while (a.Kind(cursor) == ExprKind.App) { cursor = a.AppArg(cursor); walked++; }
                Assert.Equal(Depth, walked);
                Assert.Equal(c, cursor);
            }
            catch (Exception ex)
            {
                failure = ex;
            }
        }, maxStackSize: 512 * 1024 * 1024);

        thread.Start();
        thread.Join();

        Assert.Null(failure);
    }
}
