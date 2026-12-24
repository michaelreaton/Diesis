// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using Xunit;

namespace Diesis.Tests;

/// <summary>Application-spine storage remains bounded and semantically transparent.</summary>
public sealed class TypeCheckerSpineTests
{
    private sealed class Fixture
    {
        public NameTable Names { get; } = new();
        public LevelArena Levels { get; } = new();
        public ExprArena Arena { get; }
        public TypeChecker Checker { get; }

        public Fixture()
        {
            Arena = new ExprArena(Levels);
            Checker = new TypeChecker(new Env(), Arena) { UseValueChecker = false };
        }

        public NameId N(string text) => Names.FromParts(text);

        public ExprId C(string text)
            => Arena.Const(N(text), ReadOnlySpan<LevelId>.Empty);
    }

    [Fact]
    public void Multi_argument_beta_reduction_preserves_left_to_right_order()
    {
        var f = new Fixture();
        ExprArena a = f.Arena;
        ExprId prop = a.Sort(LevelArena.Zero);
        ExprId first = f.C("first");
        ExprId second = f.C("second");

        // The body is the outermost variable (index 1 after two binders), so this must reduce
        // to the first argument rather than the last one collected while walking the spine.
        ExprId identityFirst = a.Lam(f.N("x"), prop,
            a.Lam(f.N("y"), prop, a.BVar(1)));
        ExprId application = a.App(a.App(identityFirst, first), second);

        Assert.Equal(first, f.Checker.Whnf(application));
    }

    [Fact]
    public void Deep_application_spines_are_collected_only_when_reduction_needs_arguments()
    {
        var f = new Fixture();
        ExprArena a = f.Arena;
        ExprId head = f.C("head");
        ExprId term = head;
        ExprId identity = a.Lam(f.N("x"), a.Sort(LevelArena.Zero), a.BVar(0));
        ExprId reducible = a.App(identity, head);
        for (int i = 0; i < 5_000; i++)
        {
            ExprId argument = f.C($"arg{i}");
            term = a.App(term, argument);
            reducible = a.App(reducible, argument);
        }

        Assert.Equal(term, f.Checker.Whnf(term));
        Assert.Equal(0, f.Checker.SpineOfArgs);
        Assert.Equal(term, f.Checker.Whnf(reducible));
        Assert.True(f.Checker.SpineOfArgs >= 5_000);
    }

    [Fact]
    public void Nested_spine_walks_do_not_share_mutable_argument_storage()
    {
        var f = new Fixture();
        ExprArena a = f.Arena;
        ExprId prop = a.Sort(LevelArena.Zero);
        ExprId value = f.C("value");
        ExprId identity = a.Lam(f.N("x"), prop, a.BVar(0));
        ExprId reduced = a.App(identity, value);
        ExprId left = a.App(f.C("outer"), reduced);
        ExprId right = a.App(f.C("outer"), value);

        Assert.True(f.Checker.IsDefEq(left, right));
    }

    [Fact]
    public void Type_error_unwinds_spine_storage_for_the_next_check()
    {
        var f = new Fixture();
        ExprArena a = f.Arena;
        ExprId prop = a.Sort(LevelArena.Zero);
        ExprId invalid = a.App(prop, prop);

        Assert.Throws<TypeCheckException>(() => f.Checker.Infer(invalid));

        ExprId first = f.C("first");
        ExprId second = f.C("second");
        ExprId identityFirst = a.Lam(f.N("x"), prop,
            a.Lam(f.N("y"), prop, a.BVar(1)));
        ExprId application = a.App(a.App(identityFirst, first), second);
        Assert.Equal(first, f.Checker.Whnf(application));
    }

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void A_spine_stack_that_grows_under_an_open_walk_keeps_both_walks_intact(bool same)
    {
        // The outer walks over `outer _` stay open while the inner ones take more slots than the
        // stack holds, so the stack is replaced underneath them. Both the arguments compared
        // before the growth and the ones after must still be the terms they were.
        var f = new Fixture();
        ExprArena a = f.Arena;
        ExprId prop = a.Sort(LevelArena.Zero);
        ExprId identity = a.Lam(f.N("x"), prop, a.BVar(0));
        ExprId left = f.C("head"), right = f.C("head");
        for (int i = 0; i < 9_000; i++)
        {
            left = a.App(left, f.C($"arg{i}"));
            right = a.App(right, f.C(!same && i == 8_999 ? "other" : $"arg{i}"));
        }

        ExprId outer = a.App(a.App(f.C("outer"), f.C("first")), a.App(identity, left));
        ExprId expected = a.App(a.App(f.C("outer"), f.C("first")), right);

        Assert.Equal(same, f.Checker.IsDefEq(outer, expected));
        Assert.Equal(same, f.Checker.IsDefEq(expected, outer));
    }
}
