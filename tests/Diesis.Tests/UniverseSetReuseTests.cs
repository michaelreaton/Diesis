// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// A judgment cached under one declaration's universe parameters may be reused by a later
/// declaration only when every parameter it names is declared there too. The quick answers for
/// "no parameters" and "the very same set" must not hide the comparison of two different
/// nonempty sets. Each test is paired with a fault that fails it: accepting any pair of
/// nonempty sets, or accepting by set size alone.
/// </summary>
public sealed class UniverseSetReuseTests
{
    private sealed class Fixture
    {
        public NameTable Names { get; } = new();
        public LevelArena Levels { get; } = new();
        public ExprArena Arena { get; }
        public Env Env { get; } = new();
        public TypeChecker Tc { get; }
        public ValueChecker Vc { get; }

        public Fixture()
        {
            Arena = new ExprArena(Levels);
            Tc = new TypeChecker(Env, Arena) { UseValueChecker = true };
            Vc = new ValueChecker(Tc, Env, Arena, Levels);
        }

        public NameId N(string s) => Names.FromParts(s);
        public ExprId Prop => Arena.Sort(LevelArena.Zero);
        public ExprId Type0 => Arena.Sort(Levels.Literal(1));

        /// <summary>A closed term that mentions <paramref name="param"/> and whose type is <c>Type 0</c>.</summary>
        public ExprId Mentioning(NameId param)
        {
            LevelId level = Levels.Param(param);
            return Arena.App(Arena.Lam(N("_"), Arena.Sort(Levels.Succ(level)), Prop), Arena.Sort(level));
        }

        public void Check(string name, NameId[] declared, ExprId value, int order)
            => Vc.CheckDeclaration(
                ConstantKind.Definition, N(name), declared, Type0, value,
                order: order, visibleBelow: int.MaxValue, builtinsMask: 0,
                checkState: null, readableState: 0, cancellation: null, resourceBudget: null,
                nat: null, str: null, natName: NameId.Anonymous, stringName: NameId.Anonymous);
    }

    [Fact]
    public void A_different_nonempty_set_cannot_reuse_a_judgment_that_names_an_absent_parameter()
    {
        var f = new Fixture();
        NameId u = f.N("u"), v = f.N("v");
        ExprId term = f.Mentioning(u);
        f.Check("first", [u], term, order: 0);

        var e = Assert.Throws<TypeCheckException>(() => f.Check("second", [v], term, order: 1));
        Assert.Contains("undeclared universe parameter", e.Message, StringComparison.OrdinalIgnoreCase);
    }

    [Fact]
    public void A_larger_cached_set_cannot_be_reused_by_a_smaller_one()
    {
        var f = new Fixture();
        NameId u = f.N("u"), v = f.N("v");
        ExprId term = f.Mentioning(v);
        f.Check("first", [u, v], term, order: 0);

        // Same size is not enough and neither is a shared member: v is not declared here.
        Assert.Throws<TypeCheckException>(() => f.Check("second", [u], term, order: 1));
    }

    [Fact]
    public void A_cached_judgment_is_reused_by_a_superset_and_by_the_same_set()
    {
        var f = new Fixture();
        NameId u = f.N("u"), v = f.N("v");
        ExprId term = f.Mentioning(u);
        f.Check("first", [u], term, order: 0);

        f.Check("same", [u], term, order: 1);
        f.Check("superset", [v, u], term, order: 2);
        ExprId plain = f.Arena.App(f.Arena.Lam(f.N("_"), f.Type0, f.Prop), f.Prop);
        f.Check("none_named", [], plain, order: 3);
        f.Check("none_named_again", [u], plain, order: 4);
    }

    [Fact]
    public void Rejection_after_a_reused_judgment_leaves_the_session_usable()
    {
        var f = new Fixture();
        NameId u = f.N("u"), v = f.N("v");
        ExprId term = f.Mentioning(u);
        f.Check("first", [u], term, order: 0);
        Assert.Throws<TypeCheckException>(() => f.Check("bad", [v], term, order: 1));
        f.Check("again", [u, v], term, order: 2);
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void Shared_universe_list_is_validated_in_each_declaration_scope(bool applied)
    {
        var f = new Fixture();
        NameId u = f.N("u"), v = f.N("v");
        NameId first = f.N("firstAx"), second = f.N("secondAx");
        ExprId type = applied ? f.Arena.Forall(f.N("_"), f.Type0, f.Type0) : f.Type0;
        f.Tc.AddDeclaration(ConstantKind.Axiom, first, [u], type, null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, second, [u], type, null);

        // A different head keeps both expression and call-link memos out of the way.
        LevelId actual = f.Levels.Succ(f.Levels.Param(u));
        ExprId Instance(NameId name)
        {
            ExprId head = f.Arena.Const(name, [actual]);
            return applied ? f.Arena.App(head, f.Prop) : head;
        }

        ExprId left = Instance(first), right = Instance(second);
        f.Check("valid", [u], left, order: 2);
        var error = Assert.Throws<TypeCheckException>(() => f.Check("invalid", [v], right, order: 3));
        Assert.Contains("undeclared universe parameter", error.Message, StringComparison.OrdinalIgnoreCase);
        f.Check("recovered", [u], right, order: 4);
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void Missing_universe_arguments_are_rejected_for_bare_and_applied_heads(bool applied)
    {
        var f = new Fixture();
        NameId name = f.N("requiresLevel");
        ExprId type = applied ? f.Arena.Forall(f.N("_"), f.Type0, f.Type0) : f.Type0;
        f.Tc.AddDeclaration(ConstantKind.Axiom, name, [f.N("u")], type, null);
        ExprId head = f.Arena.Const(name, []);
        ExprId value = applied ? f.Arena.App(head, f.Prop) : head;
        var error = Assert.Throws<TypeCheckException>(() => f.Check("invalid", [], value, order: 1));
        Assert.Contains("universe", error.Message, StringComparison.OrdinalIgnoreCase);
    }
}
