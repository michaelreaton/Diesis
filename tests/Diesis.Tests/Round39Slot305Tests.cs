// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Reflection;
using Xunit;
using static Diesis.Tests.TermArrays;

namespace Diesis.Tests;

/// <summary>
/// An open application that is only checked leaves its judgment in a flat slot the first time,
/// also when it captures one or two values. These cases repeat such a term where the judgment
/// holds and where it must not answer.
/// </summary>
public sealed class Round39Slot305Tests
{
    private sealed class World
    {
        private readonly NameTable _names = new();
        private readonly LevelArena _levels = new();
        private readonly ExprArena _arena;
        private readonly Env _env = new();
        private readonly int _captures;
        private int _next;

        internal TypeChecker Checker { get; }
        internal ExprId Term { get; }
        internal ExprId Leveled { get; }

        // use : A -> A and use2 : A -> A -> A only check their arguments. f takes as many of A as
        // the term captures, and so does g.{u}.
        internal World(int captures, bool loaded)
        {
            _captures = captures;
            _arena = new ExprArena(_levels, blockShift: 8);
            Checker = new TypeChecker(_env, _arena) { UseValueChecker = true };
            if (loaded) _arena.BeginBulkLoad();
            ExprId type = _arena.Sort(_levels.Literal(1));
            ExprId f = C("f"), g = _arena.Const(N("g"), [_levels.Param(N("u"))]);
            for (int i = captures - 1; i >= 0; i--)
            {
                f = _arena.App(f, V(i));
                g = _arena.App(g, V(i));
            }
            Term = f;
            Leveled = _arena.App(C("use"), g);
            (ExprId Type, ExprId Value)[] cases =
            [
                Case(A, A, Use(Term)), Case(A, A, Twice(Term)), Case(B, A, Use(Term)), Case(A, B, Use(Term)),
                Case(A, A, Leveled),
            ];
            if (loaded)
            {
                while (!_arena.FillsBlocks()) V(0);
                _arena.EndBulkLoad();
                Assert.True(_arena.CompactLoadedBlocks());
            }
            Cases = cases;
            Axiom("A", type);
            Axiom("B", type);
            Axiom("f", Pi(captures));
            Axiom("use", Pi(1));
            Axiom("use2", Pi(2));
            Checker.AddDeclaration(ConstantKind.Axiom, N("g"), [N("u")], Pi(captures), null);
        }

        internal (ExprId Type, ExprId Value)[] Cases { get; }

        private NameId N(string name) => _names.FromParts(name);
        private ExprId V(int index) => _arena.BVar((uint)index);
        private ExprId C(string name) => _arena.Const(N(name), ReadOnlySpan<LevelId>.Empty);
        private ExprId A => C("A");
        private ExprId B => C("B");
        private ExprId Use(ExprId e) => _arena.App(C("use"), e);
        private ExprId Twice(ExprId e) => _arena.App(_arena.App(C("use2"), e), e);
        private void Axiom(string name, ExprId type) => Checker.AddDeclaration(ConstantKind.Axiom, N(name), [], type, null);

        private ExprId Pi(int count)
        {
            ExprId e = A;
            for (int i = 0; i < count; i++) e = _arena.Forall(N("x"), A, e);
            return e;
        }

        // Two binders, whatever the term captures. The first one is of the domain given.
        private (ExprId, ExprId) Case(ExprId outer, ExprId inner, ExprId body)
            => (_arena.Forall(N("x"), outer, _arena.Forall(N("y"), inner, A)),
                _arena.Lam(N("x"), outer, _arena.Lam(N("y"), inner, body)));

        internal void Expect(bool good, int which, params string[] parameters)
        {
            NameId name = N($"case{_next++}");
            (ExprId type, ExprId value) = Cases[which];
            Exception? thrown = Record.Exception(() => Checker.AddDeclaration(
                ConstantKind.Definition, name, Array.ConvertAll(parameters, N), type, value));
            Assert.True(good ? thrown is null : thrown is TypeCheckException, $"{_captures} captures, case {which}: {thrown}");
            Assert.Equal(good, _env.Contains(name));
        }
    }

    private const int Once = 0, Twice = 1, OtherOuter = 2, OtherInner = 3, WithLevel = 4;

    [Theory]
    [InlineData(1, false, false)]
    [InlineData(1, false, true)]
    [InlineData(1, true, false)]
    [InlineData(1, true, true)]
    [InlineData(2, false, false)]
    [InlineData(2, false, true)]
    [InlineData(2, true, false)]
    [InlineData(2, true, true)]
    public void A_captured_value_of_another_type_is_never_answered_by_an_earlier_check(int captures, bool loaded, bool ceiling)
    {
        var w = new World(captures, loaded);
        // A ceiling turns the slot off. Both ways give the same verdicts.
        if (ceiling) w.Checker.MaxTraverseStepsPerDeclaration = 1_000_000;
        // One captured value is the inner variable alone.
        bool outerFree = captures == 1;
        for (int round = 0; round < 3; round++)
        {
            w.Expect(false, OtherInner);
            w.Expect(true, Once);
            w.Expect(false, OtherInner);
            w.Expect(outerFree, OtherOuter);
            w.Expect(true, Twice);
            w.Expect(outerFree, OtherOuter);
            w.Expect(false, OtherInner);
        }
    }

    // The innermost variable is the same one in both functions, since it is the first of its
    // type in each. Only the value further out tells the two environments apart.
    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void The_outer_of_two_captured_values_is_compared_when_the_inner_is_the_same(bool goodFirst)
    {
        var names = new NameTable();
        var levels = new LevelArena();
        var arena = new ExprArena(levels);
        var checker = new TypeChecker(new Env(), arena) { UseValueChecker = true };
        NameId N(string name) => names.FromParts(name);
        ExprId C(string name) => arena.Const(N(name), ReadOnlySpan<LevelId>.Empty);
        ExprId Pi(ExprId domain, ExprId body) => arena.Forall(N("x"), domain, body);
        void Axiom(string name, ExprId type) => checker.AddDeclaration(ConstantKind.Axiom, N(name), [], type, null);
        foreach (string type in new[] { "A", "B", "I" }) Axiom(type, arena.Sort(levels.Literal(1)));
        Axiom("k", Pi(C("A"), Pi(C("I"), C("A"))));
        Axiom("use", Pi(C("A"), C("A")));
        ExprId term = arena.App(C("use"), arena.App(arena.App(C("k"), arena.BVar(1)), arena.BVar(0)));
        int next = 0;
        void Expect(string outer)
        {
            Exception? thrown = Record.Exception(() => checker.AddDeclaration(ConstantKind.Definition, N($"d{next++}"), [],
                Pi(C(outer), Pi(C("I"), C("A"))),
                arena.Lam(N("x"), C(outer), arena.Lam(N("y"), C("I"), term))));
            if (outer == "A") Assert.Null(thrown);
            else Assert.IsType<TypeCheckException>(thrown);
        }
        if (!goodFirst) Expect("B");
        for (int round = 0; round < 3; round++)
        {
            Expect("A");
            Expect("B");
        }
    }

    [Theory]
    [InlineData(1, false)]
    [InlineData(1, true)]
    [InlineData(2, false)]
    [InlineData(2, true)]
    public void A_judgment_made_with_a_universe_parameter_does_not_hold_without_it(int captures, bool loaded)
    {
        var w = new World(captures, loaded);
        w.Expect(false, WithLevel);
        w.Expect(true, WithLevel, "u");
        w.Expect(false, WithLevel);
        w.Expect(false, WithLevel, "v");
        w.Expect(true, WithLevel, "v", "u");
        w.Expect(false, WithLevel);
    }

    // The value checker alone, where a test chooses what is visible and when a session ends.
    private sealed class Rig
    {
        private readonly NameTable _names = new();
        private readonly LevelArena _levels = new();
        private readonly ExprArena _arena;
        private readonly Env _env = new();
        private readonly ExprId _term;
        private readonly int _captures;
        private int _order = 100;

        internal ValueChecker Checker { get; }
        internal int Hidden { get; }

        internal Rig(int captures)
        {
            _captures = captures;
            _arena = new ExprArena(_levels);
            var owner = new TypeChecker(_env, _arena) { UseValueChecker = true };
            void Axiom(string name, ExprId type, params NameId[] parameters)
                => owner.AddDeclaration(ConstantKind.Axiom, N(name), parameters, type, null);
            Axiom("A", _arena.Sort(_levels.Literal(1)));
            Axiom("B", _arena.Sort(_levels.Literal(1)));
            Axiom("use", Pi(A, A));
            ExprId type = A;
            for (int i = 0; i < captures; i++) type = Pi(A, type);
            Axiom("g", type, N("u"));
            Hidden = _env.Find(N("g"))!.Order;
            ExprId term = _arena.Const(N("g"), [_levels.Param(N("u"))]);
            for (int i = captures - 1; i >= 0; i--) term = _arena.App(term, _arena.BVar((uint)i));
            _term = term;
            Checker = new ValueChecker(owner, _env, _arena, _levels);
        }

        private NameId N(string name) => _names.FromParts(name);
        private ExprId C(string name) => _arena.Const(N(name), ReadOnlySpan<LevelId>.Empty);
        private ExprId A => C("A");
        private ExprId Pi(ExprId domain, ExprId body) => _arena.Forall(N("x"), domain, body);

        internal void Mark() => Checker.StoreForTesting.MarkCheckedOpen(_term);
        internal int Judgments => Checker.StoreForTesting.InferCheckOpenExactCount;

        internal void EndSession()
            => typeof(ValueChecker).GetMethod("ResetSessionStore", BindingFlags.Instance | BindingFlags.NonPublic)!
                .CreateDelegate<Action>(Checker)();

        // The term as an argument that is only checked, below as many binders as it captures and
        // so many more, which gives it other values. The innermost domain is the one given.
        internal void Check(int more, string parameter = "u", string innermost = "A", int visible = int.MaxValue, bool useTerm = true)
        {
            ExprId value = _arena.App(C("use"), useTerm ? _term : _arena.BVar(0)), type = A;
            if (!useTerm && innermost != "A") { value = _arena.BVar(0); type = C(innermost); }
            for (int i = 0; i < _captures + more; i++)
            {
                ExprId domain = i == 0 ? C(innermost) : A;
                value = _arena.Lam(N("x"), domain, value);
                type = Pi(domain, type);
            }
            int order = _order++;
            Checker.CheckDeclaration(ConstantKind.Definition, N("test"), [N(parameter)], type, value,
                visible == int.MaxValue ? order : visible, visible, builtinsMask: 0, checkState: null, readableState: 0,
                cancellation: null, resourceBudget: null, nat: null, str: null,
                natName: NameId.Anonymous, stringName: NameId.Anonymous);
        }

        internal static void Refuse(Action check) => Assert.Throws<TypeCheckException>(check);
    }

    [Theory]
    [InlineData(1)]
    [InlineData(2)]
    public void The_first_judgment_moves_to_the_graph_when_other_values_come(int captures)
    {
        var r = new Rig(captures);
        r.Check(0);
        Assert.Equal(0, r.Judgments);
        r.Check(0);
        Assert.Equal(0, r.Judgments);
        // The term and the application around it, each under both environments.
        r.Check(1);
        Assert.Equal(4, r.Judgments);
        r.Check(0);
        r.Check(1);
        Assert.Equal(4, r.Judgments);
    }

    [Theory]
    [InlineData(1, false)]
    [InlineData(1, true)]
    [InlineData(2, false)]
    [InlineData(2, true)]
    public void A_judgment_that_has_moved_still_needs_its_constants_to_be_visible(int captures, bool moved)
    {
        var r = new Rig(captures);
        r.Check(0);
        if (moved) r.Check(1);
        Rig.Refuse(() => r.Check(0, visible: r.Hidden));
    }

    [Theory]
    [InlineData(1, false)]
    [InlineData(1, true)]
    [InlineData(2, false)]
    [InlineData(2, true)]
    public void A_judgment_that_has_moved_still_needs_its_universe_parameters(int captures, bool moved)
    {
        var r = new Rig(captures);
        r.Check(0);
        if (moved) r.Check(1);
        Rig.Refuse(() => r.Check(0, "v"));
    }

    [Theory]
    [InlineData(1)]
    [InlineData(2)]
    public void A_judgment_moves_with_the_values_it_was_made_for(int captures)
    {
        var r = new Rig(captures);
        r.Check(0);
        // The second values are of a wrong type. They must not get the judgment of the first.
        Rig.Refuse(() => r.Check(0, innermost: "B"));
        r.Check(0);
        Rig.Refuse(() => r.Check(1, innermost: "B"));
    }

    [Theory]
    [InlineData(1)]
    [InlineData(2)]
    public void A_judgment_of_an_ended_session_does_not_move(int captures)
    {
        var r = new Rig(captures);
        r.Check(0);
        r.EndSession();
        // The same handles now belong to values of the other type.
        r.Check(0, innermost: "B", useTerm: false);
        r.Mark();
        r.Check(1);
        Assert.Equal(1, r.Judgments);
        Rig.Refuse(() => r.Check(0, innermost: "B"));
    }
}
