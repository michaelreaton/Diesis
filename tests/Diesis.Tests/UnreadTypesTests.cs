// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Runtime.CompilerServices;
using Xunit;
using static Diesis.Tests.TermArrays;

namespace Diesis.Tests;

/// <summary>
/// A closed application with arguments missing, inside an open one, is checked without its type.
/// Every argument of it is still checked, and whoever wants the type later gets the right one.
/// </summary>
public sealed class UnreadTypesTests
{
    private sealed class World
    {
        private readonly NameTable _names = new();
        private readonly LevelArena _levels = new();
        private readonly ExprArena _arena;
        private readonly TypeChecker _tc;
        private readonly ValueChecker _checker;
        private int _order = 100, _declared;
        internal ExprId D { get; }
        internal ExprId E { get; }
        internal ExprId A { get; }
        internal ExprId B { get; }

        // D E : Type, a : D, b : E, three : D -> D -> D -> D, mixed : D -> E -> D -> D.
        internal World()
        {
            _arena = new ExprArena(_levels);
            var env = new Env();
            _tc = new TypeChecker(env, _arena) { UseValueChecker = true };
            D = Ax("D", _arena.Sort(_levels.Literal(1)));
            E = Ax("E", _arena.Sort(_levels.Literal(1)));
            A = Ax("a", D);
            B = Ax("b", E);
            Ax("three", Pi(D, D, D, D));
            Ax("mixed", Pi(D, E, D, D));
            // The type of via x is D, but it is written with x, so the value of x is wanted too.
            Def("Same", Pi(D, _arena.Sort(_levels.Literal(1))), Lam(D, D));
            Ax("via", Pi(D, App(C("Same"), V(0))));
            _checker = new ValueChecker(_tc, env, _arena, _levels);
        }

        internal NameId N(string s) => _names.FromParts(s);
        internal LevelId U => _levels.Param(N("u"));
        internal LevelId Next(LevelId l) => _levels.Succ(l);
        internal ExprId Sort(LevelId l) => _arena.Sort(l);
        internal ExprId C(string s, params LevelId[] levels) => _arena.Const(N(s), levels);
        internal ExprId V(uint i) => _arena.BVar(i);
        internal ExprId Lam(ExprId domain, ExprId body) => _arena.Lam(N("x"), domain, body);
        internal ExprId Pi(params ExprId[] parts)
        {
            ExprId type = parts[^1];
            for (int i = parts.Length - 2; i >= 0; i--) type = _arena.Forall(N("x"), parts[i], type);
            return type;
        }
        internal ExprId App(ExprId f, params ExprId[] args)
        {
            foreach (ExprId a in args) f = _arena.App(f, a);
            return f;
        }
        internal ExprId Ax(string name, ExprId type, params NameId[] parameters) => Add(ConstantKind.Axiom, name, type, null, parameters);
        internal ExprId Def(string name, ExprId type, ExprId value) => Add(ConstantKind.Definition, name, type, value);
        private ExprId Add(ConstantKind kind, string name, ExprId type, ExprId? value, params NameId[] parameters)
        {
            _tc.AddDeclaration(kind, N(name), parameters, type, value);
            _declared++;
            return parameters.Length == 0 ? C(name) : default;
        }
        internal int Declared => _declared;

        internal bool Holds(ExprId type, ExprId value, int below = int.MaxValue, params NameId[] parameters)
        {
            Exception? thrown = Record.Exception(() => _checker.CheckDeclaration(ConstantKind.Definition, N("case"), parameters, type,
                value, _order++, below, builtinsMask: 0, checkState: null, readableState: 0, cancellation: null,
                resourceBudget: null, nat: null, str: null, natName: NameId.Anonymous, stringName: NameId.Anonymous));
            Assert.True(thrown is null or TypeCheckException, thrown?.ToString());
            return thrown is null;
        }

        /// <summary>Whether <c>fun x : D => prefix x</c> has the type <c>D -> result</c>.</summary>
        internal bool HoldsOpen(ExprId prefix, ExprId result, int below = int.MaxValue, params NameId[] parameters)
            => Holds(Pi(D, result), Lam(D, App(prefix, V(0))), below, parameters);

        /// <summary>The same where also the value of the application is wanted, so what is kept for the first use is not enough.</summary>
        internal bool HoldsWanted(ExprId prefix, int below = int.MaxValue, params NameId[] parameters)
            => Holds(Pi(D, D), Lam(D, App(C("via"), Wanted(prefix))), below, parameters);

        /// <summary>The prefix with another last argument than in <see cref="HoldsOpen"/>, or the whole term would be known.</summary>
        internal ExprId Wanted(ExprId prefix) => App(prefix, App(C("three"), A, A, V(0)));

        /// <summary>Makes new terms until the next one would stand in the place of <paramref name="e"/> in the table of checked terms.</summary>
        internal void PadToPlaceOf(ExprId e)
        {
            ValueStore store = _checker.StoreForTesting;
            for (ulong i = 1_000_000; !Unsafe.AreSame(in store.CheckedExprSlotAt(e), in store.CheckedExprSlotAt(Nth((uint)_arena.Count))); i++)
                _arena.NatLit(i);
        }

        internal bool Typed(ExprId e) => _checker.StoreForTesting.TryGetCheckedExpr(e, out _);
        internal bool Checked(ExprId e, out uint type)
        {
            bool found = _checker.StoreForTesting.TryGetCheckedPrefix(e, out ValueStore.CheckedExprSlot slot);
            type = slot.TypeVal;
            return found;
        }
    }

    [Fact]
    public void The_type_of_a_prefix_is_not_built_until_it_is_wanted()
    {
        var w = new World();
        ExprId one = w.App(w.C("three"), w.A), two = w.App(one, w.A);
        Assert.True(w.HoldsOpen(two, w.D));
        Assert.True(w.Checked(two, out uint type));
        Assert.Equal(ValueStore.DummyVal, type);
        Assert.False(w.Typed(two));

        Assert.True(w.Holds(w.Pi(w.D, w.D), two));
        Assert.True(w.Typed(two));
        Assert.True(w.Checked(two, out type));
        Assert.NotEqual(ValueStore.DummyVal, type);

        // With its type it stays: the shorter answer does not take its place.
        Assert.True(w.HoldsOpen(two, w.D));
        Assert.True(w.Typed(two));
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void Whoever_wants_the_type_of_a_prefix_gets_the_right_one(bool alone)
    {
        var w = new World();
        ExprId prefix = w.App(w.C("mixed"), w.A);
        ExprId open = w.Lam(w.E, w.Lam(w.D, w.App(prefix, w.V(1), w.V(0)))), type = w.Pi(w.E, w.D, w.D);
        for (int round = 0; round < 3; round++)
        {
            if (!alone || round > 0) Assert.True(w.Holds(type, open));
            Assert.False(w.Holds(w.Pi(w.D, w.D, w.D), prefix));
            Assert.False(w.Holds(w.Pi(w.E, w.D, w.E), prefix));
            Assert.False(w.Holds(w.Pi(w.E, w.D), prefix));
            if (alone || round > 0) Assert.True(w.Holds(type, prefix));
        }
    }

    // The wrong argument stands in each place of the prefix, and the prefix is met again and again.
    [Fact]
    public void Every_argument_of_a_prefix_is_checked()
    {
        var w = new World();
        ExprId[] bad =
        [
            w.App(w.C("three"), w.B, w.A), w.App(w.C("three"), w.A, w.B), w.App(w.C("mixed"), w.B, w.B),
            w.App(w.C("mixed"), w.A, w.A), w.App(w.C("three"), w.A, w.App(w.C("three"), w.A, w.A, w.B)),
            w.App(w.C("three"), w.A, w.App(w.C("three"), w.A, w.A)), w.App(w.C("three"), w.A, w.App(w.A, w.A)),
        ];
        for (int round = 0; round < 3; round++)
        {
            foreach (ExprId prefix in bad)
            {
                Assert.False(w.HoldsOpen(prefix, w.D));
                Assert.False(w.Holds(w.Pi(w.D, w.D), prefix));
                Assert.False(w.Holds(w.D, w.App(prefix, w.A)));
            }
            Assert.True(w.HoldsOpen(w.App(w.C("three"), w.A, w.A), w.D));
            Assert.True(w.HoldsOpen(w.App(w.C("mixed"), w.A, w.B), w.D));
        }
    }

    // What the prefix leaves open is checked against what the prefix says.
    [Fact]
    public void The_arguments_after_a_prefix_are_checked()
    {
        var w = new World();
        ExprId prefix = w.App(w.C("mixed"), w.A);
        for (int round = 0; round < 3; round++)
        {
            Assert.False(w.Holds(w.Pi(w.D, w.D), w.Lam(w.D, w.App(prefix, w.V(0), w.A))));
            Assert.True(w.Holds(w.Pi(w.E, w.D), w.Lam(w.E, w.App(prefix, w.V(0), w.A))));
            Assert.False(w.Holds(w.Pi(w.E, w.E), w.Lam(w.E, w.App(prefix, w.V(0), w.A))));
            // Closed, over the prefix that is known by now.
            Assert.True(w.Holds(w.D, w.App(prefix, w.B, w.A)));
            Assert.False(w.Holds(w.D, w.App(prefix, w.A, w.A)));
            Assert.False(w.Holds(w.E, w.App(prefix, w.B, w.A)));
        }
    }

    // Here the constant's written type ends before the prefix, with it, or after it.
    [Fact]
    public void A_prefix_may_fill_the_written_type_or_go_beyond_it()
    {
        var w = new World();
        w.Def("Fun", w.Sort(w.Next(default)), w.Pi(w.D, w.E, w.D, w.D));
        w.Ax("make", w.Pi(w.D, w.C("Fun")));
        w.Ax("bare", w.C("Fun"));
        foreach (ExprId start in new[] { w.App(w.C("make"), w.A), w.C("bare") })
            for (int round = 0; round < 3; round++)
            {
                Assert.True(w.Holds(w.Pi(w.E, w.D), w.Lam(w.E, w.App(start, w.A, w.V(0), w.A))));
                Assert.False(w.Holds(w.Pi(w.D, w.D), w.Lam(w.D, w.App(start, w.A, w.V(0), w.A))));
                Assert.True(w.HoldsOpen(w.App(start, w.A, w.B), w.D));
                Assert.False(w.HoldsOpen(w.App(start, w.A, w.A), w.D));
                Assert.False(w.HoldsOpen(w.App(start, w.A, w.B), w.E));
                Assert.True(w.Holds(w.Pi(w.D, w.E, w.D, w.D), w.Lam(w.D, w.App(start, w.V(0)))));
            }
    }

    // The prefix was checked where u is declared. Elsewhere that answer does not hold.
    [Fact]
    public void A_prefix_is_checked_again_where_its_level_is_not_declared()
    {
        var w = new World();
        NameId u = w.N("u");
        w.Ax("lift", w.Pi(w.Sort(w.Next(w.U)), w.D, w.D, w.D), u);
        ExprId prefix = w.App(w.C("lift", w.U), w.Sort(w.U), w.A);
        for (int round = 0; round < 3; round++)
        {
            Assert.True(w.HoldsOpen(prefix, w.D, int.MaxValue, u));
            Assert.False(w.HoldsOpen(prefix, w.D));
            Assert.False(w.Holds(w.D, w.App(prefix, w.A)));
        }
    }

    // The prefix mentions a constant that a declaration further up must not see.
    [Fact]
    public void A_prefix_is_checked_again_where_a_constant_of_it_is_not_visible()
    {
        var w = new World();
        int before = w.Declared;
        ExprId prefix = w.App(w.C("three"), w.A, w.Ax("late", w.D));
        for (int round = 0; round < 3; round++)
        {
            Assert.True(w.HoldsOpen(prefix, w.D));
            Assert.False(w.HoldsOpen(prefix, w.D, before));
            Assert.False(w.Holds(w.D, w.App(prefix, w.A), before));
            Assert.True(w.Holds(w.D, w.App(prefix, w.A)));
        }
    }

    // The order of a prefix counts for the terms around it, also when the prefix is known already.
    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void The_order_of_a_known_prefix_goes_on_to_the_term_around_it(bool wanted)
    {
        var w = new World();
        w.Ax("over", w.Pi(w.Pi(w.D, w.D), w.D, w.D));
        int before = w.Declared;
        ExprId prefix = w.App(w.C("three"), w.A, w.Ax("late", w.D)), full = wanted ? w.App(w.C("via"), w.Wanted(prefix)) : w.App(prefix, w.V(0));
        ExprId around = w.App(w.C("over"), w.Lam(w.D, full));
        Assert.True(w.HoldsOpen(prefix, w.D));
        for (int round = 0; round < 3; round++)
        {
            Assert.True(w.HoldsOpen(around, w.D));
            Assert.False(w.HoldsOpen(around, w.D, before));
            Assert.False(w.Holds(w.Pi(w.D, w.D), around, before));
        }
    }

    // First without the values of the arguments, then with them: the second look finds only that the prefix was checked.
    [Fact]
    public void A_known_prefix_does_not_hold_where_it_should_not()
    {
        var w = new World();
        NameId u = w.N("u");
        w.Ax("pick", w.Pi(w.Sort(w.Next(w.U)), w.D), u);
        int before = w.Declared;
        ExprId late = w.App(w.C("three"), w.A, w.Ax("late", w.D));
        ExprId level = w.App(w.C("three"), w.A, w.App(w.C("pick", w.U), w.Sort(w.U)));
        for (int round = 0; round < 3; round++)
        {
            Assert.True(w.HoldsOpen(late, w.D));
            Assert.False(w.HoldsWanted(late, before));
            Assert.True(w.HoldsOpen(late, w.D));
            Assert.True(w.HoldsWanted(late));
            Assert.True(w.HoldsOpen(level, w.D, int.MaxValue, u));
            Assert.False(w.HoldsWanted(level));
            Assert.True(w.HoldsOpen(level, w.D, int.MaxValue, u));
            Assert.True(w.HoldsWanted(level, int.MaxValue, u));
        }
    }

    // Two prefixes with one place in the table: what is known of one says nothing of the other.
    [Fact]
    public void Another_prefix_in_the_same_place_is_checked()
    {
        var w = new World();
        ExprId good = w.App(w.C("three"), w.A, w.A), head = w.App(w.C("three"), w.A);
        w.PadToPlaceOf(good);
        ExprId bad = w.App(head, w.B);
        w.PadToPlaceOf(good);
        ExprId other = w.App(w.C("mixed"), w.A);
        for (int round = 0; round < 3; round++)
        {
            Assert.True(w.HoldsOpen(good, w.D));
            Assert.False(w.Checked(bad, out _));
            Assert.False(w.Checked(other, out _));
            Assert.False(w.HoldsOpen(bad, w.D));
            Assert.True(w.HoldsOpen(good, w.D));
            Assert.False(w.HoldsWanted(bad));
        }
    }

    // A closed lambda is checked against its domain at first, then its type is built and kept.
    [Fact]
    public void A_closed_lambda_is_checked_each_time_it_comes()
    {
        var w = new World();
        w.Ax("over", w.Pi(w.Pi(w.D, w.D), w.D, w.D));
        w.Ax("overE", w.Pi(w.Pi(w.E, w.D), w.D, w.D));
        w.Ax("both", w.Pi(w.Pi(w.D, w.D), w.Pi(w.E, w.D), w.D));
        ExprId good = w.Lam(w.D, w.App(w.C("three"), w.A, w.A, w.V(0))), wrongBody = w.Lam(w.D, w.App(w.C("three"), w.A, w.B, w.V(0)));
        ExprId wrongType = w.Lam(w.D, w.B), wrongDomain = w.Lam(w.E, w.A), noType = w.Lam(w.A, w.A);
        for (int round = 0; round < 4; round++)
        {
            foreach (ExprId bad in new[] { wrongBody, wrongType, noType, wrongDomain })
            {
                Assert.False(w.HoldsOpen(w.App(w.C("over"), bad), w.D));
                Assert.False(w.Holds(w.D, w.App(w.C("over"), bad, w.A)));
            }
            Assert.True(w.HoldsOpen(w.App(w.C("over"), good), w.D));
            Assert.True(w.Holds(w.D, w.App(w.C("over"), good, w.A)));
            // A lambda that is right for one domain is wrong for the other.
            Assert.False(w.HoldsOpen(w.App(w.C("overE"), good), w.D));
            Assert.True(w.HoldsOpen(w.App(w.C("overE"), wrongDomain), w.D));
            Assert.False(w.Holds(w.D, w.App(w.C("both"), good, good)));
            Assert.False(w.Holds(w.D, w.App(w.C("both"), wrongDomain, wrongDomain)));
            Assert.True(w.Holds(w.D, w.App(w.C("both"), good, wrongDomain)));
        }
    }

    [Fact]
    public void The_type_of_a_closed_lambda_is_built_when_it_comes_back()
    {
        var w = new World();
        w.Ax("over", w.Pi(w.Pi(w.D, w.D), w.D, w.D));
        w.Ax("other", w.Pi(w.Pi(w.D, w.D), w.D, w.D));
        ExprId lambda = w.Lam(w.D, w.A);
        Assert.True(w.Holds(w.D, w.App(w.C("over"), lambda, w.A)));
        Assert.False(w.Typed(lambda));
        Assert.True(w.Holds(w.D, w.App(w.C("other"), lambda, w.A)));
        Assert.True(w.Typed(lambda));
    }

    [Fact]
    public void A_closed_lambda_is_checked_again_where_its_parts_do_not_hold()
    {
        var w = new World();
        NameId u = w.N("u");
        w.Ax("over", w.Pi(w.Pi(w.D, w.D), w.D, w.D));
        w.Ax("pick", w.Pi(w.Sort(w.Next(w.U)), w.D), u);
        int before = w.Declared;
        ExprId late = w.App(w.C("over"), w.Lam(w.D, w.Ax("late", w.D)));
        ExprId level = w.App(w.C("over"), w.Lam(w.D, w.App(w.C("pick", w.U), w.Sort(w.U))));
        for (int round = 0; round < 4; round++)
        {
            Assert.False(w.HoldsOpen(late, w.D, before));
            Assert.True(w.HoldsOpen(late, w.D));
            Assert.False(w.HoldsOpen(level, w.D));
            Assert.True(w.HoldsOpen(level, w.D, int.MaxValue, u));
        }
    }
}
