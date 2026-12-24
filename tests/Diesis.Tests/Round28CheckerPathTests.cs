// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

#if DIESIS_V5
using System;
using System.Reflection;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// The checker picks its node lookup once per application. That may not change
/// an answer, a failed check must give back its argument slots, and compiled
/// operations must follow their levels and the current session.
/// </summary>
public sealed class Round28CheckerPathTests
{
    private const BindingFlags Hidden = BindingFlags.Instance | BindingFlags.NonPublic;

    private sealed class Fixture
    {
        internal NameTable Names { get; } = new();
        internal LevelArena Levels { get; } = new();
        internal ExprArena Arena { get; }
        internal Env Env { get; } = new();
        internal TypeChecker Tc { get; }
        internal ExprId Type, D, E, A, B, Bad, F, G, Rel, Mk, Use;

        internal Fixture()
        {
            Arena = new ExprArena(Levels);
            Tc = new TypeChecker(Env, Arena) { UseValueChecker = true };
            Type = Arena.Sort(Levels.Literal(1));
            D = Ax("D", Type);
            E = Ax("E", Type);
            A = Ax("a", D);
            B = Ax("b", D);
            Bad = Ax("bad", E);
            F = Ax("f", Pi(D, D));
            G = Ax("g", Pi(D, Pi(D, D)));
            Rel = Ax("Rel", Pi(D, Pi(D, Type)));
            // mk (a b unused : D) : Rel (g (f a) (f b)) (g b a)
            Mk = Ax("mk", Pi(D, Pi(D, Pi(D, App(Rel, App(G, App(F, V(2)), App(F, V(1))), App(G, V(1), V(2)))))));
            Use = Ax("use", Pi(D, Pi(D, Pi(App(Rel, V(1), V(0)), D))));
        }

        internal NameId N(string s) => Names.FromParts(s);
        internal ExprId V(uint index) => Arena.BVar(index);
        internal ExprId Pi(ExprId domain, ExprId body) => Arena.Forall(N("x"), domain, body);
        internal ExprId Lam(ExprId domain, ExprId body) => Arena.Lam(N("x"), domain, body);
        internal ExprId App(ExprId f, params ExprId[] arguments)
        {
            foreach (ExprId argument in arguments) f = Arena.App(f, argument);
            return f;
        }

        internal ExprId Ax(string name, ExprId type, params NameId[] levels)
        {
            Tc.AddDeclaration(ConstantKind.Axiom, N(name), levels, type, null);
            return Arena.Const(N(name), Array.ConvertAll(levels, Levels.Param));
        }

        internal bool Checks(ExprId type, ExprId value)
        {
            try
            {
                Tc.AddDeclaration(ConstantKind.Definition, N("t" + Names.Count), [], type, value);
                return true;
            }
            catch (TypeCheckException)
            {
                return false;
            }
        }

        // fun x y => use (g (f p) (f q)) (g q p) (mk p q r)
        internal ExprId Body(ExprId p, ExprId q, ExprId r, ExprId left) => Lam(D, Lam(D,
            App(Use, App(G, App(F, left), App(F, q)), App(G, q, p), App(Mk, p, q, r))));

        internal int ArgumentTop => (int)typeof(ValueChecker).GetField("_inferArgTop", Hidden)!.GetValue(Tc.ValueCheckerForTesting!)!;
        internal int ArgumentCapacity => ((Array)typeof(ValueChecker).GetField("_inferArgBuf", Hidden)!.GetValue(Tc.ValueCheckerForTesting!)!).Length;
    }

    // Copy a prefix of the arena to the loaded array. Every node stays in its
    // block as well, so any cut is a valid arena.
    private static void LoadPrefix(ExprArena arena, uint length)
    {
        var loaded = new Node[length];
        for (uint i = 0; i < length; i++) loaded[i] = arena[new ExprId(i)];
        typeof(ExprArena).GetField("_loaded", Hidden)!.SetValue(arena, loaded);
    }

    [Theory]
    [InlineData(0)]
    [InlineData(1)]
    [InlineData(2)]
    [InlineData(3)]
    [InlineData(4)]
    public void The_edge_of_the_loaded_terms_never_changes_an_answer(int where)
    {
        var f = new Fixture();
        ExprId type = f.Pi(f.D, f.Pi(f.D, f.D));
        ExprId x = f.V(1), y = f.V(0);
        ExprId good = f.Body(x, y, x, x);
        ExprId wrongArgument = f.Body(x, y, f.Bad, x);
        ExprId wrongDeep = f.Body(x, y, f.App(f.F, f.Bad), x);
        ExprId wrongResult = f.Body(x, y, x, y);
        ExprId closed = f.App(f.Use, f.App(f.G, f.App(f.F, f.A), f.App(f.F, f.B)), f.App(f.G, f.B, f.A), f.App(f.Mk, f.A, f.B, f.A));
        ExprId closedWrong = f.App(f.Use, f.App(f.G, f.App(f.F, f.B), f.App(f.F, f.B)), f.App(f.G, f.B, f.A), f.App(f.Mk, f.A, f.B, f.A));
        ExprId last = new(Math.Max(good.Value, Math.Max(wrongResult.Value, closedWrong.Value)));
        uint cut = where switch
        {
            0 => 0,
            1 => good.Value,          // the application is loaded, its binders are not
            2 => good.Value - 1,      // the application is the first term past the edge
            3 => good.Value - 2,
            _ => last.Value + 1,
        };
        LoadPrefix(f.Arena, cut);
        for (int round = 0; round < 3; round++)
        {
            Assert.True(f.Checks(type, good));
            Assert.False(f.Checks(type, wrongArgument));
            Assert.False(f.Checks(type, wrongDeep));
            Assert.False(f.Checks(type, wrongResult));
            Assert.True(f.Checks(f.D, closed));
            Assert.False(f.Checks(f.D, closedWrong));
        }
    }

    [Fact]
    public void Failed_checks_return_their_argument_slots()
    {
        var f = new Fixture();
        ExprId deep = f.Bad, fine = f.V(0);
        for (int i = 0; i < 12; i++)
        {
            deep = f.App(f.G, f.V(0), deep);
            fine = f.App(f.G, f.V(0), fine);
        }
        ExprId type = f.Pi(f.D, f.D);
        Assert.True(f.Checks(type, f.Lam(f.D, fine)));
        int capacity = f.ArgumentCapacity;
        for (int i = 0; i < 200; i++) Assert.False(f.Checks(type, f.Lam(f.D, deep)));
        Assert.True(f.Checks(type, f.Lam(f.D, f.App(f.F, fine))));
        Assert.Equal(0, f.ArgumentTop);
        Assert.Equal(capacity, f.ArgumentCapacity);
    }

    [Fact]
    public void An_abandoned_comparison_returns_its_argument_slots()
    {
        var f = new Fixture();
        f.Tc.EarlyArgumentSteps = 1;
        void Def(string name, ExprId type, ExprId value, ReducibilityKind kind)
            => f.Tc.AddDeclaration(ConstantKind.Definition, f.N(name), [], type, value, kind);
        Def("same", f.Pi(f.D, f.D), f.Lam(f.D, f.V(0)), ReducibilityKind.Regular);
        Def("first", f.Pi(f.D, f.Pi(f.D, f.D)), f.Lam(f.D, f.Lam(f.D, f.V(1))), ReducibilityKind.Abbrev);
        ExprId C(string name) => f.Arena.Const(f.N(name), ReadOnlySpan<LevelId>.Empty);
        ExprId left = f.App(C("first"), f.A, f.App(C("same"), f.B));
        ExprId right = f.App(C("first"), f.A, f.B);
        Assert.True(f.Tc.IsDefEq(left, right));
        Assert.Equal(1, f.Tc.SameHeadArgumentsAbandoned);
        Assert.Equal(0, f.ArgumentTop);
        Assert.False(f.Tc.IsDefEq(f.App(C("same"), f.A), f.App(C("same"), f.B)));
        Assert.Equal(0, f.ArgumentTop);
    }

    [Fact]
    public void A_compiled_head_is_never_reused_under_other_levels_or_after_a_reset()
    {
        var f = new Fixture();
        NameId u = f.N("u");
        ExprId sort = f.Arena.Sort(f.Levels.Param(u));
        f.Ax("Box", f.Pi(sort, f.Type), u);
        LevelId one = f.Levels.Literal(1), two = f.Levels.Literal(2);
        ExprId Box(LevelId level, ExprId a) => f.App(f.Arena.Const(f.N("Box"), [level]), a);
        ExprId Shape(LevelId level, ExprId a) => Box(one, Box(one, Box(one, f.Pi(Box(level, a), Box(level, a)))));
        // pair.{u} (A : Sort u) : Box (Box (Box (Box.{u} A → Box.{u} A)))
        f.Ax("pair", f.Pi(sort, Box(one, Box(one, Box(one,
            f.Pi(Box(f.Levels.Param(u), f.V(0)), Box(f.Levels.Param(u), f.V(1))))))), u);
        ExprId Pair(LevelId level, ExprId a) => f.App(f.Arena.Const(f.N("pair"), [level]), a);
        for (int round = 0; round < 8; round++)
        {
            Assert.True(f.Checks(Shape(one, f.D), Pair(one, f.D)));
            Assert.True(f.Checks(Shape(two, f.Type), Pair(two, f.Type)));
            Assert.False(f.Checks(Shape(two, f.Type), Pair(one, f.D)));
            Assert.False(f.Checks(Shape(one, f.D), Pair(two, f.Type)));
            if ((round & 1) != 0) f.Tc.ValueCheckerForTesting!.InvalidateSession();
        }
    }
}
#endif
