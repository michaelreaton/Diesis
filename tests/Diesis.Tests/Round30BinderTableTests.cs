// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

#if DIESIS_V5
using System;
using System.Reflection;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// The argument loop keeps reading the binders of its function from the table it started with.
/// Checking one argument can compile so many other telescopes that the table moves in between.
/// Every argument after that point must still be checked against its own domain.
/// </summary>
public sealed class Round30BinderTableTests
{
    private const int Parameters = 6;
    private const int Width = 30;

    private sealed class World
    {
        private int _declarations;
        public NameTable Names { get; } = new();
        public ExprArena Arena { get; } = new(new LevelArena());
        public TypeChecker Tc { get; }

        public World()
        {
            Tc = new TypeChecker(new Env(), Arena) { UseValueChecker = true };
            Tc.MotiveUniverse = Names.FromParts("motive_u");
            ExprId type = Arena.Sort(Arena.Levels.Literal(1));
            Axiom("A", type);
            Axiom("B", type);
            Axiom("F", Pi(C("A"), type));
        }

        public ExprId V(uint index) => Arena.BVar(index);
        public ExprId C(string name) => Arena.Const(Names.FromParts(name), ReadOnlySpan<LevelId>.Empty);
        public ExprId Pi(ExprId domain, ExprId body) => Arena.Forall(Names.FromParts("x"), domain, body);
        public ExprId Lam(ExprId domain, ExprId body) => Arena.Lam(Names.FromParts("x"), domain, body);
        public ExprId Apps(ExprId f, params ReadOnlySpan<ExprId> args)
        {
            foreach (ExprId arg in args) f = Arena.App(f, arg);
            return f;
        }
        public void Axiom(string name, ExprId type)
            => Tc.AddDeclaration(ConstantKind.Axiom, Names.FromParts(name), [], type, null);
        public void Define(ExprId type, ExprId value)
            => Tc.AddDeclaration(ConstantKind.Definition, Names.FromParts("case" + _declarations++), [], type, value);

        public Array Table => (Array)typeof(ValueChecker)
            .GetField("_teleBinders", BindingFlags.Instance | BindingFlags.NonPublic)!
            .GetValue(Tc.ValueCheckerForTesting!)!;
    }

    // g : (x0 : A) -> ... with x3 : B and x5 : F x0. The other parameters have type A.
    // One argument, at `heavy`, applies `functions` new constants of 30 parameters each.
    private static (World World, ExprId Type, ExprId Value) Case(int functions, int heavy, int wrong)
    {
        var w = new World();
        ExprId a = w.C("A");
        ExprId type = a;
        for (int i = Parameters - 1; i >= 0; i--)
            type = w.Pi(i == 3 ? w.C("B") : i == 5 ? w.Apps(w.C("F"), w.V(4)) : a, type);
        w.Axiom("g", type);
        for (int f = 0; f < functions; f++)
        {
            // Each constant needs a type of its own, or they would share one telescope.
            ExprId wide = a;
            for (int i = 0; i < Width; i++) wide = w.Pi((f >> i % 15 & 1) != 0 ? w.C("B") : a, wide);
            w.Axiom("wide" + f, wide);
        }

        // Under (a : A) (b : B) (h : F a): variables 2, 1, 0.
        ExprId Wide(int from, int count)
        {
            if (count > 1) return w.Apps(w.C("both"), Wide(from, count / 2), Wide(from + count / 2, count - count / 2));
            ExprId call = w.C("wide" + from);
            for (int i = Width - 1; i >= 0; i--) call = w.Arena.App(call, (from >> i % 15 & 1) != 0 ? w.V(1) : w.V(2));
            return call;
        }
        w.Axiom("both", w.Pi(a, w.Pi(a, a)));
        w.Axiom("ab", w.Pi(a, w.C("B")));
        var args = new ExprId[Parameters];
        for (int i = 0; i < Parameters; i++) args[i] = i == 3 ? w.V(1) : i == 5 ? w.V(0) : w.V(2);
        ExprId big = Wide(0, functions);
        args[heavy] = heavy == 3 ? w.Apps(w.C("ab"), big) : big;
        if (wrong >= 0) args[wrong] = wrong == 3 ? w.V(2) : w.V(1);
        ExprId fa = w.Apps(w.C("F"), w.V(1));
        return (w, w.Pi(a, w.Pi(w.C("B"), w.Pi(fa, a))),
            w.Lam(a, w.Lam(w.C("B"), w.Lam(fa, w.Apps(w.C("g"), args)))));
    }

    [Theory]
    [InlineData(1)]
    [InlineData(2)]
    [InlineData(3)]
    [InlineData(4)]
    public void Arguments_after_the_table_moves_are_checked_against_their_own_domains(int heavy)
    {
        const int functions = 1200;
        (World good, ExprId type, ExprId value) = Case(functions, heavy, -1);
        // Only the check of the value applies the wide functions, but each axiom
        // may already have compiled its own type.
        good.Define(good.Pi(good.C("A"), good.C("A")), good.Lam(good.C("A"), good.V(0)));
        Array before = good.Table;
        good.Define(type, value);
        Assert.NotSame(before, good.Table);

        for (int wrong = 0; wrong < Parameters; wrong++)
        {
            if (wrong == heavy) continue;
            (World bad, ExprId badType, ExprId badValue) = Case(functions, heavy, wrong);
            Assert.Throws<TypeCheckException>(() => bad.Define(badType, badValue));
        }
    }
}
#endif
