// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using Xunit;

namespace Diesis.Tests;

public sealed class InductiveTelescopeTests
{
    private sealed class World
    {
        public NameTable Names { get; } = new();
        public LevelArena Levels { get; } = new();
        public ExprArena Arena { get; }
        public Env Env { get; } = new();
        public TypeChecker Tc { get; }

        public World(bool useValueChecker)
        {
            Arena = new ExprArena(Levels);
            Tc = new TypeChecker(Env, Arena) { UseValueChecker = useValueChecker };
            Tc.MotiveUniverse = Names.FromParts("u");
        }

        public NameId N(string s) => Names.FromParts(s);
        public ExprId C(string s) => Arena.Const(N(s), ReadOnlySpan<LevelId>.Empty);
        public ExprId V(uint i) => Arena.BVar(i);
        public ExprId Type0 => Arena.Sort(Levels.Literal(1));
        public ExprId Pi(string x, ExprId domain, ExprId body, BinderInfo info = BinderInfo.Default)
            => Arena.Forall(N(x), domain, body, info);
        public ExprId Apps(ExprId f, params ExprId[] args)
        {
            foreach (ExprId a in args) f = Arena.App(f, a);
            return f;
        }

        public void AddNat()
        {
            ExprId nat = C("Nat");
            Tc.AddInductive(new InductiveDecl(N("Nat"), [], Type0, 0, 0,
            [
                new ConstructorDecl(N("Nat.zero"), nat),
                new ConstructorDecl(N("Nat.succ"), Pi("n", nat, nat)),
            ]), N("Nat.rec"));
        }

        public ExprId RecursorType(string name) => Env.Find(N(name))!.Type;
    }

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void A_parameter_and_structure_with_dependent_fields_generate_lean_s_recursor(bool useValueChecker)
    {
        // structure S (α : Type) (β : α → Type) where x : α; y : β x
        var w = new World(useValueChecker);
        ExprArena a = w.Arena;
        ExprId family = w.Pi("α", w.Type0, w.Pi("β", w.Pi("_", w.V(0), w.Type0), w.Type0));
        ExprId mk = w.Pi("α", w.Type0, w.Pi("β", w.Pi("_", w.V(0), w.Type0),
            w.Pi("x", w.V(1), w.Pi("y", w.Apps(w.V(1), w.V(0)), w.Apps(w.C("S"), w.V(3), w.V(2))))));
        w.Tc.AddInductive(new InductiveDecl(w.N("S"), [], family, 2, 0, [new ConstructorDecl(w.N("S.mk"), mk)]), w.N("S.rec"));

        // ∀ {α : Type} {β : α → Type} {motive : S α β → Sort u}
        //   (mk : ∀ (x : α) (y : β x), motive (S.mk α β x y)) (t : S α β), motive t
        ExprId sortU = a.Sort(w.Levels.Param(w.N("u")));
        ExprId expected =
            w.Pi("α", w.Type0,
            w.Pi("β", w.Pi("_", w.V(0), w.Type0),
            w.Pi("motive", w.Pi("t", w.Apps(w.C("S"), w.V(1), w.V(0)), sortU),
            w.Pi("mk", w.Pi("x", w.V(2), w.Pi("y", w.Apps(w.V(2), w.V(0)),
                    w.Apps(w.V(2), w.Apps(w.C("S.mk"), w.V(4), w.V(3), w.V(1), w.V(0))))),
            w.Pi("t", w.Apps(w.C("S"), w.V(3), w.V(2)),
                w.Apps(w.V(2), w.V(0))),
            BinderInfo.Default), BinderInfo.Implicit), BinderInfo.Implicit), BinderInfo.Implicit);
        Assert.True(a.StructurallyEqual(expected, w.RecursorType("S.rec")));
    }

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void A_non_uniform_occurrence_of_a_later_member_is_found_in_a_mutual_family(bool useValueChecker)
    {
        // mutual (α : Type) A | mk : B Nat → A α ; B | mk : B α
        // The occurrence of B sits in a subterm that mentions no other member.
        var w = new World(useValueChecker);
        w.AddNat();
        ExprId type = w.Pi("α", w.Type0, w.Type0);
        var ex = Assert.Throws<InductiveException>(() => w.Tc.AddInductiveFamily(
            [
                new InductiveDecl(w.N("A"), [], type, 1, 0,
                    [new ConstructorDecl(w.N("A.mk"),
                        w.Pi("α", w.Type0, w.Pi("b", w.Apps(w.C("B"), w.C("Nat")), w.Apps(w.C("A"), w.V(1)))))]),
                new InductiveDecl(w.N("B"), [], type, 1, 0,
                    [new ConstructorDecl(w.N("B.mk"), w.Pi("α", w.Type0, w.Apps(w.C("B"), w.V(0))))]),
            ],
            [w.N("A.rec"), w.N("B.rec")]));
        Assert.Equal(InductiveErrorCode.NonUniformOccurrence, ex.Code);
        Assert.False(w.Env.Contains(w.N("A")));
    }
}
