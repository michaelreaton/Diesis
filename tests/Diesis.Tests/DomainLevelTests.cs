// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// The type of an argument is matched against the domain it is given to without a comparison where that
/// can be seen at once. A family can take a level that its type does not show, so two of its members
/// can differ in the level alone. Then only the level tells them apart, in every form of a domain.
/// </summary>
public sealed class DomainLevelTests
{
    // P.{u} : A -> Type does not use u, and Q : Type -> Type puts a member one step further in.
    // Each form of a domain is compiled when it is met again, so every term comes several times.
    [Theory]
    [InlineData(false, false)]
    [InlineData(false, true)]
    [InlineData(true, false)]
    [InlineData(true, true)]
    public void A_member_with_another_level_does_not_match(bool loaded, bool wrongFirst)
    {
        var w = new ApplicationFrameTests.World(loaded);
        LevelId u = w.P("u"), v = w.P("v"), one = w.Levels.Literal(1);
        LevelId[] levels = [LevelArena.Zero, one, w.Levels.Literal(2), u, v, w.Levels.Succ(u), w.Levels.Max(u, v)];
        ExprId a = w.C("A"), type = w.Sort(one);
        ExprId P(LevelId level, ExprId x) => w.App(w.C("P", level), x);
        (string Name, Func<LevelId, ExprId, ExprId> Of)[] shapes =
        [
            ("flat", P),
            ("constant", (l, _) => P(l, w.C("a"))),
            ("call", (l, x) => P(l, w.App(w.C("s"), x))),
            ("inner", (l, x) => w.App(w.C("Q"), P(l, x))),
            ("innermost", (l, x) => w.App(w.C("Q"), w.App(w.C("Q"), P(l, w.App(w.C("s"), x))))),
            ("two", (l, x) => w.App(w.C("R", l), P(l, x), P(one, x))),
        ];
        // f.{u} : (x : A) -> shape u x -> A at a level of its own, and g the same with the level 1 written in it.
        var cases = new List<(string Shape, ExprId Goal, ExprId Value, bool Good)>();
        foreach ((string name, Func<LevelId, ExprId, ExprId> of) in shapes)
            foreach (LevelId given in levels)
                foreach (LevelId held in levels)
                {
                    ExprId goal = w.Pi(a, w.Pi(of(held, w.V(0)), a));
                    cases.Add((name, goal, w.Lam(a, w.Lam(of(held, w.V(0)), w.App(w.C("f" + name, given), w.V(1), w.V(0)))), given == held));
                    // After a use that is right in the same declaration, with all that it leaves behind.
                    ExprId twice = w.Pi(a, w.Pi(of(given, w.V(0)), w.Pi(of(held, w.V(1)), a)));
                    ExprId F(int x, int member) => w.App(w.C("f" + name, given), w.V(x), w.V(member));
                    cases.Add((name + " twice", twice, w.Lam(a, w.Lam(of(given, w.V(0)), w.Lam(of(held, w.V(1)),
                        w.App(w.C("t"), F(2, 1), F(2, 0))))), given == held));
                    if (given == one)
                        cases.Add((name, goal, w.Lam(a, w.Lam(of(held, w.V(0)), w.App(w.C("g" + name), w.V(1), w.V(0)))), held == one));
                }
        (string Name, ExprId F, ExprId G)[] heads =
            [.. shapes.Select(s => (s.Name, w.Pi(a, w.Pi(s.Of(u, w.V(0)), a)), w.Pi(a, w.Pi(s.Of(one, w.V(0)), a))))];
        ExprId family = w.Pi(a, type), inner = w.Pi(type, type), pair = w.Pi(type, w.Pi(type, type)), step = w.Pi(a, a), both = w.Pi(a, step);
        w.EndLoad([.. cases.Select(c => c.Value)]);
        w.Axiom("A", type);
        w.Axiom("a", a);
        w.Axiom("s", step);
        w.Axiom("t", both);
        w.Axiom("P", family, "u");
        w.Axiom("Q", inner);
        w.Axiom("R", pair, "u");
        foreach ((string name, ExprId f, ExprId g) in heads)
        {
            w.Axiom("f" + name, f, "u");
            w.Axiom("g" + name, g);
        }

        foreach (var c in cases.OrderBy(c => c.Good != wrongFirst ? 0 : 1).Concat(cases))
            Assert.True(c.Good == w.Accepts(c.Goal, c.Value, "u", "v"), $"{c.Shape}: {(c.Good ? "refused" : "accepted")}");
    }
}
