// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Linq;
using System.Reflection;
using System.Runtime.CompilerServices;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// The other tests call a function a few times to reach the pattern that is made of a domain. They get it at the
/// fourth use. The shipped kernel makes it later, which is tested here.
/// </summary>
public sealed class AppPatternUseTests
{
    [ModuleInitializer]
    internal static void Start() => ValueChecker.FirstAppPatternUse = 4;

    private static int FirstUseWithPattern(int use)
    {
        var names = new NameTable();
        var a = new ExprArena(new LevelArena());
        var tc = new TypeChecker(new Env(), a) { UseValueChecker = true };
        NameId N(string s) => names.FromParts(s);
        ExprId Pi(ExprId d, ExprId b) => a.Forall(N("x"), d, b);
        ExprId Axiom(string name, ExprId type)
        {
            tc.AddDeclaration(ConstantKind.Axiom, N(name), [], type, null);
            return a.Const(N(name), []);
        }

        ExprId type0 = a.Sort(a.Levels.Literal(1));
        ExprId t = Axiom("T", type0), f = Axiom("f", Pi(t, t)), g = Axiom("g", Pi(t, t)), p = Axiom("P", Pi(t, Pi(t, type0)));
        ExprId atom = Axiom("a", t);
        ExprId Of(ExprId head, ExprId left, ExprId right) => a.App(a.App(p, a.App(head, left)), right);
        ExprId called = Axiom("called", Pi(t, Pi(t, Pi(Of(f, a.BVar(1), a.BVar(0)), t))));
        int made = 0;
        // fun x (h : P (f x) c) => called x c h, or the same with one part of the type changed. Each call has
        // a constant c of its own: one that was judged before would be answered without asking for the domain.
        void Call(bool good)
        {
            ExprId c = Axiom($"c{++made}", t), x = a.BVar(0);
            ExprId type = good ? Of(f, x, c) : (made % 4) switch { 0 => Of(g, x, c), 1 => Of(f, c, c), 2 => Of(f, x, x), _ => Of(f, x, atom) };
            tc.AddDeclaration(ConstantKind.Definition, N($"call{made}"), [], Pi(t, Pi(type, t)),
                a.Lam(N("x"), t, a.Lam(N("h"), type, a.App(a.App(a.App(called, a.BVar(1)), c), a.BVar(0)))));
        }

        ValueChecker checker = tc.ValueCheckerForTesting!;
        checker.AppPatternUse = use;
        int Patterns() => (int)typeof(ValueChecker).GetField("_telePatCount", BindingFlags.Instance | BindingFlags.NonPublic)!.GetValue(checker)!;
        int before = Patterns(), first = 0;
        for (int i = 1; i <= use + 20; i++)
        {
            // Right and wrong types in turn, so that a pattern is met by both.
            if (i % 3 != 0) Call(good: true);
            else Assert.Throws<TypeCheckException>(() => Call(good: false));
            Assert.Same(checker, tc.ValueCheckerForTesting);
            if (first == 0 && Patterns() > before) first = i;
        }

        return first;
    }

    [Fact]
    public void A_domain_gets_its_pattern_at_that_use_and_the_answers_stay_the_same()
    {
        int[] uses = [2, 4, ValueChecker.ShippedAppPatternUse, 64];
        int[] found = [.. uses.Select(FirstUseWithPattern)];
        // How often the calls above ask for the domain before they count is the same for all of them.
        string seen = string.Join(", ", found);
        Assert.True(found.All(x => x > 0), seen);
        Assert.True(uses.Zip(found, (u, x) => x - u).Distinct().Count() == 1, seen);
    }
}
