// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// Round 31: a judgment made under one universe parameter list holds under another only when
/// every parameter written in the term is declared there. Each case first checks a term under
/// one list, so that its judgment is known, and then meets the same term under other lists.
/// </summary>
public sealed class Round31JudgmentScopeTests
{
    private sealed class World
    {
        public NameTable Names { get; } = new();
        public LevelArena Levels { get; } = new();
        public ExprArena Arena { get; }
        public Env Env { get; } = new();
        public TypeChecker Tc { get; }

        // T : Type, k.{a} : T -> T, m.{a} : T^4 -> T, h.{a} : (T -> T) -> T.
        public World(bool value)
        {
            Arena = new ExprArena(Levels);
            Tc = new TypeChecker(Env, Arena) { UseValueChecker = value };
            NameId[] a = [N("a")];
            Tc.AddDeclaration(ConstantKind.Axiom, N("T"), [], Arena.Sort(Levels.Literal(1)), null);
            Tc.AddDeclaration(ConstantKind.Axiom, N("k"), a, Pis(1), null);
            Tc.AddDeclaration(ConstantKind.Axiom, N("m"), a, Pis(4), null);
            Tc.AddDeclaration(ConstantKind.Axiom, N("h"), a, Arena.Forall(N("f"), Pis(1), T), null);
        }

        public NameId N(string s) => Names.FromParts(s);
        public LevelId P(string s) => Levels.Param(N(s));
        public ExprId C(string s, LevelId level) => Arena.Const(N(s), [level]);
        public ExprId V(uint i) => Arena.BVar(i);
        public ExprId T => Arena.Const(N("T"), ReadOnlySpan<LevelId>.Empty);
        public ExprId App(ExprId f, params ExprId[] args)
        {
            foreach (ExprId x in args) f = Arena.App(f, x);
            return f;
        }

        public ExprId Pis(int n)
        {
            ExprId e = T;
            for (int i = 0; i < n; i++) e = Arena.Forall(N("x"), T, e);
            return e;
        }

        public ExprId Lams(int n, ExprId e)
        {
            for (int i = 0; i < n; i++) e = Arena.Lam(N("x"), T, e);
            return e;
        }

        private int _next;

        public void Expect(bool good, string what, int binders, ExprId body, params string[] parameters)
        {
            NameId name = N($"d{_next++}");
            Exception? thrown = Record.Exception(() => Tc.AddDeclaration(
                ConstantKind.Definition, name, Array.ConvertAll(parameters, N), Pis(binders), Lams(binders, body)));
            Assert.True(good ? thrown is null : thrown is TypeCheckException, $"{what}, good={good}: {thrown}");
            Assert.Equal(good, Env.Contains(name));
        }
    }

    // Four captures take the staged route, one the graph, none the closed memo.
    private static ExprId Term(World w, string shape, LevelId level) => shape switch
    {
        "staged" => w.App(w.C("m", level), w.V(3), w.V(2), w.V(1), w.V(0)),
        "graph" => w.App(w.C("k", level), w.V(0)),
        "nested" => w.App(w.C("k", LevelArena.Zero), w.App(w.C("m", LevelArena.Zero), w.V(0), w.V(1), w.V(2), w.App(w.C("k", level), w.V(3)))),
        "function" => w.App(w.C("h", LevelArena.Zero), w.Arena.Lam(w.N("y"), w.T, w.App(w.C("m", level), w.V(0), w.V(1), w.V(2), w.V(3)))),
        "closed" => w.App(w.C("h", level), w.C("k", level)),
        "domain" => w.App(w.C("h", LevelArena.Zero), w.Arena.Lam(w.N("y"), w.T,
            w.App(w.Arena.Lam(w.N("z"), w.T, w.App(w.C("k", level), w.V(0))), w.V(1)))),
        _ => throw new ArgumentException(shape),
    };

    public static TheoryData<bool, string> Shapes()
    {
        var data = new TheoryData<bool, string>();
        foreach (bool value in new[] { true, false })
            foreach (string shape in new[] { "staged", "graph", "nested", "function", "closed", "domain" })
                data.Add(value, shape);
        return data;
    }

    [Theory]
    [MemberData(nameof(Shapes))]
    public void A_known_judgment_needs_its_own_parameters(bool value, string shape)
    {
        var w = new World(value);
        LevelId u = w.P("u"), v = w.P("v");
        foreach (var (what, level, needs) in new[]
        {
            ("u", u, new[] { "u" }),
            ("succ u", w.Levels.Succ(u), ["u"]),
            ("max u v", w.Levels.Max(u, v), ["u", "v"]),
            ("imax v (succ u)", w.Levels.IMax(v, w.Levels.Succ(u)), ["u", "v"]),
        })
        {
            ExprId term = Term(w, shape, level);
            // Two declarations under the first list leave staged and graph judgments.
            for (int i = 0; i < 2; i++) w.Expect(true, $"{what} first", 4, term, "u", "v", "p");
            foreach (string[] list in new string[][]
                { ["u"], ["v"], ["p"], [], ["u", "q"], ["v", "q"], ["q", "p"], ["u", "v"], ["v", "u"], ["q", "v", "u"], ["u", "v", "p"], ["q"] })
            {
                bool good = Array.TrueForAll(needs, n => Array.IndexOf(list, n) >= 0);
                for (int i = 0; i < 2; i++) w.Expect(good, $"{shape} {what} under [{string.Join(' ', list)}]", 4, term, list);
            }
        }
    }

    // A rejected list must not have been recorded on the way.
    [Theory]
    [MemberData(nameof(Shapes))]
    public void A_refused_judgment_stays_refused_after_it_was_adopted(bool value, string shape)
    {
        var w = new World(value);
        ExprId term = Term(w, shape, w.P("u"));
        for (int round = 0; round < 4; round++)
        {
            w.Expect(true, "own", 4, term, "u", "p");
            w.Expect(false, "other", 4, term, "v", "p");
            w.Expect(true, "adopted", 4, term, "u", "q");
            w.Expect(false, "none", 4, term);
            w.Expect(false, "overlap", 4, term, "p", "q");
        }
    }

    // The walk gives up past its pending room and past its number of steps.
    // Both ends must be answered by a full check and not by an assumption.
    // The deepest term needs about 1.3 MB of stack, close to all a Windows thread has.
    [Theory]
    [InlineData(true, 10)]
    [InlineData(true, 63)]
    [InlineData(true, 64)]
    [InlineData(true, 65)]
    [InlineData(true, 200)]
    [InlineData(true, 600)]
    [InlineData(false, 65)]
    public void The_last_parameter_of_a_large_term_counts(bool value, int depth)
        => DriverStack.Run(() => CheckLastParameter(value, depth));

    private static void CheckLastParameter(bool value, int depth)
    {
        foreach (bool left in new[] { true, false })
        {
            var w = new World(value);
            // The rare parameter lies in the innermost term, the common one everywhere.
            ExprId term = w.App(w.C("m", w.P("rare")), w.V(3), w.V(2), w.V(1), w.V(0));
            for (int i = 0; i < depth; i++)
                term = left
                    ? w.App(w.C("m", w.P("u")), term, w.App(w.C("k", w.P("u")), w.V(0)), w.V(1), w.V(2))
                    : w.App(w.C("m", w.P("u")), w.App(w.C("k", w.P("u")), w.V(0)), w.V(1), w.V(2), term);
            for (int i = 0; i < 2; i++) w.Expect(true, "first", 4, term, "u", "rare", "p");
            w.Expect(false, "without rare", 4, term, "u", "p");
            w.Expect(false, "without u", 4, term, "rare", "p");
            w.Expect(true, "both", 4, term, "rare", "u");
            w.Expect(false, "again without rare", 4, term, "u", "q");
        }
    }

    // A level too deep or too large to walk is answered by a full check.
    [Theory]
    [InlineData(true, 8)]
    [InlineData(true, 16)]
    [InlineData(true, 17)]
    [InlineData(true, 18)]
    [InlineData(true, 60)]
    [InlineData(true, 700)]
    [InlineData(false, 60)]
    public void The_innermost_parameter_of_a_large_level_counts(bool value, int depth)
    {
        foreach (bool left in new[] { true, false })
            foreach (string shape in new[] { "staged", "graph", "function", "closed" })
            {
                var w = new World(value);
                string[] others = new string[depth];
                LevelId level = w.P("rare");
                for (int i = 0; i < depth; i++)
                {
                    others[i] = "n" + i;
                    level = left ? w.Levels.IMax(level, w.P(others[i])) : w.Levels.IMax(w.P(others[i]), level);
                }
                ExprId term = Term(w, shape, level);
                for (int i = 0; i < 2; i++) w.Expect(true, "first", 4, term, [.. others, "rare", "p"]);
                w.Expect(false, "without rare", 4, term, [.. others, "p"]);
                w.Expect(true, "again", 4, term, ["rare", .. others]);
                w.Expect(false, "without the first", 4, term, [.. others[1..], "rare"]);
                w.Expect(false, "without the last", 4, term, [.. others[..^1], "rare", "q"]);
            }
    }

    // The 64th distinct name of a session has no bit in the masks.
    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void Names_past_the_masks_are_compared_too(bool value)
    {
        var w = new World(value);
        string[] wide = new string[70];
        for (int i = 0; i < wide.Length; i++) wide[i] = $"n{i}";
        foreach (string name in new[] { "n0", "n62", "n63", "n69" })
        {
            ExprId term = Term(w, "staged", w.P(name));
            for (int i = 0; i < 2; i++) w.Expect(true, name, 4, term, wide);
            w.Expect(false, $"all but {name}", 4, term, Array.FindAll(wide, n => n != name));
            w.Expect(true, $"only {name}", 4, term, name);
            w.Expect(false, $"other than {name}", 4, term, "n5");
        }
    }

    // A function without a judgment of its own is checked each time it is met.
    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void A_function_met_before_is_still_compared_with_each_expected_type(bool value)
    {
        var w = new World(value);
        NameId[] none = [];
        ExprId u = w.Arena.Const(w.N("U"), ReadOnlySpan<LevelId>.Empty);
        w.Tc.AddDeclaration(ConstantKind.Axiom, w.N("U"), none, w.Arena.Sort(w.Levels.Literal(1)), null);
        w.Tc.AddDeclaration(ConstantKind.Axiom, w.N("toU"), none,
            w.Arena.Forall(w.N("f"), w.Arena.Forall(w.N("x"), w.T, u), w.T), null);
        ExprId toU = w.Arena.Const(w.N("toU"), ReadOnlySpan<LevelId>.Empty);
        ExprId fn = w.Arena.Lam(w.N("y"), w.T, w.App(w.C("m", LevelArena.Zero), w.V(0), w.V(1), w.V(2), w.V(3)));
        ExprId h = w.C("h", LevelArena.Zero);
        for (int i = 0; i < 3; i++)
        {
            w.Expect(true, "T -> T", 4, w.App(h, fn));
            w.Expect(false, "T -> U", 4, w.App(toU, fn));
            w.Expect(false, "after a use", 4, w.App(w.C("m", LevelArena.Zero), w.App(h, fn), w.App(toU, fn), w.V(0), w.V(0)));
        }
    }
}
