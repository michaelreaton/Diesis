// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

#if DIESIS_V5
using System;
using System.Collections.Generic;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// Conversion walks a chain of nested calls that differ in their last argument one small step at
/// a time, stops when one side unfolds to the other, and gives up once no rule is left. None of
/// this may change an answer, so every acceptance here has a near miss.
/// </summary>
public sealed class Round31ConversionTests
{
    private sealed class Fixture
    {
        private readonly NameTable _names = new();
        private readonly LevelArena _levels = new();
        private readonly Env _env = new();
        public ExprArena A { get; }
        public TypeChecker Tc { get; }
        public ExprId Prop { get; }
        public ExprId Type0 { get; }
        public ExprId T { get; }

        public Fixture(bool values = true)
        {
            A = new ExprArena(_levels, blockShift: 8);
            Tc = new TypeChecker(_env, A) { MotiveUniverse = N("u"), UseValueChecker = values };
            Prop = A.Sort(LevelArena.Zero);
            Type0 = A.Sort(_levels.Literal(1));
            T = Ax("T", Type0);
            foreach (string n in new[] { "a", "b", "c" }) Ax(n, T);
        }

        public NameId N(string s) => _names.FromParts(s);
        public ExprId C(string s) => A.Const(N(s), ReadOnlySpan<LevelId>.Empty);
        public ExprId V(uint i) => A.BVar(i);
        public ExprId Pi(ExprId d, ExprId b) => A.Forall(N("x"), d, b);
        public ExprId Lam(ExprId d, ExprId b) => A.Lam(N("x"), d, b);
        public ExprId Proj(string s, uint i, ExprId e) => A.Proj(N(s), i, e);

        public ExprId App(ExprId fn, params ExprId[] args)
        {
            foreach (ExprId arg in args) fn = A.App(fn, arg);
            return fn;
        }

        public ExprId Ax(string name, ExprId type)
        {
            Tc.AddDeclaration(ConstantKind.Axiom, N(name), [], type, null);
            return C(name);
        }

        public ExprId Def(string name, ExprId type, ExprId value)
        {
            Tc.AddDeclaration(ConstantKind.Definition, N(name), [], type, value);
            return C(name);
        }

        public void Structure(string name, uint fields, ExprId mkType)
            => Tc.AddInductive(new InductiveDecl(N(name), [], Type0, 0, 0,
                [new ConstructorDecl(N("mk" + name), mkType)]), N("rec" + name));

        // Twice in both orders, so remembered answers are read back too.
        public void Same(ExprId x, ExprId y) => Expect(true, x, y);
        public void Different(ExprId x, ExprId y) => Expect(false, x, y);

        private void Expect(bool equal, ExprId x, ExprId y)
        {
            for (int round = 0; round < 2; round++)
            {
                Assert.Equal(equal, Tc.IsDefEq(x, y));
                Assert.Equal(equal, Tc.IsDefEq(y, x));
            }
        }

        /// <summary>
        /// B0 { v : T }, and Bk { up : B(k-1), v : T } with <c>tok : Bk -> B(k-1)</c> as a
        /// definition by projection, as parent instances are.
        /// </summary>
        public void Tower(int height)
        {
            Structure("B0", 1, Pi(T, C("B0")));
            for (int k = 1; k <= height; k++)
            {
                string up = "B" + (k - 1), s = "B" + k;
                Structure(s, 2, Pi(C(up), Pi(T, C(s))));
                Def("to" + k, Pi(C(s), C(up)), Lam(C(s), Proj(s, 0, V(0))));
            }
            Def("val", Pi(C("B0"), T), Lam(C("B0"), Proj("B0", 0, V(0))));
        }

        public ExprId Down(int from, ExprId e)
        {
            for (int k = from; k >= 1; k--) e = App(C("to" + k), e);
            return App(C("val"), e);
        }
    }

    [Theory]
    [InlineData(1)]
    [InlineData(2)]
    [InlineData(7)]
    public void Nested_projections_are_equal_only_when_the_innermost_values_are(int height)
    {
        var f = new Fixture();
        f.Tower(height);
        ExprId top = f.C("B" + height);
        ExprId x = f.Ax("x", top), y = f.Ax("y", top);
        ExprId alias = f.Def("alias", top, x), wrapped = f.Def("wrapped", f.Pi(top, top), f.Lam(top, f.V(0)));
        f.Same(f.Down(height, x), f.Down(height, alias));
        f.Same(f.Down(height, alias), f.Down(height, f.App(wrapped, x)));
        f.Different(f.Down(height, x), f.Down(height, y));
        f.Different(f.Down(height, alias), f.Down(height, f.App(wrapped, y)));
        // Equal before, compared again after the failures above were remembered.
        f.Same(f.Down(height, f.App(wrapped, x)), f.Down(height, x));
    }

    [Fact]
    public void A_level_whose_arguments_differ_can_still_be_equal_after_unfolding()
    {
        // The structures differ in the outer value alone, which the projection drops.
        var f = new Fixture();
        f.Tower(3);
        ExprId inner = f.Ax("inner", f.C("B2")), other = f.Ax("other", f.C("B2"));
        ExprId Top(ExprId up, string v) => f.App(f.C("mkB3"), up, f.C(v));
        ExprId p = f.Def("p", f.C("B3"), Top(inner, "a")), q = f.Def("q", f.C("B3"), Top(inner, "b"));
        ExprId r = f.Def("r", f.C("B3"), Top(other, "a"));
        f.Different(p, q);
        f.Same(f.Down(3, p), f.Down(3, q));
        f.Different(f.Down(3, p), f.Down(3, r));
        f.Different(f.Down(3, q), f.Down(3, r));
    }

    [Fact]
    public void A_function_that_ignores_its_last_argument_does_not_make_the_argument_equal()
    {
        var f = new Fixture();
        ExprId tt = f.Pi(f.T, f.T);
        ExprId g = f.Ax("g", tt), konst = f.Def("konst", f.Pi(f.T, tt), f.Lam(f.T, f.Lam(f.T, f.V(1))));
        ExprId id = f.Def("ident", tt, f.Lam(f.T, f.App(g, f.V(0))));
        ExprId a = f.C("a"), b = f.C("b"), c = f.C("c");
        f.Same(f.App(id, f.App(konst, c, a)), f.App(id, f.App(konst, c, b)));
        f.Different(f.App(id, a), f.App(id, b));
        f.Different(f.App(id, f.App(konst, a, c)), f.App(id, f.App(konst, b, c)));
        f.Different(f.App(konst, c, a), f.App(konst, a, a));
    }

    [Fact]
    public void A_difference_before_the_last_argument_is_not_skipped()
    {
        var f = new Fixture();
        ExprId two = f.Pi(f.T, f.Pi(f.T, f.T)), h = f.Ax("h", two);
        ExprId d = f.Def("d", two, f.Lam(f.T, f.Lam(f.T, f.App(h, f.V(1), f.V(0)))));
        ExprId a2 = f.Def("a2", f.T, f.C("a"));
        ExprId N(ExprId first, ExprId x, ExprId last) => f.App(d, first, f.App(d, x, last));
        ExprId a = f.C("a"), b = f.C("b"), c = f.C("c");
        f.Same(N(c, a, a2), N(c, a2, a));
        f.Different(N(c, a, a2), N(c, b, a));
        f.Different(N(b, a, a2), N(c, a, a));
        f.Different(N(c, a, a2), N(c, a, b));
    }

    [Fact]
    public void Constructors_with_unequal_fields_stay_unequal_and_unit_like_ones_equal()
    {
        var f = new Fixture();
        f.Structure("U", 0, f.C("U"));
        ExprId ofT = f.Pi(f.T, f.C("U"));
        ExprId u = f.Ax("u1", f.C("U")), v = f.Ax("u2", f.C("U"));
        f.Structure("W", 2, f.Pi(f.C("U"), f.Pi(f.T, f.C("W"))));
        ExprId W(ExprId x, string t) => f.App(f.C("mkW"), x, f.C(t));
        ExprId w = f.Ax("w", f.C("W"));
        f.Same(u, v);
        f.Same(W(u, "a"), W(v, "a"));
        f.Different(W(u, "a"), W(v, "b"));
        f.Different(W(u, "a"), w);
        f.Same(f.App(f.C("mkW"), u, f.Proj("W", 1, w)), w);
        f.Different(f.C("U"), f.C("W"));
        f.Different(ofT, f.Pi(f.T, f.C("W")));
    }

    [Fact]
    public void Two_inductive_families_or_their_parameters_are_never_joined()
    {
        var f = new Fixture();
        foreach (string s in new[] { "F", "G" })
            f.Tc.AddInductive(new InductiveDecl(f.N(s), [], f.Pi(f.T, f.Type0), 1, 0,
                [new ConstructorDecl(f.N("mk" + s), f.Pi(f.T, f.App(f.C(s), f.V(0))))]), f.N("rec" + s));
        ExprId a = f.C("a"), b = f.C("b"), a2 = f.Def("a2", f.T, a);
        f.Same(f.App(f.C("F"), a), f.App(f.C("F"), a2));
        f.Different(f.App(f.C("F"), a), f.App(f.C("F"), b));
        f.Different(f.App(f.C("F"), a), f.App(f.C("G"), a));
        // Both are unit-like, but only over one parameter.
        f.Same(f.App(f.C("mkF"), a), f.App(f.C("mkF"), a2));
        f.Different(f.App(f.C("mkF"), a), f.App(f.C("mkF"), b));
    }

    [Fact]
    public void One_side_that_unfolds_to_the_other_is_equal_and_a_sibling_is_not()
    {
        var f = new Fixture();
        ExprId tt = f.Pi(f.T, f.T), g = f.Ax("g", tt), k = f.Ax("k", tt);
        ExprId d0 = f.Def("d0", tt, f.Lam(f.T, f.App(g, f.V(0)))), e0 = f.Def("e0", tt, f.Lam(f.T, f.App(k, f.V(0))));
        ExprId d1 = f.Def("d1", tt, f.Lam(f.T, f.App(d0, f.V(0)))), e1 = f.Def("e1", tt, f.Lam(f.T, f.App(e0, f.V(0))));
        ExprId x = f.C("a");
        f.Same(f.App(d1, x), f.App(d0, x));
        f.Different(f.App(d1, x), f.App(e0, x));
        f.Different(f.App(d1, x), f.App(e1, x));
        f.Different(f.App(d1, x), f.App(d0, f.C("b")));
    }

    [Fact]
    public void A_long_chain_ends_with_an_answer_in_both_directions()
    {
        var f = new Fixture();
        ExprId tt = f.Pi(f.T, f.T), g = f.Ax("g", tt), s = f.Def("s", tt, f.Lam(f.T, f.App(g, f.V(0))));
        ExprId Chain(ExprId e) { for (int i = 0; i < 400; i++) e = f.App(s, e); return e; }
        ExprId a2 = f.Def("a2", f.T, f.C("a"));
        f.Same(Chain(f.C("a")), Chain(a2));
        f.Different(Chain(f.C("b")), Chain(a2));
    }

    [Theory]
    [InlineData(1)]
    [InlineData(2)]
    [InlineData(3)]
    [InlineData(4)]
    public void Random_nested_calls_agree_with_the_term_checker(int seed)
    {
        Fixture values = new(), terms = new(values: false);
        var pairs = new List<(ExprId, ExprId)>[2];
        int n = 0;
        foreach (Fixture f in new[] { values, terms })
        {
            var random = new Random(seed);
            f.Tower(3);
            ExprId tt = f.Pi(f.T, f.T), g = f.Ax("g", tt), top = f.C("B3");
            ExprId keep = f.Def("keep", tt, f.Lam(f.T, f.App(g, f.V(0))));
            ExprId drop = f.Def("drop", tt, f.Lam(f.T, f.C("c")));
            ExprId same = f.Def("same", tt, f.Lam(f.T, f.V(0)));
            var tops = new List<ExprId> { f.Ax("x", top), f.Ax("y", top) };
            tops.Add(f.Def("x2", top, tops[0]));
            for (int i = 0; i < 2; i++)
                tops.Add(f.Def("m" + i, top, f.App(f.C("mkB3"), f.App(f.C("to3"), tops[i]), f.C(i == 0 ? "a" : "b"))));
            ExprId Term(int depth) => depth == 0
                ? random.Next(3) == 0 ? f.C(random.Next(2) == 0 ? "a" : "c") : f.Down(3, tops[random.Next(tops.Count)])
                : f.App(new[] { keep, keep, drop, same }[random.Next(4)], Term(depth - 1));
            var list = pairs[n++] = [];
            for (int i = 0; i < 150; i++) { int d = random.Next(4); list.Add((Term(d), Term(d))); }
        }
        int equal = 0;
        for (int i = 0; i < pairs[0].Count; i++)
        {
            bool expected = terms.Tc.IsDefEq(pairs[1][i].Item1, pairs[1][i].Item2);
            Assert.Equal(expected, values.Tc.IsDefEq(pairs[0][i].Item1, pairs[0][i].Item2));
            if (expected) equal++;
        }
        Assert.InRange(equal, 10, pairs[0].Count - 10);
    }
}
#endif
