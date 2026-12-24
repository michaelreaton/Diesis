// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

#if DIESIS_V5
using System;
using System.Collections.Generic;
using System.Linq;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// Reading one field of a record written after <c>let</c>s evaluates only the values the field
/// needs, and a recursor rule hands its fields to the minor premise without an environment. Both
/// must bind every variable as full reduction does, so every acceptance has a near miss.
/// </summary>
public sealed class Round36Slot274Tests
{
    private sealed class Fixture
    {
        public NameTable Names { get; } = new();
        public LevelArena Levels { get; } = new();
        public ExprArena A { get; }
        public TypeChecker Tc { get; }
        public ExprId Prop { get; }
        public ExprId Type0 { get; }
        public ExprId T { get; }

        public Fixture()
        {
            A = new ExprArena(Levels);
            Tc = new TypeChecker(new Env(), A) { MotiveUniverse = Names.FromParts("u"), UseValueChecker = true };
            Prop = A.Sort(LevelArena.Zero);
            Type0 = A.Sort(Levels.Literal(1));
            T = Ax("T", Type0);
            foreach (string n in new[] { "a", "b", "c" }) Ax(n, T);
            Ax("f", Pi(T, T));
            Ax("g", Pi(T, Pi(T, T)));
            // R = { x : T, y : T }
            Structure("R", Pi(T, Pi(T, C("R"))));
        }

        public NameId N(string s) => Names.FromParts(s);
        public ExprId C(string s) => A.Const(N(s), ReadOnlySpan<LevelId>.Empty);
        public ExprId V(int i) => A.BVar((uint)i);
        public ExprId Pi(ExprId d, ExprId b) => A.Forall(N("x"), d, b);
        public ExprId Lam(ExprId d, ExprId b) => A.Lam(N("x"), d, b);
        public ExprId Let(ExprId type, ExprId value, ExprId body) => A.Let(N("v"), type, value, body);
        public ExprId App(ExprId fn, params ExprId[] args) => args.Aggregate(fn, (head, arg) => A.App(head, arg));
        public ExprId G(ExprId x, ExprId y) => App(C("g"), x, y);
        public ExprId Mk(ExprId x, ExprId y) => App(C("mkR"), x, y);
        public ExprId Read(uint field, ExprId record) => A.Proj(N("R"), field, record);
        public ExprId Pis(int count, ExprId body) => Enumerable.Range(0, count).Aggregate(body, (b, _) => Pi(T, b));
        public ExprId Lams(int count, ExprId body) => Enumerable.Range(0, count).Aggregate(body, (b, _) => Lam(T, b));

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

        public ExprId[] Constants(string prefix, int count)
            => [.. Enumerable.Range(0, count).Select(i => Ax(prefix + i, T))];

        public void Structure(string name, ExprId mkType) => Data(name, ("mk" + name, mkType));

        public void Data(string name, params (string Name, ExprId Type)[] constructors)
            => Tc.AddInductive(new InductiveDecl(N(name), [], Type0, 0, 0,
                [.. constructors.Select(c => new ConstructorDecl(N(c.Name), c.Type))]), N("rec" + name));

        /// <summary>The recursor of <paramref name="name"/> into a constant type in <c>Type</c>.</summary>
        public ExprId Rec(string name, ExprId result, ExprId major, params ExprId[] minors)
            => App(App(A.Const(N("rec" + name), [Levels.Literal(1)]), Lam(C(name), result)), [.. minors, major]);

        private readonly Dictionary<ExprId, (ExprId Is, ExprId Holds)> _predicates = [];
        private readonly List<(bool Equal, ExprId Left, ExprId Right, ExprId Goal, ExprId Proof)> _cases = [];
        private int _checked;

        public void Same(ExprId type, ExprId left, ExprId right) => Case(true, type, left, right);
        public void Different(ExprId type, ExprId left, ExprId right) => Case(false, type, left, right);

        // A proof of Is left serves as a proof of Is right exactly when the two are equal.
        private void Case(bool equal, ExprId type, ExprId left, ExprId right)
        {
            if (!_predicates.TryGetValue(type, out var over))
            {
                int k = _predicates.Count;
                ExprId holds = Ax("Is" + k, Pi(type, Prop));
                _predicates[type] = over = (holds, Ax("is" + k, Pi(type, App(holds, V(0)))));
            }
            _cases.Add((equal, left, right, App(over.Is, right), App(over.Holds, left)));
            _cases.Add((equal, right, left, App(over.Is, left), App(over.Holds, right)));
        }

        /// <summary>Compares every pair twice, on its own and while a declaration is checked.</summary>
        public void Run()
        {
            for (int round = 0; round < 2; round++)
            {
                foreach (var c in _cases) Assert.Equal(c.Equal, Tc.IsDefEq(c.Left, c.Right));
                foreach (var c in _cases)
                {
                    void Check() => Tc.AddDeclaration(ConstantKind.Theorem, N("check" + _checked++), [], c.Goal, c.Proof);
                    if (c.Equal) Check();
                    else Assert.Throws<TypeCheckException>(Check);
                }
            }
        }
    }

    // let v0 := c0; ...; let v(n-1) := c(n-1); mkR v(k) v(n-1-k)
    [Theory]
    [InlineData(1)]
    [InlineData(2)]
    [InlineData(15)]
    [InlineData(16)]
    [InlineData(17)]
    [InlineData(32)]
    [InlineData(33)]
    [InlineData(40)]
    public void A_field_reads_its_own_let(int lets)
    {
        var f = new Fixture();
        ExprId[] c = f.Constants("c", lets + 1);
        foreach (int k in new[] { 0, 1, lets / 2, lets - 2, lets - 1 }.Where(k => k >= 0 && k < lets).Distinct())
        {
            ExprId body = f.Mk(f.V(lets - 1 - k), f.V(k));
            for (int i = lets - 1; i >= 0; i--) body = f.Let(f.T, c[i], body);
            ExprId r = f.Def("r" + k, f.C("R"), body);
            f.Same(f.T, f.Read(0, r), c[k]);
            f.Different(f.T, f.Read(0, r), c[k + 1]);
            f.Same(f.T, f.Read(1, r), c[lets - 1 - k]);
            f.Different(f.T, f.Read(1, r), c[lets - k]);
        }
        f.Run();
    }

    // Every let reads the one before, so the last needs all of them. The other field needs only the first.
    [Theory]
    [InlineData(2)]
    [InlineData(16)]
    [InlineData(17)]
    [InlineData(33)]
    [InlineData(40)]
    public void A_let_read_through_later_lets_is_evaluated(int lets)
    {
        var f = new Fixture();
        ExprId body = f.Mk(f.V(0), f.V(lets - 1));
        for (int i = lets - 1; i > 0; i--) body = f.Let(f.T, f.App(f.C("f"), f.V(0)), body);
        ExprId r = f.Def("r", f.C("R"), f.Let(f.T, f.C("a"), body));
        ExprId Power(ExprId x, int n) => Enumerable.Range(0, n).Aggregate(x, (e, _) => f.App(f.C("f"), e));
        f.Same(f.T, f.Read(0, r), Power(f.C("a"), lets - 1));
        f.Different(f.T, f.Read(0, r), Power(f.C("a"), lets));
        f.Different(f.T, f.Read(0, r), Power(f.C("a"), lets - 2));
        f.Different(f.T, f.Read(0, r), Power(f.C("b"), lets - 1));
        f.Same(f.T, f.Read(1, r), f.C("a"));
        f.Different(f.T, f.Read(1, r), f.App(f.C("f"), f.C("a")));
        f.Run();
    }

    // Lets alternate between two chains, v(i) := g v(i-2) x(i mod m), so a field needs every other one.
    [Theory]
    [InlineData(1, 5)]
    [InlineData(3, 16)]
    [InlineData(15, 16)]
    [InlineData(16, 16)]
    [InlineData(17, 4)]
    [InlineData(16, 17)]
    [InlineData(20, 36)]
    public void Arguments_and_lets_keep_their_places(int arguments, int lets)
    {
        var f = new Fixture();
        ExprId[] args = f.Constants("c", arguments);
        ExprId Argument(int j, int depth) => f.V(depth + arguments - 1 - j);
        ExprId body = f.Mk(f.V(0), f.V(1));
        var values = new ExprId[lets];
        for (int i = 0; i < lets; i++)
            values[i] = f.G(i < 2 ? f.C(i == 0 ? "a" : "b") : values[i - 2], args[i % arguments]);
        for (int i = lets - 1; i >= 0; i--)
            body = f.Let(f.T, f.G(i < 2 ? f.C(i == 0 ? "a" : "b") : f.V(1), Argument(i % arguments, i)), body);
        ExprId r = f.App(f.Def("r", f.Pis(arguments, f.C("R")), f.Lams(arguments, body)), args);
        f.Same(f.T, f.Read(0, r), values[^1]);
        f.Different(f.T, f.Read(0, r), values[^2]);
        f.Same(f.T, f.Read(1, r), values[^2]);
        f.Different(f.T, f.Read(1, r), values[^1]);
        f.Run();
    }

    [Fact]
    public void A_let_that_is_a_function_keeps_the_lets_it_reads()
    {
        var f = new Fixture();
        ExprId a = f.C("a"), b = f.C("b"), c = f.C("c"), fn = f.Pi(f.T, f.T);
        // fun s => let v := s; let w := b; let h := fun z => g v z; mkR (h w) (g w (h v))
        ExprId body = f.Let(f.T, f.V(0), f.Let(f.T, b, f.Let(fn, f.Lam(f.T, f.G(f.V(2), f.V(0))),
            f.Mk(f.App(f.V(0), f.V(1)), f.G(f.V(1), f.App(f.V(0), f.V(2)))))));
        ExprId r = f.App(f.Def("r", f.Pi(f.T, f.C("R")), f.Lam(f.T, body)), a);
        f.Same(f.T, f.Read(0, r), f.G(a, b));
        f.Different(f.T, f.Read(0, r), f.G(b, a));
        f.Different(f.T, f.Read(0, r), f.G(b, b));
        f.Same(f.T, f.Read(1, r), f.G(b, f.G(a, a)));
        f.Different(f.T, f.Read(1, r), f.G(b, f.G(b, a)));

        // F = { run : T -> T, at : T }, with a field that reads lets under its own binder.
        f.Structure("F", f.Pi(fn, f.Pi(f.T, f.C("F"))));
        ExprId run = f.Lam(f.T, f.G(f.V(3), f.G(f.V(0), f.V(1))));
        ExprId q = f.Def("q", f.C("F"), f.Let(f.T, a, f.Let(f.T, b, f.Let(f.T, c, f.App(f.C("mkF"), run, f.V(1))))));
        ExprId read = f.A.Proj(f.N("F"), 0, q);
        f.Same(fn, read, f.Lam(f.T, f.G(a, f.G(f.V(0), c))));
        f.Different(fn, read, f.Lam(f.T, f.G(a, f.G(f.V(0), b))));
        f.Different(fn, read, f.Lam(f.T, f.G(b, f.G(f.V(0), c))));
        f.Same(f.T, f.App(read, b), f.G(a, f.G(b, c)));
        f.Different(f.T, f.App(read, a), f.G(a, f.G(b, c)));
        f.Run();
    }

    [Fact]
    public void Universe_arguments_reach_the_lets_a_field_reads()
    {
        var f = new Fixture();
        NameId u = f.N("w");
        LevelId w = f.Levels.Param(u);
        ExprId below = f.A.Sort(f.Levels.Succ(w));
        f.Tc.AddInductive(new InductiveDecl(f.N("Big"), [u], f.A.Sort(f.Levels.Succ(f.Levels.Succ(w))), 0, 0,
            [new ConstructorDecl(f.N("mkBig"), f.Pi(below, f.Pi(below, f.A.Const(f.N("Big"), [w]))))]), f.N("Big.rec"));
        // let s := Sort w; let t := s -> s; mkBig t s
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("sorts"), [u], f.A.Const(f.N("Big"), [w]),
            f.Let(below, f.A.Sort(w), f.Let(f.A.Sort(f.Levels.Succ(w)), f.A.Sort(w),
                f.App(f.A.Const(f.N("mkBig"), [w]), f.V(0), f.V(1)))));
        for (int round = 0; round < 2; round++)
            for (int i = 0; i < 3; i++)
                for (int j = 0; j < 3; j++)
                    for (uint field = 0; field < 2; field++)
                    {
                        ExprId read = f.A.Proj(f.N("Big"), field, f.A.Const(f.N("sorts"), [f.Levels.Literal(i)]));
                        Assert.Equal(i == j, f.Tc.IsDefEq(read, f.A.Sort(f.Levels.Literal(j))));
                    }
    }

    // fun x0 ... x(m-1) t => rec (fun y0 ... y(k-1) => g x(i) y(j)) t, applied to distinct constants.
    // With a recursive field in front, its hypothesis is one more binder at the end. The body reads it
    // too, because a definition that ignores its hypotheses is reduced as a match.
    [Theory]
    [InlineData(0, 1)]
    [InlineData(0, 16)]
    [InlineData(0, 17)]
    [InlineData(0, 40)]
    [InlineData(1, 1)]
    [InlineData(3, 15)]
    [InlineData(3, 16)]
    [InlineData(3, 17)]
    [InlineData(13, 16)]
    [InlineData(14, 16)]
    [InlineData(15, 16)]
    [InlineData(29, 1)]
    [InlineData(30, 1)]
    [InlineData(31, 1)]
    [InlineData(36, 4)]
    [InlineData(5, 33)]
    public void A_minor_premise_reads_captured_variables_and_fields_apart(int captured, int fields)
    {
        MinorPremise(captured, fields, recursive: false);
        MinorPremise(captured, fields, recursive: true);
    }

    private static void MinorPremise(int captured, int fields, bool recursive)
    {
        var f = new Fixture();
        ExprId[] x = f.Constants("x_", captured + 1), y = f.Constants("y_", fields + 1);
        if (recursive) f.Data("D", ("nil", f.C("D")), ("mkD", f.Pi(f.C("D"), f.Pis(fields, f.C("D")))));
        else f.Structure("D", f.Pis(fields, f.C("D")));
        ExprId major = f.App(recursive ? f.App(f.C("mkD"), f.C("nil")) : f.C("mkD"), y[..fields]);
        int before = recursive ? 1 : 0, after = before;
        ExprId fn = f.Pi(f.T, f.T);
        // The hypothesis is c, or f where the result is a function.
        ExprId Seen(ExprId body) => recursive ? f.G(body, f.V(0)) : body;
        ExprId SeenAt(ExprId body, ExprId z) => recursive ? f.G(body, f.App(f.V(1), z)) : body;
        ExprId With(ExprId value) => recursive ? f.G(value, f.C("c")) : value;
        ExprId WithAt(ExprId value, ExprId z) => recursive ? f.G(value, f.App(f.C("f"), z)) : value;
        int[] Ends(int count) => count == 0 ? [-1] : [.. new[] { 0, count / 2, count - 1 }.Distinct()];
        foreach (int i in Ends(captured))
            foreach (int j in Ends(fields))
            {
                // One more binder, for the major premise, stands between the two groups.
                ExprId Captured(int depth) => i < 0 ? f.C("a") : f.V(depth + before + fields + after + captured - i);
                ExprId Whole(ExprId result, ExprId nil, ExprId body) => f.Lams(captured, f.Lam(f.C("D"), recursive
                    ? f.Rec("D", result, f.V(0), nil, f.Lam(f.C("D"), f.Lams(fields, f.Lam(result, body))))
                    : f.Rec("D", result, f.V(0), f.Lams(fields, body))));
                ExprId Type(ExprId result) => f.Pis(captured, f.Pi(f.C("D"), result));
                ExprId left = i < 0 ? f.C("a") : x[i], other = i < 0 ? f.C("b") : x[i + 1];

                ExprId d = f.Def($"d{i}_{j}", Type(f.T), Whole(f.T, f.C("c"), Seen(f.G(Captured(0), f.V(after + fields - 1 - j)))));
                ExprId read = f.App(d, [.. x[..captured], major]);
                f.Same(f.T, read, With(f.G(left, y[j])));
                f.Different(f.T, read, With(f.G(other, y[j])));
                f.Different(f.T, read, With(f.G(left, y[j + 1])));
                f.Different(f.T, read, With(f.G(y[j], left)));

                // The same under a binder of the body, so that a closure keeps what it reads.
                ExprId e = f.App(f.Def($"e{i}_{j}", Type(fn), Whole(fn, f.C("f"), f.Lam(f.T,
                    SeenAt(f.G(f.G(Captured(1), f.V(0)), f.V(after + fields - j)), f.V(0))))), [.. x[..captured], major]);
                ExprId At(ExprId first, ExprId z, ExprId last) => WithAt(f.G(f.G(first, z), last), z);
                f.Same(fn, e, f.Lam(f.T, At(left, f.V(0), y[j])));
                f.Different(fn, e, f.Lam(f.T, At(other, f.V(0), y[j])));
                f.Different(fn, e, f.Lam(f.T, At(left, f.V(0), y[j + 1])));
                f.Same(f.T, f.App(e, f.C("c")), At(left, f.C("c"), y[j]));
                f.Different(f.T, f.App(e, f.C("c")), At(left, f.C("b"), y[j]));
            }
        f.Run();
    }

    // L = tip T | node L T
    private static Fixture Lists()
    {
        var f = new Fixture();
        f.Data("L", ("tip", f.Pi(f.T, f.C("L"))), ("node", f.Pi(f.C("L"), f.Pi(f.T, f.C("L")))));
        return f;
    }

    private static ExprId Fold(Fixture f, string name, ExprId step)
        => f.Def(name, f.Pi(f.T, f.Pi(f.C("L"), f.T)), f.Lam(f.T, f.Lam(f.C("L"),
            f.Rec("L", f.T, f.V(0), f.Lam(f.T, f.G(f.V(2), f.V(0))), step))));

    [Fact]
    public void Hypotheses_and_fields_are_given_in_order()
    {
        Fixture f = Lists();
        ExprId a = f.C("a"), b = f.C("b"), c = f.C("c");
        ExprId Step(ExprId rest) => f.Lam(f.C("L"), f.Lam(f.T, rest));
        // Under the hypothesis: 0 the hypothesis, 1 the element, 2 the tail, 4 the captured argument.
        ExprId whole = Fold(f, "whole", Step(f.Lam(f.T, f.G(f.G(f.V(4), f.V(1)), f.V(0)))));
        // A let between the binders ends the first run of them.
        ExprId split = Fold(f, "split", Step(f.Let(f.T, f.G(f.V(3), f.V(0)), f.Lam(f.T, f.G(f.V(1), f.V(0))))));
        // No binder for the hypothesis at all: it is applied.
        ExprId applied = Fold(f, "applied", Step(f.App(f.C("g"), f.G(f.V(3), f.V(0)))));
        ExprId tip = f.App(f.C("tip"), a), one = f.App(f.C("node"), tip, b), two = f.App(f.C("node"), one, a);
        ExprId atOne = f.G(f.G(c, b), f.G(c, a)), atTwo = f.G(f.G(c, a), atOne);
        foreach (ExprId fold in new[] { whole, split, applied })
        {
            f.Same(f.T, f.App(fold, c, one), atOne);
            f.Different(f.T, f.App(fold, c, one), f.G(f.G(b, c), f.G(c, a)));
            f.Different(f.T, f.App(fold, c, one), f.G(f.G(c, b), f.G(c, b)));
            f.Same(f.T, f.App(fold, c, two), atTwo);
            f.Different(f.T, f.App(fold, c, two), f.G(f.G(c, b), atOne));
            f.Different(f.T, f.App(fold, c, two), f.App(fold, b, two));
        }
        // The hypothesis and the element are not read.
        ExprId skip = Fold(f, "skip", Step(f.Lam(f.T, f.V(4))));
        f.Same(f.T, f.App(skip, c, two), c);
        f.Different(f.T, f.App(skip, c, two), a);
        f.Run();
    }

    [Fact]
    public void Universe_arguments_reach_a_minor_premise()
    {
        Fixture f = Lists();
        NameId u = f.N("w");
        LevelId w = f.Levels.Param(u);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("k"), [u], f.Pi(f.A.Sort(w), f.Pi(f.T, f.T)), null);
        // K i x := k.{i+1} (Sort i) x
        ExprId K(LevelId level, ExprId x) => f.App(f.A.Const(f.N("k"), [f.Levels.Succ(level)]), f.A.Sort(level), x);
        // fun s l => rec (fun x => x) (fun l x h => g s (K w h)) l
        ExprId body = f.Rec("L", f.T, f.V(0), f.Lam(f.T, f.V(0)),
            f.Lam(f.C("L"), f.Lam(f.T, f.Lam(f.T, f.G(f.V(4), K(w, f.V(0)))))));
        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("fold"), [u],
            f.Pi(f.T, f.Pi(f.C("L"), f.T)), f.Lam(f.T, f.Lam(f.C("L"), body)));
        ExprId a = f.C("a"), b = f.C("b"), list = f.App(f.C("node"), f.App(f.C("tip"), a), b);
        for (int round = 0; round < 2; round++)
            for (int i = 0; i < 3; i++)
                for (int j = 0; j < 3; j++)
                {
                    LevelId at = f.Levels.Literal(i), other = f.Levels.Literal(j);
                    ExprId fold = f.App(f.A.Const(f.N("fold"), [at]), b, list);
                    Assert.Equal(i == j, f.Tc.IsDefEq(fold, f.G(b, K(other, a))));
                    Assert.False(f.Tc.IsDefEq(fold, f.G(a, K(other, a))));
                }
    }

    // Each step reads its hypothesis twice, and each record the one before twice. Without what
    // is remembered of a value, 60 levels would take 2^60 steps.
    [Fact]
    public void Values_read_twice_at_every_level_stay_linear()
    {
        Fixture f = Lists();
        ExprId a = f.C("a"), b = f.C("b"), c = f.C("c");
        ExprId twice = Fold(f, "twice", f.Lam(f.C("L"), f.Lam(f.T, f.Lam(f.T, f.G(f.V(0), f.V(0))))));
        ExprId list = f.App(f.C("tip"), a), other = f.App(f.C("tip"), b);
        ExprId expected = f.G(c, a);
        ExprId record = f.Def("d0", f.C("R"), f.Let(f.T, a, f.Mk(f.V(0), b)));
        for (int i = 1; i <= 60; i++)
        {
            list = f.App(f.C("node"), list, a);
            other = f.App(f.C("node"), other, a);
            expected = f.G(expected, expected);
            // let s := prev.y; let t := prev.x; mkR s t
            record = f.Def("d" + i, f.C("R"), f.Let(f.T, f.Read(1, record), f.Let(f.T, f.Read(0, record), f.Mk(f.V(1), f.V(0)))));
        }
        f.Same(f.T, f.App(twice, c, list), expected);
        f.Different(f.T, f.App(twice, c, other), expected);
        f.Same(f.T, f.Read(0, record), a);
        f.Different(f.T, f.Read(0, record), b);
        f.Same(f.T, f.Read(1, record), b);
        f.Tc.FuelPerDeclaration = 200_000;
        f.Run();
    }

    [Fact]
    public void A_read_or_a_rule_stopped_at_any_step_leaves_no_wrong_answer_behind()
    {
        Fixture f = Lists();
        ExprId a = f.C("a"), b = f.C("b"), c = f.C("c");
        ExprId fold = Fold(f, "fold", f.Lam(f.C("L"), f.Lam(f.T, f.Lam(f.T, f.G(f.V(4), f.G(f.V(1), f.V(0)))))));
        ExprId two = f.App(f.C("node"), f.App(f.C("node"), f.App(f.C("tip"), a), b), a);
        ExprId r = f.App(f.Def("r", f.Pi(f.C("L"), f.C("R")), f.Lam(f.C("L"),
            f.Let(f.T, f.App(fold, c, f.V(0)), f.Let(f.T, f.App(fold, b, f.V(1)), f.Mk(f.V(1), f.V(0)))))), two);
        ExprId expected = f.G(c, f.G(a, f.G(c, f.G(b, f.G(c, a)))));
        f.Ax("Is", f.Pi(f.T, f.Prop));
        f.Ax("is", f.App(f.C("Is"), expected));
        long whole = f.Tc.FuelPerDeclaration;
        int stopped = 0;
        for (int limit = 1; limit <= 60; limit++)
        {
            f.Tc.FuelPerDeclaration = limit;
            try { f.Tc.AddDeclaration(ConstantKind.Theorem, f.N("t" + limit), [], f.App(f.C("Is"), f.Read(0, r)), f.C("is")); }
            catch (BudgetExceededException) { stopped++; }
            f.Tc.FuelPerDeclaration = whole;
            f.Tc.ResetFuel();
            Assert.True(f.Tc.IsDefEq(f.Read(0, r), expected));
            Assert.False(f.Tc.IsDefEq(f.Read(1, r), expected));
            Assert.Throws<TypeCheckException>(() => f.Tc.AddDeclaration(
                ConstantKind.Theorem, f.N("bad" + limit), [], f.App(f.C("Is"), f.Read(1, r)), f.C("is")));
        }
        Assert.InRange(stopped, 1, 59);
    }
}
#endif
