// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// Two functions are compared binder by binder, with the universe lists and the depth to restore
/// kept in one place that the comparison of an inner domain reads. A chain of projections that comes
/// to the other side as it stands ends there. Every acceptance has rejections beside it that differ
/// in one domain, one universe or one step.
/// </summary>
public sealed class Round37Slot283Tests
{
    private const BindingFlags Hidden = BindingFlags.Instance | BindingFlags.NonPublic;

    private sealed class World
    {
        internal NameTable Names { get; } = new();
        internal LevelArena Levels { get; } = new();
        internal ExprArena A { get; }
        internal TypeChecker Tc { get; }
        internal ExprId T { get; }
        internal ExprId Type0 { get; }
        internal LevelId U { get; }

        internal World()
        {
            A = new ExprArena(Levels);
            Tc = new TypeChecker(new Env(), A) { MotiveUniverse = N("motive"), UseValueChecker = true };
            Type0 = A.Sort(Levels.Literal(1));
            U = Levels.Param(N("u"));
            Axiom("T", Type0);
            T = C("T");
            Axiom("a", T);
            Axiom("b", T);
            Axiom("P", Pi(T, Type0));
            Axiom("Q", Pi(T, Type0));
            Axiom("k", Pi(T, T));
            // The same family written another way, and one that is not.
            Define("P2", Pi(T, Type0), Lam(T, App(C("P"), V(0))));
            Define("PatA", Pi(T, Type0), Lam(T, App(C("P"), C("a"))));
        }

        internal NameId N(string s) => Names.FromParts(s);
        internal ExprId C(string s, params LevelId[] levels) => A.Const(N(s), levels);
        internal ExprId V(uint i) => A.BVar(i);
        internal ExprId Pi(ExprId d, ExprId b) => A.Forall(N("x"), d, b);
        internal ExprId Lam(ExprId d, ExprId b) => A.Lam(N("x"), d, b);
        internal ExprId App(ExprId f, params ExprId[] args) => args.Aggregate(f, (g, x) => A.App(g, x));
        internal void Axiom(string name, ExprId type, params NameId[] ups)
            => Tc.AddDeclaration(ConstantKind.Axiom, N(name), ups, type, null);
        internal void Define(string name, ExprId type, ExprId value, params NameId[] ups)
            => Tc.AddDeclaration(ConstantKind.Definition, N(name), ups, type, value);

        // fun (x : T) (p1 : family 1 x) .. (pn : family n x) => body, where x is n binders up at the end.
        internal ExprId Function(int inner, Func<int, string> family, Func<int, ExprId> body)
        {
            ExprId e = body(inner);
            for (int i = inner; i >= 1; i--) e = Lam(App(C(family(i)), V((uint)(i - 1))), e);
            return Lam(T, e);
        }

        internal void Answer(bool want, ExprId left, ExprId right)
        {
            for (int round = 0; round < 2; round++)
            {
                Assert.Equal(want, Tc.IsDefEq(left, right));
                Assert.Equal(want, Tc.IsDefEq(right, left));
            }
        }
    }

    [Theory]
    [InlineData(1)]
    [InlineData(2)]
    [InlineData(5)]
    [InlineData(31)]
    [InlineData(33)]
    [InlineData(70)]
    public void A_wrong_domain_is_seen_at_every_place(int inner)
    {
        // Each function pair in a checker of its own as well, so that no kept answer helps.
        var shared = new World();
        IEnumerable<int> places = inner <= 5 ? Enumerable.Range(1, inner) : [1, 2, inner / 2, inner - 1, inner];
        foreach (int place in places)
            foreach (World w in new[] { shared, new World() })
            {
                ExprId Body(int n) => w.App(w.C("k"), w.V((uint)n));
                ExprId plain = w.Function(inner, _ => "P", Body);
                w.Answer(true, plain, w.Function(inner, i => i == place ? "P2" : "P", Body));
                w.Answer(true, plain, w.Function(inner, _ => "P2", Body));
                w.Answer(false, plain, w.Function(inner, i => i == place ? "Q" : "P", Body));
                w.Answer(false, plain, w.Function(inner, i => i == place ? "PatA" : "P", Body));
                w.Answer(false, plain, w.Function(inner, i => i == place ? "Q" : "P2", Body));
            }
    }

    [Theory]
    [InlineData(1)]
    [InlineData(4)]
    [InlineData(40)]
    public void The_body_is_still_compared_after_equal_domains(int inner)
    {
        var w = new World();
        ExprId X(int n) => w.V((uint)n);
        ExprId left = w.Function(inner, _ => "P", n => w.App(w.C("k"), X(n)));
        w.Answer(true, left, w.Function(inner, _ => "P2", n => w.App(w.Lam(w.T, w.App(w.C("k"), w.V(0))), X(n))));
        w.Answer(false, left, w.Function(inner, _ => "P2", n => w.App(w.C("k"), w.C("a"))));
        w.Answer(false, left, w.Function(inner, _ => "P2", X));
    }

    // One term under two universe lists is one function only if the lists agree where it reads them.
    [Theory]
    [InlineData(1)]
    [InlineData(3)]
    [InlineData(20)]
    public void Inner_domains_are_read_under_the_universes_of_their_own_side(int inner)
    {
        var w = new World();
        NameId u = w.N("u");
        LevelId one = w.Levels.Literal(1), two = w.Levels.Literal(2);
        // F.{u} and G.{u} are fun (x : T) (A1 .. An : Sort u) => k x, with the sorts of G under a redex.
        ExprId SortU() => w.A.Sort(w.U);
        ExprId type = w.T, f = w.App(w.C("k"), w.V((uint)inner)), g = f;
        for (int i = 0; i < inner; i++)
        {
            type = w.Pi(SortU(), type);
            f = w.Lam(SortU(), f);
            g = w.Lam(w.App(w.Lam(w.T, SortU()), w.C("a")), g);
        }
        type = w.Pi(w.T, type);
        w.Define("F", type, w.Lam(w.T, f), u);
        w.Define("G", type, w.Lam(w.T, g), u);
        foreach (string left in new[] { "F", "G" })
            foreach (string right in new[] { "F", "G" })
                foreach (LevelId l in new[] { one, two })
                    foreach (LevelId r in new[] { one, two })
                        w.Answer(l == r, w.C(left, l), w.C(right, r));
        ExprId Written(LevelId level)
        {
            ExprId e = w.App(w.C("k"), w.V((uint)inner));
            for (int i = 0; i < inner; i++) e = w.Lam(w.A.Sort(level), e);
            return w.Lam(w.T, e);
        }
        w.Answer(true, w.C("G", one), Written(one));
        w.Answer(false, w.C("G", one), Written(two));
        w.Answer(false, w.C("G", two), Written(one));
    }

    // A comparison that ends early, either way, leaves the depth as it was: the answers after it are right.
    [Fact]
    public void Comparisons_that_end_inside_the_binders_leave_nothing_behind()
    {
        var w = new World();
        ExprId Body(int n) => w.App(w.C("k"), w.V((uint)n));
        for (int inner = 1; inner < 12; inner++)
        {
            ExprId left = w.Function(inner, _ => "P", Body);
            w.Answer(false, left, w.Function(inner, i => i == inner ? "Q" : "P2", Body));
            // Nested: the domain of an inner binder is itself about functions.
            w.Axiom("H" + inner, w.Pi(w.A.Forall(w.N("x"), w.T, w.T), w.Type0));
            ExprId Outer(string head, string at) => w.Lam(w.T, w.Lam(w.App(w.C("H" + inner), w.Lam(w.T, w.App(w.C(head), w.V(0)))),
                w.Lam(w.App(w.C(at), w.V(1)), w.App(w.C("k"), w.V(2)))));
            if (inner == 1) w.Define("k2", w.Pi(w.T, w.T), w.Lam(w.T, w.App(w.C("k"), w.V(0))));
            w.Answer(true, Outer("k", "P"), Outer("k2", "P2"));
            w.Answer(false, Outer("k", "P"), Outer("k2", "Q"));
            w.Answer(false, Outer("k", "P"), Outer("k2", "PatA"));
        }
        NameId bad = w.N("bad"), good = w.N("good");
        ExprId eqType = w.Pi(w.T, w.Pi(w.App(w.C("P"), w.V(0)), w.App(w.C("P2"), w.V(1))));
        Assert.Throws<TypeCheckException>(() => w.Tc.AddDeclaration(ConstantKind.Definition, bad, [], eqType,
            w.Lam(w.T, w.Lam(w.App(w.C("Q"), w.V(0)), w.V(0)))));
        w.Tc.AddDeclaration(ConstantKind.Definition, good, [], eqType, w.Lam(w.T, w.Lam(w.App(w.C("P2"), w.V(0)), w.V(0))));
    }

    // One term in two environments is one function only if they agree where the term reads them.
    [Theory]
    [InlineData(1)]
    [InlineData(3)]
    [InlineData(40)]
    public void Inner_domains_are_read_in_the_environment_of_their_own_side(int inner)
    {
        var w = new World();
        w.Define("a2", w.T, w.App(w.Lam(w.T, w.V(0)), w.C("a")));
        for (int place = 1; place <= inner; place += Math.Max(1, inner / 3))
        {
            // fun (y x : T) (p1 : P x) .. (at one place P y) .. => k x
            ExprId type = w.T, e = w.App(w.C("k"), w.V((uint)inner));
            for (int i = inner; i >= 1; i--)
            {
                ExprId domain = w.App(w.C("P"), w.V((uint)(i == place ? i : i - 1)));
                e = w.Lam(domain, e);
                type = w.Pi(domain, type);
            }
            string name = "E" + place;
            w.Define(name, w.Pi(w.T, w.Pi(w.T, type)), w.Lam(w.T, w.Lam(w.T, e)));
            w.Answer(false, w.App(w.C(name), w.C("a")), w.App(w.C(name), w.C("b")));
            w.Answer(true, w.App(w.C(name), w.C("a")), w.App(w.C(name), w.C("a2")));
            w.Answer(false, w.App(w.C(name), w.C("a2")), w.App(w.C(name), w.C("b")));
        }
    }

    [Theory]
    [InlineData(1)]
    [InlineData(6)]
    public void The_body_is_read_under_the_universes_of_its_own_side(int inner)
    {
        var w = new World();
        NameId u = w.N("u");
        LevelId one = w.Levels.Literal(1), two = w.Levels.Literal(2);
        w.Axiom("c", w.T, u);
        ExprId type = w.T, e = w.C("c", w.U);
        for (int i = 0; i < inner; i++) (type, e) = (w.Pi(w.T, type), w.Lam(w.T, e));
        w.Define("F", type, e, u);
        ExprId Written(LevelId level)
        {
            ExprId f = w.App(w.Lam(w.T, w.C("c", level)), w.C("a"));
            for (int i = 0; i < inner; i++) f = w.Lam(w.T, f);
            return f;
        }
        foreach (LevelId l in new[] { one, two })
            foreach (LevelId r in new[] { one, two })
            {
                w.Answer(l == r, w.C("F", l), w.C("F", r));
                w.Answer(l == r, w.C("F", l), Written(r));
            }
    }

#if DIESIS_V5
    // N = { next : N', tag : T -> T } in layers, so that one chain of reads passes through every layer.
    private sealed class Layers
    {
        internal World W { get; } = new();
        internal int Count { get; }
        internal ValueChecker Checker { get; }

        internal Layers(int count)
        {
            Count = count;
            World w = W;
            w.Axiom("S0", w.Type0);
            w.Axiom("s0", w.C("S0"));
            w.Axiom("t0", w.C("S0"));
            for (int i = 1; i <= count; i++)
            {
                ExprId below = w.C("S" + (i - 1)), here = w.C("S" + i);
                w.Tc.AddInductive(new InductiveDecl(w.N("S" + i), [], w.Type0, 0, 0,
                    [new ConstructorDecl(w.N("mk" + i), w.Pi(below, w.Pi(w.T, here)))]), w.N("rec" + i));
                w.Define("down" + i, w.Pi(here, below), w.Lam(here, w.A.Proj(w.N("S" + i), 0, w.V(0))));
                w.Define("up" + i, w.Pi(below, here), w.Lam(below, w.App(w.C("mk" + i), w.V(0), w.C("a"))));
            }
            // The checker for direct comparisons is made by the first one.
            w.Answer(false, w.C("a"), w.C("b"));
            Checker = (ValueChecker)typeof(TypeChecker).GetField("_directChecker", Hidden)!.GetValue(w.Tc)!;
        }

        // The start raised to the top, then read down to the given layer.
        internal ExprId Read(string start, int layer)
        {
            ExprId e = W.C(start);
            for (int i = 1; i <= Count; i++) e = W.App(W.C("up" + i), e);
            for (int i = Count; i > layer; i--) e = W.App(W.C("down" + i), e);
            return e;
        }

        internal ExprId Raised(string start, int layer)
        {
            ExprId e = W.C(start);
            for (int i = 1; i <= layer; i++) e = W.App(W.C("up" + i), e);
            return e;
        }

        internal object? Call(string name, params object?[] args)
            => typeof(ValueChecker).GetMethod(name, Hidden)!.Invoke(Checker, args);
        internal uint Value(ExprId e) => (uint)Call("Eval", e, ValueStore.EmptyEnv, ValueStore.EmptySub)!;
        internal uint Follow(uint from, uint wanted, uint other) => (uint)Call("FollowUntil", from, null, wanted, other)!;
    }

    [Fact]
    public void A_box_opened_again_is_equal_to_each_of_its_steps_only()
    {
        var l = new Layers(2);
        World w = l.W;
        ExprId box = w.C("Box"), s0 = w.C("S0");
        w.Tc.AddInductive(new InductiveDecl(w.N("Box"), [], w.Type0, 0, 0,
            [new ConstructorDecl(w.N("box"), w.Pi(s0, box))]), w.N("recBox"));
        w.Define("open", w.Pi(box, s0), w.Lam(box, w.A.Proj(w.N("Box"), 0, w.V(0))));
        w.Define("shut", w.Pi(s0, box), w.Lam(s0, w.App(w.C("box"), w.V(0))));
        w.Axiom("r", w.C("S2"));
        ExprId Reopened(ExprId e) => w.App(w.C("open"), w.App(w.C("shut"), e));
        ExprId hold = w.App(w.C("down1"), w.App(w.C("down2"), w.C("r"))), other = w.C("t0");
        ExprId[] good = [hold, Reopened(hold), Reopened(Reopened(hold))], bad = [other, Reopened(other), Reopened(Reopened(other))];
        foreach (ExprId x in good)
        {
            foreach (ExprId y in good) w.Answer(true, x, y);
            foreach (ExprId y in bad) w.Answer(false, x, y);
        }
    }

    [Theory]
    [InlineData(1)]
    [InlineData(4)]
    [InlineData(9)]
    public void Reads_through_layers_are_equal_exactly_when_they_start_alike(int count)
    {
        var l = new Layers(count);
        World w = l.W;
        for (int layer = 0; layer < count; layer++)
        {
            foreach ((string start, string other) in new[] { ("s0", "t0"), ("t0", "s0") })
            {
                w.Answer(true, l.Read(start, layer), l.Raised(start, layer));
                w.Answer(false, l.Read(start, layer), l.Raised(other, layer));
                w.Answer(false, l.Read(start, layer), l.Read(other, layer));
                if (layer + 1 >= count) continue;
                // The other side is one of the steps the chain takes.
                ExprId step = w.App(w.C("down" + (layer + 1)), l.Raised(start, layer + 1));
                w.Answer(true, l.Read(start, layer), step);
                w.Answer(false, l.Read(other, layer), step);
            }
        }
    }

    [Fact]
    public void The_other_side_stops_the_walk()
    {
        var l = new Layers(2);
        World w = l.W;
        w.Axiom("r", w.C("S2"));
        // down1 (down2 r) is stuck at r. up1 of it, read again, comes to it as it stands.
        ExprId stuck = w.App(w.C("down1"), w.App(w.C("down2"), w.C("r")));
        ExprId again = w.App(w.C("down1"), w.App(w.C("up1"), stuck));
        uint from = l.Value(again), at = l.Value(stuck), none = l.Value(w.C("t0"));
        Assert.Equal(at, l.Follow(from, at, none));
        var m = new Layers(2);
        m.W.Axiom("r", m.W.C("S2"));
        ExprId stuck2 = m.W.App(m.W.C("down1"), m.W.App(m.W.C("down2"), m.W.C("r")));
        ExprId again2 = m.W.App(m.W.C("down1"), m.W.App(m.W.C("up1"), stuck2));
        uint from2 = m.Value(again2), at2 = m.Value(stuck2), none2 = m.Value(m.W.C("t0"));
        Assert.Equal(at2, m.Follow(from2, none2, at2));
        Assert.NotEqual(at2, m.Follow(at2, none2, none2));
        w.Answer(true, again, stuck);
        w.Answer(false, again, w.C("t0"));
    }

    [Fact]
    public void The_depth_is_as_before_however_the_comparison_ends()
    {
        var l = new Layers(1);
        World w = l.W;
        FieldInfo depth = typeof(ValueChecker).GetField("_depth", Hidden)!;
        ExprId Body(int n) => w.App(w.C("k"), w.V((uint)n));
        uint before = Convert.ToUInt32(depth.GetValue(l.Checker));
        uint left = l.Value(w.Function(4, _ => "P", Body));
        void Ends(bool want, ExprId right)
        {
            Assert.Equal(want, (bool)l.Call("IsDefEqLam", left, l.Value(right))!);
            Assert.Equal(before, Convert.ToUInt32(depth.GetValue(l.Checker)));
        }
        Ends(true, w.Function(4, _ => "P2", Body));
        Ends(false, w.Function(4, i => i == 1 ? "Q" : "P2", Body));
        Ends(false, w.Function(4, i => i == 4 ? "Q" : "P2", Body));
        Ends(false, w.Function(4, _ => "P2", _ => w.C("a")));
    }
#endif
}
