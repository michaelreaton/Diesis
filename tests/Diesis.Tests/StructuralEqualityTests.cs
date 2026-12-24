// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Collections.Generic;
using Diesis;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// Exact structural equality on terms that were bulk-loaded without interning, the
/// heights recorded for an inductive family, and the axiom closure through terms that
/// several constants share.
/// </summary>
public sealed class StructuralEqualityTests
{
    private static ExprId Const(ExprArena a, NameId name) => a.AppendConstBulk(name, ReadOnlySpan<LevelId>.Empty);

    // t(0) = leaf, t(k + 1) = t(k) t(k). Unshared, the tree has 2^depth leaves.
    private static ExprId Doubling(ExprArena a, ExprId leaf, int depth)
    {
        ExprId t = leaf;
        for (int i = 0; i < depth; i++) t = a.AppendAppBulk(t, t);
        return t;
    }

    [Fact]
    public void Shared_terms_are_compared_once_per_pair_and_a_deep_difference_is_found()
    {
        var a = new ExprArena(new LevelArena());
        var names = new NameTable();
        NameId f = names.FromParts("f");
        NameId g = names.FromParts("g");

        a.BeginBulkLoad();
        ExprId left = Doubling(a, Const(a, f), 48);
        ExprId right = Doubling(a, Const(a, f), 48);
        ExprId other = Doubling(a, Const(a, g), 48);
        // Equal everywhere except the last leaf of the rightmost path.
        ExprId almost = a.AppendAppBulk(Doubling(a, Const(a, f), 47), Doubling(a, Const(a, g), 47));
        a.EndBulkLoad();

        Assert.NotEqual(left, right);
        Assert.True(a.StructurallyEqual(left, right));
        Assert.True(a.StructurallyEqual(right, left));
        Assert.False(a.StructurallyEqual(left, other));
        Assert.False(a.StructurallyEqual(left, almost));
        Assert.False(a.StructurallyEqual(almost, right));
    }

    [Fact]
    public void A_pair_left_unfinished_by_one_comparison_is_checked_again_by_the_next()
    {
        var a = new ExprArena(new LevelArena());
        var names = new NameTable();
        a.BeginBulkLoad();
        ExprId fn = Const(a, names.FromParts("f"));
        ExprId x = a.AppendAppBulk(fn, Const(a, names.FromParts("u")));
        ExprId y = a.AppendAppBulk(Const(a, names.FromParts("f")), Const(a, names.FromParts("v")));
        ExprId p = a.AppendAppBulk(Const(a, names.FromParts("c")), x);
        ExprId q = a.AppendAppBulk(Const(a, names.FromParts("d")), y);
        a.EndBulkLoad();

        // The first comparison takes up (x, y) and stops at its first difference.
        Assert.False(a.StructurallyEqual(p, q));
        // A comparison that trusted the first one's visited pairs would accept these.
        Assert.False(a.StructurallyEqual(x, y));
        Assert.False(a.StructurallyEqual(y, x));
    }

    [Fact]
    public void Binder_annotations_let_and_projection_take_part_in_the_comparison()
    {
        var a = new ExprArena(new LevelArena());
        var names = new NameTable();
        NameId x = names.FromParts("x");
        NameId s = names.FromParts("S");

        a.BeginBulkLoad();
        ExprId t1 = Const(a, names.FromParts("T"));
        ExprId t2 = Const(a, names.FromParts("T"));
        ExprId u = Const(a, names.FromParts("U"));
        ExprId body1 = a.AppendAppBulk(Const(a, names.FromParts("k")), a.BVar(0));
        ExprId body2 = a.AppendAppBulk(Const(a, names.FromParts("k")), a.BVar(0));
        ExprId lam = a.AppendBinderBulk(ExprKind.Lam, BinderInfo.Default, x, t1, body1);
        ExprId lamSame = a.AppendBinderBulk(ExprKind.Lam, BinderInfo.Default, names.FromParts("y"), t2, body2);
        ExprId lamImplicit = a.AppendBinderBulk(ExprKind.Lam, BinderInfo.Implicit, x, t2, body2);
        ExprId pi = a.AppendBinderBulk(ExprKind.ForallE, BinderInfo.Default, x, t2, body2);
        a.EndBulkLoad();

        Assert.True(a.StructurallyEqual(lam, lamSame));
        Assert.False(a.StructurallyEqual(lam, lamImplicit));
        Assert.False(a.StructurallyEqual(lam, pi));

        // Made after loading, these are interned, but their children are distinct loaded terms.
        ExprId let1 = a.Let(x, t1, body1, a.BVar(0));
        ExprId let2 = a.Let(x, t2, body2, a.BVar(0));
        ExprId letOther = a.Let(x, u, body2, a.BVar(0));
        Assert.NotEqual(let1, let2);
        Assert.True(a.StructurallyEqual(let1, let2));
        Assert.False(a.StructurallyEqual(let1, letOther));

        ExprId proj1 = a.Proj(s, 0, body1);
        ExprId proj2 = a.Proj(s, 0, body2);
        Assert.NotEqual(proj1, proj2);
        Assert.True(a.StructurallyEqual(proj1, proj2));
        Assert.False(a.StructurallyEqual(proj1, a.Proj(s, 1, body2)));
        Assert.False(a.StructurallyEqual(proj1, a.Proj(names.FromParts("R"), 0, body2)));
    }

    [Fact]
    public void A_comparison_larger_than_the_kept_tables_leaves_later_ones_exact()
    {
        var a = new ExprArena(new LevelArena());
        var names = new NameTable();
        NameId f = names.FromParts("f");
        NameId g = names.FromParts("g");

        // Two unshared spines of 200,000 applications each.
        a.BeginBulkLoad();
        ExprId left = Const(a, f);
        ExprId right = Const(a, f);
        for (int i = 0; i < 200_000; i++)
        {
            left = a.AppendAppBulk(left, Const(a, g));
            right = a.AppendAppBulk(right, Const(a, g));
        }
        ExprId x = a.AppendAppBulk(Const(a, f), Const(a, g));
        ExprId y = a.AppendAppBulk(Const(a, f), Const(a, f));
        ExprId p = a.AppendAppBulk(Const(a, names.FromParts("c")), x);
        ExprId q = a.AppendAppBulk(Const(a, names.FromParts("d")), y);
        a.EndBulkLoad();

        Assert.True(a.StructurallyEqual(left, right));
        Assert.False(a.StructurallyEqual(p, q));
        Assert.False(a.StructurallyEqual(x, y));
        Assert.True(a.StructurallyEqual(left, right));
    }

#if DIESIS_V5
    [Fact]
    public void Ignoring_binder_annotations_changes_nothing_else_and_still_shares_work()
    {
        var a = new ExprArena(new LevelArena());
        var names = new NameTable();
        NameId x = names.FromParts("x");

        a.BeginBulkLoad();
        ExprId domain = Const(a, names.FromParts("T"));
        ExprId otherDomain = Const(a, names.FromParts("U"));
        ExprId body = a.AppendAppBulk(Const(a, names.FromParts("k")), a.BVar(0));
        ExprId lam = a.AppendBinderBulk(ExprKind.Lam, BinderInfo.Default, x, domain, body);
        ExprId lamImplicit = a.AppendBinderBulk(ExprKind.Lam, BinderInfo.Implicit, names.FromParts("y"), domain, body);
        ExprId lamInstance = a.AppendBinderBulk(ExprKind.Lam, BinderInfo.InstImplicit, x, domain, body);
        ExprId lamOtherDomain = a.AppendBinderBulk(ExprKind.Lam, BinderInfo.Implicit, x, otherDomain, body);
        ExprId pi = a.AppendBinderBulk(ExprKind.ForallE, BinderInfo.Implicit, x, domain, body);

        // Two doubling terms, 2^40 leaves unshared, whose only difference is one annotation
        // at the leaf, and one that differs in a constant at the leaf.
        ExprId same = lam;
        ExprId respelled = lamImplicit;
        ExprId different = lamOtherDomain;
        for (int i = 0; i < 40; i++)
        {
            same = a.AppendAppBulk(same, same);
            respelled = a.AppendAppBulk(respelled, respelled);
            different = a.AppendAppBulk(different, different);
        }
        a.EndBulkLoad();

        Assert.False(a.StructurallyEqual(lam, lamImplicit));
        Assert.True(a.StructurallyEqualIgnoringBinderInfo(lam, lamImplicit));
        Assert.True(a.StructurallyEqualIgnoringBinderInfo(lamImplicit, lamInstance));
        Assert.True(a.StructurallyEqualIgnoringBinderInfo(lam, lam));

        // The kind of binder, its domain and its body still count.
        Assert.False(a.StructurallyEqualIgnoringBinderInfo(lam, pi));
        Assert.False(a.StructurallyEqualIgnoringBinderInfo(lam, lamOtherDomain));
        ExprId otherBody = a.AppendBinderBulk(ExprKind.Lam, BinderInfo.Implicit, x, domain,
            a.AppendAppBulk(Const(a, names.FromParts("k")), Const(a, names.FromParts("z"))));
        Assert.False(a.StructurallyEqualIgnoringBinderInfo(lam, otherBody));

        Assert.False(a.StructurallyEqual(same, respelled));
        Assert.True(a.StructurallyEqualIgnoringBinderInfo(same, respelled));
        Assert.False(a.StructurallyEqualIgnoringBinderInfo(same, different));
        Assert.False(a.StructurallyEqualIgnoringBinderInfo(respelled, different));
    }
#endif

    private sealed class Fixture
    {
        public NameTable Names { get; } = new();
        public LevelArena Levels { get; } = new();
        public ExprArena Arena { get; }
        public Env Env { get; } = new();
        public TypeChecker Tc { get; }

        public Fixture(bool useValueChecker)
        {
            Arena = new ExprArena(Levels);
            Tc = new TypeChecker(Env, Arena) { UseValueChecker = useValueChecker };
            Tc.MotiveUniverse = Names.FromParts("u");
        }

        public NameId N(string s) => Names.FromParts(s);
        public NameId Sub(string parent, string child) => Names.Str(N(parent), child);
        public ExprId Prop => Arena.Sort(LevelArena.Zero);
        public ExprId Type0 => Arena.Sort(Levels.Literal(1));
        public ExprId C(string s) => Arena.Const(N(s), ReadOnlySpan<LevelId>.Empty);
        public ExprId C(NameId n) => Arena.Const(n, ReadOnlySpan<LevelId>.Empty);
        public ExprId Arrow(ExprId from, ExprId to) => Arena.Forall(N("_"), from, to);
        public ExprId App(ExprId f, params ExprId[] args)
        {
            foreach (ExprId x in args) f = Arena.App(f, x);
            return f;
        }

        public ConstantInfo Axiom(string name, ExprId type)
            => Tc.AddDeclaration(ConstantKind.Axiom, N(name), [], type, null);

        public ConstantInfo Thm(string name, ExprId type, ExprId value)
            => Tc.AddDeclaration(ConstantKind.Theorem, N(name), [], type, value);

        public ConstantInfo Def(string name, ExprId type, ExprId value)
            => Tc.AddDeclaration(ConstantKind.Definition, N(name), [], type, value);
    }

#if DIESIS_V5
    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void Only_definitions_carry_a_height_after_an_inductive_family(bool useValueChecker)
    {
        // Lean's get_max_height counts definitions only. A type former, its constructors and
        // its recursor are opaque to lazy delta, so a definition directly above them is 1.
        var f = new Fixture(useValueChecker);
        ExprId nat = f.C("Nat");
        f.Tc.AddInductive(new InductiveDecl(f.N("Nat"), [], f.Type0, 0, 0,
        [
            new ConstructorDecl(f.Sub("Nat", "zero"), nat),
            new ConstructorDecl(f.Sub("Nat", "succ"), f.Arrow(nat, nat)),
        ]), f.Sub("Nat", "rec"));

        // A mutual pair goes through the general family route.
        ExprId even = f.C("Even");
        ExprId odd = f.C("Odd");
        f.Tc.AddInductiveFamily(
        [
            new InductiveDecl(f.N("Even"), [], f.Type0, 0, 0,
                [new ConstructorDecl(f.Sub("Even", "zero"), even), new ConstructorDecl(f.Sub("Even", "succ"), f.Arrow(odd, even))]),
            new InductiveDecl(f.N("Odd"), [], f.Type0, 0, 0,
                [new ConstructorDecl(f.Sub("Odd", "succ"), f.Arrow(even, odd))]),
        ], [f.Sub("Even", "rec"), f.Sub("Odd", "rec")]);

        foreach (NameId name in new[]
                 {
                     f.N("Nat"), f.Sub("Nat", "zero"), f.Sub("Nat", "succ"), f.Sub("Nat", "rec"),
                     f.N("Even"), f.N("Odd"), f.Sub("Even", "zero"), f.Sub("Even", "succ"),
                     f.Sub("Odd", "succ"), f.Sub("Even", "rec"), f.Sub("Odd", "rec"),
                 })
            Assert.Equal(0u, f.Env.Get(name).Height);

        ConstantInfo one = f.Def("one", nat, f.App(f.C(f.Sub("Nat", "succ")), f.C(f.Sub("Nat", "zero"))));
        Assert.Equal(1u, one.Height);
        ConstantInfo two = f.Def("two", nat, f.App(f.C(f.Sub("Nat", "succ")), f.C("one")));
        Assert.Equal(2u, two.Height);
        ConstantInfo evenZero = f.Def("evenZero", even, f.C(f.Sub("Even", "zero")));
        Assert.Equal(1u, evenZero.Height);
    }
#endif

    [Fact]
    public void The_axiom_closure_follows_names_inside_terms_that_constants_share()
    {
        var f = new Fixture(useValueChecker: false);
        ExprArena a = f.Arena;
        f.Axiom("A", f.Prop);
        f.Axiom("B", f.Prop);
        f.Axiom("a", f.C("A"));
        f.Axiom("b", f.C("B"));
        f.Axiom("c", f.C("B"));
        f.Axiom("K", f.Arrow(f.C("A"), f.Arrow(f.C("B"), f.C("A"))));

        ExprId shared = f.App(f.C("K"), f.C("a"), f.C("b"));
        f.Thm("t3", f.C("A"), f.App(f.C("K"), shared, f.C("b")));
        f.Thm("t4", f.C("A"), f.App(f.C("K"), shared, f.C("c")));
        f.Axiom("J", f.Arrow(f.C("A"), f.Arrow(f.C("A"), f.C("A"))));
        f.Thm("top", f.C("A"), f.App(f.C("J"), f.C("t3"), f.C("t4")));

        var got = new HashSet<string>();
        foreach (NameId n in f.Env.AxiomClosure(a, f.N("top"))) got.Add(f.Names.Format(n));
        Assert.Equal(new HashSet<string> { "A", "B", "a", "b", "c", "K", "J" }, got);

        // Each dependency's closure is complete on its own as well.
        got.Clear();
        foreach (NameId n in f.Env.AxiomClosure(a, f.N("t4"))) got.Add(f.Names.Format(n));
        Assert.Equal(new HashSet<string> { "A", "B", "a", "b", "c", "K" }, got);
        got.Clear();
        foreach (NameId n in f.Env.AxiomClosure(a, f.N("t3"))) got.Add(f.Names.Format(n));
        Assert.Equal(new HashSet<string> { "A", "B", "a", "b", "K" }, got);
    }
}
