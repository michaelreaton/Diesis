// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// The cache of instantiated constant values (Lean's <c>m_unfold</c>) and the shared-subterm
/// memo of level substitution.
/// </summary>
public sealed class UnfoldCacheTests
{
    private sealed class Fixture
    {
        public NameTable Names { get; } = new();
        public LevelArena Levels { get; } = new();
        public ExprArena Arena { get; }
        public Env Env { get; } = new();
        public TypeChecker Tc { get; }

        public Fixture(bool unfoldCache = true)
        {
            Arena = new ExprArena(Levels);
            Tc = new TypeChecker(Env, Arena) { UseConstLevelCache = unfoldCache, UseValueChecker = false };
        }

        public NameId N(string s) => Names.FromParts(s);
        public ExprId Type0 => Arena.Sort(Levels.Literal(1));
        public ExprId C(string s) => Arena.Const(N(s), ReadOnlySpan<LevelId>.Empty);
        public ExprId C(string s, LevelId level) => Arena.Const(N(s), [level]);

        public void Axiom(string name, ExprId type)
            => Tc.AddDeclaration(ConstantKind.Axiom, N(name), [], type, null);

        public void PolyDef(string name, ExprId type, ExprId value)
            => Tc.AddDeclaration(ConstantKind.Definition, N(name), [N("u")], type, value);

        public void Def(string name, ExprId type, ExprId value)
            => Tc.AddDeclaration(ConstantKind.Definition, N(name), [], type, value);
    }

    /// <summary>
    /// The cache is keyed by arena ids, and a rollback hands the ids of discarded terms out
    /// again. Here the first declaration caches the unfolding of <c>F.{1}</c>, a term created
    /// while checking it, and the second creates <c>G.{1}</c> at the same position in its own
    /// scratch. A cache that survived the rollback would unfold <c>G.{1}</c> to <c>F</c>'s value
    /// and accept a declaration whose type does not hold.
    /// </summary>
    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void A_cached_unfolding_does_not_outlive_the_rollback_that_recycles_its_key(bool cache)
    {
        var f = new Fixture(cache);
        ExprArena a = f.Arena;
        LevelId u = f.Levels.Param(f.N("u"));
        LevelId one = f.Levels.Literal(1);

        f.Axiom("T", f.Type0);
        f.Axiom("A", f.C("T"));
        f.Axiom("B", f.C("T"));
        f.Axiom("P", a.Forall(f.N("t"), f.C("T"), f.Type0));
        f.Axiom("p", a.App(f.C("P"), f.C("A")));

        // F.{u} := A, G.{u} := B, and H, K unfold to them at the same universe, so that
        // unfolding H.{1} or K.{1} creates F.{1} or G.{1} in the declaration's scratch.
        f.PolyDef("F", f.C("T"), f.C("A"));
        f.PolyDef("G", f.C("T"), f.C("B"));
        f.PolyDef("H", f.C("T"), f.C("F", u));
        f.PolyDef("K", f.C("T"), f.C("G", u));

        // Both declarations are built before either is checked, so that each check starts
        // from the same arena mark and creates its scratch at the same ids.
        ExprId goodType = a.App(f.C("P"), f.C("H", one));
        ExprId badType = a.App(f.C("P"), f.C("K", one));
        ExprId proof = f.C("p");

        f.Def("good", goodType, proof);

        TypeCheckException ex = Assert.Throws<TypeCheckException>(() => f.Def("bad", badType, proof));
        Assert.Contains("does not have its declared type", ex.Message);
    }

    /// <summary>
    /// The type of a constant instance made since the open mark is kept only for the declaration
    /// being checked. Here the instance <c>F.{1}</c> and its type are made in one declaration's
    /// scratch, and after the rollback the same id is <c>G.{1}</c>, whose type differs. The two
    /// types have different sizes, so that the stale answer is not, by accident of the order
    /// in which ids are handed out, the id of the right one.
    /// </summary>
    [Fact]
    public void A_scratch_constant_type_does_not_outlive_the_rollback_that_recycles_its_key()
    {
        var f = new Fixture();
        ExprArena a = f.Arena;
        LevelArena lv = f.Levels;
        LevelId u = lv.Param(f.N("u"));
        LevelId one = lv.Literal(1);
        ExprId GType(LevelId l) => a.Forall(f.N("x"), a.Sort(lv.Max(l, lv.Literal(9))), a.Sort(lv.Max(l, lv.Literal(9))));

        // F.{u} : Sort (max u 7) and G.{u} : Sort (max u 9) -> Sort (max u 9); neither type
        // exists at universe 1 until it is instantiated.
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("F"), [f.N("u")], a.Sort(lv.Max(u, lv.Literal(7))), null);
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("G"), [f.N("u")], GType(u), null);

        ExprArena.ArenaMark mark = a.Mark();
        ExprId first = f.C("F", one);
        ExprId firstType = f.Tc.Infer(first);
        Assert.True(a.IsScratch(first) && a.IsScratch(firstType));
        DiscardTermCaches(f.Tc);
        a.RollbackTo(mark);

        a.Mark();
        ExprId second = f.C("G", one);
        Assert.Equal(first, second);
        ExprId inferred = f.Tc.Infer(second);
        // Lean writes max 1 9 as 9 where a parameter is replaced.
        ExprId nine = a.Sort(lv.Literal(9));
        Assert.Equal(a.Forall(f.N("x"), nine, nine), inferred);
    }

    private static void DiscardTermCaches(TypeChecker tc)
    {
        System.Reflection.MethodInfo method = typeof(TypeChecker).GetMethod(
            "DiscardAllTermCaches",
            System.Reflection.BindingFlags.Instance | System.Reflection.BindingFlags.NonPublic)
            ?? throw new InvalidOperationException("DiscardAllTermCaches method is missing.");
        method.Invoke(tc, null);
    }

    /// <summary>
    /// The types of constant instances are kept across declarations, keyed by arena id. A
    /// rollback below a kept entry hands its ids out again, here to a different instance whose
    /// type differs, and the entry must not answer for it.
    /// </summary>
    [Fact]
    public void A_kept_constant_type_does_not_outlive_a_rollback_below_it()
    {
        var f = new Fixture();
        f.Tc.UseValueChecker = false;
        ExprArena a = f.Arena;
        f.Tc.AddDeclaration(ConstantKind.Axiom, f.N("c"), [f.N("u")], a.Sort(f.Levels.Param(f.N("u"))), null);

        ExprArena.ArenaMark outer = a.Mark();
        ExprId instance = f.C("c", f.Levels.Literal(1));
        ExprId type = a.Sort(f.Levels.Literal(1));

        // c.{1} : Sort 1. Both terms are older than the mark the check opens, so the type of
        // the instance is kept for later declarations.
        // The second check finds the type among the closed-term types kept across
        // declarations, which are dropped by the same test as the constant types.
        f.Def("d", type, instance);
        long hits = f.Tc.ConstTypeCacheHits + f.Tc.KeptTypeHits;
        f.Def("d2", type, instance);
        Assert.True(f.Tc.ConstTypeCacheHits + f.Tc.KeptTypeHits > hits, "the instance's type was not kept");

        a.RollbackTo(outer);
        ExprId other = f.C("c", f.Levels.Literal(2));
        ExprId sortOne = a.Sort(f.Levels.Literal(1));
        Assert.Equal(instance, other);
        Assert.Equal(type, sortOne);

        // c.{2} : Sort 2, so this is false; the entry for the recycled id would say Sort 1.
        Assert.Throws<TypeCheckException>(() => f.Def("e", sortOne, other));
    }

    [Fact]
    public void Repeated_unfolding_of_one_instance_reuses_the_instantiated_value()
    {
        var f = new Fixture();
        ExprArena a = f.Arena;
        LevelId u = f.Levels.Param(f.N("u"));
        LevelId one = f.Levels.Literal(1);

        f.Axiom("T", f.Type0);
        f.Axiom("A", f.C("T"));
        f.Axiom("P", a.Forall(f.N("t"), f.C("T"), f.Type0));
        f.Axiom("p", a.App(f.C("P"), f.C("A")));
        // The value mentions u, so instantiating it does real work.
        f.PolyDef("F", f.C("T"), a.App(a.Lam(f.N("s"), a.Sort(f.Levels.Succ(u)), f.C("A")), a.Sort(u)));

        ExprId fOne = f.C("F", one);
        Assert.True(f.Tc.IsDefEq(fOne, f.C("A")));
        long calls = f.Tc.LevelInstantiationCalls;
        Assert.True(f.Tc.IsDefEq(a.App(f.C("P"), fOne), a.App(f.C("P"), f.C("A"))));
        Assert.True(f.Tc.IsDefEq(f.Tc.Whnf(fOne), f.C("A")));

        Assert.Equal(calls, f.Tc.LevelInstantiationCalls);
        Assert.True(f.Tc.LevelInstantiationHits > 0);
    }

    /// <summary>
    /// A subterm shared by two positions, one of them under a binder, is rebuilt once and the
    /// result is the term written out by hand.
    /// </summary>
    [Fact]
    public void Level_substitution_rebuilds_a_shared_subterm_once()
    {
        var f = new Fixture();
        ExprArena a = f.Arena;
        LevelId u = f.Levels.Param(f.N("u"));
        LevelId one = f.Levels.Literal(1);
        LevelId two = f.Levels.Literal(2);

        // shared := Sort u -> Sort u, used as the type of a lambda and as its body's argument.
        ExprId Shared(LevelId l) => a.Forall(f.N("x"), a.Sort(l), a.Sort(l));
        ExprId Value(LevelId l) =>
            a.Lam(f.N("y"), Shared(l), a.App(a.Lam(f.N("z"), a.Sort(f.Levels.Succ(l)), a.BVar(0)), Shared(l)));
        ExprId Type(LevelId l) => a.Forall(f.N("y"), Shared(l), a.Sort(f.Levels.Succ(l)));

        f.Tc.AddDeclaration(ConstantKind.Definition, f.N("S"), [f.N("u")], Type(u), Value(u));

        long steps = f.Tc.LevelInstantiationSteps;
        ExprId unfolded = f.Tc.Whnf(f.C("S", one));
        Assert.Equal(Value(one), unfolded);
        // Six distinct nodes of Value mention u: the outer lambda, the shared pi and its sort,
        // the application, the inner lambda and its sort. A walk of the tree rebuilds ten.
        Assert.Equal(6, f.Tc.LevelInstantiationSteps - steps);

        Assert.Equal(Type(two), f.Tc.Infer(f.C("S", two)));
    }
}
