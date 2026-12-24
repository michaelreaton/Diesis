// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.Reflection;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// The types of closed terms and the equalities between them that the checker keeps from one
/// declaration to the next. They are keyed by arena ids, so the invariants are that an entry
/// never answers for a term that has since taken over its id, and that nothing is kept that
/// a later check could not have found itself.
/// </summary>
public sealed class KeptAcrossDeclarationsTests
{
    private sealed class Fixture
    {
        public NameTable Names { get; } = new();
        public LevelArena Levels { get; } = new();
        public ExprArena Arena { get; }
        public TypeChecker Tc { get; }

        public Fixture()
        {
            Arena = new ExprArena(Levels);
            Tc = new TypeChecker(new Env(), Arena) { UseValueChecker = false };

            // T U : Type, a : T, b : U, f g : T -> T with g := f, h : U -> U.
            Axiom("T", Type0);
            Axiom("U", Type0);
            Axiom("a", C("T"));
            Axiom("b", C("U"));
            Axiom("f", Arrow(C("T"), C("T")));
            Def("g", Arrow(C("T"), C("T")), C("f"));
            Axiom("h", Arrow(C("U"), C("U")));
        }

        public ExprId Type0 => Arena.Sort(Levels.Literal(1));
        public NameId N(string s) => Names.FromParts(s);
        public ExprId C(string s) => Arena.Const(N(s), ReadOnlySpan<LevelId>.Empty);
        public ExprId Arrow(ExprId a, ExprId b) => Arena.Forall(N("_"), a, b);

        public void Axiom(string name, ExprId type)
            => Tc.AddDeclaration(ConstantKind.Axiom, N(name), [], type, null);

        public void Def(string name, ExprId type, ExprId value)
            => Tc.AddDeclaration(ConstantKind.Definition, N(name), [], type, value);
    }

    private static void DiscardTermCaches(TypeChecker tc)
    {
        MethodInfo method = typeof(TypeChecker).GetMethod(
            "DiscardAllTermCaches", BindingFlags.Instance | BindingFlags.NonPublic)
            ?? throw new InvalidOperationException("DiscardAllTermCaches method is missing.");
        method.Invoke(tc, null);
    }

    private static ExprId InferOnly(TypeChecker tc, ExprId e)
    {
        MethodInfo method = typeof(TypeChecker).GetMethod(
            "InferOnly", BindingFlags.Instance | BindingFlags.NonPublic, [typeof(ExprId)])
            ?? throw new InvalidOperationException("InferOnly method is missing.");
        return (ExprId)method.Invoke(tc, [e])!;
    }

    [Fact]
    public void The_type_of_a_loaded_closed_term_is_kept_for_later_declarations()
    {
        var f = new Fixture();
        ExprId term = f.Arena.App(f.C("f"), f.C("a"));

        f.Def("d", f.C("T"), term);
        long hits = f.Tc.KeptTypeHits;
        f.Def("d2", f.C("T"), term);
        Assert.True(f.Tc.KeptTypeHits > hits, "the type was not kept");
    }

    /// <summary>
    /// A rollback below a kept entry hands its id out again, here to a term of another type.
    /// The entry would say <c>T</c> and accept a declaration that does not hold.
    /// </summary>
    [Fact]
    public void A_kept_type_does_not_outlive_a_rollback_below_it()
    {
        var f = new Fixture();
        ExprArena a = f.Arena;
        ExprId t = f.C("T");
        ExprId h = f.C("h"), b = f.C("b"), fc = f.C("f"), ac = f.C("a");

        ExprArena.ArenaMark outer = a.Mark();
        ExprId term = a.App(fc, ac);
        f.Def("d", t, term);
        long hits = f.Tc.KeptTypeHits;
        f.Def("d2", t, term);
        Assert.True(f.Tc.KeptTypeHits > hits, "the type was not kept");

        a.RollbackTo(outer);
        ExprId other = a.App(h, b);
        Assert.Equal(term, other);

        // h b : U, not T.
        Assert.Throws<TypeCheckException>(() => f.Def("e", t, other));
    }

    /// <summary>
    /// <c>f b</c> is ill typed, but inference without checking does not look at arguments and
    /// gives <c>T</c>. Were that kept, a later check of <c>f b</c> would read it back.
    /// </summary>
    [Fact]
    public void A_type_found_without_checking_is_not_kept()
    {
        var f = new Fixture();
        ExprArena a = f.Arena;
        ExprId illTyped = a.App(f.C("f"), f.C("b"));

        a.Mark();
        Assert.Equal(f.C("T"), InferOnly(f.Tc, illTyped));
        DiscardTermCaches(f.Tc);

        Assert.Throws<TypeCheckException>(() => f.Def("bad", f.C("T"), illTyped));
    }

    [Fact]
    public void An_equality_found_in_one_declaration_answers_in_the_next()
    {
        var f = new Fixture();
        ExprArena a = f.Arena;
        ExprId x = a.App(f.C("f"), f.C("a"));
        ExprId y = a.App(f.C("g"), f.C("a"));

        a.Mark();
        Assert.True(f.Tc.IsDefEq(x, y));
        DiscardTermCaches(f.Tc);
        long hits = f.Tc.KeptEqualityHits;
        Assert.True(f.Tc.IsDefEq(x, y));
        Assert.True(f.Tc.KeptEqualityHits > hits, "the equality was not kept");
    }

    /// <summary>
    /// A rollback below a kept equality hands both ids out again, here to <c>h b</c> and
    /// <c>f (f a)</c>, which are not equal. The entry for the pair would say they are.
    /// </summary>
    [Fact]
    public void A_kept_equality_does_not_outlive_a_rollback_below_it()
    {
        var f = new Fixture();
        ExprArena a = f.Arena;
        ExprId fa = a.App(f.C("f"), f.C("a"));
        ExprId h = f.C("h"), b = f.C("b"), g = f.C("g");

        ExprArena.ArenaMark outer = a.Mark();
        ExprId x = a.App(g, f.C("a"));
        ExprId y = a.App(f.C("f"), fa);
        ExprArena.ArenaMark inner = a.Mark();
        Assert.True(f.Tc.IsDefEq(x, fa));
        Assert.True(f.Tc.IsDefEq(a.App(f.C("g"), x), y));
        DiscardTermCaches(f.Tc);
        a.RollbackTo(inner);

        long hits = f.Tc.KeptEqualityHits;
        a.Mark();
        Assert.True(f.Tc.IsDefEq(x, fa));
        Assert.True(f.Tc.KeptEqualityHits > hits, "the equality was not kept");
        DiscardTermCaches(f.Tc);
        a.RollbackTo(inner);
        a.RollbackTo(outer);

        ExprId x2 = a.App(h, b);
        Assert.Equal(x, x2);

        a.Mark();
        Assert.False(f.Tc.IsDefEq(x2, fa));
    }

    /// <summary>
    /// A comparison that fails is not kept: in a larger environment it could succeed, and a
    /// kept negative is never consulted anyway. Here only the count is visible: no entry, no
    /// hit.
    /// </summary>
    [Fact]
    public void A_failed_equality_is_not_kept()
    {
        var f = new Fixture();
        ExprArena a = f.Arena;
        ExprId x = a.App(f.C("f"), f.C("a"));
        ExprId y = a.App(f.C("f"), a.App(f.C("f"), f.C("a")));

        a.Mark();
        Assert.False(f.Tc.IsDefEq(x, y));
        DiscardTermCaches(f.Tc);
        long hits = f.Tc.KeptEqualityHits;
        Assert.False(f.Tc.IsDefEq(x, y));
        Assert.Equal(hits, f.Tc.KeptEqualityHits);
    }
}
