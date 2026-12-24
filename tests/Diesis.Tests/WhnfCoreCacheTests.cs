// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using Xunit;

namespace Diesis.Tests;

/// <summary>
/// The cache of reductions without delta, after Lean's <c>m_whnf_core</c>. The invariants: a
/// reduction that stopped early because it was asked to be cheap is never handed to a caller
/// that asked for the full one, and nothing cached outlives the declaration's scratch terms.
/// </summary>
public sealed class WhnfCoreCacheTests
{
    private sealed class Fixture
    {
        public NameTable Names { get; } = new();
        public LevelArena Levels { get; } = new();
        public ExprArena Arena { get; }
        public TypeChecker Tc { get; }

        public Fixture(bool cache = true)
        {
            Arena = new ExprArena(Levels);
            Tc = new TypeChecker(new Env(), Arena) { UseWhnfCoreCache = cache, UseValueChecker = false };
            Tc.MotiveUniverse = Names.FromParts("u");

            Tc.AddInductive(
                new InductiveDecl(N("Nat"), [], Type0, 0, 0,
                [
                    new ConstructorDecl(Sub("Nat", "zero"), C("Nat")),
                    new ConstructorDecl(Sub("Nat", "succ"), Arrow(C("Nat"), C("Nat"))),
                ]),
                Sub("Nat", "rec"));

            Tc.AddInductive(
                new InductiveDecl(N("S"), [], Type0, 0, 0,
                [new ConstructorDecl(Sub("S", "mk"), Arrow(C("Nat"), C("S")))]),
                Sub("S", "rec"));
        }

        public ExprId Type0 => Arena.Sort(Levels.Literal(1));
        public NameId N(string s) => Names.FromParts(s);
        public NameId Sub(string p, string c) => Names.Str(N(p), c);
        public ExprId C(string s) => Arena.Const(N(s), ReadOnlySpan<LevelId>.Empty);
        public ExprId C(NameId n) => Arena.Const(n, ReadOnlySpan<LevelId>.Empty);
        public ExprId Arrow(ExprId a, ExprId b) => Arena.Forall(N("_"), a, b);
        public ExprId Zero => C(Sub("Nat", "zero"));
        public ExprId Succ(ExprId n) => Arena.App(C(Sub("Nat", "succ")), n);

        public void Def(string name, ExprId type, ExprId value)
            => Tc.AddDeclaration(ConstantKind.Definition, N(name), [], type, value);

        /// <summary>
        /// <c>(fun x : S => x.1) d</c> with <c>d := S.mk inner</c>. Beta gives <c>d.1</c>; the
        /// cheap reduction stops there, since reaching the constructor needs delta, and the full
        /// one goes on to <c>inner</c>.
        /// </summary>
        public ExprId FirstOfD(ExprId inner)
        {
            Def("d", C("S"), Arena.App(C(Sub("S", "mk")), inner));
            return Arena.App(Arena.Lam(N("x"), C("S"), Arena.Proj(N("S"), 0, Arena.BVar(0))), C("d"));
        }
    }

    /// <summary>
    /// Equality reduces both sides cheaply before anything else, and so meets the term
    /// stopped at <c>d.1</c> first. Were that stored, the full reduction asked for next would
    /// read it back and stop at a projection that does reduce.
    /// </summary>
    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void A_cheap_reduction_is_not_taken_for_a_full_one(bool cache)
    {
        var f = new Fixture(cache);
        ExprId e = f.FirstOfD(f.Succ(f.Zero));

        Assert.False(f.Tc.IsDefEq(e, f.Zero));
        Assert.Equal(f.Succ(f.Zero), f.Tc.Whnf(e));
    }

    [Fact]
    public void A_full_reduction_answers_again_from_the_cache()
    {
        var f = new Fixture();
        ExprId e = f.FirstOfD(f.Zero);

        Assert.Equal(f.Zero, f.Tc.Whnf(e));
        long hits = f.Tc.WhnfCoreCacheHits;
        Assert.True(f.Tc.IsDefEq(e, f.Zero));
        Assert.True(f.Tc.WhnfCoreCacheHits > hits);
    }

    /// <summary>
    /// Keys are term ids, and the ids of a declaration's scratch terms are handed out again
    /// after it, so an entry kept past the declaration would answer for a different term.
    /// </summary>
    [Fact]
    public void Reductions_are_dropped_with_the_declarations_scratch()
    {
        var f = new Fixture();
        ExprArena a = f.Arena;
        ExprId nat = f.C("Nat");

        // g's type is a function type only after beta, so applying g reduces it in full.
        ExprId gType = a.App(a.Lam(f.N("X"), f.Type0, a.BVar(0)), f.Arrow(nat, nat));
        f.Def("g", gType, a.Lam(f.N("n"), nat, a.BVar(0)));

        long misses = f.Tc.WhnfCoreCacheMisses;
        f.Def("z", nat, a.App(f.C("g"), f.Zero));
        Assert.True(f.Tc.WhnfCoreCacheMisses > misses);
        Assert.Equal(0, f.Tc.RetainedBytes.WhnfCoreEntries);

        // A rejected declaration does not grow the environment, so only the rollback's own
        // clearing stands between its entries and the next declaration. Its value is a term
        // not inferred before, so that its type is not taken from those kept across
        // declarations and the reduction of g's type is done again here.
        misses = f.Tc.WhnfCoreCacheMisses;
        Assert.Throws<TypeCheckException>(() => f.Def("bad", f.C("S"), a.App(f.C("g"), f.Succ(f.Zero))));
        Assert.True(f.Tc.WhnfCoreCacheMisses > misses);
        Assert.Equal(0, f.Tc.RetainedBytes.WhnfCoreEntries);
    }
}
